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

public import Papers.arxiv_2608_03353.AsymptoticEquivalence
public import Papers.arxiv_2608_03353.PositiveDensity

/-!
# Convergence under an Eventually Positive Transition Density

This module formalizes total-variation convergence to equilibrium and uniqueness of the invariant
probability measure for discrete-time Markov kernels admitting a strictly positive transition
density after a state-dependent finite number of steps `n(x) ≥ 1` on an arbitrary measurable space
`(𝓧, 𝓑_𝓧)` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_03353.HasEventualPositiveDensityWith` and
  `Papers.arxiv_2608_03353.HasEventualPositiveDensity`: assumption `(E)` asserting an increasing
  measurable exhaustion `X n ↑ 𝓧` (`n ≥ 1`) with jointly measurable `π`-almost-everywhere positive
  transition densities `t n` for `(T ^ n)_x` on `X n`.
* `Papers.arxiv_2608_03353.HasEventualPositiveDensity.forall_exists_mutualAbsCont`,
  `Papers.arxiv_2608_03353.hasEventualPositiveDensity_iff_forall_exists_mutualAbsCont`, and
  `Papers.arxiv_2608_03353.tendsto_supTVDist_and_unique_of_forall_exists_mutualAbsCont`:
  equivalence of `(E)` with the pointwise mutual-equivalence condition `∀ x, ∃ n ≥ 1, (T ^ n)_x ~ π`
  under `(A)` and `(J)` (and unconditionally on countably generated measurable spaces).
* `Papers.arxiv_2608_03353.HasEventualPositiveDensity.hasMinorantDensity`,
  `Papers.arxiv_2608_03353.singularMass_comp_pow_le_one_sub_measureReal`,
  `Papers.arxiv_2608_03353.HasEventualPositiveDensity.hasAsymptoticAbsCont`, and
  `Papers.arxiv_2608_03353.tendsto_supTVDist_and_unique_of_hasEventualPositiveDensity`:
  verification of `(P)` and `(S)`, quantitative singular-mass bound `sing(T ^ n ∘ μ | π) ≤ 1 -
  μ(X_n)`, convergence in supremum total variation distance, and uniqueness of `π`.
* `Papers.arxiv_2608_03353.ckDensity`, `Papers.arxiv_2608_03353.ckNNRealDensity`, and
  `Papers.arxiv_2608_03353.HasPositiveDensity.hasEventualPositiveDensity`: Chapman–Kolmogorov
  convolution recursion proving that `(D)` implies `(E)` with `X n = Set.univ`.
* `Papers.arxiv_2608_03353.absorbingHalfKernel`,
  `Papers.arxiv_2608_03353.not_hasEventualPositiveDensity_absorbingHalfKernel_dirac_zero`, and
  `Papers.arxiv_2608_03353.twoStepUnitIntervalKernel_strict_generalization`: finite-space
  non-full-support counterexample where convergence holds while `(E)` fails, and continuous-space
  witness on `[0, 1]` where `(E)` holds while `(D)` fails.
* `Papers.arxiv_2608_03353.ckRefDensity`,
  `Papers.arxiv_2608_03353.tendsto_supTVDist_and_unique_of_eventual_refDensity`,
  `Papers.arxiv_2608_03353.tendsto_supTVDist_and_unique_of_eventual_ae_pos_refDensity`, and
  `Papers.arxiv_2608_03353.tendsto_supTVDist_and_unique_of_eventual_pos_refDensity`:
  reference-measure Chapman–Kolmogorov recursion and convergence theorems free of auxiliary
  measurability or Lebesgue-decomposition hypotheses.

## Source correspondence

* `\label{thm:eventual}` — `tendsto_supTVDist_and_unique_of_eventual_pos_refDensity` and
  `tendsto_supTVDist_and_unique_of_eventual_pos_refDensityKernel`.
* `\label{sec:general}` and `\label{cor:selfimprovement}` —
  `HasEventualPositiveDensity.forall_eventually_mutualAbsCont`.
* `\label{ass:A4prime}` — `HasEventualPositiveDensityWith`, `HasEventualPositiveDensity`, and
  `hasEventualPositiveDensityWith_iff_iUnion`.
* `\label{rem:measurableXn}` — `HasEventualPositiveDensity.forall_exists_mutualAbsCont`,
  `hasEventualPositiveDensity_of_forall_exists_mutualAbsCont`,
  `hasEventualPositiveDensity_iff_forall_exists_mutualAbsCont`,
  `hasEventualPositiveDensity_iff_forall_exists_mutualAbsCont_of_countablyGenerated`, and
  `tendsto_supTVDist_and_unique_of_forall_exists_mutualAbsCont`.
* `\label{thm:general}` — `HasEventualPositiveDensity.hasMinorantDensity`,
  `singularMass_comp_pow_le_one_sub_measureReal`, `tendsto_one_sub_measureReal_eventual`,
  `HasEventualPositiveDensity.hasAsymptoticAbsCont`,
  `HasEventualPositiveDensity.hasAsymptoticDomination`, and
  `tendsto_supTVDist_and_unique_of_hasEventualPositiveDensity`.
* `\label{rem:CK}` — `ckDensity`, `ckNNRealDensity`, `pow_apply_eq_setLIntegral_ckDensity`,
  `hasEventualPositiveDensityWith_univ_of_hasPositiveDensity`, and
  `HasPositiveDensity.hasEventualPositiveDensity`.
* `\label{rem:finite}` and `\label{rem:necessary}` — `absorbingHalfKernel`,
  `absorbingHalfKernel_counterexample`,
  `HasEventualPositiveDensity.forall_pair_exists_mutualAbsCont`, and
  `twoStepUnitIntervalKernel_strict_generalization`.
* `\label{cor:referencegen}` and `\label{rem:referencegen}` — `ckRefDensity`,
  `pow_apply_eq_setLIntegral_ckRefDensity`,
  `tendsto_supTVDist_and_unique_of_eventual_refDensity`,
  `tendsto_supTVDist_and_unique_of_eventual_refDensityKernel`,
  `tendsto_supTVDist_and_unique_of_eventual_ae_pos_refDensity`, and
  `tendsto_supTVDist_and_unique_of_eventual_ae_pos_refDensityKernel`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_03353

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

/-! ### Assumption `(E)` and Relation to Pointwise Mutual Equivalence -/

section EventualPositiveDensity

/-- Equivalence between indexed-union coverage `⋃_{n ≥ 1} X n = Set.univ` and pointwise membership
at some positive step `n ≥ 1`. -/
theorem iUnion_pos_nat_eq_univ_iff {α : Type*} (X : ℕ → Set α) :
    (⋃ n : {k : ℕ // 1 ≤ k}, X n.1) = Set.univ ↔ ∀ x : α, ∃ n : ℕ, 1 ≤ n ∧ x ∈ X n := by
  rw [eq_univ_iff_forall]
  refine forall_congr' fun _ ↦ ?_
  simp only [mem_iUnion, Subtype.exists]
  exact ⟨fun ⟨n, hn, hx⟩ ↦ ⟨n, hn, hx⟩, fun ⟨n, hn, hx⟩ ↦ ⟨n, hn, hx⟩⟩

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

private theorem ae_not_iff_measure_zero {μ : Measure 𝓧} {P : 𝓧 → Prop} :
    (∀ᵐ a ∂μ, ¬ P a) ↔ μ {a : 𝓧 | P a} = 0 := by
  rw [ae_iff, show {a : 𝓧 | ¬¬ P a} = {a : 𝓧 | P a} by ext a; simp]

/-- Explicit-witness form of an eventually positive transition density: for every `n ≥ 1`, `X n`
is measurable, `t n : 𝓧 → 𝓧 → ℝ≥0` is jointly measurable, `(a)` `X n ⊆ X (n + 1)` and the family
`(X n)_{n ≥ 1}` covers `𝓧`, `(b)` `t n x` is a `π`-density of `(T ^ n) x` for every `x ∈ X n`, and
`(c)` `0 < t n x y` holds `π`-almost everywhere for every `x ∈ X n`. -/
def HasEventualPositiveDensityWith (T : Kernel 𝓧 𝓧) (π : Measure 𝓧)
    (X : ℕ → Set 𝓧) (t : ℕ → 𝓧 → 𝓧 → ℝ≥0) : Prop :=
  (∀ n : ℕ, 1 ≤ n → MeasurableSet (X n)) ∧
  (∀ n : ℕ, 1 ≤ n → Measurable (Function.uncurry (t n))) ∧
  ((∀ n : ℕ, 1 ≤ n → X n ⊆ X (n + 1)) ∧ (∀ x : 𝓧, ∃ n : ℕ, 1 ≤ n ∧ x ∈ X n)) ∧
  (∀ n : ℕ, 1 ≤ n → ∀ x ∈ X n, ∀ A : Set 𝓧, MeasurableSet A →
    (T ^ n : Kernel 𝓧 𝓧) x A = ∫⁻ y in A, (t n x y : ℝ≥0∞) ∂π) ∧
  (∀ n : ℕ, 1 ≤ n → ∀ x ∈ X n, ∀ᵐ y ∂π, 0 < t n x y)

theorem hasEventualPositiveDensityWith_def (T : Kernel 𝓧 𝓧) (π : Measure 𝓧)
    (X : ℕ → Set 𝓧) (t : ℕ → 𝓧 → 𝓧 → ℝ≥0) :
    HasEventualPositiveDensityWith T π X t =
      ((∀ n : ℕ, 1 ≤ n → MeasurableSet (X n)) ∧
       (∀ n : ℕ, 1 ≤ n → Measurable (Function.uncurry (t n))) ∧
       ((∀ n : ℕ, 1 ≤ n → X n ⊆ X (n + 1)) ∧ (∀ x : 𝓧, ∃ n : ℕ, 1 ≤ n ∧ x ∈ X n)) ∧
       (∀ n : ℕ, 1 ≤ n → ∀ x ∈ X n, ∀ A : Set 𝓧, MeasurableSet A →
         (T ^ n : Kernel 𝓧 𝓧) x A = ∫⁻ y in A, (t n x y : ℝ≥0∞) ∂π) ∧
       (∀ n : ℕ, 1 ≤ n → ∀ x ∈ X n, ∀ᵐ y ∂π, 0 < t n x y)) := rfl

theorem hasEventualPositiveDensityWith_iff {T : Kernel 𝓧 𝓧} {π : Measure 𝓧}
    {X : ℕ → Set 𝓧} {t : ℕ → 𝓧 → 𝓧 → ℝ≥0} :
    HasEventualPositiveDensityWith T π X t ↔
      (∀ n : ℕ, 1 ≤ n → MeasurableSet (X n)) ∧
      (∀ n : ℕ, 1 ≤ n → Measurable (Function.uncurry (t n))) ∧
      ((∀ n : ℕ, 1 ≤ n → X n ⊆ X (n + 1)) ∧ (∀ x : 𝓧, ∃ n : ℕ, 1 ≤ n ∧ x ∈ X n)) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ x ∈ X n, ∀ A : Set 𝓧, MeasurableSet A →
        (T ^ n : Kernel 𝓧 𝓧) x A = ∫⁻ y in A, (t n x y : ℝ≥0∞) ∂π) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ x ∈ X n, ∀ᵐ y ∂π, 0 < t n x y) := Iff.rfl

/-- Eventual strictly positive transition density: there exist measurable sets `X n` and jointly
measurable `ℝ≥0`-valued densities `t n` (`n ≥ 1`) satisfying `HasEventualPositiveDensityWith`. -/
def HasEventualPositiveDensity (T : Kernel 𝓧 𝓧) (π : Measure 𝓧) : Prop :=
  ∃ X t, HasEventualPositiveDensityWith T π X t

theorem hasEventualPositiveDensity_def (T : Kernel 𝓧 𝓧) (π : Measure 𝓧) :
    HasEventualPositiveDensity T π = ∃ X t, HasEventualPositiveDensityWith T π X t := rfl

theorem hasEventualPositiveDensity_iff {T : Kernel 𝓧 𝓧} {π : Measure 𝓧} :
    HasEventualPositiveDensity T π ↔ ∃ X t, HasEventualPositiveDensityWith T π X t := Iff.rfl

/-- Equivalent formulation of `HasEventualPositiveDensityWith` expressing exhaustion via the
indexed union `(⋃ n : {k : ℕ // 1 ≤ k}, X n.1) = Set.univ`. -/
theorem hasEventualPositiveDensityWith_iff_iUnion {T : Kernel 𝓧 𝓧} {π : Measure 𝓧}
    {X : ℕ → Set 𝓧} {t : ℕ → 𝓧 → 𝓧 → ℝ≥0} :
    HasEventualPositiveDensityWith T π X t ↔
      (∀ n : ℕ, 1 ≤ n → MeasurableSet (X n)) ∧
      (∀ n : ℕ, 1 ≤ n → Measurable (Function.uncurry (t n))) ∧
      ((∀ n : ℕ, 1 ≤ n → X n ⊆ X (n + 1)) ∧ (⋃ n : {k : ℕ // 1 ≤ k}, X n.1) = Set.univ) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ x ∈ X n, ∀ A : Set 𝓧, MeasurableSet A →
        (T ^ n : Kernel 𝓧 𝓧) x A = ∫⁻ y in A, (t n x y : ℝ≥0∞) ∂π) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ x ∈ X n, ∀ᵐ y ∂π, 0 < t n x y) := by
  rw [hasEventualPositiveDensityWith_iff, iUnion_pos_nat_eq_univ_iff]

theorem HasEventualPositiveDensityWith.measurableSet_X {T : Kernel 𝓧 𝓧} {π : Measure 𝓧}
    {X : ℕ → Set 𝓧} {t : ℕ → 𝓧 → 𝓧 → ℝ≥0}
    (hE : HasEventualPositiveDensityWith T π X t) {n : ℕ} (hn : 1 ≤ n) :
    MeasurableSet (X n) := hE.1 n hn

theorem HasEventualPositiveDensityWith.measurable_t {T : Kernel 𝓧 𝓧} {π : Measure 𝓧}
    {X : ℕ → Set 𝓧} {t : ℕ → 𝓧 → 𝓧 → ℝ≥0}
    (hE : HasEventualPositiveDensityWith T π X t) {n : ℕ} (hn : 1 ≤ n) :
    Measurable (Function.uncurry (t n)) := hE.2.1 n hn

theorem HasEventualPositiveDensityWith.subset_succ {T : Kernel 𝓧 𝓧} {π : Measure 𝓧}
    {X : ℕ → Set 𝓧} {t : ℕ → 𝓧 → 𝓧 → ℝ≥0}
    (hE : HasEventualPositiveDensityWith T π X t) {n : ℕ} (hn : 1 ≤ n) :
    X n ⊆ X (n + 1) := hE.2.2.1.1 n hn

theorem HasEventualPositiveDensityWith.subset_of_le {T : Kernel 𝓧 𝓧} {π : Measure 𝓧}
    {X : ℕ → Set 𝓧} {t : ℕ → 𝓧 → 𝓧 → ℝ≥0}
    (hE : HasEventualPositiveDensityWith T π X t) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    X m ⊆ X n := by
  induction n, hmn using Nat.le_induction with
  | base => exact Subset.rfl
  | succ k hmk ih => exact ih.trans (hE.subset_succ (hm.trans hmk))

theorem HasEventualPositiveDensityWith.exists_mem {T : Kernel 𝓧 𝓧} {π : Measure 𝓧}
    {X : ℕ → Set 𝓧} {t : ℕ → 𝓧 → 𝓧 → ℝ≥0}
    (hE : HasEventualPositiveDensityWith T π X t) (x : 𝓧) :
    ∃ n : ℕ, 1 ≤ n ∧ x ∈ X n := hE.2.2.1.2 x

theorem HasEventualPositiveDensityWith.iUnion_eq_univ {T : Kernel 𝓧 𝓧} {π : Measure 𝓧}
    {X : ℕ → Set 𝓧} {t : ℕ → 𝓧 → 𝓧 → ℝ≥0}
    (hE : HasEventualPositiveDensityWith T π X t) :
    (⋃ n : {k : ℕ // 1 ≤ k}, X n.1) = Set.univ :=
  (iUnion_pos_nat_eq_univ_iff X).mpr hE.exists_mem

theorem HasEventualPositiveDensityWith.pow_apply_eq {T : Kernel 𝓧 𝓧} {π : Measure 𝓧}
    {X : ℕ → Set 𝓧} {t : ℕ → 𝓧 → 𝓧 → ℝ≥0}
    (hE : HasEventualPositiveDensityWith T π X t) {n : ℕ} (hn : 1 ≤ n) {x : 𝓧} (hx : x ∈ X n)
    {A : Set 𝓧} (hA : MeasurableSet A) :
    (T ^ n : Kernel 𝓧 𝓧) x A = ∫⁻ y in A, (t n x y : ℝ≥0∞) ∂π :=
  hE.2.2.2.1 n hn x hx A hA

theorem HasEventualPositiveDensityWith.ae_pos {T : Kernel 𝓧 𝓧} {π : Measure 𝓧}
    {X : ℕ → Set 𝓧} {t : ℕ → 𝓧 → 𝓧 → ℝ≥0}
    (hE : HasEventualPositiveDensityWith T π X t) {n : ℕ} (hn : 1 ≤ n) {x : 𝓧} (hx : x ∈ X n) :
    ∀ᵐ y ∂π, 0 < t n x y := hE.2.2.2.2 n hn x hx

theorem HasEventualPositiveDensityWith.hasEventualPositiveDensity {T : Kernel 𝓧 𝓧} {π : Measure 𝓧}
    {X : ℕ → Set 𝓧} {t : ℕ → 𝓧 → 𝓧 → ℝ≥0}
    (hE : HasEventualPositiveDensityWith T π X t) :
    HasEventualPositiveDensity T π := ⟨X, t, hE⟩

/-- Every state `x ∈ X n` (`n ≥ 1`) under `HasEventualPositiveDensityWith` satisfies mutual
absolute continuity `MutuallyAbsolutelyContinuous ((T ^ n) x) π`. -/
theorem HasEventualPositiveDensityWith.mutualAbsCont_of_mem {T : Kernel 𝓧 𝓧} {π : Measure 𝓧}
    {X : ℕ → Set 𝓧} {t : ℕ → 𝓧 → 𝓧 → ℝ≥0}
    (hE : HasEventualPositiveDensityWith T π X t) {n : ℕ} (hn : 1 ≤ n) {x : 𝓧} (hx : x ∈ X n) :
    MutuallyAbsolutelyContinuous ((T ^ n : Kernel 𝓧 𝓧) x) π := by
  refine ⟨Measure.AbsolutelyContinuous.mk fun A hA hπA ↦ ?_,
    Measure.AbsolutelyContinuous.mk fun A hA hTA ↦ ?_⟩
  · rw [hE.pow_apply_eq hn hx hA, setLIntegral_measure_zero _ _ hπA]
  · have htx : Measurable fun y ↦ (t n x y : ℝ≥0∞) :=
      (hE.measurable_t hn).of_uncurry_left.coe_nnreal_ennreal
    have h0 : ∫⁻ y in A, (t n x y : ℝ≥0∞) ∂π = 0 := (hE.pow_apply_eq hn hx hA).symm.trans hTA
    have hae_zero : ∀ᵐ y ∂π, y ∈ A → (t n x y : ℝ≥0∞) = 0 :=
      (ae_restrict_iff' hA).mp ((lintegral_eq_zero_iff htx).mp h0)
    have hae_notMem : ∀ᵐ y ∂π, y ∉ A := by
      filter_upwards [hae_zero, hE.ae_pos hn hx] with y hy0 hypos hyA
      exact hypos.ne' (ENNReal.coe_eq_zero.mp (hy0 hyA))
    exact ae_not_iff_measure_zero.mp hae_notMem

/-- `HasEventualPositiveDensity T π` implies that for every starting state `x : 𝓧` there is a
positive step count `n ≥ 1` with `MutuallyAbsolutelyContinuous ((T ^ n) x) π`. -/
theorem HasEventualPositiveDensity.forall_exists_mutualAbsCont {T : Kernel 𝓧 𝓧} {π : Measure 𝓧}
    (hE : HasEventualPositiveDensity T π) :
    ∀ x : 𝓧, ∃ n : ℕ, 1 ≤ n ∧ MutuallyAbsolutelyContinuous ((T ^ n : Kernel 𝓧 𝓧) x) π := by
  obtain ⟨X, t, hEt⟩ := hE
  intro x
  obtain ⟨n, hn, hx⟩ := hEt.exists_mem x
  exact ⟨n, hn, hEt.mutualAbsCont_of_mem hn hx⟩

/-- By self-improvement, under `T`-invariance of `π`, `HasEventualPositiveDensity T π` implies that
for every `x : 𝓧` there is `n₀ ≥ 1` such that `MutuallyAbsolutelyContinuous ((T ^ n) x) π` holds
for all `n ≥ n₀`. -/
theorem HasEventualPositiveDensity.forall_eventually_mutualAbsCont {T : Kernel 𝓧 𝓧}
    {π : Measure 𝓧} (hπ : T.Invariant π) (hE : HasEventualPositiveDensity T π) :
    ∀ x : 𝓧, ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ n ≥ n₀, MutuallyAbsolutelyContinuous ((T ^ n : Kernel 𝓧 𝓧) x) π :=
  eventually_mutualAbsCont_of_exists hπ hE.forall_exists_mutualAbsCont

/-- Under `T`-invariance of `π`, `HasEventualPositiveDensity T π` implies the pairwise mutual
equivalence condition: for every pair `x, y : 𝓧` there is a common step `n ≥ 1` with
`MutuallyAbsolutelyContinuous ((T ^ n) x) ((T ^ n) y)`. -/
theorem HasEventualPositiveDensity.forall_pair_exists_mutualAbsCont {T : Kernel 𝓧 𝓧}
    {π : Measure 𝓧} (hπ : T.Invariant π) (hE : HasEventualPositiveDensity T π) :
    ∀ x y : 𝓧, ∃ n : ℕ, 1 ≤ n ∧
      MutuallyAbsolutelyContinuous ((T ^ n : Kernel 𝓧 𝓧) x) ((T ^ n : Kernel 𝓧 𝓧) y) := by
  intro x y
  obtain ⟨nx, hnx, hEx⟩ := hE.forall_eventually_mutualAbsCont hπ x
  obtain ⟨ny, _, hEy⟩ := hE.forall_eventually_mutualAbsCont hπ y
  exact ⟨max nx ny, hnx.trans (le_max_left nx ny),
    (hEx _ (le_max_left nx ny)).trans (hEy _ (le_max_right nx ny)).symm⟩

private theorem mutualAbsCont_iff_lintegral_eq_one_and_zero_null {T : Kernel 𝓧 𝓧}
    [IsMarkovKernel T] {π : Measure 𝓧} [IsProbabilityMeasure π] {n : ℕ}
    {t : 𝓧 → 𝓧 → ℝ≥0} (ht : Measurable (Function.uncurry t))
    (hden : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A →
      acPart ((T ^ n : Kernel 𝓧 𝓧) x) π A = ∫⁻ y in A, (t x y : ℝ≥0∞) ∂π)
    (x : 𝓧) :
    MutuallyAbsolutelyContinuous ((T ^ n : Kernel 𝓧 𝓧) x) π ↔
      (∫⁻ y, (t x y : ℝ≥0∞) ∂π = 1) ∧ π {y : 𝓧 | t x y = 0} = 0 := by
  have h1 : (T ^ n : Kernel 𝓧 𝓧) x ≪ π ↔ ∫⁻ y, (t x y : ℝ≥0∞) ∂π = 1 := by
    rw [← singularMass_eq_zero_iff ((T ^ n : Kernel 𝓧 𝓧) x) π, singularMass_eq_univ_sub_acPart,
      probReal_univ, sub_eq_zero]
    have huniv : acPart ((T ^ n : Kernel 𝓧 𝓧) x) π Set.univ = ∫⁻ y, (t x y : ℝ≥0∞) ∂π := by
      simpa [Measure.restrict_univ] using hden x Set.univ MeasurableSet.univ
    have hle : acPart ((T ^ n : Kernel 𝓧 𝓧) x) π Set.univ ≤ 1 :=
      (acPart_le ((T ^ n : Kernel 𝓧 𝓧) x) π Set.univ).trans prob_le_one
    have hne_top : acPart ((T ^ n : Kernel 𝓧 𝓧) x) π Set.univ ≠ ⊤ :=
      (hle.trans_lt ENNReal.one_lt_top).ne
    rw [eq_comm, Measure.real, ← huniv]
    exact ⟨fun hreal ↦ by
        have := congrArg ENNReal.ofReal hreal
        rwa [ENNReal.ofReal_toReal hne_top, ENNReal.ofReal_one] at this,
      fun heq ↦ by simp [heq]⟩
  have h2 : π ≪ (T ^ n : Kernel 𝓧 𝓧) x ↔ π {y : 𝓧 | t x y = 0} = 0 := by
    rw [← singularMass_eq_zero_iff π ((T ^ n : Kernel 𝓧 𝓧) x),
      singularMass_target_pow_eq_real_density_eq_zero ht hden x, measureReal_eq_zero_iff]
  exact and_congr h1 h2

/-- **Converse via jointly measurable Lebesgue densities**: under `T`-invariance of `π` and
`HasJointLebesgueDensity T π`, the pointwise condition
`∀ x, ∃ n ≥ 1, MutuallyAbsolutelyContinuous ((T ^ n) x) π` implies
`HasEventualPositiveDensity T π`. -/
theorem hasEventualPositiveDensity_of_forall_exists_mutualAbsCont {T : Kernel 𝓧 𝓧}
    [IsMarkovKernel T] {π : Measure 𝓧} [IsProbabilityMeasure π]
    (hπ : T.Invariant π) (hJ : HasJointLebesgueDensity T π)
    (hmut : ∀ x : 𝓧, ∃ n : ℕ, 1 ≤ n ∧ MutuallyAbsolutelyContinuous ((T ^ n : Kernel 𝓧 𝓧) x) π) :
    HasEventualPositiveDensity T π := by
  classical
  choose t_pos ht_pos hden_pos using fun k : ℕ ↦ hJ (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  let t : ℕ → 𝓧 → 𝓧 → ℝ≥0 := fun n ↦ if n = 0 then fun _ _ ↦ 0 else t_pos (n - 1)
  have ht_eq : ∀ {n : ℕ}, 1 ≤ n → t n = t_pos (n - 1) := fun {n} hn ↦
    ite_eq_right (Nat.ne_of_gt hn)
  have ht_meas : ∀ n : ℕ, 1 ≤ n → Measurable (Function.uncurry (t n)) := fun n hn ↦ by
    rw [ht_eq hn]; exact ht_pos (n - 1)
  have ht_den : ∀ n : ℕ, 1 ≤ n → ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A →
      acPart ((T ^ n : Kernel 𝓧 𝓧) x) π A = ∫⁻ y in A, (t n x y : ℝ≥0∞) ∂π := by
    intro n hn x A hA
    rw [ht_eq hn]
    simpa only [Nat.sub_add_cancel hn] using hden_pos (n - 1) x A hA
  set X : ℕ → Set 𝓧 := fun n ↦
    {x : 𝓧 | (∫⁻ y, (t n x y : ℝ≥0∞) ∂π = 1) ∧ π {y : 𝓧 | t n x y = 0} = 0}
  have hX_char : ∀ {n : ℕ}, 1 ≤ n →
      X n = {x : 𝓧 | MutuallyAbsolutelyContinuous ((T ^ n : Kernel 𝓧 𝓧) x) π} := fun {n} hn ↦ by
    ext x
    exact (mutualAbsCont_iff_lintegral_eq_one_and_zero_null
      (ht_meas n hn) (ht_den n hn) x).symm
  have hX_meas : ∀ n : ℕ, 1 ≤ n → MeasurableSet (X n) := fun n hn ↦ by
    have hm1 : Measurable fun x : 𝓧 ↦ ∫⁻ y, (t n x y : ℝ≥0∞) ∂π :=
      (ht_meas n hn).coe_nnreal_ennreal.lintegral_prod_right
    have hm2 : Measurable fun x : 𝓧 ↦
        π (Prod.mk x ⁻¹' {q : 𝓧 × 𝓧 | t n q.1 q.2 = 0}) :=
      measurable_measure_prodMk_left ((ht_meas n hn) (measurableSet_singleton 0))
    exact (hm1 (measurableSet_singleton 1)).inter (hm2 (measurableSet_singleton 0))
  refine ⟨X, t, hX_meas, ht_meas, ⟨fun n hn ↦ ?_, fun x ↦ ?_⟩, fun n hn x hx A hA ↦ ?_,
    fun n hn x hx ↦ ?_⟩
  · rw [hX_char hn, hX_char (Nat.le_succ_of_le hn)]
    exact mutualAbsCont_pow_subset_succ hπ n
  · obtain ⟨n, hn, hx⟩ := hmut x
    refine ⟨n, hn, ?_⟩
    rw [hX_char hn]; exact hx
  · have hac : (T ^ n : Kernel 𝓧 𝓧) x ≪ π := by
      have hmem : x ∈ {z : 𝓧 | MutuallyAbsolutelyContinuous ((T ^ n : Kernel 𝓧 𝓧) z) π} :=
        hX_char hn ▸ hx
      exact hmem.1
    have hsg0 : singPart ((T ^ n : Kernel 𝓧 𝓧) x) π = 0 :=
      (Measure.singularPart_eq_zero ((T ^ n : Kernel 𝓧 𝓧) x) π).mpr hac
    conv_lhs => rw [eq_acPart_add_singPart ((T ^ n : Kernel 𝓧 𝓧) x) π, hsg0, add_zero]
    exact ht_den n hn x A hA
  · rw [ae_iff, show {y : 𝓧 | ¬ 0 < t n x y} = {y : 𝓧 | t n x y = 0} by
      ext y; simp [pos_iff_ne_zero]]
    exact hx.2

/-- **Equivalence of `(E)` with pointwise mutual equivalence under `(A)` and `(J)`**:
`HasEventualPositiveDensity T π` holds if and only if for every starting state `x : 𝓧` some
positive iterate `(T ^ n) x` (`n ≥ 1`) is mutually absolutely continuous with `π`. -/
theorem hasEventualPositiveDensity_iff_forall_exists_mutualAbsCont {T : Kernel 𝓧 𝓧}
    [IsMarkovKernel T] {π : Measure 𝓧} [IsProbabilityMeasure π]
    (hπ : T.Invariant π) (hJ : HasJointLebesgueDensity T π) :
    HasEventualPositiveDensity T π ↔
      ∀ x : 𝓧, ∃ n : ℕ, 1 ≤ n ∧ MutuallyAbsolutelyContinuous ((T ^ n : Kernel 𝓧 𝓧) x) π :=
  ⟨HasEventualPositiveDensity.forall_exists_mutualAbsCont,
    hasEventualPositiveDensity_of_forall_exists_mutualAbsCont hπ hJ⟩

/-- On a countably generated measurable space `𝓧`,
`∀ x, ∃ n ≥ 1, MutuallyAbsolutelyContinuous ((T ^ n) x) π` implies
`HasEventualPositiveDensity T π` under `T`-invariance of `π`. -/
theorem hasEventualPositiveDensity_of_forall_exists_mutualAbsCont_of_countablyGenerated
    {T : Kernel 𝓧 𝓧} [IsMarkovKernel T] {π : Measure 𝓧} [IsProbabilityMeasure π]
    [MeasurableSpace.CountablyGenerated 𝓧] (hπ : T.Invariant π)
    (hmut : ∀ x : 𝓧, ∃ n : ℕ, 1 ≤ n ∧ MutuallyAbsolutelyContinuous ((T ^ n : Kernel 𝓧 𝓧) x) π) :
    HasEventualPositiveDensity T π :=
  hasEventualPositiveDensity_of_forall_exists_mutualAbsCont hπ
    (hasJointLebesgueDensity_of_countablyGenerated T π) hmut

/-- On a countably generated measurable space `𝓧`, `HasEventualPositiveDensity T π` is equivalent
to `∀ x, ∃ n ≥ 1, MutuallyAbsolutelyContinuous ((T ^ n) x) π` under `T`-invariance of `π`. -/
theorem hasEventualPositiveDensity_iff_forall_exists_mutualAbsCont_of_countablyGenerated
    {T : Kernel 𝓧 𝓧} [IsMarkovKernel T] {π : Measure 𝓧} [IsProbabilityMeasure π]
    [MeasurableSpace.CountablyGenerated 𝓧] (hπ : T.Invariant π) :
    HasEventualPositiveDensity T π ↔
      ∀ x : 𝓧, ∃ n : ℕ, 1 ≤ n ∧ MutuallyAbsolutelyContinuous ((T ^ n : Kernel 𝓧 𝓧) x) π :=
  hasEventualPositiveDensity_iff_forall_exists_mutualAbsCont hπ
    (hasJointLebesgueDensity_of_countablyGenerated T π)

/-- Direct convergence and uniqueness from the informal mutual-equivalence condition under `(A)`
and `(J)`, deduced directly from asymptotic equivalence with the target. -/
theorem tendsto_supTVDist_and_unique_of_forall_exists_mutualAbsCont {T : Kernel 𝓧 𝓧}
    [IsMarkovKernel T] {π : Measure 𝓧} [IsProbabilityMeasure π]
    (hπ : T.Invariant π) (hJ : HasJointLebesgueDensity T π)
    (hmut : ∀ x : 𝓧, ∃ n : ℕ, 1 ≤ n ∧ MutuallyAbsolutelyContinuous ((T ^ n : Kernel 𝓧 𝓧) x) π) :
    (∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π) atTop (𝓝 0)) ∧
    (∀ π' : Measure 𝓧, IsProbabilityMeasure π' → T.Invariant π' → π' = π) := by
  have hS : HasAsymptoticAbsCont T π :=
    hasAsymptoticAbsCont_of_forall_exists_ac hπ fun x ↦
      let ⟨n, _, hx⟩ := hmut x; ⟨n, hx.1⟩
  have hL : HasAsymptoticDomination T π :=
    hasAsymptoticDomination_of_ae_exists_ac hπ (Eventually.of_forall fun x ↦
      let ⟨n, _, hx⟩ := hmut x; ⟨n, hx.2⟩)
  exact tendsto_supTVDist_and_unique_of_asymptotic_equivalence hπ hJ hS hL

/-- Countably generated specialization of
`tendsto_supTVDist_and_unique_of_forall_exists_mutualAbsCont`. -/
theorem tendsto_supTVDist_and_unique_of_forall_exists_mutualAbsCont_of_countablyGenerated
    {T : Kernel 𝓧 𝓧} [IsMarkovKernel T] {π : Measure 𝓧} [IsProbabilityMeasure π]
    [MeasurableSpace.CountablyGenerated 𝓧] (hπ : T.Invariant π)
    (hmut : ∀ x : 𝓧, ∃ n : ℕ, 1 ≤ n ∧ MutuallyAbsolutelyContinuous ((T ^ n : Kernel 𝓧 𝓧) x) π) :
    (∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π) atTop (𝓝 0)) ∧
    (∀ π' : Measure 𝓧, IsProbabilityMeasure π' → T.Invariant π' → π' = π) :=
  tendsto_supTVDist_and_unique_of_forall_exists_mutualAbsCont hπ
    (hasJointLebesgueDensity_of_countablyGenerated T π) hmut

end EventualPositiveDensity

/-! ### Convergence Theorem under `(A)` and `(E)` -/

section ConvergenceUnderEventualDensity

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- Continuity from below along the good sets `X n`: for any probability measure `μ`, `μ.real (X n)`
converges to `1` as `n → ∞`. -/
theorem HasEventualPositiveDensityWith.tendsto_measureReal_atTop {T : Kernel 𝓧 𝓧} {π : Measure 𝓧}
    {X : ℕ → Set 𝓧} {t : ℕ → 𝓧 → 𝓧 → ℝ≥0}
    (hE : HasEventualPositiveDensityWith T π X t) (μ : Measure 𝓧) [IsProbabilityMeasure μ] :
    Tendsto (fun n : ℕ ↦ μ.real (X n)) atTop (𝓝 1) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hmono : Monotone fun k : ℕ ↦ X (k + 1) := fun i j hij ↦
    hE.subset_of_le (Nat.succ_le_succ (Nat.zero_le i)) (Nat.add_le_add_right hij 1)
  have hiUnion : (⋃ k : ℕ, X (k + 1)) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨n, hn, hx⟩ := hE.exists_mem x
    exact ⟨n - 1, by rwa [Nat.sub_add_cancel hn]⟩
  have hmeas_lim : Tendsto (fun k : ℕ ↦ μ (X (k + 1))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, hiUnion, measure_univ] using
      tendsto_measure_iUnion_atTop (μ := μ) hmono
  simpa only [Measure.real, Function.comp_def, ENNReal.toReal_one] using
    (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hmeas_lim

/-- The residual probability mass `1 - μ.real (X n)` outside the good sets `X n` converges to `0`
for every probability measure `μ`. -/
theorem tendsto_one_sub_measureReal_eventual {T : Kernel 𝓧 𝓧} {π : Measure 𝓧}
    {X : ℕ → Set 𝓧} {t : ℕ → 𝓧 → 𝓧 → ℝ≥0}
    (hE : HasEventualPositiveDensityWith T π X t) (μ : Measure 𝓧) [IsProbabilityMeasure μ] :
    Tendsto (fun n : ℕ ↦ 1 - μ.real (X n)) atTop (𝓝 0) := by
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hE.tendsto_measureReal_atTop μ)

/-- **`(E)` implies `(P)`**: an eventually positive transition density implies the eventual
minorant-density property `HasMinorantDensity T π`. -/
theorem HasEventualPositiveDensity.hasMinorantDensity {T : Kernel 𝓧 𝓧}
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hE : HasEventualPositiveDensity T π) :
    HasMinorantDensity T π := by
  obtain ⟨X, t, hEt⟩ := hE
  intro ε hε₀ _hε₁
  have hlim := tendsto_one_sub_measureReal_eventual hEt π
  obtain ⟨N, hN_lt, hN_ge⟩ :=
    (((tendsto_order.mp hlim).2 ε hε₀).and (eventually_ge_atTop 1)).exists
  set Y : Set 𝓧 := X N
  have hY_meas : MeasurableSet Y := hEt.measurableSet_X hN_ge
  have hYc : π.real Yᶜ ≤ ε := by
    have hpart : π.real Y + π.real Yᶜ = 1 := by
      simpa using measureReal_add_measureReal_compl hY_meas (μ := π)
    linarith
  set s : 𝓧 → 𝓧 → ℝ≥0 := t N
  have hs_meas : Measurable (Function.uncurry s) := hEt.measurable_t hN_ge
  set Z : Set (𝓧 × 𝓧) := (Prod.fst ⁻¹' Y) ∩ {q : 𝓧 × 𝓧 | s q.1 q.2 = 0}
  have hZ : MeasurableSet Z :=
    (hY_meas.preimage measurable_fst).inter (hs_meas (measurableSet_singleton 0))
  have hprod_zero : (π.prod π) Z = 0 := by
    rw [Measure.prod_apply hZ]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hZ)).mpr
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.zero_apply]
    by_cases hxY : x ∈ Y
    · have hslice : Prod.mk x ⁻¹' Z = {y : 𝓧 | ¬ 0 < t N x y} := by
        ext y; simp [Z, s, hxY, pos_iff_ne_zero]
      rw [hslice]
      exact ae_iff.mp (hEt.ae_pos hN_ge hxY)
    · have hempty : Prod.mk x ⁻¹' Z = ∅ := by ext y; simp [Z, hxY]
      simp [hempty]
  set Y' : Set 𝓧 := {y : 𝓧 | π ((fun x ↦ (x, y)) ⁻¹' Z) = 0}
  have hY'_meas : MeasurableSet Y' :=
    (measurable_measure_prodMk_right hZ) (measurableSet_singleton 0)
  have hY'_ae : ∀ᵐ y ∂π, y ∈ Y' := by
    rw [Measure.prod_apply_symm hZ] at hprod_zero
    exact (lintegral_eq_zero_iff (measurable_measure_prodMk_right hZ)).mp hprod_zero
  have hY'c : π.real Y'ᶜ ≤ ε := by
    have hnull : π Y'ᶜ = 0 := ae_iff.mp hY'_ae
    rw [Measure.real, hnull, ENNReal.toReal_zero]
    exact hε₀.le
  refine ⟨N, hN_ge, Y, Y', hY_meas, hY'_meas, s, hs_meas, hYc, hY'c,
    fun x hxY A hA ↦ (hEt.pow_apply_eq hN_ge hxY hA).symm.le, fun y hyY' ↦ ?_⟩
  have h0 : π {x ∈ Y | s x y = 0} = 0 := hyY'
  rw [Measure.real, h0, ENNReal.toReal_zero]
  exact hε₀.le

/-- **Quantitative singular-mass bound**: at every positive step `n ≥ 1` and initial probability
measure `μ`, the singular mass of `(T ^ n) ∘ₘ μ` with respect to `π` is bounded above by the
initial probability mass `1 - μ.real (X n)` outside `X n`. -/
theorem singularMass_comp_pow_le_one_sub_measureReal {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π]
    {X : ℕ → Set 𝓧} {t : ℕ → 𝓧 → 𝓧 → ℝ≥0}
    (hE : HasEventualPositiveDensityWith T π X t)
    (μ : Measure 𝓧) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) :
    singularMass ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π ≤ 1 - μ.real (X n) := by
  set β : Measure 𝓧 := (T ^ n : Kernel 𝓧 𝓧) ∘ₘ (μ.restrict (X n))
  have hβ_le : β ≤ (T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ := Measure.le_iff.mpr fun A hA ↦ by
    rw [Measure.bind_apply hA (T ^ n : Kernel 𝓧 𝓧).aemeasurable,
      Measure.bind_apply hA (T ^ n : Kernel 𝓧 𝓧).aemeasurable]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  have hβ_wd : β = π.withDensity (fun y ↦ ∫⁻ x in X n, (t n x y : ℝ≥0∞) ∂μ) := by
    ext A hA
    rw [Measure.bind_apply hA (T ^ n : Kernel 𝓧 𝓧).aemeasurable, withDensity_apply _ hA]
    calc
      ∫⁻ x in X n, (T ^ n : Kernel 𝓧 𝓧) x A ∂μ
          = ∫⁻ x in X n, (∫⁻ y in A, (t n x y : ℝ≥0∞) ∂π) ∂μ :=
        setLIntegral_congr_fun (hE.measurableSet_X hn) fun x hx ↦ hE.pow_apply_eq hn hx hA
      _ = ∫⁻ y in A, (∫⁻ x in X n, (t n x y : ℝ≥0∞) ∂μ) ∂π :=
        lintegral_lintegral_swap (hE.measurable_t hn).coe_nnreal_ennreal.aemeasurable
  have hβ_ac : β ≪ π := by
    rw [hβ_wd]
    exact withDensity_absolutelyContinuous π _
  have hβ_univ : β.real Set.univ = μ.real (X n) := by
    rw [Measure.real, Measure.bind_apply MeasurableSet.univ (T ^ n : Kernel 𝓧 𝓧).aemeasurable]
    simp [Measure.real]
  have hsup : β.real Set.univ ≤
      sSup (singularMassAdmissible ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π) :=
    le_csSup (bddAbove_singularMassAdmissible _ _) ⟨β, ⟨hβ_le, hβ_ac⟩, rfl⟩
  rw [singularMass_def, probReal_univ]
  linarith

/-- **`(E)` implies `(S)` at every initial probability measure `μ`**. -/
theorem HasEventualPositiveDensity.hasAsymptoticAbsContAt {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hE : HasEventualPositiveDensity T π)
    (μ : Measure 𝓧) [IsProbabilityMeasure μ] :
    HasAsymptoticAbsContAt T π μ := by
  obtain ⟨X, t, hEt⟩ := hE
  rw [hasAsymptoticAbsContAt_iff]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ singularMass_nonneg _ _)
    ((eventually_ge_atTop 1).mono fun n hn ↦ singularMass_comp_pow_le_one_sub_measureReal hEt μ hn)
    (tendsto_one_sub_measureReal_eventual hEt μ)

/-- **`(E)` implies `(S)`**: pointwise asymptotic absolute continuity holds at every starting
state `x : 𝓧`. -/
theorem HasEventualPositiveDensity.hasAsymptoticAbsCont {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hE : HasEventualPositiveDensity T π) :
    HasAsymptoticAbsCont T π :=
  hasAsymptoticAbsCont_iff_forall_dirac.mpr fun x ↦ hE.hasAsymptoticAbsContAt (Measure.dirac x)

/-- **`(E)` implies `(L)`**: under `T`-invariance of `π`, `HasEventualPositiveDensity T π` implies
`HasAsymptoticDomination T π`. -/
theorem HasEventualPositiveDensity.hasAsymptoticDomination {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π)
    (hE : HasEventualPositiveDensity T π) :
    HasAsymptoticDomination T π :=
  hasAsymptoticDomination_of_ae_exists_ac hπ (Eventually.of_forall fun x ↦
    let ⟨n, _, hx⟩ := hE.forall_exists_mutualAbsCont x; ⟨n, hx.2⟩)

/-- **Convergence under a strictly positive density after finitely many steps**: if `π` is an
invariant probability measure of a Markov kernel `T` satisfying `HasEventualPositiveDensity T π`,
then `(T ^ n) ∘ₘ μ` converges in supremum total variation distance to `π` for every initial
probability measure `μ`, and `π` is the unique invariant probability measure of `T`. -/
theorem tendsto_supTVDist_and_unique_of_hasEventualPositiveDensity {T : Kernel 𝓧 𝓧}
    [IsMarkovKernel T] {π : Measure 𝓧} [IsProbabilityMeasure π]
    (hπ : T.Invariant π) (hE : HasEventualPositiveDensity T π) :
    (∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π) atTop (𝓝 0)) ∧
    (∀ π' : Measure 𝓧, IsProbabilityMeasure π' → T.Invariant π' → π' = π) :=
  tendsto_supTVDist_and_unique_of_PS hπ hE.hasMinorantDensity hE.hasAsymptoticAbsCont

/-- Total-variation convergence from any initial probability measure `μ` under `(A)` and `(E)`. -/
theorem tendsto_supTVDist_of_hasEventualPositiveDensity {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π)
    (hE : HasEventualPositiveDensity T π) (μ : Measure 𝓧) [IsProbabilityMeasure μ] :
    Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π) atTop (𝓝 0) :=
  (tendsto_supTVDist_and_unique_of_hasEventualPositiveDensity hπ hE).1 μ inferInstance

/-- Pointwise total-variation convergence from every starting state `x : 𝓧` under `(A)` and `(E)`.
-/
theorem tendsto_supTVDist_dirac_of_hasEventualPositiveDensity {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π)
    (hE : HasEventualPositiveDensity T π) (x : 𝓧) :
    Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0) := by
  simpa only [Measure.dirac_bind (T ^ _ : Kernel 𝓧 𝓧).measurable x] using
    tendsto_supTVDist_of_hasEventualPositiveDensity hπ hE (Measure.dirac x)

/-- Uniqueness of the invariant probability measure `π` under `(A)` and `(E)`. -/
theorem unique_invariant_of_hasEventualPositiveDensity {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π π' : Measure 𝓧} [IsProbabilityMeasure π] [IsProbabilityMeasure π']
    (hπ : T.Invariant π) (hE : HasEventualPositiveDensity T π) (hπ' : T.Invariant π') :
    π' = π :=
  (tendsto_supTVDist_and_unique_of_hasEventualPositiveDensity hπ hE).2 π' inferInstance hπ'

end ConvergenceUnderEventualDensity

/-! ### Chapman–Kolmogorov Inheritance: `(D)` Implies `(E)` -/

section ChapmanKolmogorovInheritance

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- Chapman–Kolmogorov `ℝ≥0∞`-valued density recursion with respect to a measure `π`:
`ckDensity π t 0 _ _ = 0`, `ckDensity π t 1 x y = t x y`, and for `n ≥ 1`,
`ckDensity π t (n + 1) x y = ∫⁻ z, ckDensity π t n z y * t x z ∂π`. -/
noncomputable def ckDensity (π : Measure 𝓧) (t : 𝓧 → 𝓧 → ℝ≥0) : ℕ → 𝓧 → 𝓧 → ℝ≥0∞
  | 0, _, _ => 0
  | 1, x, y => (t x y : ℝ≥0∞)
  | n + 2, x, y => ∫⁻ z, ckDensity π t (n + 1) z y * (t x z : ℝ≥0∞) ∂π

@[simp, grind =] theorem ckDensity_zero (π : Measure 𝓧) (t : 𝓧 → 𝓧 → ℝ≥0) (x y : 𝓧) :
    ckDensity π t 0 x y = 0 := rfl

@[simp, grind =] theorem ckDensity_one (π : Measure 𝓧) (t : 𝓧 → 𝓧 → ℝ≥0) (x y : 𝓧) :
    ckDensity π t 1 x y = (t x y : ℝ≥0∞) := rfl

@[simp, grind =] theorem ckDensity_succ_succ (π : Measure 𝓧) (t : 𝓧 → 𝓧 → ℝ≥0)
    (n : ℕ) (x y : 𝓧) :
    ckDensity π t (n + 2) x y = ∫⁻ z, ckDensity π t (n + 1) z y * (t x z : ℝ≥0∞) ∂π := rfl

theorem ckDensity_def (π : Measure 𝓧) (t : 𝓧 → 𝓧 → ℝ≥0) (n : ℕ) (x y : 𝓧) :
    ckDensity π t n x y =
      match n with
      | 0 => 0
      | 1 => (t x y : ℝ≥0∞)
      | k + 2 => ∫⁻ z, ckDensity π t (k + 1) z y * (t x z : ℝ≥0∞) ∂π := by
  cases n with
  | zero => rfl
  | succ m => cases m <;> rfl

/-- Recursion formula `ckDensity π t (n + 1) x y = ∫⁻ z, ckDensity π t n z y * t x z ∂π` for every
`n ≥ 1`. -/
theorem ckDensity_succ (π : Measure 𝓧) (t : 𝓧 → 𝓧 → ℝ≥0) {n : ℕ} (hn : 1 ≤ n) (x y : 𝓧) :
    ckDensity π t (n + 1) x y = ∫⁻ z, ckDensity π t n z y * (t x z : ℝ≥0∞) ∂π := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

/-- By Tonelli's theorem, `ckDensity π t n` is jointly measurable on `𝓧 × 𝓧` for every `s`-finite
measure `π` and every `n : ℕ`. -/
@[fun_prop]
theorem measurable_ckDensity (π : Measure 𝓧) [SFinite π] {t : 𝓧 → 𝓧 → ℝ≥0}
    (ht : Measurable (Function.uncurry t)) :
    ∀ n : ℕ, Measurable (Function.uncurry (ckDensity π t n))
  | 0 => measurable_const
  | 1 => ht.coe_nnreal_ennreal
  | n + 2 => by
    have ih := measurable_ckDensity π ht (n + 1)
    have hg : Measurable fun p : (𝓧 × 𝓧) × 𝓧 ↦
        ckDensity π t (n + 1) p.2 p.1.2 * (t p.1.1 p.2 : ℝ≥0∞) := by
      have hm1 : Measurable fun p : (𝓧 × 𝓧) × 𝓧 ↦ ckDensity π t (n + 1) p.2 p.1.2 :=
        ih.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
      have hm2 : Measurable fun p : (𝓧 × 𝓧) × 𝓧 ↦ (t p.1.1 p.2 : ℝ≥0∞) :=
        ht.coe_nnreal_ennreal.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      exact hm1.mul hm2
    exact hg.lintegral_prod_right

/-- **Chapman–Kolmogorov density representation**: if `T` has jointly measurable `π`-density `t`
with respect to a sigma-finite measure `π`, then `(T ^ n) x A = ∫⁻ y in A, ckDensity π t n x y ∂π`
for every `n ≥ 1`, `x : 𝓧`, and measurable `A`. -/
theorem pow_apply_eq_setLIntegral_ckDensity {T : Kernel 𝓧 𝓧} {π : Measure 𝓧} [SigmaFinite π]
    {t : 𝓧 → 𝓧 → ℝ≥0} (ht : Measurable (Function.uncurry t))
    (hker : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A → T x A = ∫⁻ y in A, (t x y : ℝ≥0∞) ∂π)
    {n : ℕ} (hn : 1 ≤ n) (x : 𝓧) {A : Set 𝓧} (hA : MeasurableSet A) :
    (T ^ n : Kernel 𝓧 𝓧) x A = ∫⁻ y in A, ckDensity π t n x y ∂π := by
  induction n, hn using Nat.le_induction generalizing x with
  | base =>
    simpa only [pow_one, ckDensity_one] using hker x A hA
  | succ k hk ih =>
    have hpow : (T ^ (k + 1) : Kernel 𝓧 𝓧) x = (T ^ k : Kernel 𝓧 𝓧) ∘ₘ (T x) := by
      rw [ProbabilityTheory.Kernel.pow_add, pow_one, ProbabilityTheory.Kernel.comp_apply]
    have hTx : T x = π.withDensity (fun z ↦ (t x z : ℝ≥0∞)) := by
      ext B hB; rw [hker x B hB, withDensity_apply _ hB]
    have htx_meas : Measurable fun z ↦ (t x z : ℝ≥0∞) :=
      ht.of_uncurry_left.coe_nnreal_ennreal
    have hck_meas : Measurable (Function.uncurry (ckDensity π t k)) :=
      measurable_ckDensity π ht k
    have hswap : Measurable (Function.uncurry fun z y : 𝓧 ↦
        ckDensity π t k z y * (t x z : ℝ≥0∞)) :=
      hck_meas.mul (htx_meas.comp measurable_fst)
    rw [hpow, Measure.bind_apply hA (T ^ k : Kernel 𝓧 𝓧).aemeasurable, hTx,
      lintegral_withDensity_eq_lintegral_mul π htx_meas ((T ^ k : Kernel 𝓧 𝓧).measurable_coe hA)]
    calc
      ∫⁻ z, (t x z : ℝ≥0∞) * (T ^ k : Kernel 𝓧 𝓧) z A ∂π
          = ∫⁻ z, (t x z : ℝ≥0∞) * (∫⁻ y in A, ckDensity π t k z y ∂π) ∂π :=
        lintegral_congr fun z ↦ by rw [ih z]
      _ = ∫⁻ z, (∫⁻ y in A, ckDensity π t k z y * (t x z : ℝ≥0∞) ∂π) ∂π :=
        lintegral_congr fun z ↦
          (lintegral_const_mul (t x z : ℝ≥0∞) hck_meas.of_uncurry_left).symm.trans
            (lintegral_congr fun y ↦ mul_comm _ _)
      _ = ∫⁻ y in A, (∫⁻ z, ckDensity π t k z y * (t x z : ℝ≥0∞) ∂π) ∂π :=
        lintegral_lintegral_swap hswap.aemeasurable
      _ = ∫⁻ y in A, ckDensity π t (k + 1) x y ∂π :=
        setLIntegral_congr_fun hA fun y _ ↦ (ckDensity_succ π t hk x y).symm

/-- For a Markov kernel `T` with jointly measurable `π`-density `t` (`π` sigma-finite), each row
`y ↦ ckDensity π t n x y` integrates to `1` for `n ≥ 1`. -/
theorem lintegral_ckDensity_eq_one {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [SigmaFinite π] {t : 𝓧 → 𝓧 → ℝ≥0}
    (ht : Measurable (Function.uncurry t))
    (hker : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A → T x A = ∫⁻ y in A, (t x y : ℝ≥0∞) ∂π)
    {n : ℕ} (hn : 1 ≤ n) (x : 𝓧) :
    ∫⁻ y, ckDensity π t n x y ∂π = 1 := by
  simpa [Measure.restrict_univ] using
    (pow_apply_eq_setLIntegral_ckDensity ht hker hn x MeasurableSet.univ).symm.trans measure_univ

/-- For a Markov kernel `T` with jointly measurable `π`-density `t` (`π` sigma-finite), the
infinity locus `{y | ckDensity π t n x y = ⊤}` is `π`-null at every `x : 𝓧` and `n ≥ 1`. -/
theorem measure_ckDensity_eq_top {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [SigmaFinite π] {t : 𝓧 → 𝓧 → ℝ≥0}
    (ht : Measurable (Function.uncurry t))
    (hker : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A → T x A = ∫⁻ y in A, (t x y : ℝ≥0∞) ∂π)
    {n : ℕ} (hn : 1 ≤ n) (x : 𝓧) :
    π {y : 𝓧 | ckDensity π t n x y = ⊤} = 0 := by
  have hfin : ∀ᵐ y ∂π, ckDensity π t n x y < ⊤ :=
    ae_lt_top (measurable_ckDensity π ht n).of_uncurry_left
      (by rw [lintegral_ckDensity_eq_one ht hker hn x]; exact ENNReal.one_ne_top)
  rw [ae_iff] at hfin
  exact measure_mono_null (fun _ hy ↦ hy.symm.le.not_gt) hfin

/-- When `π` is a probability measure and `0 < t x y` everywhere, `0 < ckDensity π t n x y` holds
everywhere for every `n ≥ 1`. -/
theorem ckDensity_pos {π : Measure 𝓧} [IsProbabilityMeasure π] {t : 𝓧 → 𝓧 → ℝ≥0}
    (ht : Measurable (Function.uncurry t)) (hpos : ∀ x y : 𝓧, 0 < t x y)
    {n : ℕ} (hn : 1 ≤ n) (x y : 𝓧) :
    0 < ckDensity π t n x y := by
  induction n, hn using Nat.le_induction generalizing x y with
  | base =>
    rw [ckDensity_one]
    exact ENNReal.coe_pos.mpr (hpos x y)
  | succ k hk ih =>
    rw [ckDensity_succ π t hk x y]
    set g : 𝓧 → ℝ≥0∞ := fun z ↦ ckDensity π t k z y * (t x z : ℝ≥0∞)
    have hg_meas : Measurable g :=
      ((measurable_ckDensity π ht k).comp (measurable_id.prodMk measurable_const)).mul
        ht.of_uncurry_left.coe_nnreal_ennreal
    have hg_pos : ∀ z : 𝓧, 0 < g z := fun z ↦
      ENNReal.mul_pos (ih z y).ne' (ENNReal.coe_pos.mpr (hpos x z)).ne'
    by_contra hnot
    have h0 : ∫⁻ z, g z ∂π = 0 := le_antisymm (not_lt.mp hnot) zero_le
    have hae : g =ᵐ[π] 0 := (lintegral_eq_zero_iff hg_meas).mp h0
    have : NeZero π := ⟨IsProbabilityMeasure.ne_zero π⟩
    obtain ⟨z, hz⟩ := hae.exists
    exact (hg_pos z).ne' hz

/-- Finite-valued `ℝ≥0` modification of `ckDensity π t n`, replacing `⊤` on the `π`-null overflow
set by `1 : ℝ≥0`. -/
noncomputable def ckNNRealDensity (π : Measure 𝓧) (t : 𝓧 → 𝓧 → ℝ≥0)
    (n : ℕ) (x y : 𝓧) : ℝ≥0 :=
  if ckDensity π t n x y = ⊤ then 1 else (ckDensity π t n x y).toNNReal

theorem ckNNRealDensity_def (π : Measure 𝓧) (t : 𝓧 → 𝓧 → ℝ≥0) (n : ℕ) (x y : 𝓧) :
    ckNNRealDensity π t n x y =
      if ckDensity π t n x y = ⊤ then 1 else (ckDensity π t n x y).toNNReal := rfl

/-- Joint measurability of `ckNNRealDensity π t n` on `𝓧 × 𝓧` for every `s`-finite `π` and `n : ℕ`.
-/
@[fun_prop]
theorem measurable_ckNNRealDensity (π : Measure 𝓧) [SFinite π] {t : 𝓧 → 𝓧 → ℝ≥0}
    (ht : Measurable (Function.uncurry t)) (n : ℕ) :
    Measurable (Function.uncurry (ckNNRealDensity π t n)) := by
  have hm := measurable_ckDensity π ht n
  exact Measurable.ite (hm (measurableSet_singleton ⊤)) measurable_const hm.ennreal_toNNReal

/-- When `π` is a probability measure and `0 < t x y` everywhere, `0 < ckNNRealDensity π t n x y`
holds for all `n ≥ 1` and all `x, y : 𝓧`. -/
theorem ckNNRealDensity_pos {π : Measure 𝓧} [IsProbabilityMeasure π] {t : 𝓧 → 𝓧 → ℝ≥0}
    (ht : Measurable (Function.uncurry t)) (hpos : ∀ x y : 𝓧, 0 < t x y)
    {n : ℕ} (hn : 1 ≤ n) (x y : 𝓧) :
    0 < ckNNRealDensity π t n x y := by
  rw [ckNNRealDensity_def]
  split_ifs with htop
  · exact zero_lt_one
  · exact ENNReal.toNNReal_pos (ckDensity_pos ht hpos hn x y).ne' htop

/-- For a Markov kernel `T` with jointly measurable `π`-density `t` (`π` sigma-finite),
`ckNNRealDensity π t n x` is a `π`-density of `(T ^ n) x` for every `n ≥ 1` and `x : 𝓧`. -/
theorem pow_apply_eq_setLIntegral_ckNNRealDensity {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [SigmaFinite π] {t : 𝓧 → 𝓧 → ℝ≥0}
    (ht : Measurable (Function.uncurry t))
    (hker : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A → T x A = ∫⁻ y in A, (t x y : ℝ≥0∞) ∂π)
    {n : ℕ} (hn : 1 ≤ n) (x : 𝓧) {A : Set 𝓧} (hA : MeasurableSet A) :
    (T ^ n : Kernel 𝓧 𝓧) x A = ∫⁻ y in A, (ckNNRealDensity π t n x y : ℝ≥0∞) ∂π := by
  rw [pow_apply_eq_setLIntegral_ckDensity ht hker hn x hA]
  have hae : ∀ᵐ y ∂π, ckDensity π t n x y = (ckNNRealDensity π t n x y : ℝ≥0∞) := by
    have hnot_top : ∀ᵐ y ∂π, ckDensity π t n x y ≠ ⊤ := by
      rw [ae_iff, show {y : 𝓧 | ¬ ckDensity π t n x y ≠ ⊤} =
          {y : 𝓧 | ckDensity π t n x y = ⊤} by ext y; simp]
      exact measure_ckDensity_eq_top ht hker hn x
    filter_upwards [hnot_top] with y hy
    rw [ckNNRealDensity_def, ite_eq_right hy, ENNReal.coe_toNNReal hy]
  exact setLIntegral_congr_fun_ae hA (hae.mono fun _ hy _ ↦ hy)

/-- Explicit Chapman–Kolmogorov inheritance: a strictly positive transition density `t` for `T`
witnesses `HasEventualPositiveDensityWith T π (fun _ ↦ Set.univ) (ckNNRealDensity π t)`. -/
theorem hasEventualPositiveDensityWith_univ_of_hasPositiveDensity {T : Kernel 𝓧 𝓧}
    [IsMarkovKernel T] {π : Measure 𝓧} [IsProbabilityMeasure π] {t : 𝓧 → 𝓧 → ℝ≥0}
    (ht : Measurable (Function.uncurry t)) (hpos : ∀ x y : 𝓧, 0 < t x y)
    (hker : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A → T x A = ∫⁻ y in A, (t x y : ℝ≥0∞) ∂π) :
    HasEventualPositiveDensityWith T π (fun _ ↦ Set.univ) (ckNNRealDensity π t) :=
  ⟨fun _ _ ↦ MeasurableSet.univ,
   fun n _ ↦ measurable_ckNNRealDensity π ht n,
   ⟨fun _ _ ↦ Subset.rfl, fun _ ↦ ⟨1, le_rfl, trivial⟩⟩,
   fun _ hn x _ _ hA ↦ pow_apply_eq_setLIntegral_ckNNRealDensity ht hker hn x hA,
   fun _ hn x _ ↦ Eventually.of_forall fun y ↦ ckNNRealDensity_pos ht hpos hn x y⟩

/-- **`(D)` implies `(E)`**: every Markov kernel admitting an everywhere strictly positive jointly
measurable `π`-density satisfies `HasEventualPositiveDensity T π`. -/
theorem HasPositiveDensity.hasEventualPositiveDensity {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hD : HasPositiveDensity T π) :
    HasEventualPositiveDensity T π := by
  obtain ⟨t, ht, hpos, hker⟩ := hD
  exact (hasEventualPositiveDensityWith_univ_of_hasPositiveDensity ht hpos
    hker).hasEventualPositiveDensity

end ChapmanKolmogorovInheritance

/-! ### Finite-Space Non-Full-Support Counterexample and Strict Generalization -/

section FiniteNonFullSupportCounterexample

/-- Two-state Markov kernel on `Fin 2` sending `0 ↦ δ_0` and `1 ↦ (1 / 2) δ_0 + (1 / 2) δ_1`,
having non-full-support unique invariant distribution `δ_0`. -/
noncomputable def absorbingHalfKernel : Kernel (Fin 2) (Fin 2) where
  toFun x := if x = 0 then Measure.dirac 0 else uniformFin2
  measurable' := Measurable.of_discrete

theorem absorbingHalfKernel_def :
    (absorbingHalfKernel : Fin 2 → Measure (Fin 2)) =
      fun x ↦ if x = 0 then Measure.dirac 0 else uniformFin2 := rfl

@[simp, grind =] theorem absorbingHalfKernel_zero : absorbingHalfKernel 0 = Measure.dirac 0 := rfl

@[simp, grind =] theorem absorbingHalfKernel_one : absorbingHalfKernel 1 = uniformFin2 := rfl

instance instIsMarkovKernelAbsorbingHalfKernel : IsMarkovKernel absorbingHalfKernel :=
  ⟨fun x ↦ by dsimp [absorbingHalfKernel]; split_ifs <;> infer_instance⟩

/-- `Measure.dirac 0` is invariant under `absorbingHalfKernel`. -/
theorem absorbingHalfKernel_invariant_dirac_zero :
    absorbingHalfKernel.Invariant (Measure.dirac (0 : Fin 2)) := by
  change absorbingHalfKernel ∘ₘ Measure.dirac 0 = Measure.dirac 0
  rw [Measure.dirac_bind absorbingHalfKernel.measurable 0, absorbingHalfKernel_zero]

/-- State `0` is absorbing for every iterate `absorbingHalfKernel ^ n`. -/
@[simp] theorem absorbingHalfKernel_pow_zero_state (n : ℕ) :
    (absorbingHalfKernel ^ n : Kernel (Fin 2) (Fin 2)) 0 = Measure.dirac 0 := by
  induction n with
  | zero => rw [pow_zero, Kernel.one_def, Kernel.id_apply]
  | succ k ih =>
    rw [Nat.add_comm k 1, ProbabilityTheory.Kernel.pow_add, pow_one,
      ProbabilityTheory.Kernel.comp_apply, ih,
      Measure.dirac_bind absorbingHalfKernel.measurable 0, absorbingHalfKernel_zero]

/-- Exact `n`-step transition law of `absorbingHalfKernel` started at `1 : Fin 2`. -/
theorem absorbingHalfKernel_pow_one_state (n : ℕ) :
    (absorbingHalfKernel ^ n : Kernel (Fin 2) (Fin 2)) 1 =
      (1 - (2 : ℝ≥0∞)⁻¹ ^ n) • Measure.dirac 0 + ((2 : ℝ≥0∞)⁻¹ ^ n) • Measure.dirac 1 := by
  induction n with
  | zero => rw [pow_zero, Kernel.one_def, Kernel.id_apply]; simp
  | succ k ih =>
    have hstep : (absorbingHalfKernel ^ (k + 1) : Kernel (Fin 2) (Fin 2)) 1 =
        absorbingHalfKernel ∘ₘ ((absorbingHalfKernel ^ k : Kernel (Fin 2) (Fin 2)) 1) := by
      rw [Nat.add_comm k 1, ProbabilityTheory.Kernel.pow_add, pow_one,
        ProbabilityTheory.Kernel.comp_apply]
    rw [hstep, ih, Measure.comp_add, Measure.comp_smul, Measure.comp_smul,
      Measure.dirac_bind absorbingHalfKernel.measurable 0,
      Measure.dirac_bind absorbingHalfKernel.measurable 1, absorbingHalfKernel_zero,
      absorbingHalfKernel_one, uniformFin2_def, smul_smul, smul_add, ← add_assoc, ← add_smul,
      pow_succ]
    congr 2
    set p : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ k
    have hp_le : p ≤ 1 := pow_le_one₀ zero_le (ENNReal.inv_le_one.mpr (by norm_num))
    have hp_ne_top : p * (2 : ℝ≥0∞)⁻¹ ≠ ⊤ :=
      ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hp_le) (by simp)
    have hdouble : p * (2 : ℝ≥0∞)⁻¹ + p * (2 : ℝ≥0∞)⁻¹ = p := by
      rw [← mul_add, ← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
    refine (ENNReal.sub_eq_of_eq_add hp_ne_top ?_).symm
    rw [add_assoc, hdouble, tsub_add_cancel_of_le hp_le]

/-- At every step `n : ℕ`, `(absorbingHalfKernel ^ n) 1 {1} = 2⁻ⁿ`. -/
@[simp] theorem absorbingHalfKernel_pow_one_singleton_one (n : ℕ) :
    (absorbingHalfKernel ^ n : Kernel (Fin 2) (Fin 2)) 1 {1} = (2 : ℝ≥0∞)⁻¹ ^ n := by
  rw [absorbingHalfKernel_pow_one_state]; simp

/-- At every step `n : ℕ`, `(absorbingHalfKernel ^ n) 1 {1} ≠ 0` whereas `(Measure.dirac 0) {1}`
is `0`. -/
theorem absorbingHalfKernel_pow_one_singleton_one_ne_zero (n : ℕ) :
    (absorbingHalfKernel ^ n : Kernel (Fin 2) (Fin 2)) 1 {1} ≠ 0 ∧
      (Measure.dirac (0 : Fin 2)) {1} = 0 :=
  ⟨by rw [absorbingHalfKernel_pow_one_singleton_one]; exact pow_ne_zero n (by simp), by simp⟩

/-- Exact total-variation distance `(1 / 2) ^ n` from `(absorbingHalfKernel ^ n) 1` to `δ_0`. -/
theorem supTVDist_absorbingHalfKernel_pow_one_dirac_zero (n : ℕ) :
    supTVDist ((absorbingHalfKernel ^ n : Kernel (Fin 2) (Fin 2)) 1) (Measure.dirac 0) =
      (1 / 2 : ℝ) ^ n := by
  set p : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ n
  have hp_le : p ≤ 1 := pow_le_one₀ zero_le (ENNReal.inv_le_one.mpr (by norm_num))
  have hp_ne_top : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp_le
  have hp_real : p.toReal = (1 / 2 : ℝ) ^ n := by
    simp [p, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have h1mp_real : (1 - p).toReal = 1 - (1 / 2 : ℝ) ^ n := by
    rw [ENNReal.toReal_sub_of_le hp_le ENNReal.one_ne_top, ENNReal.toReal_one, hp_real]
  have hreal_apply : ∀ A : Set (Fin 2),
      ((absorbingHalfKernel ^ n : Kernel (Fin 2) (Fin 2)) 1).real A =
        (1 - (1 / 2 : ℝ) ^ n) * (Measure.dirac (0 : Fin 2)).real A +
          ((1 / 2 : ℝ) ^ n) * (Measure.dirac (1 : Fin 2)).real A := fun A ↦ by
    rw [absorbingHalfKernel_pow_one_state]
    simp only [Measure.real, add_apply, smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by finiteness) (measure_ne_top _ _))
      (ENNReal.mul_ne_top hp_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, h1mp_real, hp_real]
  refine le_antisymm (supTVDist_le_iff.mpr fun A _ ↦ ?_) ?_
  · rw [hreal_apply A]
    by_cases h0 : (0 : Fin 2) ∈ A <;> by_cases h1 : (1 : Fin 2) ∈ A <;>
      simp [Measure.real, h0, h1]
  · have hge := abs_measureReal_sub_le_supTVDist
      ((absorbingHalfKernel ^ n : Kernel (Fin 2) (Fin 2)) 1) (Measure.dirac 0)
      (measurableSet_singleton (1 : Fin 2))
    rw [hreal_apply {1}] at hge
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    simpa [Measure.real, abs_of_nonneg hnn] using hge

/-- Pointwise total-variation convergence of `absorbingHalfKernel ^ n` to `Measure.dirac 0`. -/
theorem tendsto_supTVDist_absorbingHalfKernel_pointwise (x : Fin 2) :
    Tendsto (fun n : ℕ ↦
      supTVDist ((absorbingHalfKernel ^ n : Kernel (Fin 2) (Fin 2)) x) (Measure.dirac 0))
      atTop (𝓝 0) := by
  fin_cases x
  · change Tendsto (fun n : ℕ ↦
      supTVDist ((absorbingHalfKernel ^ n : Kernel (Fin 2) (Fin 2)) 0) (Measure.dirac 0))
      atTop (𝓝 0)
    simp_rw [absorbingHalfKernel_pow_zero_state, supTVDist_self]
    exact tendsto_const_nhds
  · change Tendsto (fun n : ℕ ↦
      supTVDist ((absorbingHalfKernel ^ n : Kernel (Fin 2) (Fin 2)) 1) (Measure.dirac 0))
      atTop (𝓝 0)
    simp_rw [supTVDist_absorbingHalfKernel_pow_one_dirac_zero]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- Distributional total-variation convergence `supTVDist ((absorbingHalfKernel ^ n) ∘ₘ μ) δ_0 → 0`
for every initial probability measure `μ` on `Fin 2`. -/
theorem tendsto_supTVDist_absorbingHalfKernel_dirac_zero
    (μ : Measure (Fin 2)) [IsProbabilityMeasure μ] :
    Tendsto (fun n : ℕ ↦
      supTVDist ((absorbingHalfKernel ^ n : Kernel (Fin 2) (Fin 2)) ∘ₘ μ) (Measure.dirac 0))
      atTop (𝓝 0) :=
  forall_pointwise_tendsto_supTVDist_iff_forall_prob.mp
    tendsto_supTVDist_absorbingHalfKernel_pointwise μ inferInstance

/-- `Measure.dirac 0` is the unique invariant probability measure of `absorbingHalfKernel`. -/
theorem unique_invariant_absorbingHalfKernel (π' : Measure (Fin 2)) [IsProbabilityMeasure π']
    (hπ' : absorbingHalfKernel.Invariant π') :
    π' = Measure.dirac 0 :=
  unique_invariant_of_forall_pointwise_tendsto_supTVDist
    tendsto_supTVDist_absorbingHalfKernel_pointwise hπ'

/-- `absorbingHalfKernel` violates `HasEventualPositiveDensity` with respect to its unique
invariant probability measure `Measure.dirac 0`, showing that `(E)` is sufficient but not necessary
when `π` does not have full support. -/
theorem not_hasEventualPositiveDensity_absorbingHalfKernel_dirac_zero :
    ¬ HasEventualPositiveDensity absorbingHalfKernel (Measure.dirac 0) := by
  intro hE
  obtain ⟨n, _, hmut⟩ := hE.forall_exists_mutualAbsCont 1
  obtain ⟨hne, hzero⟩ := absorbingHalfKernel_pow_one_singleton_one_ne_zero n
  exact hne (hmut.1 hzero)

/-- Summary of the two-state non-full-support counterexample: `absorbingHalfKernel` leaves `δ_0`
invariant, converges in total variation from every initial probability measure to `δ_0` as its
unique invariant law, yet violates `HasEventualPositiveDensity`. -/
theorem absorbingHalfKernel_counterexample :
    absorbingHalfKernel.Invariant (Measure.dirac 0) ∧
    (∀ μ : Measure (Fin 2), IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦
        supTVDist ((absorbingHalfKernel ^ n : Kernel (Fin 2) (Fin 2)) ∘ₘ μ) (Measure.dirac 0))
        atTop (𝓝 0)) ∧
    (∀ π' : Measure (Fin 2), IsProbabilityMeasure π' →
      absorbingHalfKernel.Invariant π' → π' = Measure.dirac 0) ∧
    (∀ n : ℕ, (absorbingHalfKernel ^ n : Kernel (Fin 2) (Fin 2)) 1 {1} = (2 : ℝ≥0∞)⁻¹ ^ n) ∧
    ¬ HasEventualPositiveDensity absorbingHalfKernel (Measure.dirac 0) :=
  ⟨absorbingHalfKernel_invariant_dirac_zero,
   fun μ hμ ↦ @tendsto_supTVDist_absorbingHalfKernel_dirac_zero μ hμ,
   fun π' hπ' inv ↦ @unique_invariant_absorbingHalfKernel π' hπ' inv,
   absorbingHalfKernel_pow_one_singleton_one,
   not_hasEventualPositiveDensity_absorbingHalfKernel_dirac_zero⟩

/-- Continuous-space Markov kernel on `Set.Icc (0 : ℝ) 1` sending `0` deterministically to `1` and
every `x ≠ 0` to `unitIntervalLebesgue`, so step `1` at `0` is purely atomic while step `2` has
strictly positive density `1` everywhere. -/
noncomputable def twoStepUnitIntervalKernel :
    Kernel (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) where
  toFun x := if x = ⟨0, by norm_num⟩ then Measure.dirac ⟨1, by norm_num⟩ else unitIntervalLebesgue
  measurable' := Measurable.ite (measurableSet_singleton _) measurable_const measurable_const

theorem twoStepUnitIntervalKernel_def :
    (twoStepUnitIntervalKernel : Set.Icc (0 : ℝ) 1 → Measure (Set.Icc (0 : ℝ) 1)) =
      fun x ↦
        if x = ⟨0, by norm_num⟩ then Measure.dirac ⟨1, by norm_num⟩ else unitIntervalLebesgue :=
  rfl

instance instIsMarkovKernelTwoStepUnitIntervalKernel : IsMarkovKernel twoStepUnitIntervalKernel :=
  ⟨fun x ↦ by dsimp [twoStepUnitIntervalKernel]; split_ifs <;> infer_instance⟩

/-- On `[0, 1]` with `unitIntervalLebesgue`, `twoStepUnitIntervalKernel` leaves
`unitIntervalLebesgue` invariant and satisfies `HasEventualPositiveDensity` (with `X 1 = {0}ᶜ` and
`X n = Set.univ` for `n ≥ 2`) while failing `HasPositiveDensity` at step `1`. -/
theorem twoStepUnitIntervalKernel_strict_generalization :
    twoStepUnitIntervalKernel.Invariant unitIntervalLebesgue ∧
    HasEventualPositiveDensity twoStepUnitIntervalKernel unitIntervalLebesgue ∧
    ¬ HasPositiveDensity twoStepUnitIntervalKernel unitIntervalLebesgue := by
  set p₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  set p₁ : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have hp₀₁ : p₁ ≠ p₀ := fun h ↦ zero_ne_one (congrArg Subtype.val h).symm
  have hTp₀ : twoStepUnitIntervalKernel p₀ = Measure.dirac p₁ := by
    change (if p₀ = p₀ then Measure.dirac p₁ else unitIntervalLebesgue) = Measure.dirac p₁
    exact ite_eq_left rfl
  have hTne : ∀ {x : Set.Icc (0 : ℝ) 1}, x ≠ p₀ →
      twoStepUnitIntervalKernel x = unitIntervalLebesgue := fun {x} hx ↦ by
    change (if x = p₀ then Measure.dirac p₁ else unitIntervalLebesgue) = unitIntervalLebesgue
    exact ite_eq_right hx
  have hinv : twoStepUnitIntervalKernel.Invariant unitIntervalLebesgue := by
    ext A hA
    rw [Measure.bind_apply hA twoStepUnitIntervalKernel.aemeasurable]
    have hae : ∀ᵐ x ∂unitIntervalLebesgue,
        twoStepUnitIntervalKernel x A = unitIntervalLebesgue A := by
      have hae_ne : ∀ᵐ x ∂unitIntervalLebesgue, x ≠ p₀ := by
        rw [ae_iff, show {x : Set.Icc (0 : ℝ) 1 | ¬ x ≠ p₀} = {p₀} by ext x; simp]
        exact measure_singleton p₀
      filter_upwards [hae_ne] with x hx
      rw [hTne hx]
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  have hpow_ge_two : ∀ {n : ℕ}, 2 ≤ n → ∀ x : Set.Icc (0 : ℝ) 1,
      (twoStepUnitIntervalKernel ^ n : Kernel _ _) x = unitIntervalLebesgue := by
    intro n hn x
    rw [(Nat.sub_add_cancel hn).symm, ProbabilityTheory.Kernel.pow_add,
      ProbabilityTheory.Kernel.comp_apply]
    have h2 : (twoStepUnitIntervalKernel ^ 2 : Kernel _ _) x = unitIntervalLebesgue := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, ProbabilityTheory.Kernel.pow_add, pow_one,
        ProbabilityTheory.Kernel.comp_apply]
      by_cases hx : x = p₀
      · rw [hx, hTp₀, Measure.dirac_bind twoStepUnitIntervalKernel.measurable p₁, hTne hp₀₁]
      · rw [hTne hx]; exact hinv
    rw [h2]; exact (hinv.pow (n - 2)).def
  refine ⟨hinv, ?_, ?_⟩
  · set X : ℕ → Set (Set.Icc (0 : ℝ) 1) := fun n ↦ if n = 1 then {p₀}ᶜ else Set.univ
    set t : ℕ → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ≥0 := fun _ _ _ ↦ 1
    refine ⟨X, t, fun n _ ↦ ?_, fun _ _ ↦ measurable_const, ⟨fun n _ ↦ ?_, fun _ ↦ ?_⟩,
      fun n hn x hx A _ ↦ ?_, fun _ _ _ _ ↦ Eventually.of_forall fun _ ↦ zero_lt_one⟩
    · dsimp [X]; split_ifs
      · exact (measurableSet_singleton p₀).compl
      · exact MeasurableSet.univ
    · dsimp [X]; split_ifs <;> [omega; exact subset_univ _; omega; exact Subset.rfl]
    · exact ⟨2, by norm_num, by simp [X]⟩
    · rcases eq_or_lt_of_le hn with rfl | hgt
      · have hx' : x ≠ p₀ := by simpa [X] using hx
        simp [pow_one, hTne hx', t]
      · simp [hpow_ge_two hgt x, t]
  · rintro ⟨t, _, _, hker⟩
    have h1 := hker p₀ {p₁} (measurableSet_singleton p₁)
    rw [hTp₀, Measure.dirac_apply_of_mem (mem_singleton p₁),
      setLIntegral_measure_zero _ _ (measure_singleton p₁)] at h1
    exact one_ne_zero h1

end FiniteNonFullSupportCounterexample

/-! ### Convergence under `(A)` and `(E)` Stated with a Reference Measure -/

section ReferenceMeasureEventualDensity

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- Reference-measure Chapman–Kolmogorov `ℝ≥0∞`-valued recursion:
`ckRefDensity lam τ 0 _ _ = 0`, `ckRefDensity lam τ 1 x y = τ x y`, and for `n ≥ 1`,
`ckRefDensity lam τ (n + 1) x y = ∫⁻ z, ckRefDensity lam τ n z y * τ x z ∂lam`. -/
noncomputable def ckRefDensity (lam : Measure 𝓧) (τ : 𝓧 → 𝓧 → ℝ≥0) : ℕ → 𝓧 → 𝓧 → ℝ≥0∞ :=
  ckDensity lam τ

theorem ckRefDensity_def (lam : Measure 𝓧) (τ : 𝓧 → 𝓧 → ℝ≥0) :
    ckRefDensity lam τ = ckDensity lam τ := rfl

@[simp, grind =] theorem ckRefDensity_zero (lam : Measure 𝓧) (τ : 𝓧 → 𝓧 → ℝ≥0) (x y : 𝓧) :
    ckRefDensity lam τ 0 x y = 0 := rfl

@[simp, grind =] theorem ckRefDensity_one (lam : Measure 𝓧) (τ : 𝓧 → 𝓧 → ℝ≥0) (x y : 𝓧) :
    ckRefDensity lam τ 1 x y = (τ x y : ℝ≥0∞) := rfl

@[simp, grind =] theorem ckRefDensity_succ_succ (lam : Measure 𝓧) (τ : 𝓧 → 𝓧 → ℝ≥0)
    (n : ℕ) (x y : 𝓧) :
    ckRefDensity lam τ (n + 2) x y =
      ∫⁻ z, ckRefDensity lam τ (n + 1) z y * (τ x z : ℝ≥0∞) ∂lam := rfl

/-- Recursion formula `ckRefDensity lam τ (n + 1) x y = ∫⁻ z, ckRefDensity lam τ n z y * τ x z ∂lam`
for every `n ≥ 1`. -/
theorem ckRefDensity_succ (lam : Measure 𝓧) (τ : 𝓧 → 𝓧 → ℝ≥0) {n : ℕ} (hn : 1 ≤ n) (x y : 𝓧) :
    ckRefDensity lam τ (n + 1) x y = ∫⁻ z, ckRefDensity lam τ n z y * (τ x z : ℝ≥0∞) ∂lam :=
  ckDensity_succ lam τ hn x y

/-- Joint measurability of `ckRefDensity lam τ n` on `𝓧 × 𝓧` for any sigma-finite reference
measure `lam` and `n : ℕ`. -/
@[fun_prop]
theorem measurable_ckRefDensity (lam : Measure 𝓧) [SigmaFinite lam] {τ : 𝓧 → 𝓧 → ℝ≥0}
    (hτ : Measurable (Function.uncurry τ)) (n : ℕ) :
    Measurable (Function.uncurry (ckRefDensity lam τ n)) :=
  measurable_ckDensity lam hτ n

/-- Reference-measure Chapman–Kolmogorov representation: for a sigma-finite measure `lam`,
`(T ^ n) x A = ∫⁻ y in A, ckRefDensity lam τ n x y ∂lam` for all `n ≥ 1`, `x : 𝓧`, and measurable
`A`. -/
theorem pow_apply_eq_setLIntegral_ckRefDensity {T : Kernel 𝓧 𝓧} {lam : Measure 𝓧}
    [SigmaFinite lam] {τ : 𝓧 → 𝓧 → ℝ≥0} (hτ : Measurable (Function.uncurry τ))
    (hker : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A → T x A = ∫⁻ y in A, (τ x y : ℝ≥0∞) ∂lam)
    {n : ℕ} (hn : 1 ≤ n) (x : 𝓧) {A : Set 𝓧} (hA : MeasurableSet A) :
    (T ^ n : Kernel 𝓧 𝓧) x A = ∫⁻ y in A, ckRefDensity lam τ n x y ∂lam :=
  pow_apply_eq_setLIntegral_ckDensity hτ hker hn x hA

/-- Specialization of `pow_apply_eq_setLIntegral_ckRefDensity` to
`ProbabilityTheory.proposalDensityKernel`. -/
theorem refDensityKernel_pow_apply_eq_setLIntegral_ckRefDensity (lam : Measure 𝓧)
    [SigmaFinite lam] (τ : 𝓧 → 𝓧 → ℝ≥0) (hτ : Measurable (Function.uncurry τ))
    (hmass : ∀ x : 𝓧, ∫⁻ y, (τ x y : ℝ≥0∞) ∂lam = 1)
    {n : ℕ} (hn : 1 ≤ n) (x : 𝓧) {A : Set 𝓧} (hA : MeasurableSet A) :
    (((ProbabilityTheory.proposalDensityKernel lam fun z w ↦ (τ z w : ℝ≥0∞)) ^ n :
        Kernel 𝓧 𝓧)) x A =
      ∫⁻ y in A, ckRefDensity lam τ n x y ∂lam := by
  let _ : IsMarkovKernel (ProbabilityTheory.proposalDensityKernel lam fun z w ↦ (τ z w : ℝ≥0∞)) :=
    ProbabilityTheory.isMarkovKernel_proposalDensityKernel lam
      (measurable_uncurry_coe_nnreal_ennreal hτ) hmass
  exact pow_apply_eq_setLIntegral_ckRefDensity hτ
    (fun z B _ ↦ ProbabilityTheory.proposalDensityKernel_apply' lam
      (measurable_uncurry_coe_nnreal_ennreal hτ) z B)
    hn x hA

private theorem mutualAbsCont_withDensity_iff_null_sets {lam : Measure 𝓧}
    {p : 𝓧 → ℝ≥0} (hp : Measurable p) {f : 𝓧 → ℝ≥0∞} (hf : Measurable f)
    {ν : Measure 𝓧} (hν : ∀ A : Set 𝓧, MeasurableSet A → ν A = ∫⁻ y in A, f y ∂lam) :
    MutuallyAbsolutelyContinuous ν (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ↔
      lam {y : 𝓧 | p y = 0 ∧ 0 < f y} = 0 ∧ lam {y : 𝓧 | 0 < p y ∧ f y = 0} = 0 := by
  set π : Measure 𝓧 := lam.withDensity fun x ↦ (p x : ℝ≥0∞)
  have h1 : ν ≪ π ↔ lam {y : 𝓧 | p y = 0 ∧ 0 < f y} = 0 := by
    refine ⟨fun hac ↦ ?_, fun hnull ↦ Measure.AbsolutelyContinuous.mk fun A hA hπA ↦ ?_⟩
    · set Zp : Set 𝓧 := {y : 𝓧 | p y = 0}
      have hZp : MeasurableSet Zp := hp (measurableSet_singleton 0)
      have hπZp : π Zp = 0 := by
        rw [withDensity_apply _ hZp]
        refine (lintegral_eq_zero_iff hp.coe_nnreal_ennreal).mpr ?_
        filter_upwards [ae_restrict_mem hZp] with y hy
        change (p y : ℝ≥0∞) = 0; exact ENNReal.coe_eq_zero.mpr hy
      have hae0 : ∀ᵐ y ∂lam, y ∈ Zp → f y = 0 :=
        (ae_restrict_iff' hZp).mp
          ((lintegral_eq_zero_iff hf).mp ((hν Zp hZp).symm.trans (hac hπZp)))
      exact ae_not_iff_measure_zero.mp
        (hae0.mono fun _ hy ⟨hpy, hfy⟩ ↦ hfy.ne' (hy hpy))
    · rw [withDensity_apply _ hA] at hπA
      have hae_p : ∀ᵐ y ∂lam, y ∈ A → (p y : ℝ≥0∞) = 0 :=
        (ae_restrict_iff' hA).mp ((lintegral_eq_zero_iff hp.coe_nnreal_ennreal).mp hπA)
      rw [hν A hA]
      refine (lintegral_eq_zero_iff hf).mpr ((ae_restrict_iff' hA).mpr ?_)
      filter_upwards [hae_p, ae_not_iff_measure_zero.mpr hnull] with y hyp hyout hyA
      have hpy : p y = 0 := ENNReal.coe_eq_zero.mp (hyp hyA)
      exact le_antisymm (not_lt.mp fun hpos ↦ hyout ⟨hpy, hpos⟩) zero_le
  have h2 : π ≪ ν ↔ lam {y : 𝓧 | 0 < p y ∧ f y = 0} = 0 := by
    refine ⟨fun hac ↦ ?_, fun hnull ↦ Measure.AbsolutelyContinuous.mk fun A hA hνA ↦ ?_⟩
    · set Zf : Set 𝓧 := {y : 𝓧 | f y = 0}
      have hZf : MeasurableSet Zf := hf (measurableSet_singleton 0)
      have hνZf : ν Zf = 0 := by
        rw [hν Zf hZf]
        exact (lintegral_eq_zero_iff hf).mpr ((ae_restrict_mem hZf).mono fun _ hy ↦ hy)
      have hae0 : ∀ᵐ y ∂lam, y ∈ Zf → (p y : ℝ≥0∞) = 0 :=
        (ae_restrict_iff' hZf).mp ((lintegral_eq_zero_iff hp.coe_nnreal_ennreal).mp
          ((withDensity_apply _ hZf).symm.trans (hac hνZf)))
      exact ae_not_iff_measure_zero.mp
        (hae0.mono fun _ hy ⟨hpy, hfy⟩ ↦ hpy.ne' (ENNReal.coe_eq_zero.mp (hy hfy)))
    · rw [hν A hA] at hνA
      have hae_f : ∀ᵐ y ∂lam, y ∈ A → f y = 0 :=
        (ae_restrict_iff' hA).mp ((lintegral_eq_zero_iff hf).mp hνA)
      rw [withDensity_apply _ hA]
      refine (lintegral_eq_zero_iff hp.coe_nnreal_ennreal).mpr ((ae_restrict_iff' hA).mpr ?_)
      filter_upwards [hae_f, ae_not_iff_measure_zero.mpr hnull] with y hyf hyout hyA
      exact ENNReal.coe_eq_zero.mpr
        (le_antisymm (not_lt.mp fun hpos ↦ hyout ⟨hpos, hyf hyA⟩) zero_le)
  exact and_congr h1 h2

/-- **Convergence after `n(x)` steps, stated with a reference measure**: for a sigma-finite
reference measure `lam`, probability density `p`, and transition density `τ` satisfying invariance
`(i)` and state-dependent eventual support matching `(ii)`, `π := lam.withDensity p` is an invariant
probability measure satisfying `HasEventualPositiveDensity T π`, is the unique `T`-invariant
probability measure, and `(T ^ n) ∘ₘ μ` converges in `supTVDist` to `π` for every initial
probability measure `μ`. -/
theorem tendsto_supTVDist_and_unique_of_eventual_refDensity {lam : Measure 𝓧} [SigmaFinite lam]
    {p : 𝓧 → ℝ≥0} (hp : Measurable p) (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂lam = 1)
    {τ : 𝓧 → 𝓧 → ℝ≥0} (hτ : Measurable (Function.uncurry τ))
    {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    (hker : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A → T x A = ∫⁻ y in A, (τ x y : ℝ≥0∞) ∂lam)
    (hi : ∀ᵐ y ∂lam, ∫⁻ x, (τ x y : ℝ≥0∞) * (p x : ℝ≥0∞) ∂lam = (p y : ℝ≥0∞))
    (hii : ∀ x : 𝓧, ∃ n : ℕ, 1 ≤ n ∧
      lam {y : 𝓧 | p y = 0 ∧ 0 < ckRefDensity lam τ n x y} = 0 ∧
      lam {y : 𝓧 | 0 < p y ∧ ckRefDensity lam τ n x y = 0} = 0) :
    IsProbabilityMeasure (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    T.Invariant (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    HasEventualPositiveDensity T (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    (∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦
        supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) (lam.withDensity fun x ↦ (p x : ℝ≥0∞)))
        atTop (𝓝 0)) ∧
    (∀ π' : Measure 𝓧, IsProbabilityMeasure π' → T.Invariant π' →
       π' = lam.withDensity fun x ↦ (p x : ℝ≥0∞)) := by
  set π : Measure 𝓧 := lam.withDensity fun x ↦ (p x : ℝ≥0∞)
  have hπ_prob : IsProbabilityMeasure π := isProbabilityMeasure_withDensity hp_int
  have hπ_inv : T.Invariant π :=
    (invariant_withDensity_iff_ae_lintegral_mul_eq hp hτ hker).mpr hi
  set X : ℕ → Set 𝓧 := fun n ↦
    {x : 𝓧 | lam {y : 𝓧 | p y = 0 ∧ 0 < ckRefDensity lam τ n x y} = 0 ∧
      lam {y : 𝓧 | 0 < p y ∧ ckRefDensity lam τ n x y = 0} = 0}
  let raw : ℕ → 𝓧 → 𝓧 → ℝ≥0∞ := fun n x y ↦
    if p y = 0 then 0 else ckRefDensity lam τ n x y / (p y : ℝ≥0∞)
  let t : ℕ → 𝓧 → 𝓧 → ℝ≥0 := fun n x y ↦
    if raw n x y = ⊤ then 1 else (raw n x y).toNNReal
  have hraw_meas : ∀ n : ℕ, Measurable (Function.uncurry (raw n)) := fun n ↦
    Measurable.ite ((hp.comp measurable_snd) (measurableSet_singleton 0)) measurable_const
      ((measurable_ckRefDensity lam hτ n).div (hp.coe_nnreal_ennreal.comp measurable_snd))
  have ht_meas : ∀ n : ℕ, 1 ≤ n → Measurable (Function.uncurry (t n)) := fun n _ ↦
    Measurable.ite ((hraw_meas n) (measurableSet_singleton ⊤)) measurable_const
      (hraw_meas n).ennreal_toNNReal
  have hX_meas : ∀ n : ℕ, 1 ≤ n → MeasurableSet (X n) := fun n _ ↦ by
    have hE₁ : MeasurableSet {q : 𝓧 × 𝓧 | p q.2 = 0 ∧ 0 < ckRefDensity lam τ n q.1 q.2} :=
      ((hp.comp measurable_snd) (measurableSet_singleton 0)).inter
        (measurableSet_lt measurable_const (measurable_ckRefDensity lam hτ n))
    have hE₂ : MeasurableSet {q : 𝓧 × 𝓧 | 0 < p q.2 ∧ ckRefDensity lam τ n q.1 q.2 = 0} :=
      (measurableSet_lt measurable_const (hp.comp measurable_snd)).inter
        ((measurable_ckRefDensity lam hτ n) (measurableSet_singleton 0))
    exact ((measurable_measure_prodMk_left hE₁) (measurableSet_singleton 0)).inter
      ((measurable_measure_prodMk_left hE₂) (measurableSet_singleton 0))
  have hX_char : ∀ {n : ℕ}, 1 ≤ n →
      X n = {x : 𝓧 | MutuallyAbsolutelyContinuous ((T ^ n : Kernel 𝓧 𝓧) x) π} := fun {n} hn ↦ by
    ext x
    exact (mutualAbsCont_withDensity_iff_null_sets hp
      (measurable_ckRefDensity lam hτ n).of_uncurry_left
      fun A hA ↦ pow_apply_eq_setLIntegral_ckRefDensity hτ hker hn x hA).symm
  have hck_ne_top : ∀ {n : ℕ}, 1 ≤ n → ∀ x : 𝓧, ∀ᵐ y ∂lam, ckRefDensity lam τ n x y ≠ ⊤ :=
     fun {n} hn x ↦ ae_not_iff_measure_zero.mpr (measure_ckDensity_eq_top hτ hker hn x)
  have hraw_ne_top_of_ck : ∀ {n : ℕ} {x y : 𝓧},
      ckRefDensity lam τ n x y ≠ ⊤ → raw n x y ≠ ⊤ := fun {n} {x} {y} hck ↦ by
    dsimp [raw]; split_ifs with hpy
    · exact ENNReal.zero_ne_top
    · exact (ENNReal.div_lt_top hck (ENNReal.coe_ne_zero.mpr hpy)).ne
  have hE : HasEventualPositiveDensity T π := by
    refine ⟨X, t, hX_meas, ht_meas, ⟨fun n hn ↦ ?_, hii⟩, fun n hn x hx A hA ↦ ?_,
      fun n hn x hx ↦ ?_⟩
    · rw [hX_char hn, hX_char (Nat.le_succ_of_le hn)]
      exact mutualAbsCont_pow_subset_succ hπ_inv n
    · rw [pow_apply_eq_setLIntegral_ckRefDensity hτ hker hn x hA]
      have htx_meas : Measurable fun y ↦ (t n x y : ℝ≥0∞) :=
        (ht_meas n hn).of_uncurry_left.coe_nnreal_ennreal
      rw [setLIntegral_withDensity_eq_setLIntegral_mul lam hp.coe_nnreal_ennreal htx_meas hA]
      refine setLIntegral_congr_fun_ae hA ?_
      filter_upwards [hck_ne_top hn x, ae_not_iff_measure_zero.mpr hx.1] with y hy_top hy_out _
      have hr_top : raw n x y ≠ ⊤ := hraw_ne_top_of_ck hy_top
      have ht_coe : (t n x y : ℝ≥0∞) = raw n x y := by
        dsimp [t]; rw [ite_eq_right hr_top, ENNReal.coe_toNNReal hr_top]
      simp only [Pi.mul_apply, ht_coe, raw]
      by_cases hpy : p y = 0
      · have hck0 : ckRefDensity lam τ n x y = 0 :=
          le_antisymm (not_lt.mp fun hpos ↦ hy_out ⟨hpy, hpos⟩) zero_le
        simp [hpy, hck0]
      · rw [ite_eq_right hpy]
        exact (ENNReal.mul_div_cancel (ENNReal.coe_ne_zero.mpr hpy) ENNReal.coe_ne_top).symm
    · rw [ae_withDensity_iff hp.coe_nnreal_ennreal]
      filter_upwards [hck_ne_top hn x, ae_not_iff_measure_zero.mpr hx.2] with y hy_top hy_pos hp_ne
      have hpy_ne : p y ≠ 0 := ENNReal.coe_ne_zero.mp hp_ne
      have hck_ne0 : ckRefDensity lam τ n x y ≠ 0 :=
        fun h0 ↦ hy_pos ⟨pos_iff_ne_zero.mpr hpy_ne, h0⟩
      have hr_top : raw n x y ≠ ⊤ := hraw_ne_top_of_ck hy_top
      have hr_pos : 0 < raw n x y := by
        dsimp [raw]; rw [ite_eq_right hpy_ne]
        exact ENNReal.div_pos hck_ne0 ENNReal.coe_ne_top
      dsimp [t]; rw [ite_eq_right hr_top]
      exact ENNReal.toNNReal_pos hr_pos.ne' hr_top
  obtain ⟨hconv, huniq⟩ := tendsto_supTVDist_and_unique_of_hasEventualPositiveDensity hπ_inv hE
  exact ⟨hπ_prob, hπ_inv, hE, hconv, huniq⟩

/-- Specialization of `tendsto_supTVDist_and_unique_of_eventual_refDensity` directly to
`ProbabilityTheory.proposalDensityKernel lam (fun x y ↦ (τ x y : ℝ≥0∞))`. -/
theorem tendsto_supTVDist_and_unique_of_eventual_refDensityKernel {lam : Measure 𝓧}
    [SigmaFinite lam] {p : 𝓧 → ℝ≥0} (hp : Measurable p)
    (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂lam = 1) {τ : 𝓧 → 𝓧 → ℝ≥0}
    (hτ : Measurable (Function.uncurry τ)) (hmass : ∀ x : 𝓧, ∫⁻ y, (τ x y : ℝ≥0∞) ∂lam = 1)
    (hi : ∀ᵐ y ∂lam, ∫⁻ x, (τ x y : ℝ≥0∞) * (p x : ℝ≥0∞) ∂lam = (p y : ℝ≥0∞))
    (hii : ∀ x : 𝓧, ∃ n : ℕ, 1 ≤ n ∧
      lam {y : 𝓧 | p y = 0 ∧ 0 < ckRefDensity lam τ n x y} = 0 ∧
      lam {y : 𝓧 | 0 < p y ∧ ckRefDensity lam τ n x y = 0} = 0) :
    IsProbabilityMeasure (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞)).Invariant
      (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    HasEventualPositiveDensity
      (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞))
      (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    (∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦
        supTVDist (((ProbabilityTheory.proposalDensityKernel lam
            fun x y ↦ (τ x y : ℝ≥0∞)) ^ n : Kernel 𝓧 𝓧) ∘ₘ μ)
          (lam.withDensity fun x ↦ (p x : ℝ≥0∞))) atTop (𝓝 0)) ∧
    (∀ π' : Measure 𝓧, IsProbabilityMeasure π' →
      (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞)).Invariant π' →
      π' = lam.withDensity fun x ↦ (p x : ℝ≥0∞)) := by
  let _ : IsMarkovKernel (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞)) :=
    ProbabilityTheory.isMarkovKernel_proposalDensityKernel lam
      (measurable_uncurry_coe_nnreal_ennreal hτ) hmass
  exact tendsto_supTVDist_and_unique_of_eventual_refDensity hp hp_int hτ
    (fun x A _ ↦ ProbabilityTheory.proposalDensityKernel_apply' lam
      (measurable_uncurry_coe_nnreal_ennreal hτ) x A)
    hi hii

/-- Almost-everywhere positive target specialization: when `0 < p y` for `lam`-almost every `y`,
eventual `lam`-almost-everywhere positivity of `ckRefDensity lam τ n x` from every state `x : 𝓧`
yields `(E)`, uniqueness of `π := lam.withDensity p`, and total-variation convergence for all `μ`.
-/
theorem tendsto_supTVDist_and_unique_of_eventual_ae_pos_refDensity {lam : Measure 𝓧}
    [SigmaFinite lam] {p : 𝓧 → ℝ≥0} (hp : Measurable p) (hp_ae : ∀ᵐ y ∂lam, 0 < p y)
    (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂lam = 1) {τ : 𝓧 → 𝓧 → ℝ≥0}
    (hτ : Measurable (Function.uncurry τ)) {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    (hker : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A → T x A = ∫⁻ y in A, (τ x y : ℝ≥0∞) ∂lam)
    (hinv : ∀ᵐ y ∂lam, ∫⁻ x, (τ x y : ℝ≥0∞) * (p x : ℝ≥0∞) ∂lam = (p y : ℝ≥0∞))
    (hpos : ∀ x : 𝓧, ∃ n : ℕ, 1 ≤ n ∧ ∀ᵐ y ∂lam, 0 < ckRefDensity lam τ n x y) :
    IsProbabilityMeasure (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    T.Invariant (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    HasEventualPositiveDensity T (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    (∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦
        supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) (lam.withDensity fun x ↦ (p x : ℝ≥0∞)))
        atTop (𝓝 0)) ∧
    (∀ π' : Measure 𝓧, IsProbabilityMeasure π' → T.Invariant π' →
      π' = lam.withDensity fun x ↦ (p x : ℝ≥0∞)) := by
  refine tendsto_supTVDist_and_unique_of_eventual_refDensity hp hp_int hτ hker hinv fun x ↦ ?_
  obtain ⟨n, hn, hτn⟩ := hpos x
  exact ⟨n, hn, ae_not_iff_measure_zero.mp (hp_ae.mono fun _ hlt hy ↦ hlt.ne' hy.1),
    ae_not_iff_measure_zero.mp (hτn.mono fun _ hlt hy ↦ hlt.ne' hy.2)⟩

/-- Specialization of `tendsto_supTVDist_and_unique_of_eventual_ae_pos_refDensity` directly to
`ProbabilityTheory.proposalDensityKernel lam (fun x y ↦ (τ x y : ℝ≥0∞))`. -/
theorem tendsto_supTVDist_and_unique_of_eventual_ae_pos_refDensityKernel {lam : Measure 𝓧}
    [SigmaFinite lam] {p : 𝓧 → ℝ≥0} (hp : Measurable p) (hp_ae : ∀ᵐ y ∂lam, 0 < p y)
    (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂lam = 1) {τ : 𝓧 → 𝓧 → ℝ≥0}
    (hτ : Measurable (Function.uncurry τ)) (hmass : ∀ x : 𝓧, ∫⁻ y, (τ x y : ℝ≥0∞) ∂lam = 1)
    (hinv : ∀ᵐ y ∂lam, ∫⁻ x, (τ x y : ℝ≥0∞) * (p x : ℝ≥0∞) ∂lam = (p y : ℝ≥0∞))
    (hpos : ∀ x : 𝓧, ∃ n : ℕ, 1 ≤ n ∧ ∀ᵐ y ∂lam, 0 < ckRefDensity lam τ n x y) :
    IsProbabilityMeasure (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞)).Invariant
      (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    HasEventualPositiveDensity
      (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞))
      (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    (∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦
        supTVDist (((ProbabilityTheory.proposalDensityKernel lam
            fun x y ↦ (τ x y : ℝ≥0∞)) ^ n : Kernel 𝓧 𝓧) ∘ₘ μ)
          (lam.withDensity fun x ↦ (p x : ℝ≥0∞))) atTop (𝓝 0)) ∧
    (∀ π' : Measure 𝓧, IsProbabilityMeasure π' →
      (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞)).Invariant π' →
      π' = lam.withDensity fun x ↦ (p x : ℝ≥0∞)) := by
  let _ : IsMarkovKernel (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞)) :=
    ProbabilityTheory.isMarkovKernel_proposalDensityKernel lam
      (measurable_uncurry_coe_nnreal_ennreal hτ) hmass
  exact tendsto_supTVDist_and_unique_of_eventual_ae_pos_refDensity hp hp_ae hp_int hτ
    (fun x A _ ↦ ProbabilityTheory.proposalDensityKernel_apply' lam
      (measurable_uncurry_coe_nnreal_ennreal hτ) x A)
    hinv hpos

/-- **Markov chains with a strictly positive transition density after finitely many steps**: when
`0 < p y` everywhere, `π := lam.withDensity p` is invariant, and from every starting point `x : 𝓧`
there is `n ≥ 1` with `0 < ckRefDensity lam τ n x y` for `lam`-almost every `y`, `π` is the unique
invariant probability measure of `T` and `supTVDist ((T ^ n) ∘ₘ μ) π → 0` for every initial
probability distribution `μ`. -/
theorem tendsto_supTVDist_and_unique_of_eventual_pos_refDensity {lam : Measure 𝓧}
    [SigmaFinite lam] {p : 𝓧 → ℝ≥0} (hp : Measurable p) (hp_pos : ∀ y : 𝓧, 0 < p y)
    (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂lam = 1) {τ : 𝓧 → 𝓧 → ℝ≥0}
    (hτ : Measurable (Function.uncurry τ)) {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    (hker : ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A → T x A = ∫⁻ y in A, (τ x y : ℝ≥0∞) ∂lam)
    (hinv : ∀ᵐ y ∂lam, ∫⁻ x, (τ x y : ℝ≥0∞) * (p x : ℝ≥0∞) ∂lam = (p y : ℝ≥0∞))
    (hpos : ∀ x : 𝓧, ∃ n : ℕ, 1 ≤ n ∧ ∀ᵐ y ∂lam, 0 < ckRefDensity lam τ n x y) :
    IsProbabilityMeasure (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    T.Invariant (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    HasEventualPositiveDensity T (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    (∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦
        supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) (lam.withDensity fun x ↦ (p x : ℝ≥0∞)))
        atTop (𝓝 0)) ∧
    (∀ π' : Measure 𝓧, IsProbabilityMeasure π' → T.Invariant π' →
      π' = lam.withDensity fun x ↦ (p x : ℝ≥0∞)) :=
  tendsto_supTVDist_and_unique_of_eventual_ae_pos_refDensity hp (Eventually.of_forall hp_pos)
    hp_int hτ hker hinv hpos

/-- Specialization of `tendsto_supTVDist_and_unique_of_eventual_pos_refDensity` directly to
`ProbabilityTheory.proposalDensityKernel lam (fun x y ↦ (τ x y : ℝ≥0∞))`. -/
theorem tendsto_supTVDist_and_unique_of_eventual_pos_refDensityKernel {lam : Measure 𝓧}
    [SigmaFinite lam] {p : 𝓧 → ℝ≥0} (hp : Measurable p) (hp_pos : ∀ y : 𝓧, 0 < p y)
    (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂lam = 1) {τ : 𝓧 → 𝓧 → ℝ≥0}
    (hτ : Measurable (Function.uncurry τ)) (hmass : ∀ x : 𝓧, ∫⁻ y, (τ x y : ℝ≥0∞) ∂lam = 1)
    (hinv : ∀ᵐ y ∂lam, ∫⁻ x, (τ x y : ℝ≥0∞) * (p x : ℝ≥0∞) ∂lam = (p y : ℝ≥0∞))
    (hpos : ∀ x : 𝓧, ∃ n : ℕ, 1 ≤ n ∧ ∀ᵐ y ∂lam, 0 < ckRefDensity lam τ n x y) :
    IsProbabilityMeasure (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞)).Invariant
      (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    HasEventualPositiveDensity
      (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞))
      (lam.withDensity fun x ↦ (p x : ℝ≥0∞)) ∧
    (∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦
        supTVDist (((ProbabilityTheory.proposalDensityKernel lam
            fun x y ↦ (τ x y : ℝ≥0∞)) ^ n : Kernel 𝓧 𝓧) ∘ₘ μ)
          (lam.withDensity fun x ↦ (p x : ℝ≥0∞))) atTop (𝓝 0)) ∧
    (∀ π' : Measure 𝓧, IsProbabilityMeasure π' →
      (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞)).Invariant π' →
      π' = lam.withDensity fun x ↦ (p x : ℝ≥0∞)) := by
  let _ : IsMarkovKernel (ProbabilityTheory.proposalDensityKernel lam fun x y ↦ (τ x y : ℝ≥0∞)) :=
    ProbabilityTheory.isMarkovKernel_proposalDensityKernel lam
      (measurable_uncurry_coe_nnreal_ennreal hτ) hmass
  exact tendsto_supTVDist_and_unique_of_eventual_pos_refDensity hp hp_pos hp_int hτ
    (fun x A _ ↦ ProbabilityTheory.proposalDensityKernel_apply' lam
      (measurable_uncurry_coe_nnreal_ennreal hτ) x A)
    hinv hpos

end ReferenceMeasureEventualDensity

end Papers.arxiv_2608_03353
