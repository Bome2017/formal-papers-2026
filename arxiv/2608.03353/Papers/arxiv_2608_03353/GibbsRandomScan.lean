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

public import Papers.arxiv_2608_03353.AtomDensityMH
public import Papers.arxiv_2608_03353.EventualDensity
public import Papers.arxiv_2608_03353.GibbsKernels

/-!
# Random-Scan Gibbs Singularity, Minorant Density, Coupon-Collector Bound, and Convergence

This module formalizes the singularity of the random-scan Gibbs sampler on atomless product spaces
(`d ≥ 2`), the sweep minorant density verifying `(P)`, both the block-minorant and coupon-collector
estimates on singular mass verifying `(S)`, total-variation convergence and uniqueness of the target
probability measure `π = p λ` for uniform and positive-weight random scans, and the zero-weight
degeneracy example, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_03353.measurableSet_gibbsCoordLine`,
  `Papers.arxiv_2608_03353.measure_pi_gibbsCoordLine_eq_zero`, and
  `Papers.arxiv_2608_03353.gibbsTarget_gibbsCoordLine_eq_zero`: measurability and nullity of the
  coordinate lines `L_i(x)` when `2 ≤ d` and every factor measure `lam j` is atomless.
* `Papers.arxiv_2608_03353.gibbsRandScanKernel_apply_compl_iUnion_gibbsCoordLine`,
  `Papers.arxiv_2608_03353.not_hasPositiveDensity_gibbsRandScanKernel`,
  `Papers.arxiv_2608_03353.not_hasAtomPlusDensity_gibbsRandScanKernel`,
  `Papers.arxiv_2608_03353.smul_gibbsCoordKernel_le_gibbsRandScanKernel_pow`,
  `Papers.arxiv_2608_03353.inv_pow_le_singularMass_gibbsRandScanKernel_pow`, and
  `Papers.arxiv_2608_03353.not_hasEventualPositiveDensity_gibbsRandScanKernel`: failure of all
  three classical density conditions `(D)`, `(M)`, and `(E)` for `gibbsRandScanKernel` when `2 ≤ d`
  and each `lam j` is atomless.
* `Papers.arxiv_2608_03353.gibbsMinorant`,
  `Papers.arxiv_2608_03353.setLIntegral_gibbsMinorant_le_gibbsRandScanKernel_pow`,
  `Papers.arxiv_2608_03353.lintegral_gibbsMinorant_eq`,
  `Papers.arxiv_2608_03353.hasMinorantDensity_gibbsRandScanKernel`,
  `Papers.arxiv_2608_03353.hasAsymptoticAbsCont_gibbsRandScanKernel`,
  `Papers.arxiv_2608_03353.singularMass_gibbsRandScanKernel_pow_comp_le`, and
  `Papers.arxiv_2608_03353.tendsto_supTVDist_and_unique_gibbsRandScanKernel`: minorant density
  `s(x, y) = d⁻ᵈ τ(x, y) / p(y)`, uniform coupon-collector bound
  `sing(T ^ n ∘ μ | π) ≤ d (1 - 1 / d) ^ n`, total-variation convergence, and uniqueness of `π`.
* `Papers.arxiv_2608_03353.gibbsWeightedMinorant`,
  `Papers.arxiv_2608_03353.hasMinorantDensity_gibbsWeightedKernel`,
  `Papers.arxiv_2608_03353.hasAsymptoticAbsCont_gibbsWeightedKernel`,
  `Papers.arxiv_2608_03353.singularMass_gibbsWeightedKernel_pow_comp_le`,
  `Papers.arxiv_2608_03353.tendsto_supTVDist_and_unique_gibbsWeightedKernel`, and
  `Papers.arxiv_2608_03353.gibbsWeighted_zeroWeight_multiple_invariant_and_not_tendsto`:
  generalisation to unequal positive selection weights `ω_i > 0` with coupon-collector bound
  `∑_i (1 - ω_i) ^ n`, together with concrete failure on `Fin 2 → Bool` for `ω = ![1, 0]`.

## Source correspondence

* `\label{thm:gibbsintro}` — `tendsto_supTVDist_and_unique_gibbsRandScanKernel`.
* `\label{lem:gibbssingular}` — `measurableSet_gibbsCoordLine`, `measure_pi_gibbsCoordLine_eq_zero`,
  `gibbsTarget_gibbsCoordLine_eq_zero`, `gibbsTarget_iUnion_gibbsCoordLine_eq_zero`,
  `gibbsRandScanKernel_apply_compl_iUnion_gibbsCoordLine`, `gibbsRandScanKernel_mutuallySingular`,
  `not_hasPositiveDensity_gibbsRandScanKernel`, `not_hasAtomPlusDensity_gibbsRandScanKernel`,
  `smul_gibbsCoordKernel_le_gibbsRandScanKernel_pow`,
  `inv_pow_le_singularMass_gibbsRandScanKernel_pow`,
  `not_absolutelyContinuous_gibbsRandScanKernel_pow`, and
  `not_hasEventualPositiveDensity_gibbsRandScanKernel`.
* `\label{cor:gibbs}`, and `\label{eq:gibbsmass}` — `gibbsMinorant`,
  `setLIntegral_gibbsMinorant_le_gibbsRandScanKernel_pow`, `lintegral_gibbsMinorant_eq`,
  `hasMinorantDensity_gibbsRandScanKernel`, `hasAsymptoticAbsCont_gibbsRandScanKernel`,
  `singularMass_gibbsRandScanKernel_pow_comp_le_of_minorant`,
  `singularMass_gibbsRandScanKernel_pow_comp_le`, and
  `tendsto_supTVDist_and_unique_gibbsRandScanKernel`.
* `\label{rem:gibbscomment}` — `gibbsWeightedMinorant`,
  `setLIntegral_gibbsWeightedMinorant_le_gibbsWeightedKernel_pow`,
  `lintegral_gibbsWeightedMinorant_eq`, `hasMinorantDensity_gibbsWeightedKernel`,
  `singularMass_gibbsWeightedKernel_pow_comp_le`, `hasAsymptoticAbsCont_gibbsWeightedKernel`,
  `tendsto_supTVDist_and_unique_gibbsWeightedKernel`, and
  `gibbsWeighted_zeroWeight_multiple_invariant_and_not_tendsto`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_03353

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

/-! ### Singularity of the Random-Scan Gibbs Kernel on Atomless Products -/

section RandomScanSingularity

variable {d : ℕ} {𝓨 : Fin d → Type*}

private theorem gibbsCoordLine_eq_univ_pi (x : ∀ j : Fin d, 𝓨 j) (i : Fin d) :
    gibbsCoordLine x i = Set.univ.pi fun j : Fin d ↦ if j = i then Set.univ else {x j} := by
  ext y
  simp only [mem_gibbsCoordLine, mem_univ_pi]
  refine ⟨fun hy j ↦ ?_, fun hy j hj ↦ ?_⟩
  · by_cases hj : j = i
    · simp [hj]
    · simp [hj, hy j hj]
  · simpa [hj] using hy j

private theorem nonempty_of_lintegral_eq_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} (hf : ∫⁻ x, f x ∂μ = 1) : Nonempty α := by
  by_contra hnot
  have : IsEmpty α := not_nonempty_iff.mp hnot
  have hzero : ∫⁻ x, f x ∂μ = 0 := by simp [Measure.eq_zero_of_isEmpty μ]
  exact zero_ne_one (hzero.symm.trans hf)

variable [∀ i, MeasurableSpace (𝓨 i)]

/-- When singletons are measurable in every coordinate space `𝓨 j`, each coordinate line
`gibbsCoordLine x i` is measurable in the product space `∀ j : Fin d, 𝓨 j`. -/
theorem measurableSet_gibbsCoordLine [∀ j, MeasurableSingletonClass (𝓨 j)]
    (x : ∀ j : Fin d, 𝓨 j) (i : Fin d) :
    MeasurableSet (gibbsCoordLine x i) := by
  rw [gibbsCoordLine_eq_univ_pi]
  refine MeasurableSet.univ_pi fun j ↦ ?_
  by_cases hj : j = i <;> simp [hj]

/-- When singletons are measurable in every coordinate space `𝓨 j`, the union of all `d` coordinate
lines through `x` is measurable. -/
theorem measurableSet_iUnion_gibbsCoordLine [∀ j, MeasurableSingletonClass (𝓨 j)]
    (x : ∀ j : Fin d, 𝓨 j) :
    MeasurableSet (⋃ i : Fin d, gibbsCoordLine x i) :=
  MeasurableSet.iUnion fun i ↦ measurableSet_gibbsCoordLine x i

/-- When `2 ≤ d` and every factor measure `lam j` is sigma-finite and atomless, every coordinate
line `gibbsCoordLine x i` has product reference measure `0`. -/
theorem measure_pi_gibbsCoordLine_eq_zero (hd : 2 ≤ d) (lam : ∀ i : Fin d, Measure (𝓨 i))
    [∀ i, SigmaFinite (lam i)] [∀ j, NullSingletonClass (lam j)]
    (x : ∀ j : Fin d, 𝓨 j) (i : Fin d) :
    (Measure.pi lam) (gibbsCoordLine x i) = 0 := by
  rw [gibbsCoordLine_eq_univ_pi, Measure.pi_pi]
  let j₀ : Fin d := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hj₀ : j₀ ≠ i := by
    intro heq
    have hval : j₀.1 = i.1 := congrArg Fin.val heq
    by_cases h0 : i.1 = 0
    · simp [j₀, h0] at hval
    · simp [j₀, h0] at hval; omega
  exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

/-- When `2 ≤ d` and every factor measure `lam j` is sigma-finite and atomless, every coordinate
line `gibbsCoordLine x i` is `gibbsTarget lam p`-null. -/
theorem gibbsTarget_gibbsCoordLine_eq_zero (hd : 2 ≤ d) (lam : ∀ i : Fin d, Measure (𝓨 i))
    [∀ i, SigmaFinite (lam i)] [∀ j, NullSingletonClass (lam j)]
    (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) (x : ∀ j : Fin d, 𝓨 j) (i : Fin d) :
    gibbsTarget lam p (gibbsCoordLine x i) = 0 :=
  withDensity_absolutelyContinuous _ _ (measure_pi_gibbsCoordLine_eq_zero hd lam x i)

/-- When `2 ≤ d` and every factor measure `lam j` is sigma-finite and atomless, the finite union
`⋃ i : Fin d, gibbsCoordLine x i` is `gibbsTarget lam p`-null. -/
theorem gibbsTarget_iUnion_gibbsCoordLine_eq_zero (hd : 2 ≤ d) (lam : ∀ i : Fin d, Measure (𝓨 i))
    [∀ i, SigmaFinite (lam i)] [∀ j, NullSingletonClass (lam j)]
    (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) (x : ∀ j : Fin d, 𝓨 j) :
    gibbsTarget lam p (⋃ i : Fin d, gibbsCoordLine x i) = 0 :=
  measure_iUnion_null fun i ↦ gibbsTarget_gibbsCoordLine_eq_zero hd lam p x i

variable (lam : ∀ i : Fin d, Measure (𝓨 i)) [∀ i, SigmaFinite (lam i)]
  (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) (hp : Measurable p) (hp_pos : ∀ x, 0 < p x)
  (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂(Measure.pi lam) = 1) (hcond : HasFullConditionals lam p)

/-- Each Gibbs coordinate kernel `P_i` at `x` assigns measure `0` to `(gibbsCoordLine x i)ᶜ`. -/
theorem gibbsCoordKernel_apply_compl_gibbsCoordLine [∀ j, MeasurableSingletonClass (𝓨 j)]
    (i : Fin d) (x : ∀ j : Fin d, 𝓨 j) :
    gibbsCoordKernel lam p hp hp_pos hp_int hcond i x (gibbsCoordLine x i)ᶜ = 0 :=
  gibbsCoordKernel_apply_eq_zero_of_disjoint lam p hp hp_pos hp_int hcond i x
    (measurableSet_gibbsCoordLine x i).compl disjoint_compl_left

/-- Each Gibbs coordinate kernel `P_i` at `x` assigns full mass `1` to `gibbsCoordLine x i`. -/
theorem gibbsCoordKernel_apply_gibbsCoordLine [∀ j, MeasurableSingletonClass (𝓨 j)]
    (i : Fin d) (x : ∀ j : Fin d, 𝓨 j) :
    gibbsCoordKernel lam p hp hp_pos hp_int hcond i x (gibbsCoordLine x i) = 1 := by
  have hsum := measure_add_measure_compl (μ := gibbsCoordKernel lam p hp hp_pos hp_int hcond i x)
    (measurableSet_gibbsCoordLine x i)
  rw [gibbsCoordKernel_apply_compl_gibbsCoordLine lam p hp hp_pos hp_int hcond i x, add_zero,
    measure_univ] at hsum
  exact hsum

/-- **Carrier of the random-scan Gibbs kernel**: `gibbsRandScanKernel ... x` is carried by the union
`⋃ i : Fin d, gibbsCoordLine x i`, assigning measure `0` to its complement. -/
theorem gibbsRandScanKernel_apply_compl_iUnion_gibbsCoordLine [NeZero d]
    [∀ j, MeasurableSingletonClass (𝓨 j)] (x : ∀ j : Fin d, 𝓨 j) :
    gibbsRandScanKernel lam p hp hp_pos hp_int hcond x (⋃ i : Fin d, gibbsCoordLine x i)ᶜ = 0 := by
  have h0 : ∀ i : Fin d,
      gibbsCoordKernel lam p hp hp_pos hp_int hcond i x
        (⋃ k : Fin d, gibbsCoordLine x k)ᶜ = 0 := fun i ↦
    gibbsCoordKernel_apply_eq_zero_of_disjoint lam p hp hp_pos hp_int hcond i x
      (measurableSet_iUnion_gibbsCoordLine x).compl
      (Set.disjoint_compl_left_iff_subset.mpr (Set.subset_iUnion _ i))
  rw [gibbsRandScanKernel_apply_set, Finset.sum_eq_zero fun i _ ↦ h0 i, mul_zero]

/-- `gibbsRandScanKernel ... x` assigns full probability `1` to `⋃ i : Fin d, gibbsCoordLine x i`.
-/
theorem gibbsRandScanKernel_apply_iUnion_gibbsCoordLine [NeZero d]
    [∀ j, MeasurableSingletonClass (𝓨 j)] (x : ∀ j : Fin d, 𝓨 j) :
    gibbsRandScanKernel lam p hp hp_pos hp_int hcond x (⋃ i : Fin d, gibbsCoordLine x i) = 1 := by
  have hsum := measure_add_measure_compl (μ := gibbsRandScanKernel lam p hp hp_pos hp_int hcond x)
    (measurableSet_iUnion_gibbsCoordLine x)
  rw [gibbsRandScanKernel_apply_compl_iUnion_gibbsCoordLine lam p hp hp_pos hp_int hcond x,
    add_zero, measure_univ] at hsum
  exact hsum

/-- **Lemma `lem:gibbssingular` (i), mutual singularity**: when `2 ≤ d` and every `lam j` is
atomless with measurable singletons, `gibbsRandScanKernel ... x ⟂ₘ gibbsTarget lam p` at every
state `x`. -/
theorem gibbsRandScanKernel_mutuallySingular [NeZero d] (hd : 2 ≤ d)
    [∀ j, MeasurableSingletonClass (𝓨 j)] [∀ j, NullSingletonClass (lam j)]
    (x : ∀ j : Fin d, 𝓨 j) :
    gibbsRandScanKernel lam p hp hp_pos hp_int hcond x ⟂ₘ gibbsTarget lam p :=
  Measure.MutuallySingular.symm ⟨⋃ i : Fin d, gibbsCoordLine x i,
    measurableSet_iUnion_gibbsCoordLine x,
    gibbsTarget_iUnion_gibbsCoordLine_eq_zero hd lam p x,
    gibbsRandScanKernel_apply_compl_iUnion_gibbsCoordLine lam p hp hp_pos hp_int hcond x⟩

/-- **Lemma `lem:gibbssingular` (i), failure of `(D)`**: when `2 ≤ d` and every `lam j` is atomless
with measurable singletons, `gibbsRandScanKernel` fails `HasPositiveDensity` with respect to
`gibbsTarget lam p`. -/
theorem not_hasPositiveDensity_gibbsRandScanKernel [NeZero d] (hd : 2 ≤ d)
    [∀ j, MeasurableSingletonClass (𝓨 j)] [∀ j, NullSingletonClass (lam j)] :
    ¬ HasPositiveDensity (gibbsRandScanKernel lam p hp hp_pos hp_int hcond)
        (gibbsTarget lam p) := by
  rintro ⟨t, -, -, hker⟩
  obtain ⟨x₀⟩ := nonempty_of_lintegral_eq_one hp_int
  set U : Set (∀ j : Fin d, 𝓨 j) := ⋃ i : Fin d, gibbsCoordLine x₀ i
  have h1 : gibbsRandScanKernel lam p hp hp_pos hp_int hcond x₀ U = 1 :=
    gibbsRandScanKernel_apply_iUnion_gibbsCoordLine lam p hp hp_pos hp_int hcond x₀
  rw [hker x₀ U (measurableSet_iUnion_gibbsCoordLine x₀),
    setLIntegral_measure_zero _ _ (gibbsTarget_iUnion_gibbsCoordLine_eq_zero hd lam p x₀)] at h1
  exact zero_ne_one h1

/-- **Lemma `lem:gibbssingular` (ii), failure of `(M)`**: when `2 ≤ d` and every `lam j` is
atomless with measurable singletons, `gibbsRandScanKernel` fails `HasAtomPlusDensity` with respect
to `gibbsTarget lam p`. -/
theorem not_hasAtomPlusDensity_gibbsRandScanKernel [NeZero d] (hd : 2 ≤ d)
    [∀ j, MeasurableSingletonClass (𝓨 j)] [∀ j, NullSingletonClass (lam j)] :
    ¬ HasAtomPlusDensity (gibbsRandScanKernel lam p hp hp_pos hp_int hcond)
        (gibbsTarget lam p) := by
  rintro ⟨k, -, hk_le, hk_eq, hk_pos, -⟩
  obtain ⟨x₀⟩ := nonempty_of_lintegral_eq_one hp_int
  set π := gibbsTarget lam p
  set U : Set (∀ j : Fin d, 𝓨 j) := ⋃ i : Fin d, gibbsCoordLine x₀ i
  have hx₀U : x₀ ∈ U := Set.mem_iUnion.mpr ⟨0, self_mem_gibbsCoordLine x₀ 0⟩
  have h1 : gibbsRandScanKernel lam p hp hp_pos hp_int hcond x₀ U = 1 :=
    gibbsRandScanKernel_apply_iUnion_gibbsCoordLine lam p hp hp_pos hp_int hcond x₀
  rw [hk_eq x₀ U (measurableSet_iUnion_gibbsCoordLine x₀),
    setLIntegral_measure_zero _ _ (gibbsTarget_iUnion_gibbsCoordLine_eq_zero hd lam p x₀),
    zero_add, indicator_of_mem hx₀U, Pi.one_apply, mul_one] at h1
  have hθ_pos : 0 < (movingProb π k x₀).toReal :=
    ENNReal.toReal_pos (hk_pos x₀).ne' (lt_of_le_of_lt (hk_le x₀) ENNReal.one_lt_top).ne
  have hr_lt : holdingProb π k x₀ < 1 := by
    rw [holdingProb_def, ← movingProb_def]; linarith
  exact (ENNReal.ofReal_lt_one.mpr hr_lt).ne h1

/-- **Constant-sequence iterate lower bound**: for every positive step count `1 ≤ n`, coordinate
`i : Fin d`, and starting state `x`, `(d ^ n)⁻¹ • P_i x ≤ (T_{\mathrm{rs}} ^ n) x`. -/
theorem smul_gibbsCoordKernel_le_gibbsRandScanKernel_pow [NeZero d] (i : Fin d) {n : ℕ}
    (hn : 1 ≤ n) (x : ∀ j : Fin d, 𝓨 j) :
    ((d : ℝ≥0∞) ^ n)⁻¹ • gibbsCoordKernel lam p hp hp_pos hp_int hcond i x ≤
      ((gibbsRandScanKernel lam p hp hp_pos hp_int hcond ^ n :
          Kernel (∀ j : Fin d, 𝓨 j) (∀ j : Fin d, 𝓨 j)) x) := by
  have : NeZero n := ⟨by omega⟩
  rw [← gibbsSeqKernel_const lam p hp hp_pos hp_int hcond i (n := n)]
  exact smul_gibbsSeqKernel_le_gibbsRandScanKernel_pow lam p hp hp_pos hp_int hcond
    (fun _ : Fin n ↦ i) x

/-- **Lemma `lem:gibbssingular` (iii), quantitative singular-mass lower bound**: when `2 ≤ d` and
every `lam j` is atomless with measurable singletons,
`(d : ℝ)⁻¹ ^ n ≤ singularMass ((gibbsRandScanKernel ... ^ n) x) (gibbsTarget lam p)` for every
`n : ℕ` and `x`. -/
theorem inv_pow_le_singularMass_gibbsRandScanKernel_pow [NeZero d] (hd : 2 ≤ d)
    [∀ j, MeasurableSingletonClass (𝓨 j)] [∀ j, NullSingletonClass (lam j)]
    (n : ℕ) (x : ∀ j : Fin d, 𝓨 j) :
    (d : ℝ)⁻¹ ^ n ≤
      singularMass ((gibbsRandScanKernel lam p hp hp_pos hp_int hcond ^ n :
          Kernel (∀ j : Fin d, 𝓨 j) (∀ j : Fin d, 𝓨 j)) x) (gibbsTarget lam p) := by
  let _ : IsProbabilityMeasure (gibbsTarget lam p) := isProbabilityMeasure_gibbsTarget hp_int
  set T := gibbsRandScanKernel lam p hp hp_pos hp_int hcond
  set L : Set (∀ j : Fin d, 𝓨 j) := gibbsCoordLine x 0
  have hL_m : MeasurableSet L := measurableSet_gibbsCoordLine x 0
  have hL_null : gibbsTarget lam p L = 0 := gibbsTarget_gibbsCoordLine_eq_zero hd lam p x 0
  refine le_trans ?_ (measureReal_le_singularMass_of_null hL_null)
  rcases eq_or_ne n 0 with rfl | hn0
  · have hxL : x ∈ L := self_mem_gibbsCoordLine x 0
    rw [pow_zero, pow_zero, Kernel.one_def, Kernel.id_apply, Measure.real,
      Measure.dirac_apply' x hL_m, indicator_of_mem hxL, Pi.one_apply, ENNReal.toReal_one]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hle := smul_gibbsCoordKernel_le_gibbsRandScanKernel_pow lam p hp hp_pos hp_int hcond 0
      hn1 x L
    rw [smul_apply, smul_eq_mul,
      gibbsCoordKernel_apply_gibbsCoordLine lam p hp hp_pos hp_int hcond 0 x, mul_one] at hle
    have hreal := ENNReal.toReal_mono (measure_ne_top ((T ^ n : Kernel _ _) x) L) hle
    rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast] at hreal
    rw [inv_pow]; exact hreal

/-- When `2 ≤ d` and every `lam j` is atomless with measurable singletons, no iterate
`(gibbsRandScanKernel ... ^ n) x` is absolutely continuous with respect to `gibbsTarget lam p`. -/
theorem not_absolutelyContinuous_gibbsRandScanKernel_pow [NeZero d] (hd : 2 ≤ d)
    [∀ j, MeasurableSingletonClass (𝓨 j)] [∀ j, NullSingletonClass (lam j)]
    (n : ℕ) (x : ∀ j : Fin d, 𝓨 j) :
    ¬ (((gibbsRandScanKernel lam p hp hp_pos hp_int hcond ^ n :
          Kernel (∀ j : Fin d, 𝓨 j) (∀ j : Fin d, 𝓨 j)) x) ≪ gibbsTarget lam p) := by
  let _ : IsProbabilityMeasure (gibbsTarget lam p) := isProbabilityMeasure_gibbsTarget hp_int
  intro hac
  have h0 : singularMass ((gibbsRandScanKernel lam p hp hp_pos hp_int hcond ^ n : Kernel _ _) x)
      (gibbsTarget lam p) = 0 := (singularMass_eq_zero_iff _ _).mpr hac
  have hlow := inv_pow_le_singularMass_gibbsRandScanKernel_pow lam p hp hp_pos hp_int hcond hd n x
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hpow_pos : 0 < (d : ℝ)⁻¹ ^ n := pow_pos (inv_pos.mpr hd_pos) n
  linarith

/-- **Lemma `lem:gibbssingular` (iii), failure of `(E)`**: when `2 ≤ d` and every `lam j` is
atomless with measurable singletons, `gibbsRandScanKernel` fails `HasEventualPositiveDensity` with
respect to `gibbsTarget lam p`. -/
theorem not_hasEventualPositiveDensity_gibbsRandScanKernel [NeZero d] (hd : 2 ≤ d)
    [∀ j, MeasurableSingletonClass (𝓨 j)] [∀ j, NullSingletonClass (lam j)] :
    ¬ HasEventualPositiveDensity (gibbsRandScanKernel lam p hp hp_pos hp_int hcond)
        (gibbsTarget lam p) := by
  intro hE
  obtain ⟨x₀⟩ := nonempty_of_lintegral_eq_one hp_int
  obtain ⟨n, -, hmut⟩ := hE.forall_exists_mutualAbsCont x₀
  exact not_absolutelyContinuous_gibbsRandScanKernel_pow lam p hp hp_pos hp_int hcond hd n x₀
    hmut.absolutelyContinuous_left

end RandomScanSingularity

/-! ### Minorant Density, Coupon-Collector Bound, and Random-Scan Convergence -/

section RandomScanConvergence

private theorem sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (M : ι → Finset α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion M, f a ≤ ∑ i ∈ s, ∑ a ∈ M i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i₀ s₀ hi₀ ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hi₀]
      have hinter_nn : 0 ≤ ∑ a ∈ M i₀ ∩ s₀.biUnion M, f a :=
        Finset.sum_nonneg fun a _ ↦ hf a
      have hunion := Finset.sum_union_inter (s₁ := M i₀) (s₂ := s₀.biUnion M) (f := f)
      linarith

private theorem tendsto_finset_sum_zero_aux {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i₀ s₀ hi₀ ih =>
      simp_rw [Finset.sum_insert hi₀]
      simpa using (hf i₀ (Finset.mem_insert_self i₀ s₀)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem coupon_collector_missing_bound {d : ℕ} (ω : Fin d → ℝ≥0)
    (hω : ∑ i : Fin d, ω i = 1) (n : ℕ) :
    (1 : ℝ) -
        (∑ cs ∈ (Finset.univ : Finset (Fin n → Fin d)).filter
            (fun cs : Fin n → Fin d ↦ Function.Surjective cs),
          ∏ k : Fin n, (ω (cs k) : ℝ)) ≤
      ∑ i : Fin d, (1 - (ω i : ℝ)) ^ n := by
  classical
  set f : (Fin n → Fin d) → ℝ := fun cs ↦ ∏ k : Fin n, (ω (cs k) : ℝ)
  have hf_nn : ∀ cs : Fin n → Fin d, 0 ≤ f cs := fun _ ↦
    Finset.prod_nonneg fun _ _ ↦ NNReal.coe_nonneg _
  have hω_real : ∑ j : Fin d, (ω j : ℝ) = 1 := by exact_mod_cast hω
  have hsum_all : ∑ cs : Fin n → Fin d, f cs = 1 := by
    have hprod := (Fintype.prod_sum (fun (_ : Fin n) (j : Fin d) ↦ (ω j : ℝ))).symm
    simpa [f, hω_real] using hprod
  have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n → Fin d)))
    (p := fun cs : Fin n → Fin d ↦ Function.Surjective cs) (f := f)
  have hdiff : (1 : ℝ) - ∑ cs ∈ Finset.univ.filter (fun cs : Fin n → Fin d ↦
      Function.Surjective cs), f cs =
      ∑ cs ∈ Finset.univ.filter (fun cs : Fin n → Fin d ↦ ¬ Function.Surjective cs), f cs := by
    linarith
  let M : Fin d → Finset (Fin n → Fin d) := fun i ↦
    Finset.univ.filter fun cs : Fin n → Fin d ↦ ∀ k : Fin n, cs k ≠ i
  have hsub : Finset.univ.filter (fun cs : Fin n → Fin d ↦ ¬ Function.Surjective cs) ⊆
      Finset.univ.biUnion M := by
    intro cs hcs
    have hnot : ¬ Function.Surjective cs := (Finset.mem_filter.mp hcs).2
    rw [Function.Surjective] at hnot
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_filter.mpr ⟨Finset.mem_univ cs, hi⟩⟩
  have hMi_eq : ∀ i : Fin d, ∑ cs ∈ M i, f cs = (1 - (ω i : ℝ)) ^ n := fun i ↦ by
    have hprod := (Fintype.prod_sum fun (_ : Fin n) (j : Fin d) ↦
      if j = i then (0 : ℝ) else (ω j : ℝ)).symm
    have hrow : ∑ j : Fin d, (if j = i then (0 : ℝ) else (ω j : ℝ)) = 1 - (ω i : ℝ) := by
      have hadd : (∑ j : Fin d, if j = i then (ω j : ℝ) else 0) +
          (∑ j : Fin d, if j = i then (0 : ℝ) else (ω j : ℝ)) = ∑ j : Fin d, (ω j : ℝ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hji : j = i <;> simp [hji]
      have hsingle : (∑ j : Fin d, if j = i then (ω j : ℝ) else 0) = (ω i : ℝ) := by simp
      linarith
    have hfilter_eq : (∑ cs : Fin n → Fin d,
        ∏ k : Fin n, (if cs k = i then (0 : ℝ) else (ω (cs k) : ℝ))) = ∑ cs ∈ M i, f cs := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n → Fin d)))
        (p := fun cs : Fin n → Fin d ↦ ∀ k : Fin n, cs k ≠ i)]
      have h1 : ∑ cs ∈ M i, ∏ k : Fin n, (if cs k = i then (0 : ℝ) else (ω (cs k) : ℝ)) =
          ∑ cs ∈ M i, f cs := by
        refine Finset.sum_congr rfl fun cs hcs ↦ Finset.prod_congr rfl fun k _ ↦ ?_
        simp [(Finset.mem_filter.mp hcs).2 k]
      have h2 : ∑ cs ∈ Finset.univ.filter (fun cs : Fin n → Fin d ↦ ¬ ∀ k : Fin n, cs k ≠ i),
          ∏ k : Fin n, (if cs k = i then (0 : ℝ) else (ω (cs k) : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun cs hcs ↦ ?_
        have hex : ∃ k : Fin n, cs k = i := by
          have h := (Finset.mem_filter.mp hcs).2; push Not at h; exact h
        obtain ⟨k₀, hk₀⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀])
      change (∑ cs ∈ M i, _) + _ = _
      rw [h1, h2, add_zero]
    rw [← hfilter_eq, hprod]
    simp [hrow]
  rw [hdiff]
  calc
    ∑ cs ∈ Finset.univ.filter (fun cs : Fin n → Fin d ↦ ¬ Function.Surjective cs), f cs
        ≤ ∑ cs ∈ Finset.univ.biUnion M, f cs :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ ↦ hf_nn a
    _ ≤ ∑ i : Fin d, ∑ cs ∈ M i, f cs := sum_biUnion_le_of_nonneg Finset.univ M hf_nn
    _ = ∑ i : Fin d, (1 - (ω i : ℝ)) ^ n := Finset.sum_congr rfl fun i _ ↦ hMi_eq i

variable {d : ℕ} {𝓨 : Fin d → Type*} [∀ i, MeasurableSpace (𝓨 i)]

/-- Minorant density `s_ω(x, y) = (∏_{i : Fin d} ω_i) τ(x, y) / p(y)` for the `d`-th iterate of
the weighted random-scan Gibbs kernel `gibbsWeightedKernel` with respect to `gibbsTarget lam p`. -/
noncomputable def gibbsWeightedMinorant (lam : ∀ i : Fin d, Measure (𝓨 i))
    (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) (ω : Fin d → ℝ≥0) (x y : ∀ j : Fin d, 𝓨 j) : ℝ≥0 :=
  (∏ i : Fin d, ω i) * gibbsSysScanDensity lam p x y / p y

theorem gibbsWeightedMinorant_def (lam : ∀ i : Fin d, Measure (𝓨 i))
    (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) (ω : Fin d → ℝ≥0) (x y : ∀ j : Fin d, 𝓨 j) :
    gibbsWeightedMinorant lam p ω x y =
      (∏ i : Fin d, ω i) * gibbsSysScanDensity lam p x y / p y := rfl

/-- Minorant density `s(x, y) = d⁻ᵈ τ(x, y) / p(y)` for the `d`-th iterate of the uniform
random-scan Gibbs kernel `gibbsRandScanKernel` with respect to `gibbsTarget lam p`. -/
noncomputable def gibbsMinorant (lam : ∀ i : Fin d, Measure (𝓨 i))
    (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) (x y : ∀ j : Fin d, 𝓨 j) : ℝ≥0 :=
  (d : ℝ≥0)⁻¹ ^ d * gibbsSysScanDensity lam p x y / p y

theorem gibbsMinorant_def (lam : ∀ i : Fin d, Measure (𝓨 i)) (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0)
    (x y : ∀ j : Fin d, 𝓨 j) :
    gibbsMinorant lam p x y = (d : ℝ≥0)⁻¹ ^ d * gibbsSysScanDensity lam p x y / p y := rfl

theorem gibbsMinorant_eq_gibbsWeightedMinorant (lam : ∀ i : Fin d, Measure (𝓨 i))
    (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) (x y : ∀ j : Fin d, 𝓨 j) :
    gibbsMinorant lam p x y = gibbsWeightedMinorant lam p (fun _ ↦ (d : ℝ≥0)⁻¹) x y := by
  simp [gibbsMinorant, gibbsWeightedMinorant]

theorem measurable_gibbsWeightedMinorant (lam : ∀ i : Fin d, Measure (𝓨 i))
    [∀ i, SigmaFinite (lam i)] {p : (∀ i : Fin d, 𝓨 i) → ℝ≥0} (hp : Measurable p)
    (ω : Fin d → ℝ≥0) :
    Measurable (Function.uncurry (gibbsWeightedMinorant lam p ω)) := by
  unfold Function.uncurry gibbsWeightedMinorant
  exact measurable_nnreal_div
    (measurable_const.mul (measurable_gibbsSysScanDensity lam hp))
    (hp.comp measurable_snd)

theorem measurable_gibbsMinorant (lam : ∀ i : Fin d, Measure (𝓨 i)) [∀ i, SigmaFinite (lam i)]
    {p : (∀ i : Fin d, 𝓨 i) → ℝ≥0} (hp : Measurable p) :
    Measurable (Function.uncurry (gibbsMinorant lam p)) := by
  unfold Function.uncurry gibbsMinorant
  exact measurable_nnreal_div
    (measurable_const.mul (measurable_gibbsSysScanDensity lam hp))
    (hp.comp measurable_snd)

theorem gibbsWeightedMinorant_pos {lam : ∀ i : Fin d, Measure (𝓨 i)} [∀ i, SigmaFinite (lam i)]
    {p : (∀ i : Fin d, 𝓨 i) → ℝ≥0} (hp : Measurable p) (hp_pos : ∀ x, 0 < p x)
    (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂(Measure.pi lam) = 1) (hcond : HasFullConditionals lam p)
    {ω : Fin d → ℝ≥0} (hω_pos : ∀ i : Fin d, 0 < ω i) (x y : ∀ j : Fin d, 𝓨 j) :
    0 < gibbsWeightedMinorant lam p ω x y :=
  div_pos (mul_pos (Finset.prod_pos fun i _ ↦ hω_pos i)
    (gibbsSysScanDensity_pos hp hp_pos hp_int hcond x y)) (hp_pos y)

theorem gibbsMinorant_pos [NeZero d] {lam : ∀ i : Fin d, Measure (𝓨 i)} [∀ i, SigmaFinite (lam i)]
    {p : (∀ i : Fin d, 𝓨 i) → ℝ≥0} (hp : Measurable p) (hp_pos : ∀ x, 0 < p x)
    (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂(Measure.pi lam) = 1) (hcond : HasFullConditionals lam p)
    (x y : ∀ j : Fin d, 𝓨 j) :
    0 < gibbsMinorant lam p x y := by
  rw [gibbsMinorant_eq_gibbsWeightedMinorant]
  exact gibbsWeightedMinorant_pos hp hp_pos hp_int hcond
    (fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d)))) x y

private theorem setLIntegral_gibbsWeightedMinorant_eq_mul_sysScan
    (lam : ∀ i : Fin d, Measure (𝓨 i)) [∀ i, SigmaFinite (lam i)]
    (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) (hp : Measurable p) (hp_pos : ∀ x, 0 < p x)
    (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂(Measure.pi lam) = 1) (hcond : HasFullConditionals lam p)
    (ω : Fin d → ℝ≥0) (x : ∀ j : Fin d, 𝓨 j) {A : Set (∀ j : Fin d, 𝓨 j)}
    (hA : MeasurableSet A) :
    ∫⁻ y in A, (gibbsWeightedMinorant lam p ω x y : ℝ≥0∞) ∂(gibbsTarget lam p) =
      (∏ i : Fin d, (ω i : ℝ≥0∞)) * gibbsSysScanKernel lam p hp hp_pos hp_int hcond x A := by
  have hs_m : Measurable fun y ↦ (gibbsWeightedMinorant lam p ω x y : ℝ≥0∞) :=
    ((measurable_gibbsWeightedMinorant lam hp ω).comp
      (measurable_const.prodMk measurable_id)).coe_nnreal_ennreal
  have hτ_m : Measurable fun y ↦ (gibbsSysScanDensity lam p x y : ℝ≥0∞) :=
    ((measurable_gibbsSysScanDensity lam hp).comp
      (measurable_const.prodMk measurable_id)).coe_nnreal_ennreal
  rw [gibbsTarget_def, setLIntegral_withDensity_eq_setLIntegral_mul _ hp.coe_nnreal_ennreal hs_m hA,
    gibbsSysScanKernel_apply_eq_setLIntegral lam p hp hp_pos hp_int hcond x hA,
    ← lintegral_const_mul _ hτ_m]
  refine lintegral_congr fun y ↦ ?_
  simp only [Pi.mul_apply, gibbsWeightedMinorant_def]
  rw [← ENNReal.coe_mul, mul_div_cancel₀ _ (hp_pos y).ne']
  push_cast; rfl

variable (lam : ∀ i : Fin d, Measure (𝓨 i)) [∀ i, SigmaFinite (lam i)]
  (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) (hp : Measurable p) (hp_pos : ∀ x, 0 < p x)
  (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂(Measure.pi lam) = 1) (hcond : HasFullConditionals lam p)

/-- **Weighted sweep minorant inequality**: for every starting point `x` and measurable `A`,
`∫⁻ y in A, gibbsWeightedMinorant lam p ω x y ∂π ≤ (gibbsWeightedKernel ... ω hω ^ d) x A`. -/
theorem setLIntegral_gibbsWeightedMinorant_le_gibbsWeightedKernel_pow (ω : Fin d → ℝ≥0)
    (hω : ∑ i : Fin d, ω i = 1) (x : ∀ j : Fin d, 𝓨 j)
    {A : Set (∀ j : Fin d, 𝓨 j)} (hA : MeasurableSet A) :
    ∫⁻ y in A, (gibbsWeightedMinorant lam p ω x y : ℝ≥0∞) ∂(gibbsTarget lam p) ≤
      ((gibbsWeightedKernel lam p hp hp_pos hp_int hcond ω hω ^ d :
          Kernel (∀ j : Fin d, 𝓨 j) (∀ j : Fin d, 𝓨 j)) x) A := by
  rw [setLIntegral_gibbsWeightedMinorant_eq_mul_sysScan lam p hp hp_pos hp_int hcond ω x hA,
    gibbsSysScanKernel_def]
  simpa only [smul_apply, smul_eq_mul, id_eq] using
    smul_gibbsSeqKernel_le_gibbsWeightedKernel_pow lam p hp hp_pos hp_int hcond ω hω
      (id : Fin d → Fin d) x A

/-- **Weighted sweep minorant mass**:
`∫⁻ y, gibbsWeightedMinorant lam p ω x y ∂π = ∏ i : Fin d, ω i`. -/
theorem lintegral_gibbsWeightedMinorant_eq (hp : Measurable p) (hp_pos : ∀ x, 0 < p x)
    (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂(Measure.pi lam) = 1) (hcond : HasFullConditionals lam p)
    (ω : Fin d → ℝ≥0) (x : ∀ j : Fin d, 𝓨 j) :
    ∫⁻ y, (gibbsWeightedMinorant lam p ω x y : ℝ≥0∞) ∂(gibbsTarget lam p) =
      ∏ i : Fin d, (ω i : ℝ≥0∞) := by
  have h := setLIntegral_gibbsWeightedMinorant_eq_mul_sysScan lam p hp hp_pos hp_int hcond ω x
    MeasurableSet.univ
  simpa [Measure.restrict_univ] using h

/-- **Equation `eq:gibbsminorant`**: for every starting point `x` and measurable event `A`,
`∫⁻ y in A, gibbsMinorant lam p x y ∂π ≤ (gibbsRandScanKernel ... ^ d) x A`. -/
theorem setLIntegral_gibbsMinorant_le_gibbsRandScanKernel_pow [NeZero d] (x : ∀ j : Fin d, 𝓨 j)
    {A : Set (∀ j : Fin d, 𝓨 j)} (hA : MeasurableSet A) :
    ∫⁻ y in A, (gibbsMinorant lam p x y : ℝ≥0∞) ∂(gibbsTarget lam p) ≤
      ((gibbsRandScanKernel lam p hp hp_pos hp_int hcond ^ d :
          Kernel (∀ j : Fin d, 𝓨 j) (∀ j : Fin d, 𝓨 j)) x) A := by
  simp_rw [gibbsMinorant_eq_gibbsWeightedMinorant, gibbsRandScanKernel_eq_gibbsWeightedKernel]
  exact setLIntegral_gibbsWeightedMinorant_le_gibbsWeightedKernel_pow lam p hp hp_pos hp_int hcond
    (fun _ ↦ (d : ℝ≥0)⁻¹) sum_uniformWeight_eq_one x hA

/-- **Equation `eq:gibbsmass`**: for every starting point `x`,
`∫⁻ y, gibbsMinorant lam p x y ∂π = ((d : ℝ≥0∞) ^ d)⁻¹`. -/
theorem lintegral_gibbsMinorant_eq [NeZero d] (hp : Measurable p) (hp_pos : ∀ x, 0 < p x)
    (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂(Measure.pi lam) = 1) (hcond : HasFullConditionals lam p)
    (x : ∀ j : Fin d, 𝓨 j) :
    ∫⁻ y, (gibbsMinorant lam p x y : ℝ≥0∞) ∂(gibbsTarget lam p) = ((d : ℝ≥0∞) ^ d)⁻¹ := by
  simp_rw [gibbsMinorant_eq_gibbsWeightedMinorant]
  rw [lintegral_gibbsWeightedMinorant_eq lam p hp hp_pos hp_int hcond]
  have hd : (d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp [ENNReal.coe_inv hd, ENNReal.inv_pow]

/-- **Verification of `(P)` for weighted random-scan Gibbs** (`∀ i, 0 < ω i`). -/
theorem hasMinorantDensity_gibbsWeightedKernel (ω : Fin d → ℝ≥0) (hω : ∑ i : Fin d, ω i = 1)
    (hω_pos : ∀ i : Fin d, 0 < ω i) :
    HasMinorantDensity (gibbsWeightedKernel lam p hp hp_pos hp_int hcond ω hω)
      (gibbsTarget lam p) := by
  have hd_ne : d ≠ 0 := by rintro rfl; simp at hω
  intro ε hε₀ _
  refine ⟨d, Nat.one_le_iff_ne_zero.mpr hd_ne, Set.univ, Set.univ, MeasurableSet.univ,
    MeasurableSet.univ, gibbsWeightedMinorant lam p ω,
    measurable_gibbsWeightedMinorant lam hp ω, by simp [hε₀.le], by simp [hε₀.le],
    fun x _ A hA ↦ setLIntegral_gibbsWeightedMinorant_le_gibbsWeightedKernel_pow
      lam p hp hp_pos hp_int hcond ω hω x hA,
    fun y _ ↦ ?_⟩
  have hempty : {x ∈ (Set.univ : Set (∀ j : Fin d, 𝓨 j)) |
      gibbsWeightedMinorant lam p ω x y = 0} = ∅ := by
    ext x; simp [(gibbsWeightedMinorant_pos hp hp_pos hp_int hcond hω_pos x y).ne']
  rw [hempty, measureReal_empty]; exact hε₀.le

/-- **Verification of `(P)` for the uniform random-scan Gibbs kernel**. -/
theorem hasMinorantDensity_gibbsRandScanKernel [NeZero d] :
    HasMinorantDensity (gibbsRandScanKernel lam p hp hp_pos hp_int hcond) (gibbsTarget lam p) :=
  hasMinorantDensity_gibbsWeightedKernel lam p hp hp_pos hp_int hcond (fun _ ↦ (d : ℝ≥0)⁻¹)
    sum_uniformWeight_eq_one
    (fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))))

/-- Block-minorant singular-mass bound `(1 - d⁻ᵈ) ^ (n / d)` for the uniform random-scan Gibbs
kernel obtained directly from `gibbsMinorant`. -/
theorem singularMass_gibbsRandScanKernel_pow_comp_le_of_minorant [NeZero d]
    (μ : Measure (∀ j : Fin d, 𝓨 j)) [IsProbabilityMeasure μ] (n : ℕ) :
    singularMass
        ((gibbsRandScanKernel lam p hp hp_pos hp_int hcond ^ n :
            Kernel (∀ j : Fin d, 𝓨 j) (∀ j : Fin d, 𝓨 j)) ∘ₘ μ)
        (gibbsTarget lam p) ≤
      (1 - (d : ℝ)⁻¹ ^ d) ^ (n / d) := by
  let _ : IsProbabilityMeasure (gibbsTarget lam p) := isProbabilityMeasure_gibbsTarget hp_int
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hc₀ : 0 < (d : ℝ)⁻¹ ^ d := pow_pos (inv_pos.mpr hd_pos) d
  have hc₁ : (d : ℝ)⁻¹ ^ d ≤ 1 :=
    pow_le_one₀ (inv_nonneg.mpr hd_pos.le) (inv_le_one_of_one_le₀ (by exact_mod_cast hd1))
  refine singularMass_comp_pow_le_of_uniform_minorant
    (gibbsRandScanKernel_invariant lam p hp hp_pos hp_int hcond) hd1 hc₀ hc₁
    (measurable_gibbsMinorant lam hp)
    (fun x A hA ↦ setLIntegral_gibbsMinorant_le_gibbsRandScanKernel_pow
      lam p hp hp_pos hp_int hcond x hA)
    (fun x ↦ ?_) μ n
  rw [lintegral_gibbsMinorant_eq lam p hp hp_pos hp_int hcond x,
    ENNReal.ofReal_pow (inv_nonneg.mpr hd_pos.le),
    ENNReal.ofReal_inv_of_pos hd_pos, ENNReal.ofReal_natCast, ENNReal.inv_pow]

/-- **Verification of `(S)` for the uniform random-scan Gibbs kernel** via the uniform sweep
minorant `gibbsMinorant`. -/
theorem hasAsymptoticAbsCont_gibbsRandScanKernel [NeZero d] :
    HasAsymptoticAbsCont (gibbsRandScanKernel lam p hp hp_pos hp_int hcond)
      (gibbsTarget lam p) := by
  let _ : IsProbabilityMeasure (gibbsTarget lam p) := isProbabilityMeasure_gibbsTarget hp_int
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hc₀ : 0 < (d : ℝ)⁻¹ ^ d := pow_pos (inv_pos.mpr hd_pos) d
  have hc₁ : (d : ℝ)⁻¹ ^ d ≤ 1 :=
    pow_le_one₀ (inv_nonneg.mpr hd_pos.le) (inv_le_one_of_one_le₀ (by exact_mod_cast hd1))
  refine hasAsymptoticAbsCont_of_uniform_minorant
    (gibbsRandScanKernel_invariant lam p hp hp_pos hp_int hcond) hd1 hc₀ hc₁
    (measurable_gibbsMinorant lam hp)
    (fun x A hA ↦ setLIntegral_gibbsMinorant_le_gibbsRandScanKernel_pow
      lam p hp hp_pos hp_int hcond x hA)
    fun x ↦ ?_
  rw [lintegral_gibbsMinorant_eq lam p hp hp_pos hp_int hcond x,
    ENNReal.ofReal_pow (inv_nonneg.mpr hd_pos.le),
    ENNReal.ofReal_inv_of_pos hd_pos, ENNReal.ofReal_natCast, ENNReal.inv_pow]

/-- **Remark `rem:gibbscomment`, weighted coupon-collector singular-mass bound**: for any weights
`ω : Fin d → ℝ≥0` summing to `1`, initial probability measure `μ`, and step count `n : ℕ`,
`singularMass ((gibbsWeightedKernel ... ω hω ^ n) ∘ₘ μ) π ≤ ∑ i : Fin d, (1 - ω i) ^ n`. -/
theorem singularMass_gibbsWeightedKernel_pow_comp_le (ω : Fin d → ℝ≥0)
    (hω : ∑ i : Fin d, ω i = 1) (μ : Measure (∀ j : Fin d, 𝓨 j)) [IsProbabilityMeasure μ]
    (n : ℕ) :
    singularMass
        ((gibbsWeightedKernel lam p hp hp_pos hp_int hcond ω hω ^ n :
            Kernel (∀ j : Fin d, 𝓨 j) (∀ j : Fin d, 𝓨 j)) ∘ₘ μ)
        (gibbsTarget lam p) ≤
      ∑ i : Fin d, (1 - (ω i : ℝ)) ^ n := by
  classical
  set T := gibbsWeightedKernel lam p hp hp_pos hp_int hcond ω hω
  set π := gibbsTarget lam p
  set W : Finset (Fin n → Fin d) :=
    Finset.univ.filter fun cs : Fin n → Fin d ↦ Function.Surjective cs
  set β : Measure (∀ j : Fin d, 𝓨 j) :=
    ∑ cs ∈ W, (∏ k : Fin n, (ω (cs k) : ℝ≥0∞)) •
      (gibbsSeqKernel lam p hp hp_pos hp_int hcond cs ∘ₘ μ)
  have hβ_le : β ≤ (T ^ n : Kernel _ _) ∘ₘ μ := by
    intro A
    rw [gibbsWeightedKernel_pow_comp lam p hp hp_pos hp_int hcond ω hω n μ]
    simp only [β, sum_apply, smul_apply, smul_eq_mul]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ zero_le
  have hβ_ac : β ≪ π := by
    refine Measure.AbsolutelyContinuous.mk fun A hA hπA ↦ ?_
    simp only [β, sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun cs hcs ↦ ?_
    have hsurj : Function.Surjective cs := (Finset.mem_filter.mp hcs).2
    have h0 := gibbsSeqKernel_comp_absolutelyContinuous_of_surjective
      lam p hp hp_pos hp_int hcond hsurj μ hπA
    simp [h0]
  have hβ_univ : β.real Set.univ = ∑ cs ∈ W, ∏ k : Fin n, (ω (cs k) : ℝ) := by
    have hseq_univ : ∀ cs : Fin n → Fin d,
        (gibbsSeqKernel lam p hp hp_pos hp_int hcond cs ∘ₘ μ) Set.univ = 1 :=
      fun _ ↦ measure_univ
    have hβ_enn : β Set.univ = ↑(∑ cs ∈ W, ∏ k : Fin n, ω (cs k) : ℝ≥0) := by
      simp only [β, sum_apply, smul_apply, smul_eq_mul, hseq_univ, mul_one]
      push_cast; rfl
    rw [Measure.real, hβ_enn, ENNReal.coe_toReal, NNReal.coe_sum]
    exact Finset.sum_congr rfl fun cs _ ↦ NNReal.coe_prod _ _
  have hsup : β.real Set.univ ≤ sSup (singularMassAdmissible ((T ^ n : Kernel _ _) ∘ₘ μ) π) :=
    le_csSup (bddAbove_singularMassAdmissible _ _) ⟨β, ⟨hβ_le, hβ_ac⟩, rfl⟩
  have huniv1 : ((T ^ n : Kernel _ _) ∘ₘ μ).real Set.univ = 1 := probReal_univ
  have hcc := coupon_collector_missing_bound ω hω n
  rw [singularMass_def, huniv1]
  linarith

/-- **Corollary `cor:gibbs`, uniform coupon-collector singular-mass bound**: for every initial
probability measure `μ` and step count `n : ℕ`,
`singularMass ((gibbsRandScanKernel ... ^ n) ∘ₘ μ) π ≤ d * (1 - 1 / d) ^ n`. -/
theorem singularMass_gibbsRandScanKernel_pow_comp_le [NeZero d]
    (μ : Measure (∀ j : Fin d, 𝓨 j)) [IsProbabilityMeasure μ] (n : ℕ) :
    singularMass
        ((gibbsRandScanKernel lam p hp hp_pos hp_int hcond ^ n :
            Kernel (∀ j : Fin d, 𝓨 j) (∀ j : Fin d, 𝓨 j)) ∘ₘ μ)
        (gibbsTarget lam p) ≤
      (d : ℝ) * (1 - 1 / (d : ℝ)) ^ n := by
  rw [gibbsRandScanKernel_eq_gibbsWeightedKernel]
  refine (singularMass_gibbsWeightedKernel_pow_comp_le lam p hp hp_pos hp_int hcond
    (fun _ ↦ (d : ℝ≥0)⁻¹) sum_uniformWeight_eq_one μ n).trans ?_
  simp [Finset.sum_const, nsmul_eq_mul, one_div]

/-- **Verification of `(S)` for weighted random-scan Gibbs** (`∀ i, 0 < ω i`). -/
theorem hasAsymptoticAbsCont_gibbsWeightedKernel (ω : Fin d → ℝ≥0) (hω : ∑ i : Fin d, ω i = 1)
    (hω_pos : ∀ i : Fin d, 0 < ω i) :
    HasAsymptoticAbsCont (gibbsWeightedKernel lam p hp hp_pos hp_int hcond ω hω)
      (gibbsTarget lam p) := by
  intro x
  have hω_real : ∑ j : Fin d, (ω j : ℝ) = 1 := by exact_mod_cast hω
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      Tendsto (fun n : ℕ ↦ (1 - (ω i : ℝ)) ^ n) atTop (𝓝 0) := fun i _ ↦ by
    have hpos : 0 < (ω i : ℝ) := NNReal.coe_pos.mpr (hω_pos i)
    have hle1 : (ω i : ℝ) ≤ 1 := by
      rw [← hω_real]
      exact Finset.single_le_sum (fun j _ ↦ NNReal.coe_nonneg (ω j)) (Finset.mem_univ i)
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hle1) (sub_lt_self 1 hpos)
  have hsum0 : Tendsto (fun n : ℕ ↦ ∑ i : Fin d, (1 - (ω i : ℝ)) ^ n) atTop (𝓝 0) :=
    tendsto_finset_sum_zero_aux Finset.univ hterm
  refine squeeze_zero (fun _ ↦ singularMass_nonneg _ _) (fun n ↦ ?_) hsum0
  simpa only [Measure.dirac_bind (gibbsWeightedKernel lam p hp hp_pos hp_int hcond ω hω ^ n :
    Kernel _ _).measurable x] using
    singularMass_gibbsWeightedKernel_pow_comp_le lam p hp hp_pos hp_int hcond ω hω
      (Measure.dirac x) n

/-- **Theorem `thm:gibbsintro` and Corollary `cor:gibbs`**: total-variation convergence from every
initial probability measure and uniqueness of `gibbsTarget lam p` for the uniform random-scan Gibbs
sampler. -/
theorem tendsto_supTVDist_and_unique_gibbsRandScanKernel [NeZero d] :
    (∀ μ : Measure (∀ j : Fin d, 𝓨 j), IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦
        supTVDist ((gibbsRandScanKernel lam p hp hp_pos hp_int hcond ^ n :
            Kernel (∀ j : Fin d, 𝓨 j) (∀ j : Fin d, 𝓨 j)) ∘ₘ μ)
          (gibbsTarget lam p))
        atTop (𝓝 0)) ∧
    (∀ π' : Measure (∀ j : Fin d, 𝓨 j), IsProbabilityMeasure π' →
      (gibbsRandScanKernel lam p hp hp_pos hp_int hcond).Invariant π' →
      π' = gibbsTarget lam p) := by
  let _ : IsProbabilityMeasure (gibbsTarget lam p) := isProbabilityMeasure_gibbsTarget hp_int
  exact tendsto_supTVDist_and_unique_of_PS
    (gibbsRandScanKernel_invariant lam p hp hp_pos hp_int hcond)
    (hasMinorantDensity_gibbsRandScanKernel lam p hp hp_pos hp_int hcond)
    (hasAsymptoticAbsCont_gibbsRandScanKernel lam p hp hp_pos hp_int hcond)

/-- **Remark `rem:gibbscomment`**: total-variation convergence from every initial probability
measure and uniqueness of `gibbsTarget lam p` for any weighted random-scan Gibbs sampler with
strictly positive coordinate selection weights `∀ i : Fin d, 0 < ω i`. -/
theorem tendsto_supTVDist_and_unique_gibbsWeightedKernel (ω : Fin d → ℝ≥0)
    (hω : ∑ i : Fin d, ω i = 1) (hω_pos : ∀ i : Fin d, 0 < ω i) :
    (∀ μ : Measure (∀ j : Fin d, 𝓨 j), IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦
        supTVDist ((gibbsWeightedKernel lam p hp hp_pos hp_int hcond ω hω ^ n :
            Kernel (∀ j : Fin d, 𝓨 j) (∀ j : Fin d, 𝓨 j)) ∘ₘ μ)
          (gibbsTarget lam p))
        atTop (𝓝 0)) ∧
    (∀ π' : Measure (∀ j : Fin d, 𝓨 j), IsProbabilityMeasure π' →
      (gibbsWeightedKernel lam p hp hp_pos hp_int hcond ω hω).Invariant π' →
      π' = gibbsTarget lam p) := by
  let _ : IsProbabilityMeasure (gibbsTarget lam p) := isProbabilityMeasure_gibbsTarget hp_int
  exact tendsto_supTVDist_and_unique_of_PS
    (gibbsWeightedKernel_invariant lam p hp hp_pos hp_int hcond ω hω)
    (hasMinorantDensity_gibbsWeightedKernel lam p hp hp_pos hp_int hcond ω hω hω_pos)
    (hasAsymptoticAbsCont_gibbsWeightedKernel lam p hp hp_pos hp_int hcond ω hω hω_pos)

end RandomScanConvergence

/-! ### Degeneracy Example for Vanishing Coordinate Weight -/

section ZeroWeightDegeneracy

/-- The uniform probability measure `(2 : ℝ≥0∞)⁻¹ • Measure.count` on `Bool`. -/
noncomputable def uniformBoolMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.count

private theorem count_bool_univ : (Measure.count : Measure Bool) Set.univ = 2 := by
  have huniv : (Set.univ : Set Bool) = {false} ∪ {true} := by ext b; cases b <;> simp
  have hdisj : Disjoint ({false} : Set Bool) {true} := by simp
  rw [huniv, measure_union hdisj (measurableSet_singleton true),
    Measure.count_singleton, Measure.count_singleton]
  norm_num

instance instIsProbabilityMeasureUniformBoolMeasure :
    IsProbabilityMeasure uniformBoolMeasure := by
  refine ⟨?_⟩
  rw [uniformBoolMeasure, smul_apply, smul_eq_mul, count_bool_univ]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- The constant density `1` integrates to `1` under the uniform product measure on
`Fin 2 → Bool`. -/
theorem lintegral_one_uniformBoolPi :
    ∫⁻ _x : Fin 2 → Bool, ((1 : ℝ≥0) : ℝ≥0∞)
      ∂(Measure.pi fun _ : Fin 2 ↦ uniformBoolMeasure) = 1 := by
  simp

/-- Full conditionals exist everywhere for the constant density `1` on `Fin 2 → Bool`. -/
theorem hasFullConditionals_uniformBoolPi :
    HasFullConditionals (fun _ : Fin 2 ↦ uniformBoolMeasure) (fun _ ↦ (1 : ℝ≥0)) := by
  intro i x
  rw [gibbsNorm_def]
  simp

/-- **Zero-weight degeneracy on `Fin 2 → Bool` (`ω = ![1, 0]`)**: when the second coordinate has
selection weight `0` under the uniform product distribution on `Fin 2 → Bool`, `gibbsWeightedKernel`
never updates coordinate `1`, admits a second distinct invariant probability measure `π'`, and stays
at total variation distance at least `1 / 2` from `gibbsTarget` from `π'` (and from
`Measure.dirac (fun _ ↦ false)` for all `n ≥ 1`), so convergence from every initial law fails. -/
theorem gibbsWeighted_zeroWeight_multiple_invariant_and_not_tendsto :
    let lam : Fin 2 → Measure Bool := fun _ ↦ uniformBoolMeasure
    let p : (Fin 2 → Bool) → ℝ≥0 := fun _ ↦ 1
    let T := gibbsWeightedKernel lam p measurable_const (fun _ ↦ zero_lt_one)
      lintegral_one_uniformBoolPi hasFullConditionals_uniformBoolPi ![1, 0]
      (by rw [Fin.sum_univ_two]; simp)
    let π := gibbsTarget lam p
    ∃ π' : Measure (Fin 2 → Bool), IsProbabilityMeasure π' ∧
      T.Invariant π ∧
      T.Invariant π' ∧
      π' ≠ π ∧
      (∀ n : ℕ, (1 / 2 : ℝ) ≤
        supTVDist ((T ^ n : Kernel (Fin 2 → Bool) (Fin 2 → Bool)) ∘ₘ π') π) ∧
      ¬ Tendsto (fun n : ℕ ↦
        supTVDist ((T ^ n : Kernel (Fin 2 → Bool) (Fin 2 → Bool)) ∘ₘ π') π)
        atTop (𝓝 0) := by
  set lam : Fin 2 → Measure Bool := fun _ ↦ uniformBoolMeasure
  set p : (Fin 2 → Bool) → ℝ≥0 := fun _ ↦ 1
  set P₀ := gibbsCoordKernel lam p measurable_const (fun _ ↦ zero_lt_one)
    lintegral_one_uniformBoolPi hasFullConditionals_uniformBoolPi 0
  set T := gibbsWeightedKernel lam p measurable_const (fun _ ↦ zero_lt_one)
    lintegral_one_uniformBoolPi hasFullConditionals_uniformBoolPi ![1, 0]
    (by rw [Fin.sum_univ_two]; simp)
  set π := gibbsTarget lam p
  let _ : IsProbabilityMeasure π := isProbabilityMeasure_gibbsTarget lintegral_one_uniformBoolPi
  have hT_eq : T = P₀ := by
    ext x A hA
    rw [gibbsWeightedKernel_apply_set, Fin.sum_univ_two]
    simp [P₀]
  set x₀ : Fin 2 → Bool := fun _ ↦ false
  set π' : Measure (Fin 2 → Bool) := P₀ x₀
  have hπ'_inv : T.Invariant π' := by
    change T ∘ₘ π' = π'
    have hdirac : π' = P₀ ∘ₘ Measure.dirac x₀ :=
      (Measure.dirac_bind P₀.measurable x₀).symm
    rw [hT_eq, hdirac, Measure.comp_assoc,
      gibbsCoordKernel_comp_self lam p measurable_const (fun _ ↦ zero_lt_one)
        lintegral_one_uniformBoolPi hasFullConditionals_uniformBoolPi 0]
  set E : Set (Fin 2 → Bool) := {y | y 1 = true}
  have hE_m : MeasurableSet E :=
    (measurableSet_singleton true).preimage (measurable_pi_apply 1)
  have hdisj : Disjoint E (gibbsCoordLine x₀ 0) := by
    refine Set.disjoint_left.mpr fun y hyE hyL ↦ ?_
    have hy1 : y 1 = false := hyL 1 (by decide)
    exact Bool.false_ne_true (hy1.symm.trans hyE)
  have hπ'_E : π' E = 0 :=
    gibbsCoordKernel_apply_eq_zero_of_disjoint lam p measurable_const (fun _ ↦ zero_lt_one)
      lintegral_one_uniformBoolPi hasFullConditionals_uniformBoolPi 0 x₀ hE_m hdisj
  have hπ_E : π E = (2 : ℝ≥0∞)⁻¹ := by
    have hpi_eq : π = Measure.pi lam := by
      simp [π, gibbsTarget_def, p]
    have hE_pi : E = Set.univ.pi ![Set.univ, {true}] := by
      ext y; simp [E, Fin.forall_fin_two]
    rw [hpi_eq, hE_pi, Measure.pi_pi, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, measure_univ,
      one_mul]
    simp [lam, uniformBoolMeasure]
  have hne : π' ≠ π := fun heq ↦ by
    have h := congrArg (fun ν : Measure (Fin 2 → Bool) ↦ ν E) heq
    rw [hπ'_E, hπ_E] at h
    exact (ENNReal.inv_ne_zero.mpr (by norm_num)) h.symm
  have hdist_ge : (1 / 2 : ℝ) ≤ supTVDist π' π := by
    have hlow := abs_measureReal_sub_le_supTVDist π' π hE_m
    have hπ'_r : π'.real E = 0 := by simp [Measure.real, hπ'_E]
    have hπ_r : π.real E = 1 / 2 := by norm_num [Measure.real, hπ_E]
    rw [hπ'_r, hπ_r] at hlow
    norm_num at hlow
    exact hlow
  have hpow_ge : ∀ n : ℕ, (1 / 2 : ℝ) ≤
      supTVDist ((T ^ n : Kernel (Fin 2 → Bool) (Fin 2 → Bool)) ∘ₘ π') π := fun n ↦ by
    rw [hπ'_inv.pow_comp n]; exact hdist_ge
  have hnot_tendsto : ¬ Tendsto (fun n : ℕ ↦
      supTVDist ((T ^ n : Kernel (Fin 2 → Bool) (Fin 2 → Bool)) ∘ₘ π') π) atTop (𝓝 0) := by
    intro ht
    have hle0 : (1 / 2 : ℝ) ≤ 0 :=
      ge_of_tendsto ht (Eventually.of_forall hpow_ge)
    linarith
  exact ⟨π', inferInstance, gibbsWeightedKernel_invariant _ _ _ _ _ _ _ _, hπ'_inv, hne,
    hpow_ge, hnot_tendsto⟩

end ZeroWeightDegeneracy

end Papers.arxiv_2608_03353
