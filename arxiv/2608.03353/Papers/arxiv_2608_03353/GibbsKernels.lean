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

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2608_03353.LebesgueSingMass
public import Papers.arxiv_2608_03353.PositiveDensity
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.Probability.Kernel.MeasurableLIntegral
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Gibbs Coordinate Kernels, Scan Samplers, and Full-Refresh Densities

This module formalizes the finite-product setting and kernel constructions for the Gibbs sampler on
`∀ i : Fin d, 𝓨 i` equipped with a product `Measure.pi lam` of sigma-finite reference measures and
a strictly positive target probability density `p`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_03353.gibbsTarget`, `Papers.arxiv_2608_03353.gibbsNorm`, and
  `Papers.arxiv_2608_03353.HasFullConditionals`: target measure `π = p λ`, normalising maps
  `Z_i(x)`, and everywhere existence of full conditionals.
* `Papers.arxiv_2608_03353.gibbsCompletedCoordKernel`,
  `Papers.arxiv_2608_03353.gibbsCompletedWeightedKernel`,
  `Papers.arxiv_2608_03353.gibbsCoordKernel`, `Papers.arxiv_2608_03353.gibbsSeqKernel`,
  `Papers.arxiv_2608_03353.gibbsSysScanKernel`, `Papers.arxiv_2608_03353.gibbsWeightedKernel`,
  and `Papers.arxiv_2608_03353.gibbsRandScanKernel`: stay-put completed kernels, coordinate
  kernels, multi-step compositions, systematic scan, weighted random scans, and uniform random scan,
  with path expansions.
* `Papers.arxiv_2608_03353.gibbsCoordKernel_isReversible`,
  `Papers.arxiv_2608_03353.gibbsSysScanKernel_invariant`,
  `Papers.arxiv_2608_03353.gibbsWeightedKernel_invariant`, and
  `Papers.arxiv_2608_03353.gibbsRandScanKernel_invariant`: detailed balance and invariance.
* `Papers.arxiv_2608_03353.gibbsSplice`, `Papers.arxiv_2608_03353.gibbsSysScanDensity`,
  `Papers.arxiv_2608_03353.gibbsSysScanKernel_apply_eq_setLIntegral`,
  `Papers.arxiv_2608_03353.hasPositiveDensity_gibbsSysScanKernel`, and
  `Papers.arxiv_2608_03353.tendsto_supTVDist_and_unique_gibbsSysScanKernel`: everywhere positive
  systematic-scan density and total variation convergence.
* `Papers.arxiv_2608_03353.gibbsSeqKernel_absolutelyContinuous_of_surjective` and
  `Papers.arxiv_2608_03353.gibbsSeqKernel_comp_absolutelyContinuous_of_surjective`: absolute
  continuity `(P_{i_{n-1}} ∘ₖ ⋯ ∘ₖ P_{i_0}) x ≪ π` whenever every coordinate is refreshed.

## Source correspondence

* `\label{ssec:gibbs}` and `\label{eq:condexists}` — `gibbsTarget`, `gibbsNorm`,
  `HasFullConditionals`, `gibbsCoordKernel`, `gibbsSeqKernel`, `gibbsSysScanKernel`,
  `gibbsWeightedKernel`, and `gibbsRandScanKernel`.
* `\label{lem:gibbsinvariance}` — `gibbsCoordKernel_isReversible`, `gibbsCoordKernel_invariant`,
  `gibbsSeqKernel_invariant`, `gibbsSysScanKernel_invariant`, `gibbsWeightedKernel_invariant`,
  and `gibbsRandScanKernel_invariant`.
* `\label{lem:gibbsscan}` — `gibbsSplice`, `gibbsSysScanDensity`,
  `measurable_gibbsSysScanDensity`, `gibbsSysScanDensity_pos`, and
  `gibbsSysScanKernel_apply_eq_setLIntegral`.
* `\label{rem:gibbssystematic}` — `hasPositiveDensity_gibbsSysScanKernel` and
  `tendsto_supTVDist_and_unique_gibbsSysScanKernel`.
* `\label{lem:gibbsrefresh}` — `gibbsSeqKernel_absolutelyContinuous_pi_of_surjective`,
  `gibbsSeqKernel_absolutelyContinuous_of_surjective`, and
  `gibbsSeqKernel_comp_absolutelyContinuous_of_surjective`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_03353

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

section ProductSetting

variable {d : ℕ} {𝓨 : Fin d → Type*}

/-- The `i`-th coordinate line `L_i(x) = {y | ∀ j ≠ i, y j = x j}` through `x`. -/
def gibbsCoordLine (x : ∀ j : Fin d, 𝓨 j) (i : Fin d) : Set (∀ j : Fin d, 𝓨 j) :=
  {y | ∀ j ≠ i, y j = x j}

theorem gibbsCoordLine_def (x : ∀ j : Fin d, 𝓨 j) (i : Fin d) :
    gibbsCoordLine x i = {y | ∀ j ≠ i, y j = x j} := rfl

@[simp, grind =]
theorem mem_gibbsCoordLine {x y : ∀ j : Fin d, 𝓨 j} {i : Fin d} :
    y ∈ gibbsCoordLine x i ↔ ∀ j ≠ i, y j = x j := Iff.rfl

theorem self_mem_gibbsCoordLine (x : ∀ j : Fin d, 𝓨 j) (i : Fin d) :
    x ∈ gibbsCoordLine x i := fun _ _ ↦ rfl

theorem update_mem_gibbsCoordLine (x : ∀ j : Fin d, 𝓨 j) (i : Fin d) (w : 𝓨 i) :
    Function.update x i w ∈ gibbsCoordLine x i := fun _ hj ↦ Function.update_of_ne hj w x

/-- Coordinate splice `x ⊕_k y` replacing the first `k` coordinates of `x` by those of `y`. -/
def gibbsSplice (x y : ∀ j : Fin d, 𝓨 j) (k : Fin (d + 1)) : ∀ j : Fin d, 𝓨 j :=
  fun j ↦ if j.1 < k.1 then y j else x j

theorem gibbsSplice_def (x y : ∀ j : Fin d, 𝓨 j) (k : Fin (d + 1)) :
    gibbsSplice x y k = fun j ↦ if j.1 < k.1 then y j else x j := rfl

@[simp, grind =]
theorem gibbsSplice_apply (x y : ∀ j : Fin d, 𝓨 j) (k : Fin (d + 1)) (j : Fin d) :
    gibbsSplice x y k j = if j.1 < k.1 then y j else x j := rfl

@[simp]
theorem gibbsSplice_zero (x y : ∀ j : Fin d, 𝓨 j) : gibbsSplice x y 0 = x := by ext j; simp

@[simp]
theorem gibbsSplice_last (x y : ∀ j : Fin d, 𝓨 j) : gibbsSplice x y (Fin.last d) = y := by
  ext j; simp [j.isLt]

@[simp, grind =]
theorem update_gibbsSplice_castSucc (x y : ∀ j : Fin d, 𝓨 j) (i : Fin d) :
    Function.update (gibbsSplice x y i.castSucc) i (y i) = gibbsSplice x y i.succ := by
  ext j; by_cases hj : j = i
  · subst hj; simp
  · have hval : j.1 ≠ i.1 := Fin.val_ne_of_ne hj
    simp [Function.update_of_ne hj, show (j.1 < i.1) ↔ (j.1 < i.1 + 1) from ⟨by omega, by omega⟩]

private theorem cast_coord_apply_eq {α : Type*} {idx : α → Fin d} (u : ∀ a : α, 𝓨 (idx a))
    {a₁ a₂ : α} (ha : a₁ = a₂) {j : Fin d} (h₁ : idx a₁ = j) (h₂ : idx a₂ = j) :
    (h₁ ▸ u a₁ : 𝓨 j) = (h₂ ▸ u a₂ : 𝓨 j) := by subst ha; subst h₁; rfl

private theorem cast_mem_set_congr {j₁ j₂ j₃ : Fin d} {v : 𝓨 j₁} (h₁₂ : j₁ = j₂)
    (h₁₃ : j₁ = j₃) (h₂₃ : j₂ = j₃) (s : ∀ j : Fin d, Set (𝓨 j)) :
    ((h₁₂ ▸ v : 𝓨 j₂) ∈ s j₂) ↔ ((h₁₃ ▸ v : 𝓨 j₃) ∈ s j₃) := by subst h₁₂; subst h₂₃; rfl

variable [∀ i, MeasurableSpace (𝓨 i)]

theorem measurable_gibbsSplice (k : Fin (d + 1)) :
    Measurable fun q : (∀ j : Fin d, 𝓨 j) × (∀ j : Fin d, 𝓨 j) ↦ gibbsSplice q.1 q.2 k := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  by_cases hjk : j.1 < k.1
  · simp only [gibbsSplice_apply, hjk, ↓reduceIte]
    exact (measurable_pi_apply j).comp measurable_snd
  · simp only [gibbsSplice_apply, hjk, ↓reduceIte]
    exact (measurable_pi_apply j).comp measurable_fst

/-- The Gibbs target measure `π(A) = ∫_A p dλ` on `∀ i : Fin d, 𝓨 i`. -/
noncomputable def gibbsTarget (lam : ∀ i : Fin d, Measure (𝓨 i))
    (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) : Measure (∀ i : Fin d, 𝓨 i) :=
  (Measure.pi lam).withDensity fun x ↦ (p x : ℝ≥0∞)

theorem gibbsTarget_def (lam : ∀ i : Fin d, Measure (𝓨 i)) (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) :
    gibbsTarget lam p = (Measure.pi lam).withDensity (fun x ↦ (p x : ℝ≥0∞)) := rfl

@[simp, grind =]
theorem gibbsTarget_apply_measurable (lam : ∀ i : Fin d, Measure (𝓨 i))
    (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) {A : Set (∀ i : Fin d, 𝓨 i)} (hA : MeasurableSet A) :
    gibbsTarget lam p A = ∫⁻ x in A, (p x : ℝ≥0∞) ∂(Measure.pi lam) :=
  withDensity_apply _ hA

theorem isProbabilityMeasure_gibbsTarget {lam : ∀ i : Fin d, Measure (𝓨 i)}
    {p : (∀ i : Fin d, 𝓨 i) → ℝ≥0} (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂(Measure.pi lam) = 1) :
    IsProbabilityMeasure (gibbsTarget lam p) := isProbabilityMeasure_withDensity hp_int

/-- When `p` is measurable and strictly positive everywhere, `gibbsTarget lam p` and
`Measure.pi lam` are mutually absolutely continuous. -/
theorem mutualAbsCont_gibbsTarget_pi {lam : ∀ i : Fin d, Measure (𝓨 i)}
    {p : (∀ i : Fin d, 𝓨 i) → ℝ≥0} (hp : Measurable p) (hp_pos : ∀ x, 0 < p x) :
    MutuallyAbsolutelyContinuous (gibbsTarget lam p) (Measure.pi lam) := by
  refine ⟨withDensity_absolutelyContinuous _ _, Measure.AbsolutelyContinuous.mk fun A hA h0 ↦ ?_⟩
  rw [gibbsTarget_apply_measurable lam p hA,
    setLIntegral_eq_zero_iff hA hp.coe_nnreal_ennreal] at h0
  have hae : ∀ᵐ x ∂(Measure.pi lam), x ∉ A := by
    filter_upwards [h0] with x hx hxA; exact (ENNReal.coe_pos.mpr (hp_pos x)).ne' (hx hxA)
  rw [ae_iff] at hae; simpa only [Classical.not_not, Set.ofPred_mem_eq] using hae

theorem absolutelyContinuous_gibbsTarget_iff {lam : ∀ i : Fin d, Measure (𝓨 i)}
    {p : (∀ i : Fin d, 𝓨 i) → ℝ≥0} (hp : Measurable p) (hp_pos : ∀ x, 0 < p x)
    (ν : Measure (∀ i : Fin d, 𝓨 i)) : ν ≪ gibbsTarget lam p ↔ ν ≪ Measure.pi lam := by
  have hmut := mutualAbsCont_gibbsTarget_pi (lam := lam) hp hp_pos
  exact ⟨fun h ↦ h.trans hmut.1, fun h ↦ h.trans hmut.2⟩

/-- The `i`-th coordinate normalising map `Z_i(x) = ∫ p(x^{i:w}) dλ_i(w)`. -/
noncomputable def gibbsNorm (lam : ∀ i : Fin d, Measure (𝓨 i))
    (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) (i : Fin d) (x : ∀ j : Fin d, 𝓨 j) : ℝ≥0∞ :=
  ∫⁻ w, (p (Function.update x i w) : ℝ≥0∞) ∂(lam i)

theorem gibbsNorm_def (lam : ∀ i : Fin d, Measure (𝓨 i)) (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0)
    (i : Fin d) (x : ∀ j : Fin d, 𝓨 j) :
    gibbsNorm lam p i x = ∫⁻ w, (p (Function.update x i w) : ℝ≥0∞) ∂(lam i) := rfl

theorem measurable_gibbsNorm (lam : ∀ i : Fin d, Measure (𝓨 i)) [∀ i, SigmaFinite (lam i)]
    {p : (∀ i : Fin d, 𝓨 i) → ℝ≥0} (hp : Measurable p) (i : Fin d) :
    Measurable (gibbsNorm lam p i) := by
  have hunc : Measurable (Function.uncurry fun x (w : 𝓨 i) ↦
      (p (Function.update x i w) : ℝ≥0∞)) := hp.coe_nnreal_ennreal.comp measurable_update'
  exact hunc.lintegral_prod_right

@[simp, grind =]
theorem gibbsNorm_update_self (lam : ∀ i : Fin d, Measure (𝓨 i)) (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0)
    (i : Fin d) (x : ∀ j : Fin d, 𝓨 j) (v : 𝓨 i) :
    gibbsNorm lam p i (Function.update x i v) = gibbsNorm lam p i x := by simp [gibbsNorm]

theorem gibbsNorm_eq_of_eq_of_ne (lam : ∀ i : Fin d, Measure (𝓨 i))
    (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) (i : Fin d) {x y : ∀ j : Fin d, 𝓨 j}
    (hxy : ∀ j ≠ i, x j = y j) : gibbsNorm lam p i x = gibbsNorm lam p i y := by
  refine lintegral_congr fun w ↦ ?_; congr 2; ext j
  by_cases hj : j = i; · subst hj; simp
  · simp [Function.update_of_ne hj, hxy j hj]

/-- Strict positivity `0 < gibbsNorm lam p i x` under `p > 0` and `∫ p dλ = 1`. -/
theorem gibbsNorm_pos {lam : ∀ i : Fin d, Measure (𝓨 i)} [∀ i, SigmaFinite (lam i)]
    {p : (∀ i : Fin d, 𝓨 i) → ℝ≥0} (hp : Measurable p) (hp_pos : ∀ x, 0 < p x)
    (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂(Measure.pi lam) = 1) (i : Fin d) (x : ∀ j : Fin d, 𝓨 j) :
    0 < gibbsNorm lam p i x := by
  by_contra hnot
  have hae : ∀ᵐ w ∂(lam i), (p (Function.update x i w) : ℝ≥0∞) = 0 :=
    (lintegral_eq_zero_iff (hp.comp (measurable_update x)).coe_nnreal_ennreal).mp
      (nonpos_iff_eq_zero.mp (not_lt.mp hnot))
  have hfalse : ∀ᵐ _ ∂(lam i), False := by
    filter_upwards [hae] with w hw
    exact (ENNReal.coe_pos.mpr (hp_pos (Function.update x i w))).ne' hw
  have hlam_zero : lam i = 0 := by
    rw [ae_iff] at hfalse; exact Measure.measure_univ_eq_zero.mp (by simpa using hfalse)
  have hmarg : (∫⋯∫⁻_{i}, (fun z ↦ (p z : ℝ≥0∞)) ∂lam) =
      (∫⋯∫⁻_{i}, (0 : (∀ j : Fin d, 𝓨 j) → ℝ≥0∞) ∂lam) := by
    rw [lmarginal_singleton, lmarginal_singleton]; ext z; simp [hlam_zero]
  have hint0 : ∫⁻ z, (p z : ℝ≥0∞) ∂(Measure.pi lam) = 0 := by
    simpa using lintegral_eq_of_lmarginal_eq (μ := lam) {i} hp.coe_nnreal_ennreal measurable_zero
      hmarg
  exact zero_ne_one (hint0.symm.trans hp_int)

theorem gibbsNorm_ne_zero {lam : ∀ i : Fin d, Measure (𝓨 i)} [∀ i, SigmaFinite (lam i)]
    {p : (∀ i : Fin d, 𝓨 i) → ℝ≥0} (hp : Measurable p) (hp_pos : ∀ x, 0 < p x)
    (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂(Measure.pi lam) = 1) (i : Fin d) (x : ∀ j : Fin d, 𝓨 j) :
    gibbsNorm lam p i x ≠ 0 := (gibbsNorm_pos hp hp_pos hp_int i x).ne'

/-- Everywhere existence of full conditional distributions: `∀ i x, gibbsNorm lam p i x < ⊤`. -/
def HasFullConditionals (lam : ∀ i : Fin d, Measure (𝓨 i))
    (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) : Prop :=
  ∀ i : Fin d, ∀ x : ∀ j : Fin d, 𝓨 j, gibbsNorm lam p i x < ⊤

theorem hasFullConditionals_def (lam : ∀ i : Fin d, Measure (𝓨 i))
    (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) :
    HasFullConditionals lam p = (∀ i : Fin d, ∀ x, gibbsNorm lam p i x < ⊤) := rfl

@[simp, grind =]
theorem hasFullConditionals_iff {lam : ∀ i : Fin d, Measure (𝓨 i)}
    {p : (∀ i : Fin d, 𝓨 i) → ℝ≥0} :
    HasFullConditionals lam p ↔ ∀ i : Fin d, ∀ x, gibbsNorm lam p i x < ⊤ := Iff.rfl

theorem HasFullConditionals.gibbsNorm_lt_top {lam : ∀ i : Fin d, Measure (𝓨 i)}
    {p : (∀ i : Fin d, 𝓨 i) → ℝ≥0} (h : HasFullConditionals lam p) (i : Fin d)
    (x : ∀ j : Fin d, 𝓨 j) : gibbsNorm lam p i x < ⊤ := h i x

theorem HasFullConditionals.gibbsNorm_ne_top {lam : ∀ i : Fin d, Measure (𝓨 i)}
    {p : (∀ i : Fin d, 𝓨 i) → ℝ≥0} (h : HasFullConditionals lam p) (i : Fin d)
    (x : ∀ j : Fin d, 𝓨 j) : gibbsNorm lam p i x ≠ ⊤ := (h i x).ne

end ProductSetting

section GibbsKernels

/-- Scalar multiple `c • κ` of a kernel by `c : ℝ≥0∞`. -/
noncomputable def gibbsScaleKernel {α : Type*} [MeasurableSpace α] (c : ℝ≥0∞)
    (κ : Kernel α α) : Kernel α α where
  toFun x := c • κ x
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heq : (fun x ↦ (c • κ x) s) = fun x ↦ c * κ x s := funext fun _ ↦ by simp
    exact heq ▸ measurable_const.mul (κ.measurable_coe hs)

variable {d : ℕ} {𝓨 : Fin d → Type*} [∀ i, MeasurableSpace (𝓨 i)]

private theorem gibbsCoordUnnorm_apply (lam : ∀ i : Fin d, Measure (𝓨 i))
    (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) (i : Fin d) (x : ∀ j : Fin d, 𝓨 j)
    {A : Set (∀ j : Fin d, 𝓨 j)} (hA : MeasurableSet A) :
    (((lam i).withDensity fun w ↦ (p (Function.update x i w) : ℝ≥0∞)).map
      (Function.update x i)) A =
      ∫⁻ w, A.indicator (fun z ↦ (p z : ℝ≥0∞)) (Function.update x i w) ∂(lam i) := by
  have hpre : MeasurableSet (Function.update x i ⁻¹' A) := hA.preimage (measurable_update x)
  rw [Measure.map_apply (measurable_update x) hA, withDensity_apply _ hpre,
    ← lintegral_indicator hpre]
  refine lintegral_congr fun w ↦ ?_; by_cases hw : Function.update x i w ∈ A <;> simp [hw]

private theorem measurable_gibbsCoordMeasure (lam : ∀ i : Fin d, Measure (𝓨 i))
    [∀ i, SigmaFinite (lam i)] {p : (∀ i : Fin d, 𝓨 i) → ℝ≥0} (hp : Measurable p) (i : Fin d) :
    Measurable fun x : ∀ j : Fin d, 𝓨 j ↦
      (gibbsNorm lam p i x)⁻¹ •
        (((lam i).withDensity fun w ↦ (p (Function.update x i w) : ℝ≥0∞)).map
          (Function.update x i)) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have hunc : Measurable (Function.uncurry fun (x : ∀ j : Fin d, 𝓨 j) (w : 𝓨 i) ↦
      A.indicator (fun z ↦ (p z : ℝ≥0∞)) (Function.update x i w)) :=
    (hp.coe_nnreal_ennreal.indicator hA).comp measurable_update'
  have heq : (fun x : ∀ j : Fin d, 𝓨 j ↦
      ((gibbsNorm lam p i x)⁻¹ •
        (((lam i).withDensity fun w ↦ (p (Function.update x i w) : ℝ≥0∞)).map
          (Function.update x i))) A) =
      fun x ↦ (gibbsNorm lam p i x)⁻¹ *
        ∫⁻ w, A.indicator (fun z ↦ (p z : ℝ≥0∞)) (Function.update x i w) ∂(lam i) := by
    ext x; rw [smul_apply, smul_eq_mul, gibbsCoordUnnorm_apply lam p i x hA]
  exact heq ▸ (measurable_gibbsNorm lam hp i).inv.mul hunc.lintegral_prod_right

/-- Completed `i`-th Gibbs coordinate kernel, coinciding with the conditional draw where
`gibbsNorm lam p i x < ⊤` and staying put (`Measure.dirac x`) where `gibbsNorm lam p i x = ⊤`. -/
noncomputable def gibbsCompletedCoordKernel (lam : ∀ i : Fin d, Measure (𝓨 i))
    [∀ i, SigmaFinite (lam i)] (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) (hp : Measurable p)
    (_hp_pos : ∀ x, 0 < p x) (_hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂(Measure.pi lam) = 1)
    (i : Fin d) : Kernel (∀ j : Fin d, 𝓨 j) (∀ j : Fin d, 𝓨 j) where
  toFun x :=
    @ite _ (gibbsNorm lam p i x < ⊤) (Classical.propDecidable _)
      ((gibbsNorm lam p i x)⁻¹ •
        (((lam i).withDensity fun w ↦ (p (Function.update x i w) : ℝ≥0∞)).map
          (Function.update x i)))
      (Measure.dirac x)
  measurable' := by
    exact Measurable.ite (measurableSet_lt (measurable_gibbsNorm lam hp i) measurable_const)
      (measurable_gibbsCoordMeasure lam hp i) Measure.measurable_dirac

theorem gibbsCompletedCoordKernel_apply_of_lt_top (lam : ∀ i : Fin d, Measure (𝓨 i))
    [∀ i, SigmaFinite (lam i)] (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) (hp : Measurable p)
    (hp_pos : ∀ x, 0 < p x) (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂(Measure.pi lam) = 1) (i : Fin d)
    {x : ∀ j : Fin d, 𝓨 j} (hx : gibbsNorm lam p i x < ⊤) :
    gibbsCompletedCoordKernel lam p hp hp_pos hp_int i x =
      (gibbsNorm lam p i x)⁻¹ •
        (((lam i).withDensity fun w ↦ (p (Function.update x i w) : ℝ≥0∞)).map
          (Function.update x i)) := by
  simp only [gibbsCompletedCoordKernel, Kernel.coe_mk, hx, ↓reduceIte]

@[simp]
theorem gibbsCompletedCoordKernel_apply_of_eq_top (lam : ∀ i : Fin d, Measure (𝓨 i))
    [∀ i, SigmaFinite (lam i)] (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) (hp : Measurable p)
    (hp_pos : ∀ x, 0 < p x) (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂(Measure.pi lam) = 1) (i : Fin d)
    {x : ∀ j : Fin d, 𝓨 j} (hx : gibbsNorm lam p i x = ⊤) :
    gibbsCompletedCoordKernel lam p hp hp_pos hp_int i x = Measure.dirac x := by
  simp only [gibbsCompletedCoordKernel, Kernel.coe_mk, hx, lt_self_iff_false, ↓reduceIte]

instance instIsMarkovKernelGibbsCompletedCoordKernel (lam : ∀ i : Fin d, Measure (𝓨 i))
    [∀ i, SigmaFinite (lam i)] (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) (hp : Measurable p)
    (hp_pos : ∀ x, 0 < p x) (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂(Measure.pi lam) = 1) (i : Fin d) :
    IsMarkovKernel (gibbsCompletedCoordKernel lam p hp hp_pos hp_int i) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rcases lt_or_eq_of_le (le_top : gibbsNorm lam p i x ≤ ⊤) with hx | hx
  · rw [gibbsCompletedCoordKernel_apply_of_lt_top lam p hp hp_pos hp_int i hx,
      smul_apply, smul_eq_mul, gibbsCoordUnnorm_apply lam p i x MeasurableSet.univ]
    simp only [indicator_univ]
    exact ENNReal.inv_mul_cancel (gibbsNorm_ne_zero hp hp_pos hp_int i x) hx.ne
  · rw [gibbsCompletedCoordKernel_apply_of_eq_top lam p hp hp_pos hp_int i hx, measure_univ]

/-- The completed coordinate kernel `gibbsCompletedCoordKernel` is reversible wrt
`gibbsTarget lam p`. -/
theorem gibbsCompletedCoordKernel_isReversible (lam : ∀ i : Fin d, Measure (𝓨 i))
    [∀ i, SigmaFinite (lam i)] (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) (hp : Measurable p)
    (hp_pos : ∀ x, 0 < p x) (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂(Measure.pi lam) = 1) (i : Fin d) :
    (gibbsCompletedCoordKernel lam p hp hp_pos hp_int i).IsReversible (gibbsTarget lam p) := by
  set K := gibbsCompletedCoordKernel lam p hp hp_pos hp_int i
  set G : Set (∀ j : Fin d, 𝓨 j) := {x | gibbsNorm lam p i x < ⊤}
  have hG : MeasurableSet G := measurableSet_lt (measurable_gibbsNorm lam hp i) measurable_const
  set I : Set (∀ j : Fin d, 𝓨 j) → (∀ j : Fin d, 𝓨 j) → ℝ≥0∞ := fun S x ↦
    ∫⁻ w, S.indicator (fun z ↦ (p z : ℝ≥0∞)) (Function.update x i w) ∂(lam i)
  intro A B hA hB
  have hsplit : ∀ (S T : Set (∀ j : Fin d, 𝓨 j)), MeasurableSet S → MeasurableSet T →
      ∫⁻ x in S, K x T ∂(gibbsTarget lam p) =
        (∫⁻ x in S ∩ G, K x T ∂(gibbsTarget lam p)) + gibbsTarget lam p ((S ∩ T) \ G) := by
    intro S T hS hT
    rw [← lintegral_inter_add_sdiff (f := fun x ↦ K x T) (μ := gibbsTarget lam p) S hG]
    congr 1
    rw [← lintegral_indicator (hS.diff hG), ← lintegral_indicator_one ((hS.inter hT).diff hG)]
    refine lintegral_congr fun x ↦ ?_
    by_cases hxG : x ∈ G
    · simp [hxG]
    · have htop : gibbsNorm lam p i x = ⊤ := top_unique (not_lt.mp hxG)
      by_cases hxS : x ∈ S
      · have hKT : K x T = T.indicator 1 x := by
          rw [gibbsCompletedCoordKernel_apply_of_eq_top lam p hp hp_pos hp_int i htop,
            Measure.dirac_apply' x hT]
        by_cases hxT : x ∈ T <;> simp [hxS, hxG, hxT, hKT]
      · simp [hxS, hxG]
  rw [hsplit A B hA hB, hsplit B A hB hA, Set.inter_comm A B]; congr 1
  rw [gibbsTarget_def,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hp.coe_nnreal_ennreal
      (K.measurable_coe hB) (hA.inter hG),
    setLIntegral_withDensity_eq_setLIntegral_mul _ hp.coe_nnreal_ennreal
      (K.measurable_coe hA) (hB.inter hG),
    ← lintegral_indicator (hA.inter hG), ← lintegral_indicator (hB.inter hG)]
  have hf_m : Measurable ((A ∩ G).indicator ((fun x ↦ (p x : ℝ≥0∞)) * fun x ↦ K x B)) :=
    (hp.coe_nnreal_ennreal.mul (K.measurable_coe hB)).indicator (hA.inter hG)
  have hg_m : Measurable ((B ∩ G).indicator ((fun x ↦ (p x : ℝ≥0∞)) * fun x ↦ K x A)) :=
    (hp.coe_nnreal_ennreal.mul (K.measurable_coe hA)).indicator (hB.inter hG)
  refine lintegral_eq_of_lmarginal_eq (μ := lam) {i} hf_m hg_m ?_
  rw [lmarginal_singleton, lmarginal_singleton]; ext x
  have hrow : ∀ (S T : Set (∀ j : Fin d, 𝓨 j)), MeasurableSet S → MeasurableSet T →
      (∫⁻ v, (S ∩ G).indicator ((fun z ↦ (p z : ℝ≥0∞)) * fun z ↦ K z T)
          (Function.update x i v) ∂(lam i)) =
        G.indicator (fun z ↦ (gibbsNorm lam p i z)⁻¹ * (I S z * I T z)) x := by
    intro S T hS hT
    by_cases hxG : x ∈ G
    · have hcongr : ∀ v : 𝓨 i,
          (S ∩ G).indicator ((fun z ↦ (p z : ℝ≥0∞)) * fun z ↦ K z T) (Function.update x i v) =
            S.indicator (fun z ↦ (p z : ℝ≥0∞)) (Function.update x i v) *
              ((gibbsNorm lam p i x)⁻¹ * I T x) := fun v ↦ by
        have hvG : Function.update x i v ∈ G := by simpa [G, gibbsNorm_update_self] using hxG
        have hKT : K (Function.update x i v) T = (gibbsNorm lam p i x)⁻¹ * I T x := by
          rw [gibbsCompletedCoordKernel_apply_of_lt_top lam p hp hp_pos hp_int i hvG,
            smul_apply, smul_eq_mul, gibbsCoordUnnorm_apply _ _ _ _ hT, gibbsNorm_update_self]
          simp only [Function.update_idem, I]
        by_cases hvS : Function.update x i v ∈ S <;> simp [hvS, hvG, hKT]
      have hS_m : Measurable fun v : 𝓨 i ↦
          S.indicator (fun z ↦ (p z : ℝ≥0∞)) (Function.update x i v) :=
        (hp.coe_nnreal_ennreal.indicator hS).comp (measurable_update x)
      simp_rw [hcongr]; rw [lintegral_mul_const _ hS_m, indicator_of_mem hxG]
      change I S x * ((gibbsNorm lam p i x)⁻¹ * I T x) =
        (gibbsNorm lam p i x)⁻¹ * (I S x * I T x)
      ring
    · have h0 : ∀ v : 𝓨 i, (S ∩ G).indicator ((fun z ↦ (p z : ℝ≥0∞)) * fun z ↦ K z T)
          (Function.update x i v) = 0 := fun v ↦
        indicator_of_notMem (fun h ↦ hxG (by simpa [G, gibbsNorm_update_self] using h.2)) _
      simp [hxG, h0]
  rw [hrow A B hA hB, hrow B A hB hA]; congr 2; ext z; rw [mul_comm (I A z) (I B z)]

theorem gibbsCompletedCoordKernel_invariant (lam : ∀ i : Fin d, Measure (𝓨 i))
    [∀ i, SigmaFinite (lam i)] (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) (hp : Measurable p)
    (hp_pos : ∀ x, 0 < p x) (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂(Measure.pi lam) = 1) (i : Fin d) :
    (gibbsCompletedCoordKernel lam p hp hp_pos hp_int i).Invariant (gibbsTarget lam p) :=
  (gibbsCompletedCoordKernel_isReversible lam p hp hp_pos hp_int i).invariant

theorem sum_uniformWeight_eq_one [NeZero d] : (∑ _i : Fin d, ((d : ℝ≥0)⁻¹ : ℝ≥0)) = 1 := by
  have hd : (d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hd]

/-- Weighted mixture of completed coordinate kernels `gibbsCompletedCoordKernel`. -/
noncomputable def gibbsCompletedWeightedKernel (lam : ∀ i : Fin d, Measure (𝓨 i))
    [∀ i, SigmaFinite (lam i)] (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) (hp : Measurable p)
    (hp_pos : ∀ x, 0 < p x) (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂(Measure.pi lam) = 1)
    (ω : Fin d → ℝ≥0) (_hω : ∑ i : Fin d, ω i = 1) :
    Kernel (∀ j : Fin d, 𝓨 j) (∀ j : Fin d, 𝓨 j) :=
  ∑ i : Fin d, gibbsScaleKernel (ω i : ℝ≥0∞) (gibbsCompletedCoordKernel lam p hp hp_pos hp_int i)

@[simp]
theorem gibbsCompletedWeightedKernel_apply (lam : ∀ i : Fin d, Measure (𝓨 i))
    [∀ i, SigmaFinite (lam i)] (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) (hp : Measurable p)
    (hp_pos : ∀ x, 0 < p x) (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂(Measure.pi lam) = 1)
    (ω : Fin d → ℝ≥0) (hω : ∑ i : Fin d, ω i = 1) (x : ∀ j : Fin d, 𝓨 j) :
    gibbsCompletedWeightedKernel lam p hp hp_pos hp_int ω hω x =
      ∑ i : Fin d, (ω i : ℝ≥0∞) • gibbsCompletedCoordKernel lam p hp hp_pos hp_int i x := by
  rw [gibbsCompletedWeightedKernel, sum_apply]; rfl

instance instIsMarkovKernelGibbsCompletedWeightedKernel (lam : ∀ i : Fin d, Measure (𝓨 i))
    [∀ i, SigmaFinite (lam i)] (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) (hp : Measurable p)
    (hp_pos : ∀ x, 0 < p x) (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂(Measure.pi lam) = 1)
    (ω : Fin d → ℝ≥0) (hω : ∑ i : Fin d, ω i = 1) :
    IsMarkovKernel (gibbsCompletedWeightedKernel lam p hp hp_pos hp_int ω hω) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [gibbsCompletedWeightedKernel_apply, sum_apply]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]; exact_mod_cast hω

theorem gibbsCompletedWeightedKernel_invariant (lam : ∀ i : Fin d, Measure (𝓨 i))
    [∀ i, SigmaFinite (lam i)] (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) (hp : Measurable p)
    (hp_pos : ∀ x, 0 < p x) (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂(Measure.pi lam) = 1)
    (ω : Fin d → ℝ≥0) (hω : ∑ i : Fin d, ω i = 1) :
    (gibbsCompletedWeightedKernel lam p hp hp_pos hp_int ω hω).Invariant (gibbsTarget lam p) := by
  set π := gibbsTarget lam p
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _)]
  simp_rw [gibbsCompletedWeightedKernel_apply, sum_apply, smul_apply, smul_eq_mul]
  have hm : ∀ i ∈ (Finset.univ : Finset (Fin d)), Measurable fun x ↦
      (ω i : ℝ≥0∞) * gibbsCompletedCoordKernel lam p hp hp_pos hp_int i x A :=
    fun i _ ↦ measurable_const.mul
      ((gibbsCompletedCoordKernel lam p hp hp_pos hp_int i).measurable_coe hA)
  rw [lintegral_finsetSum _ hm]
  have hsum : ∑ i : Fin d,
        ∫⁻ x, (ω i : ℝ≥0∞) * gibbsCompletedCoordKernel lam p hp hp_pos hp_int i x A ∂π =
      ∑ i : Fin d, (ω i : ℝ≥0∞) * π A := Finset.sum_congr rfl fun i _ ↦ by
    rw [lintegral_const_mul _
      ((gibbsCompletedCoordKernel lam p hp hp_pos hp_int i).measurable_coe hA),
      ← Measure.bind_apply hA (Kernel.aemeasurable _),
      (gibbsCompletedCoordKernel_invariant lam p hp hp_pos hp_int i).def]
  rw [hsum, ← Finset.sum_mul, show (∑ i : Fin d, (ω i : ℝ≥0∞)) = 1 by exact_mod_cast hω, one_mul]

/-- The `i`-th Gibbs coordinate kernel `P_i`, updating coordinate `i` from its full conditional. -/
noncomputable def gibbsCoordKernel (lam : ∀ i : Fin d, Measure (𝓨 i)) [∀ i, SigmaFinite (lam i)]
    (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) (hp : Measurable p) (_hp_pos : ∀ x, 0 < p x)
    (_hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂(Measure.pi lam) = 1) (_hcond : HasFullConditionals lam p)
    (i : Fin d) : Kernel (∀ j : Fin d, 𝓨 j) (∀ j : Fin d, 𝓨 j) where
  toFun x := (gibbsNorm lam p i x)⁻¹ •
    (((lam i).withDensity fun w ↦ (p (Function.update x i w) : ℝ≥0∞)).map (Function.update x i))
  measurable' := by exact measurable_gibbsCoordMeasure lam hp i

variable (lam : ∀ i : Fin d, Measure (𝓨 i)) [∀ i, SigmaFinite (lam i)]
  (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) (hp : Measurable p) (hp_pos : ∀ x, 0 < p x)
  (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂(Measure.pi lam) = 1) (hcond : HasFullConditionals lam p)

theorem gibbsCoordKernel_def (i : Fin d) (x : ∀ j : Fin d, 𝓨 j) :
    gibbsCoordKernel lam p hp hp_pos hp_int hcond i x =
      (gibbsNorm lam p i x)⁻¹ •
        (((lam i).withDensity fun w ↦ (p (Function.update x i w) : ℝ≥0∞)).map
          (Function.update x i)) := rfl

theorem gibbsCoordKernel_eq_completed (i : Fin d) :
    gibbsCoordKernel lam p hp hp_pos hp_int hcond i =
      gibbsCompletedCoordKernel lam p hp hp_pos hp_int i := by
  ext x A _; rw [gibbsCompletedCoordKernel_apply_of_lt_top lam p hp hp_pos hp_int i (hcond i x),
    gibbsCoordKernel_def]

@[simp, grind =]
theorem gibbsCoordKernel_apply_measurable (i : Fin d) (x : ∀ j : Fin d, 𝓨 j)
    {A : Set (∀ j : Fin d, 𝓨 j)} (hA : MeasurableSet A) :
    gibbsCoordKernel lam p hp hp_pos hp_int hcond i x A =
      (gibbsNorm lam p i x)⁻¹ *
        ∫⁻ w, A.indicator (fun z ↦ (p z : ℝ≥0∞)) (Function.update x i w) ∂(lam i) := by
  rw [gibbsCoordKernel_def, smul_apply, smul_eq_mul, gibbsCoordUnnorm_apply lam p i x hA]

theorem lintegral_gibbsCoordKernel (i : Fin d) (x : ∀ j : Fin d, 𝓨 j)
    {f : (∀ j : Fin d, 𝓨 j) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(gibbsCoordKernel lam p hp hp_pos hp_int hcond i x) =
      (gibbsNorm lam p i x)⁻¹ *
        ∫⁻ w, (p (Function.update x i w) : ℝ≥0∞) * f (Function.update x i w) ∂(lam i) := by
  have hp_m : Measurable fun w : 𝓨 i ↦ (p (Function.update x i w) : ℝ≥0∞) :=
    (hp.comp (measurable_update x)).coe_nnreal_ennreal
  have hf_m : Measurable fun w : 𝓨 i ↦ f (Function.update x i w) := hf.comp (measurable_update x)
  rw [gibbsCoordKernel_def, lintegral_smul_measure, smul_eq_mul,
    lintegral_map hf (measurable_update x),
    lintegral_withDensity_eq_lintegral_mul₀ hp_m.aemeasurable hf_m.aemeasurable]
  rfl

instance instIsMarkovKernelGibbsCoordKernel (i : Fin d) :
    IsMarkovKernel (gibbsCoordKernel lam p hp hp_pos hp_int hcond i) := by
  rw [gibbsCoordKernel_eq_completed]; infer_instance

@[simp, grind =]
theorem gibbsCoordKernel_update_self (i : Fin d) (x : ∀ j : Fin d, 𝓨 j) (v : 𝓨 i) :
    gibbsCoordKernel lam p hp hp_pos hp_int hcond i (Function.update x i v) =
      gibbsCoordKernel lam p hp hp_pos hp_int hcond i x := by
  ext A hA; simp [gibbsCoordKernel_apply_measurable _ _ _ _ _ _ _ _ hA]

theorem gibbsCoordKernel_eq_of_eq_of_ne (i : Fin d) {x y : ∀ j : Fin d, 𝓨 j}
    (hxy : ∀ j ≠ i, x j = y j) :
    gibbsCoordKernel lam p hp hp_pos hp_int hcond i x =
      gibbsCoordKernel lam p hp hp_pos hp_int hcond i y := by
  have hy : y = Function.update x i (y i) := by
    ext j; by_cases hj : j = i; · subst hj; simp
    · simp [Function.update_of_ne hj, (hxy j hj).symm]
  rw [hy, gibbsCoordKernel_update_self]

theorem gibbsCoordKernel_apply_eq_zero_of_disjoint (i : Fin d) (x : ∀ j : Fin d, 𝓨 j)
    {A : Set (∀ j : Fin d, 𝓨 j)} (hA : MeasurableSet A)
    (hdisj : Disjoint A (gibbsCoordLine x i)) :
    gibbsCoordKernel lam p hp hp_pos hp_int hcond i x A = 0 := by
  rw [gibbsCoordKernel_apply_measurable lam p hp hp_pos hp_int hcond i x hA]
  have h0 : ∀ w : 𝓨 i, A.indicator (fun z ↦ (p z : ℝ≥0∞)) (Function.update x i w) = 0 := fun w ↦
    indicator_of_notMem (hdisj.notMem_of_mem_right (update_mem_gibbsCoordLine x i w)) _
  simp [h0]

/-- Each Gibbs coordinate kernel is idempotent: `P_i ∘ₖ P_i = P_i`. -/
@[simp]
theorem gibbsCoordKernel_comp_self (i : Fin d) :
    gibbsCoordKernel lam p hp hp_pos hp_int hcond i ∘ₖ
        gibbsCoordKernel lam p hp hp_pos hp_int hcond i =
      gibbsCoordKernel lam p hp hp_pos hp_int hcond i := by
  set P := gibbsCoordKernel lam p hp hp_pos hp_int hcond i
  ext x A hA
  rw [Kernel.comp_apply' P P x hA,
    lintegral_gibbsCoordKernel lam p hp hp_pos hp_int hcond i x (P.measurable_coe hA)]
  have hconst : ∀ w : 𝓨 i, P (Function.update x i w) A = P x A := fun w ↦ by
    dsimp only [P]; rw [gibbsCoordKernel_update_self]
  have hw_m : Measurable fun w : 𝓨 i ↦ (p (Function.update x i w) : ℝ≥0∞) :=
    (hp.comp (measurable_update x)).coe_nnreal_ennreal
  simp_rw [hconst]; rw [lintegral_mul_const (P x A) hw_m, ← gibbsNorm_def, ← mul_assoc,
    ENNReal.inv_mul_cancel (gibbsNorm_ne_zero hp hp_pos hp_int i x) (hcond.gibbsNorm_ne_top i x),
    one_mul]

/-- The `n`-step Gibbs coordinate composition `P_{cs (n - 1)} ∘ₖ ⋯ ∘ₖ P_{cs 0}` ("first `cs 0`,
then `cs 1`, ..., then `cs (n - 1)`"). -/
noncomputable def gibbsSeqKernel :
    ∀ {n : ℕ}, (Fin n → Fin d) → Kernel (∀ j : Fin d, 𝓨 j) (∀ j : Fin d, 𝓨 j)
  | 0, _ => Kernel.id
  | m + 1, cs =>
      gibbsCoordKernel lam p hp hp_pos hp_int hcond (cs (Fin.last m)) ∘ₖ
        gibbsSeqKernel (Fin.init cs)

@[simp, grind =]
theorem gibbsSeqKernel_zero (cs : Fin 0 → Fin d) :
    gibbsSeqKernel lam p hp hp_pos hp_int hcond cs = Kernel.id := rfl

theorem gibbsSeqKernel_succ {m : ℕ} (cs : Fin (m + 1) → Fin d) :
    gibbsSeqKernel lam p hp hp_pos hp_int hcond cs =
      gibbsCoordKernel lam p hp hp_pos hp_int hcond (cs (Fin.last m)) ∘ₖ
        gibbsSeqKernel lam p hp hp_pos hp_int hcond (Fin.init cs) := rfl

@[simp, grind =]
theorem gibbsSeqKernel_snoc {m : ℕ} (cs : Fin m → Fin d) (i : Fin d) :
    gibbsSeqKernel lam p hp hp_pos hp_int hcond (Fin.snoc cs i) =
      gibbsCoordKernel lam p hp hp_pos hp_int hcond i ∘ₖ
        gibbsSeqKernel lam p hp hp_pos hp_int hcond cs := by
  rw [gibbsSeqKernel_succ, Fin.snoc_last, Fin.init_snoc]

@[simp]
theorem gibbsSeqKernel_singleton (cs : Fin 1 → Fin d) :
    gibbsSeqKernel lam p hp hp_pos hp_int hcond cs =
      gibbsCoordKernel lam p hp hp_pos hp_int hcond (cs 0) := by
  rw [gibbsSeqKernel_succ, gibbsSeqKernel_zero, Kernel.comp_id]; rfl

theorem gibbsSeqKernel_succ_right :
    ∀ {m : ℕ} (cs : Fin (m + 1) → Fin d),
      gibbsSeqKernel lam p hp hp_pos hp_int hcond cs =
        gibbsSeqKernel lam p hp hp_pos hp_int hcond (Fin.tail cs) ∘ₖ
          gibbsCoordKernel lam p hp hp_pos hp_int hcond (cs 0)
  | 0, cs => by rw [gibbsSeqKernel_singleton, gibbsSeqKernel_zero, Kernel.id_comp]
  | r + 1, cs => by
      have hinit0 : Fin.init cs 0 = cs 0 := rfl
      have htail_init : Fin.tail (Fin.init cs) = Fin.init (Fin.tail cs) := by ext k; rfl
      have hlast : cs (Fin.last (r + 1)) = Fin.tail cs (Fin.last r) := rfl
      rw [gibbsSeqKernel_succ, gibbsSeqKernel_succ_right (cs := Fin.init cs), hinit0,
        htail_init, hlast, ← Kernel.comp_assoc, ← gibbsSeqKernel_succ]

@[simp, grind =]
theorem gibbsSeqKernel_cons {m : ℕ} (i : Fin d) (cs : Fin m → Fin d) :
    gibbsSeqKernel lam p hp hp_pos hp_int hcond (Fin.cons i cs) =
      gibbsSeqKernel lam p hp hp_pos hp_int hcond cs ∘ₖ
        gibbsCoordKernel lam p hp hp_pos hp_int hcond i := by
  rw [gibbsSeqKernel_succ_right, Fin.tail_cons, Fin.cons_zero]

@[simp]
theorem gibbsSeqKernel_const (i : Fin d) {n : ℕ} [NeZero n] :
    gibbsSeqKernel lam p hp hp_pos hp_int hcond (fun _ : Fin n ↦ i) =
      gibbsCoordKernel lam p hp hp_pos hp_int hcond i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  induction m with
  | zero => exact gibbsSeqKernel_singleton lam p hp hp_pos hp_int hcond _
  | succ r ih =>
      rw [gibbsSeqKernel_succ]
      change gibbsCoordKernel lam p hp hp_pos hp_int hcond i ∘ₖ
          gibbsSeqKernel lam p hp hp_pos hp_int hcond (fun _ : Fin (r + 1) ↦ i) = _
      rw [ih, gibbsCoordKernel_comp_self]

instance instIsMarkovKernelGibbsSeqKernel {n : ℕ} (cs : Fin n → Fin d) :
    IsMarkovKernel (gibbsSeqKernel lam p hp hp_pos hp_int hcond cs) := by
  induction n with
  | zero => rw [gibbsSeqKernel_zero]; infer_instance
  | succ _ ih => rw [gibbsSeqKernel_succ]; have _ := ih (Fin.init cs); infer_instance

/-- The systematic-scan Gibbs kernel `T_{\mathrm{sc}} = P_{d - 1} ∘ₖ ⋯ ∘ₖ P_0`. -/
noncomputable def gibbsSysScanKernel : Kernel (∀ j : Fin d, 𝓨 j) (∀ j : Fin d, 𝓨 j) :=
  gibbsSeqKernel lam p hp hp_pos hp_int hcond id

theorem gibbsSysScanKernel_def :
    gibbsSysScanKernel lam p hp hp_pos hp_int hcond =
      gibbsSeqKernel lam p hp hp_pos hp_int hcond id := rfl

instance instIsMarkovKernelGibbsSysScanKernel :
    IsMarkovKernel (gibbsSysScanKernel lam p hp hp_pos hp_int hcond) := by
  rw [gibbsSysScanKernel_def]; infer_instance

/-- The weighted random-scan Gibbs kernel `T_ω = ∑_{i : Fin d} ω_i P_i` for weights summing to
`1`. -/
noncomputable def gibbsWeightedKernel (ω : Fin d → ℝ≥0) (hω : ∑ i : Fin d, ω i = 1) :
    Kernel (∀ j : Fin d, 𝓨 j) (∀ j : Fin d, 𝓨 j) :=
  let _ := hcond
  gibbsCompletedWeightedKernel lam p hp hp_pos hp_int ω hω

@[simp, grind =]
theorem gibbsWeightedKernel_apply (ω : Fin d → ℝ≥0) (hω : ∑ i : Fin d, ω i = 1)
    (x : ∀ j : Fin d, 𝓨 j) :
    gibbsWeightedKernel lam p hp hp_pos hp_int hcond ω hω x =
      ∑ i : Fin d, (ω i : ℝ≥0∞) • gibbsCoordKernel lam p hp hp_pos hp_int hcond i x := by
  rw [gibbsWeightedKernel, gibbsCompletedWeightedKernel_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [gibbsCoordKernel_eq_completed]

theorem gibbsWeightedKernel_apply_set (ω : Fin d → ℝ≥0) (hω : ∑ i : Fin d, ω i = 1)
    (x : ∀ j : Fin d, 𝓨 j) (A : Set (∀ j : Fin d, 𝓨 j)) :
    gibbsWeightedKernel lam p hp hp_pos hp_int hcond ω hω x A =
      ∑ i : Fin d, (ω i : ℝ≥0∞) * gibbsCoordKernel lam p hp hp_pos hp_int hcond i x A := by
  simp [gibbsWeightedKernel_apply]

instance instIsMarkovKernelGibbsWeightedKernel (ω : Fin d → ℝ≥0) (hω : ∑ i : Fin d, ω i = 1) :
    IsMarkovKernel (gibbsWeightedKernel lam p hp hp_pos hp_int hcond ω hω) := by
  rw [gibbsWeightedKernel]; infer_instance

/-- The uniform random-scan Gibbs kernel `T_{\mathrm{rs}} = (1 / d) ∑_{i : Fin d} P_i`. -/
noncomputable def gibbsRandScanKernel [NeZero d] :
    Kernel (∀ j : Fin d, 𝓨 j) (∀ j : Fin d, 𝓨 j) :=
  gibbsWeightedKernel lam p hp hp_pos hp_int hcond (fun _ ↦ (d : ℝ≥0)⁻¹) sum_uniformWeight_eq_one

theorem gibbsRandScanKernel_eq_gibbsWeightedKernel [NeZero d] :
    gibbsRandScanKernel lam p hp hp_pos hp_int hcond =
      gibbsWeightedKernel lam p hp hp_pos hp_int hcond (fun _ ↦ (d : ℝ≥0)⁻¹)
        sum_uniformWeight_eq_one := rfl

@[simp, grind =]
theorem gibbsRandScanKernel_apply [NeZero d] (x : ∀ j : Fin d, 𝓨 j) :
    gibbsRandScanKernel lam p hp hp_pos hp_int hcond x =
      ∑ i : Fin d, (d : ℝ≥0∞)⁻¹ • gibbsCoordKernel lam p hp hp_pos hp_int hcond i x := by
  simp [gibbsRandScanKernel]

theorem gibbsRandScanKernel_apply_set [NeZero d] (x : ∀ j : Fin d, 𝓨 j)
    (A : Set (∀ j : Fin d, 𝓨 j)) :
    gibbsRandScanKernel lam p hp hp_pos hp_int hcond x A =
      (d : ℝ≥0∞)⁻¹ * ∑ i : Fin d, gibbsCoordKernel lam p hp hp_pos hp_int hcond i x A := by
  simp [gibbsRandScanKernel_apply, Finset.mul_sum]

instance instIsMarkovKernelGibbsRandScanKernel [NeZero d] :
    IsMarkovKernel (gibbsRandScanKernel lam p hp hp_pos hp_int hcond) := by
  rw [gibbsRandScanKernel_eq_gibbsWeightedKernel]; infer_instance

/-- Path expansion of the `n`-th power of `gibbsWeightedKernel` over `cs : Fin n → Fin d`. -/
theorem gibbsWeightedKernel_pow_apply (ω : Fin d → ℝ≥0) (hω : ∑ i : Fin d, ω i = 1)
    (n : ℕ) (x : ∀ j : Fin d, 𝓨 j) :
    ((gibbsWeightedKernel lam p hp hp_pos hp_int hcond ω hω ^ n :
        Kernel (∀ j : Fin d, 𝓨 j) (∀ j : Fin d, 𝓨 j)) x) =
      ∑ cs : Fin n → Fin d,
        (∏ k : Fin n, (ω (cs k) : ℝ≥0∞)) •
          gibbsSeqKernel lam p hp hp_pos hp_int hcond cs x := by
  induction n with
  | zero => ext A hA; simp [Kernel.one_def]
  | succ m ih =>
      set T := gibbsWeightedKernel lam p hp hp_pos hp_int hcond ω hω
      ext A hA
      have hpow : (T ^ (m + 1) : Kernel _ _) = T ∘ₖ (T ^ m : Kernel _ _) := by
        rw [Nat.add_comm m 1, pow_add, pow_one]; rfl
      rw [hpow, Kernel.comp_apply' T (T ^ m) x hA, ih, lintegral_finsetSum_measure]
      have hm_i : ∀ i ∈ (Finset.univ : Finset (Fin d)), Measurable fun z ↦
          (ω i : ℝ≥0∞) * gibbsCoordKernel lam p hp hp_pos hp_int hcond i z A :=
        fun i _ ↦ measurable_const.mul
          ((gibbsCoordKernel lam p hp hp_pos hp_int hcond i).measurable_coe hA)
      have hstep : ∑ cs₀ : Fin m → Fin d,
            ∫⁻ z, T z A ∂((∏ k : Fin m, (ω (cs₀ k) : ℝ≥0∞)) •
              gibbsSeqKernel lam p hp hp_pos hp_int hcond cs₀ x) =
          ∑ q : Fin d × (Fin m → Fin d),
            ((∏ k : Fin m, (ω (q.2 k) : ℝ≥0∞)) * (ω q.1 : ℝ≥0∞)) *
              (gibbsCoordKernel lam p hp hp_pos hp_int hcond q.1 ∘ₖ
                gibbsSeqKernel lam p hp hp_pos hp_int hcond q.2) x A := by
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun cs₀ _ ↦ ?_
        rw [lintegral_smul_measure, smul_eq_mul]
        dsimp only [T]
        simp_rw [gibbsWeightedKernel_apply_set lam p hp hp_pos hp_int hcond ω hω _ A]
        rw [lintegral_finsetSum _ hm_i, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [lintegral_const_mul _
          ((gibbsCoordKernel lam p hp hp_pos hp_int hcond i).measurable_coe hA),
          ← Kernel.comp_apply' _ _ x hA, mul_assoc]
      rw [hstep]; simp only [sum_apply, smul_apply, smul_eq_mul]
      refine (Equiv.sum_comp (Fin.snocEquiv fun _ : Fin (m + 1) ↦ Fin d)
        (fun cs : Fin (m + 1) → Fin d ↦ (∏ k : Fin (m + 1), (ω (cs k) : ℝ≥0∞)) *
          gibbsSeqKernel lam p hp hp_pos hp_int hcond cs x A)).symm.trans ?_ |> Eq.symm
      refine Fintype.sum_congr _ _ fun ⟨i, cs₀⟩ ↦ ?_
      change (∏ k : Fin (m + 1), (ω (@Fin.snoc m (fun _ ↦ Fin d) cs₀ i k) : ℝ≥0∞)) *
          gibbsSeqKernel lam p hp hp_pos hp_int hcond (@Fin.snoc m (fun _ ↦ Fin d) cs₀ i) x A = _
      rw [Fin.prod_univ_castSucc, Fin.snoc_last, gibbsSeqKernel_snoc]
      congr 2; exact Finset.prod_congr rfl fun k _ ↦ by simp [Fin.snoc_castSucc]

theorem gibbsWeightedKernel_pow_comp (ω : Fin d → ℝ≥0) (hω : ∑ i : Fin d, ω i = 1)
    (n : ℕ) (μ : Measure (∀ j : Fin d, 𝓨 j)) :
    ((gibbsWeightedKernel lam p hp hp_pos hp_int hcond ω hω ^ n :
        Kernel (∀ j : Fin d, 𝓨 j) (∀ j : Fin d, 𝓨 j)) ∘ₘ μ) =
      ∑ cs : Fin n → Fin d,
        (∏ k : Fin n, (ω (cs k) : ℝ≥0∞)) •
          (gibbsSeqKernel lam p hp hp_pos hp_int hcond cs ∘ₘ μ) := by
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _)]
  simp_rw [gibbsWeightedKernel_pow_apply lam p hp hp_pos hp_int hcond ω hω n,
    sum_apply, smul_apply, smul_eq_mul]
  have hm_cs : ∀ cs ∈ (Finset.univ : Finset (Fin n → Fin d)), Measurable fun z ↦
      (∏ k : Fin n, (ω (cs k) : ℝ≥0∞)) *
        gibbsSeqKernel lam p hp hp_pos hp_int hcond cs z A :=
    fun cs _ ↦ measurable_const.mul
      ((gibbsSeqKernel lam p hp hp_pos hp_int hcond cs).measurable_coe hA)
  rw [lintegral_finsetSum _ hm_cs]
  refine Finset.sum_congr rfl fun cs _ ↦ ?_
  rw [lintegral_const_mul _ ((gibbsSeqKernel lam p hp hp_pos hp_int hcond cs).measurable_coe hA),
    Measure.bind_apply hA (Kernel.aemeasurable _)]

theorem gibbsRandScanKernel_pow_apply [NeZero d] (n : ℕ) (x : ∀ j : Fin d, 𝓨 j) :
    ((gibbsRandScanKernel lam p hp hp_pos hp_int hcond ^ n :
        Kernel (∀ j : Fin d, 𝓨 j) (∀ j : Fin d, 𝓨 j)) x) =
      ∑ cs : Fin n → Fin d,
        ((d : ℝ≥0∞) ^ n)⁻¹ • gibbsSeqKernel lam p hp hp_pos hp_int hcond cs x := by
  rw [gibbsRandScanKernel_eq_gibbsWeightedKernel, gibbsWeightedKernel_pow_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [ENNReal.inv_pow]

theorem gibbsRandScanKernel_pow_comp [NeZero d] (n : ℕ) (μ : Measure (∀ j : Fin d, 𝓨 j)) :
    ((gibbsRandScanKernel lam p hp hp_pos hp_int hcond ^ n :
        Kernel (∀ j : Fin d, 𝓨 j) (∀ j : Fin d, 𝓨 j)) ∘ₘ μ) =
      ∑ cs : Fin n → Fin d,
        ((d : ℝ≥0∞) ^ n)⁻¹ • (gibbsSeqKernel lam p hp hp_pos hp_int hcond cs ∘ₘ μ) := by
  rw [gibbsRandScanKernel_eq_gibbsWeightedKernel, gibbsWeightedKernel_pow_comp]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [ENNReal.inv_pow]

theorem smul_gibbsSeqKernel_le_gibbsWeightedKernel_pow (ω : Fin d → ℝ≥0)
    (hω : ∑ i : Fin d, ω i = 1) {n : ℕ} (cs : Fin n → Fin d) (x : ∀ j : Fin d, 𝓨 j) :
    (∏ k : Fin n, (ω (cs k) : ℝ≥0∞)) • gibbsSeqKernel lam p hp hp_pos hp_int hcond cs x ≤
      ((gibbsWeightedKernel lam p hp hp_pos hp_int hcond ω hω ^ n :
          Kernel (∀ j : Fin d, 𝓨 j) (∀ j : Fin d, 𝓨 j)) x) := by
  rw [gibbsWeightedKernel_pow_apply]
  exact Finset.single_le_sum (f := fun cs' : Fin n → Fin d ↦
    (∏ k : Fin n, (ω (cs' k) : ℝ≥0∞)) • gibbsSeqKernel lam p hp hp_pos hp_int hcond cs' x)
    (fun _ _ ↦ Measure.zero_le _) (Finset.mem_univ cs)

theorem smul_gibbsSeqKernel_le_gibbsRandScanKernel_pow [NeZero d] {n : ℕ}
    (cs : Fin n → Fin d) (x : ∀ j : Fin d, 𝓨 j) :
    ((d : ℝ≥0∞) ^ n)⁻¹ • gibbsSeqKernel lam p hp hp_pos hp_int hcond cs x ≤
      ((gibbsRandScanKernel lam p hp hp_pos hp_int hcond ^ n :
          Kernel (∀ j : Fin d, 𝓨 j) (∀ j : Fin d, 𝓨 j)) x) := by
  rw [gibbsRandScanKernel_pow_apply]
  exact Finset.single_le_sum (f := fun cs' : Fin n → Fin d ↦
    ((d : ℝ≥0∞) ^ n)⁻¹ • gibbsSeqKernel lam p hp hp_pos hp_int hcond cs' x)
    (fun _ _ ↦ Measure.zero_le _) (Finset.mem_univ cs)

/-- Each Gibbs coordinate kernel `P_i` is reversible with respect to `gibbsTarget lam p`. -/
theorem gibbsCoordKernel_isReversible (i : Fin d) :
    (gibbsCoordKernel lam p hp hp_pos hp_int hcond i).IsReversible (gibbsTarget lam p) := by
  rw [gibbsCoordKernel_eq_completed]
  exact gibbsCompletedCoordKernel_isReversible lam p hp hp_pos hp_int i

theorem gibbsCoordKernel_invariant (i : Fin d) :
    (gibbsCoordKernel lam p hp hp_pos hp_int hcond i).Invariant (gibbsTarget lam p) :=
  (gibbsCoordKernel_isReversible lam p hp hp_pos hp_int hcond i).invariant

theorem gibbsSeqKernel_invariant {n : ℕ} (cs : Fin n → Fin d) :
    (gibbsSeqKernel lam p hp hp_pos hp_int hcond cs).Invariant (gibbsTarget lam p) := by
  induction n with
  | zero => rw [gibbsSeqKernel_zero]; exact Measure.id_comp
  | succ _ ih =>
      rw [gibbsSeqKernel_succ]
      exact (gibbsCoordKernel_invariant lam p hp hp_pos hp_int hcond _).comp (ih (Fin.init cs))

theorem gibbsSysScanKernel_invariant :
    (gibbsSysScanKernel lam p hp hp_pos hp_int hcond).Invariant (gibbsTarget lam p) :=
  gibbsSeqKernel_invariant lam p hp hp_pos hp_int hcond id

theorem gibbsWeightedKernel_invariant (ω : Fin d → ℝ≥0) (hω : ∑ i : Fin d, ω i = 1) :
    (gibbsWeightedKernel lam p hp hp_pos hp_int hcond ω hω).Invariant (gibbsTarget lam p) :=
  gibbsCompletedWeightedKernel_invariant lam p hp hp_pos hp_int ω hω

theorem gibbsRandScanKernel_invariant [NeZero d] :
    (gibbsRandScanKernel lam p hp hp_pos hp_int hcond).Invariant (gibbsTarget lam p) :=
  gibbsWeightedKernel_invariant lam p hp hp_pos hp_int hcond _ _

end GibbsKernels

section TrajectoryScanAndRefresh

variable {d : ℕ} {𝓨 : Fin d → Type*}

private def gibbsSeqState :
    ∀ {n : ℕ} (_x : ∀ j : Fin d, 𝓨 j) (cs : Fin n → Fin d),
      (∀ k : Fin n, 𝓨 (cs k)) → ∀ j : Fin d, 𝓨 j
  | 0, x, _, _ => x
  | _ + 1, x, cs, w =>
      gibbsSeqState (Function.update x (cs 0) (w 0)) (fun k ↦ cs k.succ) (fun k ↦ w k.succ)

private theorem gibbsSeqState_self_eq (x y : ∀ j : Fin d, 𝓨 j) :
    ∀ (m k : ℕ) (_hkm : k + m = d) (f : Fin m → Fin d) (_hf : ∀ s : Fin m, (f s).1 = k + s.1),
      gibbsSeqState (gibbsSplice x y ⟨k, by omega⟩) f (fun s : Fin m ↦ y (f s)) = y
  | 0, k, hkm, _, _ => by
      have hk : (⟨k, by omega⟩ : Fin (d + 1)) = Fin.last d := Fin.ext (by simpa using hkm)
      rw [gibbsSeqState, hk, gibbsSplice_last]
  | r + 1, k, hkm, f, hf => by
      have hf0 : f 0 = ⟨k, by omega⟩ := Fin.ext (by simpa using hf 0)
      have hupd : Function.update (gibbsSplice x y ⟨k, by omega⟩) (f 0) (y (f 0)) =
          gibbsSplice x y ⟨k + 1, by omega⟩ := by
        rw [hf0]; exact update_gibbsSplice_castSucc x y ⟨k, by omega⟩
      rw [gibbsSeqState, hupd]
      exact gibbsSeqState_self_eq x y r (k + 1) (by omega) (fun s ↦ f s.succ) fun s ↦ by
        have hs := hf s.succ; simp only [Fin.val_succ] at hs ⊢; omega

private theorem gibbsSeqState_eq_of_forall_ne {j : Fin d} :
    ∀ {n : ℕ} (x : ∀ i : Fin d, 𝓨 i) (cs : Fin n → Fin d) (_h : ∀ k : Fin n, cs k ≠ j)
      (w : ∀ k : Fin n, 𝓨 (cs k)), gibbsSeqState x cs w j = x j
  | 0, _, _, _, _ => rfl
  | _ + 1, x, cs, h, w => by
      rw [gibbsSeqState, gibbsSeqState_eq_of_forall_ne _ (fun k ↦ cs k.succ) (fun k ↦ h k.succ),
        Function.update_of_ne (Ne.symm (h 0))]

private theorem gibbsSeqState_eq_last_visit {j : Fin d} :
    ∀ {n : ℕ} (x : ∀ i : Fin d, 𝓨 i) (cs : Fin n → Fin d) (w : ∀ k : Fin n, 𝓨 (cs k))
      (k₀ : Fin n) (h₀ : cs k₀ = j) (_hlast : ∀ k : Fin n, k₀ < k → cs k ≠ j),
      gibbsSeqState x cs w j = h₀ ▸ w k₀
  | 0, _, _, _, k₀, _, _ => Fin.elim0 k₀
  | _ + 1, x, cs, w, k₀, h₀, hlast => by
      cases k₀ using Fin.cases with
      | zero =>
          rw [gibbsSeqState, gibbsSeqState_eq_of_forall_ne _ (fun k ↦ cs k.succ)
            (fun k ↦ hlast k.succ (Fin.succ_pos k))]
          subst h₀; exact Function.update_self (cs 0) (w 0) x
      | succ k₁ =>
          rw [gibbsSeqState]
          exact gibbsSeqState_eq_last_visit (Function.update x (cs 0) (w 0)) (fun k ↦ cs k.succ)
            (fun k ↦ w k.succ) k₁ h₀ (fun k hk ↦ hlast k.succ (Fin.succ_lt_succ_iff.mpr hk))

variable [∀ i, MeasurableSpace (𝓨 i)]

private noncomputable def gibbsSeqWeight (lam : ∀ i : Fin d, Measure (𝓨 i))
    (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) :
    ∀ {n : ℕ} (_x : ∀ j : Fin d, 𝓨 j) (cs : Fin n → Fin d),
      (∀ k : Fin n, 𝓨 (cs k)) → ℝ≥0∞
  | 0, _, _, _ => 1
  | _ + 1, x, cs, w =>
      ((gibbsNorm lam p (cs 0) x)⁻¹ * (p (Function.update x (cs 0) (w 0)) : ℝ≥0∞)) *
        gibbsSeqWeight lam p (Function.update x (cs 0) (w 0)) (fun k ↦ cs k.succ)
          (fun k ↦ w k.succ)

private theorem measurable_gibbsSeqState :
    ∀ {n : ℕ} (cs : Fin n → Fin d),
      Measurable fun q : (∀ j : Fin d, 𝓨 j) × (∀ k : Fin n, 𝓨 (cs k)) ↦
        gibbsSeqState q.1 cs q.2
  | 0, _ => measurable_fst
  | m + 1, cs => by
      have h1 : Measurable fun q : (∀ j : Fin d, 𝓨 j) × (∀ k, 𝓨 (cs k)) ↦
          Function.update q.1 (cs 0) (q.2 0) :=
        (measurable_update' (a := cs 0)).comp
          (measurable_fst.prodMk ((measurable_pi_apply (0 : Fin (m + 1))).comp measurable_snd))
      have h2 : Measurable fun q : (∀ j : Fin d, 𝓨 j) × (∀ k, 𝓨 (cs k)) ↦
          (fun k : Fin m ↦ q.2 k.succ : ∀ k : Fin m, 𝓨 (cs k.succ)) :=
        measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k.succ).comp measurable_snd
      exact (measurable_gibbsSeqState (fun k ↦ cs k.succ)).comp (h1.prodMk h2)

private theorem measurable_gibbsSeqWeight (lam : ∀ i : Fin d, Measure (𝓨 i))
    [∀ i, SigmaFinite (lam i)] {p : (∀ i : Fin d, 𝓨 i) → ℝ≥0} (hp : Measurable p) :
    ∀ {n : ℕ} (cs : Fin n → Fin d),
      Measurable fun q : (∀ j : Fin d, 𝓨 j) × (∀ k : Fin n, 𝓨 (cs k)) ↦
        gibbsSeqWeight lam p q.1 cs q.2
  | 0, _ => measurable_const
  | m + 1, cs => by
      have hupd : Measurable fun q : (∀ j : Fin d, 𝓨 j) × (∀ k, 𝓨 (cs k)) ↦
          Function.update q.1 (cs 0) (q.2 0) :=
        (measurable_update' (a := cs 0)).comp
          (measurable_fst.prodMk ((measurable_pi_apply (0 : Fin (m + 1))).comp measurable_snd))
      have htail : Measurable fun q : (∀ j : Fin d, 𝓨 j) × (∀ k, 𝓨 (cs k)) ↦
          (fun k : Fin m ↦ q.2 k.succ : ∀ k : Fin m, 𝓨 (cs k.succ)) :=
        measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k.succ).comp measurable_snd
      have hhead : Measurable fun q : (∀ j : Fin d, 𝓨 j) × (∀ k, 𝓨 (cs k)) ↦
          (gibbsNorm lam p (cs 0) q.1)⁻¹ * (p (Function.update q.1 (cs 0) (q.2 0)) : ℝ≥0∞) :=
        ((measurable_gibbsNorm lam hp (cs 0)).comp measurable_fst).inv.mul
          (hp.coe_nnreal_ennreal.comp hupd)
      exact hhead.mul
        ((measurable_gibbsSeqWeight lam hp (fun k ↦ cs k.succ)).comp (hupd.prodMk htail))

private theorem lintegral_gibbsSeqKernel (lam : ∀ i : Fin d, Measure (𝓨 i))
    [∀ i, SigmaFinite (lam i)] (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) (hp : Measurable p)
    (hp_pos : ∀ x, 0 < p x) (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂(Measure.pi lam) = 1)
    (hcond : HasFullConditionals lam p) :
    ∀ {n : ℕ} (cs : Fin n → Fin d) (x : ∀ j : Fin d, 𝓨 j)
      {f : (∀ j : Fin d, 𝓨 j) → ℝ≥0∞} (_hf : Measurable f),
      ∫⁻ z, f z ∂(gibbsSeqKernel lam p hp hp_pos hp_int hcond cs x) =
        ∫⁻ w : (∀ k : Fin n, 𝓨 (cs k)),
          gibbsSeqWeight lam p x cs w * f (gibbsSeqState x cs w)
          ∂(Measure.pi fun k : Fin n ↦ lam (cs k))
  | 0, cs, x, f, hf => by
      rw [gibbsSeqKernel_zero, Kernel.id_apply, lintegral_dirac' _ hf,
        Measure.pi_of_empty (fun k : Fin 0 ↦ lam (cs k)), lintegral_dirac' _ (by fun_prop)]
      simp [gibbsSeqWeight, gibbsSeqState]
  | m + 1, cs, x, f, hf => by
      set K_tail := gibbsSeqKernel lam p hp hp_pos hp_int hcond (Fin.tail cs)
      have hK_m : Measurable fun z ↦ ∫⁻ y, f y ∂(K_tail z) := hf.lintegral_kernel
      rw [gibbsSeqKernel_succ_right, Kernel.lintegral_comp _ _ _ hf,
        lintegral_gibbsCoordKernel lam p hp hp_pos hp_int hcond (cs 0) x hK_m]
      have hinner : ∀ w₀ : 𝓨 (cs 0),
          (gibbsNorm lam p (cs 0) x)⁻¹ *
              ((p (Function.update x (cs 0) w₀) : ℝ≥0∞) *
                ∫⁻ z, f z ∂(K_tail (Function.update x (cs 0) w₀))) =
            ∫⁻ w_tail : (∀ k : Fin m, 𝓨 (cs k.succ)),
              ((gibbsNorm lam p (cs 0) x)⁻¹ * (p (Function.update x (cs 0) w₀) : ℝ≥0∞)) *
                gibbsSeqWeight lam p (Function.update x (cs 0) w₀) (fun k ↦ cs k.succ) w_tail *
                f (gibbsSeqState (Function.update x (cs 0) w₀) (fun k ↦ cs k.succ) w_tail)
              ∂(Measure.pi fun k : Fin m ↦ lam (cs k.succ)) := fun w₀ ↦ by
        change (gibbsNorm lam p (cs 0) x)⁻¹ *
            ((p (Function.update x (cs 0) w₀) : ℝ≥0∞) *
              ∫⁻ z, f z ∂(gibbsSeqKernel lam p hp hp_pos hp_int hcond (fun k ↦ cs k.succ)
                (Function.update x (cs 0) w₀))) = _
        rw [lintegral_gibbsSeqKernel lam p hp hp_pos hp_int hcond (fun k ↦ cs k.succ)
          (Function.update x (cs 0) w₀) hf, ← mul_assoc]
        have hmeas_wt : Measurable fun w_tail : (∀ k : Fin m, 𝓨 (cs k.succ)) ↦
            gibbsSeqWeight lam p (Function.update x (cs 0) w₀) (fun k ↦ cs k.succ) w_tail *
              f (gibbsSeqState (Function.update x (cs 0) w₀) (fun k ↦ cs k.succ) w_tail) :=
          ((measurable_gibbsSeqWeight lam hp (fun k ↦ cs k.succ)).comp
            (measurable_const.prodMk measurable_id)).mul
            (hf.comp ((measurable_gibbsSeqState (fun k ↦ cs k.succ)).comp
              (measurable_const.prodMk measurable_id)))
        rw [← lintegral_const_mul _ hmeas_wt]
        exact lintegral_congr fun _ ↦ (mul_assoc _ _ _).symm
      have hw₀_m : Measurable fun w₀ : 𝓨 (cs 0) ↦
          (p (Function.update x (cs 0) w₀) : ℝ≥0∞) *
            ∫⁻ z, f z ∂(K_tail (Function.update x (cs 0) w₀)) :=
        (hp.comp (measurable_update x)).coe_nnreal_ennreal.mul (hK_m.comp (measurable_update x))
      rw [← lintegral_const_mul _ hw₀_m]; simp_rw [hinner]
      set F : 𝓨 (cs 0) × (∀ k : Fin m, 𝓨 (cs k.succ)) → ℝ≥0∞ := fun q ↦
        ((gibbsNorm lam p (cs 0) x)⁻¹ * (p (Function.update x (cs 0) q.1) : ℝ≥0∞)) *
          gibbsSeqWeight lam p (Function.update x (cs 0) q.1) (fun k ↦ cs k.succ) q.2 *
          f (gibbsSeqState (Function.update x (cs 0) q.1) (fun k ↦ cs k.succ) q.2)
      have hF_meas : Measurable F := by
        have hupd : Measurable fun q : 𝓨 (cs 0) × (∀ k : Fin m, 𝓨 (cs k.succ)) ↦
            Function.update x (cs 0) q.1 := (measurable_update x).comp measurable_fst
        exact ((measurable_const.mul (hp.coe_nnreal_ennreal.comp hupd)).mul
          ((measurable_gibbsSeqWeight lam hp (fun k ↦ cs k.succ)).comp
            (hupd.prodMk measurable_snd))).mul
          (hf.comp ((measurable_gibbsSeqState (fun k ↦ cs k.succ)).comp
            (hupd.prodMk measurable_snd)))
      have hmp : MeasurePreserving
          (MeasurableEquiv.piFinSuccAbove (fun k : Fin (m + 1) ↦ 𝓨 (cs k)) 0)
          (Measure.pi fun k : Fin (m + 1) ↦ lam (cs k))
          ((lam (cs 0)).prod (Measure.pi fun k : Fin m ↦ lam (cs k.succ))) :=
        measurePreserving_piFinSuccAbove (fun k : Fin (m + 1) ↦ lam (cs k)) 0
      rw [← lintegral_prod F hF_meas.aemeasurable]
      exact (hmp.lintegral_comp hF_meas).symm

/-- The transition density `τ(y | x) = ∏_{i : Fin d} p(x ⊕_{i + 1} y) / Z_i(x ⊕_i y)` of the
systematic-scan Gibbs kernel with respect to `Measure.pi lam`. -/
noncomputable def gibbsSysScanDensity (lam : ∀ i : Fin d, Measure (𝓨 i))
    (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) (x y : ∀ j : Fin d, 𝓨 j) : ℝ≥0 :=
  ∏ i : Fin d,
    p (gibbsSplice x y i.succ) / (gibbsNorm lam p i (gibbsSplice x y i.castSucc)).toNNReal

theorem gibbsSysScanDensity_def (lam : ∀ i : Fin d, Measure (𝓨 i))
    (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) (x y : ∀ j : Fin d, 𝓨 j) :
    gibbsSysScanDensity lam p x y =
      ∏ i : Fin d, p (gibbsSplice x y i.succ) /
        (gibbsNorm lam p i (gibbsSplice x y i.castSucc)).toNNReal := rfl

private theorem measurable_nnreal_div_local {α : Type*} [MeasurableSpace α] {f g : α → ℝ≥0}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun a ↦ f a / g a) := by
  have heq : (fun a ↦ f a / g a) = fun a ↦ Real.toNNReal ((f a : ℝ) / (g a : ℝ)) := by
    ext a
    rw [NNReal.coe_div,
      Real.coe_toNNReal _ (div_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]
  exact heq ▸ (hf.coe_nnreal_real.div hg.coe_nnreal_real).real_toNNReal

theorem measurable_gibbsSysScanDensity (lam : ∀ i : Fin d, Measure (𝓨 i))
    [∀ i, SigmaFinite (lam i)] {p : (∀ i : Fin d, 𝓨 i) → ℝ≥0} (hp : Measurable p) :
    Measurable (Function.uncurry (gibbsSysScanDensity lam p)) := by
  unfold Function.uncurry gibbsSysScanDensity
  refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
  exact measurable_nnreal_div_local (hp.comp (measurable_gibbsSplice i.succ))
    (((measurable_gibbsNorm lam hp i).comp (measurable_gibbsSplice i.castSucc)).ennreal_toNNReal)

theorem gibbsSysScanDensity_pos {lam : ∀ i : Fin d, Measure (𝓨 i)} [∀ i, SigmaFinite (lam i)]
    {p : (∀ i : Fin d, 𝓨 i) → ℝ≥0} (hp : Measurable p) (hp_pos : ∀ x, 0 < p x)
    (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂(Measure.pi lam) = 1) (hcond : HasFullConditionals lam p)
    (x y : ∀ j : Fin d, 𝓨 j) :
    0 < gibbsSysScanDensity lam p x y := by
  rw [gibbsSysScanDensity_def]
  exact Finset.prod_pos fun i _ ↦ div_pos (hp_pos _)
    (ENNReal.toNNReal_pos (gibbsNorm_ne_zero hp hp_pos hp_int i _) (hcond.gibbsNorm_ne_top i _))

private theorem gibbsSeqWeight_self_eq (lam : ∀ i : Fin d, Measure (𝓨 i))
    (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) (x y : ∀ j : Fin d, 𝓨 j) :
    ∀ (m k : ℕ) (_hkm : k + m = d) (f : Fin m → Fin d) (_hf : ∀ s : Fin m, (f s).1 = k + s.1),
      gibbsSeqWeight lam p (gibbsSplice x y ⟨k, by omega⟩) f (fun s : Fin m ↦ y (f s)) =
        ∏ s : Fin m,
          ((gibbsNorm lam p (f s) (gibbsSplice x y (f s).castSucc))⁻¹ *
            (p (gibbsSplice x y (f s).succ) : ℝ≥0∞))
  | 0, _, _, _, _ => by simp [gibbsSeqWeight]
  | r + 1, k, hkm, f, hf => by
      have hf0 : f 0 = ⟨k, by omega⟩ := Fin.ext (by simpa using hf 0)
      have hcast0 : (f 0).castSucc = ⟨k, by omega⟩ := Fin.ext (by simpa using hf 0)
      have hsucc0 : (f 0).succ = ⟨k + 1, by omega⟩ := Fin.ext (by simp [hf0])
      have hupd : Function.update (gibbsSplice x y ⟨k, by omega⟩) (f 0) (y (f 0)) =
          gibbsSplice x y ⟨k + 1, by omega⟩ := by
        rw [← hcast0, ← hsucc0, update_gibbsSplice_castSucc]
      rw [gibbsSeqWeight, hupd,
        gibbsSeqWeight_self_eq lam p x y r (k + 1) (by omega) (fun s ↦ f s.succ) (fun s ↦ by
          have hs := hf s.succ; simp only [Fin.val_succ] at hs ⊢; omega),
        Fin.prod_univ_succ, hcast0, hsucc0]

variable (lam : ∀ i : Fin d, Measure (𝓨 i)) [∀ i, SigmaFinite (lam i)]
  (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) (hp : Measurable p) (hp_pos : ∀ x, 0 < p x)
  (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂(Measure.pi lam) = 1) (hcond : HasFullConditionals lam p)

/-- **Density of the systematic scan**: on every measurable event `A`,
`gibbsSysScanKernel ... x A = ∫⁻ y in A, gibbsSysScanDensity lam p x y ∂(Measure.pi lam)`. -/
theorem gibbsSysScanKernel_apply_eq_setLIntegral (x : ∀ j : Fin d, 𝓨 j)
    {A : Set (∀ j : Fin d, 𝓨 j)} (hA : MeasurableSet A) :
    gibbsSysScanKernel lam p hp hp_pos hp_int hcond x A =
      ∫⁻ y in A, (gibbsSysScanDensity lam p x y : ℝ≥0∞) ∂(Measure.pi lam) := by
  have h0 : (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) = 0 := rfl
  rw [gibbsSysScanKernel_def, ← lintegral_indicator_one hA,
    lintegral_gibbsSeqKernel lam p hp hp_pos hp_int hcond id x (measurable_one.indicator hA),
    ← lintegral_indicator hA]
  refine lintegral_congr fun y ↦ ?_
  have hstate : gibbsSeqState x id y = y := by
    simpa [h0] using gibbsSeqState_self_eq x y d 0 (Nat.zero_add d) id (fun _ ↦ by simp)
  have hweight : gibbsSeqWeight lam p x id y = (gibbsSysScanDensity lam p x y : ℝ≥0∞) := by
    have hw := gibbsSeqWeight_self_eq lam p x y d 0 (Nat.zero_add d) id (fun _ ↦ by simp)
    rw [h0, gibbsSplice_zero] at hw
    change gibbsSeqWeight lam p x id y = _ at hw
    rw [hw, gibbsSysScanDensity_def]; push_cast
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hZ_ne0 : (gibbsNorm lam p i (gibbsSplice x y i.castSucc)).toNNReal ≠ 0 :=
      (ENNReal.toNNReal_pos (gibbsNorm_ne_zero hp hp_pos hp_int i _)
        (hcond.gibbsNorm_ne_top i _)).ne'
    rw [ENNReal.coe_div hZ_ne0, ENNReal.coe_toNNReal (hcond.gibbsNorm_ne_top i _),
      div_eq_mul_inv, mul_comm]
    rfl
  rw [hstate, hweight]; by_cases hy : y ∈ A <;> simp [hy]

theorem gibbsSysScanKernel_eq_withDensity (x : ∀ j : Fin d, 𝓨 j) :
    gibbsSysScanKernel lam p hp hp_pos hp_int hcond x =
      (Measure.pi lam).withDensity fun y ↦ (gibbsSysScanDensity lam p x y : ℝ≥0∞) := by
  ext A hA; rw [gibbsSysScanKernel_apply_eq_setLIntegral lam p hp hp_pos hp_int hcond x hA,
    withDensity_apply _ hA]

/-- The systematic-scan Gibbs kernel satisfies `HasPositiveDensity` wrt `gibbsTarget lam p`. -/
theorem hasPositiveDensity_gibbsSysScanKernel :
    HasPositiveDensity (gibbsSysScanKernel lam p hp hp_pos hp_int hcond) (gibbsTarget lam p) := by
  set t : (∀ j : Fin d, 𝓨 j) → (∀ j : Fin d, 𝓨 j) → ℝ≥0 :=
    fun x y ↦ gibbsSysScanDensity lam p x y / p y
  have ht_meas : Measurable (Function.uncurry t) :=
    measurable_nnreal_div_local (measurable_gibbsSysScanDensity lam hp) (hp.comp measurable_snd)
  refine ⟨t, ht_meas, fun x y ↦ div_pos (gibbsSysScanDensity_pos hp hp_pos hp_int hcond x y)
    (hp_pos y), fun x A hA ↦ ?_⟩
  have htx_m : Measurable fun y ↦ (t x y : ℝ≥0∞) :=
    (ht_meas.comp (measurable_const.prodMk measurable_id)).coe_nnreal_ennreal
  rw [gibbsSysScanKernel_apply_eq_setLIntegral lam p hp hp_pos hp_int hcond x hA, gibbsTarget_def,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hp.coe_nnreal_ennreal htx_m hA]
  refine lintegral_congr fun y ↦ ?_
  simp only [Pi.mul_apply, t]; rw [← ENNReal.coe_mul, mul_div_cancel₀ _ (hp_pos y).ne']

/-- **Convergence and uniqueness for the systematic-scan Gibbs sampler**. -/
theorem tendsto_supTVDist_and_unique_gibbsSysScanKernel :
    (∀ μ : Measure (∀ j : Fin d, 𝓨 j), IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ ↦
        supTVDist ((gibbsSysScanKernel lam p hp hp_pos hp_int hcond ^ n :
          Kernel (∀ j : Fin d, 𝓨 j) (∀ j : Fin d, 𝓨 j)) ∘ₘ μ) (gibbsTarget lam p))
        atTop (𝓝 0)) ∧
    (∀ π' : Measure (∀ j : Fin d, 𝓨 j), IsProbabilityMeasure π' →
      (gibbsSysScanKernel lam p hp hp_pos hp_int hcond).Invariant π' →
      π' = gibbsTarget lam p) := by
  let _ : IsProbabilityMeasure (gibbsTarget lam p) := isProbabilityMeasure_gibbsTarget hp_int
  exact tendsto_supTVDist_and_unique_of_hasPositiveDensity
    (gibbsSysScanKernel_invariant lam p hp hp_pos hp_int hcond)
    (hasPositiveDensity_gibbsSysScanKernel lam p hp hp_pos hp_int hcond)

private theorem measurable_cast_coord {γ : Type*} [MeasurableSpace γ] {j₁ j₂ : Fin d}
    (h : j₁ = j₂) {g : γ → 𝓨 j₁} (hg : Measurable g) :
    Measurable fun u : γ ↦ (h ▸ g u : 𝓨 j₂) := by subst h; exact hg

private theorem measure_cast_preimage (lam' : ∀ j : Fin d, Measure (𝓨 j)) {j₁ j₂ : Fin d}
    (h : j₁ = j₂) (S : Set (𝓨 j₂)) :
    lam' j₁ {v : 𝓨 j₁ | (h ▸ v : 𝓨 j₂) ∈ S} = lam' j₂ S := by subst h; rfl

/-- **Refreshing every coordinate produces a reference density**: if `cs : Fin n → Fin d` is
surjective, then `gibbsSeqKernel ... cs x ≪ Measure.pi lam` for every starting state `x`. -/
theorem gibbsSeqKernel_absolutelyContinuous_pi_of_surjective {n : ℕ} {cs : Fin n → Fin d}
    (hsurj : Function.Surjective cs) (x : ∀ j : Fin d, 𝓨 j) :
    gibbsSeqKernel lam p hp hp_pos hp_int hcond cs x ≪ Measure.pi lam := by
  classical
  have hnonempty : ∀ j : Fin d, (Finset.univ.filter fun k : Fin n ↦ cs k = j).Nonempty :=
    fun j ↦ by obtain ⟨k, hk⟩ := hsurj j; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let lastIdx : Fin d → Fin n := fun j ↦
    (Finset.univ.filter fun k : Fin n ↦ cs k = j).max' (hnonempty j)
  have hlast_eq : ∀ j : Fin d, cs (lastIdx j) = j := fun j ↦
    (Finset.mem_filter.mp (Finset.max'_mem _ (hnonempty j))).2
  have hlast_gt : ∀ (j : Fin d) (k : Fin n), lastIdx j < k → cs k ≠ j := fun j k hk hcs ↦
    not_lt_of_ge (Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hcs⟩)) hk
  have hlast_inj : Function.Injective lastIdx := fun j₁ j₂ h12 ↦ by
    rw [← hlast_eq j₁, h12, hlast_eq j₂]
  let P : Fin n → Prop := fun k ↦ ∃ j : Fin d, lastIdx j = k
  let σ : Fin d ≃ Subtype P := Equiv.ofBijective (fun j ↦ ⟨lastIdx j, j, rfl⟩)
    ⟨fun j₁ j₂ h ↦ hlast_inj (Subtype.ext_iff.mp h), fun ⟨k, j, hj⟩ ↦ ⟨j, Subtype.ext hj⟩⟩
  have hσ_seq : ∀ j : Fin d, cs (σ j).1 = j := fun j ↦ hlast_eq j
  have hsymm_seq : ∀ k : Subtype P, cs k.1 = σ.symm k := fun k ↦ by
    simpa only [σ.apply_symm_apply] using hσ_seq (σ.symm k)
  let e₂ : (∀ i : Subtype P, 𝓨 (cs i.1)) → (∀ j : Fin d, 𝓨 j) := fun u j ↦ hσ_seq j ▸ u (σ j)
  have he₂_meas : Measurable e₂ :=
    measurable_pi_iff.mpr fun j ↦ measurable_cast_coord (hσ_seq j) (measurable_pi_apply (σ j))
  have he₂_mp : MeasurePreserving e₂ (Measure.pi fun i : Subtype P ↦ lam (cs i.1))
      (Measure.pi lam) := by
    refine ⟨he₂_meas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    rw [Measure.map_apply he₂_meas (MeasurableSet.univ_pi hs)]
    let s' : ∀ k : Subtype P, Set (𝓨 (cs k.1)) := fun k ↦
      {v : 𝓨 (cs k.1) | (hsymm_seq k ▸ v : 𝓨 (σ.symm k)) ∈ s (σ.symm k)}
    have hpre_eq : e₂ ⁻¹' Set.univ.pi s = Set.univ.pi s' := by
      ext u; simp only [mem_preimage, mem_univ_pi, s', Set.mem_ofPred_eq, e₂]
      refine ⟨fun hu k ↦ ?_, fun hu j ↦ ?_⟩
      · have hj := hu (σ.symm k)
        rwa [cast_coord_apply_eq u (σ.apply_symm_apply k) (hσ_seq (σ.symm k)) (hsymm_seq k)] at hj
      · exact (cast_mem_set_congr (hsymm_seq (σ j)) (hσ_seq j) (σ.symm_apply_apply j) s).mp
          (hu (σ j))
    rw [hpre_eq, Measure.pi_pi]
    calc
      ∏ k : Subtype P, lam (cs k.1) (s' k)
          = ∏ k : Subtype P, lam (σ.symm k) (s (σ.symm k)) :=
        Finset.prod_congr rfl fun k _ ↦ measure_cast_preimage lam (hsymm_seq k) (s (σ.symm k))
      _ = ∏ j : Fin d, lam j (s j) := Equiv.prod_comp σ.symm fun j ↦ lam j (s j)
  let e₁ := MeasurableEquiv.piEquivPiSubtypeProd (fun k : Fin n ↦ 𝓨 (cs k)) P
  have he₁_mp := measurePreserving_piEquivPiSubtypeProd (fun k : Fin n ↦ lam (cs k)) P
  have hstate_eq : ∀ w : ∀ k : Fin n, 𝓨 (cs k), gibbsSeqState x cs w = e₂ (e₁ w).1 := fun w ↦ by
    ext j; exact gibbsSeqState_eq_last_visit x cs w (lastIdx j) (hlast_eq j) (hlast_gt j)
  refine Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦ ?_
  rw [← lintegral_indicator_one hA,
    lintegral_gibbsSeqKernel lam p hp hp_pos hp_int hcond cs x (measurable_one.indicator hA)]
  have hnull_prod : ((Measure.pi fun i : Subtype P ↦ lam (cs i.1)).prod
      (Measure.pi fun i : {i // ¬ P i} ↦ lam (cs i.1))) ((e₂ ⁻¹' A) ×ˢ Set.univ) = 0 := by
    rw [Measure.prod_prod, he₂_mp.preimage_null hA0, zero_mul]
  have hpre_w : gibbsSeqState x cs ⁻¹' A = e₁ ⁻¹' ((e₂ ⁻¹' A) ×ˢ Set.univ) := by
    ext w; simp [hstate_eq w]
  have hnull_w : (Measure.pi fun k : Fin n ↦ lam (cs k)) (gibbsSeqState x cs ⁻¹' A) = 0 :=
    hpre_w ▸ he₁_mp.preimage_null hnull_prod
  have hae_zero : ∀ᵐ w ∂(Measure.pi fun k : Fin n ↦ lam (cs k)),
      gibbsSeqWeight lam p x cs w * A.indicator 1 (gibbsSeqState x cs w) = 0 := by
    rw [ae_iff]; refine measure_mono_null (fun w hw ↦ ?_) hnull_w
    by_contra hnot; exact hw (by simp [show gibbsSeqState x cs w ∉ A from hnot])
  simpa using lintegral_congr_ae hae_zero

theorem gibbsSeqKernel_absolutelyContinuous_of_surjective {n : ℕ} {cs : Fin n → Fin d}
    (hsurj : Function.Surjective cs) (x : ∀ j : Fin d, 𝓨 j) :
    gibbsSeqKernel lam p hp hp_pos hp_int hcond cs x ≪ gibbsTarget lam p :=
  (absolutelyContinuous_gibbsTarget_iff hp hp_pos _).mpr
    (gibbsSeqKernel_absolutelyContinuous_pi_of_surjective lam p hp hp_pos hp_int hcond hsurj x)

theorem gibbsSeqKernel_comp_absolutelyContinuous_of_surjective {n : ℕ} {cs : Fin n → Fin d}
    (hsurj : Function.Surjective cs) (μ : Measure (∀ j : Fin d, 𝓨 j)) :
    (gibbsSeqKernel lam p hp hp_pos hp_int hcond cs ∘ₘ μ) ≪ gibbsTarget lam p := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦ ?_
  rw [Measure.bind_apply hA (Kernel.aemeasurable _)]
  have h0 : ∀ x, gibbsSeqKernel lam p hp hp_pos hp_int hcond cs x A = 0 := fun x ↦
    gibbsSeqKernel_absolutelyContinuous_of_surjective lam p hp hp_pos hp_int hcond hsurj x hA0
  simp [h0]

end TrajectoryScanAndRefresh

end Papers.arxiv_2608_03353
