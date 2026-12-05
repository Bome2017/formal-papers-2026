module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ng Ze-An (Ze-An Ng), "A universal support theorem for 1-Wasserstein optimal transport",
arXiv:2606.15249 (2026-06-16), https://arxiv.org/abs/2606.15249. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.MeasureTheory.OptimalTransport.KantorovichPotential
public import Papers.arxiv_2606_15249.Sharpness
public import Papers.arxiv_2606_15249.StretchRays

/-!
# Further Questions and Source Statement Notes (`arXiv:2606.15249`)

This module formalizes the two open questions from Section 5 ("Further Questions") of Ng Ze-An's
*A universal support theorem for 1-Wasserstein optimal transport* (`arXiv:2606.15249`), together
with formal counterexamples and trigonometric identities documenting statement discrepancies in the
source preprint:

1. **Smooth compactly supported optimal-plan dimension conjecture**:
   `MeasureTheory.OneWassersteinSmoothSupportDimConjecture` asks whether every pair of smooth
   compactly supported probability densities on `EuclideanSpace ℝ (Fin n)` admits at least one
   optimal `1`-Wasserstein coupling whose support has Hausdorff dimension at most `n` (proved
   trivially at `n = 0` in `MeasureTheory.oneWassersteinSmoothSupportDimConjecture_zero`).
2. **Vector-valued stretch set and rectifiability question**: `MeasureTheory.vectorStretchSet`
   generalizes `MeasureTheory.stretchSet` to arbitrary pseudometric targets, and
   `MeasureTheory.VectorStretchSetRectifiableQuestion` formalizes the question of `(n + m)`-
   rectifiability of `vectorStretchSet f` for non-constant Lipschitz maps
   `EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)` with `m < n`, while
   `MeasureTheory.not_isGlobalLipschitzCover_vectorStretchSet_const` confirms that constant maps
   (`Metric.lipschitzSeminorm f = 0`) fail `(n + m)`-rectifiability whenever `m < n`.
3. **Formal counterexamples and trigonometric notes**: explicit witnesses showing why
   `0 < Metric.lipschitzSeminorm f` is required in the stretch-set rectifiability theorem, in the
   unique-direction lemma, and in the arbitrary-potential form of the support theorem when `n ≥ 2`
   and `μ = ν`; why the hyperplane offset in the nonempty-intersection proof must track the signed
   inner product `⟪mid, ν⟫_ℝ` rather than `|mid - π(mid)|` (with integral `m`); and exact
   refutations and corrected form of the trigonometric substitution in the direction-Lipschitz
   lemma.

## Main declarations

- `MeasureTheory.OneWassersteinSmoothSupportDimConjecture`,
  `MeasureTheory.oneWassersteinSmoothSupportDimConjecture_def`,
  `MeasureTheory.oneWassersteinSmoothSupportDimConjecture_zero`: Section 5 Question 1 and its
  trivial `n = 0` case.
- `MeasureTheory.vectorStretchSet`, `MeasureTheory.vectorStretchSet_def`,
  `MeasureTheory.mem_vectorStretchSet_iff`, `MeasureTheory.vectorStretchSet_real_eq_stretchSet`,
  `MeasureTheory.vectorStretchSet_eq_univ_of_lipschitzSeminorm_eq_zero`: vector-valued stretch set
  and its basic API.
- `MeasureTheory.VectorStretchSetRectifiableQuestion`,
  `MeasureTheory.vectorStretchSetRectifiableQuestion_def`,
  `MeasureTheory.not_isGlobalLipschitzCover_vectorStretchSet_const`: Section 5 Question 2 (with the
  necessary non-constancy hypothesis `0 < Metric.lipschitzSeminorm f`) and constant-map failure.
- `MeasureTheory.dimH_univ_prod_euclideanSpace`: exact Hausdorff dimension `2 * n` of
  `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`.
- `MeasureTheory.counterexample_stretchSetTheorem_const`: constant-map counterexample (`f = 0`,
  `n ≥ 2`) to the unguarded stretch-set rectifiability statement.
- `MeasureTheory.counterexample_uniqueDirection_const`: constant-map non-uniqueness witness
  (`f = 0`, `n ≥ 1`) showing `0 < Metric.lipschitzSeminorm f` is needed for unique stretch
  directions.
- `MeasureTheory.counterexample_shiftedHyperplane_abs_offset`: witness on
  `EuclideanSpace ℝ (Fin 1)` showing `|mid - π(mid)|` misses the stretch segment when
  `⟪mid, ν⟫_ℝ < 0`, and `3 / dist a b` need not be an integer.
- `MeasureTheory.counterexample_supportTheorem_anyPotential_const_succ`,
  `MeasureTheory.counterexample_supportTheorem_anyPotential_const`: self-transport counterexample
  (`μ = ν`, `π = μ.diagonalCoupling`, `f = 0`, `n ≥ 2`) to the "any associated Kantorovich
  potential" phrasing of the support theorem.
- `MeasureTheory.cos_ne_sin_pi_sub_sub_one`,
  `MeasureTheory.sqrt_two_sub_two_cos_ne_sqrt_four_sub_two_sin`,
  `MeasureTheory.two_sub_two_cos_pi_sub_eq`: refutations of the erroneous trigonometric identity and
  radical equality in the direction-Lipschitz proof, together with the corrected exact identity.

## Source correspondence

- `main.tex`:
  - Section 5, Question 1 (`line 280`):
    `MeasureTheory.OneWassersteinSmoothSupportDimConjecture`,
    `MeasureTheory.oneWassersteinSmoothSupportDimConjecture_def`,
    `MeasureTheory.oneWassersteinSmoothSupportDimConjecture_zero`.
  - Section 5, Question 2 (`line 284`):
    `MeasureTheory.vectorStretchSet`, `MeasureTheory.VectorStretchSetRectifiableQuestion`,
    `MeasureTheory.vectorStretchSetRectifiableQuestion_def`,
    `MeasureTheory.not_isGlobalLipschitzCover_vectorStretchSet_const`.
  - Section 3, Theorems `\label{stretch set theorem}` (`lines 94–96`) and `\label{support theorem}`
    (`lines 89–90`, `lines 98–100`), Lemma `\label{unique direction}` (`line 139`), and proof of
    Lemma `\label{nonempty intersection}` (`lines 201–205`):
    `MeasureTheory.counterexample_stretchSetTheorem_const`,
    `MeasureTheory.counterexample_uniqueDirection_const`,
    `MeasureTheory.counterexample_shiftedHyperplane_abs_offset`,
    `MeasureTheory.counterexample_supportTheorem_anyPotential_const`.
  - Section 3, proof of Lemma 8 (`lines 222–224`):
    `Papers.arxiv_2606_15249.cos_ne_sin_pi_sub_sub_one`,
    `Papers.arxiv_2606_15249.sqrt_two_sub_two_cos_ne_sqrt_four_sub_two_sin`,
    `Papers.arxiv_2606_15249.two_sub_two_cos_pi_sub_eq`.
-/

@[expose] public section

open MeasureTheory Set Metric
open scoped ContDiff ENNReal NNReal

namespace Papers.arxiv_2606_15249

/-! ### Section 5 Open Questions -/

section FurtherQuestions

/-- **Smooth compactly supported `1`-Wasserstein support dimension conjecture.**
For every pair of smooth (`ContDiff ℝ ∞`), compactly supported, nonnegative densities `f, g` on
`EuclideanSpace ℝ (Fin n)` whose Lebesgue-weighted measures are probability measures, does there
exist an optimal `edist`-coupling `π` whose topological support has Hausdorff dimension at most
`n`? -/
def OneWassersteinSmoothSupportDimConjecture (n : ℕ) : Prop :=
  ∀ f g : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiff ℝ ∞ f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
    ContDiff ℝ ∞ g → HasCompactSupport g → (∀ x, 0 ≤ g x) →
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) →
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) →
    ∃ π : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2) π
        (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
        (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) ∧
        dimH π.support ≤ (n : ℝ≥0∞)

/-- Explicit equational unfolding of `MeasureTheory.OneWassersteinSmoothSupportDimConjecture`. -/
theorem oneWassersteinSmoothSupportDimConjecture_def (n : ℕ) :
    OneWassersteinSmoothSupportDimConjecture n =
      (∀ f g : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ ∞ f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
        ContDiff ℝ ∞ g → HasCompactSupport g → (∀ x, 0 ≤ g x) →
        IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) →
        IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) →
        ∃ π : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
          TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2) π
            (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
            (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) ∧
            dimH π.support ≤ (n : ℝ≥0∞)) :=
  rfl

/-- Trivial base case `n = 0`: on `EuclideanSpace ℝ (Fin 0)`, optimal couplings exist
unconditionally and any subset of the subsingleton product space has Hausdorff dimension `0`. -/
theorem oneWassersteinSmoothSupportDimConjecture_zero :
    OneWassersteinSmoothSupportDimConjecture 0 := by
  intro f g _ _ _ _ _ _ hμ hν
  have : IsProbabilityMeasure (volume.withDensity fun x : EuclideanSpace ℝ (Fin 0) ↦
      ENNReal.ofReal (f x)) := hμ
  have : IsProbabilityMeasure (volume.withDensity fun x : EuclideanSpace ℝ (Fin 0) ↦
      ENNReal.ofReal (g x)) := hν
  obtain ⟨π, hπ⟩ := TauCeti.exists_isOptimalCoupling_edist
    (volume.withDensity fun x : EuclideanSpace ℝ (Fin 0) ↦ ENNReal.ofReal (f x))
    (volume.withDensity fun x : EuclideanSpace ℝ (Fin 0) ↦ ENNReal.ofReal (g x))
  refine ⟨π, hπ, ?_⟩
  rw [Set.Subsingleton.dimH_zero (Set.subsingleton_of_subsingleton)]
  exact zero_le

/-- The *vector-valued stretch set* of a map `f : X → Y` between pseudometric spaces, consisting of
all pairs `p ∈ X × X` realizing the optimal Lipschitz constant:
`dist (f p.1) (f p.2) = Metric.lipschitzSeminorm f * dist p.1 p.2`. -/
def vectorStretchSet {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (f : X → Y) :
    Set (X × X) :=
  {p | dist (f p.1) (f p.2) = lipschitzSeminorm f * dist p.1 p.2}

/-- Explicit equational unfolding of `MeasureTheory.vectorStretchSet`. -/
theorem vectorStretchSet_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) :
    vectorStretchSet f = {p | dist (f p.1) (f p.2) = lipschitzSeminorm f * dist p.1 p.2} :=
  rfl

/-- Membership characterization for `MeasureTheory.vectorStretchSet`. -/
@[simp, grind =]
theorem mem_vectorStretchSet_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {p : X × X} :
    p ∈ vectorStretchSet f ↔ dist (f p.1) (f p.2) = lipschitzSeminorm f * dist p.1 p.2 :=
  Iff.rfl

/-- For real-valued maps `u : X → ℝ`, `MeasureTheory.vectorStretchSet u` agrees with
`MeasureTheory.stretchSet u`. -/
theorem vectorStretchSet_real_eq_stretchSet {X : Type*} [PseudoMetricSpace X] (u : X → ℝ) :
    vectorStretchSet u = stretchSet u := by
  ext p
  simp only [mem_vectorStretchSet_iff, mem_stretchSet_iff, Real.dist_eq]

/-- If a Lipschitz map `f : X → Y` between pseudometric spaces has optimal Lipschitz seminorm `0`,
then `MeasureTheory.vectorStretchSet f` equals `Set.univ`. -/
theorem vectorStretchSet_eq_univ_of_lipschitzSeminorm_eq_zero {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : IsLipschitz f) (h0 : lipschitzSeminorm f = 0) :
    vectorStretchSet f = univ := by
  refine eq_univ_iff_forall.mpr fun p ↦ ?_
  have hle := dist_le_lipschitzSeminorm_mul_dist hf p.1 p.2
  rw [h0, zero_mul] at hle
  simp [h0, le_antisymm hle dist_nonneg]

/-- **Vector-valued stretch-set rectifiability question.**
Whenever `m < n`, does every non-constant Lipschitz map
`f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)` (i.e. `Metric.IsLipschitz f` with
`0 < Metric.lipschitzSeminorm f`) have a stretch set `MeasureTheory.vectorStretchSet f` admitting a
global countable Lipschitz `(n + m)`-cover? -/
def VectorStretchSetRectifiableQuestion (n m : ℕ) : Prop :=
  m < n →
    ∀ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
      IsLipschitz f → 0 < lipschitzSeminorm f →
        IsGlobalLipschitzCover (n + m) (vectorStretchSet f)

/-- Explicit equational unfolding of `MeasureTheory.VectorStretchSetRectifiableQuestion`. -/
theorem vectorStretchSetRectifiableQuestion_def (n m : ℕ) :
    VectorStretchSetRectifiableQuestion n m =
      (m < n →
        ∀ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
          IsLipschitz f → 0 < lipschitzSeminorm f →
            IsGlobalLipschitzCover (n + m) (vectorStretchSet f)) :=
  rfl

end FurtherQuestions

/-! ### Ambient Dimension and Constant-Map Counterexamples -/

section Counterexamples

/-- The Hausdorff dimension of the ambient product space
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` is `2 * n`. -/
theorem dimH_univ_prod_euclideanSpace (n : ℕ) :
    dimH (univ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) =
      ((2 * n : ℕ) : ℝ≥0∞) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) =
      Module.finrank ℝ (Fin (2 * n) → ℝ) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_fin_fun, two_mul]
  rw [(ContinuousLinearEquiv.ofFinrankEq hfin).dimH_univ, Real.dimH_univ_pi_fin]

/-- Necessity of `0 < Metric.lipschitzSeminorm f` in
`MeasureTheory.VectorStretchSetRectifiableQuestion`: for `m < n` and any constant map
`f := fun _ ↦ c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)`, `f` is Lipschitz with
seminorm `0`, so `MeasureTheory.vectorStretchSet f = Set.univ` has Hausdorff dimension `2 * n` and
does not admit a global countable Lipschitz `(n + m)`-cover. -/
theorem not_isGlobalLipschitzCover_vectorStretchSet_const {n m : ℕ} (hmn : m < n)
    (c : EuclideanSpace ℝ (Fin m)) :
    IsLipschitz (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) ∧
      lipschitzSeminorm (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) = 0 ∧
      vectorStretchSet (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) = univ ∧
      dimH (vectorStretchSet (fun _ : EuclideanSpace ℝ (Fin n) ↦ c)) = ((2 * n : ℕ) : ℝ≥0∞) ∧
      ¬ IsGlobalLipschitzCover (n + m)
          (vectorStretchSet (fun _ : EuclideanSpace ℝ (Fin n) ↦ c)) := by
  have hlip : IsLipschitz (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) := isLipschitz_const c
  have hnorm : lipschitzSeminorm (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) = 0 :=
    lipschitzSeminorm_const c
  have huniv : vectorStretchSet (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) = univ :=
    vectorStretchSet_eq_univ_of_lipschitzSeminorm_eq_zero hlip hnorm
  have hdim : dimH (vectorStretchSet (fun _ : EuclideanSpace ℝ (Fin n) ↦ c)) =
      ((2 * n : ℕ) : ℝ≥0∞) := by
    rw [huniv, dimH_univ_prod_euclideanSpace]
  refine ⟨hlip, hnorm, huniv, hdim, fun hcov ↦ ?_⟩
  have hle : ((2 * n : ℕ) : ℝ≥0∞) ≤ ((n + m : ℕ) : ℝ≥0∞) := hdim ▸ hcov.dimH_le
  have hnat : 2 * n ≤ n + m := by exact_mod_cast hle
  omega

/-- Constant-map counterexample (`f = 0`, `n ≥ 2`) to the unguarded stretch-set rectifiability
statement: `0 : EuclideanSpace ℝ (Fin n) → ℝ` is Lipschitz, yet `stretchSet 0 = Set.univ` has
Hausdorff dimension `2 * n > n + 1` and fails both `MeasureTheory.IsCountableLipschitzImage (n + 1)`
and `MeasureTheory.IsGlobalLipschitzCover (n + 1)`. -/
theorem counterexample_stretchSetTheorem_const {n : ℕ} (hn : 2 ≤ n) :
    IsLipschitz (0 : EuclideanSpace ℝ (Fin n) → ℝ) ∧
      stretchSet (0 : EuclideanSpace ℝ (Fin n) → ℝ) = univ ∧
      dimH (stretchSet (0 : EuclideanSpace ℝ (Fin n) → ℝ)) = ((2 * n : ℕ) : ℝ≥0∞) ∧
      ¬ IsCountableLipschitzImage (n + 1) (stretchSet (0 : EuclideanSpace ℝ (Fin n) → ℝ)) ∧
      ¬ IsGlobalLipschitzCover (n + 1) (stretchSet (0 : EuclideanSpace ℝ (Fin n) → ℝ)) := by
  have hlip : IsLipschitz (0 : EuclideanSpace ℝ (Fin n) → ℝ) := isLipschitz_zero
  have huniv : stretchSet (0 : EuclideanSpace ℝ (Fin n) → ℝ) = univ :=
    stretchSet_eq_univ_of_lipschitzSeminorm_eq_zero hlip lipschitzSeminorm_zero
  have hdim : dimH (stretchSet (0 : EuclideanSpace ℝ (Fin n) → ℝ)) = ((2 * n : ℕ) : ℝ≥0∞) := by
    rw [huniv, dimH_univ_prod_euclideanSpace]
  have hnot_img :
      ¬ IsCountableLipschitzImage (n + 1) (stretchSet (0 : EuclideanSpace ℝ (Fin n) → ℝ)) := by
    intro himg
    have hle : ((2 * n : ℕ) : ℝ≥0∞) ≤ ((n + 1 : ℕ) : ℝ≥0∞) :=
      hdim ▸ IsCountableLipschitzImage.dimH_le himg
    have hnat : 2 * n ≤ n + 1 := by exact_mod_cast hle
    omega
  exact ⟨hlip, huniv, hdim, hnot_img, fun hcov ↦ hnot_img hcov.isCountableLipschitzImage⟩

/-- Concrete `sharpSourceMeasure m` self-transport counterexample (`m ≥ 1`, ambient dimension
`m + 1`) showing that when `μ = ν`, the constant potential `0` is a valid `1`-Wasserstein
Kantorovich potential giving full measure `1` to `stretchSet 0`, yet `stretchSet 0` is not
`(m + 2)`-rectifiable. -/
theorem counterexample_supportTheorem_anyPotential_const_succ {m : ℕ} (hm : 1 ≤ m) :
    IsProbabilityMeasure (sharpSourceMeasure m) ∧
      sharpSourceMeasure m ≪ volume ∧
      TauCeti.HasFiniteMoment 1 (sharpSourceMeasure m) ∧
      TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2)
        (sharpSourceMeasure m).diagonalCoupling (sharpSourceMeasure m) (sharpSourceMeasure m) ∧
      IsOneWassersteinKantorovichPotential (sharpSourceMeasure m) (sharpSourceMeasure m)
        (0 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) ∧
      (sharpSourceMeasure m).diagonalCoupling
        (stretchSet (0 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) = 1 ∧
      ¬ IsCountableLipschitzImage (m + 2)
        (stretchSet (0 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) ∧
      ¬ IsGlobalLipschitzCover (m + 2)
        (stretchSet (0 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) := by
  let μ := sharpSourceMeasure m
  let π := μ.diagonalCoupling
  let f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := 0
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_sharpSourceMeasure m
  have hac : μ ≪ volume := sharpSourceMeasure_absolutelyContinuous m
  have hmom : TauCeti.HasFiniteMoment 1 μ := hasFiniteMoment_sharpSourceMeasure m
  have hflip : LipschitzWith 1 f := (LipschitzWith.const 0).weaken zero_le_one
  have hae : ∀ᵐ z ∂π, f z.1 - f z.2 = dist z.1 z.2 := by
    refine ae_iff.mpr ?_
    let S : Set (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) :=
      {z | ¬ (f z.1 - f z.2 = dist z.1 z.2)}
    have hmeas : MeasurableSet S :=
      (isClosed_eq ((hflip.continuous.comp continuous_fst).sub
        (hflip.continuous.comp continuous_snd))
        (continuous_fst.dist continuous_snd)).measurableSet.compl
    rw [Measure.diagonalCoupling_apply μ hmeas]
    have hempty : {x : EuclideanSpace ℝ (Fin (m + 1)) | (x, x) ∈ S} = ∅ := by
      ext x
      simp [S, f]
    rw [hempty, measure_empty]
  obtain ⟨hopt, hpot⟩ :=
    (μ.isCoupling_diagonalCoupling).isOptimalCoupling_edist_of_ae_sub_eq_dist hmom hmom hflip hae
  obtain ⟨_, huniv, _, hnot_img, hnot_cov⟩ :=
    counterexample_stretchSetTheorem_const (n := m + 1) (by omega)
  have hpi_prob : IsProbabilityMeasure π := Measure.instIsProbabilityMeasureDiagonalCoupling μ
  have hmeas_one : π (stretchSet f) = 1 := by
    rw [huniv, measure_univ]
  exact ⟨hprob, hac, hmom, hopt, hpot, hmeas_one, hnot_img, hnot_cov⟩

/-- Self-transport counterexample (`n ≥ 2`) to the "any associated Kantorovich potential" phrasing:
there exist a Lebesgue-absolutely-continuous, finite-first-moment probability measure `μ` on
`EuclideanSpace ℝ (Fin n)` and an optimal self-coupling `π` of `μ` with `μ` such that the zero
function `f = 0` is a `1`-Wasserstein Kantorovich potential with `π (stretchSet f) = 1`, yet
`stretchSet f` fails both `MeasureTheory.IsCountableLipschitzImage (n + 1)` and
`MeasureTheory.IsGlobalLipschitzCover (n + 1)`. -/
theorem counterexample_supportTheorem_anyPotential_const {n : ℕ} (hn : 2 ≤ n) :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin n)))
      (π : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))),
      IsProbabilityMeasure μ ∧ μ ≪ volume ∧ TauCeti.HasFiniteMoment 1 μ ∧
        TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2) π μ μ ∧
        IsOneWassersteinKantorovichPotential μ μ (0 : EuclideanSpace ℝ (Fin n) → ℝ) ∧
        π (stretchSet (0 : EuclideanSpace ℝ (Fin n) → ℝ)) = 1 ∧
        ¬ IsCountableLipschitzImage (n + 1) (stretchSet (0 : EuclideanSpace ℝ (Fin n) → ℝ)) ∧
        ¬ IsGlobalLipschitzCover (n + 1) (stretchSet (0 : EuclideanSpace ℝ (Fin n) → ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  exact ⟨sharpSourceMeasure m, (sharpSourceMeasure m).diagonalCoupling,
    counterexample_supportTheorem_anyPotential_const_succ (by omega)⟩

/-- Constant-map non-uniqueness witness (`n ≥ 1`): for `f = 0 : EuclideanSpace ℝ (Fin n) → ℝ`,
any `x`, and any `0 < m`, opposite unit vectors `e` and `-e` both realize centered oriented
stretch rays at `x` of step `m⁻¹`. -/
theorem counterexample_uniqueDirection_const {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) {m : ℕ} (hm : 0 < m) :
    ∃ e : EuclideanSpace ℝ (Fin n),
      e ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
      (-e) ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
      e ≠ -e ∧
      IsOrientedStretchRay (0 : EuclideanSpace ℝ (Fin n) → ℝ)
        (x - (m : ℝ)⁻¹ • e) (x + (m : ℝ)⁻¹ • e) ∧
      IsOrientedStretchRay (0 : EuclideanSpace ℝ (Fin n) → ℝ)
        (x - (m : ℝ)⁻¹ • (-e)) (x + (m : ℝ)⁻¹ • (-e)) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by
    simp [e, PiLp.norm_single]
  have hne : ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 →
      x - (m : ℝ)⁻¹ • u ≠ x + (m : ℝ)⁻¹ • u := by
    intro u hu heq
    have hsub : (x + (m : ℝ)⁻¹ • u) - (x - (m : ℝ)⁻¹ • u) = 0 := by rw [← heq, sub_self]
    have h2 : ((2 : ℝ) * (m : ℝ)⁻¹) • u = 0 := by
      calc ((2 : ℝ) * (m : ℝ)⁻¹) • u
          = (x + (m : ℝ)⁻¹ • u) - (x - (m : ℝ)⁻¹ • u) := by module
        _ = 0 := hsub
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hc_ne : (2 : ℝ) * (m : ℝ)⁻¹ ≠ 0 := by positivity
    have hu0 : u = 0 := (smul_eq_zero.mp h2).resolve_left hc_ne
    simp [hu0] at hu
  refine ⟨e, mem_sphere_zero_iff_norm.mpr he_norm,
    mem_sphere_zero_iff_norm.mpr (by simp [he_norm]), fun h ↦ ?_,
    ⟨hne e he_norm, fun _ _ _ _ _ ↦ by simp⟩,
    ⟨hne (-e) (by simp [he_norm]), fun _ _ _ _ _ ↦ by simp⟩⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i₀) h
  simp [e] at h0
  norm_num at h0

/-- Witness on `EuclideanSpace ℝ (Fin 1)` showing why the hyperplane offset in the nonempty
intersection proof must use the signed inner product `⟪mid, ν⟫_ℝ` rather than `|mid - π(mid)|`
(and why `3 / dist a b` need not be an integer): along `[a, b] = [-3, -1]` for `f x = x 0` and
`ν = ![1]`, `w = 1 > 0`, `|mid - π(mid)| = 2`, and every `q : ℚ` within `1 / 3 = w * |a - b| / 6`
of `2` yields a hyperplane `shiftedHyperplane ν q` disjoint from `segment ℝ a b`. -/
theorem counterexample_shiftedHyperplane_abs_offset :
    let a : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (![-3] : Fin 1 → ℝ)
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (![-1] : Fin 1 → ℝ)
    let ν : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (![1] : Fin 1 → ℝ)
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    let mid : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
    IsLipschitz f ∧
      lipschitzSeminorm f = 1 ∧
      IsOrientedStretchRay f a b ∧
      ‖ν‖ = 1 ∧
      inner ℝ ((dist b a)⁻¹ • (b - a)) ν = 1 ∧
      dist b a = 2 ∧
      ‖mid‖ = 2 ∧
      (¬ ∃ k : ℤ, (k : ℝ) = 3 / dist a b) ∧
      ∀ q : ℚ, |(q : ℝ) - ‖mid‖| ≤ 1 * dist a b / 6 →
        Disjoint (shiftedHyperplane ν (q : ℝ)) (segment ℝ a b) := by
  intro a b ν f mid
  have hflip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [f, dist_eq_norm, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) 0
  have hfL : lipschitzSeminorm f = 1 := by
    have h10 : dist (WithLp.toLp 2 (![1] : Fin 1 → ℝ) : EuclideanSpace ℝ (Fin 1)) 0 = 1 := by
      simp [dist_eq_norm, EuclideanSpace.norm_eq]
    refine le_antisymm (lipschitzSeminorm_le_coe hflip) ?_
    refine le_lipschitzSeminorm_of_mul_dist_le hflip.isLipschitz (by rw [h10]; norm_num) ?_
    rw [h10, one_mul]
    simp [f]
  have hdist_ba : dist b a = 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [a, b]
    norm_num [Real.sqrt_sq]
  have hdist_ab : dist a b = 2 := by rw [dist_comm, hdist_ba]
  have hnu : ‖ν‖ = 1 := by simp [ν, EuclideanSpace.norm_eq]
  have hmid : ‖mid‖ = 2 := by
    rw [EuclideanSpace.norm_eq]
    simp only [mid, a, b, Fin.sum_univ_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Real.norm_eq_abs]
    norm_num
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  have hray : IsOrientedStretchRay f a b := by
    refine ⟨fun hab ↦ ?_, fun s t hs hst ht ↦ ?_⟩
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hab
      simp [a, b] at h0
    · simp only [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hfL, one_mul, hdist_ba]
      simp [a, b]
      ring
  have hw : inner ℝ ((dist b a)⁻¹ • (b - a)) ν = 1 := by
    rw [hdist_ba, real_inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct]
    simp [a, b, ν]
    norm_num
  have hnot_int : ¬ ∃ k : ℤ, (k : ℝ) = 3 / dist a b := by
    rintro ⟨k, hk⟩
    rw [hdist_ab] at hk
    have h2 : (2 : ℝ) * (k : ℝ) = 3 := by linarith
    have hk2 : 2 * k = 3 := by exact_mod_cast h2
    omega
  refine ⟨hflip.isLipschitz, hfL, hray, hnu, hw, hdist_ba, hmid, hnot_int, fun q hq ↦ ?_⟩
  rw [hmid, hdist_ab] at hq
  rw [Set.disjoint_left]
  intro x hx_hyp hx_seg
  rw [mem_shiftedHyperplane_iff, EuclideanSpace.inner_eq_star_dotProduct] at hx_hyp
  simp [ν, dotProduct] at hx_hyp
  obtain ⟨t, ht, htx⟩ := mem_segment_iff_exists_Icc.mp hx_seg
  have hx0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) htx
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, a, b, Matrix.cons_val_zero] at hx0
  have hq_lo : (5 / 3 : ℝ) ≤ (q : ℝ) := by linarith [(abs_le.mp hq).1]
  have hx_le : x 0 ≤ -1 := by linarith [ht.1, ht.2]
  linarith

end Counterexamples

/-! ### Trigonometric Discrepancies and Exact Replacement Identity -/

section TrigonometricNotes

/-- Explicit refutation of the trigonometric identity `cos θ = sin (π - θ) - 1` at `θ = 0`. -/
theorem cos_ne_sin_pi_sub_sub_one : Real.cos 0 ≠ Real.sin (Real.pi - 0) - 1 := by
  norm_num [Real.cos_zero, Real.sin_pi]

/-- Explicit refutation of `√(2 - 2 cos (π - α)) = √(4 - 2 sin α)` at `α = π / 3`. -/
theorem sqrt_two_sub_two_cos_ne_sqrt_four_sub_two_sin :
    Real.sqrt (2 - 2 * Real.cos (Real.pi - Real.pi / 3)) ≠
      Real.sqrt (4 - 2 * Real.sin (Real.pi / 3)) := by
  intro h
  rw [Real.cos_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three] at h
  have h1 : (2 - 2 * -(1 / 2 : ℝ)) = 3 := by norm_num
  have h2 : (4 - 2 * (Real.sqrt 3 / 2)) = 4 - Real.sqrt 3 := by ring
  rw [h1, h2] at h
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hle2 : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsq : Real.sqrt 3 ^ 2 = Real.sqrt (4 - Real.sqrt 3) ^ 2 := congrArg (· ^ 2) h
  rw [hsq3, Real.sq_sqrt (by linarith)] at hsq
  nlinarith

/-- Corrected exact trigonometric identity replacing the erroneous substitution:
`2 - 2 cos (π - α) = 4 - 4 sin (α / 2) ^ 2` for every `α : ℝ`. -/
theorem two_sub_two_cos_pi_sub_eq (α : ℝ) :
    2 - 2 * Real.cos (Real.pi - α) = 4 - 4 * Real.sin (α / 2) ^ 2 := by
  rw [Real.cos_pi_sub, Real.sin_sq_eq_half_sub, mul_div_cancel₀ α two_ne_zero]
  ring

end TrigonometricNotes

end Papers.arxiv_2606_15249
