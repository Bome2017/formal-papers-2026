module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Menezes, "A Direct Proof of the
   Locally Dense Graphon Inequality", arXiv:2609.19014, https://arxiv.org/abs/2609.19014.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.Atomless
public import TauCeti.Combinatorics.DenseGraphLimits.Graphon.Basic
public import TauCeti.Combinatorics.DenseGraphLimits.Kernel.Integral

/-!
# Kernel Quadratic Forms, Equal-Measure Splitting, and Shifted Graphon Kernels

This module develops the measure-theoretic kernel quadratic/bilinear forms, rectangle integrals,
equal-measure atomless partitions, locally dense graphon predicate, and shifted kernel reduction
underlying the direct proof of the locally dense graphon inequality under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_19014.kernelBilinForm`, `Papers.arxiv_2609_19014.kernelQuadForm`,
  `Papers.arxiv_2609_19014.kernelRectIntegral`: bilinear pairings, quadratic forms, and
  rectangle integrals of real-valued kernels `K : Ω → Ω → ℝ` over product measures `μ.prod μ`.
- `Papers.arxiv_2609_19014.integrable_uncurry_of_memLp_top`,
  `Papers.arxiv_2609_19014.integrable_kernelBilinIntegrand`,
  `Papers.arxiv_2609_19014.abs_kernelRectIntegral_le`,
  `Papers.arxiv_2609_19014.abs_kernelRectIntegral_self_le`: `L^∞` integrability and rectangle
  bounds.
- `Papers.arxiv_2609_19014.kernelRectIntegral_biUnion_left`,
  `Papers.arxiv_2609_19014.kernelRectIntegral_biUnion_right`,
  `Papers.arxiv_2609_19014.kernelRectIntegral_iUnion_left`,
  `Papers.arxiv_2609_19014.kernelRectIntegral_iUnion_right`,
  `Papers.arxiv_2609_19014.kernelQuadForm_sum_indicator`,
  `Papers.arxiv_2609_19014.kernelQuadForm_sum_univ_indicator`: finite disjoint rectangle
  additivity and the block-expansion identity for weighted sums of indicators.
- `Papers.arxiv_2609_19014.eLpNorm_one_toReal_eq_integral_abs`,
  `Papers.arxiv_2609_19014.eLpNorm_one_toReal_eq_integral_of_nonneg`: Bochner integral
  evaluations of real `L^1` seminorms.
- `Papers.arxiv_2609_19014.exists_measurable_partition_eq_div`: equal-measure measurable
  splitting of any finite-measure set under an atomless measure into `m` parts of measure
  `μ(A) / m`.
- `Papers.arxiv_2609_19014.symmKernel_memLp_uncurry_top`,
  `Papers.arxiv_2609_19014.kernelRectIntegral_symmKernel`,
  `Papers.arxiv_2609_19014.kernelBilinForm_symmKernel`,
  `Papers.arxiv_2609_19014.kernelQuadForm_symmKernel`: bridges between raw kernel forms and
  `TauCeti.DenseGraphLimits.SymmKernel` integrals.
- `Papers.arxiv_2609_19014.IsLocallyDense`,
  `Papers.arxiv_2609_19014.isLocallyDense_of_forall_fractional_ineq`,
  `Papers.arxiv_2609_19014.shiftedKernel`,
  `Papers.arxiv_2609_19014.eLpNorm_shiftedKernel_top_toReal_le_max`,
  `Papers.arxiv_2609_19014.eLpNorm_shiftedKernel_top_toReal_le_one`,
  `Papers.arxiv_2609_19014.kernelQuadForm_shiftedKernel`,
  `Papers.arxiv_2609_19014.kernelQuadForm_shiftedKernel_of_nonneg`:
  locally dense graphons, the shifted kernel `W - p`, its `L^∞` bound, and the quadratic reduction
  (`isLocallyDense_iff_forall_kernelQuadForm_shiftedKernel_indicator_nonneg`).

## Source correspondence

`locally_dense_graphon.tex` (`arXiv:2609.19014`):
- `\label{eq:local-density}` and forward implication from `\label{eq:fractional}`:
  `IsLocallyDense`, `isLocallyDense_def`, `isLocallyDense_iff`, `isLocallyDense_iff_rectIntegral`,
  `IsLocallyDense.mono`, `isLocallyDense_const_iff`, `isLocallyDense_const`,
  `isLocallyDense_of_forall_fractional_ineq`
- `\label{eq:q-def}` and `\label{eq:KBC}`:
  `kernelBilinForm`, `kernelBilinForm_def`, `kernelQuadForm`, `kernelQuadForm_def`,
  `kernelQuadForm_eq_kernelBilinForm_self`, `kernelRectIntegral`, `kernelRectIntegral_def`,
  `abs_kernelRectIntegral_le`, `abs_kernelRectIntegral_self_le`
- `\label{eq:block-form}`:
  `kernelQuadForm_sum_indicator`, `kernelQuadForm_sum_univ_indicator`
- `\label{eq:K-bound}` and `\label{eq:reduction}`:
  `shiftedKernel`, `shiftedKernel_def`, `shiftedKernel_apply`,
  `eLpNorm_shiftedKernel_top_toReal_le_max`, `eLpNorm_shiftedKernel_top_toReal_le_one`,
  `kernelQuadForm_shiftedKernel`, `kernelQuadForm_shiftedKernel_of_nonneg`,
  `isLocallyDense_iff_forall_kernelQuadForm_shiftedKernel_indicator_nonneg`
- `\label{lem:splitting}`:
  `exists_measurable_partition_eq_div`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_19014

open Function MeasureTheory Set TauCeti.DenseGraphLimits
open scoped ENNReal unitInterval

section BasicForms

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Bilinear pairing `∫ z, h z.1 * K z.1 z.2 * k z.2 ∂(μ.prod μ)` associated with a real kernel
`K : Ω → Ω → ℝ` on `(Ω, μ)`. -/
noncomputable def kernelBilinForm (μ : Measure Ω) (K : Ω → Ω → ℝ) (h k : Ω → ℝ) : ℝ :=
  ∫ z, h z.1 * K z.1 z.2 * k z.2 ∂(μ.prod μ)

/-- Defining integral of `kernelBilinForm`. -/
theorem kernelBilinForm_def (μ : Measure Ω) (K : Ω → Ω → ℝ) (h k : Ω → ℝ) :
    kernelBilinForm μ K h k = ∫ z, h z.1 * K z.1 z.2 * k z.2 ∂(μ.prod μ) := by
  rfl

/-- Quadratic form `q(f) = ∫ z, f z.1 * K z.1 z.2 * f z.2 ∂(μ.prod μ)` associated with a real
kernel `K : Ω → Ω → ℝ` on `(Ω, μ)`. -/
noncomputable def kernelQuadForm (μ : Measure Ω) (K : Ω → Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∫ z, f z.1 * K z.1 z.2 * f z.2 ∂(μ.prod μ)

/-- Defining integral of `kernelQuadForm`. -/
theorem kernelQuadForm_def (μ : Measure Ω) (K : Ω → Ω → ℝ) (f : Ω → ℝ) :
    kernelQuadForm μ K f = ∫ z, f z.1 * K z.1 z.2 * f z.2 ∂(μ.prod μ) := by
  rfl

/-- The kernel quadratic form `kernelQuadForm μ K f` coincides with the diagonal bilinear pairing
`kernelBilinForm μ K f f`. -/
theorem kernelQuadForm_eq_kernelBilinForm_self (μ : Measure Ω) (K : Ω → Ω → ℝ) (f : Ω → ℝ) :
    kernelQuadForm μ K f = kernelBilinForm μ K f f := by
  rfl

/-- Rectangle integral `K(B, C) = ∫ z in B ×ˢ C, K z.1 z.2 ∂(μ.prod μ)` of a real kernel `K` over
`B ×ˢ C`. -/
noncomputable def kernelRectIntegral (μ : Measure Ω) (K : Ω → Ω → ℝ) (B C : Set Ω) : ℝ :=
  ∫ z in B ×ˢ C, K z.1 z.2 ∂(μ.prod μ)

/-- Defining set integral of `kernelRectIntegral`. -/
theorem kernelRectIntegral_def (μ : Measure Ω) (K : Ω → Ω → ℝ) (B C : Set Ω) :
    kernelRectIntegral μ K B C = ∫ z in B ×ˢ C, K z.1 z.2 ∂(μ.prod μ) := by
  rfl

/-- Evaluating `kernelQuadForm` at the zero function yields `0`. -/
@[simp, grind =]
theorem kernelQuadForm_zero (μ : Measure Ω) (K : Ω → Ω → ℝ) :
    kernelQuadForm μ K 0 = 0 := by
  simp [kernelQuadForm_def]

/-- Scaling `f` pointwise by `c` scales `kernelQuadForm μ K` by `c ^ 2`. -/
@[simp]
theorem kernelQuadForm_const_mul (μ : Measure Ω) (K : Ω → Ω → ℝ) (c : ℝ) (f : Ω → ℝ) :
    kernelQuadForm μ K (fun x ↦ c * f x) = c ^ 2 * kernelQuadForm μ K f := by
  rw [kernelQuadForm_def, kernelQuadForm_def, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)

/-- Scalar multiplication `c • f` scales `kernelQuadForm μ K` by `c ^ 2`. -/
@[simp, grind =]
theorem kernelQuadForm_smul (μ : Measure Ω) (K : Ω → Ω → ℝ) (c : ℝ) (f : Ω → ℝ) :
    kernelQuadForm μ K (c • f) = c ^ 2 * kernelQuadForm μ K f :=
  kernelQuadForm_const_mul μ K c f

/-- Evaluating `kernelBilinForm` on indicator functions `1_B` and `1_C` of measurable sets `B, C`
recovers the rectangle integral `kernelRectIntegral μ K B C`. -/
@[simp, grind =]
theorem kernelBilinForm_indicator_one (μ : Measure Ω) (K : Ω → Ω → ℝ) {B C : Set Ω}
    (hB : MeasurableSet B) (hC : MeasurableSet C) :
    kernelBilinForm μ K (B.indicator 1) (C.indicator 1) = kernelRectIntegral μ K B C := by
  rw [kernelBilinForm_def, kernelRectIntegral_def, ← integral_indicator (hB.prod hC)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  by_cases hz1 : z.1 ∈ B <;> by_cases hz2 : z.2 ∈ C <;> simp [hz1, hz2, mem_prod]

/-- Evaluating `kernelQuadForm` on the indicator `1_U` of a measurable set `U` recovers the
diagonal rectangle integral `kernelRectIntegral μ K U U`. -/
@[simp, grind =]
theorem kernelQuadForm_indicator_one (μ : Measure Ω) (K : Ω → Ω → ℝ) {U : Set Ω}
    (hU : MeasurableSet U) :
    kernelQuadForm μ K (U.indicator 1) = kernelRectIntegral μ K U U := by
  rw [kernelQuadForm_eq_kernelBilinForm_self, kernelBilinForm_indicator_one μ K hU hU]

/-- The rectangle integral over `∅ ×ˢ C` is `0`. -/
@[simp, grind =]
theorem kernelRectIntegral_empty_left (μ : Measure Ω) (K : Ω → Ω → ℝ) (C : Set Ω) :
    kernelRectIntegral μ K ∅ C = 0 := by
  simp [kernelRectIntegral_def]

/-- The rectangle integral over `B ×ˢ ∅` is `0`. -/
@[simp, grind =]
theorem kernelRectIntegral_empty_right (μ : Measure Ω) (K : Ω → Ω → ℝ) (B : Set Ω) :
    kernelRectIntegral μ K B ∅ = 0 := by
  simp [kernelRectIntegral_def]

/-- For an integrable real-valued function `f`, the real `L^1` seminorm `(eLpNorm f 1 μ).toReal`
equals `∫ x, |f x| ∂μ`. -/
theorem eLpNorm_one_toReal_eq_integral_abs {μ : Measure Ω} {f : Ω → ℝ} (hf : Integrable f μ) :
    (eLpNorm f 1 μ).toReal = ∫ x, |f x| ∂μ := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm hf.aestronglyMeasurable]
  simp only [Real.norm_eq_abs]

/-- For an integrable `μ`-almost-everywhere nonnegative function `f : Ω → ℝ`, the real `L^1`
seminorm `(eLpNorm f 1 μ).toReal` equals `∫ x, f x ∂μ`. -/
theorem eLpNorm_one_toReal_eq_integral_of_nonneg {μ : Measure Ω} {f : Ω → ℝ}
    (hf : Integrable f μ) (hnonneg : ∀ᵐ x ∂μ, 0 ≤ f x) :
    (eLpNorm f 1 μ).toReal = ∫ x, f x ∂μ := by
  rw [eLpNorm_one_toReal_eq_integral_abs hf]
  exact integral_congr_ae (hnonneg.mono fun _ hx ↦ abs_of_nonneg hx)

/-- If `K ∈ L^∞(μ.prod μ)` on a measure space `(Ω, μ)` and `h, k` are `μ`-integrable, then
`(x, y) ↦ h x * K x y * k y` is integrable with respect to `μ.prod μ`. -/
theorem integrable_kernelBilinIntegrand {μ : Measure Ω} {K : Ω → Ω → ℝ}
    (hK : MemLp (uncurry K) ⊤ (μ.prod μ)) {h k : Ω → ℝ}
    (hh : Integrable h μ) (hk : Integrable k μ) :
    Integrable (fun z : Ω × Ω ↦ h z.1 * K z.1 z.2 * k z.2) (μ.prod μ) := by
  have hprod : MemLp (fun z : Ω × Ω ↦ h z.1 * k z.2) 1 (μ.prod μ) :=
    memLp_one_iff_integrable.mpr (hh.mul_prod hk)
  exact (hK.integrable_mul hprod).congr (ae_of_all _ fun z ↦ by dsimp [uncurry]; ring)

end BasicForms

section FiniteMeasureKernelAPI

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- On a finite measure space `(Ω, μ)`, every `L^∞(μ.prod μ)` kernel `K : Ω → Ω → ℝ` is
integrable on `Ω × Ω` with respect to `μ.prod μ`. -/
theorem integrable_uncurry_of_memLp_top {K : Ω → Ω → ℝ}
    (hK : MemLp (uncurry K) ⊤ (μ.prod μ)) :
    Integrable (fun z : Ω × Ω ↦ K z.1 z.2) (μ.prod μ) :=
  hK.integrable le_top

/-- Any rectangle integral of an `L^∞(μ.prod μ)` kernel `K` on a finite measure space satisfies
`|K(B, C)| ≤ ‖K‖_∞ * (μ.real B * μ.real C)`. -/
theorem abs_kernelRectIntegral_le {K : Ω → Ω → ℝ}
    (hK : MemLp (uncurry K) ⊤ (μ.prod μ)) (B C : Set Ω) :
    |kernelRectIntegral μ K B C| ≤
      (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal * (μ.real B * μ.real C) := by
  have hae : ∀ᵐ z ∂(μ.prod μ).restrict (B ×ˢ C),
      ‖K z.1 z.2‖ ≤ (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal := by
    refine ae_restrict_of_ae ((eNorm_ae_le_eLpNormEssSup (uncurry K) (μ.prod μ)).mono fun z hz ↦ ?_)
    have hlt : eLpNorm (uncurry K) ⊤ (μ.prod μ) < ∞ := hK.eLpNorm_lt_top
    have hle : ‖K z.1 z.2‖ₑ ≤ eLpNorm (uncurry K) ⊤ (μ.prod μ) := by
      rw [eLpNorm_exponent_top hK.aestronglyMeasurable]
      exact hz
    simpa [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs] using
      ENNReal.toReal_mono hlt.ne hle
  rw [kernelRectIntegral_def, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top (μ.prod μ) _) hae).trans_eq ?_
  rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]

/-- Diagonal specialization of `abs_kernelRectIntegral_le`: on a finite measure space,
`|K(B, B)| ≤ ‖K‖_∞ * μ.real B ^ 2`. -/
theorem abs_kernelRectIntegral_self_le {K : Ω → Ω → ℝ}
    (hK : MemLp (uncurry K) ⊤ (μ.prod μ)) (B : Set Ω) :
    |kernelRectIntegral μ K B B| ≤
      (eLpNorm (uncurry K) ⊤ (μ.prod μ)).toReal * μ.real B ^ 2 := by
  simpa only [sq] using abs_kernelRectIntegral_le hK B B

private lemma kernelRectIntegral_toMeasurable_right (K : Ω → Ω → ℝ) (B C : Set Ω) :
    kernelRectIntegral μ K B C = kernelRectIntegral μ K B (toMeasurable μ C) := by
  simp only [kernelRectIntegral_def, ← Measure.prod_restrict,
    Measure.restrict_toMeasurable (measure_ne_top μ C)]

private lemma kernelRectIntegral_toMeasurable_left (K : Ω → Ω → ℝ) (B C : Set Ω) :
    kernelRectIntegral μ K B C = kernelRectIntegral μ K (toMeasurable μ B) C := by
  simp only [kernelRectIntegral_def, ← Measure.prod_restrict,
    Measure.restrict_toMeasurable (measure_ne_top μ B)]

/-- Finite additivity of `kernelRectIntegral` in the left set across a pairwise disjoint `Finset`
family of measurable sets. -/
theorem kernelRectIntegral_biUnion_left {K : Ω → Ω → ℝ}
    (hK : MemLp (uncurry K) ⊤ (μ.prod μ)) {ι : Type*} {s : Finset ι} {B : ι → Set Ω}
    (hB : ∀ i ∈ s, MeasurableSet (B i)) (hdisj : (s : Set ι).PairwiseDisjoint B) (C : Set Ω) :
    kernelRectIntegral μ K (⋃ i ∈ s, B i) C =
      ∑ i ∈ s, kernelRectIntegral μ K (B i) C := by
  let C' := toMeasurable μ C
  have hC' : MeasurableSet C' := measurableSet_toMeasurable μ C
  rw [kernelRectIntegral_toMeasurable_right K _ C]
  simp_rw [kernelRectIntegral_toMeasurable_right K _ C, kernelRectIntegral_def]
  have hunion : (⋃ i ∈ s, B i) ×ˢ C' = ⋃ i ∈ s, B i ×ˢ C' := by
    ext z; simp only [mem_prod, mem_iUnion]; aesop
  have hpdisj : (s : Set ι).PairwiseDisjoint (fun i ↦ B i ×ˢ C') :=
    fun i hi j hj hij ↦ (hdisj hi hj hij).set_prod_left C' C'
  rw [hunion, integral_biUnion_finset s (fun i hi ↦ (hB i hi).prod hC') hpdisj
    (fun _ _ ↦ (integrable_uncurry_of_memLp_top hK).integrableOn)]

/-- Finite additivity of `kernelRectIntegral` in the right set across a pairwise disjoint `Finset`
family of measurable sets. -/
theorem kernelRectIntegral_biUnion_right {K : Ω → Ω → ℝ}
    (hK : MemLp (uncurry K) ⊤ (μ.prod μ)) {ι : Type*} {s : Finset ι} {C : ι → Set Ω}
    (hC : ∀ i ∈ s, MeasurableSet (C i)) (hdisj : (s : Set ι).PairwiseDisjoint C) (B : Set Ω) :
    kernelRectIntegral μ K B (⋃ i ∈ s, C i) =
      ∑ i ∈ s, kernelRectIntegral μ K B (C i) := by
  let B' := toMeasurable μ B
  have hB' : MeasurableSet B' := measurableSet_toMeasurable μ B
  rw [kernelRectIntegral_toMeasurable_left K B]
  simp_rw [kernelRectIntegral_toMeasurable_left K B, kernelRectIntegral_def]
  have hunion : B' ×ˢ (⋃ i ∈ s, C i) = ⋃ i ∈ s, B' ×ˢ C i := by
    ext z; simp only [mem_prod, mem_iUnion]; aesop
  have hpdisj : (s : Set ι).PairwiseDisjoint (fun i ↦ B' ×ˢ C i) :=
    fun i hi j hj hij ↦ (hdisj hi hj hij).set_prod_right B' B'
  rw [hunion, integral_biUnion_finset s (fun i hi ↦ hB'.prod (hC i hi)) hpdisj
    (fun _ _ ↦ (integrable_uncurry_of_memLp_top hK).integrableOn)]

/-- Finite additivity of `kernelRectIntegral` in the left set across a pairwise disjoint finite
indexed family of measurable sets. -/
theorem kernelRectIntegral_iUnion_left {K : Ω → Ω → ℝ}
    (hK : MemLp (uncurry K) ⊤ (μ.prod μ)) {α : Type*} [Fintype α] {B : α → Set Ω}
    (hB : ∀ i, MeasurableSet (B i)) (hdisj : Pairwise (Disjoint on B)) (C : Set Ω) :
    kernelRectIntegral μ K (⋃ i, B i) C = ∑ i, kernelRectIntegral μ K (B i) C := by
  simpa using kernelRectIntegral_biUnion_left hK (s := Finset.univ) (fun i _ ↦ hB i)
    (fun i _ j _ hij ↦ hdisj hij) C

/-- Finite additivity of `kernelRectIntegral` in the right set across a pairwise disjoint finite
indexed family of measurable sets. -/
theorem kernelRectIntegral_iUnion_right {K : Ω → Ω → ℝ}
    (hK : MemLp (uncurry K) ⊤ (μ.prod μ)) {α : Type*} [Fintype α] {C : α → Set Ω}
    (hC : ∀ i, MeasurableSet (C i)) (hdisj : Pairwise (Disjoint on C)) (B : Set Ω) :
    kernelRectIntegral μ K B (⋃ i, C i) = ∑ i, kernelRectIntegral μ K B (C i) := by
  simpa using kernelRectIntegral_biUnion_right hK (s := Finset.univ) (fun i _ ↦ hC i)
    (fun i _ j _ hij ↦ hdisj hij) B

/-- Block expansion of `kernelQuadForm` on any finite linear combination of measurable indicators
`∑ i ∈ s, c i * 1_{B i}` (requiring no disjointness among the sets `B i`). -/
theorem kernelQuadForm_sum_indicator {K : Ω → Ω → ℝ}
    (hK : MemLp (uncurry K) ⊤ (μ.prod μ)) {ι : Type*} {s : Finset ι} (c : ι → ℝ)
    {B : ι → Set Ω} (hB : ∀ i ∈ s, MeasurableSet (B i)) :
    kernelQuadForm μ K (fun x ↦ ∑ i ∈ s, c i * (B i).indicator 1 x) =
      ∑ i ∈ s, ∑ j ∈ s, c i * c j * kernelRectIntegral μ K (B i) (B j) := by
  have hint_ind : ∀ i ∈ s, Integrable ((B i).indicator (1 : Ω → ℝ)) μ :=
    fun i hi ↦ (integrable_indicator_iff (hB i hi)).mpr integrableOn_const
  have hint_term : ∀ i ∈ s, ∀ j ∈ s,
      Integrable (fun z : Ω × Ω ↦
        c i * c j * ((B i).indicator 1 z.1 * K z.1 z.2 * (B j).indicator 1 z.2)) (μ.prod μ) :=
    fun i hi j hj ↦
      (integrable_kernelBilinIntegrand hK (hint_ind i hi) (hint_ind j hj)).const_mul (c i * c j)
  have hpoint : (fun z : Ω × Ω ↦
        (∑ i ∈ s, c i * (B i).indicator 1 z.1) * K z.1 z.2 *
          (∑ j ∈ s, c j * (B j).indicator 1 z.2)) =
      fun z : Ω × Ω ↦ ∑ i ∈ s, ∑ j ∈ s,
        c i * c j * ((B i).indicator 1 z.1 * K z.1 z.2 * (B j).indicator 1 z.2) := by
    ext z
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [kernelQuadForm_def, hpoint,
    integral_finsetSum s (fun i hi ↦ integrable_finsetSum s (hint_term i hi))]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum s (hint_term i hi)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_const_mul, ← kernelBilinForm_def,
    kernelBilinForm_indicator_one μ K (hB i hi) (hB j hj)]

/-- `[Fintype ι]` specialization of `kernelQuadForm_sum_indicator` over `Finset.univ`. -/
theorem kernelQuadForm_sum_univ_indicator {K : Ω → Ω → ℝ}
    (hK : MemLp (uncurry K) ⊤ (μ.prod μ)) {ι : Type*} [Fintype ι] (c : ι → ℝ)
    {B : ι → Set Ω} (hB : ∀ i, MeasurableSet (B i)) :
    kernelQuadForm μ K (fun x ↦ ∑ i, c i * (B i).indicator 1 x) =
      ∑ i, ∑ j, c i * c j * kernelRectIntegral μ K (B i) (B j) :=
  kernelQuadForm_sum_indicator hK c fun i _ ↦ hB i

/-- **Equal-measure splitting on atomless finite measure spaces**: every measurable set `A` and
every `m ≠ 0` admit a pairwise disjoint measurable partition `P : Fin m → Set Ω` of `A` with
`μ (P s) = μ A / m` and `μ.real (P s) = μ.real A / m` for every `s : Fin m`. -/
theorem exists_measurable_partition_eq_div [IsAtomless μ] {A : Set Ω}
    (hA : MeasurableSet A) {m : ℕ} (hm : m ≠ 0) :
    ∃ P : Fin m → Set Ω, (∀ s, MeasurableSet (P s)) ∧ Pairwise (Disjoint on P) ∧
      (⋃ s, P s) = A ∧ (∀ s, μ (P s) = μ A / m) ∧ (∀ s, μ.real (P s) = μ.real A / m) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm))
  have hsum : ∑ _s ∈ (Finset.univ : Finset (Fin m)), (μ A / m) = μ A := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.mul_div_cancel (Nat.cast_ne_zero.mpr hm) (ENNReal.natCast_ne_top m)]
  obtain ⟨P, hP_meas, hP_disj, hP_union, hP_eq⟩ :=
    IsAtomless.exists_disjoint_biUnion_eq_of_sum_eq hA (measure_lt_top μ A) hne hsum
  refine ⟨P, fun s ↦ hP_meas s (Finset.mem_univ s),
    fun i j hij ↦ hP_disj (Finset.mem_univ i) (Finset.mem_univ j) hij,
    by simpa using hP_union, fun s ↦ hP_eq s (Finset.mem_univ s), fun s ↦ ?_⟩
  rw [measureReal_def, hP_eq s (Finset.mem_univ s), ENNReal.toReal_div, ENNReal.toReal_natCast,
    ← measureReal_def]

end FiniteMeasureKernelAPI

section SymmKernelBridges

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Every bounded symmetric kernel `K : SymmKernel Ω μ` belongs to `L^∞(μ.prod μ)`. -/
theorem symmKernel_memLp_uncurry_top (K : SymmKernel Ω μ) :
    MemLp (uncurry K) ⊤ (μ.prod μ) := by
  obtain ⟨C, hC⟩ := K.exists_bound
  exact memLp_top_of_bound K.measurable.aestronglyMeasurable C (ae_of_all _ fun z ↦ by
    simpa [uncurry, Real.norm_eq_abs] using hC z.1 z.2)

/-- For `K : SymmKernel Ω μ`, `kernelRectIntegral μ K S T` agrees with `K.rectIntegral μ S T`. -/
@[simp, grind =]
theorem kernelRectIntegral_symmKernel (K : SymmKernel Ω μ) (S T : Set Ω) :
    kernelRectIntegral μ K S T = K.rectIntegral μ S T := by
  rw [kernelRectIntegral_def, SymmKernel.rectIntegral_def]

/-- For `K : SymmKernel Ω μ`, `kernelBilinForm μ K u v` agrees with `K.testIntegral μ u v`. -/
@[simp, grind =]
theorem kernelBilinForm_symmKernel (K : SymmKernel Ω μ) (u v : Ω → ℝ) :
    kernelBilinForm μ K u v = K.testIntegral μ u v := by
  rw [kernelBilinForm_def, SymmKernel.testIntegral_def]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)

/-- For `K : SymmKernel Ω μ`, `kernelQuadForm μ K f` agrees with `K.testIntegral μ f f`. -/
@[simp, grind =]
theorem kernelQuadForm_symmKernel (K : SymmKernel Ω μ) (f : Ω → ℝ) :
    kernelQuadForm μ K f = K.testIntegral μ f f := by
  rw [kernelQuadForm_eq_kernelBilinForm_self, kernelBilinForm_symmKernel]

end SymmKernelBridges

section LocallyDenseAndShiftedKernel

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A graphon `W` on a probability space `(Ω, μ)` is **`p`-locally dense** if
`p * μ.real U ^ 2 ≤ ∫ z in U ×ˢ U, W z.1 z.2 ∂(μ.prod μ)` for every measurable set `U ⊆ Ω`. -/
def IsLocallyDense (W : Graphon Ω μ) (p : ℝ) : Prop :=
  ∀ U : Set Ω, MeasurableSet U → p * μ.real U ^ 2 ≤ ∫ z in U ×ˢ U, W z.1 z.2 ∂(μ.prod μ)

/-- Defining proposition of `IsLocallyDense`. -/
theorem isLocallyDense_def (W : Graphon Ω μ) (p : ℝ) :
    IsLocallyDense W p =
      (∀ U : Set Ω, MeasurableSet U →
        p * μ.real U ^ 2 ≤ ∫ z in U ×ˢ U, W z.1 z.2 ∂(μ.prod μ)) := by
  rfl

/-- Defining characterization of `IsLocallyDense`. -/
@[simp, grind =]
theorem isLocallyDense_iff (W : Graphon Ω μ) (p : ℝ) :
    IsLocallyDense W p ↔
      ∀ U : Set Ω, MeasurableSet U →
        p * μ.real U ^ 2 ≤ ∫ z in U ×ˢ U, W z.1 z.2 ∂(μ.prod μ) := by
  rfl

/-- Reformulation of `IsLocallyDense` via `SymmKernel.rectIntegral`. -/
theorem isLocallyDense_iff_rectIntegral (W : Graphon Ω μ) (p : ℝ) :
    IsLocallyDense W p ↔
      ∀ U : Set Ω, MeasurableSet U → p * μ.real U ^ 2 ≤ W.toSymmKernel.rectIntegral μ U U := by
  simp only [isLocallyDense_iff, SymmKernel.rectIntegral_def, Graphon.coe_toSymmKernel]

/-- Monotonicity of local density in the threshold parameter: if `W` is `q`-locally dense and
`p ≤ q`, then `W` is `p`-locally dense. -/
theorem IsLocallyDense.mono {W : Graphon Ω μ} {p q : ℝ} (hW : IsLocallyDense W q) (hpq : p ≤ q) :
    IsLocallyDense W p :=
  fun U hU ↦ (mul_le_mul_of_nonneg_right hpq (sq_nonneg (μ.real U))).trans (hW U hU)

/-- Forward implication from the fractional quadratic inequality to `p`-local density (valid on any
probability space without atomlessness): testing against `f = 1_U` recovers
`IsLocallyDense W p`. -/
theorem isLocallyDense_of_forall_fractional_ineq (W : Graphon Ω μ) {p : ℝ}
    (h : ∀ f : Ω → ℝ, Measurable f → (∀ x, 0 ≤ f x) → BddAbove (range f) →
      p * (eLpNorm f 1 μ).toReal ^ 2 ≤ ∫ z, f z.1 * W z.1 z.2 * f z.2 ∂(μ.prod μ)) :
    IsLocallyDense W p := by
  intro U hU
  let f : Ω → ℝ := U.indicator 1
  have hf_meas : Measurable f := measurable_const.indicator hU
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hf_bdd : BddAbove (range f) :=
    ⟨1, forall_mem_range.mpr fun x ↦ indicator_le_self' (fun _ _ ↦ zero_le_one) x⟩
  have hf_int : Integrable f μ := (integrable_indicator_iff hU).mpr integrableOn_const
  have hf_norm : (eLpNorm f 1 μ).toReal = μ.real U := by
    rw [eLpNorm_one_toReal_eq_integral_of_nonneg hf_int (ae_of_all _ hf_nonneg),
      integral_indicator hU]
    simp
  have hf_quad : ∫ z, f z.1 * W z.1 z.2 * f z.2 ∂(μ.prod μ) =
      ∫ z in U ×ˢ U, W z.1 z.2 ∂(μ.prod μ) := by
    rw [← kernelQuadForm_def, kernelQuadForm_indicator_one μ W hU, kernelRectIntegral_def]
  simpa only [hf_norm, hf_quad] using h f hf_meas hf_nonneg hf_bdd

/-- The **shifted symmetric kernel** `K(x, y) = W(x, y) - p` associated with a graphon `W` and
real parameter `p`. -/
def shiftedKernel (W : Graphon Ω μ) (p : ℝ) : SymmKernel Ω μ where
  toFun x y := W x y - p
  symm' x y := by rw [W.symm]
  meas' := W.measurable.sub measurable_const
  bdd' := ⟨1 + |p|, fun x y ↦ by
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_of_nonneg (W.nonneg x y)]
    exact W.le_one x y⟩

/-- Underlying function of `shiftedKernel`. -/
theorem shiftedKernel_def (W : Graphon Ω μ) (p : ℝ) :
    ⇑(shiftedKernel W p) = fun x y ↦ W x y - p := by
  rfl

/-- Pointwise evaluation of `shiftedKernel`. -/
@[simp, grind =]
theorem shiftedKernel_apply (W : Graphon Ω μ) (p : ℝ) (x y : Ω) :
    shiftedKernel W p x y = W x y - p := by
  rfl

/-- For every graphon `W` and every `p : ℝ`, the `L^∞(μ.prod μ)` norm of `W - p` is at most
`max p (1 - p)`. -/
theorem eLpNorm_shiftedKernel_top_toReal_le_max (W : Graphon Ω μ) (p : ℝ) :
    (eLpNorm (uncurry (shiftedKernel W p)) ⊤ (μ.prod μ)).toReal ≤ max p (1 - p) := by
  have hmax_nonneg : 0 ≤ max p (1 - p) := by
    linarith [le_max_left p (1 - p), le_max_right p (1 - p)]
  have hpt : ∀ z : Ω × Ω, ‖uncurry (shiftedKernel W p) z‖ ≤ max p (1 - p) := fun z ↦ by
    rw [uncurry_apply_pair, shiftedKernel_apply, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [W.nonneg z.1 z.2, le_max_left p (1 - p)],
      by linarith [W.le_one z.1 z.2, le_max_right p (1 - p)]⟩
  have heLp : eLpNorm (uncurry (shiftedKernel W p)) ⊤ (μ.prod μ) ≤
      ENNReal.ofReal (max p (1 - p)) := by
    rw [eLpNorm_exponent_top (shiftedKernel W p).measurable.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ hpt)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp).trans_eq
    (ENNReal.toReal_ofReal hmax_nonneg)

/-- When `p ∈ [0, 1]`, the `L^∞(μ.prod μ)` norm of `W - p` satisfies
`‖W - p‖_∞ ≤ max p (1 - p) ≤ 1`. -/
theorem eLpNorm_shiftedKernel_top_toReal_le_one (W : Graphon Ω μ) {p : ℝ} (hp : p ∈ Icc 0 1) :
    (eLpNorm (uncurry (shiftedKernel W p)) ⊤ (μ.prod μ)).toReal ≤ max p (1 - p) ∧
      max p (1 - p) ≤ 1 :=
  ⟨eLpNorm_shiftedKernel_top_toReal_le_max W p, max_le hp.2 (by linarith [hp.1])⟩

/-- Quadratic-form reduction for `K = W - p`: for every `μ`-integrable `f : Ω → ℝ`,
`q(f) = ∫ z, f z.1 * W z.1 z.2 * f z.2 ∂(μ.prod μ) - p * (∫ x, f x ∂μ) ^ 2`. -/
theorem kernelQuadForm_shiftedKernel (W : Graphon Ω μ) (p : ℝ) {f : Ω → ℝ} (hf : Integrable f μ) :
    kernelQuadForm μ (shiftedKernel W p) f =
      ∫ z, f z.1 * W z.1 z.2 * f z.2 ∂(μ.prod μ) - p * (∫ x, f x ∂μ) ^ 2 := by
  have hintW : Integrable (fun z : Ω × Ω ↦ f z.1 * W z.1 z.2 * f z.2) (μ.prod μ) :=
    integrable_kernelBilinIntegrand (symmKernel_memLp_uncurry_top W.toSymmKernel) hf hf
  have hintP : Integrable (fun z : Ω × Ω ↦ p * (f z.1 * f z.2)) (μ.prod μ) :=
    (hf.mul_prod hf).const_mul p
  have hsub : (fun z : Ω × Ω ↦ f z.1 * shiftedKernel W p z.1 z.2 * f z.2) =
      fun z : Ω × Ω ↦ f z.1 * W z.1 z.2 * f z.2 - p * (f z.1 * f z.2) := by
    ext z; simp only [shiftedKernel_apply]; ring
  rw [kernelQuadForm_def, hsub, integral_sub hintW hintP, integral_const_mul,
    integral_prod_mul f f, sq]

/-- Nonnegative specialization of `kernelQuadForm_shiftedKernel`: when `f` is `μ`-integrable and
`μ`-almost-everywhere nonnegative,
`q(f) = ∫ z, f z.1 * W z.1 z.2 * f z.2 ∂(μ.prod μ) - p * ‖f‖_1 ^ 2`. -/
theorem kernelQuadForm_shiftedKernel_of_nonneg (W : Graphon Ω μ) (p : ℝ) {f : Ω → ℝ}
    (hf : Integrable f μ) (hf_nonneg : ∀ᵐ x ∂μ, 0 ≤ f x) :
    kernelQuadForm μ (shiftedKernel W p) f =
      ∫ z, f z.1 * W z.1 z.2 * f z.2 ∂(μ.prod μ) - p * (eLpNorm f 1 μ).toReal ^ 2 := by
  rw [kernelQuadForm_shiftedKernel W p hf, eLpNorm_one_toReal_eq_integral_of_nonneg hf hf_nonneg]

/-- A graphon `W` is `p`-locally dense if and only if the shifted quadratic form `q(1_U)` is
nonnegative on the indicator of every measurable set `U`. -/
theorem isLocallyDense_iff_forall_kernelQuadForm_shiftedKernel_indicator_nonneg
    (W : Graphon Ω μ) (p : ℝ) :
    IsLocallyDense W p ↔
      ∀ U : Set Ω, MeasurableSet U →
        0 ≤ kernelQuadForm μ (shiftedKernel W p) (U.indicator 1) := by
  refine forall₂_congr fun U hU ↦ ?_
  have hint : Integrable (U.indicator (1 : Ω → ℝ)) μ :=
    (integrable_indicator_iff hU).mpr integrableOn_const
  have hint_eq : ∫ x, U.indicator (1 : Ω → ℝ) x ∂μ = μ.real U := by
    rw [integral_indicator hU]; simp
  have hquad_eq : ∫ z, U.indicator (1 : Ω → ℝ) z.1 * W z.1 z.2 *
      U.indicator (1 : Ω → ℝ) z.2 ∂(μ.prod μ) = ∫ z in U ×ˢ U, W z.1 z.2 ∂(μ.prod μ) := by
    rw [← kernelQuadForm_def, kernelQuadForm_indicator_one μ W hU, kernelRectIntegral_def]
  rw [kernelQuadForm_shiftedKernel W p hint, hint_eq, hquad_eq, sub_nonneg]

end LocallyDenseAndShiftedKernel

section LocallyDenseConst

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The constant graphon `Graphon.const μ q` is `p`-locally dense if and only if `p ≤ q`. -/
theorem isLocallyDense_const_iff (μ : Measure Ω) [IsProbabilityMeasure μ] (q : I) (p : ℝ) :
    IsLocallyDense (Graphon.const μ q) p ↔ p ≤ (q : ℝ) := by
  rw [isLocallyDense_iff]
  refine ⟨fun h ↦ ?_, fun hpq U _ ↦ ?_⟩
  · have huniv := h univ MeasurableSet.univ
    simpa [Measure.prod_prod] using huniv
  · have hrect : ∫ z in U ×ˢ U, Graphon.const μ q z.1 z.2 ∂(μ.prod μ) =
        (q : ℝ) * μ.real U ^ 2 := by
      simp [Graphon.const_apply, smul_eq_mul, measureReal_def, Measure.prod_prod,
        ENNReal.toReal_mul, sq, mul_comm]
    rw [hrect]
    exact mul_le_mul_of_nonneg_right hpq (sq_nonneg (μ.real U))

/-- The constant graphon `Graphon.const μ p` is `p`-locally dense. -/
theorem isLocallyDense_const (μ : Measure Ω) [IsProbabilityMeasure μ] (p : I) :
    IsLocallyDense (Graphon.const μ p) (p : ℝ) :=
  (isLocallyDense_const_iff μ p p).mpr le_rfl

end LocallyDenseConst

end Papers.arxiv_2609_19014
