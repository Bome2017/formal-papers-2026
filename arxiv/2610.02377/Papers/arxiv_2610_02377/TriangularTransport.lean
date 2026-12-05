module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Blechschmidt, Oliver G. Ernst, Moritz
   Poguntke, Björn Sprungk, "Flow Matching for Fast Posterior Sampling in Bayesian Inverse
   Problems", arXiv:2610.02377, https://arxiv.org/abs/2610.02377. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Block-Triangular Measure Transport and KL Decomposition

This module formalizes block-triangular measure transport disintegration, the Kullback–Leibler
chain rule, and the equivalence of joint KL minimization with expected negative log-likelihood
minimization from Blechschmidt, Ernst, Poguntke, and Sprungk (`arXiv:2610.02377`), verified under
standard Lean axioms.

## Main declarations

* `blockTriangularMap`, `blockTriangularKernel`, `map_blockTriangularMap_apply`,
  `snd_map_blockTriangularMap`, `map_swap_map_blockTriangularMap`: block-triangular map
  `T(x, y) = (T_X(x, y), y)` and its conditional pushforward Markov kernel
  `y ↦ νX.map (fun x ↦ T_X (x, y))`.
* `triangular_transport_disintegration`, `triangular_transport_disintegration_of_kernel`,
  `triangular_transport_disintegration_banach`, `map_blockTriangularMap_eq_of_condKernel`,
  `map_blockTriangularMap_eq_iff`: disintegration characterization of block-triangular pushforwards
  and its converse.
* `klDiv_map_swap`, `klDiv_map_blockTriangularMap`, `klDiv_map_blockTriangularMap_snd`: KL
  divergence chain rule for block-triangular transport maps.
* `expectedNLL`, `map_blockTriangularMap_withDensity_mul`, `toReal_rnDeriv_blockTriangular_ae`,
  `toReal_klDiv_blockTriangular_eq_add_expectedNLL`,
  `toReal_klDiv_blockTriangular_le_iff_expectedNLL_le`: pushforward-density factorization and
  equivalence between joint KL minimization and expected negative log-likelihood minimization.
* `linearGaussianJoint`, `linearGaussianTransport`,
  `linearGaussian_witness_condKernel_and_klDiv`: intended-domain non-vacuity witness on a
  correlated bivariate Gaussian inverse problem on `ℝ × ℝ`.

## Source correspondence

* `paper.tex` (`arXiv:2610.02377`):
  * `\label{eq:blocktriangular}` (lines 442–448): `blockTriangularMap`, `blockTriangularKernel`.
  * `\label{thm:triangular}` (lines 437–480) & converse (lines 643–644):
    `triangular_transport_disintegration`, `triangular_transport_disintegration_of_kernel`,
    `triangular_transport_disintegration_banach`, `map_blockTriangularMap_eq_of_condKernel`,
    `map_blockTriangularMap_eq_iff`.
  * `\label{eq:kl_decomposition}` (lines 530–539): `klDiv_map_blockTriangularMap`,
    `klDiv_map_blockTriangularMap_snd`.
  * `\label{eq:nll_loss}` (lines 501–529): `map_blockTriangularMap_withDensity_mul`,
    `expectedNLL`, `toReal_rnDeriv_blockTriangular_ae`,
    `toReal_klDiv_blockTriangular_eq_add_expectedNLL`,
    `toReal_klDiv_blockTriangular_le_iff_expectedNLL_le`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_02377

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

public section

/-! ### Block-Triangular Maps and Conditional Pushforward Kernels -/

/-- Block-triangular map `T(x, y) = (T_X(x, y), y)` leaving the observation coordinate
unchanged. -/
def blockTriangularMap {𝒳 𝒴 : Type*} (T_X : 𝒳 × 𝒴 → 𝒳) (p : 𝒳 × 𝒴) : 𝒳 × 𝒴 :=
  (T_X p, p.2)

/-- Unfolding identity for `blockTriangularMap`. -/
theorem blockTriangularMap_def {𝒳 𝒴 : Type*} (T_X : 𝒳 × 𝒴 → 𝒳) :
    blockTriangularMap T_X = fun p ↦ (T_X p, p.2) := by
  rfl

/-- Evaluation formula for `blockTriangularMap`. -/
@[simp]
theorem blockTriangularMap_apply {𝒳 𝒴 : Type*} (T_X : 𝒳 × 𝒴 → 𝒳) (p : 𝒳 × 𝒴) :
    blockTriangularMap T_X p = (T_X p, p.2) := by
  rfl

/-- A block-triangular map preserves the second projection. -/
@[simp]
theorem snd_comp_blockTriangularMap {𝒳 𝒴 : Type*} (T_X : 𝒳 × 𝒴 → 𝒳) :
    Prod.snd ∘ blockTriangularMap T_X = Prod.snd := by
  rfl

/-- Measurability of the block-triangular map induced by a measurable `T_X`. -/
theorem measurable_blockTriangularMap {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {T_X : 𝒳 × 𝒴 → 𝒳} (hT : Measurable T_X) :
    Measurable (blockTriangularMap T_X) :=
  hT.prodMk measurable_snd

/-- Preimage slice identity `[T⁻¹(B)]_y = T_X(·, y)⁻¹(B_y)` for a block-triangular map. -/
theorem preimage_blockTriangularMap_slice {𝒳 𝒴 : Type*} (T_X : 𝒳 × 𝒴 → 𝒳)
    (B : Set (𝒳 × 𝒴)) (y : 𝒴) :
    {x : 𝒳 | (x, y) ∈ blockTriangularMap T_X ⁻¹' B} =
      (fun x ↦ T_X (x, y)) ⁻¹' {x : 𝒳 | (x, y) ∈ B} := by
  rfl

/-- Markov kernel `y ↦ νX.map (fun x ↦ T_X (x, y))` associated with the parameter component of a
block-triangular map. -/
noncomputable def blockTriangularKernel {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (νX : Measure 𝒳) (T_X : 𝒳 × 𝒴 → 𝒳) : Kernel 𝒴 𝒳 :=
  (Kernel.const 𝒴 νX ×ₖ Kernel.id).map T_X

/-- Unfolding identity for `blockTriangularKernel`. -/
theorem blockTriangularKernel_def {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (νX : Measure 𝒳) (T_X : 𝒳 × 𝒴 → 𝒳) :
    blockTriangularKernel νX T_X = (Kernel.const 𝒴 νX ×ₖ Kernel.id).map T_X := by
  rfl

/-- Evaluation of `blockTriangularKernel νX T_X` at `y` equals the slice pushforward
`νX.map (fun x ↦ T_X (x, y))`. -/
@[simp]
theorem blockTriangularKernel_apply {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (νX : Measure 𝒳) [SFinite νX] {T_X : 𝒳 × 𝒴 → 𝒳} (hT : Measurable T_X) (y : 𝒴) :
    blockTriangularKernel νX T_X y = νX.map (fun x ↦ T_X (x, y)) := by
  rw [blockTriangularKernel_def, Kernel.map_apply _ hT, Kernel.prod_apply, Kernel.const_apply,
    Kernel.id_apply]
  ext s hs
  have hTx : Measurable (fun x ↦ T_X (x, y)) := hT.comp (measurable_id.prodMk measurable_const)
  rw [Measure.map_apply hT hs, Measure.map_apply hTx hs, Measure.prod_apply_symm (hT hs),
    lintegral_dirac']
  · rfl
  · exact measurable_measure_prodMk_right (hT hs)

/-- `blockTriangularKernel νX T_X` is a Markov kernel whenever `νX` is a probability measure and
`T_X` is measurable. -/
theorem isMarkovKernel_blockTriangularKernel {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (νX : Measure 𝒳) [IsProbabilityMeasure νX] {T_X : 𝒳 × 𝒴 → 𝒳} (hT : Measurable T_X) :
    IsMarkovKernel (blockTriangularKernel νX T_X) := by
  rw [blockTriangularKernel_def]
  exact Kernel.IsMarkovKernel.map _ hT

/-- Fubini pushforward formula for a block-triangular map applied to a product measure. -/
theorem map_blockTriangularMap_apply {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (νX : Measure 𝒳) [SFinite νX] (νY : Measure 𝒴) [SFinite νY]
    {T_X : 𝒳 × 𝒴 → 𝒳} (hT : Measurable T_X) {B : Set (𝒳 × 𝒴)} (hB : MeasurableSet B) :
    (νX.prod νY).map (blockTriangularMap T_X) B =
      ∫⁻ y, νX.map (fun x ↦ T_X (x, y)) {x : 𝒳 | (x, y) ∈ B} ∂νY := by
  have hBT : Measurable (blockTriangularMap T_X) := measurable_blockTriangularMap hT
  rw [Measure.map_apply hBT hB, Measure.prod_apply_symm (hBT hB)]
  refine lintegral_congr fun y ↦ ?_
  have hslice : MeasurableSet {x : 𝒳 | (x, y) ∈ B} :=
    (measurable_id.prodMk measurable_const) hB
  have hTx : Measurable (fun x ↦ T_X (x, y)) := hT.comp (measurable_id.prodMk measurable_const)
  rw [Measure.map_apply hTx hslice]
  rfl

/-- Pushing a product measure forward by a block-triangular map preserves the `𝒴`-marginal. -/
theorem snd_map_blockTriangularMap {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (νX : Measure 𝒳) [IsProbabilityMeasure νX] (νY : Measure 𝒴) [SFinite νY]
    {T_X : 𝒳 × 𝒴 → 𝒳} (hT : Measurable T_X) :
    ((νX.prod νY).map (blockTriangularMap T_X)).snd = νY := by
  rw [Measure.snd, Measure.map_map measurable_snd (measurable_blockTriangularMap hT),
    snd_comp_blockTriangularMap, Measure.map_snd_prod, measure_univ, one_smul]

/-- Swapping coordinates identifies the block-triangular pushforward with the composition-product
of `νY` and `blockTriangularKernel νX T_X`. -/
theorem map_swap_map_blockTriangularMap {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (νX : Measure 𝒳) [IsProbabilityMeasure νX] (νY : Measure 𝒴) [SFinite νY]
    {T_X : 𝒳 × 𝒴 → 𝒳} (hT : Measurable T_X) :
    ((νX.prod νY).map (blockTriangularMap T_X)).map Prod.swap =
      νY ⊗ₘ blockTriangularKernel νX T_X := by
  have := isMarkovKernel_blockTriangularKernel νX hT
  ext s hs
  rw [Measure.map_apply measurable_swap hs,
    map_blockTriangularMap_apply νX νY hT (measurable_swap hs), Measure.compProd_apply hs]
  refine lintegral_congr fun y ↦ ?_
  rw [blockTriangularKernel_apply νX hT y]
  rfl

/-! ### Disintegration of Block-Triangular Pushforwards and Converse -/

/-- Disintegration theorem for block-triangular transport maps: if a measurable block-triangular
map pushes `νX.prod νY` forward to `π`, then `νY = π.snd` and the slice maps `T_X(·, y)` push
`νX` forward to the conditional distribution of `π` given `y` for `π.snd`-almost every `y`. -/
theorem triangular_transport_disintegration
    {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [MeasurableSpace 𝒴]
    (νX : Measure 𝒳) [IsProbabilityMeasure νX]
    (νY : Measure 𝒴) [IsProbabilityMeasure νY]
    (π : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure π]
    {T_X : 𝒳 × 𝒴 → 𝒳} (hT : Measurable T_X)
    (hpush : (νX.prod νY).map (blockTriangularMap T_X) = π) :
    νY = π.snd ∧
      ∀ᵐ y ∂π.snd, νX.map (fun x ↦ T_X (x, y)) = (π.map Prod.swap).condKernel y := by
  have hY : νY = π.snd := by
    rw [← hpush, snd_map_blockTriangularMap νX νY hT]
  refine ⟨hY, ?_⟩
  have := isMarkovKernel_blockTriangularKernel νX hT
  have hcomp : π.map Prod.swap = (π.map Prod.swap).fst ⊗ₘ blockTriangularKernel νX T_X := by
    rw [Measure.fst_map_swap, ← hY, ← hpush, map_swap_map_blockTriangularMap νX νY hT]
  have huniq := eq_condKernel_of_measure_eq_compProd (blockTriangularKernel νX T_X) hcomp
  rw [Measure.fst_map_swap] at huniq
  filter_upwards [huniq] with y hy
  simpa [blockTriangularKernel_apply νX hT y] using hy

/-- Disintegration of a block-triangular pushforward stated directly against any finite
disintegration kernel `κ` satisfying `π.snd ⊗ₘ κ = π.map Prod.swap`. -/
theorem triangular_transport_disintegration_of_kernel
    {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [MeasurableSpace 𝒴]
    (νX : Measure 𝒳) [IsProbabilityMeasure νX]
    (νY : Measure 𝒴) [IsProbabilityMeasure νY]
    (π : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure π]
    (κ : Kernel 𝒴 𝒳) [IsFiniteKernel κ]
    (hκ : π.snd ⊗ₘ κ = π.map Prod.swap)
    {T_X : 𝒳 × 𝒴 → 𝒳} (hT : Measurable T_X)
    (hpush : (νX.prod νY).map (blockTriangularMap T_X) = π) :
    νY = π.snd ∧ ∀ᵐ y ∂π.snd, νX.map (fun x ↦ T_X (x, y)) = κ y := by
  obtain ⟨hY, hcond⟩ := triangular_transport_disintegration νX νY π hT hpush
  have hκ' : π.map Prod.swap = (π.map Prod.swap).fst ⊗ₘ κ := by
    rw [Measure.fst_map_swap, hκ]
  have hκ_uniq := eq_condKernel_of_measure_eq_compProd κ hκ'
  rw [Measure.fst_map_swap] at hκ_uniq
  refine ⟨hY, ?_⟩
  filter_upwards [hcond, hκ_uniq] with y hy1 hy2
  exact hy1.trans hy2.symm

/-- Specialization of block-triangular transport disintegration to separable real Banach spaces
`𝒳` and `𝒴` equipped with their Borel σ-algebras. -/
@[nolint unusedArguments]
theorem triangular_transport_disintegration_banach
    {𝒳 𝒴 : Type*}
    [NormedAddCommGroup 𝒳] [NormedSpace ℝ 𝒳] [CompleteSpace 𝒳]
    [SecondCountableTopology 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳]
    [NormedAddCommGroup 𝒴] [NormedSpace ℝ 𝒴] [CompleteSpace 𝒴]
    [SecondCountableTopology 𝒴] [MeasurableSpace 𝒴] [BorelSpace 𝒴]
    (νX : Measure 𝒳) [IsProbabilityMeasure νX]
    (νY : Measure 𝒴) [IsProbabilityMeasure νY]
    (π : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure π]
    {T_X : 𝒳 × 𝒴 → 𝒳} (hT : Measurable T_X)
    (hpush : (νX.prod νY).map (blockTriangularMap T_X) = π) :
    νY = π.snd ∧
      ∀ᵐ y ∂π.snd, νX.map (fun x ↦ T_X (x, y)) = (π.map Prod.swap).condKernel y :=
  triangular_transport_disintegration νX νY π hT hpush

/-- Converse to block-triangular transport disintegration: if `νY = π.snd` and each slice map
`T_X(·, y)` pushes `νX` forward to the conditional distribution of `π` given `y` for `π.snd`-a.e.
`y`, then the block-triangular map pushes `νX.prod νY` forward to `π`. -/
theorem map_blockTriangularMap_eq_of_condKernel
    {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [MeasurableSpace 𝒴]
    (νX : Measure 𝒳) [IsProbabilityMeasure νX]
    (νY : Measure 𝒴) [IsProbabilityMeasure νY]
    (π : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure π]
    {T_X : 𝒳 × 𝒴 → 𝒳} (hT : Measurable T_X)
    (hY : νY = π.snd)
    (hcond : ∀ᵐ y ∂π.snd, νX.map (fun x ↦ T_X (x, y)) = (π.map Prod.swap).condKernel y) :
    (νX.prod νY).map (blockTriangularMap T_X) = π := by
  have := isMarkovKernel_blockTriangularKernel νX hT
  have hswap :
      ((νX.prod νY).map (blockTriangularMap T_X)).map Prod.swap = π.map Prod.swap := by
    rw [map_swap_map_blockTriangularMap νX νY hT, hY]
    have hae : blockTriangularKernel νX T_X =ᵐ[π.snd] (π.map Prod.swap).condKernel := by
      filter_upwards [hcond] with y hy
      rw [blockTriangularKernel_apply νX hT y, hy]
    rw [Measure.compProd_congr hae, ← Measure.fst_map_swap (ρ := π), Measure.disintegrate]
  have hinv := congrArg (fun μ ↦ μ.map Prod.swap) hswap
  simpa [Measure.map_map measurable_swap measurable_swap, Function.comp_def] using hinv

/-- Equivalence characterization of exact block-triangular transport combining disintegration and
its converse. -/
theorem map_blockTriangularMap_eq_iff
    {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [MeasurableSpace 𝒴]
    (νX : Measure 𝒳) [IsProbabilityMeasure νX]
    (νY : Measure 𝒴) [IsProbabilityMeasure νY]
    (π : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure π]
    {T_X : 𝒳 × 𝒴 → 𝒳} (hT : Measurable T_X) :
    (νX.prod νY).map (blockTriangularMap T_X) = π ↔
      νY = π.snd ∧
        ∀ᵐ y ∂π.snd, νX.map (fun x ↦ T_X (x, y)) = (π.map Prod.swap).condKernel y :=
  ⟨triangular_transport_disintegration νX νY π hT,
    fun ⟨hY, hcond⟩ ↦ map_blockTriangularMap_eq_of_condKernel νX νY π hT hY hcond⟩

/-! ### KL Divergence Chain Rule for Block-Triangular Maps -/

/-- Invariance of Kullback–Leibler divergence under coordinate swap `Prod.swap`. -/
theorem klDiv_map_swap {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (μ ν : Measure (𝒳 × 𝒴)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map Prod.swap) (ν.map Prod.swap) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν measurable_swap) ?_
  have hle := klDiv_map_le (μ.map Prod.swap) (ν.map Prod.swap) measurable_swap
  simpa [Measure.map_map measurable_swap measurable_swap, Function.comp_def] using hle

/-- KL chain rule for a block-triangular pushforward `(νX.prod νY).map (blockTriangularMap T_X)`:
the joint KL divergence decomposes into the marginal KL divergence `klDiv π.snd νY` plus the
expected conditional KL divergence over `y ∼ π.snd`. -/
theorem klDiv_map_blockTriangularMap
    {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [MeasurableSpace 𝒴]
    (π : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure π]
    (νX : Measure 𝒳) [IsProbabilityMeasure νX]
    (νY : Measure 𝒴) [IsProbabilityMeasure νY]
    {T_X : 𝒳 × 𝒴 → 𝒳} (hT : Measurable T_X) :
    klDiv π ((νX.prod νY).map (blockTriangularMap T_X)) =
      klDiv π.snd νY +
        ∫⁻ y, klDiv ((π.map Prod.swap).condKernel y)
          (νX.map (fun x ↦ T_X (x, y))) ∂π.snd := by
  have : IsProbabilityMeasure ((νX.prod νY).map (blockTriangularMap T_X)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_blockTriangularMap hT).aemeasurable).mpr inferInstance
  have := isMarkovKernel_blockTriangularKernel νX hT
  rw [← klDiv_map_swap π ((νX.prod νY).map (blockTriangularMap T_X)),
    map_swap_map_blockTriangularMap νX νY hT]
  have hdis : π.map Prod.swap = π.snd ⊗ₘ (π.map Prod.swap).condKernel := by
    rw [← Measure.fst_map_swap (ρ := π), Measure.disintegrate]
  conv_lhs => rw [hdis]
  rw [TauCeti.klDiv_compProd_eq_add_lintegral]
  congr 1
  refine lintegral_congr fun y ↦ ?_
  rw [blockTriangularKernel_apply νX hT y]

/-- When the reference `𝒴`-marginal matches `π.snd`, the joint KL divergence equals the expected
conditional KL divergence over `y ∼ π.snd`. -/
theorem klDiv_map_blockTriangularMap_snd
    {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [MeasurableSpace 𝒴]
    (π : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure π]
    (νX : Measure 𝒳) [IsProbabilityMeasure νX]
    {T_X : 𝒳 × 𝒴 → 𝒳} (hT : Measurable T_X) :
    klDiv π ((νX.prod π.snd).map (blockTriangularMap T_X)) =
      ∫⁻ y, klDiv ((π.map Prod.swap).condKernel y)
        (νX.map (fun x ↦ T_X (x, y))) ∂π.snd := by
  rw [klDiv_map_blockTriangularMap π νX π.snd hT, klDiv_self, zero_add]

/-! ### Equivalence of Joint KL Minimization and Expected Negative Log-Likelihood -/

/-- Expected negative log-likelihood objective `L = -𝔼_{(x, y) ∼ π}[log pFlow(y, x)]` for a
conditional flow density `pFlow`. -/
noncomputable def expectedNLL {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (π : Measure (𝒳 × 𝒴)) (pFlow : 𝒴 → 𝒳 → ℝ) : ℝ :=
  -∫ p, Real.log (pFlow p.2 p.1) ∂π

/-- Unfolding identity for `expectedNLL`. -/
theorem expectedNLL_def {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (π : Measure (𝒳 × 𝒴)) (pFlow : 𝒴 → 𝒳 → ℝ) :
    expectedNLL π pFlow = -∫ p, Real.log (pFlow p.2 p.1) ∂π := by
  rfl

private theorem ac_of_withDensity_pos {α : Type*} [MeasurableSpace α]
    {μ π ρ : Measure α} {f g : α → ℝ≥0∞}
    (hπ : π = μ.withDensity f) (hρ : ρ = μ.withDensity g)
    (hg : Measurable g) (hg_pos : ∀ᵐ a ∂π, g a ≠ 0) :
    π ≪ ρ := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hρs ↦ ?_
  rw [hρ, withDensity_apply _ hs, setLIntegral_eq_zero_iff' hs hg.aemeasurable] at hρs
  have hπ_ac : π ≪ μ := hπ ▸ withDensity_absolutelyContinuous μ f
  have hzero : ∀ᵐ a ∂π, a ∈ s → g a = 0 := hπ_ac hρs
  have hnotmem : ∀ᵐ a ∂π, a ∉ s := by
    filter_upwards [hzero, hg_pos] with a ha hpos hmem
    exact hpos (ha hmem)
  exact measure_mono_null (fun a ha ↦ by simpa using ha) (ae_iff.mp hnotmem)

/-- Pushforward density factorization for a block-triangular map applied to a product measure:
if `νY` has `μY`-density `pY ≥ 0` and for `νY`-almost every `y` the slice pushforward
`νX.map (fun x ↦ T_X (x, y))` has `μX`-density `pFlow y`, then the joint pushforward
`(νX.prod νY).map (blockTriangularMap T_X)` has `(μX.prod μY)`-density
`(x, y) ↦ pFlow y x * pY y`. -/
theorem map_blockTriangularMap_withDensity_mul
    {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (μX : Measure 𝒳) [SFinite μX] (μY : Measure 𝒴) [SFinite μY]
    (νX : Measure 𝒳) [SFinite νX] (νY : Measure 𝒴) [SFinite νY]
    {T_X : 𝒳 × 𝒴 → 𝒳} (hT : Measurable T_X)
    {pFlow : 𝒴 → 𝒳 → ℝ} {pY : 𝒴 → ℝ}
    (hpFlow_meas : Measurable (fun p : 𝒳 × 𝒴 ↦ pFlow p.2 p.1))
    (hpY_meas : Measurable pY)
    (hpY_nn : ∀ y, 0 ≤ pY y)
    (hνY : νY = μY.withDensity (fun y ↦ ENNReal.ofReal (pY y)))
    (hflow : ∀ᵐ y ∂νY,
      νX.map (fun x ↦ T_X (x, y)) = μX.withDensity (fun x ↦ ENNReal.ofReal (pFlow y x))) :
    (νX.prod νY).map (blockTriangularMap T_X) =
      (μX.prod μY).withDensity (fun p ↦ ENNReal.ofReal (pFlow p.2 p.1 * pY p.2)) := by
  ext B hB
  have hprod_meas : Measurable (fun p : 𝒳 × 𝒴 ↦ ENNReal.ofReal (pFlow p.2 p.1 * pY p.2)) :=
    (hpFlow_meas.mul (hpY_meas.comp measurable_snd)).ennreal_ofReal
  rw [map_blockTriangularMap_apply νX νY hT hB, withDensity_apply _ hB, ← lintegral_indicator hB,
    lintegral_prod_symm _ (hprod_meas.indicator hB).aemeasurable]
  have hcongr :
      ∫⁻ y, νX.map (fun x ↦ T_X (x, y)) {x : 𝒳 | (x, y) ∈ B} ∂νY =
        ∫⁻ y, (μX.withDensity (fun x ↦ ENNReal.ofReal (pFlow y x))) {x : 𝒳 | (x, y) ∈ B} ∂νY :=
    lintegral_congr_ae (hflow.mono fun y hy ↦ by dsimp only; rw [hy])
  rw [hcongr, hνY,
    lintegral_withDensity_eq_lintegral_mul_non_measurable μY hpY_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine lintegral_congr fun y ↦ ?_
  have hslice : MeasurableSet {x : 𝒳 | (x, y) ∈ B} :=
    (measurable_id.prodMk measurable_const) hB
  have hpFlow_y : Measurable (fun x ↦ ENNReal.ofReal (pFlow y x)) :=
    (hpFlow_meas.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
  rw [Pi.mul_apply, withDensity_apply _ hslice, ← lintegral_indicator hslice,
    ← lintegral_const_mul _ (hpFlow_y.indicator hslice)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hxy : (x, y) ∈ B
  · have hmem : x ∈ {x : 𝒳 | (x, y) ∈ B} := hxy
    simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hxy]
    rw [mul_comm, ← ENNReal.ofReal_mul' (hpY_nn y)]
  · have hmem : x ∉ {x : 𝒳 | (x, y) ∈ B} := hxy
    simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hxy]

/-- Cancellation of the shared marginal density `pY` in the Radon–Nikodym derivative between `π`
and the block-triangular pushforward `(νX.prod π.snd).map (blockTriangularMap T_X)`. -/
theorem toReal_rnDeriv_blockTriangular_ae
    {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (μX : Measure 𝒳) [SigmaFinite μX] (μY : Measure 𝒴) [SigmaFinite μY]
    (π : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure π]
    (νX : Measure 𝒳) [IsProbabilityMeasure νX]
    {T_X : 𝒳 × 𝒴 → 𝒳} (hT : Measurable T_X)
    {pPost pFlow : 𝒴 → 𝒳 → ℝ} {pY : 𝒴 → ℝ}
    (hpPost_meas : Measurable (fun p : 𝒳 × 𝒴 ↦ pPost p.2 p.1))
    (hpFlow_meas : Measurable (fun p : 𝒳 × 𝒴 ↦ pFlow p.2 p.1))
    (hpY_meas : Measurable pY)
    (hpY_nn : ∀ y, 0 ≤ pY y)
    (hpPost_pos : ∀ᵐ p ∂π, 0 < pPost p.2 p.1)
    (hpFlow_pos : ∀ᵐ p ∂π, 0 < pFlow p.2 p.1)
    (hpY_pos : ∀ᵐ p ∂π, 0 < pY p.2)
    (hπ : π = (μX.prod μY).withDensity (fun p ↦ ENNReal.ofReal (pPost p.2 p.1 * pY p.2)))
    (hπY : π.snd = μY.withDensity (fun y ↦ ENNReal.ofReal (pY y)))
    (hflow : ∀ᵐ y ∂π.snd,
      νX.map (fun x ↦ T_X (x, y)) = μX.withDensity (fun x ↦ ENNReal.ofReal (pFlow y x))) :
    ∀ᵐ p ∂π,
      (π.rnDeriv ((νX.prod π.snd).map (blockTriangularMap T_X)) p).toReal =
        pPost p.2 p.1 / pFlow p.2 p.1 := by
  set π_T := (νX.prod π.snd).map (blockTriangularMap T_X)
  set μ := μX.prod μY
  have hπT : π_T = μ.withDensity (fun p ↦ ENNReal.ofReal (pFlow p.2 p.1 * pY p.2)) :=
    map_blockTriangularMap_withDensity_mul μX μY νX π.snd hT hpFlow_meas hpY_meas hpY_nn hπY hflow
  have : IsProbabilityMeasure π_T :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_blockTriangularMap hT).aemeasurable).mpr inferInstance
  have hf_meas : Measurable (fun p : 𝒳 × 𝒴 ↦ ENNReal.ofReal (pPost p.2 p.1 * pY p.2)) :=
    (hpPost_meas.mul (hpY_meas.comp measurable_snd)).ennreal_ofReal
  have hg_meas : Measurable (fun p : 𝒳 × 𝒴 ↦ ENNReal.ofReal (pFlow p.2 p.1 * pY p.2)) :=
    (hpFlow_meas.mul (hpY_meas.comp measurable_snd)).ennreal_ofReal
  have hg_pos : ∀ᵐ p ∂π, ENNReal.ofReal (pFlow p.2 p.1 * pY p.2) ≠ 0 := by
    filter_upwards [hpFlow_pos, hpY_pos] with p hpF hpY
    exact (ENNReal.ofReal_pos.mpr (mul_pos hpF hpY)).ne'
  have hπ_ac : π ≪ μ := hπ ▸ withDensity_absolutelyContinuous μ _
  have hπT_ac : π_T ≪ μ := hπT ▸ withDensity_absolutelyContinuous μ _
  have hπ_ac_πT : π ≪ π_T := ac_of_withDensity_pos hπ hπT hg_meas hg_pos
  have hdiv : π.rnDeriv π_T =ᵐ[π] fun p ↦ π.rnDeriv μ p / π_T.rnDeriv μ p :=
    hπ_ac_πT (Measure.rnDeriv_eq_div hπ_ac hπT_ac)
  have hnum : π.rnDeriv μ =ᵐ[π] fun p ↦ ENNReal.ofReal (pPost p.2 p.1 * pY p.2) :=
    hπ_ac (hπ.symm ▸ Measure.rnDeriv_withDensity μ hf_meas)
  have hden : π_T.rnDeriv μ =ᵐ[π] fun p ↦ ENNReal.ofReal (pFlow p.2 p.1 * pY p.2) :=
    hπ_ac (hπT.symm ▸ Measure.rnDeriv_withDensity μ hg_meas)
  filter_upwards [hdiv, hnum, hden, hpPost_pos, hpFlow_pos, hpY_pos]
    with p hdiv_p hnum_p hden_p hpPost_p hpFlow_p hpY_p
  rw [hdiv_p, hnum_p, hden_p, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (mul_pos hpPost_p hpY_p).le,
    ENNReal.toReal_ofReal (mul_pos hpFlow_p hpY_p).le,
    mul_div_mul_right _ _ hpY_p.ne']

/-- Decomposition of the joint KL divergence into the posterior entropy term plus the expected
negative log-likelihood `expectedNLL π pFlow`. -/
theorem toReal_klDiv_blockTriangular_eq_add_expectedNLL
    {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (μX : Measure 𝒳) [SigmaFinite μX] (μY : Measure 𝒴) [SigmaFinite μY]
    (π : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure π]
    (νX : Measure 𝒳) [IsProbabilityMeasure νX]
    {T_X : 𝒳 × 𝒴 → 𝒳} (hT : Measurable T_X)
    {pPost pFlow : 𝒴 → 𝒳 → ℝ} {pY : 𝒴 → ℝ}
    (hpPost_meas : Measurable (fun p : 𝒳 × 𝒴 ↦ pPost p.2 p.1))
    (hpFlow_meas : Measurable (fun p : 𝒳 × 𝒴 ↦ pFlow p.2 p.1))
    (hpY_meas : Measurable pY)
    (hpY_nn : ∀ y, 0 ≤ pY y)
    (hpPost_pos : ∀ᵐ p ∂π, 0 < pPost p.2 p.1)
    (hpFlow_pos : ∀ᵐ p ∂π, 0 < pFlow p.2 p.1)
    (hpY_pos : ∀ᵐ p ∂π, 0 < pY p.2)
    (hPost_int : Integrable (fun p ↦ Real.log (pPost p.2 p.1)) π)
    (hFlow_int : Integrable (fun p ↦ Real.log (pFlow p.2 p.1)) π)
    (hπ : π = (μX.prod μY).withDensity (fun p ↦ ENNReal.ofReal (pPost p.2 p.1 * pY p.2)))
    (hπY : π.snd = μY.withDensity (fun y ↦ ENNReal.ofReal (pY y)))
    (hflow : ∀ᵐ y ∂π.snd,
      νX.map (fun x ↦ T_X (x, y)) = μX.withDensity (fun x ↦ ENNReal.ofReal (pFlow y x))) :
    (klDiv π ((νX.prod π.snd).map (blockTriangularMap T_X))).toReal =
      (∫ p, Real.log (pPost p.2 p.1) ∂π) + expectedNLL π pFlow := by
  set π_T := (νX.prod π.snd).map (blockTriangularMap T_X)
  have hπT : π_T = (μX.prod μY).withDensity (fun p ↦ ENNReal.ofReal (pFlow p.2 p.1 * pY p.2)) :=
    map_blockTriangularMap_withDensity_mul μX μY νX π.snd hT hpFlow_meas hpY_meas hpY_nn hπY hflow
  have : IsProbabilityMeasure π_T :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_blockTriangularMap hT).aemeasurable).mpr inferInstance
  have hg_meas : Measurable (fun p : 𝒳 × 𝒴 ↦ ENNReal.ofReal (pFlow p.2 p.1 * pY p.2)) :=
    (hpFlow_meas.mul (hpY_meas.comp measurable_snd)).ennreal_ofReal
  have hg_pos : ∀ᵐ p ∂π, ENNReal.ofReal (pFlow p.2 p.1 * pY p.2) ≠ 0 := by
    filter_upwards [hpFlow_pos, hpY_pos] with p hpF hpY
    exact (ENNReal.ofReal_pos.mpr (mul_pos hpF hpY)).ne'
  have hπ_ac_πT : π ≪ π_T := ac_of_withDensity_pos hπ hπT hg_meas hg_pos
  have hrn := toReal_rnDeriv_blockTriangular_ae μX μY π νX hT
    hpPost_meas hpFlow_meas hpY_meas hpY_nn hpPost_pos hpFlow_pos hpY_pos hπ hπY hflow
  have hllr :
      llr π π_T =ᵐ[π] fun p ↦ Real.log (pPost p.2 p.1) - Real.log (pFlow p.2 p.1) := by
    filter_upwards [hrn, hpPost_pos, hpFlow_pos] with p hrn_p hpPost_p hpFlow_p
    rw [llr_def]
    dsimp only
    rw [hrn_p, Real.log_div hpPost_p.ne' hpFlow_p.ne']
  have huniv : π Set.univ = π_T Set.univ := by simp
  rw [toReal_klDiv_of_measure_eq hπ_ac_πT huniv, integral_congr_ae hllr,
    integral_sub hPost_int hFlow_int, expectedNLL_def, sub_eq_add_neg]

/-- Equivalence of comparing joint KL divergences and comparing expected negative log-likelihoods
across two block-triangular flow maps sharing the same target joint measure `π`. -/
theorem toReal_klDiv_blockTriangular_le_iff_expectedNLL_le
    {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (μX : Measure 𝒳) [SigmaFinite μX] (μY : Measure 𝒴) [SigmaFinite μY]
    (π : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure π]
    (νX : Measure 𝒳) [IsProbabilityMeasure νX]
    {T_X₁ T_X₂ : 𝒳 × 𝒴 → 𝒳} (hT₁ : Measurable T_X₁) (hT₂ : Measurable T_X₂)
    {pPost pFlow₁ pFlow₂ : 𝒴 → 𝒳 → ℝ} {pY : 𝒴 → ℝ}
    (hpPost_meas : Measurable (fun p : 𝒳 × 𝒴 ↦ pPost p.2 p.1))
    (hpFlow₁_meas : Measurable (fun p : 𝒳 × 𝒴 ↦ pFlow₁ p.2 p.1))
    (hpFlow₂_meas : Measurable (fun p : 𝒳 × 𝒴 ↦ pFlow₂ p.2 p.1))
    (hpY_meas : Measurable pY)
    (hpY_nn : ∀ y, 0 ≤ pY y)
    (hpPost_pos : ∀ᵐ p ∂π, 0 < pPost p.2 p.1)
    (hpFlow₁_pos : ∀ᵐ p ∂π, 0 < pFlow₁ p.2 p.1)
    (hpFlow₂_pos : ∀ᵐ p ∂π, 0 < pFlow₂ p.2 p.1)
    (hpY_pos : ∀ᵐ p ∂π, 0 < pY p.2)
    (hPost_int : Integrable (fun p ↦ Real.log (pPost p.2 p.1)) π)
    (hFlow₁_int : Integrable (fun p ↦ Real.log (pFlow₁ p.2 p.1)) π)
    (hFlow₂_int : Integrable (fun p ↦ Real.log (pFlow₂ p.2 p.1)) π)
    (hπ : π = (μX.prod μY).withDensity (fun p ↦ ENNReal.ofReal (pPost p.2 p.1 * pY p.2)))
    (hπY : π.snd = μY.withDensity (fun y ↦ ENNReal.ofReal (pY y)))
    (hflow₁ : ∀ᵐ y ∂π.snd,
      νX.map (fun x ↦ T_X₁ (x, y)) = μX.withDensity (fun x ↦ ENNReal.ofReal (pFlow₁ y x)))
    (hflow₂ : ∀ᵐ y ∂π.snd,
      νX.map (fun x ↦ T_X₂ (x, y)) = μX.withDensity (fun x ↦ ENNReal.ofReal (pFlow₂ y x))) :
    (klDiv π ((νX.prod π.snd).map (blockTriangularMap T_X₁))).toReal ≤
        (klDiv π ((νX.prod π.snd).map (blockTriangularMap T_X₂))).toReal ↔
      expectedNLL π pFlow₁ ≤ expectedNLL π pFlow₂ := by
  rw [toReal_klDiv_blockTriangular_eq_add_expectedNLL μX μY π νX hT₁ hpPost_meas hpFlow₁_meas
      hpY_meas hpY_nn hpPost_pos hpFlow₁_pos hpY_pos hPost_int hFlow₁_int hπ hπY hflow₁,
    toReal_klDiv_blockTriangular_eq_add_expectedNLL μX μY π νX hT₂ hpPost_meas hpFlow₂_meas
      hpY_meas hpY_nn hpPost_pos hpFlow₂_pos hpY_pos hPost_int hFlow₂_int hπ hπY hflow₂,
    add_le_add_iff_left]

/-! ### Intended-Domain Non-Vacuity Witness: Correlated Linear Gaussian Inverse Problem -/

/-- Joint distribution of `(X, Y)` for the linear Gaussian inverse problem `X ∼ N(0, 1)`,
`Y = X + ε` with independent `ε ∼ N(0, 1)`. -/
noncomputable def linearGaussianJoint : Measure (ℝ × ℝ) :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2))

/-- Unfolding identity for `linearGaussianJoint`. -/
theorem linearGaussianJoint_def :
    linearGaussianJoint =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2)) := by
  rfl

/-- Exact affine block-triangular transport map `T_X(x, y) = √(1/2) * x + (1/2) * y` pushing
`N(0, 1)` forward to the Gaussian posterior `X | Y = y ∼ N(y/2, 1/2)`. -/
noncomputable def linearGaussianTransport (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (1 / 2) * p.1 + (1 / 2) * p.2

/-- Unfolding identity for `linearGaussianTransport`. -/
theorem linearGaussianTransport_def :
    linearGaussianTransport = fun p : ℝ × ℝ ↦ Real.sqrt (1 / 2) * p.1 + (1 / 2) * p.2 := by
  rfl

/-- Evaluation formula for `linearGaussianTransport`. -/
@[simp]
theorem linearGaussianTransport_apply (p : ℝ × ℝ) :
    linearGaussianTransport p = Real.sqrt (1 / 2) * p.1 + (1 / 2) * p.2 := by
  rfl

/-- The linear Gaussian joint distribution is a probability measure. -/
instance isProbabilityMeasure_linearGaussianJoint : IsProbabilityMeasure linearGaussianJoint := by
  rw [linearGaussianJoint_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.prodMk (measurable_fst.add measurable_snd)).aemeasurable).mpr inferInstance

/-- Measurability of `linearGaussianTransport`. -/
theorem measurable_linearGaussianTransport : Measurable linearGaussianTransport := by
  rw [linearGaussianTransport_def]
  exact (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)

/-- The observation marginal of `linearGaussianJoint` is `N(0, 2)`. -/
theorem snd_linearGaussianJoint : linearGaussianJoint.snd = gaussianReal 0 2 := by
  have hfwd : Measurable (fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2)) :=
    measurable_fst.prodMk (measurable_fst.add measurable_snd)
  rw [linearGaussianJoint_def, Measure.snd, Measure.map_map measurable_snd hfwd]
  have hcomp :
      Prod.snd ∘ (fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2)) = fun p : ℝ × ℝ ↦ p.1 + p.2 := rfl
  rw [hcomp]
  have hconv := gaussianReal_conv_gaussianReal (m₁ := (0 : ℝ)) (m₂ := 0) (v₁ := 1) (v₂ := 1)
  have h11 : (1 : ℝ≥0) + 1 = 2 := by norm_num
  simpa [Measure.conv, h11] using hconv

/-- For each observation `y`, the slice map `x ↦ linearGaussianTransport (x, y)` pushes
`N(0, 1)` forward to the Gaussian posterior `N(y / 2, 1 / 2)`. -/
theorem map_linearGaussianTransport_slice (y : ℝ) :
    (gaussianReal 0 1).map (fun x ↦ linearGaussianTransport (x, y)) =
      gaussianReal (y / 2) (1 / 2) := by
  have hcomp :
      (fun x : ℝ ↦ linearGaussianTransport (x, y)) =
        (fun z : ℝ ↦ z + (1 / 2) * y) ∘ (fun x : ℝ ↦ Real.sqrt (1 / 2) * x) := by
    ext x
    simp [linearGaussianTransport_apply]
  have hadd : Measurable (fun z : ℝ ↦ z + (1 / 2) * y) := measurable_id.add_const _
  have hmul : Measurable (fun x : ℝ ↦ Real.sqrt (1 / 2) * x) := measurable_const.mul measurable_id
  rw [hcomp, ← Measure.map_map hadd hmul, gaussianReal_map_const_mul, gaussianReal_map_add_const]
  congr 1
  · ring
  · ext
    simp

private theorem gaussianPDFReal_bayes_identity (x y : ℝ) :
    gaussianPDFReal 0 1 x * gaussianPDFReal x 1 y =
      gaussianPDFReal (y / 2) (1 / 2) x * gaussianPDFReal 0 2 y := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, NNReal.coe_ofNat, NNReal.coe_div,
    sub_zero, mul_one]
  have hsqrt :
      Real.sqrt (2 * Real.pi * (1 / 2)) * Real.sqrt (2 * Real.pi * 2) =
        Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  have hnorm :
      (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ =
        (Real.sqrt (2 * Real.pi * (1 / 2)))⁻¹ * (Real.sqrt (2 * Real.pi * 2))⁻¹ := by
    rw [← mul_inv, ← mul_inv, hsqrt]
  have hexp :
      -(x ^ 2) / 2 + -(y - x) ^ 2 / 2 =
        -(x - y / 2) ^ 2 / (2 * (1 / 2)) + -(y ^ 2) / (2 * 2) := by
    ring
  calc
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y - x) ^ 2 / 2))
      = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
          (Real.exp (-(x ^ 2) / 2) * Real.exp (-(y - x) ^ 2 / 2)) := by ring
    _ = ((Real.sqrt (2 * Real.pi * (1 / 2)))⁻¹ * (Real.sqrt (2 * Real.pi * 2))⁻¹) *
          Real.exp (-(x ^ 2) / 2 + -(y - x) ^ 2 / 2) := by
            rw [hnorm, ← Real.exp_add]
    _ = ((Real.sqrt (2 * Real.pi * (1 / 2)))⁻¹ * (Real.sqrt (2 * Real.pi * 2))⁻¹) *
          (Real.exp (-(x - y / 2) ^ 2 / (2 * (1 / 2))) * Real.exp (-(y ^ 2) / (2 * 2))) := by
            rw [hexp, Real.exp_add]
    _ = (Real.sqrt (2 * Real.pi * (1 / 2)))⁻¹ *
          Real.exp (-(x - y / 2) ^ 2 / (2 * (1 / 2))) *
        ((Real.sqrt (2 * Real.pi * 2))⁻¹ * Real.exp (-(y ^ 2) / (2 * 2))) := by ring

private theorem gaussianPDF_bayes_identity (x y : ℝ) :
    gaussianPDF 0 1 x * gaussianPDF x 1 y =
      gaussianPDF (y / 2) (1 / 2) x * gaussianPDF 0 2 y := by
  simp only [gaussianPDF_def, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    gaussianPDFReal_bayes_identity]

private theorem measurable_joint_gaussianPDF :
    Measurable (fun p : ℝ × ℝ ↦ gaussianPDF (p.2 / 2) (1 / 2) p.1 * gaussianPDF 0 2 p.2) := by
  have h1 : Measurable (fun p : ℝ × ℝ ↦ gaussianPDF (p.2 / 2) (1 / 2) p.1) := by
    have h1r : Measurable (fun p : ℝ × ℝ ↦ gaussianPDFReal (p.2 / 2) (1 / 2) p.1) := by
      simp only [gaussianPDFReal_def]
      exact measurable_const.mul
        (Real.measurable_exp.comp
          ((((measurable_fst.sub (measurable_snd.div_const 2)).pow_const 2).neg).div_const _))
    simpa [gaussianPDF_def] using h1r.ennreal_ofReal
  have h2 : Measurable (fun p : ℝ × ℝ ↦ gaussianPDF 0 2 p.2) :=
    (measurable_gaussianPDF 0 2).comp measurable_snd
  exact h1.mul h2

/-- The affine block-triangular map pushes `N(0, 1) ⊗ N(0, 2)` forward exactly to
`linearGaussianJoint`. -/
theorem map_blockTriangularMap_linearGaussianTransport :
    ((gaussianReal 0 1).prod linearGaussianJoint.snd).map
      (blockTriangularMap linearGaussianTransport) = linearGaussianJoint := by
  have hfwd : Measurable (fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2)) :=
    measurable_fst.prodMk (measurable_fst.add measurable_snd)
  have hhalf_ne : ((1 / 2 : ℝ≥0)) ≠ 0 := by norm_num
  have htwo_ne : (2 : ℝ≥0) ≠ 0 := by norm_num
  have hone_ne : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have hpFlow_meas : Measurable (fun p : ℝ × ℝ ↦ gaussianPDFReal (p.2 / 2) (1 / 2) p.1) := by
    simp only [gaussianPDFReal_def]
    exact measurable_const.mul
      (Real.measurable_exp.comp
        ((((measurable_fst.sub (measurable_snd.div_const 2)).pow_const 2).neg).div_const _))
  have hlhs_eq :
      ((gaussianReal 0 1).prod linearGaussianJoint.snd).map
          (blockTriangularMap linearGaussianTransport) =
        ((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity
          (fun p ↦ ENNReal.ofReal
            (gaussianPDFReal (p.2 / 2) (1 / 2) p.1 * gaussianPDFReal 0 2 p.2)) :=
    map_blockTriangularMap_withDensity_mul volume volume (gaussianReal 0 1)
      linearGaussianJoint.snd measurable_linearGaussianTransport
      (pFlow := fun y x ↦ gaussianPDFReal (y / 2) (1 / 2) x)
      (pY := gaussianPDFReal 0 2)
      hpFlow_meas
      (measurable_gaussianPDFReal 0 2) (fun y ↦ gaussianPDFReal_nonneg 0 2 y)
      (by rw [snd_linearGaussianJoint, gaussianReal_of_var_ne_zero 0 htwo_ne]; rfl)
      (Filter.Eventually.of_forall fun y ↦ by
        rw [map_linearGaussianTransport_slice, gaussianReal_of_var_ne_zero (y / 2) hhalf_ne]; rfl)
  have hrhs : ∀ s : Set (ℝ × ℝ), MeasurableSet s →
      linearGaussianJoint s =
        ∫⁻ x, ∫⁻ y,
          s.indicator
            (fun q ↦ gaussianPDF (q.2 / 2) (1 / 2) q.1 * gaussianPDF 0 2 q.2) (x, y)
          ∂volume ∂volume := fun s hs ↦ by
    rw [linearGaussianJoint_def, Measure.map_apply hfwd hs, Measure.prod_apply (hfwd hs),
      gaussianReal_of_var_ne_zero 0 hone_ne,
      lintegral_withDensity_eq_lintegral_mul_non_measurable volume (measurable_gaussianPDF 0 1)
        (Filter.Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)]
    refine lintegral_congr fun x ↦ ?_
    have hslice_e : MeasurableSet (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2)) ⁻¹' s)) :=
      measurable_prodMk_left (hfwd hs)
    rw [Pi.mul_apply, withDensity_apply _ hslice_e, ← lintegral_indicator hslice_e,
      ← lintegral_const_mul _ ((measurable_gaussianPDF 0 1).indicator hslice_e)]
    have hstep :
        ∫⁻ e, gaussianPDF 0 1 x *
            (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2)) ⁻¹' s)).indicator
              (gaussianPDF 0 1) e ∂volume =
          ∫⁻ y, gaussianPDF 0 1 x *
            s.indicator (fun q ↦ gaussianPDF 0 1 (q.2 - q.1)) (x, y) ∂volume := by
      have hsub := lintegral_add_left_eq_self
        (μ := (volume : Measure ℝ))
        (fun y ↦ gaussianPDF 0 1 x *
          s.indicator (fun q ↦ gaussianPDF 0 1 (q.2 - q.1)) (x, y)) x
      rw [← hsub]
      refine lintegral_congr fun e ↦ ?_
      by_cases hxe : (x, x + e) ∈ s
      · simp [hxe]
      · simp [hxe]
    rw [hstep]
    refine lintegral_congr fun y ↦ ?_
    by_cases hxy : (x, y) ∈ s
    · have hpdf : gaussianPDF 0 1 (y - x) = gaussianPDF x 1 y := by
        simp only [gaussianPDF_def, gaussianPDFReal_sub, zero_add]
      simp [hxy, hpdf, gaussianPDF_bayes_identity]
    · simp [hxy]
  rw [hlhs_eq]
  ext s hs
  have hdens_eq :
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal
          (gaussianPDFReal (p.2 / 2) (1 / 2) p.1 * gaussianPDFReal 0 2 p.2)) =
        fun q : ℝ × ℝ ↦ gaussianPDF (q.2 / 2) (1 / 2) q.1 * gaussianPDF 0 2 q.2 := by
    ext q
    simp [gaussianPDF_def, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  rw [hdens_eq, withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_prod _ (measurable_joint_gaussianPDF.indicator hs).aemeasurable, hrhs s hs]

/-- Intended-domain non-vacuity witness applying `triangular_transport_disintegration_banach` and
`klDiv_map_blockTriangularMap_snd` to the correlated linear Gaussian inverse problem on `ℝ × ℝ`. -/
theorem linearGaussian_witness_condKernel_and_klDiv :
    (∀ᵐ y ∂linearGaussianJoint.snd,
      (gaussianReal 0 1).map (fun x ↦ linearGaussianTransport (x, y)) =
        (linearGaussianJoint.map Prod.swap).condKernel y) ∧
    klDiv linearGaussianJoint
      (((gaussianReal 0 1).prod linearGaussianJoint.snd).map
        (blockTriangularMap linearGaussianTransport)) = 0 := by
  have hpush := map_blockTriangularMap_linearGaussianTransport
  refine ⟨(triangular_transport_disintegration_banach (gaussianReal 0 1) linearGaussianJoint.snd
    linearGaussianJoint measurable_linearGaussianTransport hpush).2, ?_⟩
  rw [hpush, klDiv_self]

end

end Papers.arxiv_2610_02377
