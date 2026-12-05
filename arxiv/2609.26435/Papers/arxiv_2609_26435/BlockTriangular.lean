module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Geissler, Shreya Jha, Ricardo
   Baptista, Benjamin Peherstorfer, "One-Step Generative Surrogate Models via Block-Triangular
   Joint Drifting", arXiv:2609.26435 (v1), https://arxiv.org/abs/2609.26435v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26435.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Coupling

import TauCeti.MeasureTheory.OptimalTransport.Disintegration

/-!
# Block-Triangular Joint Laws and Conditional Recovery

Marginal identities, coupling characterizations, block-triangular first-marginal invariance, and
disintegration-based conditional generator recovery for `arXiv:2609.26435v1`.

Following Section 3.1–3.2 of `arXiv:2609.26435v1`, lifting the one-step conditional sampling task
`g(x, ·, t)♯ π = pₜ(· | x)` to the joint model distribution
`q(t) = f(·, ·, t)♯ (μₜ × π)` with the block-triangular
parametrization `f(x, z, t) = (x, g(x, z, t))` preserves the first
marginal `μₜ` identically and characterizes matching the joint target law `pₜ = μₜ ⊗ₘ pₜ` via
`IsConditionalGenerator π (p t) μₜ g t` (citing Baptista et al. 2024, Theorem 2.4).

## Main declarations

- `Papers.arxiv_2609_26435.ofLp_jointTargetLaw`,
  `Papers.arxiv_2609_26435.fst_jointTargetLaw`,
  `Papers.arxiv_2609_26435.snd_jointTargetLaw`,
  `Papers.arxiv_2609_26435.isCoupling_ofLp_jointTargetLaw`: canonical marginal and coupling
  identities for `jointTargetLaw`.
- `Papers.arxiv_2609_26435.isProbabilityMeasure_modelJointLaw`,
  `Papers.arxiv_2609_26435.ofLp_modelJointLaw_blockTriangular`,
  `Papers.arxiv_2609_26435.fst_modelJointLaw_blockTriangular`,
  `Papers.arxiv_2609_26435.snd_modelJointLaw_blockTriangular`,
  `Papers.arxiv_2609_26435.isCoupling_ofLp_modelJointLaw_blockTriangular`: marginal,
  first-marginal invariance, and coupling properties of the block-triangular model joint law.
- `Papers.arxiv_2609_26435.condGenKernel`,
  `Papers.arxiv_2609_26435.ofLp_modelJointLaw_blockTriangular_eq_compProd`,
  `Papers.arxiv_2609_26435.modelJointLaw_eq_compProd_iff`,
  `Papers.arxiv_2609_26435.modelJointLaw_eq_jointTargetLaw_iff`,
  `Papers.arxiv_2609_26435.conditionalRecovery_of_jointLaw_eq`: conditional sampling kernel
  and equivalence between joint-law matching and one-step conditional recovery.
- `Papers.arxiv_2609_26435.rwTransitionKernel`,
  `Papers.arxiv_2609_26435.rwNoiseMeasure`,
  `Papers.arxiv_2609_26435.rwGenerator`,
  `Papers.arxiv_2609_26435.exists_nontrivial_conditionalRecovery`: explicit non-vacuity witness
  via a two-point random walk kernel on `State 1`.

## Source correspondence

- `maintext.tex` (`arXiv:2609.26435v1`):
  - Section 2.1–2.2: `fst_jointTargetLaw`, `snd_jointTargetLaw`,
    `isCoupling_ofLp_jointTargetLaw`, `snd_modelJointLaw_eq_comp_of_isConditionalGenerator`.
  - Section 3.1: `isProbabilityMeasure_modelJointLaw`,
    `lintegral_modelJointLaw`, `integral_modelJointLaw`.
  - Section 3.2: `fst_modelJointLaw_blockTriangular`,
    `condGenKernel`, `ofLp_modelJointLaw_blockTriangular_eq_compProd`,
    `modelJointLaw_eq_compProd_iff`, `modelJointLaw_eq_jointTargetLaw_iff`,
    `conditionalRecovery_of_jointLaw_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2609_26435

/-! ### Joint target laws, marginals, and couplings -/

private lemma measurable_toLp_joint (n : ℕ) :
    Measurable (WithLp.toLp 2 : State n × State n → Joint n) :=
  @WithLp.measurable_toLp 2 (State n × State n) _

private lemma measurable_ofLp_joint (n : ℕ) :
    Measurable (WithLp.ofLp : Joint n → State n × State n) :=
  @WithLp.measurable_ofLp 2 (State n × State n) _

private lemma firstBlockProj_comp_toLp (n : ℕ) :
    firstBlockProj n ∘ (WithLp.toLp 2 : State n × State n → Joint n) = Prod.fst :=
  funext fun ⟨x, y⟩ ↦ firstBlockProj_toLp n x y

private lemma secondBlockProj_comp_toLp (n : ℕ) :
    secondBlockProj n ∘ (WithLp.toLp 2 : State n × State n → Joint n) = Prod.snd :=
  funext fun ⟨x, y⟩ ↦ secondBlockProj_toLp n x y

private lemma aemeasurable_blockTriangularMap {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    {μ : Measure (State n)} {π : Measure Z} {g : State n → Z → ℕ → State n} {t : ℕ}
    (hg : AEMeasurable (fun q : State n × Z ↦ g q.1 q.2 t) (μ.prod π)) :
    AEMeasurable (fun q : State n × Z ↦ blockTriangularMap g q.1 q.2 t) (μ.prod π) := by
  have hfun : (fun q : State n × Z ↦ blockTriangularMap g q.1 q.2 t) =
      (WithLp.toLp 2 : State n × State n → Joint n) ∘ fun q ↦ (q.1, g q.1 q.2 t) :=
    funext fun q ↦ blockTriangularMap_def g q.1 q.2 t
  rw [hfun]
  exact (measurable_toLp_joint n).comp_aemeasurable (measurable_fst.aemeasurable.prodMk hg)

private lemma measurable_blockTriangularMap {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    {g : State n → Z → ℕ → State n} {t : ℕ}
    (hg : Measurable (fun q : State n × Z ↦ g q.1 q.2 t)) :
    Measurable (fun q : State n × Z ↦ blockTriangularMap g q.1 q.2 t) := by
  have hfun : (fun q : State n × Z ↦ blockTriangularMap g q.1 q.2 t) =
      (WithLp.toLp 2 : State n × State n → Joint n) ∘ fun q ↦ (q.1, g q.1 q.2 t) :=
    funext fun q ↦ blockTriangularMap_def g q.1 q.2 t
  rw [hfun]
  exact (measurable_toLp_joint n).comp (measurable_fst.prodMk hg)

/-- Pushing `jointTargetLaw μ₀ p t` down to `State n × State n` along `WithLp.ofLp` recovers the
composition-product `marginalLaw μ₀ p t ⊗ₘ p t`. -/
theorem ofLp_jointTargetLaw {n : ℕ} (μ₀ : Measure (State n))
    (p : ℕ → Kernel (State n) (State n)) (t : ℕ) :
    (jointTargetLaw μ₀ p t).map WithLp.ofLp = marginalLaw μ₀ p t ⊗ₘ p t := by
  rw [jointTargetLaw_def]
  exact (MeasurableEquiv.toLp 2 (State n × State n)).map_symm_map

/-- The first marginal of `jointTargetLaw μ₀ p t` is `marginalLaw μ₀ p t`. -/
theorem fst_jointTargetLaw {n : ℕ} (μ₀ : Measure (State n))
    (p : ℕ → Kernel (State n) (State n)) (t : ℕ)
    [SFinite (marginalLaw μ₀ p t)] [IsMarkovKernel (p t)] :
    (jointTargetLaw μ₀ p t).map (firstBlockProj n) = marginalLaw μ₀ p t := by
  rw [jointTargetLaw_def, Measure.map_map (measurable_firstBlockProj n) (measurable_toLp_joint n),
    firstBlockProj_comp_toLp n]
  exact Measure.fst_compProd (marginalLaw μ₀ p t) (p t)

/-- The second marginal of `jointTargetLaw μ₀ p t` is `marginalLaw μ₀ p (t + 1)`. -/
theorem snd_jointTargetLaw {n : ℕ} (μ₀ : Measure (State n))
    (p : ℕ → Kernel (State n) (State n)) (t : ℕ)
    [SFinite (marginalLaw μ₀ p t)] [IsSFiniteKernel (p t)] :
    (jointTargetLaw μ₀ p t).map (secondBlockProj n) = marginalLaw μ₀ p (t + 1) := by
  rw [jointTargetLaw_def, Measure.map_map (measurable_secondBlockProj n) (measurable_toLp_joint n),
    secondBlockProj_comp_toLp n, marginalLaw_succ]
  exact Measure.snd_compProd (marginalLaw μ₀ p t) (p t)

/-- Under `WithLp.ofLp`, `jointTargetLaw μ₀ p t` is a coupling of consecutive time marginals
`marginalLaw μ₀ p t` and `marginalLaw μ₀ p (t + 1)`. -/
theorem isCoupling_ofLp_jointTargetLaw {n : ℕ} (μ₀ : Measure (State n))
    (p : ℕ → Kernel (State n) (State n)) (t : ℕ)
    [SFinite (marginalLaw μ₀ p t)] [IsMarkovKernel (p t)] :
    TauCeti.IsCoupling ((jointTargetLaw μ₀ p t).map WithLp.ofLp)
      (marginalLaw μ₀ p t) (marginalLaw μ₀ p (t + 1)) := by
  rw [ofLp_jointTargetLaw, marginalLaw_succ]
  exact TauCeti.isCoupling_compProd (marginalLaw μ₀ p t) (p t)

/-- Lebesgue integration against `jointTargetLaw μ₀ p t`. -/
theorem lintegral_jointTargetLaw {n : ℕ} (μ₀ : Measure (State n))
    (p : ℕ → Kernel (State n) (State n)) (t : ℕ) [SFinite (marginalLaw μ₀ p t)]
    [IsSFiniteKernel (p t)] {φ : Joint n → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ y, φ y ∂jointTargetLaw μ₀ p t =
      ∫⁻ x, ∫⁻ y, φ (WithLp.toLp 2 (x, y)) ∂p t x ∂marginalLaw μ₀ p t := by
  rw [jointTargetLaw_def, lintegral_map hφ (measurable_toLp_joint n)]
  exact Measure.lintegral_compProd (hφ.comp (measurable_toLp_joint n))

/-- Bochner integration against `jointTargetLaw μ₀ p t` reduces to integration against the
underlying composition-product on `State n × State n`. -/
theorem integral_jointTargetLaw {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ₀ : Measure (State n)) (p : ℕ → Kernel (State n) (State n)) (t : ℕ)
    {φ : Joint n → E} (hφ : AEStronglyMeasurable φ (jointTargetLaw μ₀ p t)) :
    ∫ y, φ y ∂jointTargetLaw μ₀ p t =
      ∫ z, φ (WithLp.toLp 2 z) ∂(marginalLaw μ₀ p t ⊗ₘ p t) := by
  rw [jointTargetLaw_def] at hφ ⊢
  exact integral_map (measurable_toLp_joint n).aemeasurable hφ

/-- Integrability against `jointTargetLaw μ₀ p t` via the underlying composition-product. -/
theorem integrable_jointTargetLaw_iff {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (μ₀ : Measure (State n)) (p : ℕ → Kernel (State n) (State n)) (t : ℕ) {φ : Joint n → E} :
    Integrable φ (jointTargetLaw μ₀ p t) ↔
      Integrable (fun z ↦ φ (WithLp.toLp 2 z)) (marginalLaw μ₀ p t ⊗ₘ p t) := by
  rw [jointTargetLaw_def]
  exact integrable_map_equiv (MeasurableEquiv.toLp 2 (State n × State n)) φ

/-! ### Block-triangular model joint laws and first-marginal invariance -/

/-- `modelJointLaw μ π f t` is a probability measure whenever `μ` and `π` are probability measures
and `(x, z) ↦ f x z t` is `μ.prod π`-almost everywhere measurable. -/
theorem isProbabilityMeasure_modelJointLaw {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ : Measure (State n)) [IsProbabilityMeasure μ] (π : Measure Z) [IsProbabilityMeasure π]
    (f : State n → Z → ℕ → Joint n) (t : ℕ)
    (hf : AEMeasurable (fun q : State n × Z ↦ f q.1 q.2 t) (μ.prod π)) :
    IsProbabilityMeasure (modelJointLaw μ π f t) := by
  rw [modelJointLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff hf).2 inferInstance

/-- Pushing the block-triangular model joint law down along `WithLp.ofLp` yields the pushforward
of `μ.prod π` along `(x, z) ↦ (x, g x z t)`. -/
theorem ofLp_modelJointLaw_blockTriangular {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ : Measure (State n)) (π : Measure Z) (g : State n → Z → ℕ → State n) (t : ℕ)
    (hg : AEMeasurable (fun q : State n × Z ↦ g q.1 q.2 t) (μ.prod π)) :
    (modelJointLaw μ π (blockTriangularMap g) t).map WithLp.ofLp =
      (μ.prod π).map fun q ↦ (q.1, g q.1 q.2 t) := by
  rw [modelJointLaw_def, (measurable_ofLp_joint n).aemeasurable.map_map_of_aemeasurable
    (aemeasurable_blockTriangularMap hg)]
  congr 1
  ext1 q
  exact ofLp_blockTriangularMap g q.1 q.2 t

/-- **First-marginal invariance**: for every block-triangular generator
`g`, the first marginal of `modelJointLaw μ π (blockTriangularMap g) t` equals `μ`. -/
theorem fst_modelJointLaw_blockTriangular {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ : Measure (State n)) (π : Measure Z) [IsProbabilityMeasure π]
    (g : State n → Z → ℕ → State n) (t : ℕ)
    (hg : AEMeasurable (fun q : State n × Z ↦ g q.1 q.2 t) (μ.prod π)) :
    (modelJointLaw μ π (blockTriangularMap g) t).map (firstBlockProj n) = μ := by
  rw [modelJointLaw_def, (measurable_firstBlockProj n).aemeasurable.map_map_of_aemeasurable
    (aemeasurable_blockTriangularMap hg)]
  have hcomp : firstBlockProj n ∘ (fun q : State n × Z ↦ blockTriangularMap g q.1 q.2 t) =
      Prod.fst :=
    funext fun q ↦ firstBlockProj_blockTriangularMap g q.1 q.2 t
  rw [hcomp]
  exact Measure.fst_prod

/-- The second marginal of `modelJointLaw μ π (blockTriangularMap g) t` is the pushforward of
`μ.prod π` along `(x, z) ↦ g x z t`. -/
theorem snd_modelJointLaw_blockTriangular {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ : Measure (State n)) (π : Measure Z) (g : State n → Z → ℕ → State n) (t : ℕ)
    (hg : AEMeasurable (fun q : State n × Z ↦ g q.1 q.2 t) (μ.prod π)) :
    (modelJointLaw μ π (blockTriangularMap g) t).map (secondBlockProj n) =
      (μ.prod π).map fun q ↦ g q.1 q.2 t := by
  rw [modelJointLaw_def, (measurable_secondBlockProj n).aemeasurable.map_map_of_aemeasurable
    (aemeasurable_blockTriangularMap hg)]
  congr 1
  ext1 q
  exact secondBlockProj_blockTriangularMap g q.1 q.2 t

/-- Under `WithLp.ofLp`, the block-triangular model joint law is a coupling of `μ` and its second
marginal `(modelJointLaw μ π (blockTriangularMap g) t).map (secondBlockProj n)`. -/
theorem isCoupling_ofLp_modelJointLaw_blockTriangular {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ : Measure (State n)) (π : Measure Z) [IsProbabilityMeasure π]
    (g : State n → Z → ℕ → State n) (t : ℕ)
    (hg : AEMeasurable (fun q : State n × Z ↦ g q.1 q.2 t) (μ.prod π)) :
    TauCeti.IsCoupling ((modelJointLaw μ π (blockTriangularMap g) t).map WithLp.ofLp) μ
      ((modelJointLaw μ π (blockTriangularMap g) t).map (secondBlockProj n)) := by
  rw [ofLp_modelJointLaw_blockTriangular μ π g t hg,
    snd_modelJointLaw_blockTriangular μ π g t hg]
  refine TauCeti.isCoupling_map_prodMk_of_aemeasurable measurable_fst.aemeasurable hg ?_ rfl
  exact Measure.fst_prod

/-- Lebesgue integration against `modelJointLaw μ π f t`. -/
theorem lintegral_modelJointLaw {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ : Measure (State n)) (π : Measure Z) (f : State n → Z → ℕ → Joint n) (t : ℕ)
    (hf : AEMeasurable (fun q : State n × Z ↦ f q.1 q.2 t) (μ.prod π))
    {φ : Joint n → ℝ≥0∞} (hφ : AEMeasurable φ (modelJointLaw μ π f t)) :
    ∫⁻ y, φ y ∂modelJointLaw μ π f t = ∫⁻ q, φ (f q.1 q.2 t) ∂(μ.prod π) := by
  rw [modelJointLaw_def] at hφ ⊢
  exact lintegral_map' hφ hf

/-- Bochner integration against `modelJointLaw μ π f t`. -/
theorem integral_modelJointLaw {Z : Type*} [MeasurableSpace Z] {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure (State n)) (π : Measure Z)
    (f : State n → Z → ℕ → Joint n) (t : ℕ)
    (hf : AEMeasurable (fun q : State n × Z ↦ f q.1 q.2 t) (μ.prod π))
    {φ : Joint n → E} (hφ : AEStronglyMeasurable φ (modelJointLaw μ π f t)) :
    ∫ y, φ y ∂modelJointLaw μ π f t = ∫ q, φ (f q.1 q.2 t) ∂(μ.prod π) := by
  rw [modelJointLaw_def] at hφ ⊢
  exact integral_map hf hφ

/-- Iterated Lebesgue integral against the block-triangular model joint law. -/
theorem lintegral_modelJointLaw_blockTriangular {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ : Measure (State n)) (π : Measure Z) [SFinite π]
    (g : State n → Z → ℕ → State n) (t : ℕ)
    (hg : Measurable (fun q : State n × Z ↦ g q.1 q.2 t))
    {φ : Joint n → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ y, φ y ∂modelJointLaw μ π (blockTriangularMap g) t =
      ∫⁻ x, ∫⁻ z, φ (blockTriangularMap g x z t) ∂π ∂μ := by
  have hmap := measurable_blockTriangularMap hg
  rw [lintegral_modelJointLaw μ π (blockTriangularMap g) t hmap.aemeasurable hφ.aemeasurable]
  exact MeasureTheory.lintegral_prod _ (hφ.comp hmap).aemeasurable

/-! ### Conditional generator kernel and disintegration recovery -/

/-- Conditional sampling kernel `x ↦ g(x, ·, t)♯ π` induced by a measurable generator
`g : State n → Z → ℕ → State n` and reference measure `π` on `Z`. -/
def condGenKernel {Z : Type*} [MeasurableSpace Z] {n : ℕ} (π : Measure Z) [SFinite π]
    (g : State n → Z → ℕ → State n) (t : ℕ)
    (hg : Measurable (fun q : State n × Z ↦ g q.1 q.2 t)) :
    Kernel (State n) (State n) where
  toFun x := π.map (fun z ↦ g x z t)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hpre : ∀ x : State n,
        (π.map (fun z ↦ g x z t)) s =
          π (Prod.mk x ⁻¹' ((fun q : State n × Z ↦ g q.1 q.2 t) ⁻¹' s)) := fun x ↦
      Measure.map_apply (hg.comp measurable_prodMk_left) hs
    simp_rw [hpre]
    exact measurable_measure_prodMk_left (hg hs)

/-- Definitional characterization of `condGenKernel`. -/
theorem condGenKernel_def {Z : Type*} [MeasurableSpace Z] {n : ℕ} (π : Measure Z) [SFinite π]
    (g : State n → Z → ℕ → State n) (t : ℕ)
    (hg : Measurable (fun q : State n × Z ↦ g q.1 q.2 t)) :
    ⇑(condGenKernel π g t hg) = fun x ↦ π.map (fun z ↦ g x z t) := (rfl)

/-- Evaluation of `condGenKernel π g t hg` at a conditioning state `x`. -/
@[simp]
theorem condGenKernel_apply {Z : Type*} [MeasurableSpace Z] {n : ℕ} (π : Measure Z) [SFinite π]
    (g : State n → Z → ℕ → State n) (t : ℕ)
    (hg : Measurable (fun q : State n × Z ↦ g q.1 q.2 t)) (x : State n) :
    condGenKernel π g t hg x = π.map (fun z ↦ g x z t) := (rfl)

/-- When `π` is a finite measure, `condGenKernel π g t hg` is a finite kernel. -/
instance instIsFiniteKernelCondGenKernel {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (π : Measure Z) [IsFiniteMeasure π] (g : State n → Z → ℕ → State n) (t : ℕ)
    (hg : Measurable (fun q : State n × Z ↦ g q.1 q.2 t)) :
    IsFiniteKernel (condGenKernel π g t hg) := by
  refine ⟨⟨π univ, measure_lt_top π univ, fun x ↦ ?_⟩⟩
  have hmeas : Measurable (fun z : Z ↦ g x z t) := hg.comp measurable_prodMk_left
  rw [condGenKernel_apply, Measure.map_apply hmeas MeasurableSet.univ, preimage_univ]

/-- When `π` is `s`-finite, `condGenKernel π g t hg` is an `s`-finite kernel. -/
instance instIsSFiniteKernelCondGenKernel {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (π : Measure Z) [SFinite π] (g : State n → Z → ℕ → State n) (t : ℕ)
    (hg : Measurable (fun q : State n × Z ↦ g q.1 q.2 t)) :
    IsSFiniteKernel (condGenKernel π g t hg) := by
  refine ⟨⟨fun k ↦ condGenKernel (sfiniteSeq π k) g t hg, fun _ ↦ inferInstance, ?_⟩⟩
  ext x s hs
  have hmeas : Measurable (fun z : Z ↦ g x z t) := hg.comp measurable_prodMk_left
  have hsum : π ((fun z ↦ g x z t) ⁻¹' s) =
      (Measure.sum (sfiniteSeq π)) ((fun z ↦ g x z t) ⁻¹' s) := by
    rw [sum_sfiniteSeq π]
  rw [Kernel.sum_apply' _ _ hs, condGenKernel_apply, Measure.map_apply hmeas hs, hsum,
    Measure.sum_apply _ (hmeas hs)]
  refine tsum_congr fun k ↦ ?_
  rw [condGenKernel_apply, Measure.map_apply hmeas hs]

/-- When `π` is a probability measure, `condGenKernel π g t hg` is a Markov kernel. -/
instance instIsMarkovKernelCondGenKernel {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (π : Measure Z) [IsProbabilityMeasure π] (g : State n → Z → ℕ → State n) (t : ℕ)
    (hg : Measurable (fun q : State n × Z ↦ g q.1 q.2 t)) :
    IsMarkovKernel (condGenKernel π g t hg) :=
  ⟨fun _ ↦ by
    rw [condGenKernel_apply]
    exact (Measure.isProbabilityMeasure_map_iff
      (hg.comp measurable_prodMk_left).aemeasurable).2 inferInstance⟩

/-- `IsConditionalGenerator π κ μ g t` holds if and only if `condGenKernel π g t hg` agrees
`μ`-almost everywhere with `κ`. -/
theorem isConditionalGenerator_iff_ae_eq_condGenKernel {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (π : Measure Z) [SFinite π] (κ : Kernel (State n) (State n)) (μ : Measure (State n))
    (g : State n → Z → ℕ → State n) (t : ℕ)
    (hg : Measurable (fun q : State n × Z ↦ g q.1 q.2 t)) :
    IsConditionalGenerator π κ μ g t ↔ condGenKernel π g t hg =ᵐ[μ] κ := by
  simp only [isConditionalGenerator_iff, Filter.EventuallyEq, condGenKernel_apply]

/-- Disintegration representation of the block-triangular model joint law under `WithLp.ofLp`:
`(modelJointLaw μ π (blockTriangularMap g) t).map WithLp.ofLp = μ ⊗ₘ condGenKernel π g t hg`. -/
theorem ofLp_modelJointLaw_blockTriangular_eq_compProd {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ : Measure (State n)) [SFinite μ] (π : Measure Z) [SFinite π]
    (g : State n → Z → ℕ → State n) (t : ℕ)
    (hg : Measurable (fun q : State n × Z ↦ g q.1 q.2 t)) :
    (modelJointLaw μ π (blockTriangularMap g) t).map WithLp.ofLp =
      μ ⊗ₘ condGenKernel π g t hg := by
  rw [ofLp_modelJointLaw_blockTriangular μ π g t hg.aemeasurable]
  ext s hs
  rw [Measure.map_apply (measurable_fst.prodMk hg) hs, Measure.prod_apply
    ((measurable_fst.prodMk hg) hs), Measure.compProd_apply hs]
  refine lintegral_congr fun x ↦ ?_
  have hmeas : Measurable (fun z : Z ↦ g x z t) := hg.comp measurable_prodMk_left
  rw [condGenKernel_apply, Measure.map_apply hmeas (measurable_prodMk_left hs)]
  rfl

/-- Composition-product representation of `modelJointLaw μ π (blockTriangularMap g) t` in
`Joint n`. -/
theorem modelJointLaw_blockTriangular_eq_compProd_map {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ : Measure (State n)) [SFinite μ] (π : Measure Z) [SFinite π]
    (g : State n → Z → ℕ → State n) (t : ℕ)
    (hg : Measurable (fun q : State n × Z ↦ g q.1 q.2 t)) :
    modelJointLaw μ π (blockTriangularMap g) t =
      (μ ⊗ₘ condGenKernel π g t hg).map (WithLp.toLp 2) := by
  let e := MeasurableEquiv.toLp 2 (State n × State n)
  apply e.symm.map_measurableEquiv_injective
  rw [← MeasurableEquiv.coe_toLp 2 (State n × State n), e.map_symm_map,
    MeasurableEquiv.coe_toLp_symm]
  exact ofLp_modelJointLaw_blockTriangular_eq_compProd μ π g t hg

/-- A block-triangular conditional generator recovers the target second marginal `κ ∘ₘ μ`. -/
theorem snd_modelJointLaw_eq_comp_of_isConditionalGenerator {Z : Type*} [MeasurableSpace Z]
    {n : ℕ} (μ : Measure (State n)) [SFinite μ] (π : Measure Z) [SFinite π]
    (κ : Kernel (State n) (State n))
    (g : State n → Z → ℕ → State n) (t : ℕ)
    (hg : Measurable (fun q : State n × Z ↦ g q.1 q.2 t))
    (hgen : IsConditionalGenerator π κ μ g t) :
    (modelJointLaw μ π (blockTriangularMap g) t).map (secondBlockProj n) = κ ∘ₘ μ := by
  have hcomp : (secondBlockProj n : Joint n → State n) = Prod.snd ∘ WithLp.ofLp :=
    funext fun z ↦ secondBlockProj_apply n z
  have hof : (modelJointLaw μ π (blockTriangularMap g) t).map (secondBlockProj n) =
      ((modelJointLaw μ π (blockTriangularMap g) t).map WithLp.ofLp).snd := by
    rw [Measure.snd, Measure.map_map measurable_snd (measurable_ofLp_joint n), hcomp]
  rw [hof, ofLp_modelJointLaw_blockTriangular_eq_compProd μ π g t hg, Measure.snd_compProd]
  exact Measure.comp_congr ((isConditionalGenerator_iff_ae_eq_condGenKernel π κ μ g t hg).1 hgen)

/-- **Conditional recovery against an arbitrary finite kernel** (Baptista et al. 2024,
Theorem 2.4): for a finite marginal `μ` and probability reference `π`, the block-triangular model
joint law equals `(μ ⊗ₘ κ).map (WithLp.toLp 2)` if and only if `g` is a one-step conditional
generator of `κ` under `μ`. -/
theorem modelJointLaw_eq_compProd_iff {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ : Measure (State n)) [IsFiniteMeasure μ] (π : Measure Z) [IsProbabilityMeasure π]
    (κ : Kernel (State n) (State n)) [IsFiniteKernel κ]
    (g : State n → Z → ℕ → State n) (t : ℕ)
    (hg : Measurable (fun q : State n × Z ↦ g q.1 q.2 t)) :
    modelJointLaw μ π (blockTriangularMap g) t = (μ ⊗ₘ κ).map (WithLp.toLp 2) ↔
      IsConditionalGenerator π κ μ g t := by
  let e := MeasurableEquiv.toLp 2 (State n × State n)
  have hcoupl : TauCeti.IsCoupling (μ ⊗ₘ condGenKernel π g t hg) μ
      (condGenKernel π g t hg ∘ₘ μ) :=
    TauCeti.isCoupling_compProd μ (condGenKernel π g t hg)
  have hcond : condGenKernel π g t hg =ᵐ[μ] (μ ⊗ₘ condGenKernel π g t hg).condKernel :=
    (hcoupl.ae_eq_condKernel_iff_compProd_eq (condGenKernel π g t hg)).2 rfl
  rw [← e.symm.map_measurableEquiv_injective.eq_iff,
    ← MeasurableEquiv.coe_toLp 2 (State n × State n), e.map_symm_map,
    MeasurableEquiv.coe_toLp_symm,
    ofLp_modelJointLaw_blockTriangular_eq_compProd μ π g t hg, eq_comm,
    ← hcoupl.ae_eq_condKernel_iff_compProd_eq κ,
    isConditionalGenerator_iff_ae_eq_condGenKernel π κ μ g t hg]
  constructor
  · intro hκ
    exact hcond.trans hκ.symm
  · intro hgk
    exact hgk.symm.trans hcond

/-- **Conditional recovery for the Markov transition joint target**: with first marginal fixed
to `marginalLaw μ₀ p t`, the block-triangular
model joint law matches `jointTargetLaw μ₀ p t` if and only if
`IsConditionalGenerator π (p t) (marginalLaw μ₀ p t) g t`. -/
theorem modelJointLaw_eq_jointTargetLaw_iff {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ₀ : Measure (State n)) [IsProbabilityMeasure μ₀]
    (p : ℕ → Kernel (State n) (State n)) [∀ s, IsMarkovKernel (p s)]
    (π : Measure Z) [IsProbabilityMeasure π]
    (g : State n → Z → ℕ → State n) (t : ℕ)
    (hg : Measurable (fun q : State n × Z ↦ g q.1 q.2 t)) :
    modelJointLaw (marginalLaw μ₀ p t) π (blockTriangularMap g) t = jointTargetLaw μ₀ p t ↔
      IsConditionalGenerator π (p t) (marginalLaw μ₀ p t) g t := by
  rw [jointTargetLaw_def]
  exact modelJointLaw_eq_compProd_iff (marginalLaw μ₀ p t) π (p t) g t hg

/-- **Full joint-law recovery corollary**: whenever a block-triangular model joint law
`modelJointLaw μ π (blockTriangularMap g) t` matches `jointTargetLaw μ₀ p t` (for an arbitrary
measure `μ`), both the first marginal `μ = marginalLaw μ₀ p t` and the one-step conditional
sampling property `IsConditionalGenerator π (p t) μ g t` are recovered. -/
theorem conditionalRecovery_of_jointLaw_eq {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ μ₀ : Measure (State n)) [IsProbabilityMeasure μ₀]
    (p : ℕ → Kernel (State n) (State n)) [∀ s, IsMarkovKernel (p s)]
    (π : Measure Z) [IsProbabilityMeasure π]
    (g : State n → Z → ℕ → State n) (t : ℕ)
    (hg : Measurable (fun q : State n × Z ↦ g q.1 q.2 t))
    (hjoint : modelJointLaw μ π (blockTriangularMap g) t = jointTargetLaw μ₀ p t) :
    μ = marginalLaw μ₀ p t ∧ IsConditionalGenerator π (p t) μ g t := by
  have hμ : μ = marginalLaw μ₀ p t := by
    have hmap := congrArg (Measure.map (firstBlockProj n)) hjoint
    rwa [fst_modelJointLaw_blockTriangular μ π g t hg.aemeasurable,
      fst_jointTargetLaw μ₀ p t] at hmap
  refine ⟨hμ, ?_⟩
  subst hμ
  exact (modelJointLaw_eq_jointTargetLaw_iff μ₀ p π g t hg).1 hjoint

/-- Two generators whose block-triangular joint laws both match `jointTargetLaw μ₀ p t` produce
identical conditional pushforwards `marginalLaw μ₀ p t`-almost everywhere. -/
theorem ae_eq_of_isConditionalGenerator {Z₁ Z₂ : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂]
    {n : ℕ} (π₁ : Measure Z₁) (π₂ : Measure Z₂) (κ : Kernel (State n) (State n))
    (μ : Measure (State n)) (g₁ : State n → Z₁ → ℕ → State n) (g₂ : State n → Z₂ → ℕ → State n)
    (t : ℕ) (h₁ : IsConditionalGenerator π₁ κ μ g₁ t) (h₂ : IsConditionalGenerator π₂ κ μ g₂ t) :
    ∀ᵐ x ∂μ, π₁.map (fun z ↦ g₁ x z t) = π₂.map (fun z ↦ g₂ x z t) := by
  rw [isConditionalGenerator_iff] at h₁ h₂
  filter_upwards [h₁, h₂] with x hx₁ hx₂
  exact hx₁.trans hx₂.symm

/-! ### Non-vacuity witness: two-point random walk kernel on `State 1` -/

/-- Unit basis vector in `State 1`. -/
def unitStep : State 1 := EuclideanSpace.single 0 (1 : ℝ)

private lemma unitStep_ne_neg : unitStep ≠ -unitStep := fun h ↦ by
  have h0 := congrArg (fun v : State 1 ↦ v 0) h
  simp only [unitStep, PiLp.neg_apply, PiLp.single_apply, ite_true] at h0
  linarith

/-- Nontrivial two-point random walk Markov kernel `x ↦ (1/2) δ_{x + e₀} + (1/2) δ_{x - e₀}` on
`State 1`. -/
def rwTransitionKernel : Kernel (State 1) (State 1) where
  toFun x := (2⁻¹ : ℝ≥0∞) • Measure.dirac (x + unitStep) +
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (x - unitStep)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heval : ∀ x : State 1,
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac (x + unitStep) +
          (2⁻¹ : ℝ≥0∞) • Measure.dirac (x - unitStep)) s =
        2⁻¹ * s.indicator 1 (x + unitStep) + 2⁻¹ * s.indicator 1 (x - unitStep) := fun x ↦ by
      simp only [add_apply, smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
    simp_rw [heval]
    exact (measurable_const.mul (measurable_one.indicator (hs.preimage
      (measurable_id.add_const unitStep)))).add
      (measurable_const.mul (measurable_one.indicator (hs.preimage
      (measurable_id.sub_const unitStep))))

/-- Evaluation of `rwTransitionKernel` at `x : State 1`. -/
@[simp]
theorem rwTransitionKernel_apply (x : State 1) :
    rwTransitionKernel x = (2⁻¹ : ℝ≥0∞) • Measure.dirac (x + unitStep) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (x - unitStep) := (rfl)

/-- `rwTransitionKernel` is a Markov kernel. -/
instance instIsMarkovKernelRwTransitionKernel : IsMarkovKernel rwTransitionKernel :=
  ⟨fun x ↦ ⟨by
    simp only [rwTransitionKernel_apply, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one, ENNReal.inv_two_add_inv_two]⟩⟩

/-- `rwTransitionKernel` is genuinely stochastic (never a Dirac point mass at any state). -/
theorem rwTransitionKernel_ne_dirac (x y : State 1) :
    rwTransitionKernel x ≠ Measure.dirac y := by
  intro h
  have heval := congrArg (fun m : Measure (State 1) ↦ m {x + unitStep}) h
  have hne : x - unitStep ≠ x + unitStep := by
    intro heq
    apply unitStep_ne_neg
    have hstep := congrArg (fun v : State 1 ↦ -x + v) heq
    simp only [sub_eq_add_neg, neg_add_cancel_left] at hstep
    exact hstep.symm
  rw [rwTransitionKernel_apply, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _)] at heval
  simp only [Set.indicator_apply, Set.mem_singleton_iff, ite_true, hne, ite_false, Pi.one_apply,
    smul_eq_mul, mul_one, mul_zero, add_zero] at heval
  by_cases hy : y = x + unitStep
  · simp [hy] at heval
  · simp [hy] at heval

/-- Symmetric two-point noise distribution `(1/2) δ_{e₀} + (1/2) δ_{-e₀}` on `State 1`. -/
def rwNoiseMeasure : Measure (State 1) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac unitStep + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-unitStep)

/-- Definitional characterization of `rwNoiseMeasure`. -/
theorem rwNoiseMeasure_def :
    rwNoiseMeasure =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac unitStep + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-unitStep) := (rfl)

/-- `rwNoiseMeasure` is a probability measure. -/
instance instIsProbabilityMeasureRwNoiseMeasure : IsProbabilityMeasure rwNoiseMeasure :=
  ⟨by
    simp only [rwNoiseMeasure_def, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one, ENNReal.inv_two_add_inv_two]⟩

/-- One-step additive generator `g(x, z, t) = x + z` on `State 1`. -/
def rwGenerator (x z : State 1) (_t : ℕ) : State 1 := x + z

/-- Definitional characterization of `rwGenerator`. -/
theorem rwGenerator_def (x z : State 1) (t : ℕ) : rwGenerator x z t = x + z := (rfl)

/-- Joint measurability of `rwGenerator`. -/
theorem measurable_rwGenerator (t : ℕ) :
    Measurable (fun q : State 1 × State 1 ↦ rwGenerator q.1 q.2 t) :=
  measurable_fst.add measurable_snd

/-- `rwGenerator` is a one-step conditional generator for `rwTransitionKernel` under
`rwNoiseMeasure` against every marginal measure. -/
theorem rwGenerator_isConditionalGenerator (μ : Measure (State 1)) (t : ℕ) :
    IsConditionalGenerator rwNoiseMeasure rwTransitionKernel μ rwGenerator t := by
  rw [isConditionalGenerator_iff]
  refine ae_of_all μ fun x ↦ ?_
  have hadd : Measurable (fun z : State 1 ↦ rwGenerator x z t) :=
    (measurable_rwGenerator t).comp measurable_prodMk_left
  rw [rwNoiseMeasure_def, Measure.map_add _ _ hadd,
    Measure.map_smul _ hadd.aemeasurable, Measure.map_smul _ hadd.aemeasurable,
    Measure.map_dirac' hadd, Measure.map_dirac' hadd, rwTransitionKernel_apply]
  simp [rwGenerator_def, sub_eq_add_neg]

/-- Non-vacuity witness: there exists a genuinely stochastic (non-Dirac) Markov kernel sequence `p`,
probability initial law `μ₀`, probability noise `π`, and measurable generator `g` satisfying both
`IsConditionalGenerator` and `modelJointLaw = jointTargetLaw` at `t = 1`. -/
theorem exists_nontrivial_conditionalRecovery :
    ∃ (μ₀ : Measure (State 1)) (p : ℕ → Kernel (State 1) (State 1)) (π : Measure (State 1))
      (g : State 1 → State 1 → ℕ → State 1),
      IsProbabilityMeasure μ₀ ∧ (∀ s, IsMarkovKernel (p s)) ∧ IsProbabilityMeasure π ∧
      (∀ x y, p 1 x ≠ Measure.dirac y) ∧
      Measurable (fun q : State 1 × State 1 ↦ g q.1 q.2 1) ∧
      IsConditionalGenerator π (p 1) (marginalLaw μ₀ p 1) g 1 ∧
      modelJointLaw (marginalLaw μ₀ p 1) π (blockTriangularMap g) 1 = jointTargetLaw μ₀ p 1 := by
  refine ⟨Measure.dirac 0, fun _ ↦ rwTransitionKernel, rwNoiseMeasure, rwGenerator,
    inferInstance, fun _ ↦ inferInstance, inferInstance, rwTransitionKernel_ne_dirac,
    measurable_rwGenerator 1, rwGenerator_isConditionalGenerator _ 1, ?_⟩
  exact (modelJointLaw_eq_jointTargetLaw_iff (Measure.dirac 0) (fun _ ↦ rwTransitionKernel)
    rwNoiseMeasure rwGenerator 1 (measurable_rwGenerator 1)).2
    (rwGenerator_isConditionalGenerator _ 1)

end Papers.arxiv_2609_26435

end
