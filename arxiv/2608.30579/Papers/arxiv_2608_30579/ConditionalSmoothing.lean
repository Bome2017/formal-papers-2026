module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tong Ye, Liu-Quan Yao, Shuai Yuan, Guanghui Wang,
"A Finite-Entropy Criterion for the Entropic Conditional Central Limit Theorem",
arXiv:2608.30579 (v1), https://arxiv.org/abs/2608.30579.
Original paper copyright (c) 2026 Tong Ye, Liu-Quan Yao, Shuai Yuan, Guanghui Wang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the original
authors or copyright holders is implied. See Papers/arxiv-2608.30579/README.md.
-/

public import Papers.arxiv_2608_30579.ConditionalKernels
public import Papers.arxiv_2608_30579.WeightedL1Entropy

import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Conditional Gaussian Smoothing and Scaled-Convolution Identities

Regular conditional distribution identities under independent Gaussian smoothing and
independent-copy scaled convolution, together with Proposition 3.2
(`\label{prop:conditional-fisher}`, Conditional Fisher-information convergence) of
`arXiv:2608.30579v1`.

## Main declarations

- `Papers.«arxiv-2608.30579».condDistrib_add_gaussianReal_ae`: regular conditional law of
  `X₀ + G` given `Y` when `G ~ 𝒩(0, a)` is independent of `(X₀, Y)`.
- `Papers.«arxiv-2608.30579».condDistrib_scaledConv_indepCopy_ae` and
  `Papers.«arxiv-2608.30579».condDiffEntropyRV_scaledConv_indepCopy`: regular conditional law and
  conditional differential entropy of `λ X + √(1 - λ²) X'` given `(Y, Y')` for an independent copy
  `(X', Y')` of `(X, Y)`.
- `Papers.«arxiv-2608.30579».condLocationFisherInfo_tendsto_inv_variance_of_gaussianSmoothed`:
  kernel-level Proposition 3.2 (`𝔼[J(κ_n(Y_n))] → s2⁻¹`).
- `Papers.«arxiv-2608.30579».condLocationFisherInfoRV_tendsto_inv_variance`: random-variable
  Proposition 3.2 matching `\label{prop:conditional-fisher}` (Eqs. (3.1)–(3.5)) 1-to-1.

## Source correspondence

- `finite_entropy_cclt_arxiv.tex` (`arXiv:2608.30579v1`):
  - Section 3.2 (`\label{prop:conditional-fisher}`), Eqs. (3.1)–(3.15).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_30579

/-! ### Conditional distribution smoothing and independent-copy scaled convolution -/

section ConditionalSmoothingAndScaledConv

private lemma compProd_prod_const_map_add_eq {𝓨 : Type*} [MeasurableSpace 𝓨]
    (ν : Measure 𝓨) [IsProbabilityMeasure ν] (η : Kernel 𝓨 ℝ) [IsMarkovKernel η]
    (γ : Measure ℝ) [IsProbabilityMeasure γ] :
    ((ν ⊗ₘ η).prod γ).map (fun q : (𝓨 × ℝ) × ℝ ↦ (q.1.1, q.1.2 + q.2)) =
      ν ⊗ₘ ((Kernel.prod η (Kernel.const 𝓨 γ)).map (fun p : ℝ × ℝ ↦ p.1 + p.2)) := by
  let φ : (𝓨 × ℝ) × ℝ → 𝓨 × (ℝ × ℝ) := fun q ↦ (q.1.1, (q.1.2, q.2))
  have hφ : Measurable φ :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hmid : ((ν ⊗ₘ η).prod γ).map φ = ν ⊗ₘ Kernel.prod η (Kernel.const 𝓨 γ) := by
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    rw [Measure.map_apply hφ (hs.prod ht), Measure.prod_apply (hφ (hs.prod ht)),
      Measure.compProd_apply (hs.prod ht)]
    have hlhs : ∫⁻ p, γ (Prod.mk p ⁻¹' (φ ⁻¹' (s ×ˢ t))) ∂(ν ⊗ₘ η) =
        ∫⁻ y, ∫⁻ x, γ (Prod.mk (y, x) ⁻¹' (φ ⁻¹' (s ×ˢ t))) ∂(η y) ∂ν :=
      Measure.lintegral_compProd (measurable_measure_prodMk_left (hφ (hs.prod ht)))
    have hrhs : ∫⁻ y, ((η ×ₖ Kernel.const 𝓨 γ) y) (Prod.mk y ⁻¹' (s ×ˢ t)) ∂ν =
        ∫⁻ y, ∫⁻ x, γ (Prod.mk (y, x) ⁻¹' (φ ⁻¹' (s ×ˢ t))) ∂(η y) ∂ν := by
      refine lintegral_congr fun y ↦ ?_
      rw [Kernel.prod_apply, Kernel.const_apply,
        Measure.prod_apply (measurable_prodMk_left (hs.prod ht))]
      refine lintegral_congr fun x ↦ ?_
      have hsx : Prod.mk x ⁻¹' (Prod.mk y ⁻¹' (s ×ˢ t)) = Prod.mk (y, x) ⁻¹' (φ ⁻¹' (s ×ˢ t)) := by
        ext z; simp [φ]
      rw [hsx]
    exact hlhs.trans hrhs.symm
  rw [show (fun q : (𝓨 × ℝ) × ℝ ↦ (q.1.1, q.1.2 + q.2)) =
      (Prod.map id (fun p : ℝ × ℝ ↦ p.1 + p.2)) ∘ φ from rfl,
    ← Measure.map_map (measurable_id.prodMap measurable_add) hφ, hmid,
    Measure.compProd_map measurable_add]

/-- Regular conditional distribution of `X₀ + G` given `Y` when `G ~ 𝒩(0, a)` is independent of
`(X₀, Y)`. -/
theorem condDistrib_add_gaussianReal_ae {Ω 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓨]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X₀ : Ω → ℝ} {Y : Ω → 𝓨} {G : Ω → ℝ} (hX₀ : Measurable X₀) (hY : Measurable Y)
    (hG : Measurable G) {a : ℝ}
    (hind : IndepFun G (fun ω ↦ (X₀ ω, Y ω)) P)
    (hG_law : P.map G = gaussianReal 0 a.toNNReal) :
    condDistrib (fun ω ↦ X₀ ω + G ω) Y P =ᵐ[P.map Y]
      fun y ↦ (condDistrib X₀ Y P y) ∗ gaussianReal 0 a.toNNReal := by
  let κ : Kernel 𝓨 ℝ :=
    (Kernel.prod (condDistrib X₀ Y P) (Kernel.const 𝓨 (gaussianReal 0 a.toNNReal))).map
      (fun p : ℝ × ℝ ↦ p.1 + p.2)
  have _ : IsMarkovKernel κ := ⟨fun y ↦ by
    rw [Kernel.map_apply _ measurable_add, Kernel.prod_apply]; infer_instance⟩
  have hκ_apply (y : 𝓨) : κ y = (condDistrib X₀ Y P y) ∗ gaussianReal 0 a.toNNReal := by
    simp [κ, Kernel.map_apply _ measurable_add, Kernel.prod_apply, Measure.conv]
  have hind' : IndepFun (fun ω ↦ (Y ω, X₀ ω)) G P :=
    (hind.symm).comp measurable_swap measurable_id
  have hmap_triple : P.map (fun ω ↦ ((Y ω, X₀ ω), G ω)) =
      ((P.map Y) ⊗ₘ condDistrib X₀ Y P).prod (gaussianReal 0 a.toNNReal) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map
          (hY.prodMk hX₀).aemeasurable hG.aemeasurable).mp hind',
      compProd_map_condDistrib hY.aemeasurable hX₀.aemeasurable, hG_law]
  have hmap_pair : P.map (fun ω ↦ (Y ω, X₀ ω + G ω)) = (P.map Y) ⊗ₘ κ := by
    calc P.map (fun ω ↦ (Y ω, X₀ ω + G ω))
      _ = (P.map (fun ω ↦ ((Y ω, X₀ ω), G ω))).map
            (fun q : (𝓨 × ℝ) × ℝ ↦ (q.1.1, q.1.2 + q.2)) :=
          (Measure.map_map
            ((measurable_fst.comp measurable_fst).prodMk
              ((measurable_snd.comp measurable_fst).add measurable_snd))
            ((hY.prodMk hX₀).prodMk hG)).symm
      _ = (((P.map Y) ⊗ₘ condDistrib X₀ Y P).prod (gaussianReal 0 a.toNNReal)).map
            (fun q : (𝓨 × ℝ) × ℝ ↦ (q.1.1, q.1.2 + q.2)) := by rw [hmap_triple]
      _ = (P.map Y) ⊗ₘ κ := compProd_prod_const_map_add_eq _ _ _
  refine (condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hY (hX₀.add hG) hmap_pair).mono
    fun y hy ↦ ?_
  exact hy.trans (hκ_apply y)

private lemma compProd_prod_compProd_map_scaled_eq {𝓨 : Type*} [MeasurableSpace 𝓨]
    (ν : Measure 𝓨) [IsProbabilityMeasure ν] (κ₁ : Kernel 𝓨 ℝ) [IsMarkovKernel κ₁] (lam : ℝ) :
    ((ν ⊗ₘ κ₁).prod (ν ⊗ₘ κ₁)).map
        (fun q : (𝓨 × ℝ) × (𝓨 × ℝ) ↦
          ((q.1.1, q.2.1), lam * q.1.2 + Real.sqrt (1 - lam ^ 2) * q.2.2)) =
      (ν.prod ν) ⊗ₘ
        (((Kernel.prodMkRight 𝓨 κ₁).prod (Kernel.prodMkLeft 𝓨 κ₁)).map
          (fun p : ℝ × ℝ ↦ lam * p.1 + Real.sqrt (1 - lam ^ 2) * p.2)) := by
  let φ : (𝓨 × ℝ) × (𝓨 × ℝ) → (𝓨 × 𝓨) × (ℝ × ℝ) := fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
  have hφ : Measurable φ :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have hmid : ((ν ⊗ₘ κ₁).prod (ν ⊗ₘ κ₁)).map φ =
      (ν.prod ν) ⊗ₘ ((Kernel.prodMkRight 𝓨 κ₁).prod (Kernel.prodMkLeft 𝓨 κ₁)) := by
    refine Measure.ext_prod fun {S T} hS hT ↦ ?_
    rw [Measure.map_apply hφ (hS.prod hT), Measure.prod_apply (hφ (hS.prod hT)),
      Measure.compProd_apply (hS.prod hT)]
    have hlhs :
        ∫⁻ q₁, (ν ⊗ₘ κ₁) (Prod.mk q₁ ⁻¹' (φ ⁻¹' (S ×ˢ T))) ∂(ν ⊗ₘ κ₁) =
        ∫⁻ y₁, ∫⁻ x₁, ∫⁻ y₂, ∫⁻ x₂,
          (φ ⁻¹' (S ×ˢ T)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((y₁, x₁), (y₂, x₂))
            ∂(κ₁ y₂) ∂ν ∂(κ₁ y₁) ∂ν := by
      have hm1 : Measurable (fun q₁ : 𝓨 × ℝ ↦
          (ν ⊗ₘ κ₁) (Prod.mk q₁ ⁻¹' (φ ⁻¹' (S ×ˢ T)))) :=
        measurable_measure_prodMk_left (hφ (hS.prod hT))
      rw [Measure.lintegral_compProd hm1]
      refine lintegral_congr fun y₁ ↦ lintegral_congr fun x₁ ↦ ?_
      have hind : (fun q₂ : 𝓨 × ℝ ↦
          (φ ⁻¹' (S ×ˢ T)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((y₁, x₁), q₂)) =
          (Prod.mk (y₁, x₁) ⁻¹' (φ ⁻¹' (S ×ˢ T))).indicator (1 : (𝓨 × ℝ) → ℝ≥0∞) := rfl
      rw [← lintegral_indicator_one (measurable_prodMk_left (hφ (hS.prod hT))), ← hind]
      exact Measure.lintegral_compProd
        ((measurable_const.indicator (hφ (hS.prod hT))).comp
          (measurable_const.prodMk measurable_id))
    have hrhs :
        ∫⁻ z, ((Kernel.prodMkRight 𝓨 κ₁).prod (Kernel.prodMkLeft 𝓨 κ₁) z)
            (Prod.mk z ⁻¹' (S ×ˢ T)) ∂(ν.prod ν) =
        ∫⁻ y₁, ∫⁻ y₂, ∫⁻ x₁, ∫⁻ x₂,
          (φ ⁻¹' (S ×ˢ T)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((y₁, x₁), (y₂, x₂))
          ∂(κ₁ y₂) ∂(κ₁ y₁) ∂ν ∂ν := by
      have hmR : Measurable (fun z : 𝓨 × 𝓨 ↦
          ((Kernel.prodMkRight 𝓨 κ₁).prod (Kernel.prodMkLeft 𝓨 κ₁) z)
            (Prod.mk z ⁻¹' (S ×ˢ T))) := by
        have heq : (fun z : 𝓨 × 𝓨 ↦
            ((Kernel.prodMkRight 𝓨 κ₁).prod (Kernel.prodMkLeft 𝓨 κ₁) z)
              (Prod.mk z ⁻¹' (S ×ˢ T))) =
            fun z ↦ ∫⁻ b : ℝ × ℝ,
              (S ×ˢ T).indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, b)
              ∂((Kernel.prodMkRight 𝓨 κ₁).prod (Kernel.prodMkLeft 𝓨 κ₁) z) := by
          ext z
          rw [← lintegral_indicator_one (measurable_prodMk_left (hS.prod hT))]
          rfl
        rw [heq]
        exact Measurable.lintegral_kernel_prod_right'
          (measurable_const.indicator (hS.prod hT))
      rw [lintegral_prod _ hmR.aemeasurable]
      refine lintegral_congr fun y₁ ↦ lintegral_congr fun y₂ ↦ ?_
      rw [Kernel.prod_apply, Kernel.prodMkRight_apply, Kernel.prodMkLeft_apply,
        Measure.prod_apply (measurable_prodMk_left (hS.prod hT))]
      refine lintegral_congr fun x₁ ↦ ?_
      rw [← lintegral_indicator_one
        (measurable_prodMk_left (measurable_prodMk_left (hS.prod hT)))]
      refine lintegral_congr fun x₂ ↦ ?_
      change (Prod.mk x₁ ⁻¹' (Prod.mk (y₁, y₂) ⁻¹' (S ×ˢ T))).indicator (fun _ ↦ (1 : ℝ≥0∞)) x₂ =
        (φ ⁻¹' (S ×ˢ T)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((y₁, x₁), (y₂, x₂))
      by_cases hmem : ((y₁, y₂), (x₁, x₂)) ∈ S ×ˢ T
      · simp [φ, hmem]
      · simp [φ, hmem]
    rw [hlhs, hrhs]
    refine lintegral_congr fun y₁ ↦ ?_
    have hsw : AEMeasurable (Function.uncurry fun (x₁ : ℝ) (y₂ : 𝓨) ↦ ∫⁻ x₂,
        (φ ⁻¹' (S ×ˢ T)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((y₁, x₁), (y₂, x₂)) ∂(κ₁ y₂))
        ((κ₁ y₁).prod ν) := by
      have hfm : Measurable (fun p : (ℝ × 𝓨) × ℝ ↦
          (φ ⁻¹' (S ×ˢ T)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((y₁, p.1.1), (p.1.2, p.2))) :=
        (measurable_const.indicator (hφ (hS.prod hT))).comp
          ((measurable_const.prodMk (measurable_fst.comp measurable_fst)).prodMk
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      let η : Kernel (ℝ × 𝓨) ℝ := κ₁.comap Prod.snd measurable_snd
      exact (Measurable.lintegral_kernel_prod_right' (κ := η) hfm).aemeasurable
    exact lintegral_lintegral_swap hsw
  let g : ℝ × ℝ → ℝ := fun p ↦ lam * p.1 + Real.sqrt (1 - lam ^ 2) * p.2
  have hg : Measurable g :=
    (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
  rw [show (fun q : (𝓨 × ℝ) × (𝓨 × ℝ) ↦
        ((q.1.1, q.2.1), lam * q.1.2 + Real.sqrt (1 - lam ^ 2) * q.2.2)) =
      (Prod.map id g) ∘ φ from rfl,
    ← Measure.map_map (measurable_id.prodMap hg) hφ, hmid, Measure.compProd_map hg]

/-- Regular conditional distribution of `λ X + √(1 - λ²) X'` given `(Y, Y')` when `(X', Y')` is an
independent copy of `(X, Y)`. -/
theorem condDistrib_scaledConv_indepCopy_ae {Ω 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓨]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X X' : Ω → ℝ} {Y Y' : Ω → 𝓨} (hX : Measurable X) (hY : Measurable Y)
    (hX' : Measurable X') (hY' : Measurable Y')
    (hind : IndepFun (fun ω ↦ (X ω, Y ω)) (fun ω ↦ (X' ω, Y' ω)) P)
    (hcopy : P.map (fun ω ↦ (X' ω, Y' ω)) = P.map (fun ω ↦ (X ω, Y ω))) (lam : ℝ) :
    condDistrib (fun ω ↦ lam * X ω + Real.sqrt (1 - lam ^ 2) * X' ω)
        (fun ω ↦ (Y ω, Y' ω)) P =ᵐ[P.map (fun ω ↦ (Y ω, Y' ω))]
      fun yy ↦ scaledConv (condDistrib X Y P yy.1) (condDistrib X Y P yy.2) lam := by
  let κ₁ := condDistrib X Y P
  let g : ℝ × ℝ → ℝ := fun p ↦ lam * p.1 + Real.sqrt (1 - lam ^ 2) * p.2
  have hg : Measurable g :=
    (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
  let κ : Kernel (𝓨 × 𝓨) ℝ :=
    ((Kernel.prodMkRight 𝓨 κ₁).prod (Kernel.prodMkLeft 𝓨 κ₁)).map g
  have _ : IsMarkovKernel κ := ⟨fun yy ↦ by
    rw [Kernel.map_apply _ hg, Kernel.prod_apply]; infer_instance⟩
  have hκ_apply (yy : 𝓨 × 𝓨) : κ yy = scaledConv (κ₁ yy.1) (κ₁ yy.2) lam := by
    rw [Kernel.map_apply _ hg, Kernel.prod_apply, Kernel.prodMkRight_apply, Kernel.prodMkLeft_apply,
      scaledConv_def, Measure.conv,
      Measure.map_prod_map _ _ (measurable_const_mul lam)
        (measurable_const_mul (Real.sqrt (1 - lam ^ 2))),
      Measure.map_map measurable_add
        ((measurable_const_mul lam).prodMap (measurable_const_mul (Real.sqrt (1 - lam ^ 2))))]
    rfl
  have hind_swap : IndepFun (fun ω ↦ (Y ω, X ω)) (fun ω ↦ (Y' ω, X' ω)) P :=
    hind.comp measurable_swap measurable_swap
  have hmap_copy_swap : P.map (fun ω ↦ (Y' ω, X' ω)) = (P.map Y) ⊗ₘ κ₁ := by
    have h1 : P.map (fun ω ↦ (Y' ω, X' ω)) = (P.map (fun ω ↦ (X' ω, Y' ω))).map Prod.swap := by
      rw [Measure.map_map measurable_swap (hX'.prodMk hY')]; rfl
    have h2 : P.map (fun ω ↦ (Y ω, X ω)) = (P.map (fun ω ↦ (X ω, Y ω))).map Prod.swap := by
      rw [Measure.map_map measurable_swap (hX.prodMk hY)]; rfl
    rw [h1, hcopy, ← h2, compProd_map_condDistrib hY.aemeasurable hX.aemeasurable]
  have hmap_quad : P.map (fun ω ↦ ((Y ω, X ω), (Y' ω, X' ω))) =
      ((P.map Y) ⊗ₘ κ₁).prod ((P.map Y) ⊗ₘ κ₁) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map
          (hY.prodMk hX).aemeasurable (hY'.prodMk hX').aemeasurable).mp hind_swap,
      hmap_copy_swap, compProd_map_condDistrib hY.aemeasurable hX.aemeasurable]
  have hmap_YY' : P.map (fun ω ↦ (Y ω, Y' ω)) = (P.map Y).prod (P.map Y) := by
    have hindY : IndepFun Y Y' P := hind.comp measurable_snd measurable_snd
    have hY'eq : P.map Y' = P.map Y := by
      have h1 : P.map Y' = (P.map (fun ω ↦ (X' ω, Y' ω))).map Prod.snd := by
        rw [Measure.map_map measurable_snd (hX'.prodMk hY')]; rfl
      have h2 : P.map Y = (P.map (fun ω ↦ (X ω, Y ω))).map Prod.snd := by
        rw [Measure.map_map measurable_snd (hX.prodMk hY)]; rfl
      rw [h1, hcopy, ← h2]
    rw [(indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hY'.aemeasurable).mp hindY, hY'eq]
  have hmap_joint : P.map (fun ω ↦ ((Y ω, Y' ω), lam * X ω + Real.sqrt (1 - lam ^ 2) * X' ω)) =
      (P.map (fun ω ↦ (Y ω, Y' ω))) ⊗ₘ κ := by
    let ψ : (𝓨 × ℝ) × (𝓨 × ℝ) → (𝓨 × 𝓨) × ℝ :=
      fun q ↦ ((q.1.1, q.2.1), lam * q.1.2 + Real.sqrt (1 - lam ^ 2) * q.2.2)
    have hψ : Measurable ψ :=
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_const.mul (measurable_snd.comp measurable_fst)).add
          (measurable_const.mul (measurable_snd.comp measurable_snd)))
    calc P.map (fun ω ↦ ((Y ω, Y' ω), lam * X ω + Real.sqrt (1 - lam ^ 2) * X' ω))
      _ = (P.map (fun ω ↦ ((Y ω, X ω), (Y' ω, X' ω)))).map ψ :=
          (Measure.map_map hψ ((hY.prodMk hX).prodMk (hY'.prodMk hX'))).symm
      _ = (((P.map Y) ⊗ₘ κ₁).prod ((P.map Y) ⊗ₘ κ₁)).map ψ := by rw [hmap_quad]
      _ = (P.map (fun ω ↦ (Y ω, Y' ω))) ⊗ₘ κ := by
          rw [compProd_prod_compProd_map_scaled_eq, hmap_YY']
  refine (condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (hY.prodMk hY')
    ((measurable_const.mul hX).add (measurable_const.mul hX')) hmap_joint).mono fun yy hy ↦ ?_
  exact hy.trans (hκ_apply yy)

/-- Expected conditional differential entropy of `λ X + √(1 - λ²) X'` given `(Y, Y')` when
`(X', Y')` is an independent copy of `(X, Y)`. -/
theorem condDiffEntropyRV_scaledConv_indepCopy {Ω 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓨]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X X' : Ω → ℝ} {Y Y' : Ω → 𝓨} (hX : Measurable X) (hY : Measurable Y)
    (hX' : Measurable X') (hY' : Measurable Y')
    (hind : IndepFun (fun ω ↦ (X ω, Y ω)) (fun ω ↦ (X' ω, Y' ω)) P)
    (hcopy : P.map (fun ω ↦ (X' ω, Y' ω)) = P.map (fun ω ↦ (X ω, Y ω))) (lam : ℝ) :
    condDiffEntropyRV (fun ω ↦ lam * X ω + Real.sqrt (1 - lam ^ 2) * X' ω)
        (fun ω ↦ (Y ω, Y' ω)) P =
      erealExpect (fun yy : 𝓨 × 𝓨 ↦
        diffEntropy (scaledConv (condDistrib X Y P yy.1) (condDistrib X Y P yy.2) lam))
        ((P.map Y).prod (P.map Y)) := by
  have hindY : IndepFun Y Y' P := hind.comp measurable_snd measurable_snd
  have hY'eq : P.map Y' = P.map Y := by
    have h1 : P.map Y' = (P.map (fun ω ↦ (X' ω, Y' ω))).map Prod.snd := by
      rw [Measure.map_map measurable_snd (hX'.prodMk hY')]; rfl
    have h2 : P.map Y = (P.map (fun ω ↦ (X ω, Y ω))).map Prod.snd := by
      rw [Measure.map_map measurable_snd (hX.prodMk hY)]; rfl
    rw [h1, hcopy, ← h2]
  have hmap_YY' : P.map (fun ω ↦ (Y ω, Y' ω)) = (P.map Y).prod (P.map Y) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hY'.aemeasurable).mp hindY, hY'eq]
  rw [condDiffEntropyRV_def, condDiffEntropy_def,
    erealExpect_congr_ae ((condDistrib_scaledConv_indepCopy_ae hX hY hX' hY' hind hcopy lam).mono
      fun yy hy ↦ congrArg diffEntropy hy), hmap_YY']

end ConditionalSmoothingAndScaledConv

/-! ### Translation bridges, Cramér–Rao expectation bound, and compactness gap -/

section SmoothedKernelHelpers

private lemma charFun_map_sub_const (μ : Measure ℝ) (c t : ℝ) :
    charFun (μ.map (· - c)) t =
      Complex.exp (-((t : ℂ) * (c : ℂ) * Complex.I)) * charFun μ t := by
  rw [charFun_apply_real, charFun_apply_real,
    integral_map (measurable_sub_const c).aemeasurable (by fun_prop), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have harg : (t : ℂ) * ((x - c : ℝ) : ℂ) * Complex.I =
      (t : ℂ) * (x : ℂ) * Complex.I + -((t : ℂ) * (c : ℂ) * Complex.I) := by push_cast; ring
  rw [harg, Complex.exp_add, mul_comm]

private lemma conv_gaussianReal_map_sub_const (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (v : ℝ≥0) (c : ℝ) :
    (μ ∗ gaussianReal 0 v).map (· - c) = (μ.map (· - c)) ∗ gaussianReal 0 v := by
  have _ : IsProbabilityMeasure (μ.map (· - c)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_sub_const c).aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_map_sub_const, charFun_conv, charFun_conv, charFun_map_sub_const]
  ring

private lemma scaledConv_map_sub_const (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (lam c₁ c₂ : ℝ) :
    scaledConv (μ.map (· - c₁)) (ν.map (· - c₂)) lam =
      (scaledConv μ ν lam).map (· - (lam * c₁ + Real.sqrt (1 - lam ^ 2) * c₂)) := by
  have _ : IsProbabilityMeasure (μ.map (· - c₁)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_sub_const c₁).aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (ν.map (· - c₂)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_sub_const c₂).aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (μ.map (lam * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_mul lam).aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (ν.map (Real.sqrt (1 - lam ^ 2) * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_mul _).aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure ((μ.map (· - c₁)).map (lam * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_mul lam).aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure ((ν.map (· - c₂)).map (Real.sqrt (1 - lam ^ 2) * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_mul _).aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [scaledConv_def, scaledConv_def, charFun_conv, charFun_map_sub_const,
    charFun_map_mul, charFun_map_mul, charFun_map_sub_const, charFun_map_sub_const,
    charFun_conv, charFun_map_mul, charFun_map_mul]
  have hexp : Complex.exp (-(((lam * t : ℝ) : ℂ) * (c₁ : ℂ) * Complex.I)) *
      Complex.exp (-(((Real.sqrt (1 - lam ^ 2) * t : ℝ) : ℂ) * (c₂ : ℂ) * Complex.I)) =
      Complex.exp (-((t : ℂ) * ((lam * c₁ + Real.sqrt (1 - lam ^ 2) * c₂ : ℝ) : ℂ) *
        Complex.I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  linear_combination charFun μ (lam * t) * charFun ν (Real.sqrt (1 - lam ^ 2) * t) * hexp

private lemma memLp_id_two_map_sub_const {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (c : ℝ) : MemLp id 2 (μ.map (· - c)) := by
  rw [memLp_map_measure_iff aestronglyMeasurable_id (measurable_sub_const c).aemeasurable]
  exact h2.sub (memLp_const c)

private lemma integral_id_map_sub_const {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) : ∫ x, x ∂(μ.map (· - ∫ y, y ∂μ)) = 0 := by
  have hint : Integrable (fun x : ℝ ↦ x) μ := h2.integrable one_le_two
  rw [integral_map (measurable_sub_const _).aemeasurable (f := fun x : ℝ ↦ x) (by fun_prop),
    integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]

private lemma variance_id_map_sub_const {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (c : ℝ) : Var[id; μ.map (· - c)] = Var[id; μ] := by
  have h1 : (fun x : ℝ ↦ x - c) = fun x : ℝ ↦ x + (-c) := funext fun x ↦ sub_eq_add_neg x c
  rw [h1, variance_id_map (measurable_add_const (-c)).aemeasurable]
  exact variance_add_const h2.aestronglyMeasurable (-c)

/-- Helper `variance_id_conv_gaussianReal_eq` for conditional Gaussian smoothing. -/
lemma variance_id_conv_gaussianReal_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) {a : ℝ} (ha : 0 < a) :
    Var[id; μ ∗ gaussianReal 0 a.toNNReal] = Var[id; μ] + a := by
  rw [Measure.conv, variance_id_map measurable_add.aemeasurable]
  change Var[fun p : ℝ × ℝ ↦ id p.1 + id p.2; μ.prod (gaussianReal 0 a.toNNReal)] = _
  rw [variance_add_prod h2 (memLp_id_gaussianReal' 2 (by norm_num)),
    variance_id_gaussianReal, Real.coe_toNNReal _ ha.le]

/-- Helper `integral_id_conv_gaussianReal_eq` for conditional Gaussian smoothing. -/
lemma integral_id_conv_gaussianReal_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (v : ℝ≥0) : ∫ x, x ∂(μ ∗ gaussianReal 0 v) = ∫ x, x ∂μ := by
  have hm₁ : Integrable (fun p : ℝ × ℝ ↦ p.1) (μ.prod (gaussianReal 0 v)) := by
    simpa [mul_one] using (h2.integrable one_le_two).mul_prod (integrable_const (1 : ℝ))
  have hm₂ : Integrable (fun p : ℝ × ℝ ↦ p.2) (μ.prod (gaussianReal 0 v)) := by
    simpa [one_mul] using (integrable_const (1 : ℝ)).mul_prod
      ((memLp_id_gaussianReal' 2 (by norm_num)).integrable one_le_two)
  have hfst : ∫ p : ℝ × ℝ, p.1 ∂(μ.prod (gaussianReal 0 v)) = ∫ x, x ∂μ := by
    have hmp : MeasurePreserving Prod.fst (μ.prod (gaussianReal 0 v)) μ := measurePreserving_fst
    conv_rhs => rw [← hmp.map_eq]
    exact (integral_map measurable_fst.aemeasurable (f := fun x : ℝ ↦ x)
      aestronglyMeasurable_id).symm
  rw [Measure.conv, integral_map measurable_add.aemeasurable (f := fun x : ℝ ↦ x)
      aestronglyMeasurable_id, integral_add hm₁ hm₂, hfst,
    show ∫ p : ℝ × ℝ, p.2 ∂(μ.prod (gaussianReal 0 v)) =
      ∫ p : ℝ × ℝ, (1 : ℝ) * p.2 ∂(μ.prod (gaussianReal 0 v)) by simp,
    integral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun z : ℝ ↦ z), integral_id_gaussianReal]
  simp

/-- Helper `klDiv_gaussianReal_map_sub_const` for conditional Gaussian smoothing. -/
lemma klDiv_gaussianReal_map_sub_const (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (m c : ℝ) (v : ℝ≥0) :
    klDiv (μ.map (· - c)) (gaussianReal (m - c) v) = klDiv μ (gaussianReal m v) := by
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.addRight (-c)
  have he : (e : ℝ → ℝ) = (· - c) := funext fun x ↦ sub_eq_add_neg x c
  have hg : gaussianReal (m - c) v = (gaussianReal m v).map e := by
    rw [he, show (fun x : ℝ ↦ x - c) = fun x : ℝ ↦ (-c) + x from funext fun x ↦ by ring,
      gaussianReal_map_const_add]
    congr 1
  rw [← he, hg]
  refine le_antisymm (klDiv_map_le μ (gaussianReal m v) e.measurable) ?_
  have hsymm := klDiv_map_le (μ.map e) ((gaussianReal m v).map e) e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable,
    MeasurableEquiv.symm_comp_self, Measure.map_id, Measure.map_id] at hsymm

private lemma varOfWeightedL1_eq_variance_of_ae_eq_smoothedPDF {P₀ : Measure ℝ}
    [IsProbabilityMeasure P₀] (h2P₀ : MemLp id 2 P₀) (hmP₀ : ∫ x, x ∂P₀ = 0)
    {a : ℝ} (ha : 0 < a) {p : WeightedL1}
    (hae : (p : ℝ → ℝ) =ᵐ[volume] gaussianSmoothedPDF P₀ a) :
    varOfWeightedL1 p = Var[id; P₀ ∗ gaussianReal 0 a.toNNReal] := by
  have hm_conv : ∫ x, x ∂(P₀ ∗ gaussianReal 0 a.toNNReal) = 0 :=
    (integral_id_conv_gaussianReal_eq h2P₀ a.toNNReal).trans hmP₀
  have hmeas_pdf : Measurable (gaussianSmoothedPDF P₀ a) :=
    (continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_gaussianSmoothedPDF P₀ ha y).continuousAt).measurable
  have hvar_eq : Var[id; P₀ ∗ gaussianReal 0 a.toNNReal] =
      ∫ y, y ^ 2 ∂(P₀ ∗ gaussianReal 0 a.toNNReal) := by
    rw [variance_eq_integral measurable_id.aemeasurable]; simp [hm_conv]
  rw [varOfWeightedL1_def,
    integral_congr_ae (hae.mono fun y hy ↦ congrArg (y ^ 2 * ·) hy),
    hvar_eq, conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF ha,
    integral_withDensity_eq_integral_toReal_smul hmeas_pdf.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    simp only [ENNReal.toReal_ofReal (gaussianSmoothedPDF_pos P₀ ha y).le, smul_eq_mul, mul_comm])

/-- Helper `centeredSmoothedWeightedL1` for conditional Gaussian smoothing. -/
noncomputable def centeredSmoothedWeightedL1 {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (h2₀ : MemLp id 2 μ₀) {a : ℝ} (ha : 0 < a) : WeightedL1 :=
  smoothedPDFWeightedL1 (μ₀.map (· - ∫ x, x ∂μ₀)) (memLp_id_two_map_sub_const h2₀ _) ha

/-- Helper `measureOfL1_centeredSmoothedWeightedL1` for conditional Gaussian smoothing. -/
lemma measureOfL1_centeredSmoothedWeightedL1 {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (h2₀ : MemLp id 2 μ₀) {a : ℝ} (ha : 0 < a) :
    measureOfL1 (weightedL1ToL1 (centeredSmoothedWeightedL1 h2₀ ha)) =
      (μ₀ ∗ gaussianReal 0 a.toNNReal).map (· - ∫ x, x ∂μ₀) := by
  set P₀ := μ₀.map (· - ∫ x, x ∂μ₀)
  have _ : IsProbabilityMeasure P₀ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_sub_const _).aemeasurable).mpr inferInstance
  rw [centeredSmoothedWeightedL1,
    measureOfL1_smoothedPDF (coeFn_smoothedPDFWeightedL1 P₀ _ ha) ha,
    conv_gaussianReal_map_sub_const]

/-- Helper `varOfWeightedL1_centeredSmoothedWeightedL1` for conditional Gaussian smoothing. -/
lemma varOfWeightedL1_centeredSmoothedWeightedL1 {μ₀ : Measure ℝ}
    [IsProbabilityMeasure μ₀] (h2₀ : MemLp id 2 μ₀) {a : ℝ} (ha : 0 < a) :
    varOfWeightedL1 (centeredSmoothedWeightedL1 h2₀ ha) =
      Var[id; μ₀ ∗ gaussianReal 0 a.toNNReal] := by
  set P₀ := μ₀.map (· - ∫ x, x ∂μ₀)
  have _ : IsProbabilityMeasure P₀ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_sub_const _).aemeasurable).mpr inferInstance
  rw [centeredSmoothedWeightedL1,
    varOfWeightedL1_eq_variance_of_ae_eq_smoothedPDF (memLp_id_two_map_sub_const h2₀ _)
      (integral_id_map_sub_const h2₀) ha (coeFn_smoothedPDFWeightedL1 P₀ _ ha),
    ← conv_gaussianReal_map_sub_const,
    variance_id_map_sub_const (memLp_id_two_conv_gaussianReal h2₀ a.toNNReal)]

private lemma diffEntropyOfWeightedL1_centeredSmoothedWeightedL1 {μ₀ : Measure ℝ}
    [IsProbabilityMeasure μ₀] (h2₀ : MemLp id 2 μ₀) {a : ℝ} (ha : 0 < a) :
    diffEntropyOfWeightedL1 (centeredSmoothedWeightedL1 h2₀ ha) =
      (diffEntropy (μ₀ ∗ gaussianReal 0 a.toNNReal)).toReal := by
  rw [diffEntropyOfWeightedL1_def, measureOfL1_centeredSmoothedWeightedL1 h2₀ ha,
    show (fun x : ℝ ↦ x - ∫ z, z ∂μ₀) = fun x : ℝ ↦ x + (-(∫ z, z ∂μ₀)) from
      funext fun x ↦ sub_eq_add_neg x _,
    diffEntropy_map_add_const]

/-- Helper `l1FisherInfoReal_centeredSmoothedWeightedL1` for conditional Gaussian smoothing. -/
lemma l1FisherInfoReal_centeredSmoothedWeightedL1 {μ₀ : Measure ℝ}
    [IsProbabilityMeasure μ₀] (h2₀ : MemLp id 2 μ₀) {a : ℝ} (ha : 0 < a) :
    l1FisherInfoReal (weightedL1ToL1 (centeredSmoothedWeightedL1 h2₀ ha)) =
      (locationFisherInfo (μ₀ ∗ gaussianReal 0 a.toNNReal)).toReal := by
  rw [l1FisherInfoReal_def, l1FisherInfo_def, measureOfL1_centeredSmoothedWeightedL1 h2₀ ha,
    show (fun x : ℝ ↦ x - ∫ z, z ∂μ₀) = fun x : ℝ ↦ x + (-(∫ z, z ∂μ₀)) from
      funext fun x ↦ sub_eq_add_neg x _,
    locationFisherInfo_map_add_const]

/-- Helper `centeredSmoothedWeightedL1_mem_closedSmoothedTailClass`
for conditional Gaussian smoothing. -/
lemma centeredSmoothedWeightedL1_mem_closedSmoothedTailClass {μ₀ : Measure ℝ}
    [IsProbabilityMeasure μ₀] (h2₀ : MemLp id 2 μ₀) {a : ℝ} (ha : 0 < a) {l : ℝ → ℝ}
    (htail : ∀ R > 0, tailSecondMoment (μ₀ ∗ gaussianReal 0 a.toNNReal) R ≤ l R) :
    centeredSmoothedWeightedL1 h2₀ ha ∈ closedSmoothedTailClass a l := by
  set P₀ := μ₀.map (· - ∫ x, x ∂μ₀)
  have _ : IsProbabilityMeasure P₀ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_sub_const _).aemeasurable).mpr inferInstance
  refine subset_closedSmoothedTailClass a l
    (smoothedPDFWeightedL1_mem_smoothedTailClass P₀ (memLp_id_two_map_sub_const h2₀ _)
      (integral_id_map_sub_const h2₀) ha fun R hR ↦ ?_)
  dsimp only [P₀]
  rw [← conv_gaussianReal_map_sub_const,
    show (fun x : ℝ ↦ x - ∫ z, z ∂μ₀) = fun x : ℝ ↦ x + (-(∫ z, z ∂μ₀)) from
      funext fun x ↦ sub_eq_add_neg x _,
    tailSecondMoment_map_add_const (memLp_id_two_conv_gaussianReal h2₀ a.toNNReal)]
  exact htail R hR

/-- Helper `one_le_condVariance_mul_condLocationFisherInfo` for conditional Gaussian smoothing. -/
lemma one_le_condVariance_mul_condLocationFisherInfo {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ : Kernel 𝓨 ℝ) {ν : Measure 𝓨} [IsProbabilityMeasure ν]
    (hvar_int : Integrable (fun y ↦ Var[id; κ y]) ν)
    (hJ_int : Integrable (fun y ↦ (locationFisherInfo (κ y)).toReal) ν)
    (hcr : ∀ᵐ y ∂ν, 1 ≤ (locationFisherInfo (κ y)).toReal * Var[id; κ y]) :
    1 ≤ condVariance κ ν * condLocationFisherInfo κ ν := by
  set V := condVariance κ ν
  set J := condLocationFisherInfo κ ν
  have hV_nn : 0 ≤ V := integral_nonneg fun _ ↦ variance_nonneg _ _
  have hJ_nn : 0 ≤ J := integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
  have htwo_le (t : ℝ) (ht : 0 < t) : 2 ≤ t * J + t⁻¹ * V := by
    have hae : ∀ᵐ y ∂ν, (2 : ℝ) ≤ t * (locationFisherInfo (κ y)).toReal + t⁻¹ * Var[id; κ y] := by
      filter_upwards [hcr] with y hy
      have hJ_y : 0 ≤ (locationFisherInfo (κ y)).toReal := ENNReal.toReal_nonneg
      have hV_y : 0 ≤ Var[id; κ y] := variance_nonneg _ _
      have h1 : (1 : ℝ) ≤ Real.sqrt ((locationFisherInfo (κ y)).toReal * Var[id; κ y]) := by
        simpa using Real.sqrt_le_sqrt hy
      have hsq : 0 ≤ (Real.sqrt (t * (locationFisherInfo (κ y)).toReal) -
          Real.sqrt (t⁻¹ * Var[id; κ y])) ^ 2 := sq_nonneg _
      have hmul_rt : Real.sqrt (t * (locationFisherInfo (κ y)).toReal) *
          Real.sqrt (t⁻¹ * Var[id; κ y]) =
          Real.sqrt ((locationFisherInfo (κ y)).toReal * Var[id; κ y]) := by
        rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [ht.ne']
      rw [sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
      linarith
    have hm := integral_mono_ae (integrable_const (2 : ℝ))
      ((hJ_int.const_mul t).add (hvar_int.const_mul t⁻¹)) hae
    dsimp only [Pi.add_apply] at hm
    rwa [integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_add (hJ_int.const_mul t) (hvar_int.const_mul t⁻¹),
      integral_const_mul, integral_const_mul] at hm
  have hJ_pos : 0 < J := hJ_nn.lt_of_ne' fun h0 ↦ by
    have h := htwo_le (V + 1) (by linarith)
    rw [h0, mul_zero, zero_add] at h
    linarith [(le_inv_mul_iff₀ (by linarith : 0 < V + 1)).mp h]
  have hV_pos : 0 < V := hV_nn.lt_of_ne' fun h0 ↦ by
    have h := htwo_le ((J + 1)⁻¹) (by positivity)
    rw [h0, mul_zero, add_zero] at h
    linarith [(le_inv_mul_iff₀ (by linarith : 0 < J + 1)).mp h]
  have h2 := htwo_le (Real.sqrt (V / J)) (Real.sqrt_pos.mpr (div_pos hV_pos hJ_pos))
  have ht1 : Real.sqrt (V / J) * J = Real.sqrt (V * J) := by
    rw [Real.sqrt_div hV_nn, Real.sqrt_mul hV_nn, div_mul_eq_mul_div, mul_div_assoc, Real.div_sqrt]
  have ht2 : (Real.sqrt (V / J))⁻¹ * V = Real.sqrt (V * J) := by
    rw [Real.sqrt_div hV_nn, inv_div, Real.sqrt_mul hV_nn, div_mul_eq_mul_div, mul_div_assoc,
      Real.div_sqrt, mul_comm]
  rw [ht1, ht2] at h2
  have hsq := pow_le_pow_left₀ zero_le_one (by linarith : (1 : ℝ) ≤ Real.sqrt (V * J)) 2
  rwa [one_pow, Real.sq_sqrt (mul_nonneg hV_nn hJ_nn)] at hsq

/-- Helper `scaledConvEntropyGap` for conditional Gaussian smoothing. -/
noncomputable def scaledConvEntropyGap (lam : ℝ) (pq : WeightedL1 × WeightedL1) : ℝ :=
  (diffEntropy (scaledConv (measureOfL1 (weightedL1ToL1 pq.1))
      (measureOfL1 (weightedL1ToL1 pq.2)) lam)).toReal -
    (lam ^ 2 * diffEntropyOfWeightedL1 pq.1 + (1 - lam ^ 2) * diffEntropyOfWeightedL1 pq.2)

/-- Helper `scaledConvEntropyGap_centeredSmoothedWeightedL1` for conditional Gaussian smoothing. -/
lemma scaledConvEntropyGap_centeredSmoothedWeightedL1 {μ₀₁ μ₀₂ : Measure ℝ}
    [IsProbabilityMeasure μ₀₁] [IsProbabilityMeasure μ₀₂]
    (h2₁ : MemLp id 2 μ₀₁) (h2₂ : MemLp id 2 μ₀₂) {a : ℝ} (ha : 0 < a) (lam : ℝ) :
    scaledConvEntropyGap lam
        (centeredSmoothedWeightedL1 h2₁ ha, centeredSmoothedWeightedL1 h2₂ ha) =
      (diffEntropy (scaledConv (μ₀₁ ∗ gaussianReal 0 a.toNNReal)
        (μ₀₂ ∗ gaussianReal 0 a.toNNReal) lam)).toReal -
      (lam ^ 2 * (diffEntropy (μ₀₁ ∗ gaussianReal 0 a.toNNReal)).toReal +
        (1 - lam ^ 2) * (diffEntropy (μ₀₂ ∗ gaussianReal 0 a.toNNReal)).toReal) := by
  rw [scaledConvEntropyGap,
    measureOfL1_centeredSmoothedWeightedL1 h2₁ ha,
    measureOfL1_centeredSmoothedWeightedL1 h2₂ ha,
    diffEntropyOfWeightedL1_centeredSmoothedWeightedL1 h2₁ ha,
    diffEntropyOfWeightedL1_centeredSmoothedWeightedL1 h2₂ ha,
    scaledConv_map_sub_const,
    show (fun x : ℝ ↦ x - (lam * ∫ z, z ∂μ₀₁ + Real.sqrt (1 - lam ^ 2) * ∫ z, z ∂μ₀₂)) =
      fun x : ℝ ↦ x + (-(lam * ∫ z, z ∂μ₀₁ + Real.sqrt (1 - lam ^ 2) * ∫ z, z ∂μ₀₂)) from
      funext fun x ↦ sub_eq_add_neg x _,
    diffEntropy_map_add_const]

private lemma mem_closedSmoothedTailClass_repr {a : ℝ} (ha : 0 < a) {l : ℝ → ℝ}
    (hl : Tendsto l atTop (𝓝 0)) {p : WeightedL1} (hp : p ∈ closedSmoothedTailClass a l) :
    ∃ P₀ : Measure ℝ, IsProbabilityMeasure P₀ ∧ MemLp id 2 P₀ ∧
      ∫ x, x ∂P₀ = 0 ∧ measureOfL1 (weightedL1ToL1 p) = P₀ ∗ gaussianReal 0 a.toNNReal ∧
      (p : ℝ → ℝ) =ᵐ[volume] gaussianSmoothedPDF P₀ a := by
  obtain ⟨P₀, hprob, h2, hm, _, hae⟩ := mem_smoothedTailClass_iff.mp
    (closedSmoothedTailClass_eq_smoothedTailClass ha hl ▸ hp)
  let _ := hprob
  exact ⟨P₀, hprob, h2, hm, measureOfL1_smoothedPDF hae ha, hae⟩

private lemma varOfWeightedL1_pos_on_closedSmoothedTailClass {a : ℝ} (ha : 0 < a)
    {l : ℝ → ℝ} (hl : Tendsto l atTop (𝓝 0)) {p : WeightedL1}
    (hp : p ∈ closedSmoothedTailClass a l) : 0 < varOfWeightedL1 p := by
  obtain ⟨P₀, hprob, h2, hm, _, hae⟩ := mem_closedSmoothedTailClass_repr ha hl hp
  let _ := hprob
  rw [varOfWeightedL1_eq_variance_of_ae_eq_smoothedPDF h2 hm ha hae,
    variance_id_conv_gaussianReal_eq h2 ha]
  linarith [variance_nonneg id P₀]

private lemma scaledConvEntropyGap_nonneg_on_closedSmoothedTailClass {a : ℝ} (ha : 0 < a)
    {l : ℝ → ℝ} (hl : Tendsto l atTop (𝓝 0)) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {pq : WeightedL1 × WeightedL1}
    (hpq : pq ∈ closedSmoothedTailClass a l ×ˢ closedSmoothedTailClass a l) :
    0 ≤ scaledConvEntropyGap lam pq := by
  obtain ⟨P₀, hprobP, h2P, _, hmp, _⟩ := mem_closedSmoothedTailClass_repr ha hl hpq.1
  obtain ⟨Q₀, hprobQ, h2Q, _, hmq, _⟩ := mem_closedSmoothedTailClass_repr ha hl hpq.2
  let _ := hprobP; let _ := hprobQ
  have ha_ne : a.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ha).ne'
  rw [scaledConvEntropyGap, diffEntropyOfWeightedL1_def, diffEntropyOfWeightedL1_def, hmp, hmq]
  have hjump := toReal_entropy_jump_inequality
    (memLp_id_two_conv_gaussianReal h2P a.toNNReal)
    (memLp_id_two_conv_gaussianReal h2Q a.toNNReal)
    (bot_lt_iff_ne_bot.mpr ((hasLocationScore_gaussianSmoothedScore P₀ ha_ne).diffEntropy_ne_bot
      (memLp_id_two_conv_gaussianReal h2P a.toNNReal)))
    (bot_lt_iff_ne_bot.mpr ((hasLocationScore_gaussianSmoothedScore Q₀ ha_ne).diffEntropy_ne_bot
      (memLp_id_two_conv_gaussianReal h2Q a.toNNReal))) hlam
  linarith

/-- Helper `scaledConvEntropyGap_eq_zero_props` for conditional Gaussian smoothing. -/
lemma scaledConvEntropyGap_eq_zero_props {a : ℝ} (ha : 0 < a) {l : ℝ → ℝ}
    (hl : Tendsto l atTop (𝓝 0)) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {pq : WeightedL1 × WeightedL1}
    (hpq : pq ∈ closedSmoothedTailClass a l ×ˢ closedSmoothedTailClass a l)
    (hzero : scaledConvEntropyGap lam pq = 0) :
    2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * varOfWeightedL1 pq.1) -
      diffEntropyOfWeightedL1 pq.1 = 0 ∧
      varOfWeightedL1 pq.1 = varOfWeightedL1 pq.2 := by
  obtain ⟨P₀, hprobP, h2P, hmP, hmp, haeP⟩ := mem_closedSmoothedTailClass_repr ha hl hpq.1
  obtain ⟨Q₀, hprobQ, h2Q, hmQ, hmq, haeQ⟩ := mem_closedSmoothedTailClass_repr ha hl hpq.2
  let _ := hprobP; let _ := hprobQ
  have ha_ne : a.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ha).ne'
  set μ := P₀ ∗ gaussianReal 0 a.toNNReal
  set ν := Q₀ ∗ gaussianReal 0 a.toNNReal
  have h2μ : MemLp id 2 μ := memLp_id_two_conv_gaussianReal h2P a.toNNReal
  have h2ν : MemLp id 2 ν := memLp_id_two_conv_gaussianReal h2Q a.toNNReal
  have hmμ : ∫ x, x ∂μ = 0 := (integral_id_conv_gaussianReal_eq h2P a.toNNReal).trans hmP
  have hmν : ∫ x, x ∂ν = 0 := (integral_id_conv_gaussianReal_eq h2Q a.toNNReal).trans hmQ
  have hsμ := hasLocationScore_gaussianSmoothedScore P₀ ha_ne
  have hsν := hasLocationScore_gaussianSmoothedScore Q₀ ha_ne
  have hμ_bot : ⊥ < diffEntropy μ := bot_lt_iff_ne_bot.mpr (hsμ.diffEntropy_ne_bot h2μ)
  have hν_bot : ⊥ < diffEntropy ν := bot_lt_iff_ne_bot.mpr (hsν.diffEntropy_ne_bot h2ν)
  have hsc_2 : MemLp id 2 (scaledConv μ ν lam) := memLp_id_two_scaledConv h2μ h2ν lam
  have hsc_bot : ⊥ < diffEntropy (scaledConv μ ν lam) := by
    have hlt : ⊥ < ((lam ^ 2 : ℝ) : EReal) * diffEntropy μ +
        ((1 - lam ^ 2 : ℝ) : EReal) * diffEntropy ν := by
      rw [← EReal.coe_toReal (hsμ.diffEntropy_ne_top h2μ) hμ_bot.ne',
        ← EReal.coe_toReal (hsν.diffEntropy_ne_top h2ν) hν_bot.ne',
        ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
      exact EReal.bot_lt_coe _
    exact hlt.trans_le (entropy_jump_inequality h2μ h2ν hμ_bot hν_bot ⟨hlam0.le, hlam1.le⟩)
  have heq_ereal : diffEntropy (scaledConv μ ν lam) =
      ((lam ^ 2 : ℝ) : EReal) * diffEntropy μ +
        ((1 - lam ^ 2 : ℝ) : EReal) * diffEntropy ν := by
    rw [scaledConvEntropyGap, diffEntropyOfWeightedL1_def, diffEntropyOfWeightedL1_def,
      hmp, hmq] at hzero
    rw [← EReal.coe_toReal (diffEntropy_ne_top_of_memLp_two hsc_2) hsc_bot.ne',
      ← EReal.coe_toReal (hsμ.diffEntropy_ne_top h2μ) hμ_bot.ne',
      ← EReal.coe_toReal (hsν.diffEntropy_ne_top h2ν) hν_bot.ne',
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    linarith
  obtain ⟨v, hv, hμ_eq, hν_eq⟩ := (scaledConv_diffEntropy_eq_iff_gaussianReal_same_var
    h2μ h2ν hmμ hmν hμ_bot hν_bot hlam0 hlam1).mp heq_ereal
  have hvar_p : varOfWeightedL1 pq.1 = (v : ℝ) := by
    rw [varOfWeightedL1_eq_variance_of_ae_eq_smoothedPDF h2P hmP ha haeP,
      show P₀ ∗ gaussianReal 0 a.toNNReal = μ from rfl, hμ_eq, variance_id_gaussianReal]
  have hvar_q : varOfWeightedL1 pq.2 = (v : ℝ) := by
    rw [varOfWeightedL1_eq_variance_of_ae_eq_smoothedPDF h2Q hmQ ha haeQ,
      show Q₀ ∗ gaussianReal 0 a.toNNReal = ν from rfl, hν_eq, variance_id_gaussianReal]
  refine ⟨?_, by linarith⟩
  rw [diffEntropyOfWeightedL1_def, hmp, hμ_eq, hvar_p, diffEntropy_gaussianReal 0 hv,
    EReal.toReal_coe]
  ring

/-- Helper `weightedL1KLGap` for conditional Gaussian smoothing. -/
@[expose] noncomputable def weightedL1KLGap (p : WeightedL1) : ℝ :=
  2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * varOfWeightedL1 p) - diffEntropyOfWeightedL1 p

/-- Definitional unfolding of `Papers.«arxiv-2608.30579».weightedL1KLGap`. -/
lemma weightedL1KLGap_def (p : WeightedL1) :
    weightedL1KLGap p =
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * varOfWeightedL1 p) -
        diffEntropyOfWeightedL1 p := rfl

private lemma continuousOn_weightedL1KLGap {a : ℝ} (ha : 0 < a) {l : ℝ → ℝ}
    (hl : Tendsto l atTop (𝓝 0)) :
    ContinuousOn weightedL1KLGap (closedSmoothedTailClass a l) := by
  refine ContinuousOn.sub ?_ (continuousOn_diffEntropyOfWeightedL1 ha hl)
  refine ContinuousOn.const_mul ?_ 2⁻¹
  refine ContinuousOn.log (ContinuousOn.mul continuousOn_const
    continuous_varOfWeightedL1.continuousOn) fun p hp ↦ ?_
  exact (mul_pos (by positivity) (varOfWeightedL1_pos_on_closedSmoothedTailClass ha hl hp)).ne'

/-- Helper `exists_pos_min_scaledConvEntropyGap_of_isCompact` for conditional Gaussian smoothing. -/
lemma exists_pos_min_scaledConvEntropyGap_of_isCompact {a : ℝ} (ha : 0 < a)
    {l : ℝ → ℝ} (hl : Tendsto l atTop (𝓝 0)) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {K : Set (WeightedL1 × WeightedL1)} (hK_comp : IsCompact K)
    (hK_sub : K ⊆ closedSmoothedTailClass a l ×ˢ closedSmoothedTailClass a l)
    (hK_ne_zero : ∀ pq ∈ K, scaledConvEntropyGap lam pq ≠ 0) :
    ∃ γ > 0, ∀ pq ∈ K, γ ≤ scaledConvEntropyGap lam pq := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨1, one_pos, fun _ h ↦ False.elim h⟩
  have hcont : ContinuousOn (scaledConvEntropyGap lam) K := by
    have h1 := (continuousOn_scaledConv_diffEntropyOfWeightedL1 ha hl
      ⟨by linarith, by linarith⟩).mono hK_sub
    have h2 := ((continuousOn_diffEntropyOfWeightedL1 ha hl).comp continuousOn_fst
      fun _ hpq ↦ (hK_sub hpq).1).const_mul (lam ^ 2)
    have h3 := ((continuousOn_diffEntropyOfWeightedL1 ha hl).comp continuousOn_snd
      fun _ hpq ↦ (hK_sub hpq).2).const_mul (1 - lam ^ 2)
    exact h1.sub (h2.add h3)
  obtain ⟨pq₀, hpq₀, hmin⟩ := hK_comp.exists_isMinOn hK_ne hcont
  have hpos : 0 < scaledConvEntropyGap lam pq₀ :=
    lt_of_le_of_ne (scaledConvEntropyGap_nonneg_on_closedSmoothedTailClass ha hl
      ⟨hlam0.le, hlam1.le⟩ (hK_sub hpq₀)) (hK_ne_zero pq₀ hpq₀).symm
  exact ⟨scaledConvEntropyGap lam pq₀, hpos, fun pq hpq ↦ hmin hpq⟩

private lemma lintegral_diffEntropy_toENNReal_lt_top {𝓨 : Type*} [MeasurableSpace 𝓨]
    (η : Kernel 𝓨 ℝ) [IsMarkovKernel η] {μ : Measure 𝓨} [IsProbabilityMeasure μ]
    (h2 : ∀ᵐ y ∂μ, MemLp id 2 (η y)) (hvar_int : Integrable (fun y ↦ Var[id; η y]) μ) :
    ∫⁻ y, (diffEntropy (η y)).toENNReal ∂μ < ∞ := by
  have hae_le : (fun y ↦ diffEntropy (η y)) ≤ᵐ[μ]
      fun y ↦ ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (Var[id; η y] + 1)) : ℝ) : EReal) := by
    filter_upwards [h2] with y hy
    exact diffEntropy_le_of_variance_le hy (by linarith [variance_nonneg id (η y)]) (by linarith)
  have hint_ub : Integrable (fun y ↦ 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 *
      (Var[id; η y] + 1))) μ := by
    refine ((hvar_int.add (integrable_const (1 : ℝ))).add
      (integrable_const |Real.log (2 * Real.pi * Real.exp 1)|)).const_mul 2⁻¹ |>.mono'
      ((Real.measurable_log.comp (measurable_const.mul
        ((measurable_condVariance η).add measurable_const))).const_mul 2⁻¹).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    have hv_nn : 0 ≤ Var[id; η y] := variance_nonneg id (η y)
    have hlog_nn : 0 ≤ Real.log (Var[id; η y] + 1) := Real.log_nonneg (by linarith)
    have hlog_le : Real.log (Var[id; η y] + 1) ≤ Var[id; η y] := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < Var[id; η y] + 1)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹),
      Real.log_mul (by positivity) (by positivity)]
    have habs_add :=
      abs_add_le (Real.log (2 * Real.pi * Real.exp 1)) (Real.log (Var[id; η y] + 1))
    rw [abs_of_nonneg hlog_nn] at habs_add
    dsimp only [Pi.add_apply]; nlinarith
  have hle_enn : (fun y ↦ (diffEntropy (η y)).toENNReal) ≤ᵐ[μ]
      fun y ↦ ENNReal.ofReal |2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 *
        (Var[id; η y] + 1))| := by
    filter_upwards [hae_le] with y hy
    induction h : diffEntropy (η y) using EReal.rec with
    | bot => simp
    | top => rw [h] at hy; exact absurd hy (EReal.coe_lt_top _).not_ge
    | coe r =>
      rw [h] at hy
      have hr : r ≤ 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (Var[id; η y] + 1)) :=
        EReal.coe_le_coe_iff.mp hy
      rcases le_total 0 r with hr0 | hr0
      · rw [← EReal.coe_ennreal_le_coe_ennreal_iff,
          EReal.coe_toENNReal (EReal.coe_nonneg.mpr hr0),
          EReal.coe_ennreal_ofReal, max_eq_left (abs_nonneg _), EReal.coe_le_coe_iff]
        exact hr.trans (le_abs_self _)
      · rw [EReal.toENNReal_eq_zero_iff.mpr (EReal.coe_nonpos.mpr hr0)]
        exact zero_le
  exact (lintegral_mono_ae hle_enn).trans_lt hint_ub.norm.lintegral_lt_top

/-- Helper `integrable_tailSecondMoment_of_integrable_variance`
for conditional Gaussian smoothing. -/
lemma integrable_tailSecondMoment_of_integrable_variance {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ] {ν : Measure 𝓨}
    (hvar_int : Integrable (fun y ↦ Var[id; κ y]) ν) (R : ℝ) :
    Integrable (fun y ↦ tailSecondMoment (κ y) R) ν := by
  refine hvar_int.mono' (measurable_condTailSecondMoment κ R).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (tailSecondMoment_nonneg _ _)]
  by_cases h2 : MemLp id 2 (κ y)
  · exact (antitone_tailSecondMoment h2 (min_le_left R 0)).trans_eq
      (tailSecondMoment_of_nonpos (min_le_right R 0))
  · rw [tailSecondMoment_def]
    have hundef : ∫ x in {x : ℝ | R ≤ |x - ∫ z, z ∂(κ y)|},
        (x - ∫ z, z ∂(κ y)) ^ 2 ∂(κ y) = 0 := by
      refine integral_undef fun hint ↦ h2 ?_
      let S : Set ℝ := {x : ℝ | R ≤ |x - ∫ z, z ∂(κ y)|}
      have hS : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
      have hcompl : IntegrableOn (fun x : ℝ ↦ (x - ∫ z, z ∂(κ y)) ^ 2) Sᶜ (κ y) := by
        refine (integrable_const (R ^ 2)).integrableOn.mono'
          ((measurable_id.sub measurable_const).pow_const 2).aestronglyMeasurable
          ((ae_restrict_iff' hS.compl).mpr (ae_of_all _ fun x hx ↦ ?_))
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (not_le.mp hx).le 2
      have hsq : Integrable (fun x : ℝ ↦ (x - ∫ z, z ∂(κ y)) ^ 2) (κ y) := by
        rw [← integrableOn_univ, ← union_compl_self S]
        exact integrableOn_union.mpr ⟨hint, hcompl⟩
      have hid : MemLp (fun x : ℝ ↦ (x - ∫ z, z ∂(κ y)) + ∫ z, z ∂(κ y)) 2 (κ y) :=
        ((memLp_two_iff_integrable_sq
          (measurable_id.sub measurable_const).aestronglyMeasurable).mpr hsq).add
          (memLp_const _)
      rwa [show (fun x : ℝ ↦ (x - ∫ z, z ∂(κ y)) + ∫ z, z ∂(κ y)) = id from
        funext fun x ↦ sub_add_cancel x _] at hid
    rw [hundef]; exact variance_nonneg _ _

/-- Helper `ae_klDiv_gaussianReal_eq_entropy_gap` for conditional Gaussian smoothing. -/
lemma ae_klDiv_gaussianReal_eq_entropy_gap {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ₀ κ : Kernel 𝓨 ℝ) [∀ y, IsProbabilityMeasure (κ₀ y)] [∀ y, IsProbabilityMeasure (κ y)]
    {ν : Measure 𝓨} {a : ℝ} (ha : 0 < a)
    (hκ_ae : κ =ᵐ[ν] fun y ↦ κ₀ y ∗ gaussianReal 0 a.toNNReal)
    (h2₀ : ∀ᵐ y ∂ν, MemLp id 2 (κ₀ y)) :
    ∀ᵐ y ∂ν,
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * Var[id; κ y]) - (diffEntropy (κ y)).toReal =
        (klDiv (κ y) (gaussianReal (∫ x, x ∂(κ y)) (Var[id; κ y]).toNNReal)).toReal := by
  have ha_ne : a.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ha).ne'
  filter_upwards [hκ_ae, h2₀] with y hκ hy₀
  have h2κ : MemLp id 2 (κ y) := by rw [hκ]; exact memLp_id_two_conv_gaussianReal hy₀ a.toNNReal
  have hscore_y : ∃ ρ, HasLocationScore (κ y) ρ := by
    rw [hκ]; exact ⟨_, hasLocationScore_gaussianSmoothedScore (κ₀ y) ha_ne⟩
  obtain ⟨_, hs⟩ := hscore_y
  have hb_y : ⊥ < diffEntropy (κ y) := bot_lt_iff_ne_bot.mpr (hs.diffEntropy_ne_bot h2κ)
  have ht_y : diffEntropy (κ y) < ⊤ := lt_top_iff_ne_top.mpr (hs.diffEntropy_ne_top h2κ)
  have hv_pos : 0 < Var[id; κ y] := by
    rw [hκ, variance_id_conv_gaussianReal_eq hy₀ ha]; linarith [variance_nonneg id (κ₀ y)]
  have hpyth := diffEntropy_eq_gaussian_sub_klDiv h2κ hv_pos
  have hD_ne : klDiv (κ y) (gaussianReal (∫ x, x ∂(κ y)) (Var[id; κ y]).toNNReal) ≠ ∞ := by
    intro hinf; rw [hinf, EReal.coe_ennreal_top, EReal.sub_top] at hpyth; exact hb_y.ne hpyth.symm
  rw [← EReal.coe_toReal ht_y.ne hb_y.ne', ← EReal.coe_ennreal_toReal hD_ne, ← EReal.coe_sub,
    EReal.coe_eq_coe_iff] at hpyth
  linarith

/-- Helper `ae_memLp_id_two_of_ae_conv_gaussianReal` for conditional Gaussian smoothing. -/
lemma ae_memLp_id_two_of_ae_conv_gaussianReal {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ₀ κ : Kernel 𝓨 ℝ) [∀ y, IsProbabilityMeasure (κ₀ y)] {ν : Measure 𝓨} {a : ℝ}
    (hκ_ae : κ =ᵐ[ν] fun y ↦ κ₀ y ∗ gaussianReal 0 a.toNNReal)
    (h2₀ : ∀ᵐ y ∂ν, MemLp id 2 (κ₀ y)) : ∀ᵐ y ∂ν, MemLp id 2 (κ y) := by
  filter_upwards [hκ_ae, h2₀] with y hκ hy₀
  have _ := ‹∀ y, IsProbabilityMeasure (κ₀ y)› y
  rw [hκ]; exact memLp_id_two_conv_gaussianReal hy₀ a.toNNReal

/-- Helper `isClosed_preimage_weightedL1KLGap_proj` for conditional Gaussian smoothing. -/
lemma isClosed_preimage_weightedL1KLGap_proj {a : ℝ} (ha : 0 < a) {l : ℝ → ℝ}
    (hl : Tendsto l atTop (𝓝 0)) {proj : WeightedL1 × WeightedL1 → WeightedL1}
    (hproj : ContinuousOn proj (closedSmoothedTailClass a l ×ˢ closedSmoothedTailClass a l))
    (hmem : ∀ pq ∈ closedSmoothedTailClass a l ×ˢ closedSmoothedTailClass a l,
      proj pq ∈ closedSmoothedTailClass a l)
    {S : Set ℝ} (hS : IsClosed S) :
    IsClosed {x : closedSmoothedTailClass a l ×ˢ closedSmoothedTailClass a l |
      weightedL1KLGap (proj x.1) ∈ S} :=
  hS.preimage (continuousOn_iff_continuous_domRestrict.mp
    ((continuousOn_weightedL1KLGap ha hl).comp hproj hmem))

/-- Helper `isCompact_closedSmoothedTailClass_prod_subset` for conditional Gaussian smoothing. -/
lemma isCompact_closedSmoothedTailClass_prod_subset {a : ℝ} (ha : 0 < a) {l : ℝ → ℝ}
    (hl : Tendsto l atTop (𝓝 0)) {P : WeightedL1 × WeightedL1 → Prop}
    (hclosed : IsClosed
      {x : closedSmoothedTailClass a l ×ˢ closedSmoothedTailClass a l | P x.1}) :
    IsCompact {pq ∈ closedSmoothedTailClass a l ×ˢ closedSmoothedTailClass a l | P pq} := by
  have hprod_comp : IsCompact (closedSmoothedTailClass a l ×ˢ closedSmoothedTailClass a l) :=
    (isCompact_closedSmoothedTailClass ha hl).prod (isCompact_closedSmoothedTailClass ha hl)
  have heq : {pq ∈ closedSmoothedTailClass a l ×ˢ closedSmoothedTailClass a l | P pq} =
      Subtype.val '' {x : closedSmoothedTailClass a l ×ˢ closedSmoothedTailClass a l | P x.1} := by
    ext pq
    exact ⟨fun ⟨hpq, hP⟩ ↦ ⟨⟨pq, hpq⟩, hP, rfl⟩,
      fun ⟨⟨pq', hpq⟩, hP, h_eq⟩ ↦ by subst h_eq; exact ⟨hpq, hP⟩⟩
  rw [heq]
  exact (isCompact_iff_isCompact_univ.mp hprod_comp |>.of_isClosed_subset
    hclosed (subset_univ _)).image continuous_subtype_val

/-- Helper `condScaledConvEntropyGap_eq_integral` for conditional Gaussian smoothing. -/
lemma condScaledConvEntropyGap_eq_integral {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ] {ν : Measure 𝓨} [IsProbabilityMeasure ν]
    (h2_κ : ∀ᵐ y ∂ν, MemLp id 2 (κ y)) (hvar_int : Integrable (fun y ↦ Var[id; κ y]) ν)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hbot : ⊥ < condDiffEntropy κ ν) :
    ∃ (_ : ∀ᵐ y ∂ν, ⊥ < diffEntropy (κ y) ∧ diffEntropy (κ y) < ⊤)
      (_ : Integrable (fun y ↦ (diffEntropy (κ y)).toReal) ν)
      (_ : Integrable (fun yy : 𝓨 × 𝓨 ↦
        (diffEntropy (scaledConv (κ yy.1) (κ yy.2) lam)).toReal) (ν.prod ν)),
    (∀ᵐ yy ∂(ν.prod ν),
      0 ≤ (diffEntropy (scaledConv (κ yy.1) (κ yy.2) lam)).toReal -
        (lam ^ 2 * (diffEntropy (κ yy.1)).toReal +
          (1 - lam ^ 2) * (diffEntropy (κ yy.2)).toReal)) ∧
    (erealExpect (fun yy : 𝓨 × 𝓨 ↦
        diffEntropy (scaledConv (κ yy.1) (κ yy.2) lam)) (ν.prod ν)).toReal -
      (condDiffEntropy κ ν).toReal =
    ∫ yy : 𝓨 × 𝓨,
      ((diffEntropy (scaledConv (κ yy.1) (κ yy.2) lam)).toReal -
        (lam ^ 2 * (diffEntropy (κ yy.1)).toReal +
          (1 - lam ^ 2) * (diffEntropy (κ yy.2)).toReal)) ∂(ν.prod ν) := by
  obtain ⟨hae_fin, hint_h, heq_h⟩ := integrable_toReal_and_erealExpect_eq_of_bot_lt
    (aemeasurable_diffEntropy_kernel κ h2_κ)
    (lintegral_diffEntropy_toENNReal_lt_top κ h2_κ hvar_int) hbot
  let κ_prod : Kernel (𝓨 × 𝓨) ℝ :=
    ((Kernel.prodMkRight 𝓨 κ).prod (Kernel.prodMkLeft 𝓨 κ)).map
      (fun p : ℝ × ℝ ↦ lam * p.1 + Real.sqrt (1 - lam ^ 2) * p.2)
  have _ : IsMarkovKernel κ_prod := ⟨fun yy ↦ by
    rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply]; infer_instance⟩
  have hκ_prod_eq (yy : 𝓨 × 𝓨) : κ_prod yy = scaledConv (κ yy.1) (κ yy.2) lam := by
    rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.prodMkRight_apply,
      Kernel.prodMkLeft_apply, scaledConv_def, Measure.conv,
      Measure.map_prod_map _ _ (measurable_const_mul lam)
        (measurable_const_mul (Real.sqrt (1 - lam ^ 2))),
      Measure.map_map measurable_add
        ((measurable_const_mul lam).prodMap (measurable_const_mul (Real.sqrt (1 - lam ^ 2))))]
    rfl
  have hfst_ae : ∀ᵐ yy ∂(ν.prod ν),
      MemLp id 2 (κ yy.1) ∧ (⊥ < diffEntropy (κ yy.1) ∧ diffEntropy (κ yy.1) < ⊤) :=
    measurePreserving_fst.quasiMeasurePreserving.ae (h2_κ.and hae_fin)
  have hsnd_ae : ∀ᵐ yy ∂(ν.prod ν),
      MemLp id 2 (κ yy.2) ∧ (⊥ < diffEntropy (κ yy.2) ∧ diffEntropy (κ yy.2) < ⊤) :=
    measurePreserving_snd.quasiMeasurePreserving.ae (h2_κ.and hae_fin)
  have h2_prod : ∀ᵐ yy ∂(ν.prod ν), MemLp id 2 (κ_prod yy) := by
    filter_upwards [hfst_ae, hsnd_ae] with yy ⟨h2₁, _⟩ ⟨h2₂, _⟩
    rw [hκ_prod_eq]; exact memLp_id_two_scaledConv h2₁ h2₂ lam
  have hvar_prod_int : Integrable (fun yy : 𝓨 × 𝓨 ↦ Var[id; κ_prod yy]) (ν.prod ν) := by
    have hae_v : (fun yy : 𝓨 × 𝓨 ↦ Var[id; κ_prod yy]) =ᵐ[ν.prod ν]
        fun yy ↦ lam ^ 2 * Var[id; κ yy.1] + (1 - lam ^ 2) * Var[id; κ yy.2] := by
      filter_upwards [hfst_ae, hsnd_ae] with yy ⟨h2₁, _⟩ ⟨h2₂, _⟩
      rw [hκ_prod_eq]; exact variance_scaledConv h2₁ h2₂ ⟨by linarith, by linarith⟩
    exact (((hvar_int.comp_fst ν).const_mul (lam ^ 2)).add
      ((hvar_int.comp_snd ν).const_mul (1 - lam ^ 2))).congr hae_v.symm
  have hae_jump : ∀ᵐ yy ∂(ν.prod ν),
      ((lam ^ 2 * (diffEntropy (κ yy.1)).toReal +
        (1 - lam ^ 2) * (diffEntropy (κ yy.2)).toReal : ℝ) : EReal) ≤
      diffEntropy (κ_prod yy) := by
    filter_upwards [hfst_ae, hsnd_ae] with yy ⟨h2₁, hb₁, ht₁⟩ ⟨h2₂, hb₂, ht₂⟩
    rw [hκ_prod_eq, EReal.coe_add, EReal.coe_mul, EReal.coe_mul,
      EReal.coe_toReal ht₁.ne hb₁.ne', EReal.coe_toReal ht₂.ne hb₂.ne']
    exact entropy_jump_inequality h2₁ h2₂ hb₁ hb₂ ⟨hlam0.le, hlam1.le⟩
  have hint_comb : Integrable (fun yy : 𝓨 × 𝓨 ↦
      lam ^ 2 * (diffEntropy (κ yy.1)).toReal +
        (1 - lam ^ 2) * (diffEntropy (κ yy.2)).toReal) (ν.prod ν) :=
    ((hint_h.comp_fst ν).const_mul (lam ^ 2)).add
      ((hint_h.comp_snd ν).const_mul (1 - lam ^ 2))
  have hsc_bot : ⊥ < erealExpect (fun yy ↦ diffEntropy (κ_prod yy)) (ν.prod ν) := by
    have hgt : ⊥ < ((∫ yy, (lam ^ 2 * (diffEntropy (κ yy.1)).toReal +
        (1 - lam ^ 2) * (diffEntropy (κ yy.2)).toReal) ∂(ν.prod ν) : ℝ) : EReal) :=
      EReal.bot_lt_coe _
    exact hgt.trans_le (by
      rw [← erealExpect_coe_of_integrable hint_comb]
      exact erealExpect_mono_ae hae_jump)
  obtain ⟨_, hint_sc, heq_sc⟩ := integrable_toReal_and_erealExpect_eq_of_bot_lt
    (aemeasurable_diffEntropy_kernel κ_prod h2_prod)
    (lintegral_diffEntropy_toENNReal_lt_top κ_prod h2_prod hvar_prod_int) hsc_bot
  simp_rw [hκ_prod_eq] at hint_sc heq_sc
  have hae_nonneg : ∀ᵐ yy ∂(ν.prod ν),
      0 ≤ (diffEntropy (scaledConv (κ yy.1) (κ yy.2) lam)).toReal -
        (lam ^ 2 * (diffEntropy (κ yy.1)).toReal +
          (1 - lam ^ 2) * (diffEntropy (κ yy.2)).toReal) := by
    filter_upwards [hfst_ae, hsnd_ae] with yy ⟨h2₁, hb₁, _⟩ ⟨h2₂, hb₂, _⟩
    linarith [toReal_entropy_jump_inequality h2₁ h2₂ hb₁ hb₂ ⟨hlam0.le, hlam1.le⟩]
  have hcomb_int_eq : ∫ yy : 𝓨 × 𝓨,
      (lam ^ 2 * (diffEntropy (κ yy.1)).toReal +
        (1 - lam ^ 2) * (diffEntropy (κ yy.2)).toReal) ∂(ν.prod ν) =
      ∫ y, (diffEntropy (κ y)).toReal ∂ν := by
    have hfst_eq : ∫ a : 𝓨 × 𝓨, (diffEntropy (κ a.1)).toReal ∂(ν.prod ν) =
        ∫ y, (diffEntropy (κ y)).toReal ∂ν := by
      rw [integral_prod _ (hint_h.comp_fst ν)]; simp
    have hsnd_eq : ∫ a : 𝓨 × 𝓨, (diffEntropy (κ a.2)).toReal ∂(ν.prod ν) =
        ∫ y, (diffEntropy (κ y)).toReal ∂ν := by
      rw [integral_prod _ (hint_h.comp_snd ν)]; simp
    rw [integral_add ((hint_h.comp_fst ν).const_mul (lam ^ 2))
        ((hint_h.comp_snd ν).const_mul (1 - lam ^ 2)),
      integral_const_mul, integral_const_mul, hfst_eq, hsnd_eq]
    ring
  refine ⟨hae_fin, hint_h, hint_sc, hae_nonneg, ?_⟩
  rw [condDiffEntropy_def, heq_h, heq_sc, EReal.toReal_coe, EReal.toReal_coe,
    integral_sub hint_sc hint_comb, hcomb_int_eq]

/-- Helper `centeredSmoothedWeightedL1_mem_and_klGap` for conditional Gaussian smoothing. -/
lemma centeredSmoothedWeightedL1_mem_and_klGap {μ₀ μ : Measure ℝ}
    [IsProbabilityMeasure μ₀] (h2₀ : MemLp id 2 μ₀) {a : ℝ} (ha : 0 < a)
    {l : ℝ → ℝ} (hμ : μ = μ₀ ∗ gaussianReal 0 a.toNNReal)
    (htail : ∀ R > 0, tailSecondMoment μ R ≤ l R)
    (hkl : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * Var[id; μ]) -
      (diffEntropy μ).toReal =
      (klDiv μ (gaussianReal (∫ x, x ∂μ) (Var[id; μ]).toNNReal)).toReal) :
    centeredSmoothedWeightedL1 h2₀ ha ∈ closedSmoothedTailClass a l ∧
      weightedL1KLGap (centeredSmoothedWeightedL1 h2₀ ha) =
        (klDiv μ (gaussianReal (∫ x, x ∂μ) (Var[id; μ]).toNNReal)).toReal := by
  refine ⟨centeredSmoothedWeightedL1_mem_closedSmoothedTailClass h2₀ ha fun R hR ↦
    hμ ▸ htail R hR, ?_⟩
  dsimp only [weightedL1KLGap]
  rw [varOfWeightedL1_centeredSmoothedWeightedL1 h2₀ ha,
    diffEntropyOfWeightedL1_centeredSmoothedWeightedL1 h2₀ ha, ← hμ, hkl]

/-- Helper `mul_measureReal_le_condScaledConvEntropyGap` for conditional Gaussian smoothing. -/
lemma mul_measureReal_le_condScaledConvEntropyGap {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ : Kernel 𝓨 ℝ) {ν : Measure 𝓨} [IsProbabilityMeasure ν]
    {lam γ : ℝ} (hint_h : Integrable (fun y ↦ (diffEntropy (κ y)).toReal) ν)
    (hint_sc : Integrable (fun yy : 𝓨 × 𝓨 ↦
      (diffEntropy (scaledConv (κ yy.1) (κ yy.2) lam)).toReal) (ν.prod ν))
    (hgap_eq : (erealExpect (fun yy : 𝓨 × 𝓨 ↦
        diffEntropy (scaledConv (κ yy.1) (κ yy.2) lam)) (ν.prod ν)).toReal -
      (condDiffEntropy κ ν).toReal =
      ∫ yy : 𝓨 × 𝓨,
        ((diffEntropy (scaledConv (κ yy.1) (κ yy.2) lam)).toReal -
          (lam ^ 2 * (diffEntropy (κ yy.1)).toReal +
            (1 - lam ^ 2) * (diffEntropy (κ yy.2)).toReal)) ∂(ν.prod ν))
    {S : Set (𝓨 × 𝓨)} (hS : MeasurableSet S)
    (hae_ge : ∀ᵐ yy ∂(ν.prod ν), S.indicator (fun _ ↦ γ) yy ≤
      (diffEntropy (scaledConv (κ yy.1) (κ yy.2) lam)).toReal -
        (lam ^ 2 * (diffEntropy (κ yy.1)).toReal +
          (1 - lam ^ 2) * (diffEntropy (κ yy.2)).toReal)) :
    γ * (ν.prod ν).real S ≤
      (erealExpect (fun yy : 𝓨 × 𝓨 ↦
        diffEntropy (scaledConv (κ yy.1) (κ yy.2) lam)) (ν.prod ν)).toReal -
      (condDiffEntropy κ ν).toReal := by
  have hint_comb : Integrable (fun yy : 𝓨 × 𝓨 ↦
      lam ^ 2 * (diffEntropy (κ yy.1)).toReal +
        (1 - lam ^ 2) * (diffEntropy (κ yy.2)).toReal) (ν.prod ν) :=
    ((hint_h.comp_fst ν).const_mul (lam ^ 2)).add
      ((hint_h.comp_snd ν).const_mul (1 - lam ^ 2))
  rw [hgap_eq]
  calc γ * (ν.prod ν).real S
    _ = ∫ yy in S, γ ∂(ν.prod ν) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ = ∫ yy, S.indicator (fun _ ↦ γ) yy ∂(ν.prod ν) := (integral_indicator hS).symm
    _ ≤ ∫ yy, ((diffEntropy (scaledConv (κ yy.1) (κ yy.2) lam)).toReal -
          (lam ^ 2 * (diffEntropy (κ yy.1)).toReal +
            (1 - lam ^ 2) * (diffEntropy (κ yy.2)).toReal)) ∂(ν.prod ν) :=
        integral_mono_ae ((integrable_const γ).indicator hS) (hint_sc.sub hint_comb) hae_ge

end SmoothedKernelHelpers

end Papers.arxiv_2608_30579
