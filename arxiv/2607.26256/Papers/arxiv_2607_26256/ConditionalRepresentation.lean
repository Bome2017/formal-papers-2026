module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Cira E G Otiniano, Carolyne
   Brito, Enzo Brasil, "Conditional copula representations and extremal bounds for multivariate
   statistical functionals", arXiv:2607.26256, https://arxiv.org/abs/2607.26256. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Multivariate.Calculus
public import PaperLib.Probability.Kernel.CondDistribCalculus
public import Papers.arxiv_2607_26256.Defs

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Conditional Copula Representations of Expectations

This module formalizes the core quantile–copula representation and conditional copula
disintegration theorems of Section 2 (`\label{sect:2}`) of `arXiv:2607.26256` (*Conditional copula
representations and extremal bounds for multivariate statistical functionals*) under standard Lean
axioms:

* **Multivariate quantile–copula identity** (Eq. `\label{id-exp-cop}`, lines 240–248): for any
  probability measure `π` on `Fin d → ℝ` (or random vector `X : Ω → Fin d → ℝ` on `(Ω, P)`) with
  continuous (atomless) one-dimensional marginal laws `μ i`, pushing
  `(multivariateSklarCopula π).measure` forward along `u ↦ fun i ↦ (μ i).quantile (u i)` recovers
  `π`, yielding `∫ ω, g (X ω) ∂P = multivariateCopulaFunctional μ g (multivariateSklarCopula π)`.
* **Multivariate conditional copula disintegration tower** (lines 250–289): for `d = m + 1`
  (`m ≥ 1`), projecting `C.measure` onto the first `m` coordinates yields `C.marginalLast.measure`,
  and `multivariateCopulaFunctional μ g C` equals
  `∫ u, multivariateCondIntegrand μ g C u ∂C.marginalLast.measure`.
* **Bivariate conditional quantile / conditional copula tower**: via `Copula.measure_def` and
  Fubini's theorem (`MeasureTheory.integral_prod`), `copulaFunctional μ ν g C` disintegrates as
  `∫ u in (0 : ℝ)..1, bivariateCondIntegrand μ ν g C u`.

## Main declarations

* `Papers.«arxiv-2607.26256».map_cdf_eq_multivariateSklarCopula_measure`: probability integral
  transform `(U₁, ..., U_d) = (F₁(X₁), ..., F_d(X_d)) ~ C`.
* `Papers.«arxiv-2607.26256».map_quantile_multivariateSklarCopula`,
  `Papers.«arxiv-2607.26256».integral_eq_multivariateCopulaFunctional`: multivariate quantile–copula
  pushforward identity and expectation formula (Eq. `id-exp-cop`).
* `Papers.«arxiv-2607.26256».map_init_multivariateCopulaMeasure`,
  `Papers.«arxiv-2607.26256».multivariateCopulaFunctional_eq_integral_condIntegrand`,
  `Papers.«arxiv-2607.26256».integral_eq_integral_multivariateCondIntegrand`: multivariate
  conditional copula disintegration tower.
* `Papers.«arxiv-2607.26256».copulaFunctional_eq_integral_bivariateCondIntegrand`,
  `Papers.«arxiv-2607.26256».integral_eq_integral_bivariateCondIntegrand`: explicit bivariate
  conditional quantile tower via `Copula.measure_def` and `MeasureTheory.integral_prod`.

## Source correspondence

* Section 2 (`\label{sect:2}`), lines 178–185: `map_cdf_eq_multivariateSklarCopula_measure`.
* Section 2 (`\label{sect:2}`), Eq. (`\label{id-exp-cop}`), lines 240–248:
  `map_quantile_multivariateSklarCopula`, `integral_eq_multivariateCopulaFunctional`,
  `map_quantile_sklarCopula`, `integral_eq_copulaFunctional`.
* Section 2 (`\label{sect:2}`), lines 250–289: `map_init_multivariateCopulaMeasure`,
  `multivariateCopulaFunctional_eq_integral_condIntegrand`,
  `integral_eq_integral_multivariateCondIntegrand`,
  `copulaFunctional_eq_integral_bivariateCondIntegrand`,
  `integral_eq_integral_bivariateCondIntegrand`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2607_26256

private lemma measurable_coordQuantile {d : ℕ} (μ : Fin d → Measure ℝ) :
    Measurable (fun (u : Fin d → ℝ) (i : Fin d) ↦ (μ i).quantile (u i)) :=
  measurable_pi_iff.mpr fun i ↦ (Measure.measurable_quantile (μ i)).comp (measurable_pi_apply i)

private lemma measurable_pairQuantile (μ ν : Measure ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ (μ.quantile p.1, ν.quantile p.2)) :=
  ((Measure.measurable_quantile μ).comp measurable_fst).prodMk
    ((Measure.measurable_quantile ν).comp measurable_snd)

private lemma measurable_init (m : ℕ) :
    Measurable (Fin.init : (Fin (m + 1) → ℝ) → (Fin m → ℝ)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Fin.castSucc i)

private lemma measurable_snoc_pair (m : ℕ) :
    Measurable (fun z : (Fin m → ℝ) × ℝ ↦ (Fin.snoc z.1 z.2 : Fin (m + 1) → ℝ)) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  refine Fin.lastCases ?_ ?_ i
  · simpa using measurable_snd
  · intro j
    simpa [Function.comp_def] using (measurable_pi_apply j).comp measurable_fst

private lemma ae_mem_Ioo_copulaMeasure (C : Copula) :
    ∀ᵐ p ∂C.measure, p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : ∀ᵐ p ∂C.measure, p.1 ∈ Set.Ioo (0 : ℝ) 1 := by
    refine (ae_map_iff measurable_fst.aemeasurable measurableSet_Ioo).mp ?_
    change ∀ᵐ x ∂C.measure.fst, x ∈ Set.Ioo (0 : ℝ) 1
    rw [C.fst_measure]
    exact ae_mem_Ioo_unitUniformMeasure
  have h2 : ∀ᵐ p ∂C.measure, p.2 ∈ Set.Ioo (0 : ℝ) 1 := by
    refine (ae_map_iff measurable_snd.aemeasurable measurableSet_Ioo).mp ?_
    change ∀ᵐ x ∂C.measure.snd, x ∈ Set.Ioo (0 : ℝ) 1
    rw [C.snd_measure]
    exact ae_mem_Ioo_unitUniformMeasure
  exact h1.and h2

/-! ### 1. Probability Integral Transform and Quantile–Copula Identity -/

/-- **Probability integral transform**: if `π` is a Borel probability measure on `Fin d → ℝ`
(`d ≥ 1`) with continuous (atomless) one-dimensional marginals `πᵢ`, then pushing `π` forward
along `x ↦ fun i ↦ cdf πᵢ (x i)` yields `(multivariateSklarCopula π).measure`. -/
theorem map_cdf_eq_multivariateSklarCopula_measure {d : ℕ} [NeZero d]
    (π : Measure (Fin d → ℝ)) [IsProbabilityMeasure π]
    [∀ i : Fin d, NullSingletonClass (π.map (fun x ↦ x i))] :
    π.map (fun (x : Fin d → ℝ) (i : Fin d) ↦ cdf (π.map (fun y ↦ y i)) (x i)) =
      (multivariateSklarCopula π).measure := by
  let Φ : (Fin d → ℝ) → (Fin d → ℝ) := fun x i ↦ cdf (π.map (fun y ↦ y i)) (x i)
  have hΦ : Measurable Φ :=
    measurable_pi_iff.mpr fun i ↦ (monotone_cdf _).measurable.comp (measurable_pi_apply i)
  have hprob : IsProbabilityMeasure (π.map Φ) :=
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).mpr inferInstance
  rw [(multivariateSklarCopula π).eq_measure_iff_forall_Iic]
  intro u
  rw [map_measureReal_apply hΦ measurableSet_Iic, multivariateSklarCopula_apply]
  have hpos : ∀ᵐ x ∂π, ∀ i : Fin d, 0 < cdf (π.map (fun y ↦ y i)) (x i) := by
    refine ae_all_iff.mpr fun i ↦ ?_
    have hpi : IsProbabilityMeasure (π.map (fun y : Fin d → ℝ ↦ y i)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
    have h0 : π {x : Fin d → ℝ | cdf (π.map (fun y ↦ y i)) (x i) ≤ 0} = 0 := by
      have heq : {x : Fin d → ℝ | cdf (π.map (fun y ↦ y i)) (x i) ≤ 0} =
          (fun x : Fin d → ℝ ↦ x i) ⁻¹' {z : ℝ | cdf (π.map (fun y ↦ y i)) z ≤ 0} := rfl
      rw [heq, ← Measure.map_apply (measurable_pi_apply i)
        (measurableSet_le (monotone_cdf _).measurable measurable_const)]
      simpa using
        (π.map (fun y : Fin d → ℝ ↦ y i)).cdf_sublevel_measure (0 : unitInterval) zero_lt_one
    rw [ae_iff]
    simpa only [not_lt] using h0
  have hae : (Φ ⁻¹' Set.Iic u : Set (Fin d → ℝ)) =ᵐ[π]
      {x : Fin d → ℝ | ∀ i, cdfUnit (π.map (fun y ↦ y i)) (x i) ≤
        Set.projIcc 0 1 zero_le_one (u i)} := by
    filter_upwards [hpos] with x hx
    simp only [Φ, mem_preimage, mem_Iic, Pi.le_def]
    refine forall_congr' fun i ↦ ?_
    rw [← Subtype.coe_le_coe, coe_cdfUnit, Set.coe_projIcc, le_max_iff, le_min_iff]
    exact ⟨fun h ↦ Or.inr ⟨cdf_le_one _ _, h⟩,
      fun h ↦ h.elim (fun h0 ↦ absurd h0 (not_le_of_gt (hx i))) And.right⟩
  exact measureReal_congr hae

/-- **Multivariate quantile–copula pushforward identity**: for any probability measure `π` on
`Fin d → ℝ` (`d ≥ 1`) with continuous (atomless) marginals `πᵢ`, pushing
`(multivariateSklarCopula π).measure` forward along `u ↦ fun i ↦ πᵢ.quantile (u i)` recovers `π`. -/
theorem map_quantile_multivariateSklarCopula {d : ℕ} [NeZero d]
    (π : Measure (Fin d → ℝ)) [IsProbabilityMeasure π]
    [∀ i : Fin d, NullSingletonClass (π.map (fun x ↦ x i))] :
    (multivariateSklarCopula π).measure.map
      (fun (u : Fin d → ℝ) (i : Fin d) ↦ (π.map (fun x ↦ x i)).quantile (u i)) = π := by
  let C := multivariateSklarCopula π
  let φ : (Fin d → ℝ) → (Fin d → ℝ) := fun u i ↦ (π.map (fun x ↦ x i)).quantile (u i)
  have hφ : Measurable φ := measurable_coordQuantile (fun i ↦ π.map (fun x ↦ x i))
  have hprob : IsProbabilityMeasure (C.measure.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance
  refine eq_of_forall_measureReal_Iic_eq fun x ↦ ?_
  rw [map_measureReal_apply hφ measurableSet_Iic]
  have hae : (φ ⁻¹' Set.Iic x : Set (Fin d → ℝ)) =ᵐ[C.measure]
      {u : Fin d → ℝ | ∀ i, u i ≤ (cdfUnit (π.map (fun y ↦ y i)) (x i) : ℝ)} := by
    filter_upwards [C.ae_mem_Ioo_measure] with u hu
    simp only [φ, mem_preimage, mem_Iic, Pi.le_def, coe_cdfUnit]
    exact forall_congr' fun i ↦ Measure.quantile_le_iff _ (hu i).1 (hu i).2
  rw [measureReal_congr hae, C.measureReal_forall_le,
    measureReal_Iic_eq_multivariateSklarCopula π x]

/-- **Multivariate quantile–copula expectation identity** (Eq. `id-exp-cop`, lines 240–248):
for a random vector `X : Ω → Fin d → ℝ` (`d ≥ 1`) on `(Ω, P)` with continuous (atomless)
marginal laws `μ i = P.map (fun ω ↦ X ω i)`,
`∫ ω, g (X ω) ∂P = multivariateCopulaFunctional μ g (multivariateSklarCopula (P.map X))`. -/
theorem integral_eq_multivariateCopulaFunctional {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} [NeZero d]
    {X : Ω → Fin d → ℝ} (hX : AEMeasurable X P)
    {μ : Fin d → Measure ℝ} (hμ : ∀ i, P.map (fun ω ↦ X ω i) = μ i)
    [∀ i : Fin d, NullSingletonClass ((P.map X).map (fun x ↦ x i))]
    {g : (Fin d → ℝ) → ℝ} (hg : AEStronglyMeasurable g (P.map X)) :
    ∫ ω, g (X ω) ∂P = multivariateCopulaFunctional μ g (multivariateSklarCopula (P.map X)) := by
  have hmarg : ∀ i, (P.map X).map (fun x ↦ x i) = μ i := fun i ↦ by
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hX]
    exact hμ i
  let φ : (Fin d → ℝ) → (Fin d → ℝ) := fun u i ↦ (μ i).quantile (u i)
  have hφ : Measurable φ := measurable_coordQuantile μ
  have hpush : (multivariateSklarCopula (P.map X)).measure.map φ = P.map X := by
    have h0 := map_quantile_multivariateSklarCopula (P.map X)
    simpa only [hmarg, φ] using h0
  have hg' : AEStronglyMeasurable g ((multivariateSklarCopula (P.map X)).measure.map φ) := by
    rwa [hpush]
  have hint_eq : ∫ y, g y ∂(P.map X) =
      ∫ y, g y ∂((multivariateSklarCopula (P.map X)).measure.map φ) := by
    rw [hpush]
  rw [← integral_map hX hg, hint_eq, integral_map hφ.aemeasurable hg',
    multivariateCopulaFunctional_def]

/-- **Bivariate quantile–copula pushforward identity**: for any Borel probability measure `π` on
`ℝ × ℝ` with continuous (atomless) marginals `π.fst` and `π.snd`, pushing `(sklarCopula π).measure`
forward along `(u, v) ↦ (π.fst.quantile u, π.snd.quantile v)` recovers `π`. -/
theorem map_quantile_sklarCopula (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    (sklarCopula π).measure.map (fun p : ℝ × ℝ ↦ (π.fst.quantile p.1, π.snd.quantile p.2)) = π := by
  let C := sklarCopula π
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (π.fst.quantile p.1, π.snd.quantile p.2)
  have hφ : Measurable φ := measurable_pairQuantile π.fst π.snd
  have hprob : IsProbabilityMeasure (C.measure.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance
  refine eq_of_jointCdf_eq fun x y ↦ ?_
  rw [jointCdf_def, map_measureReal_apply hφ (measurableSet_Iic.prod measurableSet_Iic)]
  have hae : (φ ⁻¹' (Set.Iic x ×ˢ Set.Iic y) : Set (ℝ × ℝ)) =ᵐ[C.measure]
      Set.Iic (cdf π.fst x) ×ˢ Set.Iic (cdf π.snd y) := by
    filter_upwards [ae_mem_Ioo_copulaMeasure C] with p hp
    simp only [φ, mem_preimage, mem_prod, mem_Iic]
    exact and_congr (Measure.quantile_le_iff π.fst hp.1.1 hp.1.2)
      (Measure.quantile_le_iff π.snd hp.2.1 hp.2.2)
  rw [measureReal_congr hae, ← jointCdf_def, C.jointCdf_measure, C.cdf_def,
    projIcc_cdf, projIcc_cdf, ← jointCdf_eq_sklarCopula]

/-- **Bivariate quantile–copula expectation identity**: for random variables `X, Y : Ω → ℝ` on
`(Ω, P)` with continuous (atomless) marginal laws `μ = P.map X` and `ν = P.map Y`,
`∫ ω, g (X ω, Y ω) ∂P = copulaFunctional μ ν g (sklarCopula (P.map fun ω ↦ (X ω, Y ω)))`. -/
theorem integral_eq_copulaFunctional {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {μ ν : Measure ℝ} (hμ : P.map X = μ) (hν : P.map Y = ν)
    [NullSingletonClass (P.map fun ω ↦ (X ω, Y ω)).fst]
    [NullSingletonClass (P.map fun ω ↦ (X ω, Y ω)).snd]
    {g : ℝ × ℝ → ℝ} (hg : AEStronglyMeasurable g (P.map fun ω ↦ (X ω, Y ω))) :
    ∫ ω, g (X ω, Y ω) ∂P = copulaFunctional μ ν g (sklarCopula (P.map fun ω ↦ (X ω, Y ω))) := by
  have hXY : AEMeasurable (fun ω ↦ (X ω, Y ω)) P := hX.prodMk hY
  have hfst : (P.map fun ω ↦ (X ω, Y ω)).fst = μ := by
    rw [Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hXY]
    exact hμ
  have hsnd : (P.map fun ω ↦ (X ω, Y ω)).snd = ν := by
    rw [Measure.snd, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hXY]
    exact hν
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (μ.quantile p.1, ν.quantile p.2)
  have hφ : Measurable φ := measurable_pairQuantile μ ν
  have hpush : (sklarCopula (P.map fun ω ↦ (X ω, Y ω))).measure.map φ =
      P.map fun ω ↦ (X ω, Y ω) := by
    have h0 := map_quantile_sklarCopula (P.map fun ω ↦ (X ω, Y ω))
    simpa only [hfst, hsnd, φ] using h0
  have hg' : AEStronglyMeasurable g ((sklarCopula (P.map fun ω ↦ (X ω, Y ω))).measure.map φ) := by
    rwa [hpush]
  have hint_eq : ∫ y, g y ∂(P.map fun ω ↦ (X ω, Y ω)) =
      ∫ y, g y ∂((sklarCopula (P.map fun ω ↦ (X ω, Y ω))).measure.map φ) := by
    rw [hpush]
  rw [← integral_map hXY hg, hint_eq, integral_map hφ.aemeasurable hg', copulaFunctional_def]

/-! ### 2. Multivariate Conditional Copula Disintegration Tower -/

/-- **Marginal copula measure projection** (`d = m + 1`, `m ≥ 1`): pushing `C.measure` forward
along `Fin.init : (Fin (m + 1) → ℝ) → (Fin m → ℝ)` yields the canonical measure
`C.marginalLast.measure` of the `(m)`-dimensional marginal copula `C_{1,...,m}`. -/
theorem map_init_multivariateCopulaMeasure {m : ℕ} [NeZero m] (C : MultivariateCopula (m + 1)) :
    C.measure.map Fin.init = C.marginalLast.measure := by
  have hinit : Measurable (Fin.init : (Fin (m + 1) → ℝ) → (Fin m → ℝ)) := measurable_init m
  have hprob : IsProbabilityMeasure (C.measure.map Fin.init) :=
    (Measure.isProbabilityMeasure_map_iff hinit.aemeasurable).mpr inferInstance
  rw [C.marginalLast.eq_measure_iff_forall_Iic]
  intro x
  rw [map_measureReal_apply hinit measurableSet_Iic]
  have hae : (Fin.init ⁻¹' Set.Iic x : Set (Fin (m + 1) → ℝ)) =ᵐ[C.measure]
      Set.Iic (Fin.snoc x 1) := by
    filter_upwards [C.ae_mem_Icc_measure] with y hy
    simp only [mem_preimage, mem_Iic, Pi.le_def]
    refine ⟨fun h j ↦ ?_, fun h i ↦ by simpa [Fin.init_def, Fin.snoc_castSucc] using h i.castSucc⟩
    refine Fin.lastCases ?_ ?_ j
    · simpa using (hy (Fin.last m)).2
    · intro i
      simpa [Fin.init_def] using h i
  rw [measureReal_congr hae, C.measureReal_Iic, C.marginalLast_apply]
  congr 1
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simp
  · intro i
    simp

/-- **Fiberwise integrability for `multivariateCondIntegrand`**: if
`x ↦ g (fun i ↦ (μ i).quantile (x i))` is `C.measure`-integrable, then the inner conditional
copula integrand is integrable under `condDistrib` for `C.marginalLast.measure`-almost every
`u : Fin m → ℝ`. -/
theorem ae_integrable_multivariateCondIntegrand {m : ℕ} [NeZero m]
    (μ : Fin (m + 1) → Measure ℝ) (g : (Fin (m + 1) → ℝ) → ℝ)
    (C : MultivariateCopula (m + 1))
    (hg : Integrable (fun x : Fin (m + 1) → ℝ ↦ g (fun i ↦ (μ i).quantile (x i))) C.measure) :
    ∀ᵐ u ∂C.marginalLast.measure,
      Integrable (fun v ↦ g (fun i ↦ (μ i).quantile ((Fin.snoc u v : Fin (m + 1) → ℝ) i)))
        (condDistrib (fun x : Fin (m + 1) → ℝ ↦ x (Fin.last m))
          (fun x : Fin (m + 1) → ℝ ↦ Fin.init x) C.measure u) := by
  let f : (Fin (m + 1) → ℝ) → ℝ := fun x ↦ g (fun i ↦ (μ i).quantile (x i))
  let h : (Fin m → ℝ) → ℝ → ℝ :=
    fun u v ↦ g (fun i ↦ (μ i).quantile ((Fin.snoc u v : Fin (m + 1) → ℝ) i))
  have hh_comp : (fun x : Fin (m + 1) → ℝ ↦ h (Fin.init x) (x (Fin.last m))) = f := by
    ext x; simp [h, f, Fin.snoc_init_self]
  let Φ : (Fin (m + 1) → ℝ) → (Fin m → ℝ) × ℝ := fun x ↦ (Fin.init x, x (Fin.last m))
  let Ψ : (Fin m → ℝ) × ℝ → (Fin (m + 1) → ℝ) := fun z ↦ (Fin.snoc z.1 z.2 : Fin (m + 1) → ℝ)
  have hΦ : Measurable Φ := (measurable_init m).prodMk (measurable_pi_apply (Fin.last m))
  have hΨ : Measurable Ψ := measurable_snoc_pair m
  have hmap_back : (C.measure.map Φ).map Ψ = C.measure := by
    rw [Measure.map_map hΨ hΦ]
    have hid : Ψ ∘ Φ = id := funext fun x ↦ Fin.snoc_init_self x
    rw [hid, Measure.map_id]
  have hf_map : AEStronglyMeasurable f ((C.measure.map Φ).map Ψ) := by
    rw [hmap_back]; exact hg.aestronglyMeasurable
  have hh_meas : AEStronglyMeasurable (fun z : (Fin m → ℝ) × ℝ ↦ h z.1 z.2) (C.measure.map Φ) :=
    hf_map.comp_aemeasurable hΨ.aemeasurable
  have hdis := integrable_condDistrib_of_integrable_comp (measurable_init m).aemeasurable
    (measurable_pi_apply (Fin.last m)).aemeasurable hh_meas (hh_comp ▸ hg)
  rw [map_init_multivariateCopulaMeasure] at hdis
  exact hdis.1

/-- **Multivariate conditional copula disintegration tower** (lines 250–289): for `d = m + 1`
(`m ≥ 1`) and `C.measure`-integrable `x ↦ g (fun i ↦ (μ i).quantile (x i))`,
`multivariateCopulaFunctional μ g C` equals
`∫ u, multivariateCondIntegrand μ g C u ∂C.marginalLast.measure`. -/
theorem multivariateCopulaFunctional_eq_integral_condIntegrand {m : ℕ} [NeZero m]
    (μ : Fin (m + 1) → Measure ℝ) (g : (Fin (m + 1) → ℝ) → ℝ)
    (C : MultivariateCopula (m + 1))
    (hg : Integrable (fun x : Fin (m + 1) → ℝ ↦ g (fun i ↦ (μ i).quantile (x i))) C.measure) :
    multivariateCopulaFunctional μ g C =
      ∫ u, multivariateCondIntegrand μ g C u ∂C.marginalLast.measure := by
  let f : (Fin (m + 1) → ℝ) → ℝ := fun x ↦ g (fun i ↦ (μ i).quantile (x i))
  let h : (Fin m → ℝ) → ℝ → ℝ :=
    fun u v ↦ g (fun i ↦ (μ i).quantile ((Fin.snoc u v : Fin (m + 1) → ℝ) i))
  have hh_comp : (fun x : Fin (m + 1) → ℝ ↦ h (Fin.init x) (x (Fin.last m))) = f := by
    ext x; simp [h, f, Fin.snoc_init_self]
  let Φ : (Fin (m + 1) → ℝ) → (Fin m → ℝ) × ℝ := fun x ↦ (Fin.init x, x (Fin.last m))
  let Ψ : (Fin m → ℝ) × ℝ → (Fin (m + 1) → ℝ) := fun z ↦ (Fin.snoc z.1 z.2 : Fin (m + 1) → ℝ)
  have hΦ : Measurable Φ := (measurable_init m).prodMk (measurable_pi_apply (Fin.last m))
  have hΨ : Measurable Ψ := measurable_snoc_pair m
  have hmap_back : (C.measure.map Φ).map Ψ = C.measure := by
    rw [Measure.map_map hΨ hΦ]
    have hid : Ψ ∘ Φ = id := funext fun x ↦ Fin.snoc_init_self x
    rw [hid, Measure.map_id]
  have hf_map : AEStronglyMeasurable f ((C.measure.map Φ).map Ψ) := by
    rw [hmap_back]; exact hg.aestronglyMeasurable
  have hh_meas : AEStronglyMeasurable (fun z : (Fin m → ℝ) × ℝ ↦ h z.1 z.2) (C.measure.map Φ) :=
    hf_map.comp_aemeasurable hΨ.aemeasurable
  have hdis := integrable_condDistrib_of_integrable_comp (measurable_init m).aemeasurable
    (measurable_pi_apply (Fin.last m)).aemeasurable hh_meas (hh_comp ▸ hg)
  rw [map_init_multivariateCopulaMeasure] at hdis
  rw [multivariateCopulaFunctional_def]
  change ∫ x, f x ∂C.measure = _
  rw [← hh_comp, ← hdis.2]
  exact integral_congr_ae
    (Filter.Eventually.of_forall fun u ↦ (multivariateCondIntegrand_def μ g C u).symm)

/-- **Full multivariate conditional copula representation of `𝔼[g(X)]`** (lines 240–264):
combining Sklar's quantile–copula representation with the conditional copula tower expresses
`∫ ω, g (X ω) ∂P` as the expectation of `multivariateCondIntegrand` under
`(multivariateSklarCopula (P.map X)).marginalLast.measure`. -/
theorem integral_eq_integral_multivariateCondIntegrand {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} [NeZero m]
    {X : Ω → Fin (m + 1) → ℝ} (hX : AEMeasurable X P)
    {μ : Fin (m + 1) → Measure ℝ} (hμ : ∀ i, P.map (fun ω ↦ X ω i) = μ i)
    [∀ i : Fin (m + 1), NullSingletonClass ((P.map X).map (fun x ↦ x i))]
    {g : (Fin (m + 1) → ℝ) → ℝ} (hg_meas : AEStronglyMeasurable g (P.map X))
    (hg_int : Integrable (fun ω ↦ g (X ω)) P) :
    ∫ ω, g (X ω) ∂P =
      ∫ u, multivariateCondIntegrand μ g (multivariateSklarCopula (P.map X)) u
        ∂(multivariateSklarCopula (P.map X)).marginalLast.measure := by
  have hmarg : ∀ i, (P.map X).map (fun x ↦ x i) = μ i := fun i ↦ by
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hX]
    exact hμ i
  let φ : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun u i ↦ (μ i).quantile (u i)
  have hφ : Measurable φ := measurable_coordQuantile μ
  have hpush : (multivariateSklarCopula (P.map X)).measure.map φ = P.map X := by
    have h0 := map_quantile_multivariateSklarCopula (P.map X)
    simpa only [hmarg, φ] using h0
  have hg_map : Integrable g (P.map X) := (integrable_map_measure hg_meas hX).mpr hg_int
  have hg_map' : Integrable g ((multivariateSklarCopula (P.map X)).measure.map φ) := by
    rwa [hpush]
  have hg_cop : Integrable
      (fun u : Fin (m + 1) → ℝ ↦ g (fun i ↦ (μ i).quantile (u i)))
      (multivariateSklarCopula (P.map X)).measure :=
    (integrable_map_measure hg_map'.aestronglyMeasurable hφ.aemeasurable).mp hg_map'
  rw [integral_eq_multivariateCopulaFunctional hX hμ hg_meas,
    multivariateCopulaFunctional_eq_integral_condIntegrand μ g _ hg_cop]

/-! ### 3. Bivariate Conditional Quantile Tower via Fubini -/

/-- **Explicit bivariate conditional quantile / conditional copula tower**: using
`Copula.measure_def` and Fubini's theorem (`MeasureTheory.integral_prod`),
`copulaFunctional μ ν g C = ∫ u in (0 : ℝ)..1, bivariateCondIntegrand μ ν g C u`. -/
theorem copulaFunctional_eq_integral_bivariateCondIntegrand (μ ν : Measure ℝ)
    (g : ℝ × ℝ → ℝ) (C : Copula)
    (hg : Integrable (fun p : ℝ × ℝ ↦ g (μ.quantile p.1, ν.quantile p.2)) C.measure) :
    copulaFunctional μ ν g C = ∫ u in (0 : ℝ)..1, bivariateCondIntegrand μ ν g C u := by
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, C.condQuantile p.1 p.2)
  have hΦ : Measurable Φ := measurable_fst.prodMk C.measurable_condQuantile
  have hg' : Integrable (fun p : ℝ × ℝ ↦ g (μ.quantile p.1, ν.quantile p.2))
      ((unitUniformMeasure.prod unitUniformMeasure).map Φ) := by
    rwa [← C.measure_def]
  have hF_int : Integrable (fun p : ℝ × ℝ ↦ g (μ.quantile p.1, ν.quantile (C.condQuantile p.1 p.2)))
      (unitUniformMeasure.prod unitUniformMeasure) :=
    (integrable_map_measure hg'.aestronglyMeasurable hΦ.aemeasurable).mp hg'
  rw [copulaFunctional_def, C.measure_def, integral_map hΦ.aemeasurable hg'.aestronglyMeasurable,
    integral_prod _ hF_int, integral_unitUniformMeasure]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [integral_unitUniformMeasure, bivariateCondIntegrand_def]

/-- **Full bivariate conditional copula representation of `𝔼[g(X, Y)]`**: for random variables
`X, Y : Ω → ℝ` on `(Ω, P)` with continuous (atomless) marginal laws `μ = P.map X` and
`ν = P.map Y`, `∫ ω, g (X ω, Y ω) ∂P = ∫ u in (0 : ℝ)..1, bivariateCondIntegrand μ ν g C u`
where `C = sklarCopula (P.map fun ω ↦ (X ω, Y ω))`. -/
theorem integral_eq_integral_bivariateCondIntegrand {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {μ ν : Measure ℝ} (hμ : P.map X = μ) (hν : P.map Y = ν)
    [NullSingletonClass (P.map fun ω ↦ (X ω, Y ω)).fst]
    [NullSingletonClass (P.map fun ω ↦ (X ω, Y ω)).snd]
    {g : ℝ × ℝ → ℝ} (hg_meas : AEStronglyMeasurable g (P.map fun ω ↦ (X ω, Y ω)))
    (hg_int : Integrable (fun ω ↦ g (X ω, Y ω)) P) :
    ∫ ω, g (X ω, Y ω) ∂P =
      ∫ u in (0 : ℝ)..1,
        bivariateCondIntegrand μ ν g (sklarCopula (P.map fun ω ↦ (X ω, Y ω))) u := by
  have hXY : AEMeasurable (fun ω ↦ (X ω, Y ω)) P := hX.prodMk hY
  have hfst : (P.map fun ω ↦ (X ω, Y ω)).fst = μ := by
    rw [Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hXY]
    exact hμ
  have hsnd : (P.map fun ω ↦ (X ω, Y ω)).snd = ν := by
    rw [Measure.snd, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hXY]
    exact hν
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (μ.quantile p.1, ν.quantile p.2)
  have hφ : Measurable φ := measurable_pairQuantile μ ν
  have hpush : (sklarCopula (P.map fun ω ↦ (X ω, Y ω))).measure.map φ =
      P.map fun ω ↦ (X ω, Y ω) := by
    have h0 := map_quantile_sklarCopula (P.map fun ω ↦ (X ω, Y ω))
    simpa only [hfst, hsnd, φ] using h0
  have hg_map : Integrable g (P.map fun ω ↦ (X ω, Y ω)) :=
    (integrable_map_measure hg_meas hXY).mpr hg_int
  have hg_map' : Integrable g ((sklarCopula (P.map fun ω ↦ (X ω, Y ω))).measure.map φ) := by
    rwa [hpush]
  have hg_cop : Integrable (fun p : ℝ × ℝ ↦ g (μ.quantile p.1, ν.quantile p.2))
      (sklarCopula (P.map fun ω ↦ (X ω, Y ω))).measure :=
    (integrable_map_measure hg_map'.aestronglyMeasurable hφ.aemeasurable).mp hg_map'
  rw [integral_eq_copulaFunctional hX hY hμ hν hg_meas,
    copulaFunctional_eq_integral_bivariateCondIntegrand μ ν g _ hg_cop]

end Papers.arxiv_2607_26256
