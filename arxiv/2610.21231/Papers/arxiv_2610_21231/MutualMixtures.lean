module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Abin, Amin Gohari, "On the
   Subadditivity of Mutual f-Information", arXiv:2610.21231 (v1),
   https://arxiv.org/abs/2610.21231. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_21231.MutualFInfo

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Product-Channel Subadditivity, Classical Generators, Mixtures, and Corollary 1

Consequences of Theorem 1 and generalized-variance concavity (`arXiv:2610.21231v1`), under
standard Lean axioms: product-channel subadditivity (`mutualFInfoRV_prodChannel_le`), classical
generators $x \log x$ and $(x - 1) \log x$, conic and integral mixtures (`fDiv_const_mul`,
`fDiv_add`, `isSubadditiveFGenerator_smul`, `isSubadditiveFGenerator_add`,
`isSubadditiveFGenerator_integral`), Corollary 1 (`corollary1K`, `corollary1F`,
`isSubadditiveFGenerator_corollary1`), $[0, \infty)$-continuity (`corollary1_continuousOn`),
and the Corollary 1 counterexample (`corollary1_counterexample_unbounded_at_zero`).
-/

public section

universe u

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_21231

/-! ### 1. Product-channel subadditivity -/

private lemma map_prod_singleton {Ω σ τ : Type*} [MeasurableSpace Ω] [MeasurableSpace σ]
    [MeasurableSpace τ] [MeasurableSingletonClass σ] [MeasurableSingletonClass τ]
    (P : Measure Ω) [IsFiniteMeasure P] (U : Ω → σ) (V : Ω → τ) (hU : Measurable U)
    (hV : Measurable V) (u : σ) (v : τ) :
    let ρ := P.map (fun ω ↦ (U ω, V ω))
    ρ {(u, v)} = P (U ⁻¹' {u} ∩ V ⁻¹' {v}) ∧
      (ρ.fst.prod ρ.snd) {(u, v)} = P (U ⁻¹' {u}) * P (V ⁻¹' {v}) := by
  intro ρ; have hUV := hU.prodMk hV; refine ⟨?_, ?_⟩
  · rw [Measure.map_apply hUV (measurableSet_singleton _)]; congr 1; ext ω; simp [Prod.ext_iff]
  · rw [← Set.singleton_prod_singleton, Measure.prod_prod, Measure.fst, Measure.snd,
      Measure.map_map measurable_fst hUV, Measure.map_map measurable_snd hUV]
    exact congrArg₂ (· * ·) (Measure.map_apply hU (measurableSet_singleton u))
      (Measure.map_apply hV (measurableSet_singleton v))

private lemma map_prod_ac_fst_prod_snd {Ω σ τ : Type*} [MeasurableSpace Ω] [Finite σ]
    [Finite τ] [MeasurableSpace σ] [MeasurableSpace τ] [MeasurableSingletonClass σ]
    [MeasurableSingletonClass τ] (P : Measure Ω) [IsFiniteMeasure P] (U : Ω → σ) (V : Ω → τ)
    (hU : Measurable U) (hV : Measurable V) :
    let ρ := P.map (fun ω ↦ (U ω, V ω))
    ρ ≪ ρ.fst.prod ρ.snd := by
  intro ρ; refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
  refine Finset.sum_eq_zero fun z hz ↦ ?_
  obtain ⟨hρz, hQz⟩ := map_prod_singleton P U V hU hV z.1 z.2
  have h0 : (ρ.fst.prod ρ.snd) {z} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hz)) hs
  rw [hQz, mul_eq_zero] at h0; rw [hρz]
  rcases h0 with h | h; · exact measure_mono_null Set.inter_subset_left h
  · exact measure_mono_null Set.inter_subset_right h

private lemma mutualFInfoRV_eq_of_proj_markov {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    {Ω α α₀ β : Type*} [MeasurableSpace Ω] [Finite α] [Finite α₀] [Finite β]
    [MeasurableSpace α] [MeasurableSpace α₀] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass α₀] [MeasurableSingletonClass β]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → α) (Y : Ω → β) (proj : α → α₀)
    (hX : Measurable X) (hY : Measurable Y)
    (hmk : ∀ x y, P (X ⁻¹' {x} ∩ Y ⁻¹' {y}) * P ((proj ∘ X) ⁻¹' {proj x}) =
      P (X ⁻¹' {x}) * P ((proj ∘ X) ⁻¹' {proj x} ∩ Y ⁻¹' {y})) :
    mutualFInfoRV f X Y P = mutualFInfoRV f (proj ∘ X) Y P := by
  have hproj := measurable_of_finite proj; have hpX := hproj.comp hX
  have hUV' := hX.prodMk hY; have hUV₀ := hpX.prodMk hY
  let ρ' := P.map (fun ω ↦ (X ω, Y ω)); let Q' := ρ'.fst.prod ρ'.snd
  let ρ₀ := P.map (fun ω ↦ ((proj ∘ X) ω, Y ω)); let Q₀ := ρ₀.fst.prod ρ₀.snd
  let G : α × β → α₀ × β := fun p ↦ (proj p.1, p.2); have hG := measurable_of_finite G
  have hQ_map : Q'.map G = Q₀ := by
    refine Measure.ext_of_singleton fun z ↦ ?_
    rw [Measure.map_apply hG (measurableSet_singleton z),
      show G ⁻¹' {z} = (proj ⁻¹' {z.1}) ×ˢ {z.2} by ext p; simp [G, Prod.ext_iff],
      Measure.prod_prod, Measure.fst, Measure.snd, Measure.map_map measurable_fst hUV',
      Measure.map_map measurable_snd hUV', show Prod.fst ∘ (fun ω ↦ (X ω, Y ω)) = X from rfl,
      show Prod.snd ∘ (fun ω ↦ (X ω, Y ω)) = Y from rfl,
      Measure.map_apply hX (hproj (measurableSet_singleton _)), ← Set.singleton_prod_singleton,
      Measure.prod_prod, Measure.fst, Measure.snd, Measure.map_map measurable_fst hUV₀,
      Measure.map_map measurable_snd hUV₀,
      show Prod.fst ∘ (fun ω ↦ ((proj ∘ X) ω, Y ω)) = proj ∘ X from rfl,
      show Prod.snd ∘ (fun ω ↦ ((proj ∘ X) ω, Y ω)) = Y from rfl,
      Measure.map_apply hpX (measurableSet_singleton _),
      Measure.map_apply hY (measurableSet_singleton _)]; rfl
  have hrn : ρ'.rnDeriv Q' =ᵐ[Q'] (ρ₀.rnDeriv Q₀) ∘ G := by
    classical
    let _ : Fintype (α × β) := Fintype.ofFinite _
    let S : Set (α × β) := {p | ¬ρ'.rnDeriv Q' p = (ρ₀.rnDeriv Q₀ ∘ G) p}
    rw [EventuallyEq, ae_iff]; change Q' S = 0
    rw [← (Set.toFinite S).coe_toFinset, ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun ⟨x, y⟩ hp ↦ ?_
    by_contra hQ'p; apply (Set.toFinite S).mem_toFinset.mp hp
    obtain ⟨hρ's, hQ's⟩ := map_prod_singleton P X Y hX hY x y
    obtain ⟨hρ₀s, hQ₀s⟩ := map_prod_singleton P (proj ∘ X) Y hpX hY (proj x) y
    rw [hQ's] at hQ'p
    have hX_ne := left_ne_zero_of_mul hQ'p; have hY_ne := right_ne_zero_of_mul hQ'p
    have hpX_ne : P ((proj ∘ X) ⁻¹' {proj x}) ≠ 0 := fun h0 ↦ hX_ne (measure_mono_null
      (fun ω hω ↦ by rw [Set.mem_preimage, Set.mem_singleton_iff] at hω ⊢; simp [hω]) h0)
    simp only [Function.comp_apply, G]
    rw [Measure.rnDeriv_eq_measure_singleton_div (by rwa [hQ's]) (measure_ne_top Q' _),
      Measure.rnDeriv_eq_measure_singleton_div (by rw [hQ₀s]; exact mul_ne_zero hpX_ne hY_ne)
        (measure_ne_top Q₀ _), hρ's, hρ₀s, hQ's, hQ₀s,
      ENNReal.div_eq_div_iff (mul_ne_zero hpX_ne hY_ne)
        (ENNReal.mul_ne_top (measure_ne_top P _) (measure_ne_top P _)) (mul_ne_zero hX_ne hY_ne)
        (ENNReal.mul_ne_top (measure_ne_top P _) (measure_ne_top P _))]
    rw [mul_assoc, mul_comm (P (Y ⁻¹' {y})), ← mul_assoc, mul_comm (P _), hmk x y]; ring
  rw [mutualFInfoRV_def, mutualFInfo_def, mutualFInfoRV_def, mutualFInfo_def]
  exact InformationTheory.fDiv_eq_of_rnDeriv_comp_ae hf
    (map_prod_ac_fst_prod_snd P (proj ∘ X) Y hpX hY)
    (map_prod_ac_fst_prod_snd P X Y hX hY) hG hQ_map hrn

/-- **Conditional-independence marginal invariance (left)**: if `X₂ → X₁ → Y₁` forms a Markov
chain under `P`, then $\widetilde{I}_f(X_1, X_2; Y_1) = \widetilde{I}_f(X_1; Y_1)$. -/
theorem mutualFInfoRV_eq_of_condIndep_left {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    {Ω α₁ α₂ β₁ : Type*} [MeasurableSpace Ω] [Finite α₁] [Finite α₂] [Finite β₁]
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁]
    [MeasurableSingletonClass α₁] [MeasurableSingletonClass α₂] [MeasurableSingletonClass β₁]
    (P : Measure Ω) [IsProbabilityMeasure P] (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y₁ : Ω → β₁)
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hY₁ : Measurable Y₁)
    (hmk : IsMarkovChain P X₂ X₁ Y₁) :
    mutualFInfoRV f (fun ω ↦ (X₁ ω, X₂ ω)) Y₁ P = mutualFInfoRV f X₁ Y₁ P :=
  mutualFInfoRV_eq_of_proj_markov hf P _ Y₁ Prod.fst (hX₁.prodMk hX₂) hY₁ fun ⟨x₁, x₂⟩ y₁ ↦ by
    rw [show (fun ω ↦ (X₁ ω, X₂ ω)) ⁻¹' {(x₁, x₂)} = X₁ ⁻¹' {x₁} ∩ X₂ ⁻¹' {x₂} by
      ext ω; simp [Prod.ext_iff]]
    exact (isMarkovChain_iff P X₂ X₁ Y₁).mp hmk x₁ x₂ y₁

/-- **Conditional-independence marginal invariance (right)**: if `X₁ → X₂ → Y₂` forms a Markov
chain under `P`, then $\widetilde{I}_f(X_1, X_2; Y_2) = \widetilde{I}_f(X_2; Y_2)$. -/
theorem mutualFInfoRV_eq_of_condIndep_right {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    {Ω α₁ α₂ β₂ : Type*} [MeasurableSpace Ω] [Finite α₁] [Finite α₂] [Finite β₂]
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₂]
    [MeasurableSingletonClass α₁] [MeasurableSingletonClass α₂] [MeasurableSingletonClass β₂]
    (P : Measure Ω) [IsProbabilityMeasure P] (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y₂ : Ω → β₂)
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hY₂ : Measurable Y₂)
    (hmk : IsMarkovChain P X₁ X₂ Y₂) :
    mutualFInfoRV f (fun ω ↦ (X₁ ω, X₂ ω)) Y₂ P = mutualFInfoRV f X₂ Y₂ P :=
  mutualFInfoRV_eq_of_proj_markov hf P _ Y₂ Prod.snd (hX₁.prodMk hX₂) hY₂ fun ⟨x₁, x₂⟩ y₂ ↦ by
    rw [show (fun ω ↦ (X₁ ω, X₂ ω)) ⁻¹' {(x₁, x₂)} = X₂ ⁻¹' {x₂} ∩ X₁ ⁻¹' {x₁} by
      ext ω; simp [Prod.ext_iff, and_comm]]
    exact (isMarkovChain_iff P X₁ X₂ Y₂).mp hmk x₂ x₁ y₂

/-- **Product-channel subadditivity**: for
`Y₁ → (X₁, X₂) → Y₂`, `X₂ → X₁ → Y₁`, and `X₁ → X₂ → Y₂`, we have
$\widetilde{I}_f(X_1, X_2; Y_1, Y_2) \le \widetilde{I}_f(X_1; Y_1) + \widetilde{I}_f(X_2; Y_2)$. -/
theorem mutualFInfoRV_prodChannel_le {f : ℝ → ℝ} (hf : IsSubadditiveFGenerator.{u} f)
    {Ω α₁ α₂ β₁ β₂ : Type u} [MeasurableSpace Ω] [Finite α₁] [Finite α₂] [Finite β₁] [Finite β₂]
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    [MeasurableSingletonClass α₁] [MeasurableSingletonClass α₂]
    [MeasurableSingletonClass β₁] [MeasurableSingletonClass β₂]
    (P : Measure Ω) [IsProbabilityMeasure P] (X₁ : Ω → α₁) (X₂ : Ω → α₂)
    (Y₁ : Ω → β₁) (Y₂ : Ω → β₂) (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    (hmkY : IsMarkovChain P Y₁ (fun ω ↦ (X₁ ω, X₂ ω)) Y₂)
    (hmk₁ : IsMarkovChain P X₂ X₁ Y₁) (hmk₂ : IsMarkovChain P X₁ X₂ Y₂) :
    mutualFInfoRV f (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (Y₁ ω, Y₂ ω)) P ≤
      mutualFInfoRV f X₁ Y₁ P + mutualFInfoRV f X₂ Y₂ P := by
  calc mutualFInfoRV f (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (Y₁ ω, Y₂ ω)) P
      ≤ mutualFInfoRV f (fun ω ↦ (X₁ ω, X₂ ω)) Y₁ P +
          mutualFInfoRV f (fun ω ↦ (X₁ ω, X₂ ω)) Y₂ P :=
        hf.le P (fun ω ↦ (X₁ ω, X₂ ω)) Y₁ Y₂ (hX₁.prodMk hX₂) hY₁ hY₂ hmkY
    _ = mutualFInfoRV f X₁ Y₁ P + mutualFInfoRV f X₂ Y₂ P := by
        rw [mutualFInfoRV_eq_of_condIndep_left hf.convexOn P X₁ X₂ Y₁ hX₁ hX₂ hY₁ hmk₁,
          mutualFInfoRV_eq_of_condIndep_right hf.convexOn P X₁ X₂ Y₂ hX₁ hX₂ hY₂ hmk₂]

/-! ### 2. Recovery of $x \log x$ and $(x - 1) \log x$ via the affine concavity method -/

/-- **Subadditivity of Shannon mutual information generator $x \log x$**. -/
theorem isSubadditiveFGenerator_mul_log :
    IsSubadditiveFGenerator.{u} (fun x : ℝ ↦ x * Real.log x) := by
  let f : ℝ → ℝ := fun x ↦ x * Real.log x
  have hf_cvx := Real.convexOn_mul_log.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  have hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0) :=
    contDiffOn_id.mul fun _ hx ↦ (Real.contDiffAt_log.mpr (ne_of_gt hx)).contDiffWithinAt
  have hd1 : ∀ x > 0, deriv f x = Real.log x + 1 := fun x hx ↦
    (((hasDerivAt_id x).fun_mul (Real.hasDerivAt_log hx.ne')).congr_deriv
      (by simp [hx.ne'])).deriv
  have hg_eq : ∀ x > 0, x ^ 2 * deriv (deriv f) x = 1 * x + 0 := fun x hx ↦ by
    have hd2 := ((Real.hasDerivAt_log hx.ne').add_const 1).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun t ht ↦ hd1 t ht)
    rw [hd2.deriv]; field_simp [hx.ne']; simp
  exact isSubadditiveFGenerator_of_concaveOn_thetaFunctional hf_cvx (by simp)
    fun p W hp hp_s hW hW_s ↦ concaveOn_thetaFunctional p W hp hp_s hW hW_s hf_c2 fun u ↦
      concaveOn_genVarianceFunctional_of_eqOn_affine (a := 1) (b := 0) (by norm_num)
        hg_eq u p hp hp_s

/-- **Subadditivity of the generator $(x - 1) \log x$**. -/
theorem isSubadditiveFGenerator_sub_one_mul_log :
    IsSubadditiveFGenerator.{u} (fun x : ℝ ↦ (x - 1) * Real.log x) := by
  let f : ℝ → ℝ := fun x ↦ (x - 1) * Real.log x
  have hf_cvx : ConvexOn ℝ (Set.Ioi 0) f := by
    rw [show f = fun x : ℝ ↦ x * Real.log x + (-Real.log x) from funext fun _ ↦ by ring]
    exact (Real.convexOn_mul_log.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)).add
      strictConcaveOn_log_Ioi.concaveOn.neg
  have hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0) := (contDiffOn_id.sub contDiffOn_const).mul
    fun _ hx ↦ (Real.contDiffAt_log.mpr (ne_of_gt hx)).contDiffWithinAt
  have hd1 : ∀ x > 0, deriv f x = Real.log x + 1 - x⁻¹ := fun x hx ↦
    ((((hasDerivAt_id x).sub_const 1).fun_mul (Real.hasDerivAt_log hx.ne')).congr_deriv
      (by simp only [id_eq]; field_simp [hx.ne']; ring)).deriv
  have hg_eq : ∀ x > 0, x ^ 2 * deriv (deriv f) x = 1 * x + 1 := fun x hx ↦ by
    have hd2 : HasDerivAt (deriv f) (x⁻¹ + (x ^ 2)⁻¹) x :=
      ((((Real.hasDerivAt_log hx.ne').add_const 1).fun_sub (hasDerivAt_inv hx.ne')).congr_deriv
        (by ring)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun t ht ↦ hd1 t ht)
    rw [hd2.deriv]; field_simp [hx.ne']
  exact isSubadditiveFGenerator_of_concaveOn_thetaFunctional hf_cvx (by simp)
    fun p W hp hp_s hW hW_s ↦ concaveOn_thetaFunctional p W hp hp_s hW hW_s hf_c2 fun u ↦
      concaveOn_genVarianceFunctional_of_eqOn_affine (a := 1) (b := 1) le_rfl hg_eq u p hp hp_s

/-! ### 3. Conic combinations and integral mixtures -/

private lemma fDivShifted_eq_of_pos_tendsto {g : ℝ → ℝ} {b : ℝ} (hg : ConvexOn ℝ (Set.Ioi 0) g)
    (hg1 : g 1 = 0) (hb : ∀ t > 0, b * (t - 1) ≤ g t) {R : ℝ → ℝ≥0∞}
    (hpos : ∀ t ∈ Set.Ioi (0 : ℝ), InformationTheory.fDivShifted g b t = R t)
    (hR_lim : Tendsto R (𝓝[>] 0) (𝓝 (R 0))) (hR_np : ∀ t ≤ 0, R t = R 0) (t : ℝ) :
    InformationTheory.fDivShifted g b t = R t := by
  rcases lt_or_ge 0 t with ht | ht; · exact hpos t ht
  have htL := ((InformationTheory.continuousOn_fDivShifted hg hg1 hb).continuousWithinAt
    le_rfl).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have h0 := tendsto_nhds_unique
    (htL.congr' (Eventually.mono (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0) hpos)) hR_lim
  rw [InformationTheory.fDivShifted_of_nonpos _ _ ht,
    ← InformationTheory.fDivShifted_of_nonpos g b le_rfl, h0, hR_np t ht]

/-- Positive scaling of a convex $f$-divergence. -/
theorem fDiv_const_mul {α : Type*} [MeasurableSpace α] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) {c : ℝ} (hc : 0 < c)
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    InformationTheory.fDiv (fun t ↦ c * f t) μ ν =
      ENNReal.ofReal c * InformationTheory.fDiv f μ ν := by
  by_cases hμν : μ ≪ ν; swap
  · rw [InformationTheory.fDiv_of_not_ac _ hμν, InformationTheory.fDiv_of_not_ac _ hμν,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
  have hcf : ConvexOn ℝ (Set.Ioi 0) (fun t ↦ c * f t) := by simpa using hf.smul hc.le
  set a := InformationTheory.fDivSubgrad f
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun _ ht ↦ InformationTheory.fDivSubgrad_spec hf hf1 ht
  have hca : ∀ t > 0, (c * a) * (t - 1) ≤ c * f t :=
    fun t ht ↦ by linarith [mul_le_mul_of_nonneg_left (ha t ht) hc.le]
  rw [InformationTheory.fDiv_eq_lintegral_of_subgrad hcf (by simp [hf1]) hca hμν,
    InformationTheory.fDiv_eq_lintegral_of_subgrad hf hf1 ha hμν]
  have htR := ((InformationTheory.continuousOn_fDivShifted hf hf1 ha).continuousWithinAt
    le_rfl).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  simp_rw [fDivShifted_eq_of_pos_tendsto hcf (by simp [hf1]) hca
    (R := fun t ↦ ENNReal.ofReal c * InformationTheory.fDivShifted f a t)
    (fun t ht ↦ by rw [InformationTheory.fDivShifted_of_pos _ _ ht,
      InformationTheory.fDivShifted_of_pos _ _ ht, ← ENNReal.ofReal_mul hc.le]; congr 1; ring)
    (ENNReal.Tendsto.const_mul htR (Or.inr ENNReal.ofReal_ne_top))
    (fun t ht ↦ by rw [InformationTheory.fDivShifted_of_nonpos f a ht,
      InformationTheory.fDivShifted_of_nonpos f a le_rfl])]
  exact lintegral_const_mul _ ((InformationTheory.measurable_fDivShifted hf a).comp
    (μ.measurable_rnDeriv ν).ennreal_toReal)

/-- Additivity of $f$-divergence in the convex generator. -/
theorem fDiv_add {α : Type*} [MeasurableSpace α] {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ConvexOn ℝ (Set.Ioi 0) f₁) (hf₁1 : f₁ 1 = 0)
    (hf₂ : ConvexOn ℝ (Set.Ioi 0) f₂) (hf₂1 : f₂ 1 = 0)
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    InformationTheory.fDiv (fun t ↦ f₁ t + f₂ t) μ ν =
      InformationTheory.fDiv f₁ μ ν + InformationTheory.fDiv f₂ μ ν := by
  by_cases hμν : μ ≪ ν; swap
  · rw [InformationTheory.fDiv_of_not_ac _ hμν, InformationTheory.fDiv_of_not_ac _ hμν,
      InformationTheory.fDiv_of_not_ac _ hμν, top_add]
  have hsum : ConvexOn ℝ (Set.Ioi 0) (fun t ↦ f₁ t + f₂ t) := hf₁.add hf₂
  set a₁ := InformationTheory.fDivSubgrad f₁; set a₂ := InformationTheory.fDivSubgrad f₂
  have ha₁ : ∀ t > 0, a₁ * (t - 1) ≤ f₁ t :=
    fun _ ht ↦ InformationTheory.fDivSubgrad_spec hf₁ hf₁1 ht
  have ha₂ : ∀ t > 0, a₂ * (t - 1) ≤ f₂ t :=
    fun _ ht ↦ InformationTheory.fDivSubgrad_spec hf₂ hf₂1 ht
  have ha₁₂ : ∀ t > 0, (a₁ + a₂) * (t - 1) ≤ f₁ t + f₂ t :=
    fun t ht ↦ by linarith [ha₁ t ht, ha₂ t ht]
  rw [InformationTheory.fDiv_eq_lintegral_of_subgrad hsum (by simp [hf₁1, hf₂1]) ha₁₂ hμν,
    InformationTheory.fDiv_eq_lintegral_of_subgrad hf₁ hf₁1 ha₁ hμν,
    InformationTheory.fDiv_eq_lintegral_of_subgrad hf₂ hf₂1 ha₂ hμν]
  have ht₁ := ((InformationTheory.continuousOn_fDivShifted hf₁ hf₁1 ha₁).continuousWithinAt
    le_rfl).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have ht₂ := ((InformationTheory.continuousOn_fDivShifted hf₂ hf₂1 ha₂).continuousWithinAt
    le_rfl).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  simp_rw [fDivShifted_eq_of_pos_tendsto hsum (by simp [hf₁1, hf₂1]) ha₁₂
    (R := fun t ↦ InformationTheory.fDivShifted f₁ a₁ t + InformationTheory.fDivShifted f₂ a₂ t)
    (fun t ht ↦ by rw [InformationTheory.fDivShifted_of_pos _ _ ht,
      InformationTheory.fDivShifted_of_pos _ _ ht, InformationTheory.fDivShifted_of_pos _ _ ht,
      ← ENNReal.ofReal_add (sub_nonneg.mpr (ha₁ t ht)) (sub_nonneg.mpr (ha₂ t ht))]; congr 1; ring)
    (ht₁.add ht₂) (fun t ht ↦ by rw [InformationTheory.fDivShifted_of_nonpos f₁ a₁ ht,
      InformationTheory.fDivShifted_of_nonpos f₂ a₂ ht,
      InformationTheory.fDivShifted_of_nonpos f₁ a₁ le_rfl,
      InformationTheory.fDivShifted_of_nonpos f₂ a₂ le_rfl])]
  exact lintegral_add_left ((InformationTheory.measurable_fDivShifted hf₁ a₁).comp
    (μ.measurable_rnDeriv ν).ennreal_toReal) _

/-- Nonnegative scalar multiplication preserves `IsSubadditiveFGenerator`. -/
theorem isSubadditiveFGenerator_smul {c : ℝ} (hc : 0 ≤ c) {f : ℝ → ℝ}
    (hf : IsSubadditiveFGenerator.{u} f) : IsSubadditiveFGenerator.{u} (fun x ↦ c * f x) := by
  refine (isSubadditiveFGenerator_iff _).mpr ⟨hf.convexOn.smul hc, by simp [hf.map_one], ?_⟩
  intro Ω α β γ _ _ _ _ _ _ _ _ _ _ P _ X Y Z hX hY hZ hmk
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have hz : ∀ {τ : Type u} [Finite τ] [MeasurableSpace τ] [MeasurableSingletonClass τ]
        (V : Ω → τ), Measurable V → mutualFInfoRV (fun _ ↦ (0 : ℝ)) X V P = 0 := fun V hV ↦ by
      rw [mutualFInfoRV_def, mutualFInfo_def, InformationTheory.fDiv_eq_lintegral_of_nonneg
        (convexOn_const 0 (convex_Ioi 0)) rfl (fun _ _ ↦ le_rfl) tendsto_const_nhds
        (map_prod_ac_fst_prod_snd P X V hX hV)]; simp
    simp_rw [zero_mul, hz (fun ω ↦ (Y ω, Z ω)) (hY.prodMk hZ), hz Y hY, hz Z hZ, add_zero, le_rfl]
  · have hm : ∀ {τ : Type u} [Finite τ] [MeasurableSpace τ] [MeasurableSingletonClass τ]
        (V : Ω → τ), Measurable V →
        mutualFInfoRV (fun x ↦ c * f x) X V P = ENNReal.ofReal c * mutualFInfoRV f X V P :=
      fun V hV ↦ by
        have : IsProbabilityMeasure (P.map (fun ω ↦ (X ω, V ω))) :=
          (Measure.isProbabilityMeasure_map_iff (hX.prodMk hV).aemeasurable).mpr inferInstance
        rw [mutualFInfoRV_def, mutualFInfo_def, mutualFInfoRV_def, mutualFInfo_def]
        exact fDiv_const_mul hf.convexOn hf.map_one hc_pos _ _
    rw [hm (fun ω ↦ (Y ω, Z ω)) (hY.prodMk hZ), hm Y hY, hm Z hZ, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hf.le P X Y Z hX hY hZ hmk) zero_le

/-- Addition preserves `IsSubadditiveFGenerator`. -/
theorem isSubadditiveFGenerator_add {f₁ f₂ : ℝ → ℝ}
    (hf₁ : IsSubadditiveFGenerator.{u} f₁) (hf₂ : IsSubadditiveFGenerator.{u} f₂) :
    IsSubadditiveFGenerator.{u} (fun x ↦ f₁ x + f₂ x) := by
  refine (isSubadditiveFGenerator_iff _).mpr
    ⟨hf₁.convexOn.add hf₂.convexOn, by simp [hf₁.map_one, hf₂.map_one], ?_⟩
  intro Ω α β γ _ _ _ _ _ _ _ _ _ _ P _ X Y Z hX hY hZ hmk
  have ha : ∀ {τ : Type u} [Finite τ] [MeasurableSpace τ] [MeasurableSingletonClass τ]
      (V : Ω → τ), Measurable V → mutualFInfoRV (fun x ↦ f₁ x + f₂ x) X V P =
        mutualFInfoRV f₁ X V P + mutualFInfoRV f₂ X V P := fun V hV ↦ by
    have : IsProbabilityMeasure (P.map (fun ω ↦ (X ω, V ω))) :=
      (Measure.isProbabilityMeasure_map_iff (hX.prodMk hV).aemeasurable).mpr inferInstance
    simp only [mutualFInfoRV_def, mutualFInfo_def]
    exact fDiv_add hf₁.convexOn hf₁.map_one hf₂.convexOn hf₂.map_one _ _
  rw [ha (fun ω ↦ (Y ω, Z ω)) (hY.prodMk hZ), ha Y hY, ha Z hZ]
  exact (add_le_add (hf₁.le P X Y Z hX hY hZ hmk) (hf₂.le P X Y Z hX hY hZ hmk)).trans_eq
    (add_add_add_comm _ _ _ _)

private lemma convexOn_Ici_of_Ioi {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ioi 0) φ)
    (hcont0 : ContinuousWithinAt φ (Set.Ici 0) 0) : ConvexOn ℝ (Set.Ici 0) φ := by
  have hzp : ∀ {y a b : ℝ}, 0 < y → 0 < a → 0 < b → a + b = 1 →
      φ (a * 0 + b * y) ≤ a * φ 0 + b * φ y := fun {y a b} hy ha hb hab ↦ by
    have hφ : ContinuousOn φ (Set.Ioi 0) := by simpa using hcvx.continuousOn_interior
    have hL : Tendsto (fun t : ℝ ↦ φ (a * t + b * y)) (𝓝[>] 0) (𝓝 (φ (a * 0 + b * y))) :=
      (hφ.continuousAt (Ioi_mem_nhds (by simp [mul_pos hb hy]))).tendsto.comp
        (((by fun_prop : Continuous fun t : ℝ ↦ a * t + b * y).continuousAt
          (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
    have hR : Tendsto (fun t : ℝ ↦ a * φ t + b * φ y) (𝓝[>] 0) (𝓝 (a * φ 0 + b * φ y)) :=
      (tendsto_const_nhds.mul (hcont0.tendsto.mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self))).add tendsto_const_nhds
    exact le_of_tendsto_of_tendsto hL hR
      (Eventually.mono self_mem_nhdsWithin fun t ht ↦ hcvx.2 ht hy ha.le hb.le hab)
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos; · simp only [zero_add] at hab; simp [hab]
  rcases eq_or_lt_of_le hb with rfl | hb_pos; · simp only [add_zero] at hab; simp [hab]
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos <;>
    rcases eq_or_lt_of_le (mem_Ici.mp hy) with rfl | hy_pos
  · simp [← add_mul, hab]
  · exact hzp hy_pos ha_pos hb_pos hab
  · simpa [add_comm] using hzp hx_pos hb_pos ha_pos (by linarith)
  · exact hcvx.2 hx_pos hy_pos ha hb hab

private lemma abs_le_of_convexOn_Ici {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ici 0) φ)
    (h1 : φ 1 = 0) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : |φ x| ≤ |φ 0| + |φ 2| := by
  have hub : φ x ≤ |φ 0| := by
    have h := hcvx.2 (by simp : (0 : ℝ) ∈ Set.Ici 0) (by norm_num : (1 : ℝ) ∈ Set.Ici 0)
      (sub_nonneg.mpr hx.2) hx.1 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, add_zero, mul_one, h1] at h
    nlinarith [le_abs_self (φ 0), abs_nonneg (φ 0), hx.1, hx.2]
  have hlb : -|φ 2| ≤ φ x := by
    have h2x : 0 < 2 - x := by linarith [hx.2]
    have h := hcvx.2 (mem_Ici.mpr hx.1) (by norm_num : (2 : ℝ) ∈ Set.Ici 0)
      (div_nonneg zero_le_one h2x.le) (div_nonneg (sub_nonneg.mpr hx.2) h2x.le)
      (by rw [← add_div, show (1 : ℝ) + (1 - x) = 2 - x by ring, div_self h2x.ne'])
    rw [show (1 / (2 - x)) • x + ((1 - x) / (2 - x)) • (2 : ℝ) = 1 by
      simp only [smul_eq_mul]; field_simp [h2x.ne']; ring, h1] at h
    have hmul := mul_le_mul_of_nonneg_left h h2x.le
    simp only [smul_eq_mul, mul_zero, mul_add] at hmul; field_simp [h2x.ne'] at hmul
    nlinarith [le_abs_self (φ 2), abs_nonneg (φ 2), hx.1, hx.2]
  exact abs_le.mpr ⟨by linarith [abs_nonneg (φ 0)], by linarith [abs_nonneg (φ 2)]⟩

private noncomputable def fDivFinSum {Ω σ τ : Type*} [Fintype σ] [Fintype τ] [MeasurableSpace Ω]
    [MeasurableSpace σ] [MeasurableSpace τ] (P : Measure Ω) (U : Ω → σ) (V : Ω → τ)
    (φ : ℝ → ℝ) : ℝ :=
  let ρ := P.map (fun ω ↦ (U ω, V ω)); let ρ₀ := ρ.fst.prod ρ.snd
  ∑ z : σ × τ, if ρ₀ {z} = 0 then 0 else ρ₀.real {z} * φ (ρ.real {z} / ρ₀.real {z})

private lemma mutualFInfoRV_eq_ofReal_fDivFinSum {Ω σ τ : Type u} [MeasurableSpace Ω] [Fintype σ]
    [Fintype τ] [MeasurableSpace σ] [MeasurableSpace τ] [MeasurableSingletonClass σ]
    [MeasurableSingletonClass τ] (P : Measure Ω) [IsProbabilityMeasure P] (U : Ω → σ)
    (V : Ω → τ) (hU : Measurable U) (hV : Measurable V) {φ : ℝ → ℝ}
    (hcvx : ConvexOn ℝ (Set.Ioi 0) φ) (h1 : φ 1 = 0)
    (hcont0 : ContinuousWithinAt φ (Set.Ici 0) 0) :
    mutualFInfoRV φ U V P = ENNReal.ofReal (fDivFinSum P U V φ) ∧ 0 ≤ fDivFinSum P U V φ := by
  let ρ := P.map (fun ω ↦ (U ω, V ω)); let ρ₀ := ρ.fst.prod ρ.snd
  have : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (hU.prodMk hV).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ρ.fst :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ρ.snd :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  have hac := map_prod_ac_fst_prod_snd P U V hU hV
  refine ⟨(by rw [mutualFInfoRV_def, mutualFInfo_def]
              exact InformationTheory.fDiv_eq_ofReal_sum_of_ac hcvx h1 hcont0 hac), ?_⟩
  set a := InformationTheory.fDivSubgrad φ
  have ha : ∀ t > 0, a * (t - 1) ≤ φ t := fun _ ht ↦ InformationTheory.fDivSubgrad_spec hcvx h1 ht
  have h0_nn : 0 ≤ φ 0 + a := ge_of_tendsto (by simpa using
    (hcont0.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)).sub ((by fun_prop :
      ContinuousAt (fun t : ℝ ↦ a * (t - 1)) 0).tendsto.mono_left nhdsWithin_le_nhds))
    (eventually_nhdsWithin_of_forall fun t ht ↦ sub_nonneg.mpr (ha t ht))
  have hdiff_nn : 0 ≤ ∑ z : σ × τ, if ρ₀ {z} = 0 then 0 else
      ρ₀.real {z} * (φ (ρ.real {z} / ρ₀.real {z}) - a * (ρ.real {z} / ρ₀.real {z} - 1)) := by
    refine Finset.sum_nonneg fun z _ ↦ ?_; split_ifs with h0; · exact le_rfl
    · have hp : 0 < ρ₀.real {z} := ENNReal.toReal_pos h0 (measure_ne_top ρ₀ _)
      rcases eq_or_lt_of_le (div_nonneg (measureReal_nonneg (μ := ρ)) hp.le) with hr0 | hrp
      · rw [← hr0]; simpa using mul_nonneg hp.le h0_nn
      · exact mul_nonneg hp.le (sub_nonneg.mpr (ha _ hrp))
  have hsum1 : ∀ (m : Measure (σ × τ)) [IsProbabilityMeasure m], ∑ z, m.real {z} = 1 :=
    fun m _ ↦ by simp_rw [Measure.real]; rw [← ENNReal.toReal_sum fun z _ ↦ measure_ne_top m _,
      sum_measure_singleton, Finset.coe_univ, measure_univ, ENNReal.toReal_one]
  have hterm : ∀ z : σ × τ, (if ρ₀ {z} = 0 then 0 else ρ₀.real {z} *
      (φ (ρ.real {z} / ρ₀.real {z}) - a * (ρ.real {z} / ρ₀.real {z} - 1))) =
      (if ρ₀ {z} = 0 then 0 else ρ₀.real {z} * φ (ρ.real {z} / ρ₀.real {z})) -
        a * (ρ.real {z} - ρ₀.real {z}) := fun z ↦ by
    split_ifs with h0
    · have hρz : ρ {z} = 0 := hac (measure_mono_null (Set.singleton_subset_iff.mpr rfl) h0)
      simp [Measure.real, h0, hρz]
    · have hp := (ENNReal.toReal_pos h0 (measure_ne_top ρ₀ _)).ne'
      simp only [Measure.real]; field_simp [hp]
  rw [Finset.sum_congr rfl fun z _ ↦ hterm z, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hsum1 ρ, hsum1 ρ₀, sub_self, mul_zero, sub_zero] at hdiff_nn
  exact hdiff_nn

private lemma integral_sum_of_integrable {Γ ι : Type*} [MeasurableSpace Γ] {μ : Measure Γ}
    (s : Finset ι) {g : ι → Γ → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun η ↦ ∑ i ∈ s, g i η) μ ∧
      ∫ η, (∑ i ∈ s, g i η) ∂μ = ∑ i ∈ s, ∫ η, g i η ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert j t hj ih =>
      obtain ⟨hi, heq⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
      have hj' := hg j (Finset.mem_insert_self j t); simp_rw [Finset.sum_insert hj]
      exact ⟨hj'.add hi, (integral_add hj' hi).trans (by rw [heq])⟩

/-- **Integral mixtures preserve `IsSubadditiveFGenerator`**. -/
theorem isSubadditiveFGenerator_integral {Γ : Type*} [MeasurableSpace Γ] (μ : Measure Γ)
    {F : Γ → ℝ → ℝ} (hgen : ∀ᵐ γ ∂μ, IsSubadditiveFGenerator.{u} (F γ))
    (hcont : ∀ᵐ γ ∂μ, ContinuousOn (F γ) (Set.Ici 0))
    (hint : ∀ x ≥ 0, Integrable (fun γ ↦ F γ x) μ) :
    IsSubadditiveFGenerator.{u} (fun x ↦ ∫ γ, F γ x ∂μ) := by
  let f : ℝ → ℝ := fun x ↦ ∫ γ, F γ x ∂μ
  have hf_cvx : ConvexOn ℝ (Set.Ioi 0) f := ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ by
    have h1 := integral_mono_ae (hint _ (add_nonneg (mul_nonneg ha hx.le) (mul_nonneg hb hy.le)))
      (((hint x hx.le).const_mul a).add ((hint y hy.le).const_mul b))
      (hgen.mono fun _ hγ ↦ hγ.convexOn.2 hx hy ha hb hab)
    have h2 : ∫ γ, (a * F γ x + b * F γ y) ∂μ = a * f x + b * f y := by
      rw [integral_add ((hint x hx.le).const_mul a) ((hint y hy.le).const_mul b),
        integral_const_mul, integral_const_mul]
    exact h1.trans_eq h2⟩
  have hf1 : f 1 = 0 := by
    dsimp [f]; rw [integral_congr_ae (hgen.mono fun _ hγ ↦ hγ.map_one)]; simp
  have hf_cont0 : ContinuousWithinAt f (Set.Ici 0) 0 := by
    have hIcc : Set.Icc (0 : ℝ) 1 ∈ 𝓝[Set.Ici (0 : ℝ)] 0 := Eventually.mono
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)))
      fun _ ht ↦ ⟨ht.1, ht.2.le⟩
    exact tendsto_integral_filter_of_dominated_convergence (fun γ ↦ |F γ 0| + |F γ 2|)
      (Eventually.mono self_mem_nhdsWithin fun x hx ↦ (hint x hx).aestronglyMeasurable)
      (Eventually.mono hIcc fun _ hx ↦ by
        filter_upwards [hgen, hcont] with γ hγ hcγ
        have hci := convexOn_Ici_of_Ioi hγ.convexOn (hcγ 0 le_rfl)
        rw [Real.norm_eq_abs]; exact abs_le_of_convexOn_Ici hci hγ.map_one hx)
      ((hint 0 le_rfl).abs.add (hint 2 (by norm_num)).abs) (hcont.mono fun _ hcγ ↦ hcγ 0 le_rfl)
  refine (isSubadditiveFGenerator_iff f).mpr ⟨hf_cvx, hf1, ?_⟩
  intro Ω α β γ _ _ _ _ _ _ _ _ _ _ P _ X Y Z hX hY hZ hmk
  classical
  let _ : Fintype α := Fintype.ofFinite α; let _ : Fintype β := Fintype.ofFinite β
  let _ : Fintype γ := Fintype.ofFinite γ
  have hsum_int : ∀ {τ : Type u} [Fintype τ] [MeasurableSpace τ] (V : Ω → τ),
      Integrable (fun η ↦ fDivFinSum P X V (F η)) μ ∧
        ∫ η, fDivFinSum P X V (F η) ∂μ = fDivFinSum P X V f := fun {τ} _ _ V ↦ by
    let ρ := P.map (fun ω ↦ (X ω, V ω)); let ρ₀ := ρ.fst.prod ρ.snd
    obtain ⟨hi, heq⟩ := integral_sum_of_integrable (g := fun z η ↦
        if ρ₀ {z} = 0 then 0 else ρ₀.real {z} * F η (ρ.real {z} / ρ₀.real {z})) Finset.univ
      fun z _ ↦ by
        split_ifs; · exact integrable_zero _ _ μ
        · exact (hint _ (div_nonneg measureReal_nonneg measureReal_nonneg)).const_mul _
    refine ⟨hi, heq.trans (Finset.sum_congr rfl fun z _ ↦ ?_)⟩
    split_ifs; · simp
    · exact integral_const_mul _ _
  have hXY := hsum_int Y; have hXZ := hsum_int Z; have hXYZ := hsum_int (fun ω ↦ (Y ω, Z ω))
  have hae_le : (fun η ↦ fDivFinSum P X (fun ω ↦ (Y ω, Z ω)) (F η)) ≤ᵐ[μ]
      fun η ↦ fDivFinSum P X Y (F η) + fDivFinSum P X Z (F η) := by
    filter_upwards [hgen, hcont] with η hη hcη
    obtain ⟨hL, _⟩ := mutualFInfoRV_eq_ofReal_fDivFinSum P X (fun ω ↦ (Y ω, Z ω)) hX
      (hY.prodMk hZ) hη.convexOn hη.map_one (hcη 0 le_rfl)
    obtain ⟨hR1, hR1_nn⟩ :=
      mutualFInfoRV_eq_ofReal_fDivFinSum P X Y hX hY hη.convexOn hη.map_one (hcη 0 le_rfl)
    obtain ⟨hR2, hR2_nn⟩ :=
      mutualFInfoRV_eq_ofReal_fDivFinSum P X Z hX hZ hη.convexOn hη.map_one (hcη 0 le_rfl)
    have hineq := hη.le P X Y Z hX hY hZ hmk
    rw [hL, hR1, hR2, ← ENNReal.ofReal_add hR1_nn hR2_nn] at hineq
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hR1_nn hR2_nn)).mp hineq
  have hint_le : fDivFinSum P X (fun ω ↦ (Y ω, Z ω)) f ≤ fDivFinSum P X Y f + fDivFinSum P X Z f :=
    by rw [← hXYZ.2, ← hXY.2, ← hXZ.2, ← integral_add hXY.1 hXZ.1]
       exact integral_mono_ae hXYZ.1 (hXY.1.add hXZ.1) hae_le
  rw [(mutualFInfoRV_eq_ofReal_fDivFinSum P X (fun ω ↦ (Y ω, Z ω)) hX (hY.prodMk hZ)
      hf_cvx hf1 hf_cont0).1, (mutualFInfoRV_eq_ofReal_fDivFinSum P X Y hX hY hf_cvx hf1
      hf_cont0).1, (mutualFInfoRV_eq_ofReal_fDivFinSum P X Z hX hZ hf_cvx hf1 hf_cont0).1]
  exact (ENNReal.ofReal_le_ofReal hint_le).trans ENNReal.ofReal_add_le

/-! ### 4. Corollary 1, $[0, \infty)$-continuity, and the Corollary 1 erratum counterexample -/

/-- Auxiliary function $\mathtt{K}_s(x) = s(x) + 2 (s'(x))^2 / (-s''(x))$ in Corollary 1. -/
noncomputable def corollary1K (s : ℝ → ℝ) (x : ℝ) : ℝ :=
  s x + 2 * (deriv s x) ^ 2 / (-deriv (deriv s) x)

/-- Unapplied definitional unfolding of `corollary1K`. -/
theorem corollary1K_def (s : ℝ → ℝ) :
    corollary1K s = fun x ↦ s x + 2 * (deriv s x) ^ 2 / (-deriv (deriv s) x) := by rfl

/-- Pointwise evaluation of `corollary1K`. -/
@[simp] theorem corollary1K_apply (s : ℝ → ℝ) (x : ℝ) :
    corollary1K s x = s x + 2 * (deriv s x) ^ 2 / (-deriv (deriv s) x) := by rfl

/-- Generator $f(x) = \alpha x \log x + \int_1^x (x - t) s(t) / t^2\,dt$. -/
noncomputable def corollary1F (α : ℝ) (s : ℝ → ℝ) (x : ℝ) : ℝ :=
  α * (x * Real.log x) + ∫ t in (1 : ℝ)..x, (x - t) * s t / t ^ 2

/-- Unapplied definitional unfolding of `corollary1F`. -/
theorem corollary1F_def (α : ℝ) (s : ℝ → ℝ) :
    corollary1F α s =
      fun x ↦ α * (x * Real.log x) + ∫ t in (1 : ℝ)..x, (x - t) * s t / t ^ 2 := by rfl

/-- Pointwise evaluation of `corollary1F`. -/
@[simp] theorem corollary1F_apply (α : ℝ) (s : ℝ → ℝ) (x : ℝ) :
    corollary1F α s x = α * (x * Real.log x) + ∫ t in (1 : ℝ)..x, (x - t) * s t / t ^ 2 := by rfl

private lemma mem_Ioi_of_mem_uIcc_one {x t : ℝ} (hx : 0 < x) (ht : t ∈ Set.uIcc 1 x) : 0 < t := by
  rw [Set.uIcc_eq_union] at ht; rcases ht with ⟨ht1, _⟩ | ⟨ht1, _⟩ <;> linarith

private lemma hasDerivAt_corollary1Integral {s : ℝ → ℝ} (hs_cont : ContinuousOn s (Set.Ioi 0))
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u : ℝ ↦ ∫ t in (1 : ℝ)..u, (u - t) * s t / t ^ 2)
      (∫ t in (1 : ℝ)..x, s t / t ^ 2) x ∧
      HasDerivAt (fun u : ℝ ↦ ∫ t in (1 : ℝ)..u, s t / t ^ 2) (s x / x ^ 2) x := by
  have hbase : ∀ {g : ℝ → ℝ}, ContinuousOn g (Set.Ioi 0) → ∀ u > 0,
      IntervalIntegrable g volume 1 u ∧ HasDerivAt (fun v ↦ ∫ t in (1 : ℝ)..v, g t) (g u) u :=
    fun {g} hg u hu ↦ by
      have hi : IntervalIntegrable g volume 1 u :=
        ContinuousOn.intervalIntegrable (hg.mono fun _ ht ↦ mem_Ioi_of_mem_uIcc_one hu ht)
      exact ⟨hi, intervalIntegral.integral_hasDerivAt_right hi
        (hg.stronglyMeasurableAtFilter isOpen_Ioi u hu) (hg.continuousAt (Ioi_mem_nhds hu))⟩
  have hA_c : ContinuousOn (fun t : ℝ ↦ s t / t ^ 2) (Set.Ioi 0) :=
    hs_cont.div (continuousOn_id.pow 2) fun _ ht ↦ pow_ne_zero 2 (ne_of_gt ht)
  have hB_c : ContinuousOn (fun t : ℝ ↦ s t / t) (Set.Ioi 0) :=
    hs_cont.div continuousOn_id fun _ ht ↦ ne_of_gt ht
  have hJ_eq : ∀ u > 0, (∫ t in (1 : ℝ)..u, (u - t) * s t / t ^ 2) =
      u * (∫ t in (1 : ℝ)..u, s t / t ^ 2) - ∫ t in (1 : ℝ)..u, s t / t := fun u hu ↦ by
    rw [show u * (∫ t in (1 : ℝ)..u, s t / t ^ 2) = ∫ t in (1 : ℝ)..u, u * (s t / t ^ 2) from
      (intervalIntegral.integral_const_mul u _).symm, ← intervalIntegral.integral_sub
      ((hbase hA_c u hu).1.const_mul u) (hbase hB_c u hu).1]
    exact intervalIntegral.integral_congr fun t ht ↦ by
      have hp := mem_Ioi_of_mem_uIcc_one hu ht; field_simp [hp.ne']
  have hprod := (((hasDerivAt_id x).fun_mul (hbase hA_c x hx).2).fun_sub
    (hbase hB_c x hx).2).congr_deriv (by simp only [id_eq]; field_simp [hx.ne']; ring)
  exact ⟨hprod.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun u hu ↦ hJ_eq u hu), (hbase hA_c x hx).2⟩

private lemma concaveOn_supporting_line_at_one {K : ℝ → ℝ} (hK : ConcaveOn ℝ (Set.Ioi 0) K) :
    ∃ ℓ : ℝ, ∀ x > 0, K x ≤ K 1 + ℓ * (x - 1) := by
  let φ : ℝ → ℝ := fun t ↦ -K t + K 1
  have hφ : ConvexOn ℝ (Set.Ioi 0) φ := ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ by
    have h1 := hK.2 hx hy ha hb hab
    have h2 : a * K 1 + b * K 1 = K 1 := by linear_combination K 1 * hab
    simp only [smul_eq_mul, φ] at h1 ⊢; linarith⟩
  refine ⟨-InformationTheory.fDivSubgrad φ, fun x hx ↦ ?_⟩
  have hsp := InformationTheory.fDivSubgrad_spec hφ (by simp [φ]) hx; dsimp [φ] at hsp; linarith

/-- **Corollary 1** on $(0, \infty)$: `corollary1F α s` yields a subadditive
mutual $f$-information generator. -/
theorem isSubadditiveFGenerator_corollary1 {α : ℝ} {s : ℝ → ℝ}
    (hs_c2 : ContDiffOn ℝ 2 s (Set.Ioi 0)) (hs_pos : ∀ x > 0, 0 < s x)
    (hs_neg : ∀ x > 0, deriv (deriv s) x < 0)
    (hK_conc : ConcaveOn ℝ (Set.Ioi 0) (corollary1K s))
    (hα_pos : 0 < α) (hα_ge : corollary1K s 1 ≤ α) :
    IsSubadditiveFGenerator.{u} (corollary1F α s) := by
  let f := corollary1F α s; let J : ℝ → ℝ := fun x ↦ ∫ t in (1 : ℝ)..x, (x - t) * s t / t ^ 2
  let A : ℝ → ℝ := fun x ↦ ∫ t in (1 : ℝ)..x, s t / t ^ 2
  have hJ_d1 : ∀ x > 0, HasDerivAt J (A x) x ∧ HasDerivAt A (s x / x ^ 2) x :=
    fun _ hx ↦ hasDerivAt_corollary1Integral hs_c2.continuousOn hx
  have hJ_d2 : ∀ x > 0, HasDerivAt (deriv J) (s x / x ^ 2) x := fun x hx ↦
    (hJ_d1 x hx).2.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun t ht ↦ (hJ_d1 t ht).1.deriv)
  have hJ_c4 : ContDiffOn ℝ 4 J (Set.Ioi 0) := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mpr
    ⟨fun x hx ↦ (hJ_d1 x hx).1.differentiableAt.differentiableWithinAt, fun h ↦ absurd h (by simp),
      (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mpr
        ⟨fun x hx ↦ (hJ_d2 x hx).differentiableAt.differentiableWithinAt,
          fun h ↦ absurd h (by simp), (hs_c2.div (contDiffOn_id.pow 2)
            fun _ hx ↦ pow_ne_zero 2 (ne_of_gt hx)).congr fun x hx ↦ (hJ_d2 x hx).deriv⟩⟩
  have hf_c4 : ContDiffOn ℝ 4 f (Set.Ioi 0) := (contDiffOn_const.mul (contDiffOn_id.mul
    fun _ hx ↦ (Real.contDiffAt_log.mpr (ne_of_gt hx)).contDiffWithinAt)).add hJ_c4
  have hf_d1 : ∀ x > 0, HasDerivAt f (α * (Real.log x + 1) + A x) x := fun x hx ↦
    (((((hasDerivAt_id x).fun_mul (Real.hasDerivAt_log hx.ne')).const_mul α).congr_deriv
      (by simp [hx.ne'])).fun_add (hJ_d1 x hx).1)
  have hf_d2 : ∀ x > 0, HasDerivAt (deriv f) (α * x⁻¹ + s x / x ^ 2) x := fun x hx ↦
    (((Real.hasDerivAt_log hx.ne').add_const 1).const_mul α |>.fun_add
      (hJ_d1 x hx).2).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun t ht ↦ (hf_d1 t ht).deriv)
  have hf_cvx : ConvexOn ℝ (Set.Ioi 0) f := convexOn_of_deriv2_nonneg' (convex_Ioi 0)
    (fun x hx ↦ (hf_d1 x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hf_d2 x hx).differentiableAt.differentiableWithinAt) fun x hx ↦ by
      change 0 ≤ deriv (deriv f) x; rw [(hf_d2 x hx).deriv]
      exact add_nonneg (mul_nonneg hα_pos.le (inv_pos.mpr hx).le)
        (div_nonneg (hs_pos x hx).le (sq_nonneg x))
  have hg_eq : ∀ x > 0, x ^ 2 * deriv (deriv f) x = α * x + s x := fun x hx ↦ by
    rw [(hf_d2 x hx).deriv]; field_simp [hx.ne']
  have hg_d1 : ∀ x > 0, deriv (fun t ↦ t ^ 2 * deriv (deriv f) t) x = α + deriv s x :=
    fun x hx ↦ (((((hasDerivAt_id x).const_mul α).fun_add
      (((hs_c2.differentiableOn (by norm_num) x hx).differentiableAt
        (isOpen_Ioi.mem_nhds hx)).hasDerivAt)).congr_deriv (by simp)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun t ht ↦ hg_eq t ht)).deriv
  have hg_d2 : ∀ x > 0,
      deriv (deriv (fun t ↦ t ^ 2 * deriv (deriv f) t)) x = deriv (deriv s) x := fun x hx ↦
    ((((((hs_c2.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).differentiableOn
      (by norm_num) x hx).differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt).const_add
      α).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun t ht ↦ hg_d1 t ht)).deriv
  obtain ⟨ℓ_K, hℓ_K⟩ := concaveOn_supporting_line_at_one hK_conc
  refine isSubadditiveFGenerator_of_diff_cond_Ioi hf_cvx (by simp) hf_c4
    (fun x hx ↦ by rw [hg_d2 x hx]; exact hs_neg x hx) ⟨α, hα_pos, α + ℓ_K, fun x hx ↦ ?_⟩
  rw [hg_eq x hx, hg_d1 x hx, hg_d2 x hx,
    show α * x + s x + 2 * (α + deriv s x - α) ^ 2 / (-deriv (deriv s) x) =
      α * x + corollary1K s x by simp only [corollary1K_apply, add_sub_cancel_left]; ring]
  linarith [hℓ_K x hx]

/-- **Right-hand continuity at `0` for Corollary 1**: under
`IntervalIntegrable (fun t ↦ s t / t) volume 0 1`, `corollary1F α s` is continuous on `[0, ∞)`. -/
theorem corollary1_continuousOn (α : ℝ) {s : ℝ → ℝ} (hs_cont : ContinuousOn s (Set.Ioi 0))
    (hs_int : IntervalIntegrable (fun t ↦ s t / t) volume 0 1) :
    ContinuousOn (corollary1F α s) (Set.Ici 0) := by
  intro x hx; rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
  · rw [ContinuousWithinAt, ← Set.insert_Ioi, nhdsWithin_insert, tendsto_sup]
    refine ⟨tendsto_pure_nhds _ _, ?_⟩
    let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    let G : ℝ → ℝ → ℝ := fun u t ↦ Set.indicator (Set.Ioc u 1) (fun t ↦ (t - u) * s t / t ^ 2) t
    have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
    have h0_eq : (∫ t in (1 : ℝ)..0, (0 - t) * s t / t ^ 2) = ∫ t, s t / t ∂μ := by
      rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg,
        intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_congr_ae measurableSet_Ioc (ae_of_all _ fun t ht ↦ by
        field_simp [ht.1.ne']; ring)
    have hG_eq : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        (∫ t in (1 : ℝ)..u, (u - t) * s t / t ^ 2) = ∫ t, G u t ∂μ := fun u hu ↦ by
      rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg,
        intervalIntegral.integral_of_le hu.2.le, setIntegral_congr_fun measurableSet_Ioc
        (fun t _ ↦ by ring : ∀ t ∈ Set.Ioc u 1, -((u - t) * s t / t ^ 2) = (t - u) * s t / t ^ 2)]
      change _ = ∫ t in Set.Ioc 0 1, G u t; rw [setIntegral_indicator measurableSet_Ioc,
        Set.Ioc_inter_Ioc, max_eq_right hu.1.le, min_self]
    have hJ_lim : Tendsto (fun u ↦ ∫ t in (1 : ℝ)..u, (u - t) * s t / t ^ 2) (𝓝[>] 0)
        (𝓝 (∫ t in (1 : ℝ)..0, (0 - t) * s t / t ^ 2)) := by
      rw [h0_eq]
      refine (tendsto_integral_filter_of_dominated_convergence (F := G) (fun t ↦ ‖s t / t‖)
        (Eventually.mono hIoo fun u _ ↦ (((continuousOn_id.sub continuousOn_const).mul
          (hs_cont.mono Set.Ioc_subset_Ioi_self)).div (continuousOn_id.pow 2) fun _ ht ↦
            pow_ne_zero 2 (ne_of_gt ht.1)).aestronglyMeasurable measurableSet_Ioc |>.indicator
          measurableSet_Ioc)
        (Eventually.mono hIoo fun u hu ↦ (ae_restrict_iff' measurableSet_Ioc).mpr
          (ae_of_all _ fun t ht ↦ by
            dsimp only [G]; by_cases htu : t ∈ Set.Ioc u 1
            · rw [Set.indicator_of_mem htu, Real.norm_eq_abs, Real.norm_eq_abs,
                show (t - u) * s t / t ^ 2 = ((t - u) / t) * (s t / t) by field_simp [ht.1.ne'],
                abs_mul]
              exact mul_le_of_le_one_left (abs_nonneg _) (by
                rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr htu.1.le) ht.1.le), div_le_one ht.1]
                linarith [hu.1])
            · rw [Set.indicator_of_notMem htu, norm_zero]; exact norm_nonneg _))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hs_int).norm
        ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht ↦ by
          refine Tendsto.congr' (Eventually.mono (inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (Iio_mem_nhds ht.1))) fun u hu ↦
              (Set.indicator_of_mem (⟨hu.2, ht.2⟩ : t ∈ Set.Ioc u 1) _).symm) ?_
          rw [show s t / t = (t - 0) * s t / t ^ 2 by field_simp [ht.1.ne']; ring]
          exact ((by fun_prop : Continuous fun u : ℝ ↦ (t - u) * s t / t ^ 2).continuousAt
            (x := 0)).tendsto.mono_left nhdsWithin_le_nhds))).congr'
        (Eventually.mono hIoo fun u hu ↦ (hG_eq u hu).symm)
    exact (((((Real.continuous_mul_log.continuousAt (x := 0)).tendsto.const_mul α).mono_left
      nhdsWithin_le_nhds).add hJ_lim).congr fun _ ↦ rfl)
  · exact (((Real.continuous_mul_log.continuousAt (x := x)).const_mul α).add
      (hasDerivAt_corollary1Integral hs_cont hx_pos).1.continuousAt).continuousWithinAt

/-- **Corollary 1 erratum counterexample**: for $s(t) = 1 + \sqrt{t}$ and $\alpha = 4$, all
hypotheses of Corollary 1 hold and `corollary1F 4 s` is a subadditive generator on $(0, \infty)$,
yet `corollary1F 4 s x → +∞` as `x → 0⁺`, so no continuous extension to $[0, \infty)$ exists. -/
theorem corollary1_counterexample_unbounded_at_zero :
    let s : ℝ → ℝ := fun t ↦ 1 + √t
    ContDiffOn ℝ 2 s (Set.Ioi 0) ∧ (∀ x > 0, 0 < s x) ∧ (∀ x > 0, deriv (deriv s) x < 0) ∧
      ConcaveOn ℝ (Set.Ioi 0) (corollary1K s) ∧ corollary1K s 1 ≤ 4 ∧
      IsSubadditiveFGenerator.{u} (corollary1F 4 s) ∧
      Tendsto (corollary1F 4 s) (𝓝[>] 0) atTop ∧
      ∀ fExt : ℝ → ℝ, Set.EqOn fExt (corollary1F 4 s) (Set.Ioi 0) →
        ¬ ContinuousWithinAt fExt (Set.Ici 0) 0 := by
  let s : ℝ → ℝ := fun t ↦ 1 + √t
  have hs_c2 : ContDiffOn ℝ 2 s (Set.Ioi 0) :=
    contDiffOn_const.add (contDiffOn_id.sqrt fun _ hx ↦ ne_of_gt hx)
  have hs_pos : ∀ x > 0, 0 < s x := fun x _ ↦ add_pos_of_pos_of_nonneg zero_lt_one (sqrt_nonneg x)
  have hs_d1 : ∀ x > 0, deriv s x = (2 * √x)⁻¹ := fun x hx ↦ by
    rw [((Real.hasDerivAt_sqrt hx.ne').const_add 1).deriv, one_div]
  have hs_d2 : ∀ x > 0, deriv (deriv s) x = -(4 * x * √x)⁻¹ := fun x hx ↦ by
    have hsp : 0 < √x := Real.sqrt_pos.mpr hx
    have hi := ((Real.hasDerivAt_sqrt hx.ne').const_mul 2).inv (by positivity)
    rw [show -(2 * (1 / (2 * √x))) / (2 * √x) ^ 2 = -(4 * x * √x)⁻¹ by
      have hsq := Real.sq_sqrt hx.le; field_simp [hsp.ne']; linarith [hsq]] at hi
    exact (hi.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun t ht ↦ hs_d1 t ht)).deriv
  have hs_neg : ∀ x > 0, deriv (deriv s) x < 0 := fun x hx ↦ by
    rw [hs_d2 x hx]; have hsp := Real.sqrt_pos.mpr hx; exact neg_lt_zero.mpr (by positivity)
  have hK_eq : ∀ x > 0, corollary1K s x = 1 + 3 * √x := fun x hx ↦ by
    rw [corollary1K_apply, hs_d1 x hx, hs_d2 x hx]; dsimp [s]
    field_simp [(Real.sqrt_pos.mpr hx).ne']; nlinarith [Real.sq_sqrt hx.le]
  have hK_conc : ConcaveOn ℝ (Set.Ioi 0) (corollary1K s) := ((concaveOn_const 1 (convex_Ioi 0)).add
    ((Real.strictConcaveOn_sqrt.concaveOn.subset (Set.Ioi_subset_Ici le_rfl)
      (convex_Ioi 0)).smul (by norm_num : (0 : ℝ) ≤ 3))).congr fun x hx ↦ (hK_eq x hx).symm
  have hK1 : corollary1K s 1 ≤ 4 := by rw [hK_eq 1 zero_lt_one]; norm_num
  have hgen := isSubadditiveFGenerator_corollary1.{u} hs_c2 hs_pos hs_neg hK_conc (by norm_num) hK1
  have htend : Tendsto (corollary1F 4 s) (𝓝[>] 0) atTop := by
    have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
    have hlow : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        4 * (x * Real.log x) - Real.log x + x - 1 ≤ corollary1F 4 s x := fun x hx ↦ by
      have hsub : Set.uIcc x 1 ⊆ Set.Ioi 0 := by
        rw [Set.uIcc_of_le hx.2.le]; exact fun t ht ↦ lt_of_lt_of_le hx.1 ht.1
      have hi1 : IntervalIntegrable (fun t : ℝ ↦ (t - x) / t ^ 2) volume x 1 :=
        ContinuousOn.intervalIntegrable (((continuousOn_id.sub continuousOn_const).div
          (continuousOn_id.pow 2) fun _ ht ↦ pow_ne_zero 2 (ne_of_gt ht)).mono hsub)
      have hsub_int : (∫ t in x..1, (t - x) / t ^ 2) = -Real.log x + x - 1 := by
        have hd : ∀ t ∈ Set.uIcc x 1,
            HasDerivAt (fun u : ℝ ↦ Real.log u + x * u⁻¹) ((t - x) / t ^ 2) t := fun t ht ↦ by
          have hp : 0 < t := hsub ht
          have d := (Real.hasDerivAt_log hp.ne').fun_add ((hasDerivAt_inv hp.ne').const_mul x)
          rwa [show t⁻¹ + x * -(t ^ 2)⁻¹ = (t - x) / t ^ 2 by field_simp [hp.ne']; ring] at d
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi1]
        simp only [Real.log_one, inv_one, mul_one, zero_add]; field_simp [hx.1.ne']; ring
      have hi2 : IntervalIntegrable (fun t : ℝ ↦ (t - x) * s t / t ^ 2) volume x 1 :=
        ContinuousOn.intervalIntegrable ((((continuousOn_id.sub continuousOn_const).mul
          hs_c2.continuousOn).div (continuousOn_id.pow 2)
          fun _ ht ↦ pow_ne_zero 2 (ne_of_gt ht)).mono hsub)
      have hm := intervalIntegral.integral_mono_on hx.2.le hi1 hi2 fun t ht ↦
        div_le_div_of_nonneg_right (le_mul_of_one_le_right (sub_nonneg.mpr ht.1)
          (by simp only [s]; linarith [Real.sqrt_nonneg t])) (sq_nonneg t)
      rw [hsub_int] at hm; rw [corollary1F_apply, intervalIntegral.integral_symm,
        ← intervalIntegral.integral_neg, intervalIntegral.integral_congr (fun _ _ ↦ by ring :
          ∀ t ∈ Set.uIcc x 1, -((x - t) * s t / t ^ 2) = (t - x) * s t / t ^ 2)]
      linarith
    have h1 : Tendsto (fun x : ℝ ↦ 4 * (x * Real.log x)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((Real.continuous_mul_log.continuousAt (x := 0)).tendsto.const_mul 4).mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto (fun x : ℝ ↦ -Real.log x) (𝓝[>] 0) atTop :=
      Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have h3 : Tendsto (fun x : ℝ ↦ x - (1 : ℝ)) (𝓝[>] 0) (𝓝 (-1)) := by
      simpa using ((tendsto_id.sub tendsto_const_nhds :
        Tendsto (fun x : ℝ ↦ x - (1 : ℝ)) (𝓝 0) (𝓝 (0 - 1)))).mono_left nhdsWithin_le_nhds
    exact tendsto_atTop_mono' (𝓝[>] 0) (Eventually.mono hIoo hlow)
      (((h1.add_atTop h2).atTop_add h3).congr fun x ↦ by ring)
  exact ⟨hs_c2, hs_pos, hs_neg, hK_conc, hK1, hgen, htend, fun fExt heq hcont ↦
    not_tendsto_atTop_of_tendsto_nhds ((hcont.tendsto.mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self)).congr'
      (Eventually.mono (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0) fun _ hx ↦ heq hx))
      htend⟩

end Papers.arxiv_2610_21231
