module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Mroueh, "Barycentric Weak
   Inner-Product Gromov-Wasserstein", arXiv:2608.25145v1, https://arxiv.org/abs/2608.25145v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25145.AnalyticFoundations

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.MeasureTheory.OptimalTransport.Coupling

/-!
# Conditional-Law Weak GW Framework, Admissible Map Geometry, and Moment Reduction

Formalizes Section 3 (`\label{def:generic-wgw}`, `\label{prop:gw-specialization}`), Appendix E
(`\label{rem:conditional-law-relations}`), Section 4 (`\label{lem:feasible-set}`,
`\label{def:wigw}`, `\label{prop:map}`, directionality asymmetry), and Section 5
(`\label{prop:moment}`) of `arXiv:2608.25145`.
Source correspondence: `main.tex` lines 1035–1375, 3666–3829; `proofs_appendix_v_4.tex` 290–447.
-/

public section
noncomputable section
namespace Papers.arxiv_2608_25145

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix Matrix.Norms.Frobenius

variable {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}

private lemma ofReal_sInf_image_eq_biInf {α : Type*} {s : Set α} (hs : s.Nonempty) {f : α → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) :
    ENNReal.ofReal (sInf (f '' s)) = ⨅ (a : α) (_ : a ∈ s), ENNReal.ofReal (f a) := by
  have hbdd : BddBelow (f '' s) := ⟨0, by rintro _ ⟨a, ha, rfl⟩; exact hf a ha⟩
  refine le_antisymm (le_iInf₂ fun a ha ↦ ENNReal.ofReal_le_ofReal (csInf_le hbdd ⟨a, ha, rfl⟩)) ?_
  obtain ⟨a₀, ha₀⟩ := hs; rw [← ENNReal.ofReal_toReal
    (lt_of_le_of_lt (iInf₂_le a₀ ha₀) ENNReal.ofReal_lt_top).ne]
  refine ENNReal.ofReal_le_ofReal (le_csInf ⟨f a₀, a₀, ha₀, rfl⟩ ?_); rintro _ ⟨a, ha, rfl⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (iInf₂_le a ha)).trans_eq
    (ENNReal.toReal_ofReal (hf a ha))
private lemma integral_inner_mul_inner_prod {d₁ d₂ : ℕ} [SFinite μ] {f : Eucl dx → Eucl d₁}
    {g : Eucl dx → Eucl d₂} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun p : Eucl dx × Eucl dx ↦ ⟪f p.1, f p.2⟫ * ⟪g p.1, g p.2⟫) (μ.prod μ) ∧
      (∫ p, ⟪f p.1, f p.2⟫ * ⟪g p.1, g p.2⟫ ∂(μ.prod μ)) =
        ∑ i : Fin d₁, ∑ j : Fin d₂, (∫ x, f x i * g x j ∂μ) ^ 2 := by
  have hpt : (fun p : Eucl dx × Eucl dx ↦ ⟪f p.1, f p.2⟫ * ⟪g p.1, g p.2⟫) =
      fun p ↦ ∑ i : Fin d₁, ∑ j : Fin d₂, (f p.1 i * g p.1 j) * (f p.2 i * g p.2 j) := by
    ext p; rw [eucl_inner_eq_sum, eucl_inner_eq_sum, Finset.sum_mul]; refine Finset.sum_congr rfl ?_
    intro i _; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint := fun (i : Fin d₁) (j : Fin d₂) ↦
    (integrable_coord_mul_of_memLp_two hf hg i j).mul_prod
      (integrable_coord_mul_of_memLp_two hf hg i j)
  refine ⟨hpt ▸ integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j, ?_⟩
  rw [hpt, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint i j).trans
    (Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_prod_mul (fun x ↦ f x i * g x j) (fun x ↦ f x i * g x j), sq])
private lemma integrable_sq_inner_sub_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {d₁ d₂ : ℕ} {ρ₁ : Measure α} {ρ₂ : Measure β}
    {f₁ : α → Eucl d₁} {f₂ : β → Eucl d₁} {g₁ : α → Eucl d₂} {g₂ : β → Eucl d₂}
    (hf₁ : MemLp f₁ 2 ρ₁) (hf₂ : MemLp f₂ 2 ρ₂) (hg₁ : MemLp g₁ 2 ρ₁) (hg₂ : MemLp g₂ 2 ρ₂) :
    Integrable (fun q : α × β ↦ (⟪f₁ q.1, f₂ q.2⟫ - ⟪g₁ q.1, g₂ q.2⟫) ^ 2) (ρ₁.prod ρ₂) := by
  have hqp₁ := Measure.quasiMeasurePreserving_fst (μ := ρ₁) (ν := ρ₂)
  have hqp₂ := Measure.quasiMeasurePreserving_snd (μ := ρ₁) (ν := ρ₂)
  have haesm := (continuous_pow 2 : Continuous fun r : ℝ ↦ r ^ 2).comp_aestronglyMeasurable
    (((hf₁.aestronglyMeasurable.comp_quasiMeasurePreserving hqp₁).inner
      (hf₂.aestronglyMeasurable.comp_quasiMeasurePreserving hqp₂)).sub
      ((hg₁.aestronglyMeasurable.comp_quasiMeasurePreserving hqp₁).inner
        (hg₂.aestronglyMeasurable.comp_quasiMeasurePreserving hqp₂)))
  refine ((((hf₁.integrable_norm_pow two_ne_zero).mul_prod
    (hf₂.integrable_norm_pow two_ne_zero)).fun_add ((hg₁.integrable_norm_pow two_ne_zero).mul_prod
    (hg₂.integrable_norm_pow two_ne_zero))).const_mul 2).mono' haesm
    (Eventually.of_forall fun q ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have htri : |⟪f₁ q.1, f₂ q.2⟫ - ⟪g₁ q.1, g₂ q.2⟫| ≤ ‖f₁ q.1‖ * ‖f₂ q.2‖ + ‖g₁ q.1‖ * ‖g₂ q.2‖ :=
    (abs_sub _ _).trans (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))
  have hsq := pow_le_pow_left₀ (abs_nonneg _) htri 2
  rw [sq_abs] at hsq; nlinarith [sq_nonneg (‖f₁ q.1‖ * ‖f₂ q.2‖ - ‖g₁ q.1‖ * ‖g₂ q.2‖)]
private lemma integrable_wigw_prod
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) {m : Eucl dx → Eucl dy} (hm : MemLp m 2 μ) :
    Integrable (fun p : Eucl dx × Eucl dx ↦ (⟪p.1, p.2⟫ - ⟪m p.1, m p.2⟫) ^ 2) (μ.prod μ) := by
  simpa only [id_eq] using integrable_sq_inner_sub_prod hμ hμ hm hm
private lemma integrable_igw_prod [IsProbabilityMeasure μ]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {π : Measure (Eucl dx × Eucl dy)} (hπ : TauCeti.IsCoupling π μ ν) :
    Integrable (fun q : (Eucl dx × Eucl dy) × (Eucl dx × Eucl dy) ↦
      (⟪q.1.1, q.2.1⟫ - ⟪q.1.2, q.2.2⟫) ^ 2) (π.prod π) := by
  let _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hf := (hπ.measurePreserving_fst.map_eq.symm ▸ hμ).comp_of_map measurable_fst.aemeasurable
  have hg := (hπ.measurePreserving_snd.map_eq.symm ▸ hν).comp_of_map measurable_snd.aemeasurable
  simpa only [id_eq, Function.comp_apply] using integrable_sq_inner_sub_prod hf hf hg hg
private lemma convexOn_univ_sub_sq (a : ℝ) : ConvexOn ℝ Set.univ (fun t : ℝ ↦ (a - t) ^ 2) :=
  ⟨convex_univ, fun x _ y _ u v _ hv huv ↦ by
    simp only [smul_eq_mul]; rw [show u = 1 - v by linarith]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1 - v) hv) (sq_nonneg (x - y))]⟩
private lemma convexOn_univ_norm_sq_eucl {d : ℕ} : ConvexOn ℝ Set.univ (fun z : Eucl d ↦ ‖z‖ ^ 2) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    simp only [eucl_norm_sq_eq_sum, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa only [zero_sub, neg_sq, smul_eq_mul] using
        (convexOn_univ_sub_sq 0).2 (Set.mem_univ (x i)) (Set.mem_univ (y i)) ha hb hab⟩
private lemma integral_condKernel_of_isCoupling {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsProbabilityMeasure μ] {π : Measure (Eucl dx × Eucl dy)} (hπ : TauCeti.IsCoupling π μ ν)
    {f : Eucl dy → E} (hf : Integrable f ν) : have : IsFiniteMeasure π := hπ.isFiniteMeasure
    (∀ᵐ x ∂μ, Integrable f (π.condKernel x)) ∧ Integrable (fun x ↦ ∫ y, f y ∂(π.condKernel x)) μ ∧
      ∫ x, (∫ y, f y ∂(π.condKernel x)) ∂μ = ∫ y, f y ∂ν := by
  let _ : IsFiniteMeasure π := hπ.isFiniteMeasure
  have hf_c : Integrable f (π.condKernel ∘ₘ μ) := hπ.condKernel_comp.symm ▸ hf
  have hf_k : Integrable f ((π.condKernel ∘ₖ Kernel.const Unit μ) ()) :=
    Measure.comp_eq_comp_const_apply.symm ▸ hf_c
  refine ⟨Measure.ae_integrable_of_integrable_comp hf_c, by simpa using hf_k.integral_comp, ?_⟩
  have heq : ∫ x, (∫ y, f y ∂(π.condKernel x)) ∂μ = ∫ y, f y ∂(π.condKernel ∘ₘ μ) := by
    rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp hf_k]; simp
  exact heq.trans (by rw [hπ.condKernel_comp])
private lemma ae_condKernel_moments_of_isCoupling [IsProbabilityMeasure μ]
    (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) {π : Measure (Eucl dx × Eucl dy)}
    (hπ : TauCeti.IsCoupling π μ ν) : have : IsFiniteMeasure π := hπ.isFiniteMeasure
    ∀ᵐ x ∂μ, HasFiniteFirstMoment (π.condKernel x) ∧
      MemLp (id : Eucl dy → Eucl dy) 2 (π.condKernel x) := by
  let _ : IsFiniteMeasure π := hπ.isFiniteMeasure
  let _ : IsProbabilityMeasure ν := hπ.isProbabilityMeasure_right
  filter_upwards [(integral_condKernel_of_isCoupling hπ
      (hasFiniteFirstMoment_of_memLp_two hν).integrable_id).1,
    (integral_condKernel_of_isCoupling hπ (hν.integrable_norm_pow two_ne_zero)).1] with x hx1 hx2
  exact ⟨hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hx1⟩,
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr hx2⟩
private lemma wigwMapObj_congr_ae {m₁ m₂ : Eucl dx → Eucl dy}
    (h : m₁ =ᵐ[μ] m₂) : wigwMapObj μ m₁ = wigwMapObj μ m₂ := by
  rw [wigwMapObj_def, wigwMapObj_def]; refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae h] with p hp1 hp2; rw [hp1, hp2]

/-- Nonnegativity of $\mathrm{wIGW}_{\mathrm{bar}}^2(\mu, \nu) \ge 0$. -/
theorem wigwSq_nonneg (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) : 0 ≤ wigwSq μ ν := by
  rw [wigwSq_def]; refine Real.sInf_nonneg ?_
  rintro _ ⟨π, _, rfl⟩; dsimp only; rw [wigwMapObj_def]; exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Exact square identity $\mathrm{wIGW}(\mu, \nu)^2 = \mathrm{wIGW}^2(\mu, \nu)$. -/
@[simp, grind =]
theorem wigw_sq (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) : wigw μ ν ^ 2 = wigwSq μ ν := by
  rw [wigw_def, Real.sq_sqrt (wigwSq_nonneg μ ν)]

/-! ### Section 3 & Appendix E: Conditional-law weak GW framework and relations -/
/-- Disintegration $\mu$-null invariance for conditional-law weak GW. -/
theorem weakGW_congr_disintegration {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] (cX : X → X → ℝ)
    (liftC : ℝ → Measure Y → Measure Y → ℝ≥0∞) {μ : Measure X} [IsProbabilityMeasure μ]
    {ν : Measure Y} {π : Measure (X × Y)} (hπ : TauCeti.IsCoupling π μ ν)
    (κ : Kernel X Y) [IsMarkovKernel κ] (hκ : μ ⊗ₘ κ = π) :
    have : IsFiniteMeasure π := hπ.isFiniteMeasure
    (κ =ᵐ[μ] π.condKernel) ∧ ∫⁻ p, liftC (cX p.1 p.2) (κ p.1) (κ p.2) ∂(μ.prod μ) =
      ∫⁻ p, liftC (cX p.1 p.2) (π.condKernel p.1) (π.condKernel p.2) ∂(μ.prod μ) := by
  let _ : IsFiniteMeasure π := hπ.isFiniteMeasure
  have hae : κ =ᵐ[μ] π.condKernel := (hπ.ae_eq_condKernel_iff_compProd_eq κ).2 hκ
  refine ⟨hae, lintegral_congr_ae ?_⟩; filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae,
    Measure.quasiMeasurePreserving_snd.ae hae] with p hp1 hp2; rw [hp1, hp2]

/-- Coupling-level Tonelli identity for the averaging lift $\mathfrak{C}_{\mathrm{GW}}$. -/
theorem lintegral_gwAveragedLift_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] {cX : X → X → ℝ} (hcX : Measurable (Function.uncurry cX))
    {cY : Y → Y → ℝ} (hcY : Measurable (Function.uncurry cY)) {lossL : ℝ → ℝ → ℝ≥0∞}
    (hL : Measurable (Function.uncurry lossL)) {μ : Measure X} [IsProbabilityMeasure μ]
    {ν : Measure Y} {π : Measure (X × Y)} (hπ : TauCeti.IsCoupling π μ ν) :
    have : IsFiniteMeasure π := hπ.isFiniteMeasure
    ∫⁻ p, gwAveragedLift lossL cY (cX p.1 p.2) (π.condKernel p.1) (π.condKernel p.2) ∂(μ.prod μ) =
      ∫⁻ q, lossL (cX q.1.1 q.2.1) (cY q.1.2 q.2.2) ∂(π.prod π) := by
  let _ : IsFiniteMeasure π := hπ.isFiniteMeasure
  let _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure; dsimp only
  have hF : Measurable (fun q : (X × Y) × (X × Y) ↦ lossL (cX q.1.1 q.2.1) (cY q.1.2 q.2.2)) :=
    hL.comp ((hcX.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
      (hcY.comp (measurable_fst.snd.prodMk measurable_snd.snd)))
  have hH : Measurable (fun p : X × X ↦
      gwAveragedLift lossL cY (cX p.1 p.2) (π.condKernel p.1) (π.condKernel p.2)) := by
    let κP := (π.condKernel.comap Prod.fst measurable_fst) ×ₖ
      (π.condKernel.comap Prod.snd measurable_snd)
    have h1 : Measurable (Function.uncurry fun (p : X × X) (q : Y × Y) ↦
        lossL (cX p.1 p.2) (cY q.1 q.2)) :=
      hL.comp ((hcX.comp measurable_fst).prodMk (hcY.comp measurable_snd))
    have heq : (fun p : X × X ↦ gwAveragedLift lossL cY (cX p.1 p.2) (π.condKernel p.1)
        (π.condKernel p.2)) = fun p ↦ ∫⁻ q, lossL (cX p.1 p.2) (cY q.1 q.2) ∂(κP p) := by
      ext p; rw [gwAveragedLift_def, Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply]
    exact heq ▸ h1.lintegral_kernel_prod_right
  rw [lintegral_prod _ hH.aemeasurable, lintegral_prod _ hF.aemeasurable]
  conv_rhs => rw [← hπ.compProd_condKernel, Measure.lintegral_compProd hF.lintegral_prod_right]
  refine lintegral_congr fun x₁ ↦ ?_
  simp_rw [show ∀ x₂ : X, gwAveragedLift lossL cY (cX x₁ x₂) (π.condKernel x₁) (π.condKernel x₂) =
      ∫⁻ y₁, (∫⁻ y₂, lossL (cX x₁ x₂) (cY y₁ y₂) ∂(π.condKernel x₂)) ∂(π.condKernel x₁) from
    fun x₂ ↦ (gwAveragedLift_def _ _ _ _ _).trans
      (lintegral_prod _ (hL.comp (measurable_const.prodMk hcY)).aemeasurable)]
  have hm0 : Measurable (Function.uncurry fun (r : X × Y) (y₂ : Y) ↦
      lossL (cX x₁ r.1) (cY r.2 y₂)) :=
    hL.comp ((hcX.comp (measurable_const.prodMk measurable_fst.fst)).prodMk
      (hcY.comp (measurable_fst.snd.prodMk measurable_snd)))
  have hinner : Measurable (fun r : X × Y ↦
      ∫⁻ y₂, lossL (cX x₁ r.1) (cY r.2 y₂) ∂(π.condKernel r.1)) := by
    simpa only [Kernel.comap_apply] using
      hm0.lintegral_kernel_prod_right (κ := π.condKernel.comap Prod.fst measurable_fst)
  rw [lintegral_lintegral_swap hinner.aemeasurable]
  exact lintegral_congr fun y₁ ↦ (Measure.lintegral_compProd (hL.comp
    ((hcX.comp (measurable_const.prodMk measurable_fst)).prodMk
      (hcY.comp (measurable_const.prodMk measurable_snd))))).symm

/-- Ordinary GW is an exact specialization of conditional-law weak GW. -/
theorem weakGW_averagedLift_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] {cX : X → X → ℝ} (hcX : Measurable (Function.uncurry cX))
    {cY : Y → Y → ℝ} (hcY : Measurable (Function.uncurry cY)) {lossL : ℝ → ℝ → ℝ≥0∞}
    (hL : Measurable (Function.uncurry lossL)) (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) : weakGW cX (gwAveragedLift lossL cY) μ ν =
      ⨅ (π : Measure (X × Y)) (_ : TauCeti.IsCoupling π μ ν),
        ∫⁻ q, lossL (cX q.1.1 q.2.1) (cY q.1.2 q.2.2) ∂(π.prod π) := by
  rw [weakGW_def]
  exact iInf_congr fun π ↦ iInf_congr fun hπ ↦ lintegral_gwAveragedLift_eq hcX hcY hL hπ

/-- Euclidean inner-product specialization recovering $\mathrm{IGW}^2(\mu, \nu)$. -/
theorem weakGW_averagedLift_igw [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) :
    weakGW (fun x x' : Eucl dx ↦ ⟪x, x'⟫) (gwAveragedLift
        (fun a b : ℝ ↦ ENNReal.ofReal ((a - b) ^ 2)) (fun y y' : Eucl dy ↦ ⟪y, y'⟫)) μ ν =
        ENNReal.ofReal (igwSq μ ν) ∧ (weakGW (fun x x' : Eucl dx ↦ ⟪x, x'⟫) (gwAveragedLift
        (fun a b : ℝ ↦ ENNReal.ofReal ((a - b) ^ 2)) (fun y y' : Eucl dy ↦ ⟪y, y'⟫)) μ ν).toReal =
        igwSq μ ν := by
  have hL : Measurable (Function.uncurry fun a b : ℝ ↦ ENNReal.ofReal ((a - b) ^ 2)) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2).measurable.ennreal_ofReal
  have hnn : 0 ≤ igwSq μ ν := by
    rw [igwSq_def]; refine Real.sInf_nonneg ?_
    rintro _ ⟨π, _, rfl⟩; rw [igwCouplingObj_def]; exact integral_nonneg fun _ ↦ sq_nonneg _
  suffices heq : weakGW (fun x x' : Eucl dx ↦ ⟪x, x'⟫) (gwAveragedLift
      (fun a b : ℝ ↦ ENNReal.ofReal ((a - b) ^ 2)) (fun y y' : Eucl dy ↦ ⟪y, y'⟫)) μ ν =
      ENNReal.ofReal (igwSq μ ν) from ⟨heq, by rw [heq, ENNReal.toReal_ofReal hnn]⟩
  rw [weakGW_averagedLift_eq continuous_inner.measurable continuous_inner.measurable hL, igwSq_def,
    ofReal_sInf_image_eq_biInf ⟨μ.prod ν, TauCeti.isCoupling_prod μ ν⟩
      (fun π _ ↦ by rw [igwCouplingObj_def]; exact integral_nonneg fun _ ↦ sq_nonneg _)]
  exact iInf_congr fun π ↦ iInf_congr fun hπ ↦ by
    rw [igwCouplingObj_def, ← ofReal_integral_eq_lintegral_ofReal (integrable_igw_prod hμ hν hπ)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]

/-- Kernel inner-product conditional-law relation identity. -/
theorem kernelIPRelation_eq_double_integral {Y H : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ψ : Y → H}
    {ρ ρ' : Measure Y} [SFinite ρ] [SFinite ρ'] (hρ : Integrable ψ ρ) (hρ' : Integrable ψ ρ') :
    kernelIPRelation ψ ρ ρ' = ∫ q, ⟪ψ q.1, ψ q.2⟫ ∂(ρ.prod ρ') := by
  have haesm : AEStronglyMeasurable (fun q : Y × Y ↦ ⟪ψ q.1, ψ q.2⟫) (ρ.prod ρ') :=
    (hρ.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).inner
      (hρ'.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hint : Integrable (fun q : Y × Y ↦ ⟪ψ q.1, ψ q.2⟫) (ρ.prod ρ') :=
    (hρ.norm.mul_prod hρ'.norm).mono' haesm
      (Eventually.of_forall fun _ ↦ (Real.norm_eq_abs _).trans_le (abs_real_inner_le_norm _ _))
  rw [integral_prod _ hint, kernelIPRelation_def]
  simp_rw [show ∀ y : Y, ∫ y', ⟪ψ y, ψ y'⟫ ∂ρ' = ⟪ψ y, ∫ y', ψ y' ∂ρ'⟫ from fun y ↦ by
    simpa only [innerSL_apply_apply] using (innerSL ℝ (ψ y)).integral_comp_comm hρ']
  simpa only [ContinuousLinearMap.flip_apply, innerSL_apply_apply] using
    (((innerSL ℝ).flip (∫ y', ψ y' ∂ρ')).integral_comp_comm hρ).symm
private lemma memLp_two_condMeanMap [IsProbabilityMeasure μ]
    (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) {π : Measure (Eucl dx × Eucl dy)}
    (hπ : TauCeti.IsCoupling π μ ν) : Measurable (condMeanMap π) ∧ MemLp (condMeanMap π) 2 μ ∧
      ∫ x, ‖condMeanMap π x‖ ^ 2 ∂μ ≤ secondMoment ν := by
  let _ : IsFiniteMeasure π := hπ.isFiniteMeasure
  have hmeas : Measurable (condMeanMap π) := by
    rw [funext (condMeanMap_apply π)]
    exact measurable_id.stronglyMeasurable.integral_kernel.measurable
  obtain ⟨_, hdom, hdom_eq⟩ := integral_condKernel_of_isCoupling hπ
    (hν.integrable_norm_pow two_ne_zero)
  have hae_le : ∀ᵐ x ∂μ, ‖condMeanMap π x‖ ^ 2 ≤ ∫ y, ‖y‖ ^ 2 ∂(π.condKernel x) := by
    filter_upwards [ae_condKernel_moments_of_isCoupling hν hπ] with x ⟨hx1, hx2⟩
    rw [condMeanMap_apply]
    exact convexOn_univ_norm_sq_eucl.map_integral_le (by fun_prop) isClosed_univ
      (Eventually.of_forall fun _ ↦ Set.mem_univ _) hx1.integrable_id
      (hx2.integrable_norm_pow two_ne_zero)
  have hint_sq : Integrable (fun x : Eucl dx ↦ ‖condMeanMap π x‖ ^ 2) μ :=
    hdom.mono' (hmeas.norm.pow_const 2).aestronglyMeasurable
      (hae_le.mono fun _ hx ↦ by rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
  exact ⟨hmeas, (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).mpr hint_sq,
    (integral_mono_ae hint_sq hdom hae_le).trans_eq (hdom_eq.trans (secondMoment_def ν).symm)⟩

/-- Identification of squared barycentric wIGW with the aggregated $D_{\mathrm{bar}}$ weak GW. -/
theorem weakGW_barycentric_eq_wigwSq [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) :
    weakGW (fun x x' : Eucl dx ↦ ⟪x, x'⟫)
        (gwAggregatedLift (fun a b : ℝ ↦ ENNReal.ofReal ((a - b) ^ 2)) barycentricCondRelation)
        μ ν = ENNReal.ofReal (wigwSq μ ν) ∧ (weakGW (fun x x' : Eucl dx ↦ ⟪x, x'⟫)
        (gwAggregatedLift (fun a b : ℝ ↦ ENNReal.ofReal ((a - b) ^ 2)) barycentricCondRelation)
        μ ν).toReal = wigwSq μ ν := by
  suffices heq : weakGW (fun x x' : Eucl dx ↦ ⟪x, x'⟫)
      (gwAggregatedLift (fun a b : ℝ ↦ ENNReal.ofReal ((a - b) ^ 2)) barycentricCondRelation)
      μ ν = ENNReal.ofReal (wigwSq μ ν) from
    ⟨heq, by rw [heq, ENNReal.toReal_ofReal (wigwSq_nonneg μ ν)]⟩
  rw [weakGW_def, wigwSq_def, ofReal_sInf_image_eq_biInf ⟨μ.prod ν, TauCeti.isCoupling_prod μ ν⟩
    (fun π _ ↦ by rw [wigwMapObj_def]; exact integral_nonneg fun _ ↦ sq_nonneg _)]
  refine iInf_congr fun π ↦ iInf_congr fun hπ ↦ ?_; let _ : IsFiniteMeasure π := hπ.isFiniteMeasure
  have hae_mom := ae_condKernel_moments_of_isCoupling hν hπ
  rw [show (∫⁻ p, gwAggregatedLift (fun a b : ℝ ↦ ENNReal.ofReal ((a - b) ^ 2))
        barycentricCondRelation ⟪p.1, p.2⟫ (π.condKernel p.1) (π.condKernel p.2) ∂(μ.prod μ)) =
      ∫⁻ p, ENNReal.ofReal ((⟪p.1, p.2⟫ - ⟪condMeanMap π p.1, condMeanMap π p.2⟫) ^ 2)
        ∂(μ.prod μ) by
      refine lintegral_congr_ae ?_; filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_mom,
        Measure.quasiMeasurePreserving_snd.ae hae_mom] with p hp1 hp2
      rw [gwAggregatedLift_def, barycentricCondRelation_of_hasFiniteFirstMoment hp1.1 hp2.1,
        measureBarycenter_def, measureBarycenter_def, condMeanMap_apply, condMeanMap_apply],
    wigwMapObj_def, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_wigw_prod hμ (memLp_two_condMeanMap hν hπ).2.1)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]

/-- Pointwise $(\mu \otimes \mu)$-a.e. and integrated conditional Jensen inequalities. -/
theorem wigwMapObj_condMeanMap_le_igwCouplingObj [IsProbabilityMeasure μ]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {π : Measure (Eucl dx × Eucl dy)} (hπ : TauCeti.IsCoupling π μ ν) :
    (have : IsFiniteMeasure π := hπ.isFiniteMeasure
      ∀ᵐ p ∂(μ.prod μ), (⟪p.1, p.2⟫ - ⟪condMeanMap π p.1, condMeanMap π p.2⟫) ^ 2 ≤
        ∫ q, (⟪p.1, p.2⟫ - ⟪q.1, q.2⟫) ^ 2 ∂((π.condKernel p.1).prod (π.condKernel p.2))) ∧
      wigwMapObj μ (condMeanMap π) ≤ igwCouplingObj π := by
  let _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hae_mom := ae_condKernel_moments_of_isCoupling hν hπ
  have hae_j : ∀ᵐ p ∂(μ.prod μ), (⟪p.1, p.2⟫ - ⟪condMeanMap π p.1, condMeanMap π p.2⟫) ^ 2 ≤
      ∫ q, (⟪p.1, p.2⟫ - ⟪q.1, q.2⟫) ^ 2 ∂((π.condKernel p.1).prod (π.condKernel p.2)) ∧
      Integrable (fun q : Eucl dy × Eucl dy ↦ (⟪p.1, p.2⟫ - ⟪q.1, q.2⟫) ^ 2)
        ((π.condKernel p.1).prod (π.condKernel p.2)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_mom,
      Measure.quasiMeasurePreserving_snd.ae hae_mom] with p ⟨hp1_1, hp1_2⟩ ⟨hp2_1, hp2_2⟩
    set ρ₁ := π.condKernel p.1; set ρ₂ := π.condKernel p.2
    have hint_ip : Integrable (fun q : Eucl dy × Eucl dy ↦ ⟪q.1, q.2⟫) (ρ₁.prod ρ₂) :=
      (hp1_1.integrable_id.norm.mul_prod hp2_1.integrable_id.norm).mono'
        continuous_inner.aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ (Real.norm_eq_abs _).trans_le (abs_real_inner_le_norm _ _))
    have hint_sq : Integrable (fun q : Eucl dy × Eucl dy ↦ (⟪p.1, p.2⟫ - ⟪q.1, q.2⟫) ^ 2)
        (ρ₁.prod ρ₂) := by
      simpa only [id_eq] using
        integrable_sq_inner_sub_prod (memLp_const p.1) (memLp_const p.2) hp1_2 hp2_2
    refine ⟨?_, hint_sq⟩; rw [condMeanMap_apply, condMeanMap_apply,
      show ⟪∫ y, y ∂ρ₁, ∫ y', y' ∂ρ₂⟫ = ∫ q, ⟪q.1, q.2⟫ ∂(ρ₁.prod ρ₂) by
        simpa only [kernelIPRelation_def, id_eq] using
          kernelIPRelation_eq_double_integral hp1_1.integrable_id hp2_1.integrable_id]
    exact (convexOn_univ_sub_sq ⟪p.1, p.2⟫).map_integral_le (by fun_prop) isClosed_univ
      (Eventually.of_forall fun _ ↦ Set.mem_univ _) hint_ip hint_sq
  refine ⟨hae_j.mono fun _ hp ↦ hp.1, ?_⟩; have hnn_igw : 0 ≤ igwCouplingObj π := by
    rw [igwCouplingObj_def]; exact integral_nonneg fun _ ↦ sq_nonneg _
  have hL : Measurable (Function.uncurry fun a b : ℝ ↦ ENNReal.ofReal ((a - b) ^ 2)) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2).measurable.ennreal_ofReal
  rw [← ENNReal.ofReal_le_ofReal_iff hnn_igw, wigwMapObj_def, ofReal_integral_eq_lintegral_ofReal
      (integrable_wigw_prod hμ (memLp_two_condMeanMap hν hπ).2.1)
      (Eventually.of_forall fun _ ↦ sq_nonneg _), igwCouplingObj_def,
    ofReal_integral_eq_lintegral_ofReal (integrable_igw_prod hμ hν hπ)
      (Eventually.of_forall fun _ ↦ sq_nonneg _),
    ← lintegral_gwAveragedLift_eq (cX := fun x x' : Eucl dx ↦ ⟪x, x'⟫) continuous_inner.measurable
      (cY := fun y y' : Eucl dy ↦ ⟪y, y'⟫) continuous_inner.measurable hL hπ]
  refine lintegral_mono_ae (hae_j.mono fun p ⟨hj, hint_q⟩ ↦ ?_); rw [gwAveragedLift_def]
  exact (ENNReal.ofReal_le_ofReal hj).trans_eq
    (ofReal_integral_eq_lintegral_ofReal hint_q (Eventually.of_forall fun _ ↦ sq_nonneg _))

/-- Maximal covariance relation identity on $\mathcal{P}_2(\mathbb{R}^{d_y})$. -/
theorem maxCovRelation_eq_half_moments_sub_wasserstein {ρ ρ' : Measure (Eucl dy)}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (hρ : MemLp (id : Eucl dy → Eucl dy) 2 ρ) (hρ' : MemLp (id : Eucl dy → Eucl dy) 2 ρ') :
    maxCovRelation ρ ρ' =
      (1 / 2 : ℝ) * (secondMoment ρ + secondMoment ρ' - (wassersteinCondRelation ρ ρ') ^ 2) := by
  set S : Set (Measure (Eucl dy × Eucl dy)) := { ω | TauCeti.IsCoupling ω ρ ρ' }
  have hS_ne : S.Nonempty := ⟨ρ.prod ρ', TauCeti.isCoupling_prod ρ ρ'⟩
  have hmom_ρ := memLp_id_two_iff_hasFiniteMoment.mp hρ
  have hmom_ρ' := memLp_id_two_iff_hasFiniteMoment.mp hρ'
  have hd : Measurable (fun z : Eucl dy × Eucl dy ↦ edist z.1 z.2) := continuous_edist.measurable
  have hw_fin : TauCeti.wassersteinEDist 2 ρ ρ' ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment hd hmom_ρ).mp hmom_ρ'
  set g : Measure (Eucl dy × Eucl dy) → ℝ := fun ω ↦ ∫ q, ‖q.1 - q.2‖ ^ 2 ∂ω
  have hω_int : ∀ ω ∈ S, Integrable (fun q : Eucl dy × Eucl dy ↦ ‖q.1 - q.2‖ ^ 2) ω ∧
      ∫ q, ⟪q.1, q.2⟫ ∂ω = (1 / 2 : ℝ) * (secondMoment ρ + secondMoment ρ' - g ω) := by
    intro ω hω; let _ : IsProbabilityMeasure ω := hω.isProbabilityMeasure
    have h1 : Integrable (fun q : Eucl dy × Eucl dy ↦ ‖q.1‖ ^ 2) ω :=
      hω.integrable_comp_fst (hρ.integrable_norm_pow two_ne_zero)
    have h2 : Integrable (fun q : Eucl dy × Eucl dy ↦ ‖q.2‖ ^ 2) ω :=
      hω.integrable_comp_snd (hρ'.integrable_norm_pow two_ne_zero)
    have hsub := TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment (hω.fst_eq.symm ▸ hmom_ρ)
      (hω.snd_eq.symm ▸ hmom_ρ')
    refine ⟨hsub, ?_⟩; rw [show (fun q : Eucl dy × Eucl dy ↦ ⟪q.1, q.2⟫) =
        fun q ↦ (1 / 2 : ℝ) * ((‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) - ‖q.1 - q.2‖ ^ 2) by
        ext q; rw [norm_sub_sq_real]; ring,
      integral_const_mul, integral_sub (h1.fun_add h2) hsub, integral_add h1 h2,
      hω.integral_comp_fst (f := fun z : Eucl dy ↦ ‖z‖ ^ 2) (by fun_prop),
      hω.integral_comp_snd (f := fun z : Eucl dy ↦ ‖z‖ ^ 2) (by fun_prop),
      secondMoment_def, secondMoment_def]
  have hw_sq : (wassersteinCondRelation ρ ρ') ^ 2 = sInf (g '' S) := by
    have hnn_rhs : 0 ≤ sInf (g '' S) :=
      Real.sInf_nonneg (by rintro _ ⟨ω, _, rfl⟩; exact integral_nonneg fun _ ↦ sq_nonneg _)
    have hofReal_eq : ENNReal.ofReal ((wassersteinCondRelation ρ ρ') ^ 2) =
        ENNReal.ofReal (sInf (g '' S)) := by
      rw [wassersteinCondRelation_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hw_fin, show TauCeti.wassersteinEDist 2 ρ ρ' ^ 2 =
          TauCeti.transportCost (fun z : Eucl dy × Eucl dy ↦ edist z.1 z.2 ^ (2 : ℝ)) ρ ρ' by
          simpa using TauCeti.wassersteinEDist_rpow_eq_transportCost hd (p := 2)
            two_ne_zero ENNReal.ofNat_ne_top ρ ρ', TauCeti.transportCost_def,
        ofReal_sInf_image_eq_biInf hS_ne (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
      refine iInf_congr fun ω ↦ iInf_congr fun hω ↦ ?_
      simp_rw [show ∀ q : Eucl dy × Eucl dy, edist q.1 q.2 ^ (2 : ℝ) =
          ENNReal.ofReal (‖q.1 - q.2‖ ^ 2) from fun q ↦ by
        rw [eDist_eq_eNorm_sub, ← ofReal_norm, ENNReal.rpow_two,
          ← ENNReal.ofReal_pow (norm_nonneg _)]]
      exact (ofReal_integral_eq_lintegral_ofReal (hω_int ω hω).1
        (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
    have h1 := congrArg ENNReal.toReal hofReal_eq
    rwa [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal hnn_rhs] at h1
  set C : ℝ := secondMoment ρ + secondMoment ρ'
  rw [maxCovRelation_def, hw_sq, Set.image_congr (fun ω hω ↦ (hω_int ω hω).2)]
  have hg_bdd : BddBelow (g '' S) :=
    ⟨0, by rintro _ ⟨ω, _, rfl⟩; exact integral_nonneg fun _ ↦ sq_nonneg _⟩
  have hsup_bdd : BddAbove ((fun ω ↦ (1 / 2 : ℝ) * (C - g ω)) '' S) := ⟨(1 / 2 : ℝ) * C, by
    rintro _ ⟨ω, _, rfl⟩; dsimp; linarith [show 0 ≤ g ω from integral_nonneg fun _ ↦ sq_nonneg _]⟩
  refine le_antisymm (csSup_le (Set.Nonempty.image _ hS_ne) ?_) ?_
  · rintro _ ⟨ω, hω, rfl⟩; dsimp only; linarith [csInf_le hg_bdd ⟨ω, hω, rfl⟩]
  · linarith [show C - 2 * sSup ((fun ω ↦ (1 / 2 : ℝ) * (C - g ω)) '' S) ≤ sInf (g '' S) from by
      refine le_csInf (Set.Nonempty.image g hS_ne) ?_
      rintro _ ⟨ω, hω, rfl⟩; linarith [le_csSup hsup_bdd ⟨ω, hω, rfl⟩]]

/-- Nonnegativity of the kernel MMD conditional-law relation. -/
theorem kernelMMDRelation_nonneg {Y H : Type*} [MeasurableSpace Y] [NormedAddCommGroup H]
    [NormedSpace ℝ H] (ψ : Y → H) (ρ ρ' : Measure Y) : 0 ≤ kernelMMDRelation ψ ρ ρ' := by
  rw [kernelMMDRelation_def]; exact norm_nonneg _

/-- Diagonal vanishing of the kernel MMD relation: $D_k^{\mathrm{MMD}}(\rho, \rho) = 0$. -/
@[simp, grind =]
theorem kernelMMDRelation_self {Y H : Type*} [MeasurableSpace Y] [NormedAddCommGroup H]
    [NormedSpace ℝ H] (ψ : Y → H) (ρ : Measure Y) : kernelMMDRelation ψ ρ ρ = 0 := by
  rw [kernelMMDRelation_def, sub_self, norm_zero]

/-- Symmetry of the kernel MMD relation. -/
theorem kernelMMDRelation_symm {Y H : Type*} [MeasurableSpace Y] [NormedAddCommGroup H]
    [NormedSpace ℝ H] (ψ : Y → H) (ρ ρ' : Measure Y) :
    kernelMMDRelation ψ ρ ρ' = kernelMMDRelation ψ ρ' ρ := by
  rw [kernelMMDRelation_def, kernelMMDRelation_def, norm_sub_rev]

/-- Triangle inequality for the kernel MMD pseudometric on measures. -/
theorem kernelMMDRelation_triangle {Y H : Type*} [MeasurableSpace Y] [NormedAddCommGroup H]
    [NormedSpace ℝ H] (ψ : Y → H) (ρ₁ ρ₂ ρ₃ : Measure Y) :
    kernelMMDRelation ψ ρ₁ ρ₃ ≤ kernelMMDRelation ψ ρ₁ ρ₂ + kernelMMDRelation ψ ρ₂ ρ₃ := by
  rw [kernelMMDRelation_def, kernelMMDRelation_def, kernelMMDRelation_def]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

/-! ### Section 4: Admissible map set geometry and coupling/map equivalence -/
private lemma hasFiniteFirstMoment_map_of_memLp [IsProbabilityMeasure μ] {f : Eucl dx → Eucl dy}
    (hf_aem : AEMeasurable f μ) (hf : MemLp f 2 μ) : HasFiniteFirstMoment (μ.map f) := by
  have : IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf_aem).mpr ‹_›
  exact hasFiniteFirstMoment_iff.mpr ⟨inferInstance,
    (integrable_map_measure aestronglyMeasurable_id hf_aem).mpr (hf.integrable one_le_two)⟩
private lemma hasFiniteFirstMoment_lpPushforward [IsProbabilityMeasure μ] (m : Lp (Eucl dy) 2 μ) :
    HasFiniteFirstMoment (lpPushforward m) := by
  rw [lpPushforward_def]
  exact hasFiniteFirstMoment_map_of_memLp (Lp.aestronglyMeasurable m).aemeasurable (Lp.memLp m)
private lemma integral_lpPushforward_eq (m : Lp (Eucl dy) 2 μ) {u : Eucl dy → ℝ}
    (hu : Continuous u) : ∫ z, u z ∂(lpPushforward m) = ∫ x, u (m x) ∂μ := by
  rw [lpPushforward_def]
  exact integral_map (Lp.aestronglyMeasurable m).aemeasurable hu.aestronglyMeasurable
private lemma integrable_lipschitz_comp_lp [IsProbabilityMeasure μ] (q : Lp (Eucl dy) 2 μ)
    {K : ℝ≥0} {u : Eucl dy → ℝ} (hu_lip : LipschitzWith K u) : Integrable (fun x ↦ u (q x)) μ := by
  let _ : IsProbabilityMeasure (lpPushforward q) :=
    (hasFiniteFirstMoment_lpPushforward q).isProbabilityMeasure
  have hq := integrable_of_lipschitzWith_of_integrable_id
    (hasFiniteFirstMoment_lpPushforward q).integrable_id hu_lip
  rw [lpPushforward_def] at hq; exact (integrable_map_measure hu_lip.continuous.aestronglyMeasurable
    (Lp.aestronglyMeasurable q).aemeasurable).mp hq
private lemma lp_norm_sq_eq_integral (m : Lp (Eucl dy) 2 μ) : ‖m‖ ^ 2 = ∫ x, ‖m x‖ ^ 2 ∂μ := by
  rw [← @real_inner_self_eq_norm_sq (Lp (Eucl dy) 2 μ) _ _ m, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_self_eq_norm_sq (m x))

/-- Convexity of $\mathcal{C}_\nu$ in $L^2(\mu; \mathbb{R}^{d_y})$. -/
theorem convex_admissibleMapSet [IsProbabilityMeasure μ] : Convex ℝ (admissibleMapSet μ ν) := by
  intro m₀ hm₀ m₁ hm₁ a b ha hb hab
  rw [mem_admissibleMapSet_iff] at hm₀ hm₁ ⊢; rw [convexOrder_iff_forall_lipschitz]
  refine ⟨hasFiniteFirstMoment_lpPushforward (a • m₀ + b • m₁), hm₀.hasFiniteFirstMoment_right,
    fun K u hu_conv hu_lip ↦ ?_⟩; rw [integral_lpPushforward_eq _ hu_lip.continuous]
  have hae_ineq : ∀ᵐ x ∂μ,
      u ((a • m₀ + b • m₁ : Lp (Eucl dy) 2 μ) x) ≤ a * u (m₀ x) + b * u (m₁ x) := by
    filter_upwards [Lp.coeFn_add (a • m₀) (b • m₁), Lp.coeFn_smul a m₀, Lp.coeFn_smul b m₁]
      with x hadd h0 h1
    simp only [Pi.add_apply, Pi.smul_apply] at hadd h0 h1; rw [hadd, h0, h1]
    simpa only [smul_eq_mul] using hu_conv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hle0 := (integral_lpPushforward_eq m₀ hu_lip.continuous).symm.trans_le
    ((convexOrder_iff_forall_lipschitz.mp hm₀).2.2 K u hu_conv hu_lip)
  have hle1 := (integral_lpPushforward_eq m₁ hu_lip.continuous).symm.trans_le
    ((convexOrder_iff_forall_lipschitz.mp hm₁).2.2 K u hu_conv hu_lip)
  have hi0 := integrable_lipschitz_comp_lp m₀ hu_lip
  have hi1 := integrable_lipschitz_comp_lp m₁ hu_lip
  refine (integral_mono_ae (integrable_lipschitz_comp_lp _ hu_lip)
    ((hi0.const_mul a).fun_add (hi1.const_mul b)) hae_ineq).trans ?_
  rw [integral_add (hi0.const_mul a) (hi1.const_mul b), integral_const_mul, integral_const_mul]
  linarith [mul_le_mul_of_nonneg_left hle0 ha, mul_le_mul_of_nonneg_left hle1 hb,
    show a * (∫ y, u y ∂ν) + b * ∫ y, u y ∂ν = ∫ y, u y ∂ν by rw [← add_mul, hab, one_mul]]

/-- Nonemptiness of $\mathcal{C}_\nu$, witnessed by the constant target-barycenter map. -/
theorem admissibleMapSet_nonempty [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) : (admissibleMapSet μ ν).Nonempty := by
  let b : Eucl dy := measureBarycenter ν; let m : Lp (Eucl dy) 2 μ := (memLp_const b).toLp fun _ ↦ b
  refine ⟨m, ?_⟩; rw [mem_admissibleMapSet_iff,
    lpPushforward_eq_map_of_ae_eq m (memLp_const b).coeFn_toLp, Measure.map_const, measure_univ,
    one_smul]
  exact convexOrder_dirac_of_integral_id_eq (hasFiniteFirstMoment_of_memLp_two hν)
    (measureBarycenter_def ν).symm

/-- $L^2(\mu)$-norm identity and second-moment bound $\lVert m \rVert_{L^2(\mu)}^2 \le M_2(\nu)$. -/
theorem norm_sq_le_secondMoment_of_mem_admissibleMapSet
    (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) {m : Lp (Eucl dy) 2 μ}
    (hm : m ∈ admissibleMapSet μ ν) : ‖m‖ ^ 2 = ∫ x, ‖m x‖ ^ 2 ∂μ ∧ ‖m‖ ^ 2 ≤ secondMoment ν := by
  have hnorm : ‖m‖ ^ 2 = ∫ x, ‖m x‖ ^ 2 ∂μ := lp_norm_sq_eq_integral m
  have hcont : Continuous (fun z : Eucl dy ↦ ‖z‖ ^ 2) := by fun_prop
  refine ⟨hnorm, ?_⟩; rw [hnorm, ← integral_lpPushforward_eq m hcont, secondMoment_def]
  exact (mem_admissibleMapSet_iff.mp hm).integral_le convexOn_univ_norm_sq_eucl hcont
    (by rw [lpPushforward_def]; exact (integrable_map_measure hcont.aestronglyMeasurable
      (Lp.aestronglyMeasurable m).aemeasurable).mpr ((Lp.memLp m).integrable_norm_pow two_ne_zero))
    (hν.integrable_norm_pow two_ne_zero)

/-- Norm boundedness of $\mathcal{C}_\nu$ in $L^2(\mu; \mathbb{R}^{d_y})$. -/
theorem isBounded_admissibleMapSet
    (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) : Bornology.IsBounded (admissibleMapSet μ ν) := by
  refine (Metric.isBounded_closedBall (x := (0 : Lp (Eucl dy) 2 μ))
    (r := Real.sqrt (secondMoment ν))).subset fun m hm ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg m)]
  exact Real.sqrt_le_sqrt (norm_sq_le_secondMoment_of_mem_admissibleMapSet hν hm).2

/-- Characterization of $\mathcal{C}_\nu$ via continuous convex functions of linear growth. -/
theorem mem_admissibleMapSet_iff_forall_linear_growth [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) {m : Lp (Eucl dy) 2 μ} :
    m ∈ admissibleMapSet μ ν ↔ ∀ u : Eucl dy → ℝ, Continuous u → ConvexOn ℝ Set.univ u →
      (∃ C : ℝ, ∀ z : Eucl dy, |u z| ≤ C * (1 + ‖z‖)) → ∫ x, u (m x) ∂μ ≤ ∫ y, u y ∂ν := by
  have hη : HasFiniteFirstMoment (lpPushforward m) := hasFiniteFirstMoment_lpPushforward m
  let _ : IsProbabilityMeasure (lpPushforward m) := hη.isProbabilityMeasure
  have hν_mom : HasFiniteFirstMoment ν := hasFiniteFirstMoment_of_memLp_two hν
  rw [mem_admissibleMapSet_iff]; constructor
  · intro hcx u hu_cont hu_conv ⟨C, hC⟩
    have hint : ∀ ρ : Measure (Eucl dy), [IsProbabilityMeasure ρ] → HasFiniteFirstMoment ρ →
        Integrable u ρ := fun ρ _ hρ_m ↦
      (((integrable_const (1 : ℝ)).add hρ_m.integrable_id.norm).const_mul (max C 0)).mono'
        hu_cont.aestronglyMeasurable (Eventually.of_forall fun z ↦
          (Real.norm_eq_abs _).trans_le ((hC z).trans
            (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))))
    rw [← integral_lpPushforward_eq m hu_cont]
    exact hcx.integral_le hu_conv hu_cont (hint _ hη) (hint _ hν_mom)
  · intro hall; rw [(strassen_characterization hη hν_mom).1]; intro K u hu_conv hu_lip
    rw [integral_lpPushforward_eq m hu_lip.continuous]
    refine hall u hu_lip.continuous hu_conv ⟨max |u 0| (K : ℝ), fun z ↦ ?_⟩
    have hsub : |u z - u 0| ≤ (K : ℝ) * ‖z‖ := by
      simpa [Real.dist_eq, dist_zero_right] using hu_lip.dist_le_mul z 0
    have habs : |u z| ≤ |u 0| + (K : ℝ) * ‖z‖ := by
      simpa only [sub_add_cancel] using (abs_add_le (u z - u 0) (u 0)).trans (by linarith)
    linarith [le_max_left |u 0| (K : ℝ),
      mul_le_mul_of_nonneg_right (le_max_right |u 0| (K : ℝ)) (norm_nonneg z)]

/-- Strong ($L^2$-norm) closedness of $\mathcal{C}_\nu$. -/
theorem isClosed_admissibleMapSet [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) : IsClosed (admissibleMapSet μ ν) := by
  have hν_mom : HasFiniteFirstMoment ν := hasFiniteFirstMoment_of_memLp_two hν
  have heq : admissibleMapSet μ ν =
      ⋂ (K : ℝ≥0) (u : Eucl dy → ℝ) (_ : ConvexOn ℝ Set.univ u) (_ : LipschitzWith K u),
        { m : Lp (Eucl dy) 2 μ | ∫ x, u (m x) ∂μ ≤ ∫ y, u y ∂ν } := by
    ext m; simp only [mem_admissibleMapSet_iff, mem_iInter, Set.mem_ofPred_eq]
    rw [(strassen_characterization (hasFiniteFirstMoment_lpPushforward m) hν_mom).1]
    exact forall_congr' fun K ↦ forall_congr' fun u ↦ imp_congr_right fun _ ↦
      imp_congr_right fun hu_lip ↦ by rw [integral_lpPushforward_eq m hu_lip.continuous]
  rw [heq]; refine isClosed_iInter fun K ↦ isClosed_iInter fun u ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun hu_lip ↦ isClosed_le (LipschitzWith.continuous (K := K) ?_) continuous_const
  refine LipschitzWith.of_dist_le_mul fun m₁ m₂ ↦ ?_
  rw [Real.dist_eq, ← integral_sub (integrable_lipschitz_comp_lp m₁ hu_lip)
    (integrable_lipschitz_comp_lp m₂ hu_lip)]
  have hae_lip : ∀ᵐ x ∂μ, |u (m₁ x) - u (m₂ x)| ≤ (K : ℝ) * ‖(m₁ - m₂ : Lp (Eucl dy) 2 μ) x‖ := by
    filter_upwards [Lp.coeFn_sub m₁ m₂] with x hx
    rw [← Real.dist_eq, hx, Pi.sub_apply, ← dist_eq_norm]; exact hu_lip.dist_le_mul (m₁ x) (m₂ x)
  have hl1_l2 : ∫ x, ‖(m₁ - m₂ : Lp (Eucl dy) 2 μ) x‖ ∂μ ≤ ‖m₁ - m₂‖ := by
    have hc : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) := by simpa using convexOn_univ_sub_sq 0
    have hsq : (∫ x, ‖(m₁ - m₂ : Lp (Eucl dy) 2 μ) x‖ ∂μ) ^ 2 ≤ ‖m₁ - m₂‖ ^ 2 := by
      rw [lp_norm_sq_eq_integral (m₁ - m₂)]
      exact hc.map_integral_le (by fun_prop) isClosed_univ (Eventually.of_forall fun _ ↦ mem_univ _)
        ((Lp.memLp (m₁ - m₂)).integrable one_le_two).norm
        ((Lp.memLp (m₁ - m₂)).integrable_norm_pow two_ne_zero)
    simpa only [Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
  refine (abs_integral_le_integral_abs.trans (integral_mono_ae
    ((integrable_lipschitz_comp_lp m₁ hu_lip).sub (integrable_lipschitz_comp_lp m₂ hu_lip)).abs
    (((Lp.memLp (m₁ - m₂)).integrable one_le_two).norm.const_mul (K : ℝ)) hae_lip)).trans ?_
  rw [integral_const_mul, dist_eq_norm]; exact mul_le_mul_of_nonneg_left hl1_l2 K.coe_nonneg

/-- Weak closedness of $\mathcal{C}_\nu$ in $L^2(\mu; \mathbb{R}^{d_y})$. -/
theorem isWeaklyClosed_admissibleMapSet [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) : IsWeaklyClosed (admissibleMapSet μ ν) :=
  isWeaklyClosed_of_isClosed_of_convex (isClosed_admissibleMapSet hν) convex_admissibleMapSet

/-- Weak compactness of $\mathcal{C}_\nu$ in $L^2(\mu; \mathbb{R}^{d_y})$. -/
theorem isWeaklyCompact_admissibleMapSet [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) : IsWeaklyCompact (admissibleMapSet μ ν) :=
  (direct_method_reflexive_real (surjective_inclusionInDoubleDual_hilbert (Lp (Eucl dy) 2 μ))
    (admissibleMapSet_nonempty hν) (isWeaklyClosed_admissibleMapSet hν)
    (isBounded_admissibleMapSet hν) (f := fun _ ↦ (0 : ℝ))
    continuousOn_const.lowerSemicontinuousOn).1

/-- Every coupling $\pi \in \Pi(\mu, \nu)$ induces an admissible conditional mean map. -/
theorem condMeanMap_mem_admissibleMapSet [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) {π : Measure (Eucl dx × Eucl dy)}
    (hπ : TauCeti.IsCoupling π μ ν) :
    IsAdmissibleMeanMap μ ν (condMeanMap π) ∧ ∃ m ∈ admissibleMapSet μ ν,
      (m : Eucl dx → Eucl dy) =ᵐ[μ] condMeanMap π ∧ wigwLpObj m = wigwMapObj μ (condMeanMap π) := by
  let _ : IsFiniteMeasure π := hπ.isFiniteMeasure
  obtain ⟨hmeas, hmem, _⟩ := memLp_two_condMeanMap hν hπ
  have hν_mom : HasFiniteFirstMoment ν := hasFiniteFirstMoment_of_memLp_two hν
  have hη_mom : HasFiniteFirstMoment (μ.map (condMeanMap π)) :=
    hasFiniteFirstMoment_map_of_memLp hmeas.aemeasurable hmem
  let _ : IsProbabilityMeasure (μ.map (condMeanMap π)) := hη_mom.isProbabilityMeasure
  have hcx : ConvexOrder (μ.map (condMeanMap π)) ν := by
    rw [(strassen_characterization hη_mom hν_mom).1]; intro K u hu_conv hu_lip
    rw [integral_map hmeas.aemeasurable hu_lip.continuous.aestronglyMeasurable]
    obtain ⟨_, hu_k, hu_k_eq⟩ := integral_condKernel_of_isCoupling hπ
      (integrable_of_lipschitzWith_of_integrable_id hν_mom.integrable_id hu_lip)
    have hu_m : Integrable (fun x : Eucl dx ↦ u (condMeanMap π x)) μ :=
      (integrable_map_measure hu_lip.continuous.aestronglyMeasurable hmeas.aemeasurable).mp
        (integrable_of_lipschitzWith_of_integrable_id hη_mom.integrable_id hu_lip)
    have hae_j : ∀ᵐ x ∂μ, u (condMeanMap π x) ≤ ∫ y, u y ∂(π.condKernel x) := by
      filter_upwards [ae_condKernel_moments_of_isCoupling hν hπ] with x ⟨hx1, _⟩
      rw [condMeanMap_apply]
      exact hu_conv.map_integral_le hu_lip.continuous.continuousOn isClosed_univ
        (Eventually.of_forall fun _ ↦ Set.mem_univ _) hx1.integrable_id
        (integrable_of_lipschitzWith_of_integrable_id hx1.integrable_id hu_lip)
    exact (integral_mono_ae hu_m hu_k hae_j).trans_eq hu_k_eq
  let m : Lp (Eucl dy) 2 μ := hmem.toLp (condMeanMap π); have hm_ae := hmem.coeFn_toLp
  exact ⟨isAdmissibleMeanMap_iff.mpr ⟨hmeas, hmem, hcx⟩, m,
    (by rw [mem_admissibleMapSet_iff, lpPushforward_eq_map_of_ae_eq m hm_ae]; exact hcx),
    hm_ae, (by rw [wigwLpObj_def]; exact wigwMapObj_congr_ae hm_ae)⟩

/-- Strassen coupling realization: every $m \in \mathcal{C}_\nu$ is $\mu$-a.e. equal to $m_\pi$. -/
theorem exists_isCoupling_condMeanMap_ae_eq [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) {m : Lp (Eucl dy) 2 μ}
    (hm : m ∈ admissibleMapSet μ ν) :
    ∃ π : Measure (Eucl dx × Eucl dy), TauCeti.IsCoupling π μ ν ∧ condMeanMap π =ᵐ[μ] m ∧
      wigwMapObj μ (condMeanMap π) = wigwLpObj m := by
  let m_rep : Eucl dx → Eucl dy := (Lp.aestronglyMeasurable m).mk m
  have hm_meas : Measurable m_rep := (Lp.aestronglyMeasurable m).measurable_mk
  have hm_ae : (m : Eucl dx → Eucl dy) =ᵐ[μ] m_rep := (Lp.aestronglyMeasurable m).ae_eq_mk
  have hη_eq : lpPushforward m = μ.map m_rep := lpPushforward_eq_map_of_ae_eq m hm_ae
  obtain ⟨k, hk⟩ := (strassen_characterization (hasFiniteFirstMoment_lpPushforward m)
    (hasFiniteFirstMoment_of_memLp_two hν)).2.2.2.1.mp (mem_admissibleMapSet_iff.mp hm)
  let _ : IsMarkovKernel k := hk.isMarkovKernel
  let κ : Kernel (Eucl dx) (Eucl dy) := k.comap m_rep hm_meas; have hκ_comp : κ ∘ₘ μ = ν := by
    rw [← hk.comp_eq, hη_eq]; ext s hs
    rw [Measure.bind_apply hs κ.aemeasurable, Measure.bind_apply hs k.aemeasurable,
      lintegral_map (Kernel.measurable_coe k hs) hm_meas]; rfl
  let π : Measure (Eucl dx × Eucl dy) := μ ⊗ₘ κ
  have hπ : TauCeti.IsCoupling π μ ν := (TauCeti.isCoupling_compProd_iff μ κ).2 hκ_comp
  let _ : IsFiniteMeasure π := hπ.isFiniteMeasure
  have hbary_μ : ∀ᵐ x ∂μ, ∫ y, y ∂(k (m_rep x)) = m_rep x :=
    ae_of_ae_map hm_meas.aemeasurable (hη_eq ▸ hk.ae_barycenter.mono fun _ hz ↦ hz.2)
  have hcond_ae : condMeanMap π =ᵐ[μ] m := by
    filter_upwards [(hπ.ae_eq_condKernel_iff_compProd_eq κ).2 rfl, hbary_μ, hm_ae]
      with x hx_cond hx_bary hx_m
    rw [condMeanMap_apply, ← hx_cond, Kernel.comap_apply, hx_bary, hx_m]
  exact ⟨π, hπ, hcond_ae, by rw [wigwLpObj_def]; exact wigwMapObj_congr_ae hcond_ae⟩

/-- Coupling/map primal equivalence $\mathrm{wIGW}^2(\mu, \nu) = \inf_{\mathcal{C}_\nu}
\mathcal{J}_\mu$. -/
theorem wigwSq_eq_sInf_admissibleMapSet [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) :
    wigwSq μ ν = sInf (wigwLpObj '' admissibleMapSet μ ν) := by
  rw [wigwSq_def]; congr 1; ext r; constructor
  · rintro ⟨π, hπ, rfl⟩
    obtain ⟨_, m, hm_mem, _, hm_eq⟩ := condMeanMap_mem_admissibleMapSet hν hπ
    exact ⟨m, hm_mem, hm_eq⟩
  · rintro ⟨m, hm_mem, rfl⟩
    obtain ⟨π, hπ, _, hm_eq⟩ := exists_isCoupling_condMeanMap_ae_eq hν hm_mem; exact ⟨π, hπ, hm_eq⟩

/-- Function-level admissible map representation of $\mathrm{wIGW}_{\mathrm{bar}}^2(\mu, \nu)$. -/
theorem wigwSq_eq_sInf_isAdmissibleMeanMap [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) :
    wigwSq μ ν = sInf (wigwMapObj μ '' { m : Eucl dx → Eucl dy | IsAdmissibleMeanMap μ ν m }) := by
  rw [wigwSq_eq_sInf_admissibleMapSet hν]; congr 1; ext r; constructor
  · rintro ⟨m, hm_mem, rfl⟩; let f : Eucl dx → Eucl dy := (Lp.aestronglyMeasurable m).mk m
    have hf_ae : (m : Eucl dx → Eucl dy) =ᵐ[μ] f := (Lp.aestronglyMeasurable m).ae_eq_mk
    exact ⟨f, isAdmissibleMeanMap_iff.mpr ⟨(Lp.aestronglyMeasurable m).measurable_mk,
      (Lp.memLp m).ae_eq hf_ae, lpPushforward_eq_map_of_ae_eq m hf_ae ▸
        mem_admissibleMapSet_iff.mp hm_mem⟩,
      (by rw [wigwLpObj_def]; exact wigwMapObj_congr_ae hf_ae.symm)⟩
  · rintro ⟨f, hf_adm, rfl⟩; obtain ⟨_, hf_mem, hf_cx⟩ := isAdmissibleMeanMap_iff.mp hf_adm
    let m : Lp (Eucl dy) 2 μ := hf_mem.toLp f
    exact ⟨m, (by rw [mem_admissibleMapSet_iff, lpPushforward_eq_map_of_ae_eq m hf_mem.coeFn_toLp]
                  exact hf_cx),
      (by rw [wigwLpObj_def]; exact wigwMapObj_congr_ae hf_mem.coeFn_toLp)⟩

/-- Integrability of the pairwise wIGW integrand under $\mu \otimes \mu$ for $m \in L^2(\mu)$. -/
theorem integrable_wigwLpObj (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ)
    (m : Lp (Eucl dy) 2 μ) :
    Integrable (fun p : Eucl dx × Eucl dx ↦ (⟪p.1, p.2⟫ - ⟪m p.1, m p.2⟫) ^ 2) (μ.prod μ) :=
  integrable_wigw_prod hμ (Lp.memLp m)

/-! ### Section 5.1: Moment reduction and directionality asymmetry witness -/
/-- Frobenius moment reduction of the wIGW map objective. -/
theorem wigwMapObj_eq_moment_norms [IsProbabilityMeasure μ]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) {m : Eucl dx → Eucl dy} (hm : MemLp m 2 μ) :
    wigwMapObj μ m =
      ‖secondMomentMatrix μ‖ ^ 2 + ‖mapSecondMoment μ m‖ ^ 2 - 2 * ‖mapCrossMoment μ m‖ ^ 2 := by
  obtain ⟨h1_int, h1_eq⟩ := integral_inner_mul_inner_prod hμ hμ
  obtain ⟨h2_int, h2_eq⟩ := integral_inner_mul_inner_prod hm hm
  obtain ⟨h3_int, h3_eq⟩ := integral_inner_mul_inner_prod hμ hm
  simp only [id_eq, ← sq] at h1_int h1_eq h2_int h2_eq; simp only [id_eq] at h3_int h3_eq
  rw [wigwMapObj_def, show (fun p : Eucl dx × Eucl dx ↦ (⟪p.1, p.2⟫ - ⟪m p.1, m p.2⟫) ^ 2) =
      fun p ↦ (⟪p.1, p.2⟫ ^ 2 + ⟪m p.1, m p.2⟫ ^ 2) - 2 * (⟪p.1, p.2⟫ * ⟪m p.1, m p.2⟫) by
      ext p; ring,
    integral_sub (h1_int.fun_add h2_int) (h3_int.const_mul 2), integral_add h1_int h2_int,
    integral_const_mul, h1_eq, h2_eq, h3_eq, frobenius_norm_sq_eq_sum_sq (secondMomentMatrix μ),
    frobenius_norm_sq_eq_sum_sq (mapSecondMoment μ m),
    frobenius_norm_sq_eq_sum_sq (mapCrossMoment μ m)]
  simp only [secondMomentMatrix_apply, mapSecondMoment_apply, mapCrossMoment_apply]

/-- $L^2$-level Frobenius moment reduction of `wigwLpObj`. -/
theorem wigwLpObj_eq_moment_norms [IsProbabilityMeasure μ]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (m : Lp (Eucl dy) 2 μ) : wigwLpObj m =
      ‖secondMomentMatrix μ‖ ^ 2 + ‖lpSecondMoment m‖ ^ 2 - 2 * ‖lpCrossMoment m‖ ^ 2 := by
  rw [wigwLpObj_def, lpSecondMoment_def, lpCrossMoment_def]
  exact wigwMapObj_eq_moment_norms hμ (Lp.memLp m)

/-- Moment primal reduction of squared barycentric wIGW. -/
theorem wigwSq_eq_moment_inf [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) :
    wigwSq μ ν = ‖secondMomentMatrix μ‖ ^ 2 +
      sInf ((fun m : Lp (Eucl dy) 2 μ ↦ ‖lpSecondMoment m‖ ^ 2 - 2 * ‖lpCrossMoment m‖ ^ 2) ''
        admissibleMapSet μ ν) := by
  set c : ℝ := ‖secondMomentMatrix μ‖ ^ 2; set S := admissibleMapSet μ ν
  set g : Lp (Eucl dy) 2 μ → ℝ := fun m ↦ ‖lpSecondMoment m‖ ^ 2 - 2 * ‖lpCrossMoment m‖ ^ 2
  have hcg : ∀ m : Lp (Eucl dy) 2 μ, wigwLpObj m = c + g m ∧ 0 ≤ c + g m := fun m ↦ by
    have heq : wigwLpObj m = c + g m := by rw [wigwLpObj_eq_moment_norms hμ m]; ring
    exact ⟨heq, by
      rw [← heq, wigwLpObj_def, wigwMapObj_def]; exact integral_nonneg fun _ ↦ sq_nonneg _⟩
  rw [wigwSq_eq_sInf_admissibleMapSet hν, Set.image_congr (fun m _ ↦ (hcg m).1)]
  have hne : S.Nonempty := admissibleMapSet_nonempty hν
  have hg_bdd : BddBelow (g '' S) := ⟨-c, by rintro _ ⟨m, _, rfl⟩; linarith [(hcg m).2]⟩
  have hcg_bdd : BddBelow ((fun m ↦ c + g m) '' S) := ⟨0, by rintro _ ⟨m, _, rfl⟩; exact (hcg m).2⟩
  refine le_antisymm ?_ (le_csInf (Set.Nonempty.image _ hne) ?_)
  · linarith [show sInf ((fun m ↦ c + g m) '' S) - c ≤ sInf (g '' S) from by
      refine le_csInf (Set.Nonempty.image g hne) ?_
      rintro _ ⟨m, hm, rfl⟩; linarith [csInf_le hcg_bdd ⟨m, hm, rfl⟩]]
  · rintro _ ⟨m, hm, rfl⟩; dsimp only; linarith [csInf_le hg_bdd ⟨m, hm, rfl⟩]

/-- Directionality asymmetry witness on $\mathbb{R}^1$:
$\mathrm{wIGW}(\mu, \nu) = 0 < \mathrm{wIGW}(\nu, \mu)$. -/
theorem exists_wigw_asymmetric :
    ∃ (μ ν : Measure (Eucl 1)), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      MemLp (id : Eucl 1 → Eucl 1) 2 μ ∧ MemLp (id : Eucl 1 → Eucl 1) 2 ν ∧
      wigw μ ν = 0 ∧ 0 < wigw ν μ ∧ wigw μ ν ≠ wigw ν μ := by
  let e₁ : Eucl 1 := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ); let μ : Measure (Eucl 1) := .dirac 0
  let ν : Measure (Eucl 1) := (2⁻¹ : ℝ≥0∞) • Measure.dirac (-e₁) + (2⁻¹ : ℝ≥0∞) • Measure.dirac e₁
  have hprob_ν : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_two_add_inv_two]⟩
  have int_ν : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : Eucl 1 → E), Integrable f ν ∧ ∫ x, f x ∂ν = (2⁻¹ : ℝ) • f (-e₁) + (2⁻¹ : ℝ) • f e₁ :=
    fun f ↦ by
      have h1 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac (-e₁)) :=
        (integrable_dirac eNorm_lt_top).smul_measure (by simp)
      have h2 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac e₁) :=
        (integrable_dirac eNorm_lt_top).smul_measure (by simp)
      refine ⟨h1.add_measure h2, ?_⟩; rw [integral_add_measure h1 h2, integral_smul_measure,
        integral_smul_measure, integral_dirac, integral_dirac]; simp
  have hμ_mem : MemLp (id : Eucl 1 → Eucl 1) 2 μ :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr (integrable_dirac eNorm_lt_top)
  have hν_mem : MemLp (id : Eucl 1 → Eucl 1) 2 ν :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr (int_ν fun x ↦ ‖x‖ ^ 2).1
  have hbary_ν : ∫ y, y ∂ν = 0 := by rw [(int_ν fun y ↦ y).2]; ext i; simp [e₁]
  have h_munu : wigw μ ν = 0 := by
    have ha : IsAdmissibleMeanMap μ ν (fun _ : Eucl 1 ↦ (0 : Eucl 1)) := by
      rw [isAdmissibleMeanMap_iff, Measure.map_const, measure_univ, one_smul]
      exact ⟨measurable_const, memLp_const 0,
        convexOrder_dirac_of_integral_id_eq (hasFiniteFirstMoment_of_memLp_two hν_mem) hbary_ν⟩
    have hobj0 : wigwMapObj μ (fun _ : Eucl 1 ↦ (0 : Eucl 1)) = 0 := by
      rw [wigwMapObj_def, show μ.prod μ = .dirac (0, 0) from Measure.dirac_prod_dirac]; simp
    have hle : wigwSq μ ν ≤ 0 := by
      rw [wigwSq_eq_sInf_isAdmissibleMeanMap hν_mem, ← hobj0]; refine csInf_le ⟨0, ?_⟩ ⟨_, ha, rfl⟩
      rintro _ ⟨f, _, rfl⟩; rw [wigwMapObj_def]; exact integral_nonneg fun _ ↦ sq_nonneg _
    rw [wigw_def, le_antisymm hle (wigwSq_nonneg μ ν), Real.sqrt_zero]
  have h_numu : wigw ν μ = 1 := by
    have hall_zero : ∀ m ∈ admissibleMapSet ν μ, m = 0 := fun m hm ↦ by
      have h0 := (norm_sq_le_secondMoment_of_mem_admissibleMapSet hμ_mem hm).2
      have hle : ‖m‖ ^ 2 ≤ 0 := by simpa [secondMoment_def, μ] using h0
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg ‖m‖)))
    have himg : (wigwLpObj '' admissibleMapSet ν μ) = {wigwLpObj (0 : Lp (Eucl 1) 2 ν)} := by
      rw [Set.image_congr (fun m hm ↦ congrArg wigwLpObj (hall_zero m hm)),
        Set.Nonempty.image_const (admissibleMapSet_nonempty (μ := ν) hμ_mem)]
    have hS_ν : ‖secondMomentMatrix ν‖ ^ 2 = 1 := by
      rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_one, Fin.sum_univ_one,
        secondMomentMatrix_apply, (int_ν fun x : Eucl 1 ↦ x 0 * x 0).2]; simp [e₁]; norm_num
    have hobj0 : wigwLpObj (0 : Lp (Eucl 1) 2 ν) = 1 := by
      have h0 : (0 : Lp (Eucl 1) 2 ν) =ᵐ[ν] fun _ : Eucl 1 ↦ 0 := Lp.coeFn_zero (Eucl 1) 2 ν
      rw [wigwLpObj_def, wigwMapObj_congr_ae h0, wigwMapObj_eq_moment_norms hν_mem (memLp_const 0),
        hS_ν, show mapSecondMoment ν (fun _ : Eucl 1 ↦ (0 : Eucl 1)) = 0 by ext; simp,
        show mapCrossMoment ν (fun _ : Eucl 1 ↦ (0 : Eucl 1)) = 0 by ext; simp, norm_zero]; ring
    rw [wigw_def, wigwSq_eq_sInf_admissibleMapSet hμ_mem, himg, csInf_singleton, hobj0,
      Real.sqrt_one]
  exact ⟨μ, ν, inferInstance, hprob_ν, hμ_mem, hν_mem, h_munu, by linarith, by linarith⟩
end Papers.arxiv_2608_25145
end
