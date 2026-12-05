module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Ford, "Quantitative Stability,
   Coercivity and Uniqueness of Optimal Transport Plans", arXiv:2609.35574,
   https://arxiv.org/abs/2609.35574. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Composition.ParallelComp
public import Papers.arxiv_2609_35574.FenchelGap
public import Papers.arxiv_2609_35574.PlanDistance
public import TauCeti.MeasureTheory.OptimalTransport.Disintegration

import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Disintegrated Plan Couplings and Lemma 2.5

This module constructs the disintegrated coupling $\pi_\beta \in \Pi(\gamma_0, \gamma_1)$ of two
transport plans $\gamma_0 \in \Pi(\rho_0, \mu_0)$ and $\gamma_1 \in \Pi(\rho_1, \mu_1)$ along a base
coupling $\beta \in \Pi(\rho_0, \rho_1)$ (`body.tex` eq. (2.4)), proves its marginal projections,
$W_q$ competitor bound, and Monge diagonal reduction, and establishes Lemma 2.5 in both the
common-subgradient and Fenchel-gap regimes
together with optimal-coupling Markov tail bounds in Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_35574.coupledPlan`, `Papers.arxiv_2609_35574.isCoupling_coupledPlan`,
  `Papers.arxiv_2609_35574.map_fst_fst_coupledPlan`,
  `Papers.arxiv_2609_35574.planW_rpow_le_coupledPlan`,
  `Papers.arxiv_2609_35574.coupledPlan_graphPlan_diag`: disintegrated coupling $\pi_\beta$
  (`\label{eq: pi beta defn}`, `body.tex:388-401`).
- `Papers.arxiv_2609_35574.support_subset_subdifferential_iff_ae`: equivalence between
  $\mathrm{spt}\,\gamma \subseteq \mathrm{graph}(\partial\phi)$ and a.e. subdifferential membership.
- `Papers.arxiv_2609_35574.integral_coupledPlan_le_of_same_subgrad`,
  `Papers.arxiv_2609_35574.lintegral_coupledPlan_le_of_efenchelGap`,
  `Papers.arxiv_2609_35574.integral_coupledPlan_le_of_fenchelGap`: Lemma 2.5
  (`\label{lem: general coupling of plans}`, `body.tex:403-435`).
- `Papers.arxiv_2609_35574.measureReal_gt_le_marginalW_div_rpow`,
  `Papers.arxiv_2609_35574.measureReal_gt_eq_zero_of_marginalW_top_le`: Markov tail bounds.

## Source correspondence

- `body.tex` (`arXiv:2609.35574`):
  - `\label{eq: pi beta defn}` (`body.tex:388-401`): `coupledPlan`, `isCoupling_coupledPlan`,
    `map_fst_fst_coupledPlan`, `planW_rpow_le_coupledPlan`, `coupledPlan_graphPlan_diag`,
    `integral_norm_snd_sub_coupledPlan_graphPlan_diag`.
  - `\label{lem: general coupling of plans}` (`body.tex:403-435`):
    `support_subset_subdifferential_iff_ae`, `integral_subgradOsc_rpow_le_of_isCoupling`,
    `integral_coupledPlan_le_of_same_subgrad`, `lintegral_coupledPlan_le_of_efenchelGap`,
    `integral_coupledPlan_le_of_fenchelGap`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology ProbabilityTheory

namespace Papers.arxiv_2609_35574

/-! ### 1. Disintegrated Coupling $\pi_\beta$ of Transport Plans -/

private abbrev swapMid {α β γ δ : Type*} : (α × β) × (γ × δ) → (α × γ) × (β × δ) :=
  fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))

private lemma measurable_swapMid {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] :
    Measurable (swapMid (α := α) (β := β) (γ := γ) (δ := δ)) :=
  (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
    (measurable_fst.snd.prodMk measurable_snd.snd)

/-- Disintegrated coupling $\pi_\beta \in \Pi(\gamma_0, \gamma_1)$ (`\label{eq: pi beta defn}`,
`body.tex:391`) gluing two finite transport plans $\gamma_0, \gamma_1$ over a base coupling $\beta$
via $\pi_\beta(dx_0, dy_0, dx_1, dy_1) = \beta(dx_0, dx_1)\,\gamma_0(dy_0 \mid x_0)\,
\gamma_1(dy_1 \mid x_1)$. -/
def coupledPlan {d : ℕ} (γ₀ γ₁ β : Measure (Euc d × Euc d)) :
    Measure ((Euc d × Euc d) × (Euc d × Euc d)) := by
  classical
  exact if h : IsFiniteMeasure γ₀ ∧ IsFiniteMeasure γ₁ then
    have := h.1; have := h.2
    (β ⊗ₘ (γ₀.condKernel ∥ₖ γ₁.condKernel)).map (fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)))
  else 0

/-- Definitional unfolding of `coupledPlan` for finite plans `γ₀` and `γ₁`. -/
theorem coupledPlan_def {d : ℕ} (γ₀ γ₁ β : Measure (Euc d × Euc d))
    [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] :
    coupledPlan γ₀ γ₁ β =
      (β ⊗ₘ (γ₀.condKernel ∥ₖ γ₁.condKernel)).map (fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) := by
  classical
  rw [coupledPlan, dite_eq_left ⟨inferInstance, inferInstance⟩]

/-- Pushing `coupledPlan γ₀ γ₁ β` forward along `w ↦ (w.1.1, w.2.1)` recovers `β`. -/
theorem map_fst_fst_coupledPlan {d : ℕ} {ρ₀ ρ₁ μ₀ μ₁ : Measure (Euc d)} [IsFiniteMeasure ρ₀]
    {γ₀ γ₁ β : Measure (Euc d × Euc d)}
    (hγ₀ : TauCeti.IsCoupling γ₀ ρ₀ μ₀) (hγ₁ : TauCeti.IsCoupling γ₁ ρ₁ μ₁)
    (hβ : TauCeti.IsCoupling β ρ₀ ρ₁) :
    (coupledPlan γ₀ γ₁ β).map (fun w ↦ (w.1.1, w.2.1)) = β := by
  have _ : IsFiniteMeasure β := hβ.isFiniteMeasure
  have _ : IsFiniteMeasure ρ₁ := by rw [← hβ.snd_eq]; infer_instance
  have _ : IsFiniteMeasure γ₀ := hγ₀.isFiniteMeasure
  have _ : IsFiniteMeasure γ₁ := hγ₁.isFiniteMeasure
  rw [coupledPlan_def, Measure.map_map (measurable_fst.fst.prodMk measurable_snd.fst)
    measurable_swapMid]
  exact Measure.fst_compProd β (γ₀.condKernel ∥ₖ γ₁.condKernel)

/-- The disintegrated coupling `coupledPlan γ₀ γ₁ β` is a coupling of `γ₀` and `γ₁`
(`\label{eq: pi beta defn}`, `body.tex:388-392`). -/
theorem isCoupling_coupledPlan {d : ℕ} {ρ₀ ρ₁ μ₀ μ₁ : Measure (Euc d)} [IsFiniteMeasure ρ₀]
    {γ₀ γ₁ β : Measure (Euc d × Euc d)}
    (hγ₀ : TauCeti.IsCoupling γ₀ ρ₀ μ₀) (hγ₁ : TauCeti.IsCoupling γ₁ ρ₁ μ₁)
    (hβ : TauCeti.IsCoupling β ρ₀ ρ₁) :
    TauCeti.IsCoupling (coupledPlan γ₀ γ₁ β) γ₀ γ₁ := by
  have _ : IsFiniteMeasure β := hβ.isFiniteMeasure
  have _ : IsFiniteMeasure ρ₁ := by rw [← hβ.snd_eq]; infer_instance
  have _ : IsFiniteMeasure γ₀ := hγ₀.isFiniteMeasure
  have _ : IsFiniteMeasure γ₁ := hγ₁.isFiniteMeasure
  rw [coupledPlan_def]
  set ν := β ⊗ₘ (γ₀.condKernel ∥ₖ γ₁.condKernel)
  constructor
  · rw [Measure.fst, Measure.map_map measurable_fst measurable_swapMid]
    change ν.map (fun p ↦ (p.1.1, p.2.1)) = γ₀
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    rw [Measure.map_apply (measurable_fst.fst.prodMk measurable_snd.fst) (hs.prod ht),
      Measure.compProd_apply ((measurable_fst.fst.prodMk measurable_snd.fst) (hs.prod ht))]
    have hsec : ∀ x : Euc d × Euc d, (γ₀.condKernel ∥ₖ γ₁.condKernel) x
        (Prod.mk x ⁻¹' ((fun p : (Euc d × Euc d) × (Euc d × Euc d) ↦ (p.1.1, p.2.1)) ⁻¹' (s ×ˢ t)))
        = s.indicator (fun x₀ ↦ γ₀.condKernel x₀ t) x.1 := fun x ↦ by
      by_cases hx : x.1 ∈ s
      · rw [show Prod.mk x ⁻¹' ((fun p : (Euc d × Euc d) × (Euc d × Euc d) ↦ (p.1.1, p.2.1)) ⁻¹'
            (s ×ˢ t)) = t ×ˢ Set.univ by ext y; simp [hx],
          Kernel.parallelComp_apply_prod, measure_univ, mul_one, Set.indicator_of_mem hx]
      · rw [show Prod.mk x ⁻¹' ((fun p : (Euc d × Euc d) × (Euc d × Euc d) ↦ (p.1.1, p.2.1)) ⁻¹'
            (s ×ˢ t)) = ∅ by ext y; simp [hx], measure_empty, Set.indicator_of_notMem hx]
    simp_rw [hsec]
    rw [hβ.lintegral_comp_fst ((Kernel.measurable_coe γ₀.condKernel ht).indicator hs).aemeasurable,
      lintegral_indicator hs, ← Measure.compProd_apply_prod hs ht, hγ₀.compProd_condKernel]
  · rw [Measure.snd, Measure.map_map measurable_snd measurable_swapMid]
    change ν.map (fun p ↦ (p.1.2, p.2.2)) = γ₁
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    rw [Measure.map_apply (measurable_fst.snd.prodMk measurable_snd.snd) (hs.prod ht),
      Measure.compProd_apply ((measurable_fst.snd.prodMk measurable_snd.snd) (hs.prod ht))]
    have hsec : ∀ x : Euc d × Euc d, (γ₀.condKernel ∥ₖ γ₁.condKernel) x
        (Prod.mk x ⁻¹' ((fun p : (Euc d × Euc d) × (Euc d × Euc d) ↦ (p.1.2, p.2.2)) ⁻¹' (s ×ˢ t)))
        = s.indicator (fun x₁ ↦ γ₁.condKernel x₁ t) x.2 := fun x ↦ by
      by_cases hx : x.2 ∈ s
      · rw [show Prod.mk x ⁻¹' ((fun p : (Euc d × Euc d) × (Euc d × Euc d) ↦ (p.1.2, p.2.2)) ⁻¹'
            (s ×ˢ t)) = Set.univ ×ˢ t by ext y; simp [hx],
          Kernel.parallelComp_apply_prod, measure_univ, one_mul, Set.indicator_of_mem hx]
      · rw [show Prod.mk x ⁻¹' ((fun p : (Euc d × Euc d) × (Euc d × Euc d) ↦ (p.1.2, p.2.2)) ⁻¹'
            (s ×ˢ t)) = ∅ by ext y; simp [hx], measure_empty, Set.indicator_of_notMem hx]
    simp_rw [hsec]
    rw [hβ.lintegral_comp_snd ((Kernel.measurable_coe γ₁.condKernel ht).indicator hs).aemeasurable,
      lintegral_indicator hs, ← Measure.compProd_apply_prod hs ht, hγ₁.compProd_condKernel]

/-- Probability-measure structure on `coupledPlan γ₀ γ₁ β` when `ρ₀` is a probability measure. -/
theorem isProbabilityMeasure_coupledPlan {d : ℕ} {ρ₀ ρ₁ μ₀ μ₁ : Measure (Euc d)}
    [IsProbabilityMeasure ρ₀] {γ₀ γ₁ β : Measure (Euc d × Euc d)}
    (hγ₀ : TauCeti.IsCoupling γ₀ ρ₀ μ₀) (hγ₁ : TauCeti.IsCoupling γ₁ ρ₁ μ₁)
    (hβ : TauCeti.IsCoupling β ρ₀ ρ₁) : IsProbabilityMeasure (coupledPlan γ₀ γ₁ β) := by
  have _ := hγ₀.isProbabilityMeasure
  exact (isCoupling_coupledPlan hγ₀ hγ₁ hβ).isProbabilityMeasure

/-- Support concentration `IsSupportedProbOn ((X ×ˢ Y) ×ˢ (X ×ˢ Y)) (coupledPlan γ₀ γ₁ β)`. -/
theorem isSupportedProbOn_coupledPlan {d : ℕ} {X Y : Set (Euc d)} {ρ₀ ρ₁ μ₀ μ₁ : Measure (Euc d)}
    (hρ₀ : IsSupportedProbOn X ρ₀) (hρ₁ : IsSupportedProbOn X ρ₁)
    (hμ₀ : IsSupportedProbOn Y μ₀) (hμ₁ : IsSupportedProbOn Y μ₁)
    {γ₀ γ₁ β : Measure (Euc d × Euc d)}
    (hγ₀ : TauCeti.IsCoupling γ₀ ρ₀ μ₀) (hγ₁ : TauCeti.IsCoupling γ₁ ρ₁ μ₁)
    (hβ : TauCeti.IsCoupling β ρ₀ ρ₁) :
    IsSupportedProbOn ((X ×ˢ Y) ×ˢ (X ×ˢ Y)) (coupledPlan γ₀ γ₁ β) := by
  have _ := hρ₀.isProbabilityMeasure
  exact (hρ₀.prod_of_isCoupling hγ₀ hμ₀).prod_of_isCoupling
    (isCoupling_coupledPlan hγ₀ hγ₁ hβ) (hρ₁.prod_of_isCoupling hγ₁ hμ₁)

private lemma integrable_norm_snd_sub_rpow_of_ae_mem {d : ℕ} {q : ℝ} (hq : 0 ≤ q)
    {Y : Set (Euc d)} (hY : Bornology.IsBounded Y)
    {π : Measure ((Euc d × Euc d) × (Euc d × Euc d))} [IsFiniteMeasure π]
    (hmem : ∀ᵐ w ∂π, w.1.2 ∈ Y ∧ w.2.2 ∈ Y) : Integrable (fun w ↦ ‖w.1.2 - w.2.2‖ ^ q) π := by
  refine Integrable.of_bound (((continuous_fst.snd.sub continuous_snd.snd).norm.rpow_const
    fun _ ↦ Or.inr hq).aestronglyMeasurable) (Metric.diam Y ^ q) (hmem.mono fun w ⟨hy₀, hy₁⟩ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
  exact Real.rpow_le_rpow (norm_nonneg _)
    (dist_eq_norm w.1.2 w.2.2 ▸ Metric.dist_le_diam_of_mem hY hy₀ hy₁) hq

/-- Competitor bound for `planW` via `coupledPlan` (`body.tex:394-397`):
$W_q^q(\gamma_0, \gamma_1) \le \int \|x_0 - x_1\|^q\,d\beta +
\int \|y_0 - y_1\|^q\,d\pi_\beta$. -/
theorem planW_rpow_le_coupledPlan {d : ℕ} {q : ℝ} (hq : 1 ≤ q) {X Y : Set (Euc d)}
    (hX : Bornology.IsBounded X) (hY : Bornology.IsBounded Y) {ρ₀ ρ₁ μ₀ μ₁ : Measure (Euc d)}
    (hρ₀ : IsSupportedProbOn X ρ₀) (hρ₁ : IsSupportedProbOn X ρ₁)
    (hμ₀ : IsSupportedProbOn Y μ₀) (hμ₁ : IsSupportedProbOn Y μ₁)
    {γ₀ γ₁ β : Measure (Euc d × Euc d)}
    (hγ₀ : TauCeti.IsCoupling γ₀ ρ₀ μ₀) (hγ₁ : TauCeti.IsCoupling γ₁ ρ₁ μ₁)
    (hβ : TauCeti.IsCoupling β ρ₀ ρ₁) :
    Integrable (fun w ↦ ‖w.1.2 - w.2.2‖ ^ q) (coupledPlan γ₀ γ₁ β) ∧
      planW q γ₀ γ₁ ^ q ≤
        (∫ z, ‖z.1 - z.2‖ ^ q ∂β) + ∫ w, ‖w.1.2 - w.2.2‖ ^ q ∂(coupledPlan γ₀ γ₁ β) := by
  have hq₀ : 0 ≤ q := zero_le_one.trans hq
  have _ := hρ₀.isProbabilityMeasure
  have hπ := isCoupling_coupledPlan hγ₀ hγ₁ hβ
  have hsupp := isSupportedProbOn_coupledPlan hρ₀ hρ₁ hμ₀ hμ₁ hγ₀ hγ₁ hβ
  have _ := hsupp.isProbabilityMeasure
  have hint₁ : Integrable (fun w : (Euc d × Euc d) × (Euc d × Euc d) ↦ ‖w.1.1 - w.2.1‖ ^ q)
      (coupledPlan γ₀ γ₁ β) := by
    refine Integrable.of_bound (((continuous_fst.fst.sub continuous_snd.fst).norm.rpow_const
      fun _ ↦ Or.inr hq₀).aestronglyMeasurable) (Metric.diam X ^ q)
      (hsupp.ae_mem.mono fun w ⟨⟨hx₀, _⟩, ⟨hx₁, _⟩⟩ ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
    exact Real.rpow_le_rpow (norm_nonneg _)
      (dist_eq_norm w.1.1 w.2.1 ▸ Metric.dist_le_diam_of_mem hX hx₀ hx₁) hq₀
  have hint₂ := integrable_norm_snd_sub_rpow_of_ae_mem hq₀ hY
    (hsupp.ae_mem.mono fun _ ⟨⟨_, hy₀⟩, ⟨_, hy₁⟩⟩ ↦ ⟨hy₀, hy₁⟩)
  refine ⟨hint₂, ?_⟩
  have hle := (planW_rpow_le_of_isCoupling hq hπ (hint₁.add hint₂)).2
  rw [integral_add hint₁ hint₂] at hle
  have hfst_int : ∫ w, ‖w.1.1 - w.2.1‖ ^ q ∂(coupledPlan γ₀ γ₁ β) = ∫ z, ‖z.1 - z.2‖ ^ q ∂β := by
    have hg : Continuous (fun z : Euc d × Euc d ↦ ‖z.1 - z.2‖ ^ q) :=
      (continuous_fst.sub continuous_snd).norm.rpow_const fun _ ↦ Or.inr hq₀
    conv_rhs => rw [← map_fst_fst_coupledPlan hγ₀ hγ₁ hβ]
    exact (integral_map (measurable_fst.fst.prodMk measurable_snd.fst).aemeasurable
      hg.aestronglyMeasurable).symm
  rwa [hfst_int] at hle

/-! ### 2. Diagonal Graph-Plan Reduction -/

private lemma ae_condKernel_graphPlan_eq_dirac {d : ℕ}
    (ρ : Measure (Euc d)) [IsFiniteMeasure ρ] {T : Euc d → Euc d} (hT : Measurable T) :
    ∀ᵐ x ∂ρ, (TauCeti.graphPlan T ρ).condKernel x = Measure.dirac (T x) := by
  have hc := TauCeti.isCoupling_graphPlan_map (μ := ρ) hT.aemeasurable
  let s : Set (Euc d × Euc d) := {z | z.2 = T z.1}
  have hs_meas : MeasurableSet s := measurableSet_eq_fun measurable_snd (hT.comp measurable_fst)
  have hs_ae : ∀ᵐ z ∂(TauCeti.graphPlan T ρ), z ∈ s := by
    refine mem_ae_iff.mpr ?_
    change (TauCeti.graphPlan T ρ) sᶜ = 0
    rw [TauCeti.graphPlan_apply hT.aemeasurable hs_meas.compl]
    simp [s]
  filter_upwards [hc.ae_exists_condKernel_eq_dirac hs_ae
    (.of_forall fun _ _ hy₁ _ hy₂ ↦ hy₁.trans hy₂.symm)] with x ⟨y, hy, hκ⟩
  rwa [show y = T x from hy] at hκ

/-- When $\rho = \rho_0 = \rho_1$, $\gamma_i = (\mathrm{id}, T_i)_\#\rho$, and $\beta =
(\mathrm{id}, \mathrm{id})_\#\rho$ is the diagonal coupling, `coupledPlan` reduces to
$(\mathrm{id}, T_0, \mathrm{id}, T_1)_\#\rho$ (`body.tex:398-401`). -/
theorem coupledPlan_graphPlan_diag {d : ℕ} {ρ : Measure (Euc d)} [IsFiniteMeasure ρ]
    {T₀ T₁ : Euc d → Euc d} (hT₀ : AEMeasurable T₀ ρ) (hT₁ : AEMeasurable T₁ ρ) :
    coupledPlan (TauCeti.graphPlan T₀ ρ) (TauCeti.graphPlan T₁ ρ) (TauCeti.graphPlan id ρ) =
      ρ.map (fun x ↦ ((x, T₀ x), (x, T₁ x))) := by
  let S₀ := hT₀.mk T₀; let S₁ := hT₁.mk T₁
  have hS₀ : Measurable S₀ := hT₀.measurable_mk; have hS₁ : Measurable S₁ := hT₁.measurable_mk
  have hmap_eq : ρ.map (fun x ↦ ((x, S₀ x), (x, S₁ x))) =
      ρ.map (fun x ↦ ((x, T₀ x), (x, T₁ x))) :=
    Measure.map_congr (hT₀.ae_eq_mk.mp (hT₁.ae_eq_mk.mono fun x hx₁ hx₀ ↦ by
      simp [S₀, S₁, hx₀, hx₁]))
  rw [TauCeti.graphPlan_congr hT₀.ae_eq_mk, TauCeti.graphPlan_congr hT₁.ae_eq_mk, ← hmap_eq,
    coupledPlan_def]
  have hu := (ae_condKernel_graphPlan_eq_dirac ρ hS₀).and (ae_condKernel_graphPlan_eq_dirac ρ hS₁)
  obtain ⟨N, hNu, hN_meas, hN0⟩ := exists_measurable_superset_of_null (mem_ae_iff.mp hu)
  have hκ_ae : (TauCeti.graphPlan S₀ ρ).condKernel ∥ₖ (TauCeti.graphPlan S₁ ρ).condKernel
      =ᵐ[TauCeti.graphPlan id ρ] Kernel.deterministic (Prod.map S₀ S₁) (hS₀.prodMap hS₁) := by
    have hV_ae : ∀ᵐ p ∂(TauCeti.graphPlan id ρ), p ∈ (Nᶜ ×ˢ Nᶜ : Set (Euc d × Euc d)) := by
      refine mem_ae_iff.mpr ?_
      change (TauCeti.graphPlan id ρ) (Nᶜ ×ˢ Nᶜ)ᶜ = 0
      rw [TauCeti.graphPlan_apply measurable_id.aemeasurable
        (hN_meas.compl.prod hN_meas.compl).compl]
      exact measure_mono_null (fun x hx ↦ by simpa using hx) hN0
    filter_upwards [hV_ae] with p ⟨hp₁, hp₂⟩
    rw [Kernel.parallelComp_apply, (not_not.mp (Set.notMem_subset hNu hp₁)).1,
      (not_not.mp (Set.notMem_subset hNu hp₂)).2, Measure.dirac_prod_dirac,
      Kernel.deterministic_apply]
    rfl
  have hdiag_meas : Measurable (fun x : Euc d ↦ (x, id x)) := measurable_id.prodMk measurable_id
  have hg_meas : Measurable (fun a : Euc d × Euc d ↦ (a, Prod.map S₀ S₁ a)) := by fun_prop
  rw [Measure.compProd_congr hκ_ae, Measure.compProd_deterministic (hS₀.prodMap hS₁),
    TauCeti.graphPlan_def, Measure.map_map hg_meas hdiag_meas,
    Measure.map_map measurable_swapMid (hg_meas.comp hdiag_meas)]
  rfl

/-- Under the diagonal Monge coupling, $\int \|y_0 - y_1\|^q\,d\pi_\beta =
\int \|T_0(x) - T_1(x)\|^q\,d\rho(x)$ (`body.tex:400`). -/
theorem integral_norm_snd_sub_coupledPlan_graphPlan_diag {d : ℕ} {q : ℝ} (hq : 0 ≤ q)
    {ρ : Measure (Euc d)} [IsFiniteMeasure ρ]
    {T₀ T₁ : Euc d → Euc d} (hT₀ : AEMeasurable T₀ ρ) (hT₁ : AEMeasurable T₁ ρ) :
    ∫ w, ‖w.1.2 - w.2.2‖ ^ q ∂(coupledPlan (TauCeti.graphPlan T₀ ρ)
      (TauCeti.graphPlan T₁ ρ) (TauCeti.graphPlan id ρ)) = ∫ x, ‖T₀ x - T₁ x‖ ^ q ∂ρ := by
  rw [coupledPlan_graphPlan_diag hT₀ hT₁]
  exact integral_map ((aemeasurable_id.prodMk hT₀).prodMk (aemeasurable_id.prodMk hT₁))
    (((continuous_fst.snd.sub continuous_snd.snd).norm.rpow_const
      fun _ ↦ Or.inr hq).aestronglyMeasurable)

/-- Under the diagonal Monge coupling, $\int G_\phi(x_0, y_1)\,d\pi_\beta =
\int G_\phi(x, T_1(x))\,d\rho(x)$ for continuous $\phi$ (`body.tex:745`). -/
theorem integral_fenchelGap_coupledPlan_graphPlan_diag {d : ℕ} {φ : Euc d → ℝ} (hφ : Continuous φ)
    {ρ : Measure (Euc d)} [IsFiniteMeasure ρ]
    {T₀ T₁ : Euc d → Euc d} (hT₀ : AEMeasurable T₀ ρ) (hT₁ : AEMeasurable T₁ ρ) :
    ∫ w, fenchelGap φ w.1.1 w.2.2 ∂(coupledPlan (TauCeti.graphPlan T₀ ρ)
      (TauCeti.graphPlan T₁ ρ) (TauCeti.graphPlan id ρ)) = ∫ x, fenchelGap φ x (T₁ x) ∂ρ := by
  rw [coupledPlan_graphPlan_diag hT₀ hT₁]
  exact integral_map ((aemeasurable_id.prodMk hT₀).prodMk (aemeasurable_id.prodMk hT₁))
    ((measurable_fenchelGap hφ).comp
      (measurable_fst.fst.prodMk measurable_snd.snd)).aestronglyMeasurable

/-- Vanishing displacement integral $\int \|z_1 - z_2\|^q\,d(\mathrm{id}, \mathrm{id})_\#\rho = 0$
for $q > 0$. -/
theorem integral_norm_sub_rpow_graphPlan_id {d : ℕ} {q : ℝ} (hq : 0 < q) (ρ : Measure (Euc d)) :
    ∫ z, ‖z.1 - z.2‖ ^ q ∂(TauCeti.graphPlan id ρ) = 0 := by
  rw [TauCeti.graphPlan_def]
  refine (integral_map (measurable_id.prodMk measurable_id).aemeasurable
    (((continuous_fst.sub continuous_snd).norm.rpow_const
      fun _ ↦ Or.inr hq.le).aestronglyMeasurable)).trans ?_
  simp [Real.zero_rpow hq.ne']

/-- Vanishing tail mass `(graphPlan id ρ).real {p | η < ‖p.1 - p.2‖} = 0` for $\eta \ge 0$. -/
theorem measureReal_gt_graphPlan_id_eq_zero {d : ℕ} {η : ℝ} (hη : 0 ≤ η) (ρ : Measure (Euc d)) :
    (TauCeti.graphPlan id ρ).real {p | η < ‖p.1 - p.2‖} = 0 := by
  have hm : MeasurableSet {p : Euc d × Euc d | η < ‖p.1 - p.2‖} :=
    isOpen_lt continuous_const (continuous_fst.sub continuous_snd).norm |>.measurableSet
  rw [measureReal_def, TauCeti.graphPlan_apply measurable_id.aemeasurable hm]
  simp [not_lt.mpr hη]

/-- Competitor bound $W_q^q(\gamma_0, \gamma_1) \le \int \|y_0 - y_1\|^q\,d\pi_\beta$ when
$\rho_0 = \rho_1 = \rho$ and $\beta = (\mathrm{id}, \mathrm{id})_\#\rho$. -/
theorem planW_rpow_le_coupledPlan_diag {d : ℕ} {q : ℝ} (hq : 1 ≤ q) {X Y : Set (Euc d)}
    (hX : Bornology.IsBounded X) (hY : Bornology.IsBounded Y) {ρ μ₀ μ₁ : Measure (Euc d)}
    (hρ : IsSupportedProbOn X ρ) (hμ₀ : IsSupportedProbOn Y μ₀) (hμ₁ : IsSupportedProbOn Y μ₁)
    {γ₀ γ₁ : Measure (Euc d × Euc d)}
    (hγ₀ : TauCeti.IsCoupling γ₀ ρ μ₀) (hγ₁ : TauCeti.IsCoupling γ₁ ρ μ₁) :
    planW q γ₀ γ₁ ^ q ≤
      ∫ w, ‖w.1.2 - w.2.2‖ ^ q ∂(coupledPlan γ₀ γ₁ (TauCeti.graphPlan id ρ)) := by
  have _ := hρ.isProbabilityMeasure
  have hle := (planW_rpow_le_coupledPlan hq hX hY hρ hρ hμ₀ hμ₁ hγ₀ hγ₁
    (TauCeti.isCoupling_graphPlan HasLaw.id)).2
  rwa [integral_norm_sub_rpow_graphPlan_id (zero_lt_one.trans_le hq) ρ, zero_add] at hle

/-! ### 3. Subdifferential Graph Support Bridge and Fenchel-Gap Integrability -/

/-- Closedness of $\mathrm{graph}(\partial\phi) \subseteq \mathbb{R}^d \times \mathbb{R}^d$ for
any globally convex function $\phi : \mathbb{R}^d \to \mathbb{R}$. -/
theorem isClosed_setOf_mem_subdifferential {d : ℕ} {φ : Euc d → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    IsClosed {z : Euc d × Euc d |
      z.2 ∈ TauCeti.subdifferential (innerₗ (Euc d)) (fun u ↦ (φ u : EReal)) z.1} := by
  have hcont := continuous_of_convexOn_univ hφ
  have heq : {z : Euc d × Euc d |
      z.2 ∈ TauCeti.subdifferential (innerₗ (Euc d)) (fun u ↦ (φ u : EReal)) z.1} =
      ⋂ u : Euc d, {z | φ z.1 + ⟪u - z.1, z.2⟫ ≤ φ u} := by
    ext ⟨x, y⟩
    simp [TauCeti.mem_subdifferential_coe_iff (innerₗ (Euc d)), innerₗ_apply_apply, inner_sub_left]
  rw [heq]
  exact isClosed_iInter fun u ↦ isClosed_le
    ((hcont.comp continuous_fst).add ((continuous_const.sub continuous_fst).inner continuous_snd))
    continuous_const

/-- For globally convex $\phi : \mathbb{R}^d \to \mathbb{R}$, support inclusion
$\mathrm{spt}\,\gamma \subseteq \mathrm{graph}(\partial\phi)$ is equivalent to almost-everywhere
subdifferential membership `(x, y) ∈ graph(∂φ)`. -/
theorem support_subset_subdifferential_iff_ae {d : ℕ} {φ : Euc d → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {γ : Measure (Euc d × Euc d)} :
    γ.support ⊆ {z | z.2 ∈ TauCeti.subdifferential (innerₗ (Euc d)) (fun u ↦ (φ u : EReal)) z.1} ↔
      ∀ᵐ z ∂γ, z.2 ∈ TauCeti.subdifferential (innerₗ (Euc d)) (fun u ↦ (φ u : EReal)) z.1 := by
  refine ⟨fun hsub ↦ mem_ae_iff.mpr (measure_mono_null (Set.compl_subset_compl.mpr hsub)
    Measure.measure_compl_support), fun hae ↦
    Measure.support_subset_of_isClosed (isClosed_setOf_mem_subdifferential hφ) hae⟩

/-- Uniform upper bound on `efenchelGap φ` over `X ×ˢ Y` implies almost-everywhere finiteness and
Bochner integrability of `w ↦ fenchelGap φ w.1.1 w.2.2` against `coupledPlan γ₀ γ₁ β`. -/
theorem integrable_fenchelGap_coupledPlan_of_efenchelGap_le {d : ℕ} {X Y : Set (Euc d)}
    {φ : Euc d → ℝ} (hφ : ConvexOn ℝ Set.univ φ) {ρ₀ ρ₁ μ₀ μ₁ : Measure (Euc d)}
    (hρ₀ : IsSupportedProbOn X ρ₀) (hμ₁ : IsSupportedProbOn Y μ₁)
    {γ₀ γ₁ β : Measure (Euc d × Euc d)}
    (hγ₀ : TauCeti.IsCoupling γ₀ ρ₀ μ₀) (hγ₁ : TauCeti.IsCoupling γ₁ ρ₁ μ₁)
    (hβ : TauCeti.IsCoupling β ρ₀ ρ₁)
    (hgap_bdd : ∃ B : ℝ, ∀ x ∈ X, ∀ y ∈ Y, efenchelGap φ x y ≤ ENNReal.ofReal B) :
    (∀ᵐ w ∂(coupledPlan γ₀ γ₁ β), efenchelGap φ w.1.1 w.2.2 ≠ ⊤) ∧
      Integrable (fun w ↦ fenchelGap φ w.1.1 w.2.2) (coupledPlan γ₀ γ₁ β) := by
  obtain ⟨B, hB⟩ := hgap_bdd
  have _ := hρ₀.isProbabilityMeasure
  have hπ := isCoupling_coupledPlan hγ₀ hγ₁ hβ
  have _ := isProbabilityMeasure_coupledPlan hγ₀ hγ₁ hβ
  have hx₀_ae := hπ.measurePreserving_fst.quasiMeasurePreserving.ae
    (hγ₀.measurePreserving_fst.quasiMeasurePreserving.ae hρ₀.ae_mem)
  have hy₁_ae := hπ.measurePreserving_snd.quasiMeasurePreserving.ae
    (hγ₁.measurePreserving_snd.quasiMeasurePreserving.ae hμ₁.ae_mem)
  have hfin : ∀ᵐ w ∂(coupledPlan γ₀ γ₁ β), efenchelGap φ w.1.1 w.2.2 ≠ ⊤ :=
    hx₀_ae.mp (hy₁_ae.mono fun w hy hx ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (hB w.1.1 hx w.2.2 hy))
  refine ⟨hfin, Integrable.of_bound (((measurable_fenchelGap (continuous_of_convexOn_univ hφ)).comp
    (measurable_fst.fst.prodMk measurable_snd.snd)).aestronglyMeasurable) (max B 0) ?_⟩
  filter_upwards [hx₀_ae, hy₁_ae, hfin] with w hx hy hw_fin
  rw [Real.norm_of_nonneg (fenchelGap_nonneg φ w.1.1 w.2.2),
    ← ENNReal.ofReal_le_ofReal_iff (le_max_right B 0), ofReal_fenchelGap hw_fin]
  exact (hB w.1.1 hx w.2.2 hy).trans (ENNReal.ofReal_le_ofReal (le_max_left B 0))

/-- An upper bound $\phi^*(y) \le C$ on bounded $Y$, together with bounded $X$, automatically
yields finiteness and integrability of `fenchelGap φ` under `coupledPlan γ₀ γ₁ β`. -/
theorem integrable_fenchelGap_coupledPlan_of_fenchelConjugate_le {d : ℕ} {X Y : Set (Euc d)}
    (hX : Bornology.IsBounded X) (hY : Bornology.IsBounded Y)
    {φ : Euc d → ℝ} (hφ : ConvexOn ℝ Set.univ φ) {ρ₀ ρ₁ μ₀ μ₁ : Measure (Euc d)}
    (hρ₀ : IsSupportedProbOn X ρ₀) (hμ₁ : IsSupportedProbOn Y μ₁)
    {γ₀ γ₁ β : Measure (Euc d × Euc d)}
    (hγ₀ : TauCeti.IsCoupling γ₀ ρ₀ μ₀) (hγ₁ : TauCeti.IsCoupling γ₁ ρ₁ μ₁)
    (hβ : TauCeti.IsCoupling β ρ₀ ρ₁) {C : ℝ}
    (hconj : ∀ y ∈ Y,
      TauCeti.fenchelConjugate (innerₗ (Euc d)) (fun z ↦ (φ z : EReal)) y ≤ (C : EReal)) :
    (∀ᵐ w ∂(coupledPlan γ₀ γ₁ β), efenchelGap φ w.1.1 w.2.2 ≠ ⊤) ∧
      Integrable (fun w ↦ fenchelGap φ w.1.1 w.2.2) (coupledPlan γ₀ γ₁ β) := by
  obtain ⟨M, hM⟩ := hX.isCompact_closure.bddAbove_image
    (continuous_of_convexOn_univ hφ).continuousOn
  refine integrable_fenchelGap_coupledPlan_of_efenchelGap_le hφ hρ₀ hμ₁ hγ₀ hγ₁ hβ
    ⟨M + C + setRadius X * setRadius Y, fun x hx y hy ↦ ?_⟩
  rw [efenchelGap_eq_ofReal (ne_top_of_le_ne_top (EReal.coe_ne_top C) (hconj y hy))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcy : (TauCeti.fenchelConjugate (innerₗ (Euc d)) (fun z ↦ (φ z : EReal)) y).toReal ≤ C := by
    simpa using EReal.toReal_le_toReal (hconj y hy)
      (TauCeti.fenchelConjugate_ne_bot (innerₗ (Euc d)) (x := x) (EReal.coe_ne_top _) y)
      (EReal.coe_ne_top C)
  have hinner : -⟪x, y⟫ ≤ setRadius X * setRadius Y :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm x y).trans
      (mul_le_mul (norm_le_setRadius hX hx) (norm_le_setRadius hY hy)
        (norm_nonneg y) (setRadius_nonneg X)))
  linarith [hM ⟨x, subset_closure hx, rfl⟩]

/-! ### 4. Lemma 2.5: Coupling Transport Plans and Markov Tail Bounds -/

private lemma rpow_le_rpow_sub_one_mul {t D q : ℝ} (ht : 0 ≤ t) (htD : t ≤ D) (hq : 1 ≤ q) :
    t ^ q ≤ D ^ (q - 1) * t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [Real.zero_rpow (zero_lt_one.trans_le hq).ne', mul_zero]
  · calc t ^ q = t ^ (q - 1 + 1) := by ring_nf
      _ = t ^ (q - 1) * t := by rw [Real.rpow_add ht_pos, Real.rpow_one]
      _ ≤ D ^ (q - 1) * t :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht htD (sub_nonneg.mpr hq)) ht

private lemma rpow_sub_one_mul_self {D q : ℝ} (hD : 0 ≤ D) (hq : 1 ≤ q) :
    D ^ (q - 1) * D = D ^ q := by
  rcases eq_or_lt_of_le hD with rfl | hD_pos
  · rw [mul_zero, Real.zero_rpow (zero_lt_one.trans_le hq).ne']
  · rw [← Real.rpow_add_one hD_pos.ne', sub_add_cancel]

/-- Coupling oscillation comparison (`body.tex:423, 432`): for $\alpha \in \Pi(\tilde\rho, \rho_0)$
and $p \ge 0$, $\int D_s\phi(x_0)^p\,d\rho_0 \le \int D_{s + \eta}\phi(\tilde x)^p\,d\tilde\rho +
D_Y^p\,\alpha(\|\tilde x - x_0\| > \eta)$. -/
theorem integral_subgradOsc_rpow_le_of_isCoupling {d : ℕ} {p : ℝ} (hp : 0 ≤ p) {Y : Set (Euc d)}
    (hY : Bornology.IsBounded Y) {φ : Euc d → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (hsub : TauCeti.subgradientImage (innerₗ (Euc d)) (fun z ↦ (φ z : EReal)) Set.univ ⊆ Y)
    {ρ_tilde ρ₀ : Measure (Euc d)} [IsFiniteMeasure ρ_tilde] {α : Measure (Euc d × Euc d)}
    (hα : TauCeti.IsCoupling α ρ_tilde ρ₀) (s η : ℝ) :
    ∫ x₀, subgradOsc φ s x₀ ^ p ∂ρ₀ ≤
      (∫ x, subgradOsc φ (s + η) x ^ p ∂ρ_tilde) +
        Metric.diam Y ^ p * α.real {z | η < ‖z.1 - z.2‖} := by
  have _ : IsFiniteMeasure α := hα.isFiniteMeasure
  have _ : IsFiniteMeasure ρ₀ := by rw [← hα.snd_eq]; infer_instance
  let E : Set (Euc d × Euc d) := {z | η < ‖z.1 - z.2‖}
  have hE_meas : MeasurableSet E :=
    isOpen_lt continuous_const (continuous_fst.sub continuous_snd).norm |>.measurableSet
  have hint₀ := integrable_subgradOsc_rpow hφ hY hsub s hp ρ₀
  have hint₁ := integrable_subgradOsc_rpow hφ hY hsub (s + η) hp ρ_tilde
  have hint_ind : Integrable (E.indicator fun _ ↦ Metric.diam Y ^ p) α :=
    (integrable_const (Metric.diam Y ^ p)).indicator hE_meas
  rw [← hα.integral_comp_snd hint₀.aestronglyMeasurable,
    ← hα.integral_comp_fst hint₁.aestronglyMeasurable,
    show Metric.diam Y ^ p * α.real E = ∫ z, E.indicator (fun _ ↦ Metric.diam Y ^ p) z ∂α by
      rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_comm],
    ← integral_add (hα.integrable_comp_fst hint₁) hint_ind]
  refine integral_mono (hα.integrable_comp_snd hint₀)
    ((hα.integrable_comp_fst hint₁).add hint_ind) fun z ↦ ?_
  by_cases hz : z ∈ E
  · rw [Set.indicator_of_mem hz]
    exact (Real.rpow_le_rpow (subgradOsc_nonneg φ s z.2)
      (subgradOsc_le_diam hY hsub s z.2) hp).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg (subgradOsc_nonneg φ (s + η) z.1) p))
  · rw [Set.indicator_of_notMem hz, add_zero]
    have hball : Metric.closedBall z.2 s ⊆ Metric.closedBall z.1 (s + η) := fun u hu ↦ by
      rw [Metric.mem_closedBall] at hu ⊢
      have hdist : dist z.2 z.1 ≤ η := by rwa [dist_comm, dist_eq_norm, ← not_lt]
      linarith [dist_triangle u z.2 z.1]
    exact Real.rpow_le_rpow (subgradOsc_nonneg φ s z.2) (by
      rw [subgradOsc_def, subgradOsc_def]
      exact Metric.diam_mono (TauCeti.subgradientImage_mono (innerₗ (Euc d)) hball)
        (hY.subset ((TauCeti.subgradientImage_mono (innerₗ (Euc d))
          (Set.subset_univ _)).trans hsub))) hp

private lemma coupledPlan_aux {d : ℕ} {ρ_tilde ρ₀ ρ₁ μ₀ μ₁ : Measure (Euc d)}
    [IsFiniteMeasure ρ_tilde] {γ₀ γ₁ α β : Measure (Euc d × Euc d)}
    (hα : TauCeti.IsCoupling α ρ_tilde ρ₀) (hγ₀ : TauCeti.IsCoupling γ₀ ρ₀ μ₀)
    (hγ₁ : TauCeti.IsCoupling γ₁ ρ₁ μ₁) (hβ : TauCeti.IsCoupling β ρ₀ ρ₁) :
    IsFiniteMeasure ρ₀ ∧ TauCeti.IsCoupling (coupledPlan γ₀ γ₁ β) γ₀ γ₁ ∧
      IsFiniteMeasure (coupledPlan γ₀ γ₁ β) := by
  have _ : IsFiniteMeasure α := hα.isFiniteMeasure
  have hρ₀ : IsFiniteMeasure ρ₀ := by rw [← hα.snd_eq]; infer_instance
  have hπ := isCoupling_coupledPlan hγ₀ hγ₁ hβ
  have _ : IsFiniteMeasure γ₀ := hγ₀.isFiniteMeasure
  exact ⟨hρ₀, hπ, hπ.isFiniteMeasure⟩

/-- **Lemma 2.5 (`\label{lem: general coupling of plans}`, Part 1 — common subgradient).**
When $\gamma_0 \in \Pi(\rho_0, \mu_0)$ and $\gamma_1 \in \Pi(\rho_1, \mu_1)$ are both concentrated
on $\mathrm{graph}(\partial\phi)$ with $\partial\phi(\mathbb{R}^d) \subseteq Y$, for any
$\alpha \in \Pi(\tilde\rho, \rho_0)$, $\beta \in \Pi(\rho_0, \rho_1)$, $s \ge 0$, and $\eta \in
\mathbb{R}$,
$\int \|y_0 - y_1\|^q\,d\pi_\beta \le \int D_{s + \eta}\phi(\tilde x)^q\,d\tilde\rho +
D_Y^q\,\alpha(\|\tilde x - x_0\| > \eta) + D_Y^q\,\beta(\|x_0 - x_1\| > s)$. -/
theorem integral_coupledPlan_le_of_same_subgrad {d : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {Y : Set (Euc d)} (hY : Bornology.IsBounded Y) {φ : Euc d → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (hsub : TauCeti.subgradientImage (innerₗ (Euc d)) (fun z ↦ (φ z : EReal)) Set.univ ⊆ Y)
    {ρ_tilde ρ₀ ρ₁ μ₀ μ₁ : Measure (Euc d)} [IsFiniteMeasure ρ_tilde]
    {γ₀ γ₁ α β : Measure (Euc d × Euc d)}
    (hγ₀ : TauCeti.IsCoupling γ₀ ρ₀ μ₀) (hγ₁ : TauCeti.IsCoupling γ₁ ρ₁ μ₁)
    (hγ₀_sub : ∀ᵐ z ∂γ₀,
      z.2 ∈ TauCeti.subdifferential (innerₗ (Euc d)) (fun u ↦ (φ u : EReal)) z.1)
    (hγ₁_sub : ∀ᵐ z ∂γ₁,
      z.2 ∈ TauCeti.subdifferential (innerₗ (Euc d)) (fun u ↦ (φ u : EReal)) z.1)
    (hα : TauCeti.IsCoupling α ρ_tilde ρ₀) (hβ : TauCeti.IsCoupling β ρ₀ ρ₁)
    {s : ℝ} (hs : 0 ≤ s) (η : ℝ) :
    ∫ w, ‖w.1.2 - w.2.2‖ ^ q ∂(coupledPlan γ₀ γ₁ β) ≤
      (∫ x, subgradOsc φ (s + η) x ^ q ∂ρ_tilde) +
        Metric.diam Y ^ q * α.real {p | η < ‖p.1 - p.2‖} +
        Metric.diam Y ^ q * β.real {p | s < ‖p.1 - p.2‖} := by
  have hq₀ : 0 ≤ q := zero_le_one.trans hq
  obtain ⟨_, hπ, _⟩ := coupledPlan_aux hα hγ₀ hγ₁ hβ
  have hy₀_ae := hπ.measurePreserving_fst.quasiMeasurePreserving.ae hγ₀_sub
  have hy₁_ae := hπ.measurePreserving_snd.quasiMeasurePreserving.ae hγ₁_sub
  have hy_mem : ∀ᵐ w ∂(coupledPlan γ₀ γ₁ β), w.1.2 ∈ Y ∧ w.2.2 ∈ Y :=
    hy₀_ae.mp (hy₁_ae.mono fun w hw₁ hw₀ ↦
      ⟨hsub ((TauCeti.mem_subgradientImage_iff (innerₗ (Euc d))).mpr ⟨w.1.1, trivial, hw₀⟩),
       hsub ((TauCeti.mem_subgradientImage_iff (innerₗ (Euc d))).mpr ⟨w.2.1, trivial, hw₁⟩)⟩)
  have hint_lhs := integrable_norm_snd_sub_rpow_of_ae_mem hq₀ hY hy_mem
  have hint_osc₀ := integrable_subgradOsc_rpow hφ hY hsub s hq₀ ρ₀
  have hint_osc := hπ.integrable_comp_fst (hγ₀.integrable_comp_fst hint_osc₀)
  let F : Set ((Euc d × Euc d) × (Euc d × Euc d)) := {w | s < ‖w.1.1 - w.2.1‖}
  have hF_meas : MeasurableSet F :=
    isOpen_lt continuous_const (continuous_fst.fst.sub continuous_snd.fst).norm |>.measurableSet
  have hint_ind : Integrable (F.indicator fun _ ↦ Metric.diam Y ^ q) (coupledPlan γ₀ γ₁ β) :=
    (integrable_const (Metric.diam Y ^ q)).indicator hF_meas
  have hstep : ∫ w, ‖w.1.2 - w.2.2‖ ^ q ∂(coupledPlan γ₀ γ₁ β) ≤
      (∫ x₀, subgradOsc φ s x₀ ^ q ∂ρ₀) + Metric.diam Y ^ q * β.real {p | s < ‖p.1 - p.2‖} := by
    have hB_meas : MeasurableSet {p : Euc d × Euc d | s < ‖p.1 - p.2‖} :=
      isOpen_lt continuous_const (continuous_fst.sub continuous_snd).norm |>.measurableSet
    have hβ_eq : β {p | s < ‖p.1 - p.2‖} = (coupledPlan γ₀ γ₁ β) F := by
      conv_lhs => rw [← map_fst_fst_coupledPlan hγ₀ hγ₁ hβ,
        Measure.map_apply (measurable_fst.fst.prodMk measurable_snd.fst) hB_meas]
      rfl
    rw [← hγ₀.integral_comp_fst hint_osc₀.aestronglyMeasurable,
      ← hπ.integral_comp_fst (hγ₀.integrable_comp_fst hint_osc₀).aestronglyMeasurable,
      show Metric.diam Y ^ q * β.real {p | s < ‖p.1 - p.2‖} =
        ∫ w, F.indicator (fun _ ↦ Metric.diam Y ^ q) w ∂(coupledPlan γ₀ γ₁ β) by
        rw [integral_indicator hF_meas, setIntegral_const, smul_eq_mul, mul_comm,
          measureReal_def, measureReal_def, hβ_eq],
      ← integral_add hint_osc hint_ind]
    refine integral_mono_ae hint_lhs (hint_osc.add hint_ind) ?_
    filter_upwards [hy₀_ae, hy₁_ae, hy_mem] with w hw₀ hw₁ ⟨hy₀, hy₁⟩
    by_cases hwF : w ∈ F
    · rw [Set.indicator_of_mem hwF]
      exact (Real.rpow_le_rpow (norm_nonneg _)
        (dist_eq_norm w.1.2 w.2.2 ▸ Metric.dist_le_diam_of_mem hY hy₀ hy₁) hq₀).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg (subgradOsc_nonneg φ s w.1.1) q))
    · rw [Set.indicator_of_notMem hwF, add_zero]
      have hx₁_ball : w.2.1 ∈ Metric.closedBall w.1.1 s := by
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; exact not_lt.mp hwF
      exact Real.rpow_le_rpow (norm_nonneg _)
        (norm_sub_le_subgradOsc hφ (Metric.mem_closedBall_self hs) hx₁_ball hw₀ hw₁) hq₀
  linarith [integral_subgradOsc_rpow_le_of_isCoupling hq₀ hY hφ hsub hα s η]

/-- **Lemma 2.5 (`\label{lem: general coupling of plans}`, Part 2 — extended-nonnegative Fenchel-gap
form).** Without assuming $\mathrm{spt}\,\gamma_1 \subseteq \mathrm{graph}(\partial\phi)$, for
$s > 0$ and any $\eta \in \mathbb{R}$,
$\int^- \|y_0 - y_1\|^q\,d\pi_\beta \le D_Y^{q - 1}\int D_{s + \eta}\phi(\tilde x)\,d\tilde\rho +
\frac{D_Y^{q - 1}}{s}\int^- G_\phi(x_0, y_1)\,d\pi_\beta + D_Y^q\,\alpha(\|\tilde x - x_0\| > \eta)$
in $[0, \infty]$. -/
theorem lintegral_coupledPlan_le_of_efenchelGap {d : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {Y : Set (Euc d)} (hY : Bornology.IsBounded Y) {φ : Euc d → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (hsub : TauCeti.subgradientImage (innerₗ (Euc d)) (fun z ↦ (φ z : EReal)) Set.univ ⊆ Y)
    {ρ_tilde ρ₀ ρ₁ μ₀ μ₁ : Measure (Euc d)} [IsFiniteMeasure ρ_tilde] (hμ₁ : IsSupportedProbOn Y μ₁)
    {γ₀ γ₁ α β : Measure (Euc d × Euc d)}
    (hγ₀ : TauCeti.IsCoupling γ₀ ρ₀ μ₀) (hγ₁ : TauCeti.IsCoupling γ₁ ρ₁ μ₁)
    (hγ₀_sub : ∀ᵐ z ∂γ₀,
      z.2 ∈ TauCeti.subdifferential (innerₗ (Euc d)) (fun u ↦ (φ u : EReal)) z.1)
    (hα : TauCeti.IsCoupling α ρ_tilde ρ₀) (hβ : TauCeti.IsCoupling β ρ₀ ρ₁)
    {s : ℝ} (hs : 0 < s) (η : ℝ) :
    ∫⁻ w, ENNReal.ofReal (‖w.1.2 - w.2.2‖ ^ q) ∂(coupledPlan γ₀ γ₁ β) ≤
      ENNReal.ofReal (Metric.diam Y ^ (q - 1) * ∫ x, subgradOsc φ (s + η) x ∂ρ_tilde) +
        ENNReal.ofReal (Metric.diam Y ^ (q - 1) / s) *
          (∫⁻ w, efenchelGap φ w.1.1 w.2.2 ∂(coupledPlan γ₀ γ₁ β)) +
        ENNReal.ofReal (Metric.diam Y ^ q * α.real {p | η < ‖p.1 - p.2‖}) := by
  obtain ⟨_, hπ, _⟩ := coupledPlan_aux hα hγ₀ hγ₁ hβ
  have hy₀_sub_ae := hπ.measurePreserving_fst.quasiMeasurePreserving.ae hγ₀_sub
  have hy₁_Y_ae := hπ.measurePreserving_snd.quasiMeasurePreserving.ae
    (hγ₁.measurePreserving_snd.quasiMeasurePreserving.ae hμ₁.ae_mem)
  have hDq1 : 0 ≤ Metric.diam Y ^ (q - 1) := Real.rpow_nonneg Metric.diam_nonneg _
  have hm_osc : Measurable (fun w : (Euc d × Euc d) × (Euc d × Euc d) ↦
      ENNReal.ofReal (Metric.diam Y ^ (q - 1) * subgradOsc φ s w.1.1)) :=
    ((measurable_subgradOsc hφ s).comp measurable_fst.fst).const_mul _ |>.ennreal_ofReal
  have hm_gap : Measurable (fun w : (Euc d × Euc d) × (Euc d × Euc d) ↦
      efenchelGap φ w.1.1 w.2.2) :=
    (measurable_efenchelGap (continuous_of_convexOn_univ hφ)).comp
      (measurable_fst.fst.prodMk measurable_snd.snd)
  have hstep1 : ∫⁻ w, ENNReal.ofReal (‖w.1.2 - w.2.2‖ ^ q) ∂(coupledPlan γ₀ γ₁ β) ≤
      (∫⁻ w, ENNReal.ofReal (Metric.diam Y ^ (q - 1) * subgradOsc φ s w.1.1)
        ∂(coupledPlan γ₀ γ₁ β)) + ENNReal.ofReal (Metric.diam Y ^ (q - 1) / s) *
        ∫⁻ w, efenchelGap φ w.1.1 w.2.2 ∂(coupledPlan γ₀ γ₁ β) := by
    rw [← lintegral_const_mul _ hm_gap, ← lintegral_add_left hm_osc]
    refine lintegral_mono_ae ?_
    filter_upwards [hy₀_sub_ae, hy₁_Y_ae] with w hw₀ hw₁
    have hy₀_Y := hsub ((TauCeti.mem_subgradientImage_iff (innerₗ (Euc d))).mpr
      ⟨w.1.1, trivial, hw₀⟩)
    have hrp : ‖w.1.2 - w.2.2‖ ^ q ≤ Metric.diam Y ^ (q - 1) * ‖w.2.2 - w.1.2‖ := by
      rw [norm_sub_rev w.2.2 w.1.2]
      exact rpow_le_rpow_sub_one_mul (norm_nonneg _)
        (dist_eq_norm w.1.2 w.2.2 ▸ Metric.dist_le_diam_of_mem hY hy₀_Y hw₁) hq
    calc ENNReal.ofReal (‖w.1.2 - w.2.2‖ ^ q)
      _ ≤ ENNReal.ofReal (Metric.diam Y ^ (q - 1) * ‖w.2.2 - w.1.2‖) := ENNReal.ofReal_le_ofReal hrp
      _ = ENNReal.ofReal (Metric.diam Y ^ (q - 1)) * ENNReal.ofReal ‖w.2.2 - w.1.2‖ :=
          ENNReal.ofReal_mul hDq1
      _ ≤ ENNReal.ofReal (Metric.diam Y ^ (q - 1)) *
            (ENNReal.ofReal (subgradOsc φ s w.1.1) +
              efenchelGap φ w.1.1 w.2.2 / ENNReal.ofReal s) := by
          gcongr; exact norm_sub_le_subgradOsc_add_efenchelGap_div hφ w.2.2 hw₀ hs
      _ = ENNReal.ofReal (Metric.diam Y ^ (q - 1) * subgradOsc φ s w.1.1) +
            ENNReal.ofReal (Metric.diam Y ^ (q - 1) / s) * efenchelGap φ w.1.1 w.2.2 := by
          rw [mul_add, ← ENNReal.ofReal_mul hDq1, ENNReal.ofReal_div_of_pos hs,
            div_eq_mul_inv, div_eq_mul_inv]; ring
  have hint_s0 : Integrable (subgradOsc φ s) ρ₀ := by
    simpa [Real.rpow_one] using integrable_subgradOsc_rpow hφ hY hsub s zero_le_one ρ₀
  have hint_sw := (hπ.integrable_comp_fst (hγ₀.integrable_comp_fst hint_s0)).const_mul
    (Metric.diam Y ^ (q - 1))
  rw [← ofReal_integral_eq_lintegral_ofReal hint_sw
      (.of_forall fun w ↦ mul_nonneg hDq1 (subgradOsc_nonneg φ s w.1.1)), integral_const_mul,
    hπ.integral_comp_fst (hγ₀.integrable_comp_fst hint_s0).aestronglyMeasurable,
    hγ₀.integral_comp_fst hint_s0.aestronglyMeasurable] at hstep1
  have h1 := integral_subgradOsc_rpow_le_of_isCoupling zero_le_one hY hφ hsub hα s η
  simp only [Real.rpow_one] at h1
  have hosc_enn : ENNReal.ofReal (Metric.diam Y ^ (q - 1) * ∫ x₀, subgradOsc φ s x₀ ∂ρ₀) ≤
      ENNReal.ofReal (Metric.diam Y ^ (q - 1) * ∫ x, subgradOsc φ (s + η) x ∂ρ_tilde) +
        ENNReal.ofReal (Metric.diam Y ^ q * α.real {p | η < ‖p.1 - p.2‖}) := by
    rw [← ENNReal.ofReal_add
      (mul_nonneg hDq1 (integral_nonneg fun x ↦ subgradOsc_nonneg φ (s + η) x))
      (mul_nonneg (Real.rpow_nonneg Metric.diam_nonneg q) measureReal_nonneg)]
    have hm := mul_le_mul_of_nonneg_left h1 hDq1
    rw [mul_add, ← mul_assoc, rpow_sub_one_mul_self Metric.diam_nonneg hq] at hm
    exact ENNReal.ofReal_le_ofReal hm
  refine (hstep1.trans (add_le_add hosc_enn le_rfl)).trans_eq ?_
  abel

/-- **Lemma 2.5 (`\label{lem: general coupling of plans}`, Part 2 — real Bochner-integral form).**
Without assuming $\mathrm{spt}\,\gamma_1 \subseteq \mathrm{graph}(\partial\phi)$, for $s > 0$,
$\eta \in \mathbb{R}$, and $\pi_\beta$-almost-everywhere finite, integrable Fenchel gap
$G_\phi(x_0, y_1)$,
$\int \|y_0 - y_1\|^q\,d\pi_\beta \le D_Y^{q - 1}\int D_{s + \eta}\phi(\tilde x)\,d\tilde\rho +
\frac{D_Y^{q - 1}}{s}\int G_\phi(x_0, y_1)\,d\pi_\beta +
D_Y^q\,\alpha(\|\tilde x - x_0\| > \eta)$. -/
theorem integral_coupledPlan_le_of_fenchelGap {d : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {Y : Set (Euc d)} (hY : Bornology.IsBounded Y) {φ : Euc d → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (hsub : TauCeti.subgradientImage (innerₗ (Euc d)) (fun z ↦ (φ z : EReal)) Set.univ ⊆ Y)
    {ρ_tilde ρ₀ ρ₁ μ₀ μ₁ : Measure (Euc d)} [IsFiniteMeasure ρ_tilde] (hμ₁ : IsSupportedProbOn Y μ₁)
    {γ₀ γ₁ α β : Measure (Euc d × Euc d)}
    (hγ₀ : TauCeti.IsCoupling γ₀ ρ₀ μ₀) (hγ₁ : TauCeti.IsCoupling γ₁ ρ₁ μ₁)
    (hγ₀_sub : ∀ᵐ z ∂γ₀,
      z.2 ∈ TauCeti.subdifferential (innerₗ (Euc d)) (fun u ↦ (φ u : EReal)) z.1)
    (hα : TauCeti.IsCoupling α ρ_tilde ρ₀) (hβ : TauCeti.IsCoupling β ρ₀ ρ₁)
    {s : ℝ} (hs : 0 < s) (η : ℝ)
    (hfin : ∀ᵐ w ∂(coupledPlan γ₀ γ₁ β), efenchelGap φ w.1.1 w.2.2 ≠ ⊤)
    (hint : Integrable (fun w ↦ fenchelGap φ w.1.1 w.2.2) (coupledPlan γ₀ γ₁ β)) :
    ∫ w, ‖w.1.2 - w.2.2‖ ^ q ∂(coupledPlan γ₀ γ₁ β) ≤
      Metric.diam Y ^ (q - 1) * (∫ x, subgradOsc φ (s + η) x ∂ρ_tilde) +
        (Metric.diam Y ^ (q - 1) / s) * (∫ w, fenchelGap φ w.1.1 w.2.2 ∂(coupledPlan γ₀ γ₁ β)) +
        Metric.diam Y ^ q * α.real {p | η < ‖p.1 - p.2‖} := by
  obtain ⟨_, hπ, _⟩ := coupledPlan_aux hα hγ₀ hγ₁ hβ
  have hy_mem : ∀ᵐ w ∂(coupledPlan γ₀ γ₁ β), w.1.2 ∈ Y ∧ w.2.2 ∈ Y :=
    (hπ.measurePreserving_fst.quasiMeasurePreserving.ae hγ₀_sub).mp
      ((hπ.measurePreserving_snd.quasiMeasurePreserving.ae
        (hγ₁.measurePreserving_snd.quasiMeasurePreserving.ae hμ₁.ae_mem)).mono fun w hw₁ hw₀ ↦
          ⟨hsub ((TauCeti.mem_subgradientImage_iff (innerₗ (Euc d))).mpr ⟨w.1.1, trivial, hw₀⟩),
           hw₁⟩)
  have hint_lhs := integrable_norm_snd_sub_rpow_of_ae_mem (zero_le_one.trans hq) hY hy_mem
  have hle := lintegral_coupledPlan_le_of_efenchelGap hq hY hφ hsub hμ₁ hγ₀ hγ₁ hγ₀_sub hα hβ hs η
  have hgap_eq : ∫⁻ w, efenchelGap φ w.1.1 w.2.2 ∂(coupledPlan γ₀ γ₁ β) =
      ENNReal.ofReal (∫ w, fenchelGap φ w.1.1 w.2.2 ∂(coupledPlan γ₀ γ₁ β)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun w ↦ fenchelGap_nonneg φ w.1.1 w.2.2)]
    exact lintegral_congr_ae (hfin.mono fun _ hw ↦ (ofReal_fenchelGap hw).symm)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_lhs
      (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q), hgap_eq] at hle
  have hDq1 : 0 ≤ Metric.diam Y ^ (q - 1) := Real.rpow_nonneg Metric.diam_nonneg _
  have ht1 : 0 ≤ Metric.diam Y ^ (q - 1) * ∫ x, subgradOsc φ (s + η) x ∂ρ_tilde :=
    mul_nonneg hDq1 (integral_nonneg fun x ↦ subgradOsc_nonneg φ (s + η) x)
  have ht2 : 0 ≤ (Metric.diam Y ^ (q - 1) / s) *
      ∫ w, fenchelGap φ w.1.1 w.2.2 ∂(coupledPlan γ₀ γ₁ β) :=
    mul_nonneg (div_nonneg hDq1 hs.le) (integral_nonneg fun w ↦ fenchelGap_nonneg φ w.1.1 w.2.2)
  have ht3 : 0 ≤ Metric.diam Y ^ q * α.real {p | η < ‖p.1 - p.2‖} :=
    mul_nonneg (Real.rpow_nonneg Metric.diam_nonneg q) measureReal_nonneg
  rw [← ENNReal.ofReal_mul (div_nonneg hDq1 hs.le), ← ENNReal.ofReal_add ht1 ht2,
    ← ENNReal.ofReal_add (add_nonneg ht1 ht2) ht3,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg ht1 ht2) ht3)] at hle
  exact hle

/-- Markov tail bound for any optimal $r$-Wasserstein coupling ($1 \le r < \infty$): if $\alpha$
attains `wassersteinEDist r μ₁ μ₂` and $\eta > 0$, then
$\alpha(\|z_1 - z_2\| > \eta) \le (W_r(\mu_1, \mu_2) / \eta)^r$. -/
theorem measureReal_gt_le_marginalW_div_rpow {d : ℕ} {r : ℝ≥0∞} (hr₁ : 1 ≤ r) (hr_top : r ≠ ⊤)
    {μ₁ μ₂ : Measure (Euc d)} (hfin : TauCeti.wassersteinEDist r μ₁ μ₂ ≠ ⊤)
    {α : Measure (Euc d × Euc d)}
    (hopt : eLpNorm (fun z ↦ edist z.1 z.2) r α = TauCeti.wassersteinEDist r μ₁ μ₂)
    {η : ℝ} (hη : 0 < η) :
    α.real {p | η < ‖p.1 - p.2‖} ≤ (marginalW r μ₁ μ₂ / η) ^ r.toReal := by
  have hr₀ : r ≠ 0 := (zero_lt_one.trans_le hr₁).ne'
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr₀ hr_top
  have hηr : 0 < η ^ r.toReal := Real.rpow_pos_of_pos hη r.toReal
  rw [Real.div_rpow (marginalW_nonneg r μ₁ μ₂) hη.le, le_div_iff₀ hηr, mul_comm]
  have hf_meas : Measurable (fun z : Euc d × Euc d ↦ ‖z.1 - z.2‖ ^ r.toReal) :=
    ((measurable_fst.sub measurable_snd).norm).pow_const r.toReal
  have hlint : ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ r.toReal) ∂α =
      ENNReal.ofReal (marginalW r μ₁ μ₂ ^ r.toReal) := by
    calc ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ r.toReal) ∂α
      _ = ∫⁻ z, edist z.1 z.2 ^ r.toReal ∂α := lintegral_congr fun z ↦ by
          rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le]
      _ = eLpNorm (fun z ↦ edist z.1 z.2) r α ^ r.toReal :=
          (TauCeti.eLpNorm_rpow_eq_lintegral hr₀ hr_top measurable_edist.aemeasurable).symm
      _ = TauCeti.wassersteinEDist r μ₁ μ₂ ^ r.toReal := by rw [hopt]
      _ = ENNReal.ofReal (marginalW r μ₁ μ₂ ^ r.toReal) := by
          rw [← ofReal_marginalW hfin,
            ENNReal.ofReal_rpow_of_nonneg (marginalW_nonneg r μ₁ μ₂) hr_pos.le]
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := α) hf_meas.ennreal_ofReal.aemeasurable
    (ENNReal.ofReal (η ^ r.toReal))
  rw [hlint] at hmarkov
  have hsub : {z : Euc d × Euc d | η < ‖z.1 - z.2‖} ⊆
      {x | ENNReal.ofReal (η ^ r.toReal) ≤ ENNReal.ofReal (‖x.1 - x.2‖ ^ r.toReal)} :=
    fun _ hz ↦ ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hη.le hz.le hr_pos.le)
  have hle_enn := (mul_le_mul_right (measure_mono hsub) _).trans hmarkov
  rw [measureReal_def, ← ENNReal.toReal_ofReal hηr.le, ← ENNReal.toReal_mul,
    ← ENNReal.toReal_ofReal (Real.rpow_nonneg (marginalW_nonneg r μ₁ μ₂) _)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn

/-- Vanishing tail bound for any optimal $\infty$-Wasserstein coupling: if $\alpha$ attains
`wassersteinEDist ⊤ μ₁ μ₂` and $W_\infty(\mu_1, \mu_2) \le \eta$, then
$\alpha(\|z_1 - z_2\| > \eta) = 0$. -/
theorem measureReal_gt_eq_zero_of_marginalW_top_le {d : ℕ} {μ₁ μ₂ : Measure (Euc d)}
    (hfin : TauCeti.wassersteinEDist ⊤ μ₁ μ₂ ≠ ⊤) {α : Measure (Euc d × Euc d)}
    (hopt : eLpNorm (fun z ↦ edist z.1 z.2) ⊤ α = TauCeti.wassersteinEDist ⊤ μ₁ μ₂)
    {η : ℝ} (hη : marginalW ⊤ μ₁ μ₂ ≤ η) :
    α.real {p | η < ‖p.1 - p.2‖} = 0 := by
  have hae : ∀ᵐ z ∂α, edist z.1 z.2 ≤ eLpNorm (fun z ↦ edist z.1 z.2) ⊤ α := by
    rw [eLpNorm_exponent_top measurable_edist.aestronglyMeasurable]
    simpa [eNorm_eq_self] using ae_le_eLpNormEssSup (f := fun z : _ × _ ↦ edist z.1 z.2) (μ := α)
  have hnull : α {p | η < ‖p.1 - p.2‖} = 0 := by
    rw [← compl_mem_ae_iff]
    filter_upwards [hae] with z hz
    rw [hopt, ← ofReal_marginalW hfin, edist_dist, dist_eq_norm,
      ENNReal.ofReal_le_ofReal_iff (marginalW_nonneg ⊤ μ₁ μ₂)] at hz
    exact not_lt.mpr (hz.trans hη)
  simp [measureReal_def, hnull]

end Papers.arxiv_2609_35574
