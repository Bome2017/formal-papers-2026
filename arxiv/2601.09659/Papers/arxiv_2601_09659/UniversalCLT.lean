module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel de Carvalho, "On the Kolmogorov
   Superposition Theorem and Regular Means", arXiv:2601.09659, https://arxiv.org/abs/2601.09659.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QuasiArithmeticMean.Interval
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2601_09659.RegularMeans

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Kolmogorov Expected Values and Universal Central Limit Theorem

This module formalizes Section 3.1 of Miguel de Carvalho, *On
the Kolmogorov Superposition Theorem and Regular Means* (`arXiv:2601.09659`):

1. **Kolmogorov expected value**: `E_g(X) = g⁻¹(E[g(X)])`, its bridge to
   `MeasureTheory.quasiArithmeticMeanOn`, and its exact Table 1 specializations (arithmetic,
   geometric, harmonic, power, and exponential expectations).
2. **Universal Central Limit Theorem (`\label{UCLT}`, Theorem 5)**: for i.i.d. random variables
   `X_0, X_1, ...` with `g(X_0) ∈ L²(P)` and `g'(E_g(X)) ≠ 0`,
   `√n (M_g(X_0, ..., X_{n-1}) - E_g(X))` converges in distribution to
   `N(0, Var(g(X)) / g'(E_g(X))²)`, proved unconditionally under standard Lean axioms by
   combining `ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub` with a 1D scalar
   stochastic delta method, together with a domain-only variant `of_mem_ae` (no global
   measurability assumption on `g` outside `Ω`) and an explicit i.i.d. `LogNormal(0, 1)` joint
   witness. (The Edgeworth expansion and LogNormal moment reduction appear in
   `Papers.arxiv_2601_09659.EdgeworthMoments`.)

## Main declarations

* `Papers.arxiv_2601_09659.kolmogorovExpectation` and
  `Papers.arxiv_2601_09659.kolmogorovExpectation_eq_quasiArithmeticMeanOn`: Kolmogorov's
  generalized expectation `E_g(X) = g⁻¹(∫ g(X) dP)` and its agreement with
  `MeasureTheory.quasiArithmeticMeanOn`.
* `Papers.arxiv_2601_09659.kolmogorovExpectation_id_eq`, `_log_eq`, `_inv_eq`, `_rpow_eq`,
  `_exp_eq`: Table 1 expectations.
* `Papers.arxiv_2601_09659.tendstoInDistribution_universalCLT`,
  `Papers.arxiv_2601_09659.tendstoInDistribution_universalCLT_of_mem_ae`, and
  `Papers.arxiv_2601_09659.exists_universalCLT_logNormal_witness`: **Theorem 5**,
  its domain-only a.e. formulation, and an i.i.d. `LogNormal(0, 1)` joint witness.

## Source correspondence

* Section 3.1, Equation & Section 2.2 Table 1:
  `kolmogorovExpectation`, `kolmogorovExpectation_eq_quasiArithmeticMeanOn`, and specialization
  lemmas.
* Section 3.1, Theorem 5 (`\label{UCLT}`, Equation `\label{avar}`):
  `tendstoInDistribution_universalCLT`, `tendstoInDistribution_universalCLT_of_mem_ae`,
  `exists_universalCLT_logNormal_witness`.

## Formalization notes

None in Section 3.1 theorems. Regularity hypotheses implicit in Theorem 5 — `g'(E_g(X)) ≠ 0` and
`E_g(X) ∈ interior Ω`, plus either global Borel measurability of `g` (with `E[g(X_0)] ∈ g '' Ω`)
or `X k ∈ Ω` almost surely — are stated explicitly.
-/

public section

namespace Papers.arxiv_2601_09659

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Kolmogorov Expected Value and Table 1 Specializations -/

/-- The Kolmogorov expected value `E_g(X) = g⁻¹(∫ ω, g (X ω) ∂P)` with respect to generator `g`
on `Ω` and measure `P`, defined using `Real.invOnSet`. -/
noncomputable def kolmogorovExpectation {α : Type*} [MeasurableSpace α]
    (Ω : Set ℝ) (g : ℝ → ℝ) (P : Measure α) (X : α → ℝ) : ℝ :=
  Real.invOnSet g Ω (∫ ω, g (X ω) ∂P)

theorem kolmogorovExpectation_def {α : Type*} [MeasurableSpace α]
    (Ω : Set ℝ) (g : ℝ → ℝ) (P : Measure α) (X : α → ℝ) :
    kolmogorovExpectation Ω g P X = Real.invOnSet g Ω (∫ ω, g (X ω) ∂P) := by
  rw [kolmogorovExpectation]

theorem kolmogorovExpectation_mem {α : Type*} [MeasurableSpace α]
    {Ω : Set ℝ} {g : ℝ → ℝ} {P : Measure α} {X : α → ℝ}
    (hint : (∫ ω, g (X ω) ∂P) ∈ g '' Ω) :
    kolmogorovExpectation Ω g P X ∈ Ω :=
  Real.invOnSet_mem_of_mem_image hint

theorem apply_kolmogorovExpectation {α : Type*} [MeasurableSpace α]
    {Ω : Set ℝ} {g : ℝ → ℝ} {P : Measure α} {X : α → ℝ}
    (hint : (∫ ω, g (X ω) ∂P) ∈ g '' Ω) :
    g (kolmogorovExpectation Ω g P X) = ∫ ω, g (X ω) ∂P :=
  Real.apply_invOnSet_of_mem_image hint

theorem kolmogorovExpectation_eq_iff {α : Type*} [MeasurableSpace α]
    {Ω : Set ℝ} {g : ℝ → ℝ} (hg : IsRegularGenerator Ω g)
    {P : Measure α} {X : α → ℝ} (hint : (∫ ω, g (X ω) ∂P) ∈ g '' Ω)
    {m : ℝ} (hm : m ∈ Ω) :
    kolmogorovExpectation Ω g P X = m ↔ g m = ∫ ω, g (X ω) ∂P := by
  refine ⟨fun h ↦ h ▸ apply_kolmogorovExpectation hint, fun h ↦ ?_⟩
  exact hg.injOn (kolmogorovExpectation_mem hint) hm
    ((apply_kolmogorovExpectation hint).trans h.symm)

/-- Under any probability measure `P`, `kolmogorovExpectation Ω g P X` coincides with
`MeasureTheory.quasiArithmeticMeanOn g Ω X P`. -/
theorem kolmogorovExpectation_eq_quasiArithmeticMeanOn {α : Type*} [MeasurableSpace α]
    (Ω : Set ℝ) (g : ℝ → ℝ) (P : Measure α) [IsProbabilityMeasure P] (X : α → ℝ) :
    kolmogorovExpectation Ω g P X = MeasureTheory.quasiArithmeticMeanOn g Ω X P := by
  rw [kolmogorovExpectation_def, MeasureTheory.quasiArithmeticMeanOn_def, probReal_univ,
    inv_one, one_mul]

/-- **Arithmetic expectation** (`g(x) = x`, `Ω = ℝ`): `E_{id}(X) = E[X]`. -/
theorem kolmogorovExpectation_id_eq {α : Type*} [MeasurableSpace α]
    (P : Measure α) (X : α → ℝ) :
    kolmogorovExpectation Set.univ (id : ℝ → ℝ) P X = ∫ ω, X ω ∂P := by
  have hint : (∫ ω, (id : ℝ → ℝ) (X ω) ∂P) ∈ (id : ℝ → ℝ) '' Set.univ :=
    ⟨∫ ω, X ω ∂P, Set.mem_univ _, rfl⟩
  exact (kolmogorovExpectation_eq_iff isRegularGenerator_id hint (Set.mem_univ _)).mpr rfl

/-- **Geometric expectation** (`g(x) = log x`, `Ω = (0, ∞)`): `E_{log}(X) = exp(E[log X])`. -/
theorem kolmogorovExpectation_log_eq {α : Type*} [MeasurableSpace α]
    (P : Measure α) (X : α → ℝ) :
    kolmogorovExpectation (Set.Ioi (0 : ℝ)) Real.log P X =
      Real.exp (∫ ω, Real.log (X ω) ∂P) := by
  have hexp_pos : 0 < Real.exp (∫ ω, Real.log (X ω) ∂P) := Real.exp_pos _
  have hint : (∫ ω, Real.log (X ω) ∂P) ∈ Real.log '' Set.Ioi (0 : ℝ) :=
    ⟨Real.exp (∫ ω, Real.log (X ω) ∂P), hexp_pos, Real.log_exp _⟩
  exact (kolmogorovExpectation_eq_iff isRegularGenerator_log hint hexp_pos).mpr (Real.log_exp _)

/-- **Harmonic expectation** (`g(x) = 1 / x`, `Ω = (0, ∞)`): `E_{1/x}(X) = 1 / E[1 / X]` when
`0 < E[1 / X]`. -/
theorem kolmogorovExpectation_inv_eq {α : Type*} [MeasurableSpace α]
    (P : Measure α) (X : α → ℝ) (hpos : 0 < ∫ ω, (X ω)⁻¹ ∂P) :
    kolmogorovExpectation (Set.Ioi (0 : ℝ)) (Inv.inv : ℝ → ℝ) P X =
      (∫ ω, (X ω)⁻¹ ∂P)⁻¹ := by
  have hinv_pos : 0 < (∫ ω, (X ω)⁻¹ ∂P)⁻¹ := inv_pos.mpr hpos
  have hint : (∫ ω, (X ω)⁻¹ ∂P) ∈ (Inv.inv : ℝ → ℝ) '' Set.Ioi (0 : ℝ) :=
    ⟨(∫ ω, (X ω)⁻¹ ∂P)⁻¹, hinv_pos, inv_inv _⟩
  exact (kolmogorovExpectation_eq_iff isRegularGenerator_inv hint hinv_pos).mpr (inv_inv _)

/-- **Power expectation** (`g(x) = x^p`, `p ≠ 0`, `Ω = (0, ∞)`): `E_{x^p}(X) = (E[X^p])^{1/p}`
when `0 < E[X^p]`. -/
theorem kolmogorovExpectation_rpow_eq {α : Type*} [MeasurableSpace α]
    {p : ℝ} (hp : p ≠ 0) (P : Measure α) (X : α → ℝ) (hpos : 0 < ∫ ω, (X ω) ^ p ∂P) :
    kolmogorovExpectation (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t ^ p) P X =
      (∫ ω, (X ω) ^ p ∂P) ^ p⁻¹ := by
  have hrhs_pos : 0 < (∫ ω, (X ω) ^ p ∂P) ^ p⁻¹ := Real.rpow_pos_of_pos hpos _
  have hrpow_id : ((∫ ω, (X ω) ^ p ∂P) ^ p⁻¹) ^ p = ∫ ω, (X ω) ^ p ∂P := by
    rw [← Real.rpow_mul hpos.le, inv_mul_cancel₀ hp, Real.rpow_one]
  have hint : (∫ ω, (X ω) ^ p ∂P) ∈ (fun t : ℝ ↦ t ^ p) '' Set.Ioi (0 : ℝ) :=
    ⟨(∫ ω, (X ω) ^ p ∂P) ^ p⁻¹, hrhs_pos, hrpow_id⟩
  exact (kolmogorovExpectation_eq_iff (isRegularGenerator_rpow hp) hint hrhs_pos).mpr hrpow_id

/-- **Exponential expectation** (`g(x) = exp x`, `Ω = ℝ`): `E_{exp}(X) = log(E[exp X])` when
`0 < E[exp X]`. -/
theorem kolmogorovExpectation_exp_eq {α : Type*} [MeasurableSpace α]
    (P : Measure α) (X : α → ℝ) (hpos : 0 < ∫ ω, Real.exp (X ω) ∂P) :
    kolmogorovExpectation Set.univ Real.exp P X =
      Real.log (∫ ω, Real.exp (X ω) ∂P) := by
  have hint : (∫ ω, Real.exp (X ω) ∂P) ∈ Real.exp '' Set.univ :=
    ⟨Real.log (∫ ω, Real.exp (X ω) ∂P), Set.mem_univ _, Real.exp_log hpos⟩
  exact (kolmogorovExpectation_eq_iff isRegularGenerator_exp hint (Set.mem_univ _)).mpr
    (Real.exp_log hpos)

/-! ### 2. Theorem 5: Universal Central Limit Theorem -/

/-- If `g : ℝ → ℝ` is a regular generator on an interval `Ω` and `θ ∈ interior Ω`, then `g '' Ω`
contains a neighborhood of `g θ`, so `Real.invOnSet g Ω` is a continuous local left inverse of
`g` at `g θ`. -/
private lemma image_mem_nhds_of_mem_interior {Ω : Set ℝ} {g : ℝ → ℝ}
    (hg : IsRegularGenerator Ω g) {θ : ℝ} (hθ : θ ∈ interior Ω) :
    g '' Ω ∈ 𝓝 (g θ) := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hθ
  obtain ⟨r, hr_pos, hr_sub⟩ := hθ
  have hlo_mem : θ - r / 2 ∈ Ω := hr_sub
    (by rw [Metric.mem_ball, Real.dist_eq]; exact abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hhi_mem : θ + r / 2 ∈ Ω := hr_sub
    (by rw [Metric.mem_ball, Real.dist_eq]; exact abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hIcc_sub : Set.Icc (θ - r / 2) (θ + r / 2) ⊆ Ω := hg.ordConnected.out hlo_mem hhi_mem
  have hcont_sub : ContinuousOn g (Set.Icc (θ - r / 2) (θ + r / 2)) :=
    hg.continuousOn.mono hIcc_sub
  rcases hg.strictMonoOrAnti with hmono | hanti
  · have hlt1 : g (θ - r / 2) < g θ :=
      hmono hlo_mem (hr_sub (Metric.mem_ball_self hr_pos)) (by linarith)
    have hlt2 : g θ < g (θ + r / 2) :=
      hmono (hr_sub (Metric.mem_ball_self hr_pos)) hhi_mem (by linarith)
    refine Filter.mem_of_superset (Ioo_mem_nhds hlt1 hlt2) fun y hy ↦ ?_
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Ioo (by linarith : θ - r / 2 ≤ θ + r / 2)
      hcont_sub hy
    exact ⟨x, hIcc_sub (Set.Ioo_subset_Icc_self hx), rfl⟩
  · have hlt1 : g (θ + r / 2) < g θ :=
      hanti (hr_sub (Metric.mem_ball_self hr_pos)) hhi_mem (by linarith)
    have hlt2 : g θ < g (θ - r / 2) :=
      hanti hlo_mem (hr_sub (Metric.mem_ball_self hr_pos)) (by linarith)
    refine Filter.mem_of_superset (Ioo_mem_nhds hlt1 hlt2) fun y hy ↦ ?_
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Ioo' (by linarith : θ - r / 2 ≤ θ + r / 2)
      hcont_sub hy
    exact ⟨x, hIcc_sub (Set.Ioo_subset_Icc_self hx), rfl⟩

/-- Derivative of `Real.invOnSet g Ω` at `μ₀ = ∫ g(X₀) dP = g(E_g(X₀))`. -/
private lemma hasDerivAt_invOnSet_kolmogorovExpectation {α : Type*} [MeasurableSpace α]
    {Ω : Set ℝ} {g : ℝ → ℝ} (hg : IsRegularGenerator Ω g)
    {P : Measure α} {X₀ : α → ℝ} (hint : (∫ ω, g (X₀ ω) ∂P) ∈ g '' Ω)
    (hθ_int : kolmogorovExpectation Ω g P X₀ ∈ interior Ω)
    {g' : ℝ} (hderiv : HasDerivAt g g' (kolmogorovExpectation Ω g P X₀)) (hg' : g' ≠ 0) :
    HasDerivAt (Real.invOnSet g Ω) g'⁻¹ (∫ ω, g (X₀ ω) ∂P) := by
  set μ₀ := ∫ ω, g (X₀ ω) ∂P
  have hμ₀_eq : μ₀ = g (kolmogorovExpectation Ω g P X₀) :=
    (apply_kolmogorovExpectation hint).symm
  have hnhds : g '' Ω ∈ 𝓝 μ₀ := hμ₀_eq ▸ image_mem_nhds_of_mem_interior hg hθ_int
  have hcont_at : ContinuousAt (Real.invOnSet g Ω) μ₀ :=
    (Real.continuousOn_invOnSet hg.ordConnected.convex hg.continuousOn hg.strictMonoOrAnti
      μ₀ hint).continuousAt hnhds
  have hev_inv : ∀ᶠ y in 𝓝 μ₀, g (Real.invOnSet g Ω y) = y :=
    Filter.eventually_of_mem hnhds fun _ hy ↦ Real.apply_invOnSet_of_mem_image hy
  exact (show HasDerivAt g g' (Real.invOnSet g Ω μ₀) from hderiv).of_local_left_inverse
    hcont_at hg' hev_inv

private lemma tendstoInDistribution_congr_target_law {ι E Ω₁ Ω₂ : Type*} {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {μ : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)]
    {m₁ : MeasurableSpace Ω₁} {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁]
    {m₂ : MeasurableSpace Ω₂} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
    {mE : MeasurableSpace E} [TopologicalSpace E] [OpensMeasurableSpace E]
    {l : Filter ι} {X : (i : ι) → Ω i → E} {Z : Ω₁ → E} {W : Ω₂ → E}
    (h : TendstoInDistribution X l Z μ μ₁)
    (hW : AEMeasurable W μ₂) (hlaw : μ₁.map Z = μ₂.map W) :
    TendstoInDistribution X l W μ μ₂ where
  forall_aemeasurable := h.forall_aemeasurable
  aemeasurable_limit := hW
  tendsto := by
    have hlim : (⟨μ₁.map Z, inferInstance⟩ : ProbabilityMeasure E) =
        ⟨μ₂.map W, inferInstance⟩ := Subtype.ext hlaw
    rw [← hlim]
    exact h.tendsto

/-- Scalar 1D stochastic delta method via Portmanteau tail control and Slutsky's theorem. -/
private lemma tendstoInDistribution_smul_sub_of_measurable_of_hasFDerivAt
    {ι Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter ι} [l.IsCountablyGenerated]
    {r : ι → ℝ} {Y : ι → Ω → ℝ} {θ : ℝ} {Z : Ω' → ℝ} {h : ℝ → ℝ} {h' : ℝ →L[ℝ] ℝ}
    (hXZ : TendstoInDistribution (fun i ω ↦ r i • (Y i ω - θ)) l Z (fun _ ↦ P) P')
    (hr : Tendsto r l atTop) (hY : ∀ i, AEMeasurable (Y i) P) (hh : Measurable h)
    (hderiv : HasFDerivAt h h' θ) :
    TendstoInDistribution (fun i ω ↦ r i • (h (Y i ω) - h θ)) l
      (fun z ↦ h' (Z z)) (fun _ ↦ P) P' := by
  let V : ι → Ω → ℝ := fun i ω ↦ r i • (h (Y i ω) - h θ)
  let W : ι → Ω → ℝ := fun i ω ↦ h' (r i • (Y i ω - θ))
  have hV_meas (i : ι) : AEMeasurable (V i) P := by
    dsimp only [V]
    exact ((hh.comp_aemeasurable (hY i)).sub_const (h θ)).const_smul (r i)
  refine tendstoInDistribution_of_tendstoInMeasure_sub V (h' ∘ Z)
    (hXZ.continuous_comp h'.continuous) ?_ hV_meas
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.nhds_zero_basis_Iic.tendsto_right_iff]
  intro δ₀ hδ₀
  let s : ℕ → Set ℝ := fun M ↦ {x : ℝ | (M : ℝ) ≤ ‖x‖}
  have hs_closed (M : ℕ) : IsClosed (s M) := isClosed_le continuous_const continuous_norm
  have hs_anti : Antitone s := fun _ _ hmn _ hx ↦
    le_trans (Nat.cast_le.mpr hmn) (by simpa [s] using hx)
  have hs_inter : (⋂ M : ℕ, s M) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_forall, not_le, s]
    exact exists_nat_gt ‖x‖
  have : IsProbabilityMeasure (P'.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hXZ.aemeasurable_limit).mpr inferInstance
  have hmap_tendsto : Tendsto (fun M : ℕ ↦ (P'.map Z) (s M)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop
      (fun M ↦ (hs_closed M).measurableSet.nullMeasurableSet) hs_anti
      ⟨0, measure_ne_top (P'.map Z) (s 0)⟩
    simpa [Function.comp_def, hs_inter] using ht
  obtain ⟨M, hM_pos, hM_lt⟩ :=
    ((Filter.eventually_ge_atTop 1).and (hmap_tendsto.eventually (Iio_mem_nhds hδ₀))).exists
  have hM_real : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hlimsup : Filter.limsup (fun i ↦ (P.map (fun ω ↦ r i • (Y i ω - θ))) (s M)) l ≤
      (P'.map Z) (s M) := by
    simpa using ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hXZ.tendsto (hs_closed M)
  have hev_prob : ∀ᶠ i in l, (P.map (fun ω ↦ r i • (Y i ω - θ))) (s M) < δ₀ :=
    eventually_lt_of_limsup_lt (hlimsup.trans_lt hM_lt)
      (Filter.isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩)
  have hlo := (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp hderiv))
    (by positivity : 0 < ε / (2 * (M : ℝ)))
  rw [Metric.eventually_nhds_iff] at hlo
  obtain ⟨η, hη_pos, hη⟩ := hlo
  filter_upwards [hev_prob, hr.eventually_gt_atTop 0,
    hr.eventually_ge_atTop ((M : ℝ) / η)] with i hi_prob hi_pos hi_ge
  have hsub : {ω | ε ≤ ‖(V - W) i ω - 0‖} ⊆ {ω | (M : ℝ) ≤ ‖r i • (Y i ω - θ)‖} := by
    intro ω hω
    by_contra hlt
    simp only [Set.mem_ofPred_eq, not_le] at hlt
    have hnorm_smul : ‖r i • (Y i ω - θ)‖ = r i * ‖Y i ω - θ‖ := by
      rw [norm_smul, Real.norm_of_nonneg hi_pos.le]
    have hY_lt : ‖Y i ω - θ‖ < η := by
      have hmul : (M : ℝ) / η * ‖Y i ω - θ‖ < M := by
        calc
          (M : ℝ) / η * ‖Y i ω - θ‖ ≤ r i * ‖Y i ω - θ‖ :=
            mul_le_mul_of_nonneg_right hi_ge (norm_nonneg _)
          _ = ‖r i • (Y i ω - θ)‖ := hnorm_smul.symm
          _ < M := hlt
      exact lt_of_mul_lt_mul_left
        (by simpa [div_mul_cancel₀ _ hη_pos.ne'] using hmul :
          (M : ℝ) / η * ‖Y i ω - θ‖ < (M : ℝ) / η * η)
        (div_nonneg hM_real.le hη_pos.le)
    have hrem : ‖h (Y i ω) - h θ - h' (Y i ω - θ)‖ ≤
        ε / (2 * (M : ℝ)) * ‖Y i ω - θ‖ := by
      simpa [Real.dist_eq] using hη (by simpa [Real.dist_eq] using hY_lt)
    have hVW : (V - W) i ω - 0 = r i • (h (Y i ω) - h θ - h' (Y i ω - θ)) := by
      simp only [Pi.sub_apply, sub_zero, V, W, map_smul, ← smul_sub]
    have hnorm_VW : ‖(V - W) i ω - 0‖ ≤ ε / 2 := by
      rw [hVW, norm_smul, Real.norm_of_nonneg hi_pos.le]
      calc
        r i * ‖h (Y i ω) - h θ - h' (Y i ω - θ)‖
            ≤ r i * (ε / (2 * (M : ℝ)) * ‖Y i ω - θ‖) :=
          mul_le_mul_of_nonneg_left hrem hi_pos.le
        _ = ε / (2 * (M : ℝ)) * ‖r i • (Y i ω - θ)‖ := by rw [hnorm_smul]; ring
        _ ≤ ε / (2 * (M : ℝ)) * M := mul_le_mul_of_nonneg_left hlt.le (by positivity)
        _ = ε / 2 := by field_simp [hM_real.ne']
    linarith [show ε ≤ ‖(V - W) i ω - 0‖ from hω]
  have hmeas_pre : P {ω | (M : ℝ) ≤ ‖r i • (Y i ω - θ)‖} =
      (P.map (fun ω ↦ r i • (Y i ω - θ))) (s M) :=
    (Measure.map_apply_of_aemeasurable (hXZ.forall_aemeasurable i)
      (hs_closed M).measurableSet).symm
  exact le_trans (measure_mono hsub) (hmeas_pre ▸ hi_prob.le)

/-- **Universal Central Limit Theorem**: if `X_0, X_1, ...` are i.i.d. random variables,
`g : ℝ → ℝ` is a measurable regular generator on an interval `Ω` with `g ∘ X 0 ∈ L²(P)`,
`∫ ω, g (X 0 ω) ∂P ∈ g '' Ω`, `E_g(X_0) ∈ interior Ω`, and `HasDerivAt g g' (E_g(X_0))` with
`g' ≠ 0`, then `√n (M_g(X_0, ..., X_{n-1}) - E_g(X_0))` converges in distribution as `n → ∞` to
any random variable `W` with law `N(0, Var(g(X_0)) / (g'(E_g(X_0)))²)`. -/
theorem tendstoInDistribution_universalCLT {α β : Type*}
    [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    [MeasurableSpace β] {P' : Measure β} [IsProbabilityMeasure P']
    {Ω : Set ℝ} {g : ℝ → ℝ} (hg : IsRegularGenerator Ω g) (hg_meas : Measurable g)
    {X : ℕ → α → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hMemLp : MemLp (fun ω ↦ g (X 0 ω)) 2 P)
    (hint : (∫ ω, g (X 0 ω) ∂P) ∈ g '' Ω)
    (hθ_int : kolmogorovExpectation Ω g P (X 0) ∈ interior Ω)
    {g' : ℝ} (hderiv : HasDerivAt g g' (kolmogorovExpectation Ω g P (X 0))) (hg' : g' ≠ 0)
    {W : β → ℝ}
    (hW : HasLaw W
      (gaussianReal 0 ⟨Var[fun ω ↦ g (X 0 ω); P] / g' ^ 2,
        div_nonneg (variance_nonneg _ _) (sq_nonneg _)⟩) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) *
        (regularMean Ω g n (fun k : Fin n ↦ X k.1 ω) - kolmogorovExpectation Ω g P (X 0)))
      atTop W (fun _ ↦ P) P' := by
  let Y : ℕ → α → ℝ := fun k ω ↦ g (X k ω)
  let μ₀ : ℝ := ∫ ω, Y 0 ω ∂P
  let v₀ : ℝ≥0 := Var[Y 0; P].toNNReal
  have hindepY : iIndepFun Y P := hindep.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hidentY : ∀ k, IdentDistrib (Y k) (Y 0) P P := fun k ↦ (hident k).comp hg_meas
  have hclt_base :
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, Y k ω - n * μ₀))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 v₀) :=
    tendstoInDistribution_inv_sqrt_mul_sum_sub HasLaw.id hMemLp hindepY hidentY
  let Ybar : ℕ → α → ℝ := fun n ω ↦ TauCeti.finiteMean ℝ (fun k : Fin n ↦ Y k.1 ω)
  have hYbar_meas (n : ℕ) : AEMeasurable (Ybar n) P := by
    dsimp [Ybar]
    simp_rw [TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul]
    exact (Finset.aemeasurable_fun_sum Finset.univ fun (k : Fin n) _ ↦
      (hidentY k.1).aemeasurable_fst).const_mul _
  have hclt_mean :
      TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (Ybar n ω - μ₀))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 v₀) := by
    have hev : ∀ᶠ n : ℕ in atTop,
        (fun ω ↦ (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, Y k ω - n * μ₀)) =ᵐ[P]
          fun ω ↦ √(n : ℝ) • (Ybar n ω - μ₀) := by
      refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ Filter.Eventually.of_forall fun ω ↦ ?_⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
      have hsum_eq : ∑ k ∈ Finset.range n, Y k ω = ∑ k : Fin n, Y k.1 ω :=
        (Fin.sum_univ_eq_sum_range (fun k ↦ Y k ω) n).symm
      simp only [Ybar, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul, hsum_eq]
      let s := √(n : ℝ)
      have hs2 : s * s = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      have hs_ne : s ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
      calc
        s⁻¹ * (∑ k : Fin n, Y k.1 ω - (n : ℝ) * μ₀)
            = s⁻¹ * (∑ k : Fin n, Y k.1 ω - (s * s) * μ₀) := by rw [hs2]
        _ = s * ((s * s)⁻¹ * ∑ k : Fin n, Y k.1 ω - μ₀) := by field_simp [hs_ne]
        _ = s * ((n : ℝ)⁻¹ * ∑ k : Fin n, Y k.1 ω - μ₀) := by rw [hs2]
    exact hclt_base.congr'
      (fun n ↦ (measurable_const_smul (√(n : ℝ))).comp_aemeasurable ((hYbar_meas n).sub_const _))
      hev Filter.EventuallyEq.rfl
  have hr_top : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_fderiv :
      HasFDerivAt (Real.invOnSet g Ω) (g'⁻¹ • ContinuousLinearMap.id ℝ ℝ) μ₀ := by
    convert (hasDerivAt_invOnSet_kolmogorovExpectation hg hint hθ_int hderiv hg').hasFDerivAt
      using 1
    ext; simp [mul_comm]
  have hinvOnSet_meas : Measurable (Real.invOnSet g Ω) := by
    classical
    let c : ℝ := Classical.choice (inferInstance : Nonempty ℝ)
    have h_eq : Real.invOnSet g Ω = (g '' Ω).piecewise (Real.invOnSet g Ω) (fun _ ↦ c) := by
      ext y
      by_cases hy : y ∈ g '' Ω
      · simp [Set.piecewise, hy]
      · simp only [Set.piecewise, hy, ↓reduceIte, Real.invOnSet_def, Function.invFunOn]
        exact dite_eq_right hy
    rw [h_eq]
    exact (Real.continuousOn_invOnSet hg.ordConnected.convex hg.continuousOn
      hg.strictMonoOrAnti).measurable_piecewise continuousOn_const
      hg.ordConnected_image.measurableSet
  have hdelta :
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ √(n : ℝ) • (Real.invOnSet g Ω (Ybar n ω) - Real.invOnSet g Ω μ₀))
        atTop (fun z : ℝ ↦ (g'⁻¹ • ContinuousLinearMap.id ℝ ℝ) z)
        (fun _ ↦ P) (gaussianReal 0 v₀) :=
    tendstoInDistribution_smul_sub_of_measurable_of_hasFDerivAt
      hclt_mean hr_top hYbar_meas hinvOnSet_meas hinv_fderiv
  have htarget_law :
      HasLaw (fun z : ℝ ↦ (g'⁻¹ • ContinuousLinearMap.id ℝ ℝ) z)
        (gaussianReal 0 ⟨Var[Y 0; P] / g' ^ 2,
          div_nonneg (variance_nonneg _ _) (sq_nonneg _)⟩)
        (gaussianReal 0 v₀) := by
    rw [show (fun z : ℝ ↦ (g'⁻¹ • ContinuousLinearMap.id ℝ ℝ) z) = fun z ↦ g'⁻¹ * z from
      funext fun z ↦ by simp]
    refine ⟨(measurable_const_mul g'⁻¹).aemeasurable, ?_⟩
    rw [gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := v₀) g'⁻¹]
    congr 1
    · simp
    · apply NNReal.coe_injective
      simp [v₀, Real.coe_toNNReal _ (variance_nonneg _ _), div_eq_inv_mul, mul_comm, inv_pow]
      rfl
  have hdelta_W :
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ √(n : ℝ) • (Real.invOnSet g Ω (Ybar n ω) - Real.invOnSet g Ω μ₀))
        atTop W (fun _ ↦ P) P' :=
    tendstoInDistribution_congr_target_law hdelta hW.aemeasurable
      (htarget_law.map_eq.trans hW.map_eq.symm)
  have hev_final : ∀ᶠ n : ℕ in atTop,
      (fun ω ↦ √(n : ℝ) • (Real.invOnSet g Ω (Ybar n ω) - Real.invOnSet g Ω μ₀)) =ᵐ[P]
        fun ω ↦ √(n : ℝ) *
          (regularMean Ω g n (fun k : Fin n ↦ X k.1 ω) - kolmogorovExpectation Ω g P (X 0)) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ Filter.Eventually.of_forall fun ω ↦ ?_⟩
    simp only [smul_eq_mul, regularMean_def, ite_eq_left hn, Ybar, kolmogorovExpectation_def, μ₀, Y]
  exact hdelta_W.congr'
    (fun n ↦ by
      simp only [regularMean_def]
      split_ifs with hn1
      · exact ((hinvOnSet_meas.comp_aemeasurable (hYbar_meas n)).sub_const _).const_mul _
      · exact aemeasurable_const) hev_final Filter.EventuallyEq.rfl

/-- Domain-only formulation of the Universal Central Limit Theorem: drops global Borel
measurability of `g` outside `Ω` and derives `∫ ω, g (X 0 ω) ∂P ∈ g '' Ω` automatically
whenever `X k ω ∈ Ω` almost surely for all `k` (with `AEMeasurable (X k) P` carried by
`hident`). -/
theorem tendstoInDistribution_universalCLT_of_mem_ae {α β : Type*}
    [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    [MeasurableSpace β] {P' : Measure β} [IsProbabilityMeasure P']
    {Ω : Set ℝ} {g : ℝ → ℝ} (hg : IsRegularGenerator Ω g)
    {X : ℕ → α → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX_mem : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Ω)
    (hMemLp : MemLp (fun ω ↦ g (X 0 ω)) 2 P)
    (hθ_int : kolmogorovExpectation Ω g P (X 0) ∈ interior Ω)
    {g' : ℝ} (hderiv : HasDerivAt g g' (kolmogorovExpectation Ω g P (X 0))) (hg' : g' ≠ 0)
    {W : β → ℝ}
    (hW : HasLaw W
      (gaussianReal 0 ⟨Var[fun ω ↦ g (X 0 ω); P] / g' ^ 2,
        div_nonneg (variance_nonneg _ _) (sq_nonneg _)⟩) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) *
        (regularMean Ω g n (fun k : Fin n ↦ X k.1 ω) - kolmogorovExpectation Ω g P (X 0)))
      atTop W (fun _ ↦ P) P' := by
  classical
  have hint : (∫ ω, g (X 0 ω) ∂P) ∈ g '' Ω := by
    simpa only [probReal_univ, inv_one, one_mul] using
      MeasureTheory.integral_div_measure_mem_image hg.ordConnected.convex
        hg.continuousOn (hX_mem 0) (hMemLp.integrable one_le_two)
  let g₀ : ℝ → ℝ := Ω.indicator g
  have hg₀_eqOn : Set.EqOn g₀ g Ω := fun x hx ↦ Set.indicator_of_mem hx g
  have hg₀_gen : IsRegularGenerator Ω g₀ := by
    refine IsRegularGenerator.mk' hg.ordConnected hg.nonempty
      (hg.continuousOn.congr hg₀_eqOn) ?_
    rcases hg.strictMonoOrAnti with hmono | hanti
    · refine Or.inl fun a ha b hb hab ↦ ?_
      simpa [hg₀_eqOn ha, hg₀_eqOn hb] using hmono ha hb hab
    · refine Or.inr fun a ha b hb hab ↦ ?_
      simpa [hg₀_eqOn ha, hg₀_eqOn hb] using hanti ha hb hab
  have hg₀_meas : Measurable g₀ := by
    rw [show g₀ = Ω.piecewise g 0 from Set.piecewise_eq_indicator.symm]
    exact hg.continuousOn.measurable_piecewise continuousOn_const hg.ordConnected.measurableSet
  have hg₀_ae : (fun ω ↦ g₀ (X 0 ω)) =ᵐ[P] fun ω ↦ g (X 0 ω) := by
    filter_upwards [hX_mem 0] with ω hω
    exact Set.indicator_of_mem hω g
  have hint_eq : ∫ ω, g₀ (X 0 ω) ∂P = ∫ ω, g (X 0 ω) ∂P := integral_congr_ae hg₀_ae
  have hint₀ : (∫ ω, g₀ (X 0 ω) ∂P) ∈ g₀ '' Ω := by
    rw [hint_eq, hg₀_eqOn.image_eq]; exact hint
  have hke_eq : kolmogorovExpectation Ω g₀ P (X 0) = kolmogorovExpectation Ω g P (X 0) := by
    rw [kolmogorovExpectation_eq_iff hg₀_gen hint₀ (kolmogorovExpectation_mem hint),
      hg₀_eqOn (kolmogorovExpectation_mem hint), apply_kolmogorovExpectation hint, hint_eq]
  have hderiv₀ : HasDerivAt g₀ g' (kolmogorovExpectation Ω g₀ P (X 0)) := by
    rw [hke_eq]
    refine hderiv.congr_of_eventuallyEq ?_
    filter_upwards [mem_interior_iff_mem_nhds.mp hθ_int] with x hx
    exact Set.indicator_of_mem hx g
  have hvar_eq : Var[fun ω ↦ g₀ (X 0 ω); P] = Var[fun ω ↦ g (X 0 ω); P] :=
    variance_congr hg₀_ae
  have hclt₀ := tendstoInDistribution_universalCLT hg₀_gen hg₀_meas hindep hident
    (hMemLp.ae_eq hg₀_ae.symm) hint₀ (hke_eq ▸ hθ_int) hderiv₀ hg' (by simpa [hvar_eq] using hW)
  have h_ae (n : ℕ) :
      (fun ω ↦ √(n : ℝ) *
        (regularMean Ω g₀ n (fun k : Fin n ↦ X k.1 ω) - kolmogorovExpectation Ω g₀ P (X 0)))
      =ᵐ[P]
      (fun ω ↦ √(n : ℝ) *
        (regularMean Ω g n (fun k : Fin n ↦ X k.1 ω) - kolmogorovExpectation Ω g P (X 0))) := by
    filter_upwards [Filter.eventually_all.mpr fun k : Fin n ↦ hX_mem k.1] with ω hω
    rw [hke_eq]
    congr 2
    by_cases hn : 1 ≤ n
    · have hx : (fun k : Fin n ↦ X k.1 ω) ∈ tupleDomain Ω n := hω
      symm
      rw [regularMean_eq_iff hg hn hx (regularMean_mem hg₀_gen hn hx),
        ← hg₀_eqOn (regularMean_mem hg₀_gen hn hx), apply_regularMean hg₀_gen hn hx]
      simp [TauCeti.finiteMean_eq_inv_smul_sum, fun k : Fin n ↦ hg₀_eqOn (hω k)]
    · have hn0 : n = 0 := Nat.eq_zero_of_not_pos (by omega)
      subst hn0; simp
  exact hclt₀.congr' (fun n ↦ (hclt₀.forall_aemeasurable n).congr (h_ae n))
    (Filter.Eventually.of_forall h_ae) Filter.EventuallyEq.rfl

/-- Non-degenerate joint-hypothesis witness for `tendstoInDistribution_universalCLT`: i.i.d.
`LogNormal(0, 1)` variables `X k ω = exp (ω k)` on `ℕ → ℝ` with `Ω = (0, ∞)`, `g = Real.log`,
`g' = 1`, `W = id`, and `P' = gaussianReal 0 1`. -/
theorem exists_universalCLT_logNormal_witness :
    ∃ (P : ProbabilityMeasure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ),
      IsRegularGenerator (Set.Ioi (0 : ℝ)) Real.log ∧
      iIndepFun X (P : Measure (ℕ → ℝ)) ∧
      (∀ i, IdentDistrib (X i) (X 0) (P : Measure (ℕ → ℝ)) (P : Measure (ℕ → ℝ))) ∧
      (∀ k ω, 0 < X k ω) ∧
      HasLaw (fun ω ↦ Real.log (X 0 ω)) (gaussianReal 0 1) (P : Measure (ℕ → ℝ)) ∧
      MemLp (fun ω ↦ Real.log (X 0 ω)) 2 (P : Measure (ℕ → ℝ)) ∧
      (∫ ω, Real.log (X 0 ω) ∂(P : Measure (ℕ → ℝ))) ∈ Real.log '' Set.Ioi (0 : ℝ) ∧
      kolmogorovExpectation (Set.Ioi (0 : ℝ)) Real.log (P : Measure (ℕ → ℝ)) (X 0) = 1 ∧
      kolmogorovExpectation (Set.Ioi (0 : ℝ)) Real.log (P : Measure (ℕ → ℝ)) (X 0) ∈
        interior (Set.Ioi (0 : ℝ)) ∧
      HasDerivAt Real.log (1 : ℝ)
        (kolmogorovExpectation (Set.Ioi (0 : ℝ)) Real.log (P : Measure (ℕ → ℝ)) (X 0)) ∧
      Var[fun ω ↦ Real.log (X 0 ω); (P : Measure (ℕ → ℝ))] = 1 ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ √(n : ℝ) *
          (regularMean (Set.Ioi (0 : ℝ)) Real.log n (fun k : Fin n ↦ X k.1 ω) - 1))
        atTop (id : ℝ → ℝ) (fun _ ↦ (P : Measure (ℕ → ℝ))) (gaussianReal 0 1) := by
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  let P : ProbabilityMeasure (ℕ → ℝ) := ⟨P₀, inferInstance⟩
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ Real.exp (ω k)
  have hP_coe : (P : Measure (ℕ → ℝ)) = P₀ := rfl
  have hindep : iIndepFun X (P : Measure (ℕ → ℝ)) := by
    rw [hP_coe]; dsimp only [X, P₀]
    exact ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ gaussianReal 0 1)
      (X := fun _ : ℕ ↦ Real.exp) (fun _ ↦ Real.measurable_exp)
  have hlaw_coord (i : ℕ) :
      HasLaw (fun ω : ℕ → ℝ ↦ ω i) (gaussianReal 0 1) (P : Measure (ℕ → ℝ)) := by
    rw [hP_coe]; dsimp only [P₀]
    exact ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hident : ∀ i, IdentDistrib (X i) (X 0) (P : Measure (ℕ → ℝ)) (P : Measure (ℕ → ℝ)) :=
    fun i ↦ ((hlaw_coord i).identDistrib (hlaw_coord 0)).comp Real.measurable_exp
  have hlogX0 : (fun ω : ℕ → ℝ ↦ Real.log (X 0 ω)) = fun ω ↦ ω 0 := by
    ext ω; exact Real.log_exp (ω 0)
  have hlaw_log : HasLaw (fun ω ↦ Real.log (X 0 ω)) (gaussianReal 0 1) (P : Measure (ℕ → ℝ)) :=
    hlogX0 ▸ hlaw_coord 0
  have hMemLp : MemLp (fun ω ↦ Real.log (X 0 ω)) 2 (P : Measure (ℕ → ℝ)) :=
    hlaw_log.memLp (memLp_id_gaussianReal 2)
  have hint_eq : ∫ ω, Real.log (X 0 ω) ∂(P : Measure (ℕ → ℝ)) = 0 := by
    rw [hlogX0]
    have himap : ∫ x : ℝ, x ∂((P : Measure (ℕ → ℝ)).map (fun ω : ℕ → ℝ ↦ ω 0)) =
        ∫ ω : ℕ → ℝ, ω 0 ∂(P : Measure (ℕ → ℝ)) := by
      simpa using integral_map (φ := fun ω : ℕ → ℝ ↦ ω 0) (f := id)
        (measurable_pi_apply 0).aemeasurable aestronglyMeasurable_id
    rw [← himap, (hlaw_coord 0).map_eq, integral_id_gaussianReal]
  have hint : (∫ ω, Real.log (X 0 ω) ∂(P : Measure (ℕ → ℝ))) ∈ Real.log '' Set.Ioi (0 : ℝ) :=
    ⟨1, zero_lt_one, by rw [hint_eq, Real.log_one]⟩
  have hke : kolmogorovExpectation (Set.Ioi (0 : ℝ)) Real.log (P : Measure (ℕ → ℝ)) (X 0) = 1 :=
    by rw [kolmogorovExpectation_log_eq, hint_eq, Real.exp_zero]
  have hθ_int : kolmogorovExpectation (Set.Ioi (0 : ℝ)) Real.log (P : Measure (ℕ → ℝ)) (X 0) ∈
      interior (Set.Ioi (0 : ℝ)) := by rw [hke, interior_Ioi]; exact zero_lt_one
  have hderiv : HasDerivAt Real.log (1 : ℝ)
      (kolmogorovExpectation (Set.Ioi (0 : ℝ)) Real.log (P : Measure (ℕ → ℝ)) (X 0)) := by
    rw [hke]; simpa using Real.hasDerivAt_log one_ne_zero
  have hvar : Var[fun ω ↦ Real.log (X 0 ω); (P : Measure (ℕ → ℝ))] = 1 := by
    rw [hlogX0]
    calc
      Var[fun ω : ℕ → ℝ ↦ ω 0; (P : Measure (ℕ → ℝ))] =
          Var[id; (P : Measure (ℕ → ℝ)).map (fun ω : ℕ → ℝ ↦ ω 0)] :=
        (variance_map aemeasurable_id (measurable_pi_apply 0).aemeasurable).symm
      _ = Var[id; gaussianReal 0 1] := by rw [(hlaw_coord 0).map_eq]
      _ = 1 := by simp [variance_id_gaussianReal]
  have hW : HasLaw (id : ℝ → ℝ)
      (gaussianReal 0 ⟨Var[fun ω ↦ Real.log (X 0 ω); (P : Measure (ℕ → ℝ))] / (1 : ℝ) ^ 2,
        div_nonneg (variance_nonneg _ _) (sq_nonneg _)⟩) (gaussianReal 0 1) := by
    rw [show (⟨Var[fun ω ↦ Real.log (X 0 ω); (P : Measure (ℕ → ℝ))] / (1 : ℝ) ^ 2,
      div_nonneg (variance_nonneg _ _) (sq_nonneg _)⟩ : ℝ≥0) = 1 from
      NNReal.coe_injective (by simp [hvar]; rfl)]
    exact HasLaw.id
  have hclt := tendstoInDistribution_universalCLT isRegularGenerator_log Real.measurable_log
    hindep hident hMemLp hint hθ_int hderiv one_ne_zero hW
  exact ⟨P, X, isRegularGenerator_log, hindep, hident, fun k ω ↦ Real.exp_pos (ω k),
    hlaw_log, hMemLp, hint, hke, hθ_int, hderiv, hvar, by simpa [hke] using hclt⟩

end Papers.arxiv_2601_09659
