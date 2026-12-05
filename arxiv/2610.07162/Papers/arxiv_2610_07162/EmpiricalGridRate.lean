module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. Schneider, Lukas Looser, Antoine
   Garin, Shuhan Liu, Daniel Kuhn, "Adversarial Training for Deep Hedging in Nonstationary
   Markets", arXiv:2610.07162 (v1), https://arxiv.org/abs/2610.07162v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.EmpiricalWassersteinConcentration
public import PaperLib.MeasureTheory.OptimalTransport.EmpiricalWassersteinRate
public import Papers.arxiv_2610_07162.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Measurable

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Effective Sample Size and Empirical Wasserstein Grid Rates on Trajectory Spaces

This module establishes the effective sample size calculus, Giry measurability of weighted
empirical Wasserstein functionals, and unconditional i.i.d. empirical $p$-Wasserstein convergence
rates on bounded subsets of `WeightedTrajectory κ lam p` for `arXiv:2610.07162v1` under standard
Lean axioms:

1. **Effective sample size calculus (`effSampleSize`)**: simplex nonemptiness, quadratic weight
   bounds $N^{-1} \le \sum_n w_n^2 \le 1$, effective sample size bounds $1 \le N_{\mathrm{eff}}(w)
   \le N$, permutation invariance, and evaluation $N_{\mathrm{eff}}(w) = N$ at uniform weights.
2. **Bounded trajectory support and Giry measurability**: closure concentration for `IsProbOn`,
   weak continuity and Giry measurability of `x ↦ finiteProbMeasure x w`, diameter bounds for
   empirical $p$-Wasserstein distances, and product-measure integrability.
3. **Cartesian grid quantization rate**: explicit rate exponent
   $\nu = p / (2(p + d(T+1) + 1)) \in (0, 1/2)$ and explicit constant `iidRateConst` depending
   only on $d(T+1)$, $p$, and $\mathrm{diam}_{\kappa,\lambda}(\Xi)$ bounding
   $\mathbb{E}[W_p(\bar P_k, P)^p] \le C k^{-\nu}$ via measurable Cartesian cell quantization.

## Main declarations

* `Papers.arxiv_2610_07162.nonempty_of_isWeightVec`,
  `Papers.arxiv_2610_07162.sum_sq_pos_of_isWeightVec`,
  `Papers.arxiv_2610_07162.one_le_effSampleSize`,
  `Papers.arxiv_2610_07162.effSampleSize_le_natCast`,
  `Papers.arxiv_2610_07162.effSampleSize_comp_equiv`,
  `Papers.arxiv_2610_07162.effSampleSize_uniform`
* `Papers.arxiv_2610_07162.measurable_wassersteinEDist_finiteProbMeasure`,
  `Papers.arxiv_2610_07162.measurable_wassersteinEDist_finiteProbMeasure_toReal_rpow`,
  `Papers.arxiv_2610_07162.wassersteinEDist_finiteProbMeasure_toReal_le_diam`
* `Papers.arxiv_2610_07162.empiricalRateExp`,
  `Papers.arxiv_2610_07162.iidRateConst`,
  `Papers.arxiv_2610_07162.integral_wassersteinEDist_uniformProbMeasure_rpow_le`

## Source correspondence

* `arxiv-main-v1.tex` (`arXiv:2610.07162v1`):
  - Equation `\label{eq:Neff_app}`: `nonempty_of_isWeightVec`, `sum_sq_pos_of_isWeightVec`,
    `one_le_effSampleSize`, `effSampleSize_le_natCast`, `effSampleSize_comp_equiv`,
    `effSampleSize_uniform`.
  - Stationary i.i.d. rate step in `\label{lem:expectation-bound}`: `empiricalRateExp`,
    `iidRateConst`, `integral_wassersteinEDist_uniformProbMeasure_rpow_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_07162

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Effective Sample Size API -/

section EffSampleSize

/-- Any simplex weight vector `w : Fin N → ℝ` witnesses `Nonempty (Fin N)`. -/
theorem nonempty_of_isWeightVec {N : ℕ} {w : Fin N → ℝ} (hw : IsWeightVec w) :
    Nonempty (Fin N) :=
  hw.nonempty

/-- Any simplex weight vector `w : Fin N → ℝ` forces `1 ≤ N`. -/
theorem one_le_of_isWeightVec {N : ℕ} {w : Fin N → ℝ} (hw : IsWeightVec w) : 1 ≤ N :=
  Nat.succ_le_of_lt hw.nonempty.some.pos

/-- Lower bound `(N : ℝ)⁻¹ ≤ ∑ n, w n ^ 2` for any simplex weight vector `w : Fin N → ℝ`. -/
theorem inv_natCast_le_sum_sq_of_isWeightVec {N : ℕ} {w : Fin N → ℝ} (hw : IsWeightVec w) :
    (N : ℝ)⁻¹ ≤ ∑ n : Fin N, w n ^ 2 := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (one_le_of_isWeightVec hw)).ne'
  have hnn : 0 ≤ ∑ n : Fin N, (w n - (N : ℝ)⁻¹) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ n : Fin N, (w n - (N : ℝ)⁻¹) ^ 2 = (∑ n : Fin N, w n ^ 2) - (N : ℝ)⁻¹ := by
    have hpt : ∀ n : Fin N, (w n - (N : ℝ)⁻¹) ^ 2 =
        w n ^ 2 - 2 * (N : ℝ)⁻¹ * w n + ((N : ℝ)⁻¹) ^ 2 := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hw.sum_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_ne]; ring
  linarith

/-- Quadratic weight bounds `0 < ∑ n, w n ^ 2`, `(N : ℝ)⁻¹ ≤ ∑ n, w n ^ 2`, and
`∑ n, w n ^ 2 ≤ 1` for any simplex weight vector `w : Fin N → ℝ`. -/
theorem sum_sq_pos_of_isWeightVec {N : ℕ} {w : Fin N → ℝ} (hw : IsWeightVec w) :
    0 < ∑ n : Fin N, w n ^ 2 ∧ (N : ℝ)⁻¹ ≤ ∑ n : Fin N, w n ^ 2 ∧ ∑ n : Fin N, w n ^ 2 ≤ 1 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (one_le_of_isWeightVec hw)
  have hlow := inv_natCast_le_sum_sq_of_isWeightVec hw
  refine ⟨(inv_pos.mpr hN_pos).trans_le hlow, hlow, ?_⟩
  refine (Finset.sum_le_sum fun n _ ↦ ?_).trans_eq hw.sum_eq_one
  rw [sq]
  exact (mul_le_mul_of_nonneg_left (hw.le_one n) (hw.nonneg n)).trans_eq (mul_one _)

/-- Strict positivity `0 < effSampleSize w` for any simplex weight vector `w : Fin N → ℝ`. -/
theorem effSampleSize_pos {N : ℕ} {w : Fin N → ℝ} (hw : IsWeightVec w) :
    0 < effSampleSize w :=
  inv_pos.mpr (sum_sq_pos_of_isWeightVec hw).1

/-- Lower bound `1 ≤ effSampleSize w` for any simplex weight vector `w : Fin N → ℝ`. -/
theorem one_le_effSampleSize {N : ℕ} {w : Fin N → ℝ} (hw : IsWeightVec w) :
    1 ≤ effSampleSize w := by
  obtain ⟨hpos, -, hup⟩ := sum_sq_pos_of_isWeightVec hw
  exact effSampleSize_def w ▸ (one_le_inv₀ hpos).mpr hup

/-- Upper bound `effSampleSize w ≤ N` for any simplex weight vector `w : Fin N → ℝ`. -/
theorem effSampleSize_le_natCast {N : ℕ} {w : Fin N → ℝ} (hw : IsWeightVec w) :
    effSampleSize w ≤ N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (one_le_of_isWeightVec hw)
  rw [effSampleSize_def]
  exact (inv_anti₀ (inv_pos.mpr hN_pos) (inv_natCast_le_sum_sq_of_isWeightVec hw)).trans_eq
    (inv_inv (N : ℝ))

/-- Effective sample size is invariant under coordinate permutations `e : Fin N ≃ Fin N`. -/
@[simp]
theorem effSampleSize_comp_equiv {N : ℕ} (w : Fin N → ℝ) (e : Fin N ≃ Fin N) :
    effSampleSize (w ∘ e) = effSampleSize w := by
  rw [effSampleSize_def, effSampleSize_def]
  exact congrArg Inv.inv (e.sum_comp fun n ↦ w n ^ 2)

/-- Uniform weights `w_n = 1 / N` achieve maximal effective sample size `effSampleSize w = N`. -/
@[simp]
theorem effSampleSize_uniform (N : ℕ) [NeZero N] :
    effSampleSize (fun _ : Fin N ↦ (N : ℝ)⁻¹) = N := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [effSampleSize_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN_ne]

end EffSampleSize

/-! ### 2. Bounded Support Closure, Giry Measurability, and Diameter Bounds -/

section MeasurabilityAndSupport

/-- Any carrier `Ξ` admitting a probability measure `IsProbOn Ξ P` is nonempty. -/
theorem nonempty_of_isProbOn {E : Type*} [MeasurableSpace E] {Ξ : Set E} {P : Measure E}
    (hP : IsProbOn Ξ P) : Ξ.Nonempty := by
  have : IsProbabilityMeasure P := hP.1
  by_contra h
  have h1 : P Ξᶜ = 1 := by rw [Set.not_nonempty_iff_eq_empty.mp h, compl_empty, measure_univ]
  exact one_ne_zero (h1.symm.trans hP.2)

/-- If `IsProbOn Ξ P`, the complement of `closure Ξ` has `P`-measure zero. -/
theorem measure_compl_closure_eq_zero {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {Ξ : Set E} {P : Measure E} (hP : IsProbOn Ξ P) : P (closure Ξ)ᶜ = 0 :=
  measure_mono_null (compl_subset_compl.mpr subset_closure) hP.2

/-- If `IsProbOn Ξ P`, `P`-almost every point belongs to `closure Ξ`. -/
theorem ae_mem_closure_of_isProbOn {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {Ξ : Set E} {P : Measure E} (hP : IsProbOn Ξ P) : ∀ᵐ y ∂P, y ∈ closure Ξ :=
  mem_ae_iff.mpr (measure_compl_closure_eq_zero hP)

/-- Bundled `ProbabilityMeasure` associated with `finiteProbMeasure x w` for a weight vector `w`. -/
def finiteProbabilityMeasure {ι E : Type*} [Fintype ι] [MeasurableSpace E]
    (x : ι → E) {w : ι → ℝ} (hw : IsWeightVec w) : ProbabilityMeasure E :=
  ⟨finiteProbMeasure x w, isProbabilityMeasure_finiteProbMeasure x hw⟩

@[simp]
theorem coe_finiteProbabilityMeasure {ι E : Type*} [Fintype ι] [MeasurableSpace E]
    (x : ι → E) {w : ι → ℝ} (hw : IsWeightVec w) :
    (finiteProbabilityMeasure x hw : Measure E) = finiteProbMeasure x w := rfl

/-- Weak continuity of `y ↦ finiteProbabilityMeasure (g · y) hw` along coordinatewise continuous
maps `g i : α → E` into a Borel metric space `E`. -/
theorem continuous_finiteProbabilityMeasure_comp {ι α E : Type*} [Fintype ι]
    [TopologicalSpace α] [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {g : ι → α → E} (hg : ∀ i, Continuous (g i)) {w : ι → ℝ} (hw : IsWeightVec w) :
    Continuous (fun a : α ↦ finiteProbabilityMeasure (fun i ↦ g i a) hw) := by
  refine ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr fun f ↦ ?_
  have hint : ∀ a : α, ∫ z, f z ∂(finiteProbabilityMeasure (fun i ↦ g i a) hw : Measure E) =
      ∑ i : ι, w i * f (g i a) := fun a ↦ by
    simpa only [coe_finiteProbabilityMeasure, smul_eq_mul] using
      integral_finiteProbMeasure (fun i ↦ g i a) hw.nonneg f
  simp_rw [hint]
  exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (f.continuous.comp (hg i))

/-- Giry measurability of `a ↦ TauCeti.wassersteinEDist q (finiteProbMeasure (g · a) w) P` on any
topological domain with measurable open sets into a Polish Borel metric space `E`. -/
theorem measurable_wassersteinEDist_finiteProbMeasure_comp {ι α E : Type*} [Fintype ι]
    [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [MetricSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {g : ι → α → E} (hg : ∀ i, Continuous (g i)) {w : ι → ℝ} (hw : IsWeightVec w)
    (q : ℝ≥0∞) (P : Measure E) [IsProbabilityMeasure P] :
    Measurable fun a : α ↦
      TauCeti.wassersteinEDist q (finiteProbMeasure (fun i ↦ g i a) w) P := by
  have hm : Measurable (fun a : α ↦ finiteProbabilityMeasure (fun i ↦ g i a) hw) :=
    (continuous_finiteProbabilityMeasure_comp hg hw).measurable_probabilityMeasure
  exact (TauCeti.measurable_wassersteinEDist q).comp
    (hm.prodMk (measurable_const (a := (⟨P, inferInstance⟩ : ProbabilityMeasure E))))

/-- Giry measurability of `x ↦ TauCeti.wassersteinEDist q (finiteProbMeasure x w) P` on `ι → E`. -/
theorem measurable_wassersteinEDist_finiteProbMeasure {ι E : Type*} [Fintype ι]
    [MetricSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {w : ι → ℝ} (hw : IsWeightVec w) (q : ℝ≥0∞) (P : Measure E) [IsProbabilityMeasure P] :
    Measurable fun x : ι → E ↦ TauCeti.wassersteinEDist q (finiteProbMeasure x w) P :=
  measurable_wassersteinEDist_finiteProbMeasure_comp (fun i ↦ continuous_apply i) hw q P

/-- Measurability of the powered real empirical Wasserstein distance
`x ↦ (TauCeti.wassersteinEDist (ENNReal.ofReal p) (finiteProbMeasure x w) P).toReal ^ p`. -/
theorem measurable_wassersteinEDist_finiteProbMeasure_toReal_rpow {ι E : Type*} [Fintype ι]
    [MetricSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {w : ι → ℝ} (hw : IsWeightVec w) (p : ℝ) (P : Measure E) [IsProbabilityMeasure P] :
    Measurable fun x : ι → E ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (finiteProbMeasure x w) P).toReal ^ p :=
  ((measurable_wassersteinEDist_finiteProbMeasure hw (ENNReal.ofReal p) P).ennreal_toReal).pow_const
    p

/-- Diameter upper bound `W_q(finiteProbMeasure x w, P) ≤ ENNReal.ofReal (Metric.diam Ξ)` whenever
`IsProbOn Ξ P`, `Ξ` is bounded, and all atoms `x i` lie in `closure Ξ`. -/
theorem wassersteinEDist_finiteProbMeasure_le_diam {ι E : Type*} [Fintype ι]
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Ξ : Set E} (hΞ : Bornology.IsBounded Ξ) {P : Measure E} (hP : IsProbOn Ξ P)
    (q : ℝ≥0∞) {x : ι → E} (hx : ∀ i, x i ∈ closure Ξ) {w : ι → ℝ} (hw : IsWeightVec w) :
    TauCeti.wassersteinEDist q (finiteProbMeasure x w) P ≤ ENNReal.ofReal (Metric.diam Ξ) := by
  have : IsProbabilityMeasure P := hP.1
  have : IsProbabilityMeasure (finiteProbMeasure x w) := isProbabilityMeasure_finiteProbMeasure x hw
  have hπ := TauCeti.isCoupling_prod (finiteProbMeasure x w) P
  have : IsProbabilityMeasure ((finiteProbMeasure x w).prod P) := hπ.isProbabilityMeasure
  refine (TauCeti.wassersteinEDist_le hπ q).trans ?_
  have hae_fst : ∀ᵐ z : E × E ∂(finiteProbMeasure x w).prod P, z.1 ∈ closure Ξ := by
    have hnull : (finiteProbMeasure x w) (closure Ξ)ᶜ = 0 := by
      rw [finiteProbMeasure_apply x w isClosed_closure.measurableSet.compl]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [hx i]
    exact hπ.measurePreserving_fst.quasiMeasurePreserving.ae (mem_ae_iff.mpr hnull)
  have hae_snd : ∀ᵐ z : E × E ∂(finiteProbMeasure x w).prod P, z.2 ∈ closure Ξ :=
    hπ.measurePreserving_snd.quasiMeasurePreserving.ae (ae_mem_closure_of_isProbOn hP)
  have hae_le : ∀ᵐ z : E × E ∂(finiteProbMeasure x w).prod P,
      ‖edist z.1 z.2‖ₑ ≤ ENNReal.ofReal (Metric.diam Ξ) := by
    filter_upwards [hae_fst, hae_snd] with z hz1 hz2
    rw [eNorm_eq_self, edist_dist]
    exact ENNReal.ofReal_le_ofReal
      ((Metric.dist_le_diam_of_mem hΞ.closure hz1 hz2).trans_eq (Metric.diam_closure Ξ))
  exact (eLpNorm_le_of_ae_eNorm_bound measurable_edist.aestronglyMeasurable hae_le).trans_eq
    (by simp)

/-- Real-valued diameter bound `(W_q(finiteProbMeasure x w, P)).toReal ≤ Metric.diam Ξ`. -/
theorem wassersteinEDist_finiteProbMeasure_toReal_le_diam {ι E : Type*} [Fintype ι]
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Ξ : Set E} (hΞ : Bornology.IsBounded Ξ) {P : Measure E} (hP : IsProbOn Ξ P)
    (q : ℝ≥0∞) {x : ι → E} (hx : ∀ i, x i ∈ closure Ξ) {w : ι → ℝ} (hw : IsWeightVec w) :
    (TauCeti.wassersteinEDist q (finiteProbMeasure x w) P).toReal ≤ Metric.diam Ξ :=
  ENNReal.toReal_le_of_le_ofReal Metric.diam_nonneg
    (wassersteinEDist_finiteProbMeasure_le_diam hΞ hP q hx hw)

/-- Almost-everywhere membership of product coordinates in `closure Ξ` under `Measure.pi`. -/
theorem ae_forall_mem_closure_pi {ι E : Type*} [Fintype ι] [TopologicalSpace E] [MeasurableSpace E]
    {Ξ : Set E} {P : Measure E} (hP : IsProbOn Ξ P) :
    ∀ᵐ x : ι → E ∂(Measure.pi fun _ : ι ↦ P), ∀ i : ι, x i ∈ closure Ξ := by
  have : IsProbabilityMeasure P := hP.1
  exact eventually_all.mpr fun i ↦
    (measurePreserving_eval (fun _ : ι ↦ P) i).quasiMeasurePreserving.ae
      (ae_mem_closure_of_isProbOn hP)

/-- Product-measure integrability of `x ↦ (W_p(finiteProbMeasure x w, P)).toReal ^ p` when `P` is
supported on a bounded set `Ξ` and `0 ≤ p`. -/
theorem integrable_wassersteinEDist_finiteProbMeasure_toReal_rpow {ι E : Type*} [Fintype ι]
    [MetricSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {Ξ : Set E} (hΞ : Bornology.IsBounded Ξ) {P : Measure E} (hP : IsProbOn Ξ P)
    {w : ι → ℝ} (hw : IsWeightVec w) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun x : ι → E ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (finiteProbMeasure x w) P).toReal ^ p)
      (Measure.pi fun _ : ι ↦ P) := by
  have : IsProbabilityMeasure P := hP.1
  refine (integrable_const (Metric.diam Ξ ^ p)).mono'
    (measurable_wassersteinEDist_finiteProbMeasure_toReal_rpow hw p P).aestronglyMeasurable ?_
  filter_upwards [ae_forall_mem_closure_pi hP] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg p)]
  exact Real.rpow_le_rpow ENNReal.toReal_nonneg
    (wassersteinEDist_finiteProbMeasure_toReal_le_diam hΞ hP _ hx hw) hp

end MeasurabilityAndSupport

/-! ### 3. Unconditional i.i.d. Empirical $W_p^p$ Rate via Cartesian Grid Quantization -/

section GridRate

/-- Empirical Wasserstein rate exponent $\nu = p / (2(p + \mathrm{dim} + 1)) \in (0, 1/2)$ on an
ambient trajectory space of dimension $\mathrm{dim} = d(T+1)$. -/
def empiricalRateExp (dim : ℕ) (p : ℝ) : ℝ :=
  p / (2 * (p + (dim : ℝ) + 1))

theorem empiricalRateExp_def (dim : ℕ) (p : ℝ) :
    empiricalRateExp dim p = p / (2 * (p + (dim : ℝ) + 1)) := rfl

/-- Strict positivity `0 < empiricalRateExp dim p` for `0 < p`. -/
theorem empiricalRateExp_pos (dim : ℕ) {p : ℝ} (hp : 0 < p) :
    0 < empiricalRateExp dim p := by rw [empiricalRateExp_def]; positivity

/-- Strict upper bound `empiricalRateExp dim p < 1 / 2` for `0 < p`. -/
theorem empiricalRateExp_lt_half (dim : ℕ) {p : ℝ} (hp : 0 < p) :
    empiricalRateExp dim p < 1 / 2 := by
  rw [empiricalRateExp_def, div_lt_div_iff₀ (by positivity) two_pos]
  linarith [Nat.cast_nonneg (α := ℝ) dim]

/-- Membership `empiricalRateExp dim p ∈ Set.Ioo 0 (1 / 2)` for `0 < p`. -/
theorem empiricalRateExp_mem_Ioo (dim : ℕ) {p : ℝ} (hp : 0 < p) :
    empiricalRateExp dim p ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
  ⟨empiricalRateExp_pos dim hp, empiricalRateExp_lt_half dim hp⟩

/-- Explicit i.i.d. empirical $W_p^p$ convergence constant depending only on ambient dimension
$\mathrm{dim} = d(T+1)$, exponent $p$, and diameter $\mathrm{diam}_{\kappa,\lambda}(\Xi)$. -/
def iidRateConst (dim : ℕ) (p diam : ℝ) : ℝ :=
  3 ^ p * (2 * ((dim : ℝ) + 1) * (2 * max diam 1) ^ p + max diam 1 ^ p * 2 ^ dim)

theorem iidRateConst_def (dim : ℕ) (p diam : ℝ) :
    iidRateConst dim p diam =
      3 ^ p * (2 * ((dim : ℝ) + 1) * (2 * max diam 1) ^ p + max diam 1 ^ p * 2 ^ dim) := rfl

/-- Unconditional strict positivity `0 < iidRateConst dim p diam`. -/
theorem iidRateConst_pos (dim : ℕ) (p diam : ℝ) : 0 < iidRateConst dim p diam := by
  rw [iidRateConst_def]
  have : 0 < max diam 1 := lt_of_lt_of_le zero_lt_one (le_max_right diam 1)
  positivity

private def gridNode (Δ : ℝ) (m k : ℕ) : ℝ := -Δ + 2 * Δ * (k : ℝ) / (m : ℝ)

private def coordBinNat (Δ : ℝ) (m : ℕ) (u : ℝ) : ℕ :=
  min ⌊(u + Δ) * (m : ℝ) / (2 * Δ)⌋₊ (m - 1)

private def gridInterval (Δ : ℝ) (m : ℕ) (j : Fin m) : Set ℝ :=
  {u | coordBinNat Δ m u = j.val}

private lemma measurableSet_gridInterval (Δ : ℝ) (m : ℕ) (j : Fin m) :
    MeasurableSet (gridInterval Δ m j) := by
  have hg : Measurable (coordBinNat Δ m) :=
    (measurable_of_countable fun n : ℕ ↦ min n (m - 1)).comp
      (Nat.measurable_floor.comp
        (((measurable_id.add_const Δ).mul_const (m : ℝ)).div_const (2 * Δ)))
  exact hg (measurableSet_singleton j.val)

private lemma pairwise_disjoint_gridInterval (Δ : ℝ) (m : ℕ) :
    Pairwise (Disjoint on gridInterval Δ m) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ hu1 hu2 ↦ hne (Fin.ext (hu1.symm.trans hu2))

private lemma iUnion_gridInterval (Δ : ℝ) (m : ℕ) [NeZero m] :
    (⋃ j : Fin m, gridInterval Δ m j) = Set.univ := by
  ext u; simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨⟨coordBinNat Δ m u,
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (NeZero.pos m) zero_lt_one)⟩, rfl⟩

private lemma gridInterval_subset_Icc {Δ : ℝ} (hΔ : 0 < Δ) (m : ℕ) [NeZero m] (j : Fin m)
    {u : ℝ} (hu : u ∈ gridInterval Δ m j) (hbdd : u ∈ Set.Icc (-Δ) Δ) :
    u ∈ Set.Icc (gridNode Δ m j.val) (gridNode Δ m (j.val + 1)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  let t : ℝ := (u + Δ) * (m : ℝ) / (2 * Δ)
  have ht0 : 0 ≤ t := div_nonneg (mul_nonneg (by linarith [hbdd.1]) hm_pos.le) (by positivity)
  have htm : t ≤ m := (div_le_iff₀ (by positivity)).mpr (by nlinarith [hbdd.2, hm_pos])
  have hj_eq : j.val = min ⌊t⌋₊ (m - 1) := hu.symm
  have hlow_t : (j.val : ℝ) ≤ t :=
    (Nat.cast_le.mpr (hj_eq ▸ Nat.min_le_left _ _)).trans (Nat.floor_le ht0)
  have hhigh_t : t ≤ (j.val : ℝ) + 1 := by
    rcases le_or_gt ⌊t⌋₊ (m - 1) with hle | hgt
    · rw [hj_eq, Nat.min_eq_left hle]; exact (Nat.lt_floor_add_one t).le
    · rw [hj_eq, Nat.min_eq_right hgt.le]
      have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = m := by exact_mod_cast Nat.sub_add_cancel NeZero.one_le
      linarith
  unfold gridNode
  have h1 := (le_div_iff₀ (by positivity : 0 < 2 * Δ)).mp hlow_t
  have h2 := (div_le_iff₀ (by positivity : 0 < 2 * Δ)).mp hhigh_t
  refine ⟨by linarith [(div_le_iff₀ hm_pos).mpr (by linarith : 2 * Δ * (j.val : ℝ) ≤
    (u + Δ) * (m : ℝ))], ?_⟩
  have h3 : u + Δ ≤ 2 * Δ * ((j.val + 1 : ℕ) : ℝ) / (m : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]; exact (le_div_iff₀ hm_pos).mpr (by linarith)
  linarith

private def gridCell {d T : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ}
    (x₀ : WeightedTrajectory κ lam p) (Δ : ℝ) (m : ℕ)
    (α : (Fin d × Fin (T + 1)) → Fin m) : Set (WeightedTrajectory κ lam p) :=
  {y | ∀ q : Fin d × Fin (T + 1),
    lam q.1 * κ q.2 * (y.toRaw q.1 q.2 - x₀.toRaw q.1 q.2) ∈ gridInterval Δ m (α q)}

private lemma continuous_toRaw_coord {d T : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ}
    (i : Fin d) (t : Fin (T + 1)) :
    Continuous (fun y : WeightedTrajectory κ lam p ↦ y.toRaw i t) :=
  (continuous_apply t).comp ((continuous_apply i).comp
    (LinearMap.continuous_of_finiteDimensional
      (toRawLinearEquiv (κ := κ) (lam := lam) (p := p)).toLinearMap))

private lemma measurableSet_gridCell {d T : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ}
    (x₀ : WeightedTrajectory κ lam p) (Δ : ℝ) (m : ℕ)
    (α : (Fin d × Fin (T + 1)) → Fin m) : MeasurableSet (gridCell x₀ Δ m α) := by
  have heq : gridCell x₀ Δ m α = ⋂ q : Fin d × Fin (T + 1),
      (fun y : WeightedTrajectory κ lam p ↦
        lam q.1 * κ q.2 * (y.toRaw q.1 q.2 - x₀.toRaw q.1 q.2)) ⁻¹' gridInterval Δ m (α q) := by
    ext y; simp [gridCell]
  exact heq ▸ MeasurableSet.iInter fun q ↦
    (continuous_const.mul ((continuous_toRaw_coord q.1 q.2).sub continuous_const)).measurable
      (measurableSet_gridInterval Δ m (α q))

private lemma pairwise_disjoint_gridCell {d T : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ}
    (x₀ : WeightedTrajectory κ lam p) (Δ : ℝ) (m : ℕ) :
    Pairwise (Disjoint on gridCell x₀ Δ m) := fun _ _ hne ↦ by
  obtain ⟨q, hq⟩ := Function.ne_iff.mp hne
  exact Set.disjoint_left.mpr fun _ hy1 hy2 ↦
    Set.disjoint_left.mp (pairwise_disjoint_gridInterval Δ m hq) (hy1 q) (hy2 q)

private lemma iUnion_gridCell {d T : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ}
    (x₀ : WeightedTrajectory κ lam p) (Δ : ℝ) (m : ℕ) [NeZero m] :
    (⋃ α : (Fin d × Fin (T + 1)) → Fin m, gridCell x₀ Δ m α) = Set.univ := by
  ext y; simp only [mem_iUnion, mem_univ, iff_true]
  have hcov := fun q : Fin d × Fin (T + 1) ↦ mem_iUnion.mp ((iUnion_gridInterval Δ m) ▸
    mem_univ (lam q.1 * κ q.2 * (y.toRaw q.1 q.2 - x₀.toRaw q.1 q.2)))
  exact ⟨fun q ↦ (hcov q).choose, fun q ↦ (hcov q).choose_spec⟩

private lemma abs_scaled_coord_le_norm {d T : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ}
    (hp : 1 ≤ p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    (ΔX : WeightedTrajectory κ lam p) (i : Fin d) (t : Fin (T + 1)) :
    |lam i * κ t * ΔX.toRaw i t| ≤ ‖ΔX‖ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [norm_eq_pathNorm hp hκ hlam, pathNorm_def, abs_mul, abs_mul,
    abs_of_pos (hlam i), abs_of_pos (hκ t), mul_assoc]
  have hsup_nn : ∀ j : Fin d, 0 ≤ compSupNorm κ (ΔX.toRaw j) := fun j ↦
    (mul_nonneg (hκ 0).le (abs_nonneg _)).trans
      (Finset.le_sup' (fun s ↦ κ s * |ΔX.toRaw j s|) (Finset.mem_univ 0))
  have h2 : lam i * (κ t * |ΔX.toRaw i t|) ≤ lam i * compSupNorm κ (ΔX.toRaw i) :=
    mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun s ↦ κ s * |ΔX.toRaw i s|) (Finset.mem_univ t)) (hlam i).le
  have hnn : 0 ≤ lam i * compSupNorm κ (ΔX.toRaw i) := mul_nonneg (hlam i).le (hsup_nn i)
  have hsum : (lam i * compSupNorm κ (ΔX.toRaw i)) ^ p ≤
      ∑ j : Fin d, (lam j * compSupNorm κ (ΔX.toRaw j)) ^ p :=
    Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (mul_nonneg (hlam j).le (hsup_nn j)) p)
      (Finset.mem_univ i)
  calc lam i * (κ t * |ΔX.toRaw i t|)
      ≤ ((lam i * compSupNorm κ (ΔX.toRaw i)) ^ p) ^ (1 / p) := by
        rwa [← Real.rpow_mul hnn, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    _ ≤ (∑ j : Fin d, (lam j * compSupNorm κ (ΔX.toRaw j)) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hnn p) hsum (by positivity)

private lemma gridCell_dist_rpow_le {d T : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ}
    (hp : 1 ≤ p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    {Ξ : Set (WeightedTrajectory κ lam p)} (hΞ : Bornology.IsBounded Ξ)
    {x₀ : WeightedTrajectory κ lam p} (hx₀ : x₀ ∈ closure Ξ) (hΔ : 0 < Metric.diam Ξ)
    (m : ℕ) [NeZero m] (α : (Fin d × Fin (T + 1)) → Fin m)
    {y z : WeightedTrajectory κ lam p}
    (hy : y ∈ gridCell x₀ (Metric.diam Ξ) m α ∩ closure Ξ)
    (hz : z ∈ gridCell x₀ (Metric.diam Ξ) m α ∩ closure Ξ) :
    dist y z ^ p ≤ (d : ℝ) * (2 * Metric.diam Ξ / (m : ℝ)) ^ p := by
  let Δ := Metric.diam Ξ
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hcoord : ∀ (i : Fin d) (t : Fin (T + 1)),
      lam i * (κ t * |(y.toRaw - z.toRaw) i t|) ≤ 2 * Δ / (m : ℝ) := fun i t ↦ by
    have huy_bdd : lam i * κ t * (y.toRaw i t - x₀.toRaw i t) ∈ Set.Icc (-Δ) Δ :=
      abs_le.mp ((abs_scaled_coord_le_norm hp hκ hlam (y - x₀) i t).trans
        ((dist_eq_norm y x₀ ▸ Metric.dist_le_diam_of_mem hΞ.closure hy.2 hx₀).trans_eq
          (Metric.diam_closure Ξ)))
    have huz_bdd : lam i * κ t * (z.toRaw i t - x₀.toRaw i t) ∈ Set.Icc (-Δ) Δ :=
      abs_le.mp ((abs_scaled_coord_le_norm hp hκ hlam (z - x₀) i t).trans
        ((dist_eq_norm z x₀ ▸ Metric.dist_le_diam_of_mem hΞ.closure hz.2 hx₀).trans_eq
          (Metric.diam_closure Ξ)))
    have huy_I := gridInterval_subset_Icc hΔ m (α (i, t)) (hy.1 (i, t)) huy_bdd
    have huz_I := gridInterval_subset_Icc hΔ m (α (i, t)) (hz.1 (i, t)) huz_bdd
    have hsub : (lam i * κ t * (y.toRaw i t - x₀.toRaw i t)) -
        (lam i * κ t * (z.toRaw i t - x₀.toRaw i t)) =
        lam i * κ t * (y.toRaw - z.toRaw) i t := by simp only [Pi.sub_apply]; ring
    have hlen : gridNode Δ m ((α (i, t)).val + 1) - gridNode Δ m (α (i, t)).val =
        2 * Δ / (m : ℝ) := by unfold gridNode; push_cast; ring
    have hdiff : |lam i * κ t * (y.toRaw - z.toRaw) i t| ≤ 2 * Δ / (m : ℝ) := by
      rw [← hsub, ← hlen, abs_le]; constructor <;> linarith [huy_I.1, huy_I.2, huz_I.1, huz_I.2]
    rwa [abs_mul, abs_mul, abs_of_pos (hlam i), abs_of_pos (hκ t), mul_assoc] at hdiff
  have hsup : ∀ i : Fin d, lam i * compSupNorm κ ((y.toRaw - z.toRaw) i) ≤ 2 * Δ / (m : ℝ) :=
    fun i ↦ by
      rw [compSupNorm_def]
      obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun s ↦ κ s * |(y.toRaw - z.toRaw) i s|)
      exact ht ▸ hcoord i t
  have hterm_nn : ∀ i : Fin d, 0 ≤ lam i * compSupNorm κ ((y.toRaw - z.toRaw) i) := fun i ↦
    mul_nonneg (hlam i).le ((mul_nonneg (hκ 0).le (abs_nonneg _)).trans
      (Finset.le_sup' (fun s ↦ κ s * |(y.toRaw - z.toRaw) i s|) (Finset.mem_univ 0)))
  rw [dist_eq_pathDist hp hκ hlam, pathDist_def, pathNorm_def,
    ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hterm_nn i) p),
    one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  exact (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (hterm_nn i) (hsup i) hp_pos.le).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])

private lemma add_three_rpow_le {a b c p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hp : 0 ≤ p) : (a + b + c) ^ p ≤ 3 ^ p * (a ^ p + b ^ p + c ^ p) := by
  let M : ℝ := max a (max b c)
  have hM_nn : 0 ≤ M := ha.trans (le_max_left a _)
  have hsum : a + b + c ≤ 3 * M := by
    linarith [le_max_left a (max b c), (le_max_left b c).trans (le_max_right a (max b c)),
      (le_max_right b c).trans (le_max_right a (max b c))]
  have hMp : M ^ p ≤ a ^ p + b ^ p + c ^ p := by
    rcases max_choice a (max b c) with h1 | h1 <;> dsimp only [M] <;> rw [h1]
    · linarith [Real.rpow_nonneg hb p, Real.rpow_nonneg hc p]
    · rcases max_choice b c with h2 | h2 <;> rw [h2] <;>
        linarith [Real.rpow_nonneg ha p, Real.rpow_nonneg hb p, Real.rpow_nonneg hc p]
  exact (Real.rpow_le_rpow (by positivity) hsum hp).trans
    ((Real.mul_rpow (by positivity) hM_nn).trans_le
      (mul_le_mul_of_nonneg_left hMp (Real.rpow_nonneg (by positivity) p)))

private lemma wassersteinEDist_map_rpow_le {E : Type*} [PseudoMetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E)
    {T_map : E → E} (hT : Measurable T_map) {p : ℝ} (hp : 0 < p) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (μ.map T_map) ^ p ≤
      ∫⁻ u, edist u (T_map u) ^ p ∂μ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hed : Measurable fun u : E ↦ edist u (T_map u) :=
    measurable_edist.comp (measurable_id.prodMk hT)
  refine (ENNReal.rpow_le_rpow (TauCeti.wassersteinEDist_map_le (μ := μ) measurable_edist
    hT.aemeasurable (ENNReal.ofReal p)) hp.le).trans_eq ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hed.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  exact lintegral_congr fun u ↦ by simp

private lemma empiricalMeasureOfFintype_eq_uniformProbMeasure {κ E : Type*} [Fintype κ]
    [Nonempty κ] [MeasurableSpace E] (x : κ → E) :
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) = uniformProbMeasure x := by
  rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, uniformProbMeasure_def,
    finiteProbMeasure_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast]

/-- **Unconditional i.i.d. empirical $W_p^p$ convergence rate on bounded trajectory sets.**
For $p \ge 1$, positive weights $\kappa_t, \lambda_i > 0$, any bounded subset
$\Xi \subseteq \mathrm{WeightedTrajectory}\,\kappa\,\lambda\,p$, any Borel probability law
$P \in \mathcal{P}(\Xi)$, and any sample size $k \ge 1$,
$\mathbb{E}[W_p(\bar P_k, P)^p] \le C k^{-\nu}$ with explicit exponent
$\nu = \mathrm{empiricalRateExp}\,(d(T+1))\,p \in (0, 1/2)$ and explicit constant
$C = \mathrm{iidRateConst}\,(d(T+1))\,p\,(\mathrm{Metric.diam}\,\Xi) > 0$. -/
theorem integral_wassersteinEDist_uniformProbMeasure_rpow_le {d T : ℕ}
    {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    {Ξ : Set (WeightedTrajectory κ lam p)} (hΞ : Bornology.IsBounded Ξ)
    {P : Measure (WeightedTrajectory κ lam p)} (hP : IsProbOn Ξ P) (k : ℕ) [NeZero k] :
    ∫ x : Fin k → WeightedTrajectory κ lam p,
        (TauCeti.wassersteinEDist (ENNReal.ofReal p) (uniformProbMeasure x) P).toReal ^ p
      ∂(Measure.pi fun _ : Fin k ↦ P) ≤
      iidRateConst (d * (T + 1)) p (Metric.diam Ξ) *
        (k : ℝ) ^ (-empiricalRateExp (d * (T + 1)) p) := by
  classical
  let E := WeightedTrajectory κ lam p
  have : IsProbabilityMeasure P := hP.1
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let dim : ℕ := d * (T + 1)
  let ν : ℝ := empiricalRateExp dim p
  let Δ : ℝ := Metric.diam Ξ
  let μk : Measure (Fin k → E) := Measure.pi fun _ : Fin k ↦ P
  obtain ⟨x₀, hx₀⟩ := nonempty_of_isProbOn hP
  have hx₀_cl : x₀ ∈ closure Ξ := subset_closure hx₀
  rcases Metric.diam_nonneg (s := Ξ).eq_or_lt with hΔ0 | hΔ_pos
  · have hae0 : ∀ᵐ x : Fin k → E ∂μk,
        (TauCeti.wassersteinEDist (ENNReal.ofReal p) (uniformProbMeasure x) P).toReal ^ p = 0 := by
      filter_upwards [ae_forall_mem_closure_pi hP] with x hx
      have hle := wassersteinEDist_finiteProbMeasure_toReal_le_diam hΞ hP (ENNReal.ofReal p)
        hx isWeightVec_uniform
      have h0 : (TauCeti.wassersteinEDist (ENNReal.ofReal p) (uniformProbMeasure x) P).toReal = 0 :=
        le_antisymm (by rw [uniformProbMeasure_def]; exact hle.trans hΔ0.symm.le)
          ENNReal.toReal_nonneg
      rw [h0, Real.zero_rpow hp_pos.ne']
    rw [integral_congr_ae hae0, integral_zero]
    exact mul_nonneg (iidRateConst_pos dim p Δ).le (Real.rpow_nonneg (Nat.cast_nonneg k) (-ν))
  · let θ : ℝ := 1 / (2 * (p + (dim : ℝ) + 1))
    have hθ_pos : 0 < θ := by positivity
    have hk_ge1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr NeZero.one_le
    let r : ℝ := (k : ℝ) ^ θ
    have hr_ge1 : 1 ≤ r := Real.one_le_rpow hk_ge1 hθ_pos.le
    let m : ℕ := ⌈r⌉₊
    have hm_ge1 : 1 ≤ m := Nat.one_le_ceil_iff.mpr (zero_lt_one.trans_le hr_ge1)
    let : NeZero m := ⟨by omega⟩
    have hr_le_m : r ≤ (m : ℝ) := Nat.le_ceil r
    have hm_le_2r : (m : ℝ) ≤ 2 * r := by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hr_ge1)]
    let Idx := (Fin d × Fin (T + 1)) → Fin m
    let Q : Idx → Set E := gridCell x₀ Δ m
    have hQ_meas : ∀ α, MeasurableSet (Q α) := measurableSet_gridCell x₀ Δ m
    have hQ_disj : Pairwise (Disjoint on Q) := pairwise_disjoint_gridCell x₀ Δ m
    have hQ_cov : (⋃ α, Q α) = Set.univ := iUnion_gridCell x₀ Δ m
    let c : Idx → E := fun α ↦ if h : (Q α ∩ closure Ξ).Nonempty then h.some else x₀
    have hc_cl : ∀ α, c α ∈ closure Ξ := fun α ↦ by
      by_cases h : (Q α ∩ closure Ξ).Nonempty <;>
        [simpa only [c, h, ↓reduceDIte] using h.some_mem.2;
         simpa only [c, h, ↓reduceDIte] using hx₀_cl]
    have hc_dist : ∀ α β : Idx, dist (c α) (c β) ≤ Δ := fun α β ↦
      (Metric.dist_le_diam_of_mem hΞ.closure (hc_cl α) (hc_cl β)).trans_eq (Metric.diam_closure Ξ)
    let T_map : E → E := quantizeMap Q c
    have hT_meas : Measurable T_map := measurable_quantizeMap hQ_meas hQ_disj hQ_cov c
    let B₁ : ℝ := (d : ℝ) * (2 * Δ / (m : ℝ)) ^ p
    have hB₁_nn : 0 ≤ B₁ := by positivity
    have hcell_disp : ∀ y ∈ closure Ξ, dist y (T_map y) ^ p ≤ B₁ := fun y hy ↦ by
      obtain ⟨α, hα⟩ := mem_iUnion.mp (hQ_cov ▸ mem_univ y)
      have hne : (Q α ∩ closure Ξ).Nonempty := ⟨y, hα, hy⟩
      have hcα : c α ∈ Q α ∩ closure Ξ := by simpa only [c, hne, ↓reduceDIte] using hne.some_mem
      rw [show T_map y = c α from quantizeMap_of_mem hQ_disj c hα]
      exact gridCell_dist_rpow_le hp hκ hlam hΞ hx₀_cl hΔ_pos m α ⟨hα, hy⟩ hcα
    have hwP : IsWeightVec (quantizedWeights P Q) :=
      isWeightVec_quantizedWeights hQ_meas hQ_disj (by simp [hQ_cov])
    have hP_map : P.map T_map = finiteProbMeasure c (quantizedWeights P Q) :=
      (map_quantizeMap P hQ_meas hQ_disj hQ_cov c).trans
        (quantizedMeasure_eq_finiteProbMeasure P Q c)
    have hb3 : TauCeti.wassersteinEDist (ENNReal.ofReal p) (P.map T_map) P ^ p ≤
        ENNReal.ofReal B₁ := by
      rw [TauCeti.wassersteinEDist_comm measurable_edist]
      refine (wassersteinEDist_map_rpow_le P hT_meas hp_pos).trans
        ((lintegral_mono_ae ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one]))
      filter_upwards [ae_mem_closure_of_isProbOn hP] with u hu
      rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp_pos.le]
      exact ENNReal.ofReal_le_ofReal (hcell_disp u hu)
    let g_l1 : (Fin k → E) → ℝ := fun x ↦
      ∑ α : Idx, |quantizedWeights (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) Q α
        - quantizedWeights P Q α|
    have hae_pt : ∀ᵐ x : Fin k → E ∂μk,
        (TauCeti.wassersteinEDist (ENNReal.ofReal p) (uniformProbMeasure x) P).toReal ^ p ≤
          3 ^ p * (2 * B₁ + (Δ ^ p / 2) * g_l1 x) := by
      filter_upwards [ae_forall_mem_closure_pi hP] with x hx
      let emp : Measure E := uniformProbMeasure x
      have hPT_fin : IsFiniteMeasure (P.map T_map) := by rw [hP_map]; infer_instance
      have hr_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
      have htri : TauCeti.wassersteinEDist (ENNReal.ofReal p) emp P ≤
          TauCeti.wassersteinEDist (ENNReal.ofReal p) emp (emp.map T_map) +
            TauCeti.wassersteinEDist (ENNReal.ofReal p) (emp.map T_map) (P.map T_map) +
            TauCeti.wassersteinEDist (ENNReal.ofReal p) (P.map T_map) P :=
        (TauCeti.wassersteinEDist_triangle measurable_edist hr_ge emp (emp.map T_map) P).trans
          ((add_le_add le_rfl (TauCeti.wassersteinEDist_triangle measurable_edist hr_ge
            (emp.map T_map) (P.map T_map) P)).trans_eq (add_assoc _ _ _).symm)
      have hb1 : TauCeti.wassersteinEDist (ENNReal.ofReal p) emp (emp.map T_map) ^ p ≤
          ENNReal.ofReal B₁ := by
        calc TauCeti.wassersteinEDist (ENNReal.ofReal p) emp (emp.map T_map) ^ p
            ≤ ∫⁻ u, edist u (T_map u) ^ p ∂emp := wassersteinEDist_map_rpow_le emp hT_meas hp_pos
          _ = ∑ j : Fin k, ENNReal.ofReal (k : ℝ)⁻¹ * edist (x j) (T_map (x j)) ^ p := by
              rw [show emp = finiteProbMeasure x (fun _ ↦ (k : ℝ)⁻¹) by
                simp [emp, uniformProbMeasure_def], lintegral_finiteProbMeasure]
          _ ≤ ∑ _j : Fin k, ENNReal.ofReal (k : ℝ)⁻¹ * ENNReal.ofReal B₁ :=
              Finset.sum_le_sum fun j _ ↦ by
                rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp_pos.le]
                gcongr
                exact hcell_disp (x j) (hx j)
          _ = ENNReal.ofReal B₁ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
                ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k),
                mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne k)), ENNReal.ofReal_one, one_mul]
      have hemp_map : emp.map T_map = finiteProbMeasure c
          (quantizedWeights (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) Q) := by
        rw [show emp = (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) from
          (empiricalMeasureOfFintype_eq_uniformProbMeasure x).symm]
        exact (map_quantizeMap _ hQ_meas hQ_disj hQ_cov c).trans
          (quantizedMeasure_eq_finiteProbMeasure _ Q c)
      have hb2 : TauCeti.wassersteinEDist (ENNReal.ofReal p) (emp.map T_map) (P.map T_map) ^ p ≤
          ENNReal.ofReal ((Δ ^ p / 2) * g_l1 x) := by
        rw [hemp_map, hP_map]
        exact wassersteinEDist_rpow_finiteProbMeasure_le_of_dist_le c
          (isWeightVec_quantizedWeights hQ_meas hQ_disj (by simp [hQ_cov])) hwP hp_pos hc_dist
      have hnt : ∀ {u : ℝ≥0∞} {b : ℝ}, u ^ p ≤ ENNReal.ofReal b → u ≠ ⊤ := fun hub hut ↦
        ENNReal.ofReal_ne_top (top_le_iff.mp (by rwa [hut, ENNReal.top_rpow_of_pos hp_pos] at hub))
      have htr : ∀ {u : ℝ≥0∞} {b : ℝ}, 0 ≤ b → u ^ p ≤ ENNReal.ofReal b → u.toReal ^ p ≤ b :=
        fun {u} {_} hb hub ↦ ENNReal.toReal_rpow u p ▸ ENNReal.toReal_le_of_le_ofReal hb hub
      have h1_nt := hnt hb1; have h2_nt := hnt hb2; have h3_nt := hnt hb3
      have htri_r : (TauCeti.wassersteinEDist (ENNReal.ofReal p) emp P).toReal ≤
          (TauCeti.wassersteinEDist (ENNReal.ofReal p) emp (emp.map T_map)).toReal +
            (TauCeti.wassersteinEDist (ENNReal.ofReal p) (emp.map T_map) (P.map T_map)).toReal +
            (TauCeti.wassersteinEDist (ENNReal.ofReal p) (P.map T_map) P).toReal :=
        (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨h1_nt, h2_nt⟩, h3_nt⟩)
          htri).trans_eq (by
            rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h1_nt, h2_nt⟩) h3_nt,
              ENNReal.toReal_add h1_nt h2_nt])
      have hg_nn : 0 ≤ (Δ ^ p / 2) * g_l1 x :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      exact (Real.rpow_le_rpow ENNReal.toReal_nonneg htri_r hp_pos.le).trans
        ((add_three_rpow_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
          hp_pos.le).trans ((mul_le_mul_of_nonneg_left
            (add_le_add (add_le_add (htr hB₁_nn hb1) (htr hg_nn hb2)) (htr hB₁_nn hb3))
            (by positivity)).trans_eq (by ring)))
    have hint_lhs : Integrable (fun x : Fin k → E ↦
        (TauCeti.wassersteinEDist (ENNReal.ofReal p) (uniformProbMeasure x) P).toReal ^ p) μk := by
      simpa only [uniformProbMeasure_def] using
        integrable_wassersteinEDist_finiteProbMeasure_toReal_rpow hΞ hP isWeightVec_uniform
          hp_pos.le
    have hint_gl1 : Integrable g_l1 μk := by
      refine integrable_finsetSum _ fun α _ ↦ ?_
      have hpt : ∀ x : Fin k → E,
          quantizedWeights (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) Q α =
            ((k : ℝ)⁻¹ * ∑ j : Fin k, (Q α).indicator 1 (x j)) := fun x ↦ by
        rw [quantizedWeights_def, TauCeti.Probability.empiricalMeasureOfFintype_apply (hQ_meas α),
          Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          ENNReal.toReal_sum (fun j _ ↦ by by_cases hx : x j ∈ Q α <;> simp [hx])]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hx : x j ∈ Q α <;> simp [hx]
      have hm : Measurable (fun x : Fin k → E ↦
          |quantizedWeights (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) Q α -
            quantizedWeights P Q α|) := by
        simp_rw [hpt]
        exact continuous_abs.measurable.comp (((Finset.measurable_sum _ fun j _ ↦
          (measurable_const.indicator (hQ_meas α)).comp (measurable_pi_apply j)).const_mul _).sub
          measurable_const)
      refine (integrable_const (2 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_abs, abs_le]
      have hw_emp := isWeightVec_quantizedWeights
        (μ := (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E))
        hQ_meas hQ_disj (by simp [hQ_cov])
      constructor <;> linarith [hw_emp.nonneg α, hw_emp.le_one α, hwP.nonneg α, hwP.le_one α]
    have hint_rhs : Integrable (fun x : Fin k → E ↦ 3 ^ p * (2 * B₁ + (Δ ^ p / 2) * g_l1 x)) μk :=
      ((integrable_const (2 * B₁)).add (hint_gl1.const_mul (Δ ^ p / 2))).const_mul (3 ^ p)
    have hint_le : ∫ x : Fin k → E,
          (TauCeti.wassersteinEDist (ENNReal.ofReal p) (uniformProbMeasure x) P).toReal ^ p ∂μk ≤
        3 ^ p * (2 * B₁ + (Δ ^ p / 2) * ∫ x, g_l1 x ∂μk) := by
      refine (integral_mono_ae hint_lhs hint_rhs hae_pt).trans_eq ?_
      rw [integral_const_mul, integral_add (integrable_const _) (hint_gl1.const_mul _),
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
    have hl1_le := integral_sum_abs_quantizedWeights_empirical_sub_le (ι := Fin k) (κ := Idx)
      P hQ_meas
    rw [Fintype.card_fin, show (Fintype.card Idx : ℝ) = (m : ℝ) ^ dim by
      simp [Idx, dim, Fintype.card_prod]] at hl1_le
    have hm_rpow_le : (1 / (m : ℝ)) ^ p ≤ (k : ℝ) ^ (-ν) := by
      refine (Real.rpow_le_rpow (by positivity)
        (one_div_le_one_div_of_le (zero_lt_one.trans_le hr_ge1) hr_le_m) hp_pos.le).trans_eq ?_
      rw [one_div, Real.inv_rpow (zero_le_one.trans hr_ge1), ← Real.rpow_mul (by positivity),
        ← Real.rpow_neg (by positivity)]
      congr 1; dsimp only [θ, ν, empiricalRateExp]; ring
    have hB₁_le : 2 * B₁ ≤ 2 * ((dim : ℝ) + 1) * (2 * max Δ 1) ^ p * (k : ℝ) ^ (-ν) := by
      have hd_le : (d : ℝ) ≤ (dim : ℝ) + 1 := by
        linarith [Nat.cast_le (α := ℝ).mpr (Nat.le_mul_of_pos_right d (Nat.succ_pos T))]
      have h2Δ : (2 * Δ / (m : ℝ)) ^ p = (2 * Δ) ^ p * (1 / (m : ℝ)) ^ p := by
        rw [div_eq_mul_one_div, Real.mul_rpow (by positivity) (by positivity)]
      have hΔ_max : (2 * Δ) ^ p ≤ (2 * max Δ 1) ^ p :=
        Real.rpow_le_rpow (by positivity) (by linarith [le_max_left Δ 1]) hp_pos.le
      calc 2 * B₁ = 2 * (d : ℝ) * (2 * Δ) ^ p * (1 / (m : ℝ)) ^ p := by
            dsimp only [B₁]; rw [h2Δ]; ring
        _ ≤ 2 * ((dim : ℝ) + 1) * (2 * max Δ 1) ^ p * (k : ℝ) ^ (-ν) := by gcongr
    have hfreq_rate : (Δ ^ p / 2) * (∫ x, g_l1 x ∂μk) ≤
        max Δ 1 ^ p * 2 ^ dim * (k : ℝ) ^ (-ν) := by
      have hm_dim_le : (m : ℝ) ^ dim ≤ 2 ^ dim * r ^ dim :=
        (pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_2r dim).trans_eq (mul_pow 2 r dim)
      have hr_div_sqrt : r ^ dim / Real.sqrt k ≤ (k : ℝ) ^ (-ν) := by
        have hk_pos : (0 : ℝ) < k := zero_lt_one.trans_le hk_ge1
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast r dim, ← Real.rpow_mul hk_pos.le,
          ← Real.rpow_sub hk_pos]
        refine Real.rpow_le_rpow_of_exponent_le hk_ge1 ?_
        have hexp : θ * (dim : ℝ) - 1 / 2 = -ν - θ := by
          dsimp only [θ, ν, empiricalRateExp]
          have hden : 2 * (p + (dim : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hden]; ring
        linarith
      have hl1_le' : ∫ x, g_l1 x ∂μk ≤ (2 ^ dim / 2) * (k : ℝ) ^ (-ν) :=
        hl1_le.trans ((div_le_div_of_nonneg_right hm_dim_le (by positivity)).trans
          ((by ring : (2 ^ dim * r ^ dim) / (2 * Real.sqrt k) =
            (2 ^ dim / 2) * (r ^ dim / Real.sqrt k)) ▸
            mul_le_mul_of_nonneg_left hr_div_sqrt (by positivity)))
      have hΔ_le : Δ ^ p ≤ max Δ 1 ^ p :=
        Real.rpow_le_rpow hΔ_pos.le (le_max_left Δ 1) hp_pos.le
      calc (Δ ^ p / 2) * (∫ x, g_l1 x ∂μk)
          ≤ (max Δ 1 ^ p / 2) * ((2 ^ dim / 2) * (k : ℝ) ^ (-ν)) :=
            mul_le_mul (by linarith) hl1_le' (integral_nonneg fun _ ↦
              Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
        _ ≤ max Δ 1 ^ p * 2 ^ dim * (k : ℝ) ^ (-ν) := by
            have : 0 ≤ max Δ 1 ^ p * 2 ^ dim * (k : ℝ) ^ (-ν) := by positivity
            linarith
    exact hint_le.trans ((mul_le_mul_of_nonneg_left (add_le_add hB₁_le hfreq_rate)
      (by positivity)).trans_eq (by rw [iidRateConst_def]; ring))

end GridRate

end Papers.arxiv_2610_07162
