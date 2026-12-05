module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torey Hilbert, "Predictive Inference via
   Kernel Density Estimates", arXiv:2605.14008 (v1), https://arxiv.org/abs/2605.14008. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Papers.arxiv_2605_14008.Tightness

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# KDE Characteristic Function Martingales and Almost-Sure Weak Convergence

This module formalizes Section 3.4 of Torey Hilbert,
*Predictive Inference via Kernel Density Estimates* (`arXiv:2605.14008v1`), together with the
shared complex martingale convergence, conditional-expectation, and Prokhorov–Lévy weak
convergence helpers used for both the KDE and recursive predictive measure sequences.

## Main declarations

- `Papers.arxiv_2605_14008.abs_bandwidth_le_of_nonneg_of_le`,
  `Papers.arxiv_2605_14008.summable_div_nat_of_le_mul_rpow_neg`,
  `Papers.arxiv_2605_14008.prob_eq_one_of_ae`: bandwidth summability and probability-one
  utilities.
- `Papers.arxiv_2605_14008.Martingale.map_continuousLinearMap`,
  `Papers.arxiv_2605_14008.Martingale.ae_tendsto_of_norm_le_real`,
  `Papers.arxiv_2605_14008.Martingale.ae_tendsto_of_norm_le`: almost-sure convergence of
  uniformly bounded $\mathbb{C}$-valued martingales via real/imaginary projections and Doob's
  $L^1$-bounded martingale convergence theorem.
- `Papers.arxiv_2605_14008.exists_tendsto_of_isTightMeasureSet_of_tendsto_charFun_dense`,
  `Papers.arxiv_2605_14008.ae_exists_tendsto_of_isTightMeasureSet_of_ae_tendsto_charFun`:
  Prokhorov–Lévy weak convergence criterion from tightness and dense characteristic-function
  convergence.
- `Papers.arxiv_2605_14008.shiftedProcessFiltration`,
  `Papers.arxiv_2605_14008.condExp_cexp_inner_mul_indicator_parentIdx`,
  `Papers.arxiv_2605_14008.condExp_mul_cexp_inner_indicator_parentIdx`: shifted filtration and
  conditional expectation of complex exponential parent-indicator increments.
- `Papers.arxiv_2605_14008.kdeCharFun`, `Papers.arxiv_2605_14008.kdeMartingale`,
  `Papers.arxiv_2605_14008.condExp_kdeCharFun_succ`,
  `Papers.arxiv_2605_14008.martingale_shifted_kdeMartingale`,
  `Papers.arxiv_2605_14008.ae_tendsto_kdeCharFun`: KDE characteristic-function martingale
  $S_n(t) = c_n(t) \phi_n(t)$ and its almost-sure convergence.
- `Papers.arxiv_2605_14008.kdeLimitProbMeasure`, `Papers.arxiv_2605_14008.kdeLimitMeasure`,
  `Papers.arxiv_2605_14008.ae_tendsto_kdePredProbMeasure`: limiting random probability measure
  $P$ and almost-sure weak convergence $P_n \xrightarrow{\text{weak}} P$ (Theorem 1, Part 1).

## Source correspondence

- `main.tex` (`arXiv:2605.14008v1`):
  - Section 2, Theorem 1 (`\label{thm-kde-conv}`, line 147): `kdeLimitProbMeasure`,
    `kdeLimitMeasure`, `ae_tendsto_kdePredProbMeasure`.
  - Section 3.4 (`\subsection{Convergence of KDE characteristic functions}`, lines 215–239):
    `kdeCharFun`, `kdeCharFun_eq`, `condExp_cexp_inner_kdeProcess_succ`,
    `condExp_kdeCharFun_succ_raw`, `condExp_kdeCharFun_succ`, `kdeMartingale`,
    `condExp_kdeMartingale_succ`, `martingale_shifted_kdeMartingale`, `ae_tendsto_kdeCharFun`,
    `ae_isTightMeasureSet_kdePredMeasure_of_le_mul_rpow_neg`,
    `ae_exists_tendsto_of_isTightMeasureSet_of_ae_tendsto_charFun`,
    `ae_tendsto_kdePredProbMeasure`.

## Formalization Notes

None.
-/

public section

open Filter Finset Complex MeasureTheory ProbabilityTheory BoundedContinuousFunction
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_14008

variable {Ω E : Type*}

/-! ## Bounded complex martingales, power-decay bandwidth summability, and Prokhorov–Lévy -/

section GeneralHelpers

/-- If $0 \le h_n \le C n^{-\delta}$ with $\delta > 0$, then $|h_n| \le C n^{-\delta}$ for all
$n \ge 1$. -/
theorem abs_bandwidth_le_of_nonneg_of_le {h : ℕ → ℝ} {C δ : ℝ}
    (hh_nonneg : ∀ n, 1 ≤ n → 0 ≤ h n)
    (hh_le : ∀ n, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-δ)) :
    ∀ n, 1 ≤ n → |h n| ≤ C * (n : ℝ) ^ (-δ) := fun n hn ↦ by
  rw [abs_of_nonneg (hh_nonneg n hn)]
  exact hh_le n hn

/-- If $0 \le h_n \le C n^{-\delta}$ with $\delta > 0$, then
$\sum_{n=1}^\infty h_n / n < \infty$. -/
theorem summable_div_nat_of_le_mul_rpow_neg {h : ℕ → ℝ} {C δ : ℝ}
    (hδ : 0 < δ) (hh_nonneg : ∀ n, 1 ≤ n → 0 ≤ h n)
    (hh_le : ∀ n, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-δ)) :
    Summable (fun n : ℕ ↦ h n / (n : ℝ)) := by
  have hC_nonneg : 0 ≤ C := by
    have h1 := (hh_nonneg 1 le_rfl).trans (hh_le 1 le_rfl)
    simpa using h1
  have h_majorant : Summable (fun n : ℕ ↦ C * (n : ℝ) ^ (-δ - 1)) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left C
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) h_majorant
  · by_cases hn : 1 ≤ n
    · exact div_nonneg (hh_nonneg n hn) (Nat.cast_nonneg n)
    · have hn0 : n = 0 := by omega
      subst hn0; simp
  · by_cases hn : 1 ≤ n
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      calc h n / (n : ℝ)
          ≤ (C * (n : ℝ) ^ (-δ)) / (n : ℝ) :=
            div_le_div_of_nonneg_right (hh_le n hn) hn_pos.le
        _ = C * ((n : ℝ) ^ (-δ) * (n : ℝ) ^ (-1 : ℝ)) := by
            rw [div_eq_mul_inv, mul_assoc, Real.rpow_neg_one]
        _ = C * (n : ℝ) ^ (-δ - 1) := by
            rw [← Real.rpow_add hn_pos, sub_eq_add_neg]
    · have hn0 : n = 0 := by omega
      subst hn0
      have hne : -δ - 1 ≠ 0 := by linarith
      simp [Real.zero_rpow hne]

variable [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Every almost-sure event on a probability space has probability $1$. -/
theorem prob_eq_one_of_ae {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) :
    P {ω | p ω} = 1 :=
  (measure_congr (ae_eq_univ.mpr (ae_iff.mp h))).trans measure_univ

/-- A continuous $\mathbb{R}$-linear map preserves the martingale property. -/
theorem Martingale.map_continuousLinearMap
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    {f : ℕ → Ω → E₁} {ℱ : Filtration ℕ mΩ}
    (hf : Martingale f ℱ P) (L : E₁ →L[ℝ] E₂) :
    Martingale (fun n ω ↦ L (f n ω)) ℱ P := by
  refine martingale_nat
    (fun n ↦ L.continuous.comp_stronglyMeasurable (hf.stronglyAdapted n))
    (fun n ↦ L.integrable_comp (hf.integrable n)) fun n ↦ ?_
  have hcomm := L.comp_condExp_comm (m := ℱ n) (hf.integrable (n + 1))
  have hmart := hf.condExp_ae_eq (Nat.le_succ n)
  filter_upwards [hcomm, hmart] with ω hω1 hω2
  change L (f n ω) = (P[L ∘ f (n + 1) | ℱ n]) ω
  rw [← hω2]
  exact hω1

/-- Any uniformly bounded real-valued martingale on a probability space converges almost
surely. -/
theorem Martingale.ae_tendsto_of_norm_le_real
    {f : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    (hf : Martingale f ℱ P) {B : ℝ} (hB : ∀ n ω, ‖f n ω‖ ≤ B) :
    ∀ᵐ ω ∂P, ∃ x : ℝ, Tendsto (fun n ↦ f n ω) atTop (𝓝 x) := by
  have hbdd : ∀ n : ℕ, eLpNorm (f n) 1 P ≤ (Real.toNNReal B : ℝ≥0∞) := by
    intro n
    have hint : Integrable (f n) P := hf.integrable n
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint]
    have hint_le : ∫ ω, ‖f n ω‖ ∂P ≤ B := by
      calc ∫ ω, ‖f n ω‖ ∂P
          ≤ ∫ _ : Ω, B ∂P :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (integrable_const B) (ae_of_all _ (hB n))
        _ = B := by simp
    exact ENNReal.ofReal_le_ofReal hint_le
  filter_upwards [hf.submartingale.ae_tendsto_limitProcess
      ((iSup_le hbdd).trans_lt ENNReal.coe_lt_top)] with ω hω
  exact ⟨ℱ.limitProcess f P ω, hω⟩

/-- Any uniformly bounded $\mathbb{C}$-valued martingale on a probability space converges almost
surely (Sections 3.4 and 3.5, lines 237 and 263). -/
theorem Martingale.ae_tendsto_of_norm_le
    {f : ℕ → Ω → ℂ} {ℱ : Filtration ℕ mΩ}
    (hf : Martingale f ℱ P) {B : ℝ} (hB : ∀ n ω, ‖f n ω‖ ≤ B) :
    ∀ᵐ ω ∂P, ∃ z : ℂ, Tendsto (fun n ↦ f n ω) atTop (𝓝 z) := by
  have hre : Martingale (fun n ω ↦ (f n ω).re) ℱ P :=
    Martingale.map_continuousLinearMap hf Complex.reCLM
  have him : Martingale (fun n ω ↦ (f n ω).im) ℱ P :=
    Martingale.map_continuousLinearMap hf Complex.imCLM
  have hre_le : ∀ n ω, ‖(f n ω).re‖ ≤ B := fun n ω ↦ by
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm (f n ω)).trans (hB n ω)
  have him_le : ∀ n ω, ‖(f n ω).im‖ ≤ B := fun n ω ↦ by
    rw [Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm (f n ω)).trans (hB n ω)
  filter_upwards [Martingale.ae_tendsto_of_norm_le_real hre hre_le,
    Martingale.ae_tendsto_of_norm_le_real him him_le] with ω ⟨x, hx⟩ ⟨y, hy⟩
  refine ⟨⟨x, y⟩, ?_⟩
  have h_eq : (fun n ↦ f n ω) = fun n ↦ ((f n ω).re : ℂ) + ((f n ω).im : ℂ) * I := by
    ext n; exact (Complex.re_add_im (f n ω)).symm
  rw [h_eq]
  have h_lim : (⟨x, y⟩ : ℂ) = (x : ℂ) + (y : ℂ) * I := (Complex.re_add_im ⟨x, y⟩).symm
  rw [h_lim]
  exact (Complex.continuous_ofReal.tendsto x).comp hx |>.add
    (((Complex.continuous_ofReal.tendsto y).comp hy).mul tendsto_const_nhds)

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Prokhorov–Lévy weak convergence criterion**: if a sequence of probability measures
$\{\mu_n\}_{n \in \mathbb{N}}$ on a finite-dimensional real inner product space $E$ is tight and
its characteristic functions $\phi_{\mu_n}(t)$ converge as $n \to \infty$ for every $t$ in a
dense subset $D \subseteq E$, then $\mu_n$ converges weakly to a probability measure $\mu_0$
(Sections 3.4 and 3.5, lines 239 and 265). -/
theorem exists_tendsto_of_isTightMeasureSet_of_tendsto_charFun_dense
    {μ : ℕ → ProbabilityMeasure E}
    (h_tight : IsTightMeasureSet (Set.range fun n ↦ (μ n : Measure E)))
    {D : Set E} (hD : Dense D)
    (h_char : ∀ t ∈ D, ∃ z : ℂ, Tendsto (fun n ↦ charFun (μ n : Measure E) t) atTop (𝓝 z)) :
    ∃ μ₀ : ProbabilityMeasure E, Tendsto μ atTop (𝓝 μ₀) := by
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable E
  have h_tight' :
      IsTightMeasureSet {((ν : ProbabilityMeasure E) : Measure E) | ν ∈ Set.range μ} := by
    convert h_tight using 1
    ext m
    simp
  have h_compact : IsCompact (closure (Set.range μ)) :=
    isCompact_closure_of_isTightMeasureSet h_tight'
  let U₀ : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU₀ : (U₀ : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hmap_le : ∀ V : Ultrafilter ℕ,
      (V.map μ : Filter (ProbabilityMeasure E)) ≤ 𝓟 (closure (Set.range μ)) := fun V ↦
    le_trans (by simp [Filter.le_principal_iff])
      (monotone_principal subset_closure)
  obtain ⟨μ₀, -, hμ₀⟩ := h_compact.ultrafilter_le_nhds (U₀.map μ) (hmap_le U₀)
  refine ⟨μ₀, (Filter.tendsto_iff_ultrafilter μ atTop (𝓝 μ₀)).2 fun U hU ↦ ?_⟩
  obtain ⟨μ', -, hμ'⟩ := h_compact.ultrafilter_le_nhds (U.map μ) (hmap_le U)
  have h_char_tendsto : ∀ {V : Ultrafilter ℕ} {ν : ProbabilityMeasure E},
      Tendsto μ (V : Filter ℕ) (𝓝 ν) →
      ∀ t : E, Tendsto (fun n ↦ charFun (μ n : Measure E) t) (V : Filter ℕ)
        (𝓝 (charFun (ν : Measure E) t)) := by
    intro V ν hν t
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ] at hν
    simp_rw [charFun_eq_integral_innerProbChar]
    exact hν (innerProbChar t)
  have h_eq : (μ' : Measure E) = (μ₀ : Measure E) := by
    apply Measure.ext_of_charFun
    refine Continuous.ext_on hD continuous_charFun continuous_charFun fun t ht ↦ ?_
    obtain ⟨z, hz⟩ := h_char t ht
    have hz₀ : charFun (μ₀ : Measure E) t = z :=
      tendsto_nhds_unique (h_char_tendsto hμ₀ t) (hz.mono_left hU₀)
    have hz' : charFun (μ' : Measure E) t = z :=
      tendsto_nhds_unique (h_char_tendsto hμ' t) (hz.mono_left hU)
    exact hz'.trans hz₀.symm
  have hμ'_eq : μ' = μ₀ := Subtype.ext h_eq
  rwa [hμ'_eq] at hμ'

omit [IsProbabilityMeasure P] in
/-- Almost-sure Prokhorov–Lévy bridge: if a sequence of random probability measures
$\mu_n(\omega)$ is almost surely tight and for every $t \in E$,
$\phi_{\mu_n(\omega)}(t)$ converges almost surely as $n \to \infty$, then almost surely
$\mu_n(\omega)$ converges weakly to a limiting probability measure $\mu_0(\omega)$
(Sections 3.4 and 3.5, lines 239 and 265). -/
theorem ae_exists_tendsto_of_isTightMeasureSet_of_ae_tendsto_charFun
    {μ : ℕ → Ω → ProbabilityMeasure E}
    (h_tight : ∀ᵐ ω ∂P, IsTightMeasureSet (Set.range fun n : ℕ ↦ (μ n ω : Measure E)))
    (h_char : ∀ t : E, ∀ᵐ ω ∂P,
      ∃ z : ℂ, Tendsto (fun n : ℕ ↦ charFun (μ n ω : Measure E) t) atTop (𝓝 z)) :
    ∀ᵐ ω ∂P, ∃ μ₀ : ProbabilityMeasure E, Tendsto (fun n ↦ μ n ω) atTop (𝓝 μ₀) := by
  let dSeq : ℕ → E := TopologicalSpace.denseSeq E
  have h_dense : Dense (Set.range dSeq) := TopologicalSpace.denseRange_denseSeq E
  have h_all_dense : ∀ᵐ ω ∂P, ∀ k : ℕ,
      ∃ z : ℂ, Tendsto (fun n : ℕ ↦ charFun (μ n ω : Measure E) (dSeq k)) atTop (𝓝 z) :=
    ae_all_iff.mpr fun k ↦ h_char (dSeq k)
  filter_upwards [h_tight, h_all_dense] with ω hω_tight hω_char
  have hD_char : ∀ t ∈ Set.range dSeq,
      ∃ z : ℂ, Tendsto (fun n : ℕ ↦ charFun (μ n ω : Measure E) t) atTop (𝓝 z) := by
    rintro t ⟨k, rfl⟩
    exact hω_char k
  exact exists_tendsto_of_isTightMeasureSet_of_tendsto_charFun_dense hω_tight h_dense hD_char

end GeneralHelpers

/-! ## Conditional expectation of complex exponential increments -/

section CondExpCharFun

variable [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

omit [IsProbabilityMeasure P] in
/-- Pull-out property for conditional expectation of a product $f \cdot g$ of $\mathbb{C}$-valued
random variables where $f$ is $\mathcal{F}_n$-strongly measurable and bounded. -/
theorem condExp_mul_of_stronglyMeasurable_left_complex
    {m : MeasurableSpace Ω} {f g : Ω → ℂ}
    (hf : StronglyMeasurable[m] f) (hfg : Integrable (f * g) P) (hg : Integrable g P) :
    P[f * g | m] =ᵐ[P] f * P[g | m] :=
  condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
    hf.aestronglyMeasurable hfg hg

/-- The natural filtration shifted by $N$ steps,
$\mathcal{F}_{N+m} = \sigma(Y_1, M_1, \ldots, Y_{N+m-1}, M_{N+m-1})$
(Sections 3.4 and 3.5, lines 233 and 259). -/
def shiftedProcessFiltration {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY : ∀ k, Measurable (Y k)) (hM : ∀ k, Measurable (M k)) (N : ℕ) :
    Filtration ℕ mΩ where
  seq m := processSigma Y M (N + m)
  mono' _ _ hle := processSigma_mono Y M (Nat.add_le_add_left hle N)
  le' m := processSigma_le hY hM (N + m)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E]
  [SecondCountableTopology E] in
@[simp]
theorem shiftedProcessFiltration_apply {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY : ∀ k, Measurable (Y k)) (hM : ∀ k, Measurable (M k)) (N m : ℕ) :
    shiftedProcessFiltration hY hM N m = processSigma Y M (N + m) := by
  rfl

omit [IsProbabilityMeasure P] [SecondCountableTopology E] in
/-- If `Y_n` has law `K`, then
$\mathbb{E}[\exp(i \langle c Y_n, t \rangle)] = \phi_K(c \cdot t)$. -/
theorem integral_cexp_inner_smul_of_hasLaw
    {Y : Ω → E} {K : Measure E} (hY_law : HasLaw Y K P) (c : ℝ) (t : E) :
    ∫ ω, cexp (⟪c • Y ω, t⟫ * I) ∂P = charFun K (c • t) := by
  have h_inner : ∀ x : E, (⟪c • x, t⟫ : ℂ) * I = (⟪x, c • t⟫ : ℂ) * I := fun x ↦ by
    rw [real_inner_smul_left, real_inner_smul_right]
  simp_rw [h_inner]
  have hmeas : AEStronglyMeasurable (fun x : E ↦ cexp (⟪x, c • t⟫ * I)) (P.map Y) := by
    fun_prop
  rw [← integral_map hY_law.aemeasurable hmeas, hY_law.map_eq, ← charFun_apply]

omit [SecondCountableTopology E] in
/-- Conditional expectation of $\exp(i \langle c Y_n, t \rangle) \cdot
1_{\{\mathrm{parentIdx}\ n\ (M_n) = j\}}$ given $\mathcal{F}_n$:
since $(Y_n, M_n)$ is independent of $\mathcal{F}_n$ and $Y_n \perp M_n$,
$\mathbb{E}[\exp(i \langle c Y_n, t \rangle) 1_{\{\mathrm{parentIdx}\ n\ (M_n) = j\}} \mid
\mathcal{F}_n] = \frac{1}{n} \phi_K(c \cdot t)$ almost surely. -/
theorem condExp_cexp_inner_mul_indicator_parentIdx
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ} {K : Measure E} {n j : ℕ} (c : ℝ) (t : E)
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : HasLaw (Y n) K P)
    (hj : j ∈ Icc 1 n) (hM_law : HasLaw (M n) (uniformOn (Icc 1 n : Set ℕ)) P) :
    P[(fun ω ↦ cexp (⟪c • Y n ω, t⟫ * I)) *
        {ω' : Ω | parentIdx n (M n ω') = j}.indicator (fun _ ↦ (1 : ℂ)) |
        processSigma Y M n] =ᵐ[P]
      fun _ ↦ ((n : ℝ) : ℂ)⁻¹ * charFun K (c • t) := by
  set I_j : Ω → ℂ := {ω' : Ω | parentIdx n (M n ω') = j}.indicator (fun _ ↦ (1 : ℂ))
  have hmPair_le : MeasurableSpace.comap (fun ω ↦ (Y n ω, M n ω)) inferInstance ≤ mΩ :=
    ((hY_meas n).prodMk (hM_meas n)).comap_le
  have h1 : Measurable (fun y : E ↦ cexp (⟪c • y, t⟫ * I)) := by fun_prop
  have h2 : Measurable (fun m : ℕ ↦ if parentIdx n m = j then (1 : ℂ) else 0) :=
    measurable_of_countable _
  have hprod_meas :
      StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (Y n ω, M n ω)) inferInstance]
        ((fun ω ↦ cexp (⟪c • Y n ω, t⟫ * I)) * I_j) := by
    let g : E × ℕ → ℂ :=
      fun p ↦ cexp (⟪c • p.1, t⟫ * I) * (if parentIdx n p.2 = j then (1 : ℂ) else 0)
    have hg_meas : Measurable g :=
      (h1.comp measurable_fst).mul (h2.comp measurable_snd)
    have hcomp_eq :
        ((fun ω ↦ cexp (⟪c • Y n ω, t⟫ * I)) * I_j) = g ∘ (fun ω ↦ (Y n ω, M n ω)) := by
      ext ω
      simp [g, I_j, Set.indicator_apply]
    rw [hcomp_eq]
    exact hg_meas.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
  have hind : P[(fun ω ↦ cexp (⟪c • Y n ω, t⟫ * I)) * I_j | processSigma Y M n] =ᵐ[P]
      fun _ ↦ ∫ ω, cexp (⟪c • Y n ω, t⟫ * I) * I_j ω ∂P := by
    have : SigmaFinite (P.trim (processSigma_le hY_meas hM_meas n)) := by infer_instance
    exact condExp_indep_eq hmPair_le (processSigma_le hY_meas hM_meas n) hprod_meas
      (indep_pair_processSigma hY_meas hM_meas hY_indep hM_indep hYM_indep n)
  have hset : MeasurableSet {ω' : Ω | parentIdx n (M n ω') = j} :=
    ((measurable_of_countable (parentIdx n)).comp (hM_meas n)) (measurableSet_singleton j)
  have h_indep_YM : IndepFun (fun ω ↦ cexp (⟪c • Y n ω, t⟫ * I)) I_j P := by
    have hI_comp : I_j = (fun m : ℕ ↦ if parentIdx n m = j then (1 : ℂ) else 0) ∘ M n := by
      ext ω
      simp [I_j, Set.indicator_apply]
    rw [hI_comp]
    exact (indepFun_Y_M_at hYM_indep n).comp h1 h2
  have hI_int : ∫ ω, I_j ω ∂P = ((n : ℝ) : ℂ)⁻¹ := by
    have hI_real : I_j = fun ω ↦
        (({ω' : Ω | parentIdx n (M n ω') = j}.indicator (fun _ ↦ (1 : ℝ)) ω : ℝ) : ℂ) := by
      ext ω
      by_cases hω : parentIdx n (M n ω) = j <;> simp [I_j, hω]
    rw [hI_real, integral_complex_ofReal,
      integral_indicator_parentIdx_eq (hM_meas n) hj hM_law, ofReal_inv]
  have hint_eq : ∫ ω, cexp (⟪c • Y n ω, t⟫ * I) * I_j ω ∂P =
      ((n : ℝ) : ℂ)⁻¹ * charFun K (c • t) := by
    rw [h_indep_YM.integral_fun_mul_eq_mul_integral
      ((h1.comp (hY_meas n)).aestronglyMeasurable)
      ((stronglyMeasurable_const.indicator hset).aestronglyMeasurable),
      integral_cexp_inner_smul_of_hasLaw hY_law c t, hI_int, mul_comm]
  filter_upwards [hind] with ω hω
  rw [hω, hint_eq]

omit [SecondCountableTopology E] in
/-- Conditional expectation of $Z_j \cdot \exp(i \langle c Y_n, t \rangle) \cdot
1_{\{\mathrm{parentIdx}\ n\ (M_n) = j\}}$ given $\mathcal{F}_n$, where $Z_j$ is
$\mathcal{F}_n$-strongly measurable and bounded by $1$:
$\mathbb{E}[Z_j \exp(i \langle c Y_n, t \rangle) 1_{\{\mathrm{parentIdx}\ n\ (M_n) = j\}} \mid
\mathcal{F}_n] = \frac{1}{n} Z_j \phi_K(c \cdot t)$ almost surely. -/
theorem condExp_mul_cexp_inner_indicator_parentIdx
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ} {K : Measure E} {n j : ℕ} {Z : Ω → ℂ} (c : ℝ) (t : E)
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : HasLaw (Y n) K P)
    (hj : j ∈ Icc 1 n) (hM_law : HasLaw (M n) (uniformOn (Icc 1 n : Set ℕ)) P)
    (hZ_meas : StronglyMeasurable[processSigma Y M n] Z)
    (hZ_norm : ∀ ω, ‖Z ω‖ ≤ 1) :
    P[Z * ((fun ω ↦ cexp (⟪c • Y n ω, t⟫ * I)) *
        {ω' : Ω | parentIdx n (M n ω') = j}.indicator (fun _ ↦ (1 : ℂ))) |
        processSigma Y M n] =ᵐ[P]
      fun ω ↦ ((n : ℝ) : ℂ)⁻¹ * (Z ω * charFun K (c • t)) := by
  set g : Ω → ℂ := (fun ω ↦ cexp (⟪c • Y n ω, t⟫ * I)) *
    {ω' : Ω | parentIdx n (M n ω') = j}.indicator (fun _ ↦ (1 : ℂ))
  have h1 : Measurable (fun y : E ↦ cexp (⟪c • y, t⟫ * I)) := by fun_prop
  have hset : MeasurableSet {ω' : Ω | parentIdx n (M n ω') = j} :=
    ((measurable_of_countable (parentIdx n)).comp (hM_meas n)) (measurableSet_singleton j)
  have hg_meas : StronglyMeasurable g :=
    (h1.comp (hY_meas n)).stronglyMeasurable.mul (stronglyMeasurable_const.indicator hset)
  have hg_norm : ∀ ω, ‖g ω‖ ≤ 1 := fun ω ↦ by
    simp only [g, Pi.mul_apply, norm_mul]
    have hcexp : ‖cexp (⟪c • Y n ω, t⟫ * I)‖ = 1 := norm_exp_ofReal_mul_I _
    rw [hcexp, one_mul]
    by_cases hω : parentIdx n (M n ω) = j <;> simp [hω]
  have hg_int : Integrable g P :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ hg_norm)
  have hZg_meas : StronglyMeasurable (Z * g) :=
    (hZ_meas.mono (processSigma_le hY_meas hM_meas n)).mul hg_meas
  have hZg_int : Integrable (Z * g) P :=
    Integrable.of_bound hZg_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      simp only [Pi.mul_apply, norm_mul]
      calc ‖Z ω‖ * ‖g ω‖ ≤ 1 * 1 :=
          mul_le_mul (hZ_norm ω) (hg_norm ω) (norm_nonneg _) zero_le_one
        _ = 1 := mul_one 1)
  have hpull := condExp_mul_of_stronglyMeasurable_left_complex hZ_meas hZg_int hg_int
  have hcond := condExp_cexp_inner_mul_indicator_parentIdx c t hY_meas hM_meas
    hY_indep hM_indep hYM_indep hY_law hj hM_law
  filter_upwards [hpull, hcond] with ω hω1 hω2
  simp only [Pi.mul_apply] at hω1
  rw [hω1, hω2]
  ring

end CondExpCharFun

/-! ## Section 3.4: Convergence of KDE characteristic functions -/

section KdeCharFun

variable [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The characteristic function process $\phi_n(t)(\omega) := \phi_{P_n(\omega)}(t)$ of the KDE
predictive measure $P_n$ at frequency $t \in E$ (Section 3.4, lines 216–219). -/
noncomputable def kdeCharFun (K : Measure E) (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (t : E) (n : ℕ) (ω : Ω) : ℂ :=
  charFun (kdePredMeasure K h (kdeProcess h Y M) n ω) t

omit mΩ [BorelSpace E] in
theorem kdeCharFun_def (K : Measure E) (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (t : E) (n : ℕ) (ω : Ω) :
    kdeCharFun K h Y M t n ω = charFun (kdePredMeasure K h (kdeProcess h Y M) n ω) t := by
  rfl

omit mΩ in
/-- Explicit sum representation of $\phi_n(t)$ for $n \ge 1$ (Section 3.4, line 218):
$\phi_n(t) = \frac{1}{n} \sum_{k=1}^n \exp(i \langle X_k, t \rangle) \phi_K(h_n t)$. -/
theorem kdeCharFun_eq (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (t : E) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    kdeCharFun K h Y M t n ω =
      (((n : ℂ)⁻¹) * ∑ k ∈ Icc 1 n, cexp (⟪kdeProcess h Y M k ω, t⟫ * I)) *
        charFun K (h n • t) :=
  charFun_kdePredMeasure_eq_mul K h (kdeProcess h Y M) hn ω t

omit mΩ in
/-- Uniform bound $|\phi_n(t)(\omega)| \le 1$ for all $n \in \mathbb{N}$ and
$\omega \in \Omega$. -/
theorem norm_kdeCharFun_le_one (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (t : E) (n : ℕ) (ω : Ω) :
    ‖kdeCharFun K h Y M t n ω‖ ≤ 1 :=
  norm_charFun_le_one t

omit mΩ in
/-- Adaptedness of $\phi_k(t)$ to $\mathcal{F}_n$ for $k \le n$. -/
theorem stronglyMeasurable_kdeCharFun_processSigma [SecondCountableTopology E]
    (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (t : E) {k n : ℕ} (hkn : k ≤ n) :
    StronglyMeasurable[processSigma Y M n] (kdeCharFun K h Y M t k) := by
  rcases k with _ | k
  · have hzero : kdeCharFun K h Y M t 0 =
        fun _ ↦ charFun (kdeKernelComponent K 0 (h 1)) t := by
      ext ω
      simp [kdeCharFun, kdePredMeasure_def]
    rw [hzero]
    exact stronglyMeasurable_const
  · have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have h_eq : kdeCharFun K h Y M t (k + 1) =
        fun ω ↦ (((k + 1 : ℕ) : ℂ)⁻¹ *
          ∑ j ∈ Icc 1 (k + 1), cexp (⟪kdeProcess h Y M j ω, t⟫ * I)) *
          charFun K (h (k + 1) • t) := by
      ext ω
      exact kdeCharFun_eq K h Y M t hk1 ω
    rw [h_eq]
    refine (stronglyMeasurable_const.mul
      (Finset.stronglyMeasurable_fun_sum (Icc 1 (k + 1)) fun j hj ↦ ?_)).mul
      stronglyMeasurable_const
    have h_cont : Continuous (fun x : E ↦ cexp (⟪x, t⟫ * I)) := by fun_prop
    exact h_cont.comp_stronglyMeasurable
      (stronglyMeasurable_kdeProcess_processSigma h Y M ((mem_Icc.mp hj).2.trans hkn))

/-- Integrability of $\phi_n(t)$ under $P$. -/
theorem integrable_kdeCharFun [SecondCountableTopology E]
    (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (t : E) (n : ℕ) :
    Integrable (kdeCharFun K h Y M t n) P :=
  Integrable.of_bound
    ((stronglyMeasurable_kdeCharFun_processSigma K h Y M t le_rfl).mono
      (processSigma_le hY_meas hM_meas n)).aestronglyMeasurable
    1 (ae_of_all _ (norm_kdeCharFun_le_one K h Y M t n))

omit mΩ [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise decomposition of $\exp(i \langle X_{n+1}(\omega), t \rangle)$ over the parent
selector $\mathrm{parentIdx}\ n\ (M_n(\omega)) \in \{1, \ldots, n\}$. -/
theorem cexp_inner_kdeProcess_succ_eq_sum (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (t : E) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    cexp (⟪kdeProcess h Y M (n + 1) ω, t⟫ * I) =
      ∑ j ∈ Icc 1 n,
        cexp (⟪kdeProcess h Y M j ω, t⟫ * I) *
          (cexp (⟪h n • Y n ω, t⟫ * I) *
            {ω' : Ω | parentIdx n (M n ω') = j}.indicator (fun _ ↦ (1 : ℂ)) ω) := by
  have hj_mem : parentIdx n (M n ω) ∈ Icc 1 n := parentIdx_mem_Icc hn (M n ω)
  rw [Finset.sum_eq_single (parentIdx n (M n ω))]
  · have hmem : ω ∈ {ω' : Ω | parentIdx n (M n ω') = parentIdx n (M n ω)} := rfl
    rw [Set.indicator_of_mem hmem, mul_one, ← Complex.exp_add, ← add_mul,
      ← Complex.ofReal_add, ← inner_add_left, ← kdeProcess_succ h Y M hn ω]
  · intro j _ hj_ne
    have hnotmem : ω ∉ {ω' : Ω | parentIdx n (M n ω') = j} := fun h_eq ↦ hj_ne h_eq.symm
    rw [Set.indicator_of_notMem hnotmem, mul_zero, mul_zero]
  · intro hnot
    exact (hnot hj_mem).elim

/-- Conditional expectation of $\exp(i \langle X_{n+1}, t \rangle)$ given $\mathcal{F}_n$
(Section 3.4, lines 216 and 222):
$\mathbb{E}[\exp(i \langle X_{n+1}, t \rangle) \mid \mathcal{F}_n] = \phi_n(t)$ almost surely
for $n \ge 1$. -/
theorem condExp_cexp_inner_kdeProcess_succ [SecondCountableTopology E]
    (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    (t : E) {n : ℕ} (hn : 1 ≤ n) :
    P[fun ω ↦ cexp (⟪kdeProcess h Y M (n + 1) ω, t⟫ * I) | processSigma Y M n] =ᵐ[P]
      kdeCharFun K h Y M t n := by
  set I_ind : ℕ → Ω → ℂ := fun j ↦
    {ω' : Ω | parentIdx n (M n ω') = j}.indicator (fun _ ↦ (1 : ℂ))
  set Z : ℕ → Ω → ℂ := fun j ω ↦ cexp (⟪kdeProcess h Y M j ω, t⟫ * I)
  set W : Ω → ℂ := fun ω ↦ cexp (⟪h n • Y n ω, t⟫ * I)
  have hdecomp : (fun ω ↦ cexp (⟪kdeProcess h Y M (n + 1) ω, t⟫ * I)) =
      ∑ j ∈ Icc 1 n, Z j * (W * I_ind j) := by
    ext ω
    rw [Finset.sum_apply]
    exact cexp_inner_kdeProcess_succ_eq_sum h Y M t hn ω
  have hZ_meas : ∀ j ∈ Icc 1 n, StronglyMeasurable[processSigma Y M n] (Z j) := fun j hj ↦ by
    have h_cont : Continuous (fun x : E ↦ cexp (⟪x, t⟫ * I)) := by fun_prop
    exact h_cont.comp_stronglyMeasurable
      (stronglyMeasurable_kdeProcess_processSigma h Y M (mem_Icc.mp hj).2)
  have hZ_norm : ∀ j ω, ‖Z j ω‖ ≤ 1 := fun j ω ↦ (norm_exp_ofReal_mul_I _).le
  have hint_term : ∀ j ∈ Icc 1 n, Integrable (Z j * (W * I_ind j)) P := by
    intro j hj
    have h1 : Measurable (fun y : E ↦ cexp (⟪h n • y, t⟫ * I)) := by fun_prop
    have hset : MeasurableSet {ω' : Ω | parentIdx n (M n ω') = j} :=
      ((measurable_of_countable (parentIdx n)).comp (hM_meas n)) (measurableSet_singleton j)
    have h_meas : StronglyMeasurable (Z j * (W * I_ind j)) :=
      ((hZ_meas j hj).mono (processSigma_le hY_meas hM_meas n)).mul
        ((h1.comp (hY_meas n)).stronglyMeasurable.mul (stronglyMeasurable_const.indicator hset))
    refine Integrable.of_bound h_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.mul_apply, norm_mul, W, norm_exp_ofReal_mul_I, one_mul]
    have hI_le : ‖I_ind j ω‖ ≤ 1 := by
      by_cases hω : parentIdx n (M n ω) = j <;> simp [I_ind, hω]
    calc ‖Z j ω‖ * ‖I_ind j ω‖ ≤ 1 * 1 :=
        mul_le_mul (hZ_norm j ω) hI_le (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  rw [hdecomp]
  refine (condExp_finsetSum hint_term (processSigma Y M n)).trans ?_
  have hterm_ae : ∀ j ∈ Icc 1 n,
      P[Z j * (W * I_ind j) | processSigma Y M n] =ᵐ[P]
        fun ω ↦ ((n : ℝ) : ℂ)⁻¹ * (Z j ω * charFun K (h n • t)) := fun j hj ↦
    condExp_mul_cexp_inner_indicator_parentIdx (h n) t hY_meas hM_meas hY_indep hM_indep
      hYM_indep (hY_law n hn) hj (hM_law n hn) (hZ_meas j hj) (hZ_norm j)
  have hterm_all : ∀ᵐ ω ∂P, ∀ j ∈ Icc 1 n,
      P[Z j * (W * I_ind j) | processSigma Y M n] ω =
        ((n : ℝ) : ℂ)⁻¹ * (Z j ω * charFun K (h n • t)) :=
    (ae_ball_iff (Finset.countable_toSet (Icc 1 n))).mpr hterm_ae
  filter_upwards [hterm_all] with ω hω
  rw [Finset.sum_apply]
  calc ∑ j ∈ Icc 1 n, P[Z j * (W * I_ind j) | processSigma Y M n] ω
      = ∑ j ∈ Icc 1 n, ((n : ℝ) : ℂ)⁻¹ * (Z j ω * charFun K (h n • t)) :=
        sum_congr rfl fun j hj ↦ hω j hj
    _ = (((n : ℂ)⁻¹) * ∑ j ∈ Icc 1 n, Z j ω) * charFun K (h n • t) := by
        rw [← mul_sum, ← sum_mul, mul_assoc, Complex.ofReal_natCast]
    _ = kdeCharFun K h Y M t n ω := (kdeCharFun_eq K h Y M t hn ω).symm

/-- Conditional expectation of $\phi_{n+1}(t)$ given $\mathcal{F}_n$ without division by
$\phi_K(h_n t)$ (Section 3.4, line 222):
$\mathbb{E}[\phi_{n+1}(t) \mid \mathcal{F}_n] =
\left(\frac{1}{n+1} \sum_{k=1}^n \exp(i \langle X_k, t \rangle) + \frac{1}{n+1} \phi_n(t)\right)
\phi_K(h_{n+1} t)$ almost surely for $n \ge 1$. -/
theorem condExp_kdeCharFun_succ_raw [SecondCountableTopology E]
    (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    (t : E) {n : ℕ} (hn : 1 ≤ n) :
    P[kdeCharFun K h Y M t (n + 1) | processSigma Y M n] =ᵐ[P]
      fun ω ↦ ((((n : ℂ) + 1)⁻¹) * (∑ k ∈ Icc 1 n, cexp (⟪kdeProcess h Y M k ω, t⟫ * I)) +
        (((n : ℂ) + 1)⁻¹) * kdeCharFun K h Y M t n ω) * charFun K (h (n + 1) • t) := by
  set S_n : Ω → ℂ := fun ω ↦ ∑ k ∈ Icc 1 n, cexp (⟪kdeProcess h Y M k ω, t⟫ * I)
  set Z_next : Ω → ℂ := fun ω ↦ cexp (⟪kdeProcess h Y M (n + 1) ω, t⟫ * I)
  set c_n1 : ℂ := (((n : ℂ) + 1)⁻¹) * charFun K (h (n + 1) • t)
  have hsplit : kdeCharFun K h Y M t (n + 1) = c_n1 • S_n + c_n1 • Z_next := by
    ext ω
    have hn1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    rw [kdeCharFun_eq K h Y M t hn1 ω]
    have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    have hnotmem : n + 1 ∉ Icc 1 n := by simp
    rw [hIcc, sum_insert hnotmem]
    simp only [S_n, Z_next, c_n1, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    ring
  have hS_meas : StronglyMeasurable[processSigma Y M n] S_n := by
    refine Finset.stronglyMeasurable_fun_sum (Icc 1 n) fun k hk ↦ ?_
    have h_cont : Continuous (fun x : E ↦ cexp (⟪x, t⟫ * I)) := by fun_prop
    exact h_cont.comp_stronglyMeasurable
      (stronglyMeasurable_kdeProcess_processSigma h Y M (mem_Icc.mp hk).2)
  have hS_int : Integrable S_n P := by
    refine integrable_finsetSum (Icc 1 n) fun k hk ↦ ?_
    have h_cont : Continuous (fun x : E ↦ cexp (⟪x, t⟫ * I)) := by fun_prop
    have hm : StronglyMeasurable (fun ω ↦ cexp (⟪kdeProcess h Y M k ω, t⟫ * I)) :=
      (h_cont.comp_stronglyMeasurable
        (stronglyMeasurable_kdeProcess_processSigma h Y M (mem_Icc.mp hk).2)).mono
        (processSigma_le hY_meas hM_meas n)
    exact Integrable.of_bound hm.aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ (norm_exp_ofReal_mul_I _).le)
  have hZ_int : Integrable Z_next P := by
    have h_cont : Continuous (fun x : E ↦ cexp (⟪x, t⟫ * I)) := by fun_prop
    have hm : StronglyMeasurable Z_next :=
      (h_cont.comp_stronglyMeasurable
        (stronglyMeasurable_kdeProcess_processSigma h Y M le_rfl)).mono
        (processSigma_le hY_meas hM_meas (n + 1))
    exact Integrable.of_bound hm.aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ (norm_exp_ofReal_mul_I _).le)
  have hS_cond : P[S_n | processSigma Y M n] = S_n :=
    condExp_of_stronglyMeasurable (processSigma_le hY_meas hM_meas n) hS_meas hS_int
  rw [hsplit]
  refine (condExp_add (hS_int.smul c_n1) (hZ_int.smul c_n1) (processSigma Y M n)).trans ?_
  filter_upwards [condExp_smul c_n1 S_n (processSigma Y M n),
    condExp_smul c_n1 Z_next (processSigma Y M n),
    condExp_cexp_inner_kdeProcess_succ K h hY_meas hM_meas hY_indep hM_indep hYM_indep
      hY_law hM_law t hn] with ω hω1 hω2 hω3
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hω1 hω2 ⊢
  rw [hω1, hω2, hS_cond, hω3]
  simp only [c_n1]
  ring

/-- Conditional expectation of $\phi_{n+1}(t)$ given $\mathcal{F}_n$ when $\phi_K(h_n t) \ne 0$
(Section 3.4, lines 223–225 and 232):
$\mathbb{E}[\phi_{n+1}(t) \mid \mathcal{F}_n] = b_n(t) \phi_n(t)$ almost surely. -/
theorem condExp_kdeCharFun_succ [SecondCountableTopology E]
    (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    (t : E) {n : ℕ} (hn : 1 ≤ n) (hchar_ne : charFun K (h n • t) ≠ 0) :
    P[kdeCharFun K h Y M t (n + 1) | processSigma Y M n] =ᵐ[P]
      fun ω ↦ kdeTransitionFactor K h t n * kdeCharFun K h Y M t n ω := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (by positivity : (n : ℝ) + 1 ≠ 0)
  filter_upwards [condExp_kdeCharFun_succ_raw K h hY_meas hM_meas hY_indep hM_indep
    hYM_indep hY_law hM_law t hn] with ω hω
  rw [hω, kdeCharFun_eq K h Y M t hn ω, kdeTransitionFactor_def, kdeFactor_def]
  set S_sum : ℂ := ∑ k ∈ Icc 1 n, cexp (⟪kdeProcess h Y M k ω, t⟫ * I)
  field_simp [hchar_ne, hn_ne, hn1_ne]
  ring

/-- The rescaled characteristic function martingale $S_n(t)(\omega) := c_n(t) \phi_n(t)(\omega)$
for the KDE process (Section 3.4, line 233). -/
noncomputable def kdeMartingale (K : Measure E) (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (t : E) (n : ℕ) (ω : Ω) : ℂ :=
  kdeMultiplier K h t n * kdeCharFun K h Y M t n ω

omit mΩ [BorelSpace E] in
theorem kdeMartingale_def (K : Measure E) (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (t : E) (n : ℕ) (ω : Ω) :
    kdeMartingale K h Y M t n ω = kdeMultiplier K h t n * kdeCharFun K h Y M t n ω := by
  rfl

omit mΩ in
/-- Norm bound $|S_n(t)(\omega)| \le |c_n(t)|$ (Section 3.4, line 237). -/
theorem norm_kdeMartingale_le (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (t : E) (n : ℕ) (ω : Ω) :
    ‖kdeMartingale K h Y M t n ω‖ ≤ ‖kdeMultiplier K h t n‖ := by
  rw [kdeMartingale, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_kdeCharFun_le_one K h Y M t n ω)

/-- One-step martingale relation $\mathbb{E}[S_{n+1}(t) \mid \mathcal{F}_n] = S_n(t)$ almost
surely for $n \ge N$, where $\phi_K(h_k t) \ne 0$ for $k \in \{n, n+1\}$
(Section 3.4, lines 234–236). -/
theorem condExp_kdeMartingale_succ [SecondCountableTopology E]
    (K : Measure E) [IsProbabilityMeasure K] {h : ℕ → ℝ} {C δ : ℝ}
    (hδ : 0 < δ)
    (hh_nonneg : ∀ n, 1 ≤ n → 0 ≤ h n)
    (hh_le : ∀ n, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-δ))
    (hK_int : Integrable (fun x : E ↦ ‖x‖) K)
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    (t : E) {n : ℕ} (hn : 1 ≤ n)
    (hchar_n : charFun K (h n • t) ≠ 0) (hchar_n1 : charFun K (h (n + 1) • t) ≠ 0) :
    P[kdeMartingale K h Y M t (n + 1) | processSigma Y M n] =ᵐ[P]
      kdeMartingale K h Y M t n := by
  have hh_abs := abs_bandwidth_le_of_nonneg_of_le hh_nonneg hh_le
  have hsmul : kdeMartingale K h Y M t (n + 1) =
      kdeMultiplier K h t (n + 1) • kdeCharFun K h Y M t (n + 1) := rfl
  rw [hsmul]
  filter_upwards [condExp_smul (kdeMultiplier K h t (n + 1))
      (kdeCharFun K h Y M t (n + 1)) (processSigma Y M n),
    condExp_kdeCharFun_succ K h hY_meas hM_meas hY_indep hM_indep hYM_indep
      hY_law hM_law t hn hchar_n] with ω hω1 hω2
  simp only [Pi.smul_apply, smul_eq_mul] at hω1
  rw [hω1, hω2, ← mul_assoc,
    kdeMultiplier_succ_mul_transitionFactor K hK_int hδ hh_abs t hchar_n1, kdeMartingale]

/-- Starting at step $N \ge 1$ (where $\phi_K(h_n t) \ne 0$ for all $n \ge N$), the shifted
sequence $m \mapsto S_{N+m}(t)$ is a martingale with respect to $\mathcal{F}_{N+m}$
(Section 3.4, lines 233–236). -/
theorem martingale_shifted_kdeMartingale [SecondCountableTopology E]
    (K : Measure E) [IsProbabilityMeasure K] {h : ℕ → ℝ} {C δ : ℝ}
    (hδ : 0 < δ)
    (hh_nonneg : ∀ n, 1 ≤ n → 0 ≤ h n)
    (hh_le : ∀ n, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-δ))
    (hK_int : Integrable (fun x : E ↦ ‖x‖) K)
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    (t : E) {N : ℕ} (hN : 1 ≤ N)
    (hchar : ∀ n, N ≤ n → charFun K (h n • t) ≠ 0) :
    Martingale (fun m ↦ kdeMartingale K h Y M t (N + m))
      (shiftedProcessFiltration hY_meas hM_meas N) P := by
  have hadp : StronglyAdapted (shiftedProcessFiltration hY_meas hM_meas N)
      (fun m ↦ kdeMartingale K h Y M t (N + m)) := fun m ↦ by
    rw [shiftedProcessFiltration_apply]
    exact stronglyMeasurable_const.mul
      (stronglyMeasurable_kdeCharFun_processSigma K h Y M t le_rfl)
  have hint : ∀ m, Integrable (kdeMartingale K h Y M t (N + m)) P := fun m ↦
    (integrable_kdeCharFun K h hY_meas hM_meas t (N + m)).const_mul _
  refine martingale_nat hadp hint fun m ↦ ?_
  have hNm : 1 ≤ N + m := le_trans hN (Nat.le_add_right N m)
  have h1 : charFun K (h (N + m) • t) ≠ 0 := hchar (N + m) (Nat.le_add_right N m)
  have h2 : charFun K (h (N + m + 1) • t) ≠ 0 :=
    hchar (N + m + 1) (Nat.le_add_right N (m + 1))
  simpa only [Nat.add_assoc, shiftedProcessFiltration_apply] using
    (condExp_kdeMartingale_succ K hδ hh_nonneg hh_le hK_int
      hY_meas hM_meas hY_indep hM_indep hYM_indep hY_law hM_law t hNm h1 h2).symm

/-- Almost-sure convergence of $S_n(t)$ and $\phi_n(t)$ to a common random limit $S(t)(\omega)$
for each frequency $t \in E$ (Section 3.4, lines 237–238). -/
theorem ae_tendsto_kdeCharFun [SecondCountableTopology E]
    (K : Measure E) [IsProbabilityMeasure K] {h : ℕ → ℝ} {C δ : ℝ}
    (hδ : 0 < δ)
    (hh_nonneg : ∀ n, 1 ≤ n → 0 ≤ h n)
    (hh_le : ∀ n, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-δ))
    (hK_int : Integrable (fun x : E ↦ ‖x‖) K)
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    (t : E) :
    ∀ᵐ ω ∂P, ∃ S : ℂ,
      Tendsto (fun n ↦ kdeMartingale K h Y M t n ω) atTop (𝓝 S) ∧
      Tendsto (fun n ↦ kdeCharFun K h Y M t n ω) atTop (𝓝 S) := by
  have hh_abs := abs_bandwidth_le_of_nonneg_of_le hh_nonneg hh_le
  obtain ⟨N, hN2, hN_props⟩ := exists_kdeMultiplier_ne_zero K hK_int hδ hh_abs t
  have hN1 : 1 ≤ N := by omega
  have hchar : ∀ n, N ≤ n → charFun K (h n • t) ≠ 0 := fun n hn ↦ (hN_props n hn).1
  have hmult_ne : ∀ n, N ≤ n → kdeMultiplier K h t n ≠ 0 := fun n hn ↦ (hN_props n hn).2.2.1
  have hmart := martingale_shifted_kdeMartingale K hδ hh_nonneg hh_le hK_int
    hY_meas hM_meas hY_indep hM_indep hYM_indep hY_law hM_law t hN1 hchar
  have hmart_le : ∀ m ω, ‖kdeMartingale K h Y M t (N + m) ω‖ ≤ 2 := fun m ω ↦
    (norm_kdeMartingale_le K h Y M t (N + m) ω).trans
      (hN_props (N + m) (Nat.le_add_right N m)).2.2.2
  filter_upwards [Martingale.ae_tendsto_of_norm_le hmart hmart_le]
    with ω ⟨S, hS_shift⟩
  have hS : Tendsto (fun n ↦ kdeMartingale K h Y M t n ω) atTop (𝓝 S) := by
    refine (tendsto_add_atTop_iff_nat N).mp ?_
    simpa only [Nat.add_comm] using hS_shift
  refine ⟨S, hS, ?_⟩
  have hc_one : Tendsto (kdeMultiplier K h t) atTop (𝓝 1) :=
    tendsto_kdeMultiplier_one K hK_int hδ hh_abs t
  have hdiv : Tendsto (fun n ↦ kdeMartingale K h Y M t n ω / kdeMultiplier K h t n)
      atTop (𝓝 (S / 1)) := hS.div hc_one one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [kdeMartingale, mul_div_cancel_left₀ _ (hmult_ne n hn)]

/-- The limiting random probability measure $P(\omega)$ of the KDE predictive process
$P_n(\omega)$, equal to the weak limit of `kdePredProbMeasure K h (kdeProcess h Y M) n ω`
whenever it converges and defaulting to `kdePredProbMeasure K h (kdeProcess h Y M) 0 ω` otherwise
(Section 2 Theorem 1 `\label{thm-kde-conv}` and Section 3.4, line 239). -/
noncomputable def kdeLimitProbMeasure (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (ω : Ω) : ProbabilityMeasure E := by
  classical
  exact if h_conv : ∃ μ₀ : ProbabilityMeasure E,
      Tendsto (fun n ↦ kdePredProbMeasure K h (kdeProcess h Y M) n ω) atTop (𝓝 μ₀)
  then h_conv.choose
  else kdePredProbMeasure K h (kdeProcess h Y M) 0 ω

omit mΩ in
/-- Whenever `kdePredProbMeasure K h (kdeProcess h Y M) n ω` converges weakly to `μ₀`,
`kdeLimitProbMeasure K h Y M ω = μ₀`. -/
theorem kdeLimitProbMeasure_eq_of_tendsto (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) {ω : Ω} {μ₀ : ProbabilityMeasure E}
    (hμ₀ : Tendsto (fun n ↦ kdePredProbMeasure K h (kdeProcess h Y M) n ω) atTop (𝓝 μ₀)) :
    kdeLimitProbMeasure K h Y M ω = μ₀ := by
  unfold kdeLimitProbMeasure
  split_ifs with h_conv
  · exact tendsto_nhds_unique h_conv.choose_spec hμ₀
  · exact (h_conv ⟨μ₀, hμ₀⟩).elim

omit mΩ in
/-- Whenever `kdePredProbMeasure K h (kdeProcess h Y M) n ω` does not converge weakly,
`kdeLimitProbMeasure K h Y M ω = kdePredProbMeasure K h (kdeProcess h Y M) 0 ω`. -/
theorem kdeLimitProbMeasure_eq_of_not_exists_tendsto (K : Measure E) [IsProbabilityMeasure K]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) {ω : Ω}
    (hnot : ¬ ∃ μ₀ : ProbabilityMeasure E,
      Tendsto (fun n ↦ kdePredProbMeasure K h (kdeProcess h Y M) n ω) atTop (𝓝 μ₀)) :
    kdeLimitProbMeasure K h Y M ω = kdePredProbMeasure K h (kdeProcess h Y M) 0 ω := by
  unfold kdeLimitProbMeasure
  split_ifs with h_conv
  · exact (hnot h_conv).elim
  · rfl

/-- The underlying limiting random measure $P(\omega) : \mathrm{Measure}\ E$ of the KDE
predictive process. -/
@[expose] noncomputable def kdeLimitMeasure (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (ω : Ω) : Measure E :=
  (kdeLimitProbMeasure K h Y M ω : Measure E)

omit mΩ in
theorem kdeLimitMeasure_def (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (ω : Ω) :
    kdeLimitMeasure K h Y M ω = (kdeLimitProbMeasure K h Y M ω : Measure E) := rfl

instance isProbabilityMeasure_kdeLimitMeasure (K : Measure E) [IsProbabilityMeasure K]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (ω : Ω) :
    IsProbabilityMeasure (kdeLimitMeasure K h Y M ω) :=
  (kdeLimitProbMeasure K h Y M ω).prop

variable [FiniteDimensional ℝ E]

/-- Power-decay bandwidth tightness for the KDE predictive measures:
under $0 \le h_n \le C n^{-\delta}$ ($\delta > 0$) and $\mathbb{E}[\|Y_1\|] < \infty$,
almost surely $\{P_n(\omega)\}_{n \in \mathbb{N}}$ is tight (without requiring monotonicity of
$h_n$). -/
theorem ae_isTightMeasureSet_kdePredMeasure_of_le_mul_rpow_neg
    (K : Measure E) [IsProbabilityMeasure K] {h : ℕ → ℝ} {C δ : ℝ}
    (hδ : 0 < δ)
    (hh_nonneg : ∀ n, 1 ≤ n → 0 ≤ h n)
    (hh_le : ∀ n, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-δ))
    (hK_int : Integrable (fun x : E ↦ ‖x‖) K)
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P) :
    ∀ᵐ ω ∂P, IsTightMeasureSet
      (Set.range (fun n ↦ kdePredMeasure K h (kdeProcess h Y M) n ω)) := by
  have hh_abs := abs_bandwidth_le_of_nonneg_of_le hh_nonneg hh_le
  have hh_zero : Tendsto h atTop (𝓝 0) := tendsto_bandwidth_zero hδ hh_abs
  have hh_sum : Summable (fun n : ℕ ↦ h n / (n : ℝ)) :=
    summable_div_nat_of_le_mul_rpow_neg hδ hh_nonneg hh_le
  have hae := ae_tendsto_kdeAvgBoundProcess hh_nonneg hh_sum hY_meas hM_meas
    hY_indep hM_indep hYM_indep hY_law hM_law hK_int
  filter_upwards [hae] with ω ⟨S, _, _, hJ_lim⟩
  have ha_lim : Tendsto (fun n ↦ kdeAvgBoundProcess h Y M n ω + h n * ∫ y, ‖y‖ ∂K)
      atTop (𝓝 S) := by
    simpa using hJ_lim.add (hh_zero.mul_const (∫ y, ‖y‖ ∂K))
  have ha_nonneg : ∀ n, 1 ≤ n →
      0 ≤ kdeAvgBoundProcess h Y M n ω + h n * ∫ y, ‖y‖ ∂K := fun n hn ↦
    add_nonneg (kdeAvgBoundProcess_nonneg hh_nonneg Y M n ω)
      (mul_nonneg (hh_nonneg n hn) (integral_nonneg fun _ ↦ norm_nonneg _))
  exact isTightMeasureSet_range_of_measureReal_norm_gt_le
    (fun n ↦ kdePredMeasure K h (kdeProcess h Y M) n ω)
    ha_nonneg ha_lim
    (fun n hn r hr ↦ measureReal_kdePredMeasure_norm_gt_le K hK_int hh_nonneg Y M hn ω hr)

/-- **Theorem 1, Part 1** (`\label{thm-kde-conv}`, Section 2 line 147 and Section 3.4 line 239):
Suppose $0 < h_n \le C n^{-\delta}$ for some $C, \delta > 0$ and $\mathbb{E}[\|Y_1\|] < \infty$.
Then almost surely $P_n$ converges weakly to the random probability measure
`kdeLimitProbMeasure K h Y M`. -/
theorem ae_tendsto_kdePredProbMeasure
    (K : Measure E) [IsProbabilityMeasure K] {h : ℕ → ℝ} {C δ : ℝ}
    (hδ : 0 < δ)
    (hh_pos : ∀ n, 1 ≤ n → 0 < h n)
    (hh_le : ∀ n, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-δ))
    (hK_int : Integrable (fun x : E ↦ ‖x‖) K)
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ kdePredProbMeasure K h (kdeProcess h Y M) n ω) atTop
      (𝓝 (kdeLimitProbMeasure K h Y M ω)) := by
  have hh_nonneg : ∀ n, 1 ≤ n → 0 ≤ h n := fun n hn ↦ (hh_pos n hn).le
  have h_tight : ∀ᵐ ω ∂P, IsTightMeasureSet
      (Set.range fun n : ℕ ↦ (kdePredProbMeasure K h (kdeProcess h Y M) n ω : Measure E)) :=
    ae_isTightMeasureSet_kdePredMeasure_of_le_mul_rpow_neg K hδ hh_nonneg hh_le hK_int
      hY_meas hM_meas hY_indep hM_indep hYM_indep hY_law hM_law
  have h_char : ∀ t : E, ∀ᵐ ω ∂P,
      ∃ z : ℂ,
        Tendsto (fun n : ℕ ↦
            charFun (kdePredProbMeasure K h (kdeProcess h Y M) n ω : Measure E) t)
          atTop (𝓝 z) := fun t ↦ by
    filter_upwards [ae_tendsto_kdeCharFun K hδ hh_nonneg hh_le hK_int
      hY_meas hM_meas hY_indep hM_indep hYM_indep hY_law hM_law t] with ω ⟨S, _, hS⟩
    exact ⟨S, hS⟩
  filter_upwards [ae_exists_tendsto_of_isTightMeasureSet_of_ae_tendsto_charFun h_tight h_char]
    with ω ⟨μ₀, hμ₀⟩
  rwa [kdeLimitProbMeasure_eq_of_tendsto K h Y M hμ₀]

end KdeCharFun

end Papers.arxiv_2605_14008
