module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Attila Lovas and Marcell Tukora,
"Robust Nonparametric Methods for α-Mixing Sequences via Median-of-Means",
arXiv:2610.15974 (v1), https://arxiv.org/abs/2610.15974. Original paper copyright
(c) 2026 Attila Lovas and Marcell Tukora, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Cdf.Basic
public import PaperLib.Probability.Decision.RiskMeasure
public import Papers.arxiv_2610_15974.Defs
public import Papers.arxiv_2610_15974.RockafellarUryasev
public import Papers.arxiv_2610_15974.ValueAtRisk

import Papers.arxiv_2610_15974.MoMProcess
import Papers.arxiv_2610_15974.SingleBlockBounds

/-!
# Robust Median-of-Means Value-at-Risk and Conditional Value-at-Risk Estimation

This module formalizes the robust nonparametric estimation of Value-at-Risk ($\mathrm{VaR}_\alpha$)
and Conditional Value-at-Risk / Expected Shortfall ($\mathrm{CVaR}_\alpha$) for $\alpha$-mixing
loss sequences under adversarial block contamination in `arXiv:2610.15974v1`:

1. **Empirical block CDF, Median-of-Means CDF, and MoM Value-at-Risk**:
   `Papers.«arxiv-2610.15974».blockEmpCdf`, `Papers.«arxiv-2610.15974».momCdf`, monotonicity,
   right-continuity,
   finite-sample support vanishing/saturation, and `ProbabilityTheory.IsCdf` instance/witness
   `Papers.«arxiv-2610.15974».isCdf_momCdf`; `Papers.«arxiv-2610.15974».momVaR` as the generalized
   inverse
   `genInvCdf (momCdf K B X · ω) α`; automatic positivity of the lower quantile gap
   `cdf (μ.map Y) (rvValueAtRisk μ α Y - ε) < α`; and both the Rio exponential-plus-mixing
   and Chebyshev polynomial deviation bounds for `momVaR` under adversarial block contamination
   without moment assumptions.
2. **Rockafellar–Uryasev subgradient bracketing**: two-sided excess-objective inequalities around
   any $\alpha$-quantile $\xi$ satisfying $\nu(-\infty, \xi) \le \alpha \le F(\xi)$, attainment of
   `expectedShortfall` on any compact interval $[a, b]$ containing `valueAtRisk`, and quadratic
   local error bounds under Lipschitz-at-quantile cumulative distribution assumptions.
3. **Empirical MoM-CVaR and Bahadur-type plug-in MoM-CVaR**: the continuous empirical MoM
   Rockafellar–Uryasev objective `Papers.«arxiv-2610.15974».momRUObj`, the constrained minimizer
   `Papers.«arxiv-2610.15974».momCVaR` over $[a, b]$, the covering-and-truncation single-block bound
   `Papers.«arxiv-2610.15974».cvarBlockBound`, Rio concentration for `momCVaR` under $L^1$ losses
   (plus the
   $L^r$ heavy-tail moment bound), and the Bahadur-type plug-in estimator
   `Papers.«arxiv-2610.15974».bahadurMomCVaR` for both arbitrary pilot quantile estimators and
   `momVaR`.

## Main declarations

* `Papers.«arxiv-2610.15974».blockEmpCdf`, `Papers.«arxiv-2610.15974».momCdf`,
  `Papers.«arxiv-2610.15974».isCdf_momCdf`:
  empirical block distribution function, Median-of-Means distribution function, and its
  `ProbabilityTheory.IsCdf` instance/witness.
* `Papers.«arxiv-2610.15974».momVaR`, `Papers.«arxiv-2610.15974».cdf_rvValueAtRisk_sub_lt`,
  `Papers.«arxiv-2610.15974».varBlockBound`,
  `Papers.«arxiv-2610.15974».measureReal_momVaR_sub_gt_le_rio`,
  `Papers.«arxiv-2610.15974».measureReal_momVaR_sub_gt_le_chebyshev`: Median-of-Means Value-at-Risk
  estimator, automatic strict lower quantile gap, single-block indicator bound, and Rio and
  Chebyshev concentration bounds under block contamination.
* `Papers.«arxiv-2610.15974».rockafellarUryasevObj_sub_bounds`,
  `Papers.«arxiv-2610.15974».isAlphaQuantile_valueAtRisk`,
  `Papers.«arxiv-2610.15974».rockafellarUryasevObj_eq_expectedShortfall_of_isAlphaQuantile`,
  `Papers.«arxiv-2610.15974».sInf_rockafellarUryasevObj_Icc_eq_expectedShortfall`,
  `Papers.«arxiv-2610.15974».rockafellarUryasevObj_sub_valueAtRisk_le_sq`: Rockafellar–Uryasev
  subgradient
  bracketing, compact-interval attainment, and quadratic local excess bounds (together with random
  variable specializations).
* `Papers.«arxiv-2610.15974».momRUObj`, `Papers.«arxiv-2610.15974».continuous_momRUObj`,
  `Papers.«arxiv-2610.15974».momCVaR`,
  `Papers.«arxiv-2610.15974».exists_mem_Icc_momRUObj_eq_momCVaR`,
  `Papers.«arxiv-2610.15974».cvarBlockBound`,
  `Papers.«arxiv-2610.15974».measureReal_iSup_momRUObj_sub_ge_le_rio`,
  `Papers.«arxiv-2610.15974».measureReal_momCVaR_sub_ge_le_rio`,
  `Papers.«arxiv-2610.15974».integral_posPart_abs_add_sub_le_rpow`: empirical MoM
  Rockafellar–Uryasev
  process, constrained MoM-CVaR estimator, covering-and-truncation Rio concentration, and $L^r$
  tail moment bound.
* `Papers.«arxiv-2610.15974».bahadurMomCVaR`,
  `Papers.«arxiv-2610.15974».measureReal_plugInMomCVaR_sub_ge_le_rio`,
  `Papers.«arxiv-2610.15974».measureReal_bahadurMomCVaR_sub_ge_le_rio`,
  `Papers.«arxiv-2610.15974».measureReal_bahadurMomCVaR_sub_ge_le_three_rioBound`: Bahadur-type
  plug-in
  MoM-CVaR estimator and its Rio concentration bounds for general pilots and `momVaR`.

## Source correspondence

Corresponds to `MoM.tex` (`arXiv:2610.15974v1`):
* `\label{sec:VaR}`, lines 888–894: `Papers.«arxiv-2610.15974».blockEmpCdf`,
  `Papers.«arxiv-2610.15974».momCdf`,
  `Papers.«arxiv-2610.15974».monotone_momCdf`,
  `Papers.«arxiv-2610.15974».continuousWithinAt_Ici_momCdf`,
  `Papers.«arxiv-2610.15974».momCdf_eq_zero_of_forall_lt`,
  `Papers.«arxiv-2610.15974».momCdf_eq_one_of_forall_le`,
  `Papers.«arxiv-2610.15974».instIsCdfMomCdf`, `Papers.«arxiv-2610.15974».isCdf_momCdf`,
  `Papers.«arxiv-2610.15974».momVaR`.
* `\label{thm:VaR}`, line 895: `Papers.«arxiv-2610.15974».cdf_rvValueAtRisk_sub_lt`,
  `Papers.«arxiv-2610.15974».varBlockBound`,
  `Papers.«arxiv-2610.15974».measureReal_momVaR_sub_gt_le_rio`,
  `Papers.«arxiv-2610.15974».measureReal_momVaR_sub_gt_le_chebyshev`.
* `\label{lem:RU}`, line 929: `Papers.«arxiv-2610.15974».rockafellarUryasevObj_sub_bounds`,
  `Papers.«arxiv-2610.15974».isAlphaQuantile_valueAtRisk`,
  `Papers.«arxiv-2610.15974».rockafellarUryasevObj_eq_expectedShortfall_of_isAlphaQuantile`,
  `Papers.«arxiv-2610.15974».sInf_rockafellarUryasevObj_Icc_eq_expectedShortfall`,
  `Papers.«arxiv-2610.15974».rockafellarUryasevObj_sub_valueAtRisk_le_sq`,
  `Papers.«arxiv-2610.15974».rockafellarUryasevObj_map_sub_rvExpectedShortfall_bounds`,
  `Papers.«arxiv-2610.15974».sInf_rockafellarUryasevObj_map_Icc_eq_rvExpectedShortfall`,
  `Papers.«arxiv-2610.15974».rockafellarUryasevObj_map_sub_rvExpectedShortfall_le_sq`.
* `\label{thm:CVaR}`, lines 955–970: `Papers.«arxiv-2610.15974».momRUObj`,
  `Papers.«arxiv-2610.15974».continuous_momRUObj`, `Papers.«arxiv-2610.15974».momCVaR`,
  `Papers.«arxiv-2610.15974».exists_mem_Icc_momRUObj_eq_momCVaR`,
  `Papers.«arxiv-2610.15974».cvarBlockBound`,
  `Papers.«arxiv-2610.15974».measureReal_iSup_momRUObj_sub_ge_le_rio`,
  `Papers.«arxiv-2610.15974».measureReal_momCVaR_sub_ge_le_rio`,
  `Papers.«arxiv-2610.15974».integral_posPart_abs_add_sub_le_rpow`.
* `\label{thm:Bahadur}`, line 980: `Papers.«arxiv-2610.15974».bahadurMomCVaR`,
  `Papers.«arxiv-2610.15974».measureReal_plugInMomCVaR_sub_ge_le_rio`,
  `Papers.«arxiv-2610.15974».measureReal_bahadurMomCVaR_sub_ge_le_rio`,
  `Papers.«arxiv-2610.15974».measureReal_bahadurMomCVaR_sub_ge_le_three_rioBound`.

-/

@[expose] public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_15974

open ProbabilityTheory

section EmpiricalMoMCVaR

/-- Empirical Median-of-Means Rockafellar–Uryasev objective
$\hat{G}(c)(\omega) = c + (1 - \alpha)^{-1} \mathrm{med}_{l < K} \bigl(B^{-1} \sum_{j=1}^B
(X_{lB+j}(\omega) - c)_+\bigr)$, defined with the lower sample median. -/
noncomputable def momRUObj {Ω : Type*} (K : ℕ) [NeZero K] (B : ℕ) (α : ℝ) (X : ℕ → Ω → ℝ)
    (c : ℝ) (ω : Ω) : ℝ :=
  c + (1 - α)⁻¹ * lowerSampleMedian (fun l : Fin K ↦
    (B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, max (X (l.1 * B + j) ω - c) 0)

/-- Definitional equality for `Papers.«arxiv-2610.15974».momRUObj`. -/
lemma momRUObj_def {Ω : Type*} (K : ℕ) [NeZero K] (B : ℕ) (α : ℝ) (X : ℕ → Ω → ℝ) :
    momRUObj K B α X = fun c ω ↦
      c + (1 - α)⁻¹ * lowerSampleMedian (fun l : Fin K ↦
        (B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, max (X (l.1 * B + j) ω - c) 0) :=
  rfl

@[simp, grind =]
lemma momRUObj_apply {Ω : Type*} (K : ℕ) [NeZero K] (B : ℕ) (α : ℝ) (X : ℕ → Ω → ℝ) (c : ℝ)
    (ω : Ω) :
    momRUObj K B α X c ω =
      c + (1 - α)⁻¹ * lowerSampleMedian (fun l : Fin K ↦
        (B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, max (X (l.1 * B + j) ω - c) 0) :=
  rfl

/-- Continuity of `c ↦ momRUObj K B α X c ω` on `ℝ` for every `X` and `ω`. -/
@[fun_prop]
theorem continuous_momRUObj {Ω : Type*} (K : ℕ) [NeZero K] (B : ℕ) (α : ℝ) (X : ℕ → Ω → ℝ)
    (ω : Ω) :
    Continuous (fun c ↦ momRUObj K B α X c ω) := by
  simp only [momRUObj_apply]
  fun_prop

/-- Constrained empirical Median-of-Means Expected Shortfall (CVaR) estimator
$\widehat{\mathrm{CVaR}}_\alpha(\omega) = \inf_{c \in [a, b]} \hat{G}(c)(\omega)$. -/
noncomputable def momCVaR {Ω : Type*} (K : ℕ) [NeZero K] (B : ℕ) (α a b : ℝ) (X : ℕ → Ω → ℝ)
    (ω : Ω) : ℝ :=
  sInf ((fun c ↦ momRUObj K B α X c ω) '' Set.Icc a b)

/-- Definitional equality for `Papers.«arxiv-2610.15974».momCVaR`. -/
lemma momCVaR_def {Ω : Type*} (K : ℕ) [NeZero K] (B : ℕ) (α a b : ℝ) (X : ℕ → Ω → ℝ) :
    momCVaR K B α a b X = fun ω ↦ sInf ((fun c ↦ momRUObj K B α X c ω) '' Set.Icc a b) :=
  rfl

@[simp, grind =]
lemma momCVaR_apply {Ω : Type*} (K : ℕ) [NeZero K] (B : ℕ) (α a b : ℝ) (X : ℕ → Ω → ℝ)
    (ω : Ω) :
    momCVaR K B α a b X ω = sInf ((fun c ↦ momRUObj K B α X c ω) '' Set.Icc a b) :=
  rfl

/-- Attainment of the minimum defining `momCVaR K B α a b X ω` on the compact interval `[a, b]`
whenever `a ≤ b`. -/
theorem exists_mem_Icc_momRUObj_eq_momCVaR {Ω : Type*} (K : ℕ) [NeZero K] (B : ℕ) (α : ℝ)
    {a b : ℝ} (hab : a ≤ b) (X : ℕ → Ω → ℝ) (ω : Ω) :
    ∃ c ∈ Set.Icc a b, momRUObj K B α X c ω = momCVaR K B α a b X ω := by
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab
  obtain ⟨c, hc, hmin⟩ := isCompact_Icc.exists_isMinOn hne
    (continuous_momRUObj K B α X ω).continuousOn
  refine ⟨c, hc, ?_⟩
  rw [momCVaR_apply]
  have hmem : momRUObj K B α X c ω ∈ (fun c' ↦ momRUObj K B α X c' ω) '' Set.Icc a b :=
    ⟨c, hc, rfl⟩
  have hlb : ∀ y ∈ (fun c' ↦ momRUObj K B α X c' ω) '' Set.Icc a b,
      momRUObj K B α X c ω ≤ y := by
    rintro y ⟨c', hc', rfl⟩
    exact hmin hc'
  exact le_antisymm (le_csInf ⟨_, hmem⟩ hlb) (csInf_le ⟨_, hlb⟩ hmem)

/-- Single-block covering-and-truncation bound
$\varepsilon^{\mathrm{CV}}_{\delta, B} = (N + 1) \bigl[\frac{16 M^2 (1 + 8 A_B)}{B \delta^2} +
\frac{8 \, \mathbb{E}(|X_0| + \max(|a|, |b|) - M)_+}{\delta}\bigr]$ for the empirical MoM-CVaR
process over `[a, b]`. -/
noncomputable def cvarBlockBound {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (μ : Measure Ω)
    (N B : ℕ) (a b M δ : ℝ) : ℝ :=
  ((N : ℝ) + 1) * (16 * M ^ 2 * (1 + 8 * partialMixingSum X μ B) / ((B : ℝ) * δ ^ 2) +
    8 * (∫ ω, max (0 : ℝ) (|X 0 ω| + max |a| |b| - M) ∂μ) / δ)

/-- Definitional equality for `Papers.«arxiv-2610.15974».cvarBlockBound`. -/
lemma cvarBlockBound_def {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (μ : Measure Ω)
    (N B : ℕ) :
    cvarBlockBound X μ N B = fun a b M δ ↦
      ((N : ℝ) + 1) * (16 * M ^ 2 * (1 + 8 * partialMixingSum X μ B) / ((B : ℝ) * δ ^ 2) +
        8 * (∫ ω, max (0 : ℝ) (|X 0 ω| + max |a| |b| - M) ∂μ) / δ) :=
  rfl

@[simp, grind =]
lemma cvarBlockBound_apply {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (μ : Measure Ω)
    (N B : ℕ) (a b M δ : ℝ) :
    cvarBlockBound X μ N B a b M δ =
      ((N : ℝ) + 1) * (16 * M ^ 2 * (1 + 8 * partialMixingSum X μ B) / ((B : ℝ) * δ ^ 2) +
        8 * (∫ ω, max (0 : ℝ) (|X 0 ω| + max |a| |b| - M) ∂μ) / δ) :=
  rfl

private lemma coveringNumber_Icc_grid_toNat_le {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) :
    (Metric.coveringNumber (((b - a) / (N : ℝ)).toNNReal) (Set.Icc a b)).toNat ≤ N + 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set η : ℝ := (b - a) / (N : ℝ)
  have hη_pos : 0 < η := div_pos (sub_pos.mpr hab) hN_pos
  let g : Fin (N + 1) → ℝ := fun k ↦ a + (k.1 : ℝ) * (b - a) / (N : ℝ)
  let G : Finset ℝ := Finset.univ.image g
  have hG_sub : (G : Set ℝ) ⊆ Set.Icc a b := by
    intro y hy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨k, _, rfl⟩
    have hk_le : (k.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp k.2
    have hlo : 0 ≤ (k.1 : ℝ) * (b - a) / (N : ℝ) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_pos.mpr hab).le) hN_pos.le
    have hhi : (k.1 : ℝ) * (b - a) / (N : ℝ) ≤ b - a := by
      rw [div_le_iff₀ hN_pos]
      exact (mul_le_mul_of_nonneg_right hk_le (sub_pos.mpr hab).le).trans_eq (mul_comm _ _)
    exact ⟨by dsimp [g]; linarith, by dsimp [g]; linarith⟩
  have hG_cov : Metric.IsCover η.toNNReal (Set.Icc a b) (G : Set ℝ) := by
    intro x ⟨hxa, hxb⟩
    let idx : ℕ := min N ⌊(x - a) / η⌋₊
    let k : Fin (N + 1) := ⟨idx, by omega⟩
    refine ⟨g k, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ k)), ?_⟩
    change edist x (g k) ≤ (η.toNNReal : ℝ≥0∞)
    rw [edist_dist, Real.dist_eq]
    have hdist : |x - g k| ≤ η := by
      have hpos_val : 0 ≤ (x - a) / η := div_nonneg (sub_nonneg.mpr hxa) hη_pos.le
      rcases le_or_gt (N : ℝ) ((x - a) / η) with htop | hmid
      · have hfl : N ≤ ⌊(x - a) / η⌋₊ := Nat.le_floor htop
        have hk_eq : (k.1 : ℝ) = (N : ℝ) := by
          have hk_nat : k.1 = N := min_eq_left hfl
          rw [hk_nat]
        have hgk : g k = b := by
          dsimp [g]; rw [hk_eq, mul_div_cancel_left₀ _ hN_pos.ne']; ring
        have hx_eq : x = b := le_antisymm hxb <| by
          have := (le_div_iff₀ hη_pos).mp htop
          have hNη : (N : ℝ) * η = b - a := by dsimp [η]; field_simp [hN_pos.ne']
          linarith
        rw [hgk, hx_eq, sub_self, abs_zero]
        exact hη_pos.le
      · have hfl_lt : ⌊(x - a) / η⌋₊ < N := by
          by_contra hge
          have hN_le : (N : ℝ) ≤ ⌊(x - a) / η⌋₊ := by exact_mod_cast not_lt.mp hge
          linarith [hN_le.trans (Nat.floor_le hpos_val)]
        have hk_eq : k.1 = ⌊(x - a) / η⌋₊ := min_eq_right hfl_lt.le
        have hfl_le : (k.1 : ℝ) ≤ (x - a) / η := by rw [hk_eq]; exact Nat.floor_le hpos_val
        have hfl_lt1 : (x - a) / η < (k.1 : ℝ) + 1 := by rw [hk_eq]; exact Nat.lt_floor_add_one _
        have hgk : g k = a + (k.1 : ℝ) * η := by dsimp [g, η]; ring
        have hlo : g k ≤ x := by
          have := (le_div_iff₀ hη_pos).mp hfl_le; linarith
        have hhi : x ≤ g k + η := by
          have := (div_lt_iff₀ hη_pos).mp hfl_lt1; linarith
        rw [abs_le]; constructor <;> linarith
    have hle_nn : |x - g k| ≤ (η.toNNReal : ℝ) := by
      simpa [Real.coe_toNNReal η hη_pos.le] using hdist
    exact (ENNReal.ofReal_le_ofReal hle_nn).trans_eq ENNReal.ofReal_coe_nnreal
  have hcov : Metric.coveringNumber η.toNNReal (Set.Icc a b) ≤ ((N + 1 : ℕ) : ℕ∞) := by
    calc
      Metric.coveringNumber η.toNNReal (Set.Icc a b) ≤ (G : Set ℝ).encard :=
        hG_cov.coveringNumber_le_encard hG_sub
      _ = (G.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard G
      _ ≤ ((Finset.univ : Finset (Fin (N + 1))).card : ℕ∞) := Nat.cast_le.mpr Finset.card_image_le
      _ = ((N + 1 : ℕ) : ℕ∞) := by simp [Fintype.card_fin]
  exact ENat.toNat_le_of_le_natCast hcov

private lemma momRUObj_sub_rockafellarUryasevObj_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {K B : ℕ} [NeZero K] {α : ℝ}
    {X X_corr : ℕ → Ω → ℝ} (hX0 : Integrable (X 0) μ) (c : ℝ) (ω : Ω) :
    momRUObj K B α X_corr c ω - rockafellarUryasevObj (μ.map (X 0)) α c =
      (1 - α)⁻¹ * lowerSampleMedian (fun l : Fin K ↦
        corruptedBlockMean B X X_corr μ (fun x ↦ max (x - c) 0) l.1 ω) := by
  have hint_map : ∫ x, max (x - c) 0 ∂(μ.map (X 0)) = ∫ ω', max (X 0 ω' - c) 0 ∂μ :=
    integral_map hX0.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))
  have hfn : (fun l : Fin K ↦
      (B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, max (X_corr (l.1 * B + j) ω - c) 0 -
        ∫ ω', max (X 0 ω' - c) 0 ∂μ) =
      fun l : Fin K ↦ corruptedBlockMean B X X_corr μ (fun x ↦ max (x - c) 0) l.1 ω := by
    ext l; rw [corruptedBlockMean_apply]
  rw [momRUObj_apply, rockafellarUryasevObj_apply, hint_map,
    show c + (1 - α)⁻¹ * lowerSampleMedian (fun l : Fin K ↦
        (B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, max (X_corr (l.1 * B + j) ω - c) 0) -
      (c + (1 - α)⁻¹ * ∫ ω', max (X 0 ω' - c) 0 ∂μ) =
      (1 - α)⁻¹ * (lowerSampleMedian (fun l : Fin K ↦
        (B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, max (X_corr (l.1 * B + j) ω - c) 0) -
        ∫ ω', max (X 0 ω' - c) 0 ∂μ) by ring,
    ← lowerSampleMedian_sub_const, hfn]

/-- Uniform concentration bound on `[a, b]` for the empirical MoM Rockafellar–Uryasev objective
`momRUObj` under $\alpha$-mixing and adversarial contamination of at most `n_o` blocks. -/
theorem measureReal_iSup_momRUObj_sub_ge_le_rio {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K B N n_o : ℕ} [NeZero K] (hB : 1 ≤ B)
    {X X_corr : ℕ → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t))
    (hX_id : ∀ t, IdentDistrib (X t) (X 0) μ μ)
    (hX_int : Integrable (X 0) μ)
    {α a b δ M : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hab : a ≤ b)
    (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 4 * (b - a) / δ < (N : ℝ))
    (hcorr : IsBlockCorruptedAtMost K B n_o X X_corr)
    (hΔ : 0 < 1 / 2 - (n_o : ℝ) / (K : ℝ) - cvarBlockBound X μ N B a b M δ)
    {q : ℕ} (hq1 : 1 < q)
    (hqK : (q : ℝ) ≤ (2 / 7 : ℝ) * (K : ℝ) *
      (1 / 2 - (n_o : ℝ) / (K : ℝ) - cvarBlockBound X μ N B a b M δ)) :
    μ.real {ω | ∃ c ∈ Set.Icc a b,
        δ / (1 - α) ≤ |momRUObj K B α X_corr c ω - rockafellarUryasevObj (μ.map (X 0)) α c|} ≤
      rioBound K q (1 / 2 - (n_o : ℝ) / (K : ℝ) - cvarBlockBound X μ N B a b M δ)
        (natProcessAlphaMixing X μ (q * B)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  let φ : ℝ → ℝ → ℝ := fun c x ↦ max (x - c) 0
  let s : Set ℝ := Set.Icc a b
  have hs_tb : TotallyBounded s := isCompact_Icc.totallyBounded
  have hφ_meas : ∀ f ∈ φ '' s, Measurable f := by
    rintro _ ⟨c, _, rfl⟩
    exact (measurable_id.sub measurable_const).max measurable_const
  have hφ_int : ∀ c ∈ s, Integrable (fun ω ↦ φ c (X 0 ω)) μ := fun c _ ↦ by
    have hlip : LipschitzWith 1 (φ c) := by
      simpa only [callPayoff_def] using lipschitzWith_one_callPayoff_right c
    exact integrable_of_lipschitzWith_of_integrable_id
      ((integrable_map_measure aestronglyMeasurable_id hX_int.aemeasurable).mpr hX_int) hlip
      |> (integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop))
        hX_int.aemeasurable).mp
  have hlip_φ : ∀ c ∈ s, ∀ c' ∈ s, ∀ x : ℝ, |φ c x - φ c' x| ≤ dist c c' * 1 := by
    intro c _ c' _ x
    rw [mul_one, Real.dist_eq]
    have hsub : (x - c) - (x - c') = -(c - c') := by ring
    exact (abs_max_sub_max_le_abs (x - c) (x - c') 0).trans_eq (by rw [hsub, abs_neg])
  have hS : SatisfiesSeparabilityCond (X 0) μ (φ '' s) :=
    satisfiesSeparabilityCond_of_lipschitz hs_tb hφ_int (fun _ ↦ zero_le_one)
      (integrable_const 1) hlip_φ
  set single_pt_bd : ℝ :=
    16 * M ^ 2 * (1 + 8 * partialMixingSum X μ B) / ((B : ℝ) * δ ^ 2) +
      8 * (∫ ω, max (0 : ℝ) (|X 0 ω| + max |a| |b| - M) ∂μ) / δ
  have hpt_bd_nn : 0 ≤ single_pt_bd := by
    dsimp only [single_pt_bd]
    have h1 : 0 ≤ 16 * M ^ 2 * (1 + 8 * partialMixingSum X μ B) / ((B : ℝ) * δ ^ 2) :=
      div_nonneg (mul_nonneg (by positivity)
        (by linarith [partialMixingSum_nonneg X μ B])) (by positivity)
    have h2 : 0 ≤ 8 * (∫ ω, max (0 : ℝ) (|X 0 ω| + max |a| |b| - M) ∂μ) / δ :=
      div_nonneg (mul_nonneg (by norm_num)
        (integral_nonneg fun _ ↦ le_max_left _ _)) hδ.le
    exact add_nonneg h1 h2
  have hpt_block : ∀ l, ∀ c ∈ s,
      μ.real {ω | δ / 2 ≤ |centeredBlockMean B X μ (φ c) l ω|} ≤ single_pt_bd := by
    intro l c hc
    have hc_abs : |c| ≤ max |a| |b| := by
      rw [abs_le]
      exact ⟨by linarith [le_max_left |a| |b|, neg_abs_le a, hc.1],
        hc.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
    have h1 := measureReal_centeredBlockMean_trunc_ge_le hX_meas hX_id hB
      ((measurable_id.sub measurable_const).max measurable_const) (hφ_int c hc) hM l
      (half_pos hδ)
    have hrem_mono : ∫ ω, max (0 : ℝ) (|φ c (X 0 ω)| - M) ∂μ ≤
        ∫ ω, max (0 : ℝ) (|X 0 ω| + max |a| |b| - M) ∂μ := by
      have hint1 : Integrable (fun ω ↦ max (0 : ℝ) (|φ c (X 0 ω)| - M)) μ :=
        (integrable_const (0 : ℝ)).sup ((hφ_int c hc).abs.sub (integrable_const M))
      have hint2 : Integrable (fun ω ↦ max (0 : ℝ) (|X 0 ω| + max |a| |b| - M)) μ :=
        (integrable_const (0 : ℝ)).sup
          ((hX_int.abs.add (integrable_const (max |a| |b|))).sub (integrable_const M))
      refine integral_mono hint1 hint2 fun ω ↦ max_le_max le_rfl (sub_le_sub_right ?_ M)
      rw [abs_of_nonneg (le_max_right _ _)]
      refine max_le ?_ (by positivity)
      calc
        X 0 ω - c ≤ |X 0 ω| + |c| := by linarith [le_abs_self (X 0 ω), neg_le_abs c]
        _ ≤ |X 0 ω| + max |a| |b| := add_le_add_right hc_abs _
    refine h1.trans ?_
    dsimp only [single_pt_bd]
    have hfirst : 4 * M ^ 2 * (1 + 8 * partialMixingSum X μ B) / ((B : ℝ) * (δ / 2) ^ 2) =
        16 * M ^ 2 * (1 + 8 * partialMixingSum X μ B) / ((B : ℝ) * δ ^ 2) := by ring
    have hsecond : 4 * (∫ ω, max (0 : ℝ) (|φ c (X 0 ω)| - M) ∂μ) / (δ / 2) ≤
        8 * (∫ ω, max (0 : ℝ) (|X 0 ω| + max |a| |b| - M) ∂μ) / δ := by
      rw [show 4 * (∫ ω, max (0 : ℝ) (|φ c (X 0 ω)| - M) ∂μ) / (δ / 2) =
        8 * (∫ ω, max (0 : ℝ) (|φ c (X 0 ω)| - M) ∂μ) / δ by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrem_mono (by norm_num)) hδ.le
    rw [hfirst]
    exact add_le_add_right hsecond _
  have hblock : ∀ l < K,
      μ.real {ω | ENNReal.ofReal δ ≤ blockSupDiscrepancy B X μ (φ '' s) l ω} ≤
        cvarBlockBound X μ N B a b M δ := by
    intro l _
    have hsSup_le : sSup ((fun c ↦
        μ.real {ω | δ / 2 ≤ |centeredBlockMean B X μ (φ c) l ω|}) '' s) ≤ single_pt_bd := by
      refine csSup_le ((Set.nonempty_Icc.mpr hab).image _) ?_
      rintro _ ⟨c, hc, rfl⟩
      exact hpt_block l c hc
    have hex_η : ∃ η : ℝ, 0 < η ∧ 4 * (1 : ℝ) * η < δ ∧
        (Metric.coveringNumber η.toNNReal s).toNat ≤ N + 1 := by
      rcases hab.eq_or_lt with rfl | hab_lt
      · refine ⟨δ / 8, by positivity, by linarith, ?_⟩
        have hcov_le : Metric.coveringNumber (δ / 8).toNNReal (Set.Icc a a) ≤ ((1 : ℕ) : ℕ∞) := by
          rw [Set.Icc_self]
          have hcov_sing : Metric.IsCover (δ / 8).toNNReal ({a} : Set ℝ) ({a} : Set ℝ) :=
            fun x hx ↦ ⟨a, Set.mem_singleton a, by rw [Set.mem_singleton_iff.mp hx]; simp⟩
          exact (hcov_sing.coveringNumber_le_encard Set.Subset.rfl).trans_eq (by simp)
        exact (ENat.toNat_le_of_le_natCast hcov_le).trans (Nat.le_add_left 1 N)
      · have hN_pos_real : 0 < (N : ℝ) :=
          lt_trans (div_pos (mul_pos (by norm_num) (sub_pos.mpr hab_lt)) hδ) hN
        have hN1 : 1 ≤ N := Nat.succ_le_of_lt (Nat.cast_pos.mp hN_pos_real)
        refine ⟨(b - a) / (N : ℝ), div_pos (sub_pos.mpr hab_lt) hN_pos_real, ?_,
          coveringNumber_Icc_grid_toNat_le hab_lt hN1⟩
        rw [mul_one, mul_div_assoc', div_lt_iff₀ hN_pos_real]
        linarith [(div_lt_iff₀ hδ).mp hN]
    obtain ⟨η, hη, hrem, hcov_le⟩ := hex_η
    refine (measureReal_blockSupDiscrepancy_ge_le_coveringNumber_const hs_tb hB hφ_int
      zero_le_one hlip_φ l hδ hη hrem).trans ?_
    rw [cvarBlockBound_apply, ← Nat.cast_add_one]
    exact mul_le_mul (Nat.cast_le.mpr hcov_le) hsSup_le
      (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ measureReal_nonneg) (by positivity)
  let hat_μ : (ℝ → ℝ) → Ω → ℝ := fun f ω ↦
    lowerSampleMedian (fun l : Fin K ↦ corruptedBlockMean B X X_corr μ f l.1 ω)
  have hmed : ∀ f ∈ φ '' s, ∀ ω,
      IsSampleMedian (fun l : Fin K ↦ corruptedBlockMean B X X_corr μ f l.1 ω) (hat_μ f ω) :=
    fun f _ ω ↦ isSampleMedian_lowerSampleMedian _
  have hincl : {ω | ∃ c ∈ s,
      δ / (1 - α) ≤ |momRUObj K B α X_corr c ω - rockafellarUryasevObj (μ.map (X 0)) α c|} ⊆
      {ω | ENNReal.ofReal δ ≤ ⨆ f ∈ φ '' s, ENNReal.ofReal |hat_μ f ω|} := by
    rintro ω ⟨c, hc, hge⟩
    rw [momRUObj_sub_rockafellarUryasevObj_eq hX_int c ω, abs_mul,
      abs_of_pos (inv_pos.mpr h1α), div_eq_mul_inv, mul_comm δ] at hge
    have hhat : δ ≤ |hat_μ (φ c) ω| := le_of_mul_le_mul_left hge (inv_pos.mpr h1α)
    exact (ENNReal.ofReal_le_ofReal hhat).trans
      (le_iSup₂_of_le (φ c) ⟨c, hc, rfl⟩ le_rfl)
  exact (measureReal_mono hincl).trans
    (measureReal_iSup_corrupted_median_ge_le_rio hB hX_meas hφ_meas hS hblock hcorr hmed
      hΔ hq1 hqK)

/-- Non-asymptotic Rio concentration inequality for the empirical Median-of-Means Expected
Shortfall (`momCVaR`) estimator over `[a, b]` under $\alpha$-mixing, finite first moment, and
adversarial contamination of at most `n_o` blocks. -/
theorem measureReal_momCVaR_sub_ge_le_rio {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K B N n_o : ℕ} [NeZero K] (hB : 1 ≤ B)
    {X X_corr : ℕ → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t))
    (hX_id : ∀ t, IdentDistrib (X t) (X 0) μ μ)
    (hX_int : Integrable (X 0) μ)
    {α a b δ M : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (ha : a ≤ rvValueAtRisk μ α (X 0)) (hb : rvValueAtRisk μ α (X 0) ≤ b)
    (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 4 * (b - a) / δ < (N : ℝ))
    (hcorr : IsBlockCorruptedAtMost K B n_o X X_corr)
    (hΔ : 0 < 1 / 2 - (n_o : ℝ) / (K : ℝ) - cvarBlockBound X μ N B a b M δ)
    {q : ℕ} (hq1 : 1 < q)
    (hqK : (q : ℝ) ≤ (2 / 7 : ℝ) * (K : ℝ) *
      (1 / 2 - (n_o : ℝ) / (K : ℝ) - cvarBlockBound X μ N B a b M δ)) :
    μ.real {ω | δ / (1 - α) ≤ |momCVaR K B α a b X_corr ω - rvExpectedShortfall μ α (X 0)|} ≤
      rioBound K q (1 / 2 - (n_o : ℝ) / (K : ℝ) - cvarBlockBound X μ N B a b M δ)
        (natProcessAlphaMixing X μ (q * B)) := by
  have hab : a ≤ b := ha.trans hb
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hs_ne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab
  let _ : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff hX_int.aemeasurable).mpr ‹_›
  have hid : Integrable id (μ.map (X 0)) :=
    (integrable_map_measure aestronglyMeasurable_id hX_int.aemeasurable).mpr hX_int
  have hbdd_G : BddBelow (rockafellarUryasevObj (μ.map (X 0)) α '' Set.Icc a b) :=
    ⟨expectedShortfall (μ.map (X 0)) α, by
      rintro _ ⟨c, _, rfl⟩
      exact expectedShortfall_le_rockafellarUryasevObj hid hα c⟩
  have hincl : {ω | δ / (1 - α) ≤ |momCVaR K B α a b X_corr ω - rvExpectedShortfall μ α (X 0)|} ⊆
      {ω | ∃ c ∈ Set.Icc a b,
        δ / (1 - α) ≤ |momRUObj K B α X_corr c ω - rockafellarUryasevObj (μ.map (X 0)) α c|} := by
    intro ω hω
    by_contra hnot
    have hlt_all : ∀ c ∈ Set.Icc a b,
        |momRUObj K B α X_corr c ω - rockafellarUryasevObj (μ.map (X 0)) α c| <
          δ / (1 - α) := fun c hc ↦ lt_of_not_ge fun hge ↦ hnot ⟨c, hc, hge⟩
    have hbdd_hat : BddBelow ((fun c ↦ momRUObj K B α X_corr c ω) '' Set.Icc a b) :=
      (isCompact_Icc.image (continuous_momRUObj K B α X_corr ω)).bddBelow
    obtain ⟨c₀, hc₀, hmin₀⟩ := exists_mem_Icc_momRUObj_eq_momCVaR K B α hab X_corr ω
    have hlo : rvExpectedShortfall μ α (X 0) - δ / (1 - α) < momCVaR K B α a b X_corr ω := by
      have hc₀_diff : |momRUObj K B α X_corr c₀ ω - rockafellarUryasevObj (μ.map (X 0)) α c₀| <
          δ / (1 - α) := hlt_all c₀ hc₀
      have hG_ge : rvExpectedShortfall μ α (X 0) ≤ rockafellarUryasevObj (μ.map (X 0)) α c₀ := by
        rw [rvExpectedShortfall_apply]
        exact expectedShortfall_le_rockafellarUryasevObj hid hα c₀
      linarith [(abs_lt.mp hc₀_diff).1, hmin₀]
    have hhi : momCVaR K B α a b X_corr ω < rvExpectedShortfall μ α (X 0) + δ / (1 - α) := by
      let q_α := rvValueAtRisk μ α (X 0)
      have hq_mem : q_α ∈ Set.Icc a b := ⟨ha, hb⟩
      have hq_diff : |momRUObj K B α X_corr q_α ω - rockafellarUryasevObj (μ.map (X 0)) α q_α| <
          δ / (1 - α) := hlt_all q_α hq_mem
      have hG_eq : rockafellarUryasevObj (μ.map (X 0)) α q_α = rvExpectedShortfall μ α (X 0) := by
        dsimp [q_α]
        rw [rvValueAtRisk_apply, rvExpectedShortfall_apply]
        exact rockafellarUryasevObj_valueAtRisk hid hα
      have hle_hat : momCVaR K B α a b X_corr ω ≤ momRUObj K B α X_corr q_α ω := by
        rw [momCVaR_apply]
        exact csInf_le hbdd_hat ⟨q_α, hq_mem, rfl⟩
      linarith [(abs_lt.mp hq_diff).2, hG_eq, hle_hat]
    have habs_lt : |momCVaR K B α a b X_corr ω - rvExpectedShortfall μ α (X 0)| < δ / (1 - α) :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    exact habs_lt.not_ge hω
  exact (measureReal_mono hincl).trans
    (measureReal_iSup_momRUObj_sub_ge_le_rio hB hX_meas hX_id hX_int hα hab hδ hM hN
      hcorr hΔ hq1 hqK)

/-- Heavy-tailed $L^r$ ($r > 1$) tail moment bound for the truncation remainder in
`Papers.«arxiv-2610.15974».cvarBlockBound`:
`∫ ω, max 0 (|X 0 ω| + max |a| |b| - M) ∂μ ≤ (∫ ω, (|X 0 ω| + max |a| |b|) ^ r ∂μ) * M ^ (1 - r)`.
-/
theorem integral_posPart_abs_add_sub_le_rpow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ} (hX0 : Measurable (X 0))
    (a b : ℝ) {r M : ℝ} (hr : 1 < r) (hM : 0 < M)
    (hmom : Integrable (fun ω ↦ |X 0 ω| ^ r) μ) :
    ∫ ω, max (0 : ℝ) (|X 0 ω| + max |a| |b| - M) ∂μ ≤
      (∫ ω, (|X 0 ω| + max |a| |b|) ^ r ∂μ) * M ^ (1 - r) := by
  let C : ℝ := max |a| |b|
  have hC : 0 ≤ C := le_trans (abs_nonneg a) (le_max_left _ _)
  let g : ℝ → ℝ := fun x ↦ |x| + C
  have hg_meas : Measurable g := (continuous_abs.measurable).add measurable_const
  have hg_nn : ∀ ω, 0 ≤ g (X 0 ω) := fun ω ↦ add_nonneg (abs_nonneg _) hC
  have hg_mom : Integrable (fun ω ↦ |g (X 0 ω)| ^ r) μ := by
    have hdom : ∀ ω, |g (X 0 ω)| ^ r ≤ (2 : ℝ) ^ r * (|X 0 ω| ^ r + C ^ r) := fun ω ↦ by
      rw [abs_of_nonneg (hg_nn ω)]
      have hmax_le : |X 0 ω| + C ≤ 2 * max |X 0 ω| C := by
        linarith [le_max_left |X 0 ω| C, le_max_right |X 0 ω| C]
      calc
        (|X 0 ω| + C) ^ r ≤ (2 * max |X 0 ω| C) ^ r :=
          Real.rpow_le_rpow (hg_nn ω) hmax_le (zero_lt_one.trans hr).le
        _ = (2 : ℝ) ^ r * (max |X 0 ω| C) ^ r :=
          Real.mul_rpow (by norm_num) (le_trans (abs_nonneg _) (le_max_left _ _))
        _ ≤ (2 : ℝ) ^ r * (|X 0 ω| ^ r + C ^ r) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) r)
          rcases max_cases |X 0 ω| C with ⟨hm, _⟩ | ⟨hm, _⟩
          · rw [hm]; exact le_add_of_nonneg_right (Real.rpow_nonneg hC r)
          · rw [hm]; exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) r)
    refine ((hmom.add (integrable_const (C ^ r))).const_mul ((2 : ℝ) ^ r)).mono' ?_
      (Eventually.of_forall fun ω ↦ ?_)
    · exact ((continuous_abs.measurable.comp (hg_meas.comp hX0)).pow_const r).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
      exact hdom ω
  have hmain := integral_posPart_abs_sub_le_rpow hX0 hg_meas hr hM hg_mom
  have h1 : ∀ ω, |g (X 0 ω)| = |X 0 ω| + max |a| |b| := fun ω ↦ abs_of_nonneg (hg_nn ω)
  simpa only [h1] using hmain

end EmpiricalMoMCVaR

/-! ### 4. Bahadur-Type Plug-In MoM-CVaR Estimator -/

section BahadurMoMCVaR

/-- Bahadur-type plug-in Median-of-Means Expected Shortfall (CVaR) estimator
$\widetilde{\mathrm{CVaR}}_\alpha(\omega) = \hat{G}(\widehat{\mathrm{VaR}}_\alpha(\omega))(\omega)$,
which requires no a priori interval containing the population quantile. -/
noncomputable def bahadurMomCVaR {Ω : Type*} (K : ℕ) [NeZero K] (B : ℕ) (α : ℝ)
    (X : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  momRUObj K B α X (momVaR K B α X ω) ω

/-- Definitional equality for `Papers.«arxiv-2610.15974».bahadurMomCVaR`. -/
lemma bahadurMomCVaR_def {Ω : Type*} (K : ℕ) [NeZero K] (B : ℕ) (α : ℝ) (X : ℕ → Ω → ℝ) :
    bahadurMomCVaR K B α X = fun ω ↦ momRUObj K B α X (momVaR K B α X ω) ω :=
  rfl

@[simp, grind =]
lemma bahadurMomCVaR_apply {Ω : Type*} (K : ℕ) [NeZero K] (B : ℕ) (α : ℝ) (X : ℕ → Ω → ℝ)
    (ω : Ω) :
    bahadurMomCVaR K B α X ω = momRUObj K B α X (momVaR K B α X ω) ω :=
  rfl

/-- Non-asymptotic Rio concentration inequality for the Bahadur-type plug-in MoM-CVaR estimator
`ω ↦ momRUObj K B α X_corr (pilot ω) ω` driven by an arbitrary pilot quantile estimator
`pilot : Ω → ℝ`, showing that the pilot error `ε` enters the deterministic CVaR tolerance only
quadratically as `L * ε ^ 2 / (1 - α)`. -/
theorem measureReal_plugInMomCVaR_sub_ge_le_rio {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K B N n_o : ℕ} [NeZero K] (hB : 1 ≤ B)
    {X X_corr : ℕ → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t))
    (hX_id : ∀ t, IdentDistrib (X t) (X 0) μ μ)
    (hX_int : Integrable (X 0) μ)
    {α ε L γ M : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε)
    (hlip : ∀ c, |c - rvValueAtRisk μ α (X 0)| ≤ ε →
      |cdf (μ.map (X 0)) c - α| ≤ L * |c - rvValueAtRisk μ α (X 0)|)
    (hγ : 0 < γ) (hM : 0 ≤ M)
    (hN : 8 * ε / ((1 - α) * γ) < (N : ℝ))
    (hcorr : IsBlockCorruptedAtMost K B n_o X X_corr)
    (hΔ : 0 < 1 / 2 - (n_o : ℝ) / (K : ℝ) -
      cvarBlockBound X μ N B (rvValueAtRisk μ α (X 0) - ε) (rvValueAtRisk μ α (X 0) + ε)
        M ((1 - α) * γ))
    {q : ℕ} (hq1 : 1 < q)
    (hqK : (q : ℝ) ≤ (2 / 7 : ℝ) * (K : ℝ) *
      (1 / 2 - (n_o : ℝ) / (K : ℝ) -
        cvarBlockBound X μ N B (rvValueAtRisk μ α (X 0) - ε) (rvValueAtRisk μ α (X 0) + ε)
          M ((1 - α) * γ)))
    (pilot : Ω → ℝ) :
    μ.real {ω | γ + L * ε ^ 2 / (1 - α) ≤
        |momRUObj K B α X_corr (pilot ω) ω - rvExpectedShortfall μ α (X 0)|} ≤
      μ.real {ω | ε < |pilot ω - rvValueAtRisk μ α (X 0)|} +
        rioBound K q
          (1 / 2 - (n_o : ℝ) / (K : ℝ) -
            cvarBlockBound X μ N B (rvValueAtRisk μ α (X 0) - ε) (rvValueAtRisk μ α (X 0) + ε)
              M ((1 - α) * γ))
          (natProcessAlphaMixing X μ (q * B)) := by
  set q_α := rvValueAtRisk μ α (X 0)
  set Δ_γ := 1 / 2 - (n_o : ℝ) / (K : ℝ) -
    cvarBlockBound X μ N B (q_α - ε) (q_α + ε) M ((1 - α) * γ)
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hL_nn : 0 ≤ L := by
    have htest := hlip (q_α + ε) (by rw [add_sub_cancel_left, abs_of_pos hε])
    rw [add_sub_cancel_left, abs_of_pos hε] at htest
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans htest) hε
  have hhab : q_α - ε ≤ q_α + ε := by linarith
  have hδ : 0 < (1 - α) * γ := mul_pos h1α hγ
  have hN' : 4 * ((q_α + ε) - (q_α - ε)) / ((1 - α) * γ) < (N : ℝ) := by
    rw [show 4 * ((q_α + ε) - (q_α - ε)) = 8 * ε by ring]; exact hN
  have hincl : {ω | γ + L * ε ^ 2 / (1 - α) ≤
      |momRUObj K B α X_corr (pilot ω) ω - rvExpectedShortfall μ α (X 0)|} ⊆
      {ω | ε < |pilot ω - q_α|} ∪
        {ω | ∃ c ∈ Set.Icc (q_α - ε) (q_α + ε),
          ((1 - α) * γ) / (1 - α) ≤
            |momRUObj K B α X_corr c ω - rockafellarUryasevObj (μ.map (X 0)) α c|} := by
    intro ω hω
    by_contra hnot
    rw [Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt] at hnot
    rcases hnot with ⟨hpilot_le, hnot_ex⟩
    have hpilot_Icc : pilot ω ∈ Set.Icc (q_α - ε) (q_α + ε) := by
      rw [abs_le] at hpilot_le
      exact ⟨by linarith, by linarith⟩
    have hsup_pilot : |momRUObj K B α X_corr (pilot ω) ω -
        rockafellarUryasevObj (μ.map (X 0)) α (pilot ω)| < γ := by
      have hlt : |momRUObj K B α X_corr (pilot ω) ω -
          rockafellarUryasevObj (μ.map (X 0)) α (pilot ω)| < ((1 - α) * γ) / (1 - α) :=
        lt_of_not_ge fun hge ↦ hnot_ex ⟨pilot ω, hpilot_Icc, hge⟩
      rwa [mul_div_cancel_left₀ γ h1α.ne'] at hlt
    have hru_lo := (rockafellarUryasevObj_map_sub_rvExpectedShortfall_bounds hX_int hα (pilot ω)).1
    have hru_hi := rockafellarUryasevObj_map_sub_rvExpectedShortfall_le_sq hX_int hα
      (hlip (pilot ω) hpilot_le)
    have hsq_le : (pilot ω - q_α) ^ 2 ≤ ε ^ 2 := by
      rw [← sq_abs (pilot ω - q_α)]
      exact pow_le_pow_left₀ (abs_nonneg _) hpilot_le 2
    have hquad_le : rockafellarUryasevObj (μ.map (X 0)) α (pilot ω) -
        rvExpectedShortfall μ α (X 0) ≤ L * ε ^ 2 / (1 - α) :=
      hru_hi.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq_le hL_nn) h1α.le)
    have htri : |momRUObj K B α X_corr (pilot ω) ω - rvExpectedShortfall μ α (X 0)| ≤
        |momRUObj K B α X_corr (pilot ω) ω - rockafellarUryasevObj (μ.map (X 0)) α (pilot ω)| +
          (rockafellarUryasevObj (μ.map (X 0)) α (pilot ω) - rvExpectedShortfall μ α (X 0)) := by
      have hsplit : momRUObj K B α X_corr (pilot ω) ω - rvExpectedShortfall μ α (X 0) =
          (momRUObj K B α X_corr (pilot ω) ω - rockafellarUryasevObj (μ.map (X 0)) α (pilot ω)) +
            (rockafellarUryasevObj (μ.map (X 0)) α (pilot ω) - rvExpectedShortfall μ α (X 0)) := by
        ring
      rw [hsplit]
      exact (abs_add_le _ _).trans (add_le_add_right (le_of_eq (abs_of_nonneg hru_lo)) _)
    have hge : γ + L * ε ^ 2 / (1 - α) ≤
        |momRUObj K B α X_corr (pilot ω) ω - rvExpectedShortfall μ α (X 0)| := hω
    linarith
  calc
    μ.real {ω | γ + L * ε ^ 2 / (1 - α) ≤
        |momRUObj K B α X_corr (pilot ω) ω - rvExpectedShortfall μ α (X 0)|}
      ≤ μ.real ({ω | ε < |pilot ω - q_α|} ∪
          {ω | ∃ c ∈ Set.Icc (q_α - ε) (q_α + ε),
            ((1 - α) * γ) / (1 - α) ≤
              |momRUObj K B α X_corr c ω - rockafellarUryasevObj (μ.map (X 0)) α c|}) :=
        measureReal_mono hincl
    _ ≤ μ.real {ω | ε < |pilot ω - q_α|} +
          μ.real {ω | ∃ c ∈ Set.Icc (q_α - ε) (q_α + ε),
            ((1 - α) * γ) / (1 - α) ≤
              |momRUObj K B α X_corr c ω - rockafellarUryasevObj (μ.map (X 0)) α c|} :=
        measureReal_union_le _ _
    _ ≤ μ.real {ω | ε < |pilot ω - q_α|} +
          rioBound K q Δ_γ (natProcessAlphaMixing X μ (q * B)) :=
        add_le_add_right
          (measureReal_iSup_momRUObj_sub_ge_le_rio hB hX_meas hX_id hX_int hα hhab hδ hM hN'
            hcorr hΔ hq1 hqK) _

/-- Specialization of `measureReal_plugInMomCVaR_sub_ge_le_rio` to the Median-of-Means Value-at-Risk
pilot estimator `momVaR K B α X_corr`, bounding the tail probability of `bahadurMomCVaR` by
`μ.real {ω | ε < |momVaR K B α X_corr ω - q_α|} + rioBound K q Δ_γ (α^X(q B))`. -/
theorem measureReal_bahadurMomCVaR_sub_ge_le_rio {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K B N n_o : ℕ} [NeZero K] (hB : 1 ≤ B)
    {X X_corr : ℕ → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t))
    (hX_id : ∀ t, IdentDistrib (X t) (X 0) μ μ)
    (hX_int : Integrable (X 0) μ)
    {α ε L γ M : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε)
    (hlip : ∀ c, |c - rvValueAtRisk μ α (X 0)| ≤ ε →
      |cdf (μ.map (X 0)) c - α| ≤ L * |c - rvValueAtRisk μ α (X 0)|)
    (hγ : 0 < γ) (hM : 0 ≤ M)
    (hN : 8 * ε / ((1 - α) * γ) < (N : ℝ))
    (hcorr : IsBlockCorruptedAtMost K B n_o X X_corr)
    (hΔ : 0 < 1 / 2 - (n_o : ℝ) / (K : ℝ) -
      cvarBlockBound X μ N B (rvValueAtRisk μ α (X 0) - ε) (rvValueAtRisk μ α (X 0) + ε)
        M ((1 - α) * γ))
    {q : ℕ} (hq1 : 1 < q)
    (hqK : (q : ℝ) ≤ (2 / 7 : ℝ) * (K : ℝ) *
      (1 / 2 - (n_o : ℝ) / (K : ℝ) -
        cvarBlockBound X μ N B (rvValueAtRisk μ α (X 0) - ε) (rvValueAtRisk μ α (X 0) + ε)
          M ((1 - α) * γ))) :
    μ.real {ω | γ + L * ε ^ 2 / (1 - α) ≤
        |bahadurMomCVaR K B α X_corr ω - rvExpectedShortfall μ α (X 0)|} ≤
      μ.real {ω | ε < |momVaR K B α X_corr ω - rvValueAtRisk μ α (X 0)|} +
        rioBound K q
          (1 / 2 - (n_o : ℝ) / (K : ℝ) -
            cvarBlockBound X μ N B (rvValueAtRisk μ α (X 0) - ε) (rvValueAtRisk μ α (X 0) + ε)
              M ((1 - α) * γ))
          (natProcessAlphaMixing X μ (q * B)) := by
  simpa only [bahadurMomCVaR_apply] using
    measureReal_plugInMomCVaR_sub_ge_le_rio hB hX_meas hX_id hX_int hα hε hlip hγ hM hN hcorr
      hΔ hq1 hqK (momVaR K B α X_corr)

/-- Combined three-term Rio concentration bound for `bahadurMomCVaR`: when
`α < cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) + ε)`, inserting the `momVaR` Rio deviation bound
yields the explicit non-asymptotic sum of three `rioBound` terms. -/
theorem measureReal_bahadurMomCVaR_sub_ge_le_three_rioBound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K B N n_o : ℕ} [NeZero K] (hB : 1 ≤ B)
    {X X_corr : ℕ → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t))
    (hX_id : ∀ t, IdentDistrib (X t) (X 0) μ μ)
    (hX_int : Integrable (X 0) μ)
    {α ε L γ M : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε)
    (hF_plus : α < cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) + ε))
    (hlip : ∀ c, |c - rvValueAtRisk μ α (X 0)| ≤ ε →
      |cdf (μ.map (X 0)) c - α| ≤ L * |c - rvValueAtRisk μ α (X 0)|)
    (hγ : 0 < γ) (hM : 0 ≤ M)
    (hN : 8 * ε / ((1 - α) * γ) < (N : ℝ))
    (hcorr : IsBlockCorruptedAtMost K B n_o X X_corr)
    (hΔ_plus : 0 < 1 / 2 - (n_o : ℝ) / (K : ℝ) -
      varBlockBound X μ B (cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) + ε))
        (cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) + ε) - α))
    (hΔ_minus : 0 < 1 / 2 - (n_o : ℝ) / (K : ℝ) -
      varBlockBound X μ B (cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) - ε))
        (α - cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) - ε)))
    (hΔ_γ : 0 < 1 / 2 - (n_o : ℝ) / (K : ℝ) -
      cvarBlockBound X μ N B (rvValueAtRisk μ α (X 0) - ε) (rvValueAtRisk μ α (X 0) + ε)
        M ((1 - α) * γ))
    {q : ℕ} (hq1 : 1 < q)
    (hqK_var : (q : ℝ) ≤ (2 / 7 : ℝ) * (K : ℝ) *
      min (1 / 2 - (n_o : ℝ) / (K : ℝ) -
          varBlockBound X μ B (cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) + ε))
            (cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) + ε) - α))
        (1 / 2 - (n_o : ℝ) / (K : ℝ) -
          varBlockBound X μ B (cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) - ε))
            (α - cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) - ε))))
    (hqK_γ : (q : ℝ) ≤ (2 / 7 : ℝ) * (K : ℝ) *
      (1 / 2 - (n_o : ℝ) / (K : ℝ) -
        cvarBlockBound X μ N B (rvValueAtRisk μ α (X 0) - ε) (rvValueAtRisk μ α (X 0) + ε)
          M ((1 - α) * γ))) :
    μ.real {ω | γ + L * ε ^ 2 / (1 - α) ≤
        |bahadurMomCVaR K B α X_corr ω - rvExpectedShortfall μ α (X 0)|} ≤
      rioBound K q
          (1 / 2 - (n_o : ℝ) / (K : ℝ) -
            varBlockBound X μ B (cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) + ε))
              (cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) + ε) - α))
          (natProcessAlphaMixing X μ (q * B)) +
        rioBound K q
          (1 / 2 - (n_o : ℝ) / (K : ℝ) -
            varBlockBound X μ B (cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) - ε))
              (α - cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) - ε)))
          (natProcessAlphaMixing X μ (q * B)) +
        rioBound K q
          (1 / 2 - (n_o : ℝ) / (K : ℝ) -
            cvarBlockBound X μ N B (rvValueAtRisk μ α (X 0) - ε) (rvValueAtRisk μ α (X 0) + ε)
              M ((1 - α) * γ))
          (natProcessAlphaMixing X μ (q * B)) :=
  (measureReal_bahadurMomCVaR_sub_ge_le_rio hB hX_meas hX_id hX_int hα hε hlip hγ hM hN
    hcorr hΔ_γ hq1 hqK_γ).trans <| add_le_add_left
      (measureReal_momVaR_sub_gt_le_rio hB hX_meas hX_id hα hε hF_plus hcorr hΔ_plus hΔ_minus
        hq1 hqK_var) _

end BahadurMoMCVaR

end Papers.arxiv_2610_15974
