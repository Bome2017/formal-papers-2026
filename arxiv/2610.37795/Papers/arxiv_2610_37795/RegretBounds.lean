module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manan Mittal, Kanad Sarkar, Ryan M. Corey,
   John R. Buck, Andrew C. Singer, "Universal Short-Time Fourier Transform: Data-Adaptive
   Window-Length Selection for Time-Frequency Analysis", arXiv:2610.37795 (v1),
   https://arxiv.org/abs/2610.37795v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37795.EntropyFloor
public import Papers.arxiv_2610_37795.UniversalRegret
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.LiminfLimsup

/-!
# Schedule Code Length, Mix-Loss Regret, and Fixed-Window Asymptotic Optimality

This module formalizes the regret analysis in Section IV-C of `arXiv:2610.37795v1` under standard
Lean axioms:

1. **Schedule Code-Length Bound (Proposition 1)**: for every admissible schedule
   $\tau \in \mathcal{T}_{k,M}$ with at most $k < M$ resolution changes,
   $-\ln P(\tau) \le \ln(1/\pi_{\min}) + 2(k+1)\ln(M/(k+1)) + C k$ with explicit constant $C = 10$.
2. **U-STFT Mix-Loss Regret Bound (Theorem 2)**: combining Proposition 1 with mixture domination
   bounds $\mathcal{R}_M(\tau^*) = L_M^{\mathrm{mix}} - D_M(\tau^*)$ by
   $\beta^{-1}(\ln(1/\pi_{\min}) + 2(k+1)\ln(M/(k+1)) + C k)$.
3. **Fixed-Window Asymptotic Optimality (Corollary 1 & Counterexamples)**: finite-sample excess
   loss bound against any static window $s^*$, sharp asymptotic upper-limit bound
   $\limsup_{M \to \infty} \frac{1}{M}(L_M^{\mathrm{mix}} - \sum_{m < M} d_m(s^*)) \le 0$ and
   vanishing positive part, together with concrete counterexamples refuting the literal equality
   $\lim_{M \to \infty} \frac{1}{M}(L_M^{\mathrm{mix}} - \sum_{m < M} d_m(s^*)) = 0$ when $s^*$
   is strictly suboptimal—both on an abstract loss sequence (`suboptimalFixedLoss`) and end-to-end
   on an actual discrete-time U-STFT signal (`altTwoSignal`, `altTwoSignalLoss`).
4. **Non-Vacuity**: explicit non-degenerate witness jointly satisfying the hypotheses of
   Proposition 1, Theorem 2, and Corollary 1.

## Main declarations

* `Papers.arxiv_2610_37795.ktCodeLengthConst`,
  `Papers.arxiv_2610_37795.neg_log_dirichletSchedulePrior_le`: Proposition 1 schedule
  code-length bound.
* `Papers.arxiv_2610_37795.mixLossRegret`, `Papers.arxiv_2610_37795.mixLossRegret_le`:
  Theorem 2 universal mix-loss regret bound.
* `Papers.arxiv_2610_37795.fixedWindow_mixLoss_sub_le`,
  `Papers.arxiv_2610_37795.tendsto_fixedWindow_regretBound_div_atTop`,
  `Papers.arxiv_2610_37795.tendsto_max_zero_fixedWindow_mixLoss_sub_div_atTop`,
  `Papers.arxiv_2610_37795.tendsto_fixedWindow_mixLoss_sub_div_atTop_of_nonneg`,
  `Papers.arxiv_2610_37795.limsup_fixedWindow_mixLoss_sub_div_le_zero`,
  `Papers.arxiv_2610_37795.limsup_fixedWindow_mixLoss_sub_div_le_zero_of_bounded`:
  Corollary 1 finite-sample and asymptotic fixed-window regret guarantees.
* `Papers.arxiv_2610_37795.suboptimalFixedLoss`,
  `Papers.arxiv_2610_37795.tendsto_suboptimalFixedLoss_excess_div_atTop`,
  `Papers.arxiv_2610_37795.not_tendsto_zero_suboptimalFixedLoss_excess_div`: counterexample
  showing the literal limit equality in Corollary 1 fails for a suboptimal fixed window $s^*$.
* `Papers.arxiv_2610_37795.altTwoSignal`, `Papers.arxiv_2610_37795.altTwoRawLoss`,
  `Papers.arxiv_2610_37795.altTwoSignalLoss`, `Papers.arxiv_2610_37795.altTwoGapConst`,
  `Papers.arxiv_2610_37795.isCandidateTaper_altTwoBank`,
  `Papers.arxiv_2610_37795.two_le_card_standardRealUniqueBins_four`,
  `Papers.arxiv_2610_37795.retainsUniqueRealBins_standardRealUniqueBins_four`,
  `Papers.arxiv_2610_37795.windowedFrame_altTwoSignal_ne_zero`,
  `Papers.arxiv_2610_37795.observationBuffer_altTwoSignal_eq`,
  `Papers.arxiv_2610_37795.altTwoRawLoss_zero_eq_one`,
  `Papers.arxiv_2610_37795.altTwoRawLoss_one_eq`,
  `Papers.arxiv_2610_37795.one_lt_half_add_inv_logb_two_three`,
  `Papers.arxiv_2610_37795.altTwoGapConst_pos`,
  `Papers.arxiv_2610_37795.altTwoSignalLoss_zero_eq_zero`,
  `Papers.arxiv_2610_37795.altTwoSignalLoss_one_eq`,
  `Papers.arxiv_2610_37795.not_tendsto_zero_altTwoSignalLoss_excess_div`: end-to-end U-STFT
  signal counterexample showing the literal limit equality in Corollary 1 fails for a realized
  standardized resolution loss matrix.
* `Papers.arxiv_2610_37795.regretBounds_nonvacuous`: concrete non-degenerate witness for
  Proposition 1, Theorem 2, and Corollary 1.

## Source correspondence

* `paper.tex`, Section IV-C (lines 293–347):
  - Proposition 1 (`paper.tex:293-302`, Eq. (27)):
    `ktCodeLengthConst`, `neg_log_dirichletSchedulePrior_le`.
  - Theorem 2 (`paper.tex:310-322`, Eq. (28)):
    `mixLossRegret`, `mixLossRegret_le`.
  - Corollary 1 (`paper.tex:330-347`, Eq. (29)):
    `fixedWindow_mixLoss_sub_le`, `tendsto_fixedWindow_regretBound_div_atTop`,
    `tendsto_max_zero_fixedWindow_mixLoss_sub_div_atTop`,
    `tendsto_fixedWindow_mixLoss_sub_div_atTop_of_nonneg`,
    `limsup_fixedWindow_mixLoss_sub_div_le_zero`,
    `limsup_fixedWindow_mixLoss_sub_div_le_zero_of_bounded`.

## Formalization notes

* **Proposition 1 and Theorem 2 (`paper.tex:293-322`, Eqs. (27)–(28))**: Since an $M$-frame schedule
  has $M - 1$ transitions, `neg_log_dirichletSchedulePrior_le` and `mixLossRegret_le` make the
  regime $k < M$ explicit (ensuring $k \le M - 1$ segments in $M$ frames and $M/(k+1) > 1$), and
  instantiate the $\mathcal{O}(k)$ linear redundancy term explicitly via the universal constant
  `ktCodeLengthConst = 10`.
* **Corollary 1 (`paper.tex:330-347`)**: `paper.tex:342-346` states the unqualified limit equality
  $\lim_{M \to \infty} \frac{1}{M}(L_M^{\mathrm{mix}} - \sum_{m=1}^M d_{m,s^*}) = 0$ for any
  fixed state $s^*$ with $\pi_0(s^*) > 0$. Because the universal mixture tracks superior states,
  the excess loss relative to a strictly suboptimal fixed state $s^*$ can be strictly negative:
  `tendsto_suboptimalFixedLoss_excess_div_atTop` proves that on `suboptimalFixedLoss` the
  per-frame excess loss converges to $-1 \ne 0$
  (`not_tendsto_zero_suboptimalFixedLoss_excess_div`), and
  `not_tendsto_zero_altTwoSignalLoss_excess_div` proves the same failure end-to-end on the
  realized U-STFT standardized resolution loss `altTwoSignalLoss` generated by `altTwoSignal`.
  The sharp true statements are
  $\limsup_{M \to \infty} \frac{1}{M}(L_M^{\mathrm{mix}} - \sum_{m < M} d_m(s^*)) \le 0$
  (`limsup_fixedWindow_mixLoss_sub_div_le_zero`,
  `limsup_fixedWindow_mixLoss_sub_div_le_zero_of_bounded`), vanishing positive excess
  (`tendsto_max_zero_fixedWindow_mixLoss_sub_div_atTop`), and convergence to $0$ when the excess
  is nonnegative (`tendsto_fixedWindow_mixLoss_sub_div_atTop_of_nonneg`).
-/

public section

namespace Papers.arxiv_2610_37795

open scoped BigOperators

/-! ### Schedule Code Length and Universal Mix-Loss Regret Bounds -/

/-- Universal linear constant $C = 10$ bounding the $\mathcal{O}(k)$ term in the ternary
Krichevsky--Trofimov schedule code-length bound. -/
abbrev ktCodeLengthConst : ℝ := ProbabilityTheory.ternaryDirichletCodeConst

/-- Definitional formula for `ktCodeLengthConst`. -/
theorem ktCodeLengthConst_def : ktCodeLengthConst = 10 :=
  ProbabilityTheory.ternaryDirichletCodeConst_def

/-- Schedule code-length bound (Proposition 1): for any admissible schedule
$\tau \in \mathcal{T}_{k,M}$ with at most $k < M$ non-maintain transitions, the negative log-prior
satisfies
$-\ln P(\tau) \le \ln(1/\pi_{\min}) + 2(k+1)\ln(M/(k+1)) + C k$. -/
theorem neg_log_dirichletSchedulePrior_le {s_max M k : ℕ} (hM : 0 < M) (hk : k < M)
    {π₀ : Fin (s_max + 1) → ℝ} (hπ₀ : ∀ s, 0 < π₀ s)
    {τ : Fin M → Fin (s_max + 1)} (hτ : τ ∈ boundedSwitchSchedules s_max k M) :
    -Real.log (dirichletSchedulePrior hM π₀ τ) ≤
      Real.log (1 / minInitialPrior π₀) +
        2 * ((k : ℝ) + 1) * Real.log ((M : ℝ) / ((k : ℝ) + 1)) +
        ktCodeLengthConst * (k : ℝ) := by
  have hτ_switch : numResolutionChanges τ ≤ k := (mem_boundedSwitchSchedules.mp hτ).2
  set r := actionCount τ .reset
  set g := actionCount τ .grow
  set u := actionCount τ .maintain
  have hrg_le : r + g ≤ k := by rw [actionCount_reset_add_grow_eq]; exact hτ_switch
  have hrgu_eq : r + g + u = M - 1 := actionCount_reset_add_grow_add_maintain τ
  have hπ_min_pos : 0 < minInitialPrior π₀ := minInitialPrior_pos hπ₀
  have hπ_le : minInitialPrior π₀ ≤ π₀ (τ ⟨0, hM⟩) := minInitialPrior_le π₀ (τ ⟨0, hM⟩)
  have hlog_π : -Real.log (π₀ (τ ⟨0, hM⟩)) ≤ Real.log (1 / minInitialPrior π₀) := by
    rw [one_div, Real.log_inv, neg_le_neg_iff]; exact Real.log_le_log hπ_min_pos hπ_le
  have hw_pos : 0 < ProbabilityTheory.ternaryDirichletWeight r g u :=
    ProbabilityTheory.ternaryDirichletWeight_pos r g u
  rw [dirichletSchedulePrior_eq_mul_dirichletMultinomialWeight,
    Real.log_mul (hπ₀ _).ne' hw_pos.ne', neg_add]
  have hw_le := ProbabilityTheory.ternaryDirichletNegLogWeight_le hM hk hrg_le hrgu_eq
  linarith

/-- Cumulative mix-loss regret $\mathcal{R}_M(\tau^*) = L_M^{\mathrm{mix}} - D_M(\tau^*)$ of the
U-STFT under the ternary Dirichlet-multinomial schedule prior relative to a hindsight schedule
$\tau^*$. -/
noncomputable def mixLossRegret {s_max M : ℕ} (hM : 0 < M) (π₀ : Fin (s_max + 1) → ℝ)
    (β : ℝ) (d : Fin M → Fin (s_max + 1) → ℝ) (τStar : Fin M → Fin (s_max + 1)) : ℝ :=
  mixLoss (dirichletSchedulePrior hM π₀) β d - cumulativeLoss d τStar

/-- Definitional formula for `mixLossRegret`. -/
theorem mixLossRegret_def {s_max M : ℕ} (hM : 0 < M) (π₀ : Fin (s_max + 1) → ℝ)
    (β : ℝ) (d : Fin M → Fin (s_max + 1) → ℝ) (τStar : Fin M → Fin (s_max + 1)) :
    mixLossRegret hM π₀ β d τStar =
      mixLoss (dirichletSchedulePrior hM π₀) β d - cumulativeLoss d τStar := by rfl

/-- Pointwise evaluation formula for `mixLossRegret`. -/
@[simp, grind =]
theorem mixLossRegret_apply {s_max M : ℕ} (hM : 0 < M) (π₀ : Fin (s_max + 1) → ℝ)
    (β : ℝ) (d : Fin M → Fin (s_max + 1) → ℝ) (τStar : Fin M → Fin (s_max + 1)) :
    mixLossRegret hM π₀ β d τStar =
      mixLoss (dirichletSchedulePrior hM π₀) β d - cumulativeLoss d τStar := by rfl

/-- U-STFT mix-loss regret bound (Theorem 2): for any loss sequence $d$ and any hindsight schedule
$\tau^* \in \mathcal{T}_{k,M}$ with at most $k < M$ resolution changes, the cumulative mix-loss
regret is bounded by
$\beta^{-1}(\ln(1/\pi_{\min}) + 2(k+1)\ln(M/(k+1)) + C k)$. -/
theorem mixLossRegret_le {s_max M k : ℕ} (hM : 0 < M) (hk : k < M)
    {π₀ : Fin (s_max + 1) → ℝ} (hπ₀ : ∀ s, 0 < π₀ s)
    {β : ℝ} (hβ : 0 < β) (d : Fin M → Fin (s_max + 1) → ℝ)
    {τStar : Fin M → Fin (s_max + 1)} (hτ : τStar ∈ boundedSwitchSchedules s_max k M) :
    mixLossRegret hM π₀ β d τStar ≤
      β⁻¹ * (Real.log (1 / minInitialPrior π₀) +
        2 * ((k : ℝ) + 1) * Real.log ((M : ℝ) / ((k : ℝ) + 1)) +
        ktCodeLengthConst * (k : ℝ)) := by
  have hτ_adm : τStar ∈ admissibleSchedules s_max M :=
    boundedSwitchSchedules_subset_admissibleSchedules s_max k M hτ
  have hP_nonneg : ∀ τ ∈ admissibleSchedules s_max M, 0 ≤ dirichletSchedulePrior hM π₀ τ :=
    fun τ _ ↦ dirichletSchedulePrior_nonneg hM (fun s ↦ (hπ₀ s).le) τ
  have hP_pos : 0 < dirichletSchedulePrior hM π₀ τStar :=
    dirichletSchedulePrior_pos hM τStar (hπ₀ _)
  have hdom := mixLoss_le_cumulativeLoss_add hβ hP_nonneg d hτ_adm hP_pos
  have hcode := neg_log_dirichletSchedulePrior_le hM hk hπ₀ hτ
  rw [one_div, Real.log_inv] at hdom
  have hmul := mul_le_mul_of_nonneg_left hcode (inv_pos.mpr hβ).le
  rw [mixLossRegret_apply]; linarith

/-! ### Asymptotic Optimality Relative to Fixed-Window STFT Baselines -/

/-- Finite-sample excess loss bound relative to any fixed-window STFT state $s^*$ (Corollary 1):
$L_M^{\mathrm{mix}} - \sum_{m=1}^M d_{m,s^*} \le \beta^{-1}(\ln(1/\pi_0(s^*)) + 2 \ln M)$. -/
theorem fixedWindow_mixLoss_sub_le {s_max M : ℕ} (hM : 0 < M)
    {π₀ : Fin (s_max + 1) → ℝ} (hπ₀ : ∀ s, 0 ≤ π₀ s)
    {β : ℝ} (hβ : 0 < β) (d : Fin M → Fin (s_max + 1) → ℝ)
    {sStar : Fin (s_max + 1)} (hsStar : 0 < π₀ sStar) :
    mixLoss (dirichletSchedulePrior hM π₀) β d - ∑ m : Fin M, d m sStar ≤
      β⁻¹ * (Real.log (1 / π₀ sStar) + 2 * Real.log (M : ℝ)) := by
  set τStar := constSchedule M sStar
  have hτ_adm : τStar ∈ admissibleSchedules s_max M := constSchedule_mem_admissibleSchedules sStar
  have hP_nonneg : ∀ τ ∈ admissibleSchedules s_max M, 0 ≤ dirichletSchedulePrior hM π₀ τ :=
    fun τ _ ↦ dirichletSchedulePrior_nonneg hM hπ₀ τ
  have hP_pos : 0 < dirichletSchedulePrior hM π₀ τStar :=
    dirichletSchedulePrior_pos hM τStar (by simpa [τStar] using hsStar)
  have hdom := mixLoss_le_cumulativeLoss_add hβ hP_nonneg d hτ_adm hP_pos
  have hr_zero : actionCount τStar .reset = 0 := by
    have h := actionCount_reset_add_grow_eq τStar
    rw [numResolutionChanges_constSchedule] at h; omega
  have hg_zero : actionCount τStar .grow = 0 := by
    have h := actionCount_reset_add_grow_eq τStar
    rw [numResolutionChanges_constSchedule] at h; omega
  have hu_eq : actionCount τStar .maintain = M - 1 := by
    rw [actionCount_maintain_eq, numResolutionChanges_constSchedule, Nat.sub_zero]
  have hw_pos : 0 < ProbabilityTheory.ternaryDirichletWeight 0 0 (M - 1) :=
    ProbabilityTheory.ternaryDirichletWeight_pos 0 0 (M - 1)
  have hlog_prior : Real.log (1 / dirichletSchedulePrior hM π₀ τStar) ≤
      Real.log (1 / π₀ sStar) + 2 * Real.log (M : ℝ) := by
    rw [dirichletSchedulePrior_eq_mul_dirichletMultinomialWeight, hr_zero, hg_zero, hu_eq]
    simp only [τStar, constSchedule_apply]
    rw [one_div, Real.log_inv, Real.log_mul hsStar.ne' hw_pos.ne', one_div, Real.log_inv]
    have hbound := ProbabilityTheory.ternaryDirichletNegLogWeight_le_two_mul_log hM
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlog_prior (inv_pos.mpr hβ).le
  rw [cumulativeLoss_constSchedule] at hdom; linarith

/-- The per-frame fixed-window regret upper bound
$\frac{1}{M} \beta^{-1} (\ln(1/\pi_0(s^*)) + 2 \ln M)$ converges to $0$ as $M \to \infty$. -/
theorem tendsto_fixedWindow_regretBound_div_atTop {s_max : ℕ}
    {π₀ : Fin (s_max + 1) → ℝ} {β : ℝ} (sStar : Fin (s_max + 1)) :
    Filter.Tendsto
      (fun M : ℕ ↦ (β⁻¹ * (Real.log (1 / π₀ sStar) + 2 * Real.log (M : ℝ))) / (M : ℝ))
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun M : ℕ ↦ Real.log (M : ℝ) / (M : ℝ)) Filter.atTop (nhds 0) := by
    have hreal := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simp only [pow_one, one_mul, add_zero] at hreal
    exact hreal.comp tendsto_natCast_atTop_atTop
  have hcomb : Filter.Tendsto
      (fun M : ℕ ↦
        β⁻¹ * (Real.log (1 / π₀ sStar) * (M : ℝ)⁻¹ + 2 * (Real.log (M : ℝ) / (M : ℝ))))
      Filter.atTop (nhds (β⁻¹ * (Real.log (1 / π₀ sStar) * 0 + 2 * 0))) :=
    Filter.Tendsto.const_mul _ ((h1.const_mul _).add (h2.const_mul _))
  simp only [mul_zero, add_zero] at hcomb
  refine hcomb.congr (fun M ↦ ?_); ring

/-- For any infinite sequence of frame losses $d_m$, the time-averaged positive excess loss
$\frac{1}{M} \max(0, L_M^{\mathrm{mix}} - \sum_{m < M} d_m(s^*))$ relative to any fixed window
state $s^*$ with $\pi_0(s^*) > 0$ vanishes as $M \to \infty$. -/
theorem tendsto_max_zero_fixedWindow_mixLoss_sub_div_atTop {s_max : ℕ}
    {π₀ : Fin (s_max + 1) → ℝ} (hπ₀ : ∀ s, 0 ≤ π₀ s)
    {β : ℝ} (hβ : 0 < β) (d : ℕ → Fin (s_max + 1) → ℝ)
    {sStar : Fin (s_max + 1)} (hsStar : 0 < π₀ sStar) :
    Filter.Tendsto
      (fun M : ℕ ↦
        if hM : 0 < M then
          max 0
            (mixLoss (dirichletSchedulePrior hM π₀) β (fun m : Fin M ↦ d m.1) -
              ∑ m : Fin M, d m.1 sStar) / (M : ℝ)
        else 0)
      Filter.atTop (nhds 0) := by
  have hupper : Filter.Tendsto
      (fun M : ℕ ↦ max 0 ((β⁻¹ * (Real.log (1 / π₀ sStar) + 2 * Real.log (M : ℝ))) / (M : ℝ)))
      Filter.atTop (nhds 0) := by
    have hcont : Continuous (fun x : ℝ ↦ max (0 : ℝ) x) := continuous_const.max continuous_id
    have hcomp :=
      (hcont.tendsto 0).comp (tendsto_fixedWindow_regretBound_div_atTop (π₀ := π₀) (β := β) sStar)
    simpa [Function.comp_def] using hcomp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · refine Filter.Eventually.of_forall (fun M ↦ ?_)
    split_ifs with hM
    · exact div_nonneg (le_max_left 0 _) (Nat.cast_nonneg M)
    · exact le_rfl
  · refine Filter.eventually_atTop.mpr ⟨1, fun M hM1 ↦ ?_⟩
    have hM : 0 < M := Nat.lt_of_lt_of_le Nat.zero_lt_one hM1
    split_ifs
    have hbound := div_le_div_of_nonneg_right
      (fixedWindow_mixLoss_sub_le hM hπ₀ hβ (fun m : Fin M ↦ d m.1) hsStar) (Nat.cast_nonneg M)
    rcases le_total 0 (mixLoss (dirichletSchedulePrior hM π₀) β (fun m : Fin M ↦ d m.1) -
        ∑ m : Fin M, d m.1 sStar) with hnonneg | hneg
    · rw [max_eq_right hnonneg]; exact hbound.trans (le_max_right 0 _)
    · rw [max_eq_left hneg, zero_div]; exact le_max_left 0 _

/-- When the universal mixture loss is at least the fixed-window cumulative loss at state $s^*$,
the time-averaged excess resolution loss
$\frac{1}{M} (L_M^{\mathrm{mix}} - \sum_{m < M} d_m(s^*))$ converges to $0$ as $M \to \infty$. -/
theorem tendsto_fixedWindow_mixLoss_sub_div_atTop_of_nonneg {s_max : ℕ}
    {π₀ : Fin (s_max + 1) → ℝ} (hπ₀ : ∀ s, 0 ≤ π₀ s)
    {β : ℝ} (hβ : 0 < β) (d : ℕ → Fin (s_max + 1) → ℝ)
    {sStar : Fin (s_max + 1)} (hsStar : 0 < π₀ sStar)
    (hnonneg : ∀ (M : ℕ) (hM : 0 < M),
      ∑ m : Fin M, d m.1 sStar ≤
        mixLoss (dirichletSchedulePrior hM π₀) β (fun m : Fin M ↦ d m.1)) :
    Filter.Tendsto
      (fun M : ℕ ↦
        if hM : 0 < M then
          (mixLoss (dirichletSchedulePrior hM π₀) β (fun m : Fin M ↦ d m.1) -
            ∑ m : Fin M, d m.1 sStar) / (M : ℝ)
        else 0)
      Filter.atTop (nhds 0) := by
  have hmax := tendsto_max_zero_fixedWindow_mixLoss_sub_div_atTop hπ₀ hβ d hsStar
  refine hmax.congr (fun M ↦ ?_)
  split_ifs with hM
  · rw [max_eq_right (sub_nonneg.mpr (hnonneg M hM))]
  · rfl

/-- Sharp upper-limit form of Corollary 1: whenever the per-frame excess loss sequence is
cobounded below, its upper limit as $M \to \infty$ is nonpositive:
$\limsup_{M \to \infty} \frac{1}{M}(L_M^{\mathrm{mix}} - \sum_{m < M} d_m(s^*)) \le 0$. -/
theorem limsup_fixedWindow_mixLoss_sub_div_le_zero {s_max : ℕ}
    {π₀ : Fin (s_max + 1) → ℝ} (hπ₀ : ∀ s, 0 ≤ π₀ s)
    {β : ℝ} (hβ : 0 < β) (d : ℕ → Fin (s_max + 1) → ℝ)
    {sStar : Fin (s_max + 1)} (hsStar : 0 < π₀ sStar)
    (hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun M : ℕ ↦
        if hM : 0 < M then
          (mixLoss (dirichletSchedulePrior hM π₀) β (fun m : Fin M ↦ d m.1) -
            ∑ m : Fin M, d m.1 sStar) / (M : ℝ)
        else 0)) :
    Filter.limsup
      (fun M : ℕ ↦
        if hM : 0 < M then
          (mixLoss (dirichletSchedulePrior hM π₀) β (fun m : Fin M ↦ d m.1) -
            ∑ m : Fin M, d m.1 sStar) / (M : ℝ)
        else 0)
      Filter.atTop ≤ 0 := by
  have hg : Filter.Tendsto
      (fun M : ℕ ↦ (β⁻¹ * (Real.log (1 / π₀ sStar) + 2 * Real.log (M : ℝ))) / (M : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_fixedWindow_regretBound_div_atTop sStar
  have hle :
      (fun M : ℕ ↦
        if hM : 0 < M then
          (mixLoss (dirichletSchedulePrior hM π₀) β (fun m : Fin M ↦ d m.1) -
            ∑ m : Fin M, d m.1 sStar) / (M : ℝ)
        else 0) ≤ᶠ[Filter.atTop]
      (fun M : ℕ ↦ (β⁻¹ * (Real.log (1 / π₀ sStar) + 2 * Real.log (M : ℝ))) / (M : ℝ)) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun M hM1 ↦ ?_⟩
    have hM : 0 < M := Nat.lt_of_lt_of_le Nat.zero_lt_one hM1
    simp only [hM, ↓reduceDIte]
    exact div_le_div_of_nonneg_right
      (fixedWindow_mixLoss_sub_le hM hπ₀ hβ (fun m : Fin M ↦ d m.1) hsStar) (Nat.cast_nonneg M)
  have hlim := Filter.limsup_le_limsup hle hcobdd hg.isBoundedUnder_le
  rwa [hg.limsup_eq] at hlim

/-- Sharp upper-limit form of Corollary 1 under concrete boundedness hypotheses: if $\pi_0$ is a
probability distribution with $\pi_0(s^*) > 0$ and the frame losses are nonnegative and uniformly
bounded above at $s^*$, then
$\limsup_{M \to \infty} \frac{1}{M}(L_M^{\mathrm{mix}} - \sum_{m < M} d_m(s^*)) \le 0$. -/
theorem limsup_fixedWindow_mixLoss_sub_div_le_zero_of_bounded {s_max : ℕ}
    {π₀ : Fin (s_max + 1) → ℝ} (hπ₀_nonneg : ∀ s, 0 ≤ π₀ s) (hπ₀_sum : ∑ s, π₀ s = 1)
    {β : ℝ} (hβ : 0 < β) (d : ℕ → Fin (s_max + 1) → ℝ)
    (hd_nonneg : ∀ m s, 0 ≤ d m s) {sStar : Fin (s_max + 1)} (hsStar : 0 < π₀ sStar)
    (hd_bdd : ∃ B : ℝ, ∀ m, d m sStar ≤ B) :
    Filter.limsup
      (fun M : ℕ ↦
        if hM : 0 < M then
          (mixLoss (dirichletSchedulePrior hM π₀) β (fun m : Fin M ↦ d m.1) -
            ∑ m : Fin M, d m.1 sStar) / (M : ℝ)
        else 0)
      Filter.atTop ≤ 0 := by
  rcases hd_bdd with ⟨B, hB⟩
  refine limsup_fixedWindow_mixLoss_sub_div_le_zero hπ₀_nonneg hβ d hsStar ?_
  refine Filter.isCoboundedUnder_le_of_le Filter.atTop (x := min (0 : ℝ) (-B)) (fun M ↦ ?_)
  split_ifs with hM
  · have hmix_nonneg : 0 ≤ mixLoss (dirichletSchedulePrior hM π₀) β (fun m : Fin M ↦ d m.1) :=
      mixLoss_dirichletSchedulePrior_nonneg hM hπ₀_nonneg hπ₀_sum hβ (fun m s ↦ hd_nonneg m.1 s)
    have hsum_le : ∑ m : Fin M, d m.1 sStar ≤ (M : ℝ) * B := by
      calc
        ∑ m : Fin M, d m.1 sStar ≤ ∑ _m : Fin M, B := Finset.sum_le_sum (fun m _ ↦ hB m.1)
        _ = (M : ℝ) * B := by simp
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hdiv_ge : -B ≤
        (mixLoss (dirichletSchedulePrior hM π₀) β (fun m : Fin M ↦ d m.1) -
          ∑ m : Fin M, d m.1 sStar) / (M : ℝ) := by
      rw [le_div_iff₀ hM_pos]
      linarith
    exact (min_le_right 0 (-B)).trans hdiv_ge
  · exact min_le_left 0 (-B)

/-! ### Source-Note Counterexample for Literal Corollary 1 Equality -/

/-- Constant nonnegative frame loss sequence assigning loss $0$ to state $s = 0$ and loss $1$ to
the strictly suboptimal state $s^* = 1$. -/
def suboptimalFixedLoss : ℕ → Fin 2 → ℝ := fun _ s ↦ if s.1 = 1 then 1 else 0

/-- Definitional formula for `suboptimalFixedLoss`. -/
theorem suboptimalFixedLoss_def :
    suboptimalFixedLoss = fun _ s ↦ if s.1 = 1 then 1 else 0 := by rfl

/-- Pointwise evaluation formula for `suboptimalFixedLoss`. -/
@[simp, grind =]
theorem suboptimalFixedLoss_apply (m : ℕ) (s : Fin 2) :
    suboptimalFixedLoss m s = if s.1 = 1 then 1 else 0 := by rfl

/-- On `suboptimalFixedLoss` with uniform prior $\pi_0 \equiv 1/2$ and $\beta = 1$, the
time-averaged excess loss relative to the suboptimal fixed state $s^* = 1$ converges to $-1$. -/
theorem tendsto_suboptimalFixedLoss_excess_div_atTop :
    Filter.Tendsto
      (fun M : ℕ ↦
        if hM : 0 < M then
          (mixLoss (dirichletSchedulePrior hM (fun _ : Fin 2 ↦ (1 / 2 : ℝ))) 1
            (fun m : Fin M ↦ suboptimalFixedLoss m.1) -
            ∑ m : Fin M, suboptimalFixedLoss m.1 ⟨1, by decide⟩) / (M : ℝ)
        else 0)
      Filter.atTop (nhds (-1 : ℝ)) := by
  let π₀ : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hπ₀_nonneg : ∀ s : Fin 2, 0 ≤ π₀ s := fun _ ↦ by norm_num
  have hπ₀_sum : ∑ s : Fin 2, π₀ s = 1 := by simp [π₀]
  have hπ₀_pos0 : 0 < π₀ ⟨0, by decide⟩ := by norm_num
  have hupper : Filter.Tendsto
      (fun M : ℕ ↦
        (-1 : ℝ) +
          ((1 : ℝ)⁻¹ * (Real.log (1 / π₀ ⟨0, by decide⟩) + 2 * Real.log (M : ℝ))) / (M : ℝ))
      Filter.atTop (nhds (-1 : ℝ)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (-1 : ℝ))).add
        (tendsto_fixedWindow_regretBound_div_atTop (π₀ := π₀) (β := 1) ⟨0, by decide⟩)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun M hM1 ↦ ?_⟩
    have hM : 0 < M := Nat.lt_of_lt_of_le Nat.zero_lt_one hM1
    simp only [hM, ↓reduceDIte]
    have hd_nonneg : ∀ (m : Fin M) (s : Fin 2), 0 ≤ suboptimalFixedLoss m.1 s := by
      intro m s; rw [suboptimalFixedLoss_apply]; split_ifs <;> norm_num
    have hmix_nonneg :
        0 ≤ mixLoss (dirichletSchedulePrior hM π₀) 1 (fun m : Fin M ↦ suboptimalFixedLoss m.1) :=
      mixLoss_dirichletSchedulePrior_nonneg hM hπ₀_nonneg hπ₀_sum zero_lt_one hd_nonneg
    have hsum1 : ∑ m : Fin M, suboptimalFixedLoss m.1 ⟨1, by decide⟩ = (M : ℝ) := by
      simp [suboptimalFixedLoss_apply]
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    rw [hsum1, le_div_iff₀ hM_pos]
    linarith
  · refine Filter.eventually_atTop.mpr ⟨1, fun M hM1 ↦ ?_⟩
    have hM : 0 < M := Nat.lt_of_lt_of_le Nat.zero_lt_one hM1
    simp only [hM, ↓reduceDIte]
    have hbound0 := fixedWindow_mixLoss_sub_le hM hπ₀_nonneg zero_lt_one
      (fun m : Fin M ↦ suboptimalFixedLoss m.1) (sStar := ⟨0, by decide⟩) hπ₀_pos0
    have hsum0 : ∑ m : Fin M, suboptimalFixedLoss m.1 ⟨0, by decide⟩ = 0 := by
      simp [suboptimalFixedLoss_apply]
    have hsum1 : ∑ m : Fin M, suboptimalFixedLoss m.1 ⟨1, by decide⟩ = (M : ℝ) := by
      simp [suboptimalFixedLoss_apply]
    rw [hsum0, sub_zero] at hbound0
    have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    rw [hsum1, sub_div, div_self hM_ne]
    linarith [div_le_div_of_nonneg_right hbound0 hM_nonneg]

/-- Disproof of the literal limit equality in Corollary 1: on the nonnegative loss sequence
`suboptimalFixedLoss` with uniform prior $\pi_0 \equiv 1/2$ and $\beta = 1$, the per-frame excess
loss relative to $s^* = 1$ does not converge to $0$. -/
theorem not_tendsto_zero_suboptimalFixedLoss_excess_div :
    ¬ Filter.Tendsto
      (fun M : ℕ ↦
        if hM : 0 < M then
          (mixLoss (dirichletSchedulePrior hM (fun _ : Fin 2 ↦ (1 / 2 : ℝ))) 1
            (fun m : Fin M ↦ suboptimalFixedLoss m.1) -
            ∑ m : Fin M, suboptimalFixedLoss m.1 ⟨1, by decide⟩) / (M : ℝ)
        else 0)
      Filter.atTop (nhds (0 : ℝ)) := by
  intro hzero
  have hEq : (-1 : ℝ) = 0 :=
    tendsto_nhds_unique tendsto_suboptimalFixedLoss_excess_div_atTop hzero
  norm_num at hEq

/-! ### End-to-End U-STFT Signal Counterexample for Literal Corollary 1 Equality -/

/-- Period-2 alternating indicator signal $x[n] = \mathbf{1}_{2 \mid n}$ taking value $1$ on even
sample indices and $0$ on odd sample indices. -/
def altTwoSignal (n : ℕ) : ℝ := if n % 2 = 0 then 1 else 0

/-- Function-level definitional formula for `altTwoSignal`. -/
theorem altTwoSignal_def : altTwoSignal = fun n : ℕ ↦ if n % 2 = 0 then 1 else 0 := by rfl

/-- Pointwise evaluation formula for `altTwoSignal`. -/
@[simp, grind =]
theorem altTwoSignal_apply (n : ℕ) : altTwoSignal n = if n % 2 = 0 then 1 else 0 := by rfl

private theorem windowSupport_two_le_four (s : Fin 2) : windowSupport 2 s.1 ≤ 4 := by
  rw [windowSupport_apply]
  omega

private theorem normalizedResolutionLoss_congr_L {N L₁ L₂ : ℕ} (hL : L₁ = L₂)
    (hLN₁ : L₁ ≤ N) (hLN₂ : L₂ ≤ N) (K : Finset (Fin N)) (α : Fin N → ℝ) (z : Fin N → ℂ) :
    normalizedResolutionLoss hLN₁ K α z = normalizedResolutionLoss hLN₂ K α z := by
  subst hL
  rfl

private theorem standardRealUniqueBins_four_eq :
    standardRealUniqueBins 4 = {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by
  ext k
  rw [mem_standardRealUniqueBins]
  fin_cases k <;> decide

private theorem card_standardRealUniqueBins_four : (standardRealUniqueBins 4).card = 3 := by
  rw [standardRealUniqueBins_four_eq]
  decide

/-- Realized per-frame raw normalized Rényi resolution loss $\ell_{m,s}$ on `altTwoSignal` at
frame $m + 1$ for the 2-state causal bank ($H = 2$, $N = 4$, $s_{\max} = \mathrm{maxState}\,4\,2 =
1$, $\mathcal{K} = \mathrm{standardRealUniqueBins}\,4$, $\alpha \equiv 1$, and uniform tapers
`uniformTaper 4 (windowSupport 2 s.1)`). -/
noncomputable def altTwoRawLoss (m : ℕ) (s : Fin 2) : ℝ :=
  normalizedResolutionLoss (L := windowSupport 2 s.1)
    (by rw [windowSupport_apply]; omega) (standardRealUniqueBins 4) (fun _ ↦ 1)
    (realToComplexFrame
      (windowedFrame (uniformTaper 4 (windowSupport 2 s.1))
        (observationBuffer 2 4 altTwoSignal (m + 1))))

/-- Function-level definitional formula for `altTwoRawLoss`. -/
theorem altTwoRawLoss_def (m : ℕ) :
    altTwoRawLoss m = fun s : Fin 2 ↦
      normalizedResolutionLoss (L := windowSupport 2 s.1)
        (by rw [windowSupport_apply]; omega) (standardRealUniqueBins 4) (fun _ ↦ 1)
        (realToComplexFrame
          (windowedFrame (uniformTaper 4 (windowSupport 2 s.1))
            (observationBuffer 2 4 altTwoSignal (m + 1)))) := by rfl

/-- Pointwise evaluation formula for `altTwoRawLoss`. -/
@[simp, grind =]
theorem altTwoRawLoss_apply (m : ℕ) (s : Fin 2) :
    altTwoRawLoss m s =
      normalizedResolutionLoss (L := windowSupport 2 s.1)
        (by rw [windowSupport_apply]; omega) (standardRealUniqueBins 4) (fun _ ↦ 1)
        (realToComplexFrame
          (windowedFrame (uniformTaper 4 (windowSupport 2 s.1))
            (observationBuffer 2 4 altTwoSignal (m + 1)))) := by rfl

/-- Across-candidate standardized resolution loss $d_{m,s}$ generated end-to-end by `altTwoSignal`
at frame $m + 1$ with stabilization parameter $\varepsilon = 10^{-6}$. -/
noncomputable def altTwoSignalLoss (m : ℕ) : Fin 2 → ℝ :=
  standardizedLoss Finset.univ Finset.univ_nonempty (1 / 10 ^ 6 : ℝ) (altTwoRawLoss m)

/-- Function-level definitional formula for `altTwoSignalLoss`. -/
theorem altTwoSignalLoss_def (m : ℕ) :
    altTwoSignalLoss m =
      standardizedLoss Finset.univ Finset.univ_nonempty (1 / 10 ^ 6 : ℝ) (altTwoRawLoss m) := by
  rfl

/-- Pointwise evaluation formula for `altTwoSignalLoss`. -/
@[simp, grind =]
theorem altTwoSignalLoss_apply (m : ℕ) (s : Fin 2) :
    altTwoSignalLoss m s =
      standardizedLoss Finset.univ Finset.univ_nonempty (1 / 10 ^ 6 : ℝ) (altTwoRawLoss m) s := by
  rfl

/-- Each uniform taper in the 2-state causal bank ($H = 2$, $N = 4$) satisfies the candidate taper
specification `IsCandidateTaper`. -/
theorem isCandidateTaper_altTwoBank (s : Fin 2) :
    IsCandidateTaper 4 (windowSupport 2 s.1) (uniformTaper 4 (windowSupport 2 s.1)) :=
  isCandidateTaper_uniformTaper (windowSupport_pos (by decide) s.1)
    (windowSupport_two_le_four s)

/-- The retained unique-bin frequency set `standardRealUniqueBins 4` has cardinality $3 \ge 2$. -/
theorem two_le_card_standardRealUniqueBins_four : 2 ≤ (standardRealUniqueBins 4).card := by
  rw [card_standardRealUniqueBins_four]
  decide

/-- The retained unique-bin frequency set `standardRealUniqueBins 4` preserves all
conjugate-symmetric real DFT bins. -/
theorem retainsUniqueRealBins_standardRealUniqueBins_four :
    RetainsUniqueRealBins (standardRealUniqueBins 4) :=
  retainsUniqueRealBins_standardRealUniqueBins 4

/-- At every frame $m + 1$ and state $s \in \mathrm{Fin}\,2$, the windowed frame of `altTwoSignal`
is non-zero. -/
theorem windowedFrame_altTwoSignal_ne_zero (m : ℕ) (s : Fin 2) :
    windowedFrame (uniformTaper 4 (windowSupport 2 s.1))
      (observationBuffer 2 4 altTwoSignal (m + 1)) ≠ 0 := by
  intro h
  have h2 := congr_fun h ⟨2, by decide⟩
  have hge : 4 ≤ frameBoundary 2 (m + 1) + 2 := by rw [frameBoundary_apply]; omega
  have hbuf : observationBuffer 2 4 altTwoSignal (m + 1) ⟨2, by decide⟩ = 1 := by
    rw [observationBuffer_eq_signal 2 4 altTwoSignal (m + 1) ⟨2, by decide⟩ hge,
      altTwoSignal_apply]
    have heven : (frameBoundary 2 (m + 1) + 2 - 4) % 2 = 0 := by
      rw [frameBoundary_apply]; omega
    split_ifs with h_if
    · rfl
    · exact absurd heven h_if
  have hsupp : 4 - windowSupport 2 s.1 ≤ 2 := by rw [windowSupport_apply]; omega
  have hpos : (windowSupport 2 s.1 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (windowSupport_pos (by decide) s.1).ne'
  rw [windowedFrame_apply, uniformTaper_apply] at h2
  split_ifs at h2 with h_if
  · rw [hbuf, mul_one, Pi.zero_apply, inv_eq_zero] at h2
    exact hpos h2
  · exact absurd hsupp h_if

/-- For every frame index $m \ge 1$, the causal 4-sample observation buffer of `altTwoSignal` at
frame $m + 1$ equals the alternating vector `![1, 0, 1, 0]`. -/
theorem observationBuffer_altTwoSignal_eq {m : ℕ} (hm : 1 ≤ m) :
    observationBuffer 2 4 altTwoSignal (m + 1) =
      fun ν : Fin 4 ↦ if ν.1 % 2 = 0 then (1 : ℝ) else 0 := by
  ext ν
  have hge : 4 ≤ frameBoundary 2 (m + 1) + ν.1 := by rw [frameBoundary_apply]; omega
  rw [observationBuffer_eq_signal 2 4 altTwoSignal (m + 1) ν hge, altTwoSignal_apply]
  have hmod : (frameBoundary 2 (m + 1) + ν.1 - 4) % 2 = ν.1 % 2 := by
    rw [frameBoundary_apply]; omega
  rw [hmod]

/-- For every frame index $m \ge 1$, the short window $s = 0$ ($L_0 = 2$) attains raw resolution
loss $\ell_{m,0} = 1$ on `altTwoSignal`. -/
theorem altTwoRawLoss_zero_eq_one {m : ℕ} (hm : 1 ≤ m) :
    altTwoRawLoss m ⟨0, by decide⟩ = 1 := by
  have hframe :
      realToComplexFrame
          (windowedFrame (uniformTaper 4 (windowSupport 2 0))
            (observationBuffer 2 4 altTwoSignal (m + 1))) =
        (1 / 2 : ℂ) • rightPadComplex (N := 4) (Pi.single (0 : Fin 2) (1 : ℂ)) := by
    ext ν
    rw [realToComplexFrame_apply, windowedFrame_apply, observationBuffer_altTwoSignal_eq hm,
      uniformTaper_apply, windowSupport_zero, Pi.smul_apply, smul_eq_mul, rightPadComplex_apply]
    fin_cases ν <;> simp
  rw [altTwoRawLoss_apply,
    normalizedResolutionLoss_congr_L (windowSupport_zero 2)
      (by rw [windowSupport_apply]; omega) (by decide : 2 ≤ 4),
    hframe, normalizedResolutionLoss_smul _ _ _ (by norm_num : (1 / 2 : ℂ) ≠ 0),
    normalizedResolutionLoss_apply]
  have ht_pmf :
      temporalEnergyPMF (by decide : 2 ≤ 4)
          (rightPadComplex (N := 4) (Pi.single (0 : Fin 2) (1 : ℂ))) =
        Pi.single (0 : Fin 2) (1 : ℝ) := by
    ext ℓ
    rw [temporalEnergyPMF_rightPadComplex]
    have hE : frameEnergy (Pi.single (0 : Fin 2) (1 : ℂ)) = 1 := by
      rw [frameEnergy_apply, Fin.sum_univ_two]; simp
    rw [hE, div_one]
    fin_cases ℓ <;> simp
  have ht_ent :
      renyiEntropy3
          (temporalEnergyPMF (by decide : 2 ≤ 4)
            (rightPadComplex (N := 4) (Pi.single (0 : Fin 2) (1 : ℂ)))) = 0 := by
    rw [ht_pmf, renyiEntropy3_apply, Fin.sum_univ_two]
    simp [Real.logb_one]
  have : Nonempty (standardRealUniqueBins 4) :=
    ⟨⟨⟨0, by decide⟩, (mem_standardRealUniqueBins _).mpr (by decide)⟩⟩
  have hs_pmf :
      spectralEnergyPMF (standardRealUniqueBins 4) (fun _ ↦ 1)
          (unitaryDFT (rightPadComplex (N := 4) (Pi.single (0 : Fin 2) (1 : ℂ)))) =
        fun _ : standardRealUniqueBins 4 ↦
          1 / (Fintype.card (standardRealUniqueBins 4) : ℝ) := by
    ext k
    rw [spectralEnergyPMF_single_of_norm_eq_one (by decide : 0 < 4)
      (by decide : 2 ≤ 4) _ _ (0 : Fin 2) (by simp) k]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Fintype.card_coe]
  have hlog3_ne : Real.logb 2 ((standardRealUniqueBins 4).card : ℝ) ≠ 0 := by
    rw [card_standardRealUniqueBins_four]
    exact (Real.logb_pos (by norm_num) (by norm_num : (1 : ℝ) < 3)).ne'
  have hs_ent :
      renyiEntropy3
          (spectralEnergyPMF (standardRealUniqueBins 4) (fun _ ↦ 1)
            (unitaryDFT (rightPadComplex (N := 4) (Pi.single (0 : Fin 2) (1 : ℂ))))) =
        Real.logb 2 ((standardRealUniqueBins 4).card : ℝ) := by
    rw [hs_pmf, renyiEntropy3_uniform, Fintype.card_coe]
  rw [ht_ent, zero_div, zero_add, hs_ent, div_self hlog3_ne]

/-- For every frame index $m \ge 1$, the long window $s = 1$ ($L_1 = 4$) attains raw resolution loss
$\ell_{m,1} = \frac{1}{2} + \frac{1}{\log_2 3}$ on `altTwoSignal`. -/
theorem altTwoRawLoss_one_eq {m : ℕ} (hm : 1 ≤ m) :
    altTwoRawLoss m ⟨1, by decide⟩ = 1 / 2 + 1 / Real.logb 2 3 := by
  let z₀ : Fin 4 → ℂ := fun ν ↦ if ν.1 % 2 = 0 then 1 else 0
  have hws1 : windowSupport 2 1 = 4 := by rw [windowSupport_apply]
  have hframe :
      realToComplexFrame
          (windowedFrame (uniformTaper 4 (windowSupport 2 1))
            (observationBuffer 2 4 altTwoSignal (m + 1))) =
        (1 / 4 : ℂ) • z₀ := by
    ext ν
    rw [realToComplexFrame_apply, windowedFrame_apply, observationBuffer_altTwoSignal_eq hm,
      uniformTaper_apply, hws1, Pi.smul_apply, smul_eq_mul]
    fin_cases ν <;> simp [z₀]
  have hws1_le : windowSupport 2 1 ≤ 4 := by rw [hws1]
  rw [altTwoRawLoss_apply,
    normalizedResolutionLoss_congr_L hws1 hws1_le (by decide : 4 ≤ 4),
    hframe, normalizedResolutionLoss_smul _ _ _ (by norm_num : (1 / 4 : ℂ) ≠ 0),
    normalizedResolutionLoss_apply]
  have hE : frameEnergy z₀ = 2 := by
    rw [frameEnergy_apply, Fin.sum_univ_four]
    simp [z₀]
    norm_num
  have ht_sum :
      ∑ ℓ : Fin 4, (temporalEnergyPMF (by decide : 4 ≤ 4) z₀ ℓ) ^ 3 = (1 / 4 : ℝ) := by
    simp only [temporalEnergyPMF_apply, hE, Nat.sub_self, zero_add, Fin.sum_univ_four]
    simp [z₀]; norm_num
  have hlog_quarter : Real.logb 2 (1 / 4 : ℝ) = -2 := by
    rw [one_div, Real.logb_inv, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]
    norm_num
  have hlog_four : Real.logb 2 ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]
    norm_num
  have ht_term :
      renyiEntropy3 (temporalEnergyPMF (by decide : 4 ≤ 4) z₀) / Real.logb 2 ((4 : ℕ) : ℝ) =
        1 / 2 := by
    rw [renyiEntropy3_apply, ht_sum, hlog_quarter, hlog_four]
    norm_num
  have hDFT_eq : ∀ k : Fin 4,
      unitaryDFT z₀ k =
        (1 / 2 : ℂ) * (1 + Complex.exp (-(Real.pi * Complex.I * (k.1 : ℂ)))) := by
    intro k
    rw [unitaryDFT_apply, Fin.sum_univ_four]
    have hsqrt4 : (Real.sqrt ((4 : ℕ) : ℝ) : ℂ) = 2 := by
      rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    have hz0 : z₀ 0 = 1 := by simp [z₀]
    have hz1 : z₀ 1 = 0 := by simp [z₀]
    have hz2 : z₀ 2 = 1 := by simp [z₀]
    have hz3 : z₀ 3 = 0 := by simp [z₀]
    rw [hsqrt4, hz0, hz1, hz2, hz3]
    simp only [Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_div, Complex.exp_zero, mul_one,
      zero_mul, add_zero, Fin.val_two]
    have hexp_eq :
        -2 * (Real.pi : ℂ) * Complex.I * (k.1 : ℂ) * ((2 : ℕ) : ℂ) / ((4 : ℕ) : ℂ) =
          -(Real.pi * Complex.I * (k.1 : ℂ)) := by norm_num; ring
    rw [hexp_eq]
    ring
  have hdft0 : ‖unitaryDFT z₀ ⟨0, by decide⟩‖ ^ 2 = 1 := by
    rw [hDFT_eq ⟨0, by decide⟩]
    have hval : (1 / 2 : ℂ) * (1 +
      Complex.exp (-(Real.pi * Complex.I * ((⟨0, by decide⟩ : Fin 4).1 :
        ℂ)))) = ((1 : ℝ) : ℂ) := by norm_num
    rw [hval, Complex.norm_real]
    norm_num
  have hdft1 : ‖unitaryDFT z₀ ⟨1, by decide⟩‖ ^ 2 = 0 := by
    rw [hDFT_eq ⟨1, by decide⟩]
    simp [Complex.exp_neg, Complex.exp_pi_mul_I]
  have hdft2 : ‖unitaryDFT z₀ ⟨2, by decide⟩‖ ^ 2 = 1 := by
    rw [hDFT_eq ⟨2, by decide⟩]
    have hexp2 : Complex.exp (-(Real.pi * Complex.I * ((⟨2, by decide⟩ : Fin 4).1 : ℂ))) = 1 := by
      rw [show -(Real.pi * Complex.I * ((⟨2, by decide⟩ : Fin 4).1 : ℂ)) =
        -(2 * Real.pi * Complex.I) by norm_num; ring,
        Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
    have hval : (1 / 2 : ℂ) * (1 +
      Complex.exp (-(Real.pi * Complex.I * ((⟨2, by decide⟩ : Fin 4).1 :
        ℂ)))) = ((1 : ℝ) : ℂ) := by
      rw [hexp2]
      norm_num
    rw [hval, Complex.norm_real]
    norm_num
  have hW : weightedSpectralEnergy (standardRealUniqueBins 4) (fun _ ↦ 1) (unitaryDFT z₀) = 2 := by
    rw [weightedSpectralEnergy_apply, standardRealUniqueBins_four_eq]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hdft0, hdft1, hdft2]
    norm_num
  have hs_sum :
      ∑ k : standardRealUniqueBins 4,
          (spectralEnergyPMF (standardRealUniqueBins 4) (fun _ ↦ 1) (unitaryDFT z₀) k) ^ 3 =
        (1 / 4 : ℝ) := by
    simp only [spectralEnergyPMF_apply, hW, one_mul]
    rw [Finset.sum_coe_sort (standardRealUniqueBins 4)
      (fun j ↦ (‖unitaryDFT z₀ j‖ ^ 2 / (2 : ℝ)) ^ 3)]
    rw [standardRealUniqueBins_four_eq]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hdft0, hdft1, hdft2]
    norm_num
  have hs_term :
      renyiEntropy3
          (spectralEnergyPMF (standardRealUniqueBins 4) (fun _ ↦ 1) (unitaryDFT z₀)) /
          Real.logb 2 ((standardRealUniqueBins 4).card : ℝ) =
        1 / Real.logb 2 3 := by
    rw [renyiEntropy3_apply, hs_sum, hlog_quarter, card_standardRealUniqueBins_four]
    norm_num
  rw [ht_term, hs_term]

/-- The raw resolution loss at $s = 1$ strictly exceeds the loss $1$ at $s = 0$ on
`altTwoSignal`: $1 < \frac{1}{2} + \frac{1}{\log_2 3}$. -/
theorem one_lt_half_add_inv_logb_two_three : (1 : ℝ) < 1 / 2 + 1 / Real.logb 2 3 := by
  have hlog3_pos : 0 < Real.logb 2 3 := Real.logb_pos (by norm_num) (by norm_num)
  have hlog3_lt : Real.logb 2 3 < 2 := by
    have hlt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < 4)
    have h4 : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]
      norm_num
    linarith
  have hinv : (1 / 2 : ℝ) < 1 / Real.logb 2 3 := by
    rw [one_div, one_div]
    exact inv_strictAnti₀ hlog3_pos hlog3_lt
  linarith

/-- Explicit strictly positive standardized loss gap $c > 0$ assigned to the suboptimal state
$s^* = 1$ on `altTwoSignal` at every frame $m \ge 1$. -/
noncomputable def altTwoGapConst : ℝ :=
  ((1 / 2 + 1 / Real.logb 2 3) - 1) /
    (candidateStd Finset.univ
        (fun s : Fin 2 ↦ if s.1 = 0 then 1 else 1 / 2 + 1 / Real.logb 2 3) +
      1 / 10 ^ 6)

/-- Definitional formula for `altTwoGapConst`. -/
theorem altTwoGapConst_def :
    altTwoGapConst =
      ((1 / 2 + 1 / Real.logb 2 3) - 1) /
        (candidateStd Finset.univ
            (fun s : Fin 2 ↦ if s.1 = 0 then 1 else 1 / 2 + 1 / Real.logb 2 3) +
          1 / 10 ^ 6) := by rfl

/-- The standardized loss gap `altTwoGapConst` is strictly positive. -/
theorem altTwoGapConst_pos : 0 < altTwoGapConst := by
  rw [altTwoGapConst_def]
  exact div_pos (sub_pos.mpr one_lt_half_add_inv_logb_two_three)
    (add_pos_of_nonneg_of_pos (candidateStd_nonneg _ _) (by norm_num))

private theorem altTwoRawLoss_eq_template {m : ℕ} (hm : 1 ≤ m) :
    altTwoRawLoss m = fun s : Fin 2 ↦ if s.1 = 0 then 1 else 1 / 2 + 1 / Real.logb 2 3 := by
  ext s
  fin_cases s
  · simpa using altTwoRawLoss_zero_eq_one hm
  · simpa using altTwoRawLoss_one_eq hm

/-- For every frame $m \ge 1$, the optimal short window $s = 0$ receives standardized resolution
loss $d_{m,0} = 0$ on `altTwoSignal`. -/
theorem altTwoSignalLoss_zero_eq_zero {m : ℕ} (hm : 1 ≤ m) :
    altTwoSignalLoss m ⟨0, by decide⟩ = 0 := by
  rw [altTwoSignalLoss_apply]
  refine standardizedLoss_eq_zero_of_isMinOn Finset.univ Finset.univ_nonempty _ _
    (Finset.mem_univ _) (fun j _ ↦ ?_)
  fin_cases j
  · exact le_rfl
  · rw [altTwoRawLoss_zero_eq_one hm, altTwoRawLoss_one_eq hm]
    exact one_lt_half_add_inv_logb_two_three.le

/-- For every frame $m \ge 1$, the suboptimal long window $s = 1$ receives constant strictly
positive standardized resolution loss $d_{m,1} = \mathrm{altTwoGapConst}$ on `altTwoSignal`. -/
theorem altTwoSignalLoss_one_eq {m : ℕ} (hm : 1 ≤ m) :
    altTwoSignalLoss m ⟨1, by decide⟩ = altTwoGapConst := by
  let ℓ₀ : Fin 2 → ℝ := fun s ↦ if s.1 = 0 then 1 else 1 / 2 + 1 / Real.logb 2 3
  have hmin :
      (Finset.univ.image ℓ₀).min' (Finset.univ_nonempty.image ℓ₀) = 1 := by
    refine le_antisymm ?_ ?_
    · exact Finset.min'_le _ _
        (Finset.mem_image_of_mem ℓ₀ (Finset.mem_univ (⟨0, by decide⟩ : Fin 2)))
    · refine Finset.le_min' _ _ 1 (fun y hy ↦ ?_)
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      fin_cases j
      · exact le_rfl
      · exact one_lt_half_add_inv_logb_two_three.le
  rw [altTwoSignalLoss_apply, standardizedLoss_apply, altTwoRawLoss_eq_template hm]
  change (ℓ₀ ⟨1, by decide⟩ - (Finset.univ.image ℓ₀).min' (Finset.univ_nonempty.image ℓ₀)) /
      (candidateStd Finset.univ ℓ₀ + 1 / 10 ^ 6) = altTwoGapConst
  rw [hmin]
  simp [ℓ₀, altTwoGapConst_def]

/-- End-to-end U-STFT signal counterexample refuting the literal limit equality in Corollary 1:
when the standardized resolution loss matrix `altTwoSignalLoss` is generated from `altTwoSignal`
via `observationBuffer`, `uniformTaper`, `normalizedResolutionLoss`, and `standardizedLoss` on the
2-state causal bank ($H = 2$, $N = 4$, uniform prior $\pi_0 \equiv 1/2$, $\beta = 1$), the
time-averaged excess loss relative to the suboptimal static window $s^* = 1$ is eventually
$\le -c / 2 < 0$ and therefore does not converge to $0$. -/
theorem not_tendsto_zero_altTwoSignalLoss_excess_div :
    ¬ Filter.Tendsto
      (fun M : ℕ ↦
        if hM : 0 < M then
          (mixLoss (dirichletSchedulePrior hM (fun _ : Fin 2 ↦ (1 / 2 : ℝ))) 1
            (fun m : Fin M ↦ altTwoSignalLoss m.1) -
            ∑ m : Fin M, altTwoSignalLoss m.1 ⟨1, by decide⟩) / (M : ℝ)
        else 0)
      Filter.atTop (nhds (0 : ℝ)) := by
  intro hzero
  let π₀ : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hπ₀_nonneg : ∀ s : Fin 2, 0 ≤ π₀ s := fun _ ↦ by norm_num
  have hπ₀_pos0 : 0 < π₀ ⟨0, by decide⟩ := by norm_num
  let c : ℝ := altTwoGapConst
  have hc : 0 < c := altTwoGapConst_pos
  let a₀ : ℝ := altTwoSignalLoss 0 ⟨0, by decide⟩
  let a₁ : ℝ := altTwoSignalLoss 0 ⟨1, by decide⟩
  have hbound :
      ∀ (M : ℕ) (hM : 0 < M),
        (mixLoss (dirichletSchedulePrior hM π₀) 1
            (fun m : Fin M ↦ altTwoSignalLoss m.1) -
            ∑ m : Fin M, altTwoSignalLoss m.1 ⟨1, by decide⟩) / (M : ℝ) ≤
          (Real.log (1 / π₀ ⟨0, by decide⟩) + 2 * Real.log (M : ℝ) +
            (a₀ - a₁ + c)) / (M : ℝ) - c := by
    intro M hM
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
    have hfix := fixedWindow_mixLoss_sub_le hM hπ₀_nonneg zero_lt_one
      (fun m : Fin (k + 1) ↦ altTwoSignalLoss m.1) (sStar := ⟨0, by decide⟩) hπ₀_pos0
    rw [inv_one, one_mul] at hfix
    have hsum0 :
        ∑ m : Fin (k + 1), altTwoSignalLoss m.1 ⟨0, by decide⟩ = a₀ := by
      rw [Fin.sum_univ_succ]
      have htail :
          ∑ i : Fin k, altTwoSignalLoss (i.succ : Fin (k + 1)).1 ⟨0, by decide⟩ = 0 := by
        refine Finset.sum_eq_zero (fun i _ ↦ ?_)
        exact altTwoSignalLoss_zero_eq_zero (Nat.succ_pos i.1)
      rw [htail, add_zero]
      rfl
    have hsum1 :
        ∑ m : Fin (k + 1), altTwoSignalLoss m.1 ⟨1, by decide⟩ = a₁ + (k : ℝ) * c := by
      rw [Fin.sum_univ_succ]
      have htail :
          ∑ i : Fin k, altTwoSignalLoss (i.succ : Fin (k + 1)).1 ⟨1, by decide⟩ =
            (k : ℝ) * c := by
        have hcongr :
            ∀ i : Fin k,
              altTwoSignalLoss (i.succ : Fin (k + 1)).1 ⟨1, by decide⟩ = c :=
          fun i ↦ altTwoSignalLoss_one_eq (Nat.succ_pos i.1)
        rw [Finset.sum_congr rfl (fun i _ ↦ hcongr i), Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul]
      rw [htail]
      rfl
    have hM_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hM
    have hM_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := hM_pos.ne'
    have hsub :
        mixLoss (dirichletSchedulePrior hM π₀) 1
            (fun m : Fin (k + 1) ↦ altTwoSignalLoss m.1) -
            ∑ m : Fin (k + 1), altTwoSignalLoss m.1 ⟨1, by decide⟩ ≤
          Real.log (1 / π₀ ⟨0, by decide⟩) + 2 * Real.log ((k + 1 : ℕ) : ℝ) +
            (a₀ - a₁ + c) - ((k + 1 : ℕ) : ℝ) * c := by
      have hk_succ : ((k.succ : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      have hkc : ((k : ℝ) + 1) * c = (k : ℝ) * c + c := by ring
      rw [hsum0, hk_succ] at hfix
      rw [hsum1, hk1, hkc]
      linarith
    have hdiv := div_le_div_of_nonneg_right hsub hM_pos.le
    calc
      (mixLoss (dirichletSchedulePrior hM π₀) 1
            (fun m : Fin (k + 1) ↦ altTwoSignalLoss m.1) -
            ∑ m : Fin (k + 1), altTwoSignalLoss m.1 ⟨1, by decide⟩) / ((k + 1 : ℕ) : ℝ)
        ≤ (Real.log (1 / π₀ ⟨0, by decide⟩) + 2 * Real.log ((k + 1 : ℕ) : ℝ) +
            (a₀ - a₁ + c) - ((k + 1 : ℕ) : ℝ) * c) / ((k + 1 : ℕ) : ℝ) := hdiv
      _ = (Real.log (1 / π₀ ⟨0, by decide⟩) + 2 * Real.log ((k + 1 : ℕ) : ℝ) +
            (a₀ - a₁ + c)) / ((k + 1 : ℕ) : ℝ) - c := by
        rw [sub_div, mul_div_cancel_left₀ _ hM_ne]
  have h1 : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun M : ℕ ↦ Real.log (M : ℝ) / (M : ℝ)) Filter.atTop (nhds 0) := by
    have hreal := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simp only [pow_one, one_mul, add_zero] at hreal
    exact hreal.comp tendsto_natCast_atTop_atTop
  have hrhs_lim :
      Filter.Tendsto
        (fun M : ℕ ↦
          (Real.log (1 / π₀ ⟨0, by decide⟩) + 2 * Real.log (M : ℝ) +
            (a₀ - a₁ + c)) / (M : ℝ) - c)
        Filter.atTop (nhds (-c)) := by
    have hcomb :
        Filter.Tendsto
          (fun M : ℕ ↦
            (Real.log (1 / π₀ ⟨0, by decide⟩) + (a₀ - a₁ + c)) * (M : ℝ)⁻¹ +
              2 * (Real.log (M : ℝ) / (M : ℝ)) - c)
          Filter.atTop
          (nhds ((Real.log (1 / π₀ ⟨0, by decide⟩) + (a₀ - a₁ + c)) * 0 + 2 * 0 - c)) :=
      ((h1.const_mul _).add (h2.const_mul _)).sub tendsto_const_nhds
    simp only [mul_zero, add_zero, zero_sub] at hcomb
    refine hcomb.congr (fun M ↦ ?_)
    ring
  have hev_rhs :
      ∀ᶠ M : ℕ in Filter.atTop,
        (Real.log (1 / π₀ ⟨0, by decide⟩) + 2 * Real.log (M : ℝ) +
          (a₀ - a₁ + c)) / (M : ℝ) - c ≤ -c / 2 :=
    hrhs_lim.eventually (ge_mem_nhds (by linarith : -c < -c / 2))
  have hev_seq :
      ∀ᶠ M : ℕ in Filter.atTop,
        (if hM : 0 < M then
          (mixLoss (dirichletSchedulePrior hM π₀) 1
            (fun m : Fin M ↦ altTwoSignalLoss m.1) -
            ∑ m : Fin M, altTwoSignalLoss m.1 ⟨1, by decide⟩) / (M : ℝ)
        else 0) ≤ -c / 2 := by
    filter_upwards [Filter.eventually_atTop.mpr ⟨1, fun _ hM ↦ hM⟩, hev_rhs] with M hM1 hle
    have hM : 0 < M := Nat.lt_of_lt_of_le Nat.zero_lt_one hM1
    simp only [hM, ↓reduceDIte]
    exact (hbound M hM).trans hle
  have hle_zero : (0 : ℝ) ≤ -c / 2 := le_of_tendsto hzero hev_seq
  linarith

/-! ### Non-Vacuity Witness -/

/-- Non-vacuity witness showing that the hypotheses of Proposition 1, Theorem 2, and Corollary 1
are jointly satisfied on a concrete non-degenerate setup ($s_{\max} = 2$, $M = 4$, $k = 1$,
$\beta = 1$, uniform initial prior $\pi_0 \equiv 1/3$, and a non-constant admissible schedule
with exactly one `grow` resolution change). -/
theorem regretBounds_nonvacuous :
    ∃ (π₀ : Fin 3 → ℝ) (τ : Fin 4 → Fin 3) (d : Fin 4 → Fin 3 → ℝ),
      (∀ s, 0 < π₀ s) ∧ (∑ s, π₀ s = 1) ∧
      τ ∈ boundedSwitchSchedules 2 1 4 ∧ numResolutionChanges τ = 1 ∧
      (∀ m s, 0 ≤ d m s) ∧
      -Real.log (dirichletSchedulePrior (by decide : 0 < 4) π₀ τ) ≤
        Real.log (1 / minInitialPrior π₀) +
          2 * ((1 : ℝ) + 1) * Real.log ((4 : ℝ) / ((1 : ℝ) + 1)) +
          ktCodeLengthConst * (1 : ℝ) ∧
      mixLossRegret (by decide : 0 < 4) π₀ 1 d τ ≤
        (1 : ℝ)⁻¹ * (Real.log (1 / minInitialPrior π₀) +
          2 * ((1 : ℝ) + 1) * Real.log ((4 : ℝ) / ((1 : ℝ) + 1)) +
          ktCodeLengthConst * (1 : ℝ)) := by
  let π₀ : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
  let τ : Fin 4 → Fin 3 := fun i ↦ if i.1 < 2 then ⟨0, by decide⟩ else ⟨1, by decide⟩
  let d : Fin 4 → Fin 3 → ℝ := fun m s ↦ if s.1 = 0 then (m.1 : ℝ) else 1
  have hπ₀_pos : ∀ s : Fin 3, 0 < π₀ s := fun _ ↦ by norm_num
  have hπ₀_sum : ∑ s : Fin 3, π₀ s = 1 := by simp [π₀]
  have hτ_adm : IsAdmissibleSchedule τ := by
    rw [isAdmissibleSchedule_iff]
    intro m hm
    rw [isAdmissibleTransition_iff]
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;> simp [τ]
  have hτ_sw : numResolutionChanges τ = 1 := by
    rw [numResolutionChanges_def]
    decide
  have hτ_mem : τ ∈ boundedSwitchSchedules 2 1 4 :=
    mem_boundedSwitchSchedules.mpr ⟨hτ_adm, hτ_sw.le⟩
  have hd_nonneg : ∀ (m : Fin 4) (s : Fin 3), 0 ≤ d m s := by
    intro m s; dsimp only [d]; split_ifs <;> positivity
  have h_prior := neg_log_dirichletSchedulePrior_le (s_max := 2) (M := 4) (k := 1)
    (by decide : 0 < 4) (by decide : 1 < 4) hπ₀_pos hτ_mem
  have h_reg := mixLossRegret_le (s_max := 2) (M := 4) (k := 1)
    (by decide : 0 < 4) (by decide : 1 < 4) hπ₀_pos zero_lt_one d hτ_mem
  exact ⟨π₀, τ, d, hπ₀_pos, hπ₀_sum, hτ_mem, hτ_sw, hd_nonneg,
    by simpa using h_prior, by simpa using h_reg⟩

attribute [nolint defsWithUnderscore]
  ktCodeLengthConst mixLossRegret suboptimalFixedLoss altTwoSignal altTwoRawLoss altTwoSignalLoss
  altTwoGapConst

end Papers.arxiv_2610_37795
