module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naratip Santitissadeekorn,
   "Negative-binomial ensemble filtering for discrete-time Hawkes network reconstruction",
   arXiv:2610.22742 (v1), https://arxiv.org/abs/2610.22742. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.ConditionalCovariance
public import Papers.arxiv_2610_22742.Model
public import Papers.arxiv_2610_22742.Process
public import Papers.arxiv_2610_22742.FilterUpdate

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Online Dispersion Estimation and Negative-Binomial Ensemble Filter Algorithm

Formalizes Sections 3.4--3.5 (`sec:dispersion`, `sec:algorithm`) of `arXiv:2610.22742v1` under
standard Lean axioms:

1. Conditional first and second moments of `IsNBHawkesProcess` (`eq:nb`) and the exact total
   conditional variance decomposition (`eq:total_variance`) for forecast residuals against any
   forecast filtration `𝒢 ≤ m_cond`.
2. Exact ensemble approximation error identity (`nbhawkes.tex:280`) and moment-matched residual
   dispersion identity (`eq:r_identity`).
3. Forecast-spread-adjusted rolling dispersion estimator (`eq:r_estimator`), node-specific
   estimator (`eq:r_node`), zero-spread reduction, clamping, and log-damped dispersion update
   (`eq:r_update`) with interval invariance `[r_min, r_max]`.
4. Full Algorithm 1 (`alg:nbenpgf`) ensemble filter (`nbEnPGFStep`, `nbEnPGFRun`) with parameter
   jitter / row-composition forecasts, domain projections, Beta--NB moment-matching with the
   concentration floor, rank-ordered posterior assignment, Stage 2 regression, and scheduled
   dispersion updates, together with domain, positivity, concentration-floor, row-total, and
   dispersion-bound invariants.

## Main declarations

* `Papers.«arxiv-2610.22742».IsNBHawkesProcess.condVar_eval_Y`: conditional negative-binomial
  variance `Var[Y k · i; P | ℱ k] =ᵐ[P] M k · i + (M k · i)^2 / r`.
* `Papers.«arxiv-2610.22742».condExp_sub_forecastMean_sq_eq`,
  `Papers.«arxiv-2610.22742».condExp_sub_forecastMean_sq_nb`: exact conditional squared residual
  decomposition (`eq:total_variance`).
* `Papers.«arxiv-2610.22742».condExp_sub_forecastMean_sq_nb_error_ae_eq`,
  `Papers.«arxiv-2610.22742».condExp_sub_forecastMean_sq_nb_approx`: exact approximation error and
  `eq:r_identity`.
* `Papers.«arxiv-2610.22742».dispersionWindowNum`,
  `Papers.«arxiv-2610.22742».dispersionWindowDen`,
  `Papers.«arxiv-2610.22742».dispersionRatioEstimate`,
  `Papers.«arxiv-2610.22742».dispersionLogDampedUpdate`: online dispersion estimator
  (`eq:r_estimator`, `eq:r_update`) and node-specific estimator (`eq:r_node`).
* `Papers.«arxiv-2610.22742».NBHawkesEnsemble`,
  `Papers.«arxiv-2610.22742».NBEnPGFIterate`,
  `Papers.«arxiv-2610.22742».nbEnPGFStep`,
  `Papers.«arxiv-2610.22742».nbEnPGFRun`: Algorithm 1 (`alg:nbenpgf`) and trajectory invariants.

## Source correspondence

* `arXiv:2610.22742v1`, Section `sec:dispersion`:
  equations `eq:total_variance`, `eq:r_identity`, `eq:r_estimator`, `eq:r_update`.
* `arXiv:2610.22742v1`, Section `sec:algorithm`: Algorithm 1 (`alg:nbenpgf`).
* `arXiv:2610.22742v1`, Section `sec:chicago_init`: equation `eq:r_node`.
-/

public section

namespace Papers.arxiv_2610_22742

open MeasureTheory ProbabilityTheory Matrix

/-! ### 1. Conditional variance decomposition and residual moment identity -/

section DispersionTheory

/-- Under `IsNBHawkesProcess`, the conditional expectation of the real-cast observation count
`Y k · i` given `ℱ k` equals `M k · i` a.e. -/
theorem IsNBHawkesProcess.condExp_eval_Y {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : ℕ → MeasurableSpace Ω} {M : ℕ → Ω → Fin m → ℝ}
    {Y : ℕ → Ω → Fin m → ℕ} (hproc : IsNBHawkesProcess μ β A Δt r P ℱ M Y) (k : ℕ)
    (hr : 0 < r) (hM : ∀ᵐ ω ∂P, ∀ j, 0 ≤ M k ω j) (i : Fin m)
    (hYi : Integrable (fun ω ↦ (Y k ω i : ℝ)) P) :
    P[fun ω ↦ (Y k ω i : ℝ) | ℱ k] =ᵐ[P] fun ω ↦ M k ω i := by
  filter_upwards [hproc.condExp_Y k (f := fun y : Fin m → ℕ ↦ (y i : ℝ)) hYi, hM] with ω h1 h2
  rw [h1, integral_eval_nbCountKernel hr h2 i]

/-- Square-integrability of `Y k · i` implies square-integrability of `M k · i` under
`IsNBHawkesProcess`. -/
theorem IsNBHawkesProcess.memLp_M_coord {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : ℕ → MeasurableSpace Ω} {M : ℕ → Ω → Fin m → ℝ}
    {Y : ℕ → Ω → Fin m → ℕ} (hproc : IsNBHawkesProcess μ β A Δt r P ℱ M Y) (k : ℕ)
    (hr : 0 < r) (hM : ∀ᵐ ω ∂P, ∀ j, 0 ≤ M k ω j) (i : Fin m)
    (hYi : MemLp (fun ω ↦ (Y k ω i : ℝ)) 2 P) :
    MemLp (fun ω ↦ M k ω i) 2 P :=
  (hYi.condExp one_le_two).ae_eq (hproc.condExp_eval_Y k hr hM i (hYi.integrable one_le_two))

/-- Under `IsNBHawkesProcess`, the conditional variance of `Y k · i` given `ℱ k` equals
`M k · i + (M k · i) ^ 2 / r` a.e. (`eq:nb`). -/
theorem IsNBHawkesProcess.condVar_eval_Y {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : ℕ → MeasurableSpace Ω} {M : ℕ → Ω → Fin m → ℝ}
    {Y : ℕ → Ω → Fin m → ℕ} (hproc : IsNBHawkesProcess μ β A Δt r P ℱ M Y) (k : ℕ)
    (hr : 0 < r) (hM : ∀ᵐ ω ∂P, ∀ j, 0 ≤ M k ω j) (i : Fin m)
    (hYi : MemLp (fun ω ↦ (Y k ω i : ℝ)) 2 P) :
    Var[fun ω ↦ (Y k ω i : ℝ); P | ℱ k] =ᵐ[P] fun ω ↦ M k ω i + M k ω i ^ 2 / r := by
  let Y_i : Ω → ℝ := fun ω ↦ (Y k ω i : ℝ)
  have hY1 : Integrable Y_i P := hYi.integrable one_le_two
  have hYsq : Integrable (fun ω ↦ Y_i ω ^ 2) P := hYi.integrable_sq
  have hEX := hproc.condExp_eval_Y k hr hM i hY1
  have hE2 := hproc.condExp_Y k (f := fun y : Fin m → ℕ ↦ (y i : ℝ) ^ 2) hYsq
  have hvar :=
    ProbabilityTheory.condVar_ae_eq_condExp_sq_sub_sq_condExp (hproc.filtration_le k) hYi
  filter_upwards [hvar, hE2, hEX, hM] with ω hv he2 hex hm
  have h2 := integral_mul_nbCountKernel hr hm i i
  simp only [Pi.sub_apply, Pi.pow_apply] at hv
  have hsq :
      (∫ y : Fin m → ℕ, (y i : ℝ) ^ 2 ∂nbCountKernel m r (M k ω)) =
        ∫ y : Fin m → ℕ, (y i : ℝ) * (y i : ℝ) ∂nbCountKernel m r (M k ω) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    ring
  rw [hv, show P[Y_i ^ 2 | ℱ k] ω = P[fun ω' ↦ (Y k ω' i : ℝ) ^ 2 | ℱ k] ω from rfl,
    he2, hsq, h2, hex, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  ring

/-- Exact expected squared forecast residual decomposition (`eq:total_variance`): for any
sub-σ-algebras `𝒢 ≤ m_cond ≤ m₀` where `M_bar_f` is `𝒢`-measurable and `P[Y_real | m_cond] =ᵐ[P]
M_true`, `P[(Y_real - M_bar_f)^2 | 𝒢] =ᵐ[P] P[Var[Y_real; P | m_cond] | 𝒢] + P[(M_true -
M_bar_f)^2 | 𝒢]`. -/
theorem condExp_sub_forecastMean_sq_eq {Ω : Type*} {m₀ 𝒢 m_cond : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsFiniteMeasure P] (hG : 𝒢 ≤ m_cond) (hm : m_cond ≤ m₀)
    {Y_real M_true M_bar_f : Ω → ℝ} (hY : MemLp Y_real 2 P) (hM_bar : MemLp M_bar_f 2 P)
    (hM_bar_G : AEStronglyMeasurable[𝒢] M_bar_f P) (hEX : P[Y_real | m_cond] =ᵐ[P] M_true) :
    P[fun ω ↦ (Y_real ω - M_bar_f ω) ^ 2 | 𝒢] =ᵐ[P]
      P[Var[Y_real; P | m_cond] | 𝒢] + P[fun ω ↦ (M_true ω - M_bar_f ω) ^ 2 | 𝒢] := by
  have hM_bar_m : AEStronglyMeasurable[m_cond] M_bar_f P := hM_bar_G.mono hG
  have hM_true : MemLp M_true 2 P := (hY.condExp one_le_two).ae_eq hEX
  have hpyth := ProbabilityTheory.condExp_sub_sq_ae_eq hm hY hM_bar hM_bar_m
  have hpyth' :
      P[fun ω ↦ (Y_real ω - M_bar_f ω) ^ 2 | m_cond] =ᵐ[P]
        Var[Y_real; P | m_cond] + fun ω ↦ (M_true ω - M_bar_f ω) ^ 2 := by
    filter_upwards [hpyth, hEX] with ω h1 h2
    simp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply] at h1 ⊢
    change P[(Y_real - M_bar_f) ^ 2 | m_cond] ω = _
    rw [h1, h2]
  have htow :
      P[P[fun ω ↦ (Y_real ω - M_bar_f ω) ^ 2 | m_cond] | 𝒢] =ᵐ[P]
        P[fun ω ↦ (Y_real ω - M_bar_f ω) ^ 2 | 𝒢] :=
    condExp_condExp_of_le hG hm
  have hsq_int : Integrable (fun ω ↦ (M_true ω - M_bar_f ω) ^ 2) P :=
    (hM_true.sub hM_bar).integrable_sq
  have hadd := condExp_add (integrable_condVar (X := Y_real) (m := m_cond)) hsq_int 𝒢
  filter_upwards [htow, condExp_congr_ae (m := 𝒢) hpyth', hadd] with ω h1 h2 h3
  rw [← h1, h2, h3]

/-- Negative-binomial specialization of `eq:total_variance` (`nbhawkes.tex:273`) when
`Var[Y_real; P | m_cond] =ᵐ[P] fun ω ↦ M_true ω + M_true ω ^ 2 / r`. -/
theorem condExp_sub_forecastMean_sq_nb {Ω : Type*} {m₀ 𝒢 m_cond : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsFiniteMeasure P] (hG : 𝒢 ≤ m_cond) (hm : m_cond ≤ m₀) {r : ℝ}
    {Y_real M_true M_bar_f : Ω → ℝ} (hY : MemLp Y_real 2 P) (hM_bar : MemLp M_bar_f 2 P)
    (hM_bar_G : AEStronglyMeasurable[𝒢] M_bar_f P) (hEX : P[Y_real | m_cond] =ᵐ[P] M_true)
    (hVar : Var[Y_real; P | m_cond] =ᵐ[P] fun ω ↦ M_true ω + M_true ω ^ 2 / r) :
    P[fun ω ↦ (Y_real ω - M_bar_f ω) ^ 2 | 𝒢] =ᵐ[P]
      P[fun ω ↦ M_true ω + M_true ω ^ 2 / r | 𝒢] +
        P[fun ω ↦ (M_true ω - M_bar_f ω) ^ 2 | 𝒢] := by
  have htot := condExp_sub_forecastMean_sq_eq hG hm hY hM_bar hM_bar_G hEX
  have hce := condExp_congr_ae (m := 𝒢) hVar
  filter_upwards [htot, hce] with ω h1 h2
  simp only [Pi.add_apply] at h1 ⊢
  rw [h1, h2]

/-- Direct specialization of `eq:total_variance` and `nbhawkes.tex:273` to `IsNBHawkesProcess` for
any forecast σ-algebra `𝒢 ≤ ℱ k`. -/
theorem IsNBHawkesProcess.condExp_sub_forecastMean_sq_nb {m : ℕ} {Ω : Type*}
    {m₀ : MeasurableSpace Ω} {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} {Δt r : ℝ}
    (hΔt : 0 < Δt) (hdom : MemHawkesDomain μ β A Δt) {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {ℱ : ℕ → MeasurableSpace Ω} {M : ℕ → Ω → Fin m → ℝ} {Y : ℕ → Ω → Fin m → ℕ}
    (hproc : @IsNBHawkesProcess m Ω m₀ μ β A Δt r P ℱ M Y) (k : ℕ) (hr : 0 < r)
    {𝒢 : MeasurableSpace Ω} (hG : 𝒢 ≤ ℱ k) (i : Fin m) {M_bar_f : Ω → ℝ}
    (hYi : MemLp (fun ω ↦ (Y k ω i : ℝ)) 2 P) (hM_bar : MemLp M_bar_f 2 P)
    (hM_bar_G : AEStronglyMeasurable[𝒢] M_bar_f P) :
    P[fun ω ↦ ((Y k ω i : ℝ) - M_bar_f ω) ^ 2 | 𝒢] =ᵐ[P]
      P[fun ω ↦ M k ω i + M k ω i ^ 2 / r | 𝒢] +
        P[fun ω ↦ (M k ω i - M_bar_f ω) ^ 2 | 𝒢] := by
  have hM_nn := @IsNBHawkesProcess.ae_nonneg_M m Ω m₀ μ β A Δt r hΔt hdom P ℱ M Y hproc k
  have hfk := @IsNBHawkesProcess.filtration_le m Ω m₀ μ β A Δt r P ℱ M Y hproc k
  have hEX := @IsNBHawkesProcess.condExp_eval_Y m Ω m₀ μ β A Δt r P _ ℱ M Y hproc k hr hM_nn i
    (hYi.integrable one_le_two)
  have hVar :=
    @IsNBHawkesProcess.condVar_eval_Y m Ω m₀ μ β A Δt r P _ ℱ M Y hproc k hr hM_nn i hYi
  exact Papers.arxiv_2610_22742.condExp_sub_forecastMean_sq_nb hG hfk hYi hM_bar hM_bar_G
    hEX hVar

/-- Exact ensemble-approximation error identity (`nbhawkes.tex:280`) for the dispersion moment RHS
against any `𝒢`-measurable `(M_bar_f, V_f)`. -/
theorem condExp_nbDispersionRHS_sub_approx_ae_eq {Ω : Type*} {m₀ 𝒢 : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsFiniteMeasure P] (hm : 𝒢 ≤ m₀)
    {r : ℝ} {M_true M_bar_f V_f : Ω → ℝ}
    (hM_true : MemLp M_true 2 P) (hM_bar : MemLp M_bar_f 2 P)
    (hM_bar_G : AEStronglyMeasurable[𝒢] M_bar_f P) :
    P[fun ω ↦ M_true ω + M_true ω ^ 2 / r | 𝒢] +
        P[fun ω ↦ (M_true ω - M_bar_f ω) ^ 2 | 𝒢] -
        (fun ω ↦ M_bar_f ω + M_bar_f ω ^ 2 / r + (1 + 1 / r) * V_f ω) =ᵐ[P]
      fun ω ↦ (1 + 2 * M_bar_f ω / r) * (P[M_true | 𝒢] ω - M_bar_f ω) +
        (1 + 1 / r) * (P[fun ω' ↦ (M_true ω' - M_bar_f ω') ^ 2 | 𝒢] ω - V_f ω) := by
  let f₁ : Ω → ℝ := fun ω ↦ M_bar_f ω + M_bar_f ω ^ 2 / r
  let f₂ : Ω → ℝ := fun ω ↦ 1 + 2 * M_bar_f ω / r
  let f₃ : Ω → ℝ := M_true - M_bar_f
  let f₄ : Ω → ℝ := fun ω ↦ (1 / r) * (M_true ω - M_bar_f ω) ^ 2
  have hdiff_lp : MemLp f₃ 2 P := hM_true.sub hM_bar
  have hcoeff_G : AEStronglyMeasurable[𝒢] f₂ P := by
    change AEStronglyMeasurable[𝒢] (fun ω ↦ 1 + 2 * M_bar_f ω / r) P
    simp_rw [div_eq_mul_inv]
    exact (aestronglyMeasurable_const (m := 𝒢)).add ((hM_bar_G.const_mul 2).mul_const r⁻¹)
  have hcoeff_lp : MemLp f₂ 2 P := by
    change MemLp (fun ω ↦ 1 + 2 * M_bar_f ω / r) 2 P
    simp_rw [div_eq_mul_inv]
    exact (memLp_const (1 : ℝ)).add ((hM_bar.const_mul 2).mul_const r⁻¹)
  have hbase_G : AEStronglyMeasurable[𝒢] f₁ P := by
    change AEStronglyMeasurable[𝒢] (fun ω ↦ M_bar_f ω + M_bar_f ω ^ 2 / r) P
    simp_rw [div_eq_mul_inv]
    exact hM_bar_G.add ((hM_bar_G.pow 2).mul_const r⁻¹)
  have hbase_int : Integrable f₁ P :=
    (hM_bar.integrable one_le_two).add (hM_bar.integrable_sq.div_const r)
  have hcross_int : Integrable (f₂ * f₃) P := hcoeff_lp.integrable_mul hdiff_lp
  have hsq_int : Integrable f₄ P := hdiff_lp.integrable_sq.const_mul (1 / r)
  have hrew : (fun ω ↦ M_true ω + M_true ω ^ 2 / r) = (f₁ + f₂ * f₃) + f₄ := by
    funext ω
    simp only [f₁, f₂, f₃, f₄, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
    ring
  have hadd1 := condExp_add (hbase_int.add hcross_int) hsq_int 𝒢
  have hadd2 := condExp_add hbase_int hcross_int 𝒢
  have hce_base := condExp_of_aestronglyMeasurable' hm hbase_G hbase_int
  have hce_cross :=
    condExp_mul_of_aestronglyMeasurable_left hcoeff_G hcross_int (hdiff_lp.integrable one_le_two)
  have hce_sub := condExp_sub (hM_true.integrable one_le_two) (hM_bar.integrable one_le_two) 𝒢
  have hce_mbar := condExp_of_aestronglyMeasurable' hm hM_bar_G (hM_bar.integrable one_le_two)
  have hce_sq :
      P[f₄ | 𝒢] =ᵐ[P] fun ω ↦ (1 / r) * P[fun ω' ↦ (M_true ω' - M_bar_f ω') ^ 2 | 𝒢] ω := by
    have hsm : f₄ = (1 / r) • fun ω ↦ (M_true ω - M_bar_f ω) ^ 2 := rfl
    rw [hsm]
    filter_upwards [condExp_smul (1 / r) (fun ω ↦ (M_true ω - M_bar_f ω) ^ 2) 𝒢] with ω hω
    simpa [Pi.smul_apply, smul_eq_mul] using hω
  rw [hrew]
  filter_upwards [hadd1, hadd2, hce_base, hce_cross, hce_sub, hce_mbar, hce_sq]
    with ω h1 h2 h3 h4 h5 h6 h7
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply] at h1 h2 h3 h4 h5 h6 ⊢
  rw [h1, h2, h3, h4, show P[f₃ | 𝒢] ω = P[M_true - M_bar_f | 𝒢] ω from rfl, h5, h6, h7]
  simp only [f₁, f₂]
  ring

/-- Exact error of the dispersion moment approximation (`nbhawkes.tex:280`) relative to the
conditional expected squared forecast residual. -/
theorem condExp_sub_forecastMean_sq_nb_error_ae_eq {Ω : Type*} {m₀ 𝒢 m_cond : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsFiniteMeasure P] (hG : 𝒢 ≤ m_cond) (hm : m_cond ≤ m₀) {r : ℝ}
    {Y_real M_true M_bar_f V_f : Ω → ℝ} (hY : MemLp Y_real 2 P) (hM_bar : MemLp M_bar_f 2 P)
    (hM_bar_G : AEStronglyMeasurable[𝒢] M_bar_f P) (hEX : P[Y_real | m_cond] =ᵐ[P] M_true)
    (hVar : Var[Y_real; P | m_cond] =ᵐ[P] fun ω ↦ M_true ω + M_true ω ^ 2 / r) :
    P[fun ω ↦ (Y_real ω - M_bar_f ω) ^ 2 | 𝒢] -
        (fun ω ↦ M_bar_f ω + M_bar_f ω ^ 2 / r + (1 + 1 / r) * V_f ω) =ᵐ[P]
      fun ω ↦ (1 + 2 * M_bar_f ω / r) * (P[M_true | 𝒢] ω - M_bar_f ω) +
        (1 + 1 / r) * (P[fun ω' ↦ (M_true ω' - M_bar_f ω') ^ 2 | 𝒢] ω - V_f ω) := by
  have hM_true : MemLp M_true 2 P := (hY.condExp one_le_two).ae_eq hEX
  have hnb := condExp_sub_forecastMean_sq_nb hG hm hY hM_bar hM_bar_G hEX hVar
  have herr := condExp_nbDispersionRHS_sub_approx_ae_eq (r := r) (V_f := V_f) (hG.trans hm)
    hM_true hM_bar hM_bar_G
  filter_upwards [hnb, herr] with ω h1 h2
  simp only [Pi.sub_apply, Pi.add_apply] at h1 h2 ⊢
  rw [← h1] at h2
  exact h2

/-- Exact ensemble moment-matching specialization (`eq:r_identity`): when `P[M_true | 𝒢] =ᵐ[P]
M_bar_f` and `Var[M_true; P | 𝒢] =ᵐ[P] V_f`, `P[(Y_real - M_bar_f)^2 | 𝒢] =ᵐ[P] M_bar_f +
M_bar_f^2 / r + (1 + 1 / r) * V_f`. -/
theorem condExp_sub_forecastMean_sq_nb_approx {Ω : Type*} {m₀ 𝒢 m_cond : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsFiniteMeasure P] (hG : 𝒢 ≤ m_cond) (hm : m_cond ≤ m₀) {r : ℝ}
    {Y_real M_true M_bar_f V_f : Ω → ℝ} (hY : MemLp Y_real 2 P) (hM_bar : MemLp M_bar_f 2 P)
    (hM_bar_G : AEStronglyMeasurable[𝒢] M_bar_f P) (hEX : P[Y_real | m_cond] =ᵐ[P] M_true)
    (hVar : Var[Y_real; P | m_cond] =ᵐ[P] fun ω ↦ M_true ω + M_true ω ^ 2 / r)
    (hM_eq : P[M_true | 𝒢] =ᵐ[P] M_bar_f) (hV_eq : Var[M_true; P | 𝒢] =ᵐ[P] V_f) :
    P[fun ω ↦ (Y_real ω - M_bar_f ω) ^ 2 | 𝒢] =ᵐ[P]
      fun ω ↦ M_bar_f ω + M_bar_f ω ^ 2 / r + (1 + 1 / r) * V_f ω := by
  have hM_true : MemLp M_true 2 P := (hY.condExp one_le_two).ae_eq hEX
  have hpyth := ProbabilityTheory.condExp_sub_sq_ae_eq (hG.trans hm) hM_true hM_bar hM_bar_G
  have herr := condExp_sub_forecastMean_sq_nb_error_ae_eq (V_f := V_f) hG hm hY hM_bar hM_bar_G
    hEX hVar
  filter_upwards [hpyth, herr, hM_eq, hV_eq] with ω hp he hme hve
  simp only [Pi.sub_apply, Pi.add_apply, Pi.pow_apply] at hp he
  have hmse : P[fun ω' ↦ (M_true ω' - M_bar_f ω') ^ 2 | 𝒢] ω = V_f ω := by
    change P[(M_true - M_bar_f) ^ 2 | 𝒢] ω = V_f ω
    rw [hp, hme, hve, sub_self, sq, mul_zero, add_zero]
  rw [hmse, hme, sub_self, sub_self, mul_zero, mul_zero, add_zero] at he
  exact sub_eq_zero.mp he

end DispersionTheory

/-! ### 2. Online rolling and node-specific dispersion estimators (`eq:r_estimator`,
`eq:r_update`, `eq:r_node`) -/

section DispersionEstimators

/-- Numerator `N_k = \sum_{p \in W} [(\bar M^f_p)^2 + V^f_p]` of the forecast-spread-adjusted
dispersion estimator (`eq:r_estimator`). -/
def dispersionWindowNum {ι : Type*} (W : Finset ι) (M_bar_f V_f : ι → ℝ) : ℝ :=
  ∑ p ∈ W, (M_bar_f p ^ 2 + V_f p)

theorem dispersionWindowNum_def {ι : Type*} (W : Finset ι) (M_bar_f V_f : ι → ℝ) :
    dispersionWindowNum W M_bar_f V_f = ∑ p ∈ W, (M_bar_f p ^ 2 + V_f p) := by
  rfl

/-- Denominator `D_k = \sum_{p \in W} [(Y_p - \bar M^f_p)^2 - \bar M^f_p - V^f_p]` of the
forecast-spread-adjusted dispersion estimator (`eq:r_estimator`). -/
def dispersionWindowDen {ι : Type*} (W : Finset ι) (M_bar_f V_f : ι → ℝ) (Y_obs : ι → ℕ) : ℝ :=
  ∑ p ∈ W, (((Y_obs p : ℝ) - M_bar_f p) ^ 2 - M_bar_f p - V_f p)

theorem dispersionWindowDen_def {ι : Type*} (W : Finset ι) (M_bar_f V_f : ι → ℝ)
    (Y_obs : ι → ℕ) :
    dispersionWindowDen W M_bar_f V_f Y_obs =
      ∑ p ∈ W, (((Y_obs p : ℝ) - M_bar_f p) ^ 2 - M_bar_f p - V_f p) := by
  rfl

theorem dispersionWindowNum_nonneg {ι : Type*} (W : Finset ι) (M_bar_f V_f : ι → ℝ)
    (hV : ∀ p ∈ W, 0 ≤ V_f p) :
    0 ≤ dispersionWindowNum W M_bar_f V_f := by
  rw [dispersionWindowNum_def]
  exact Finset.sum_nonneg fun p hp ↦ add_nonneg (sq_nonneg _) (hV p hp)

/-- Zero-spread reduction (`V^f ≡ 0`): `N_k` and `D_k` reduce to the standard residual-moment
sums (`nbhawkes.tex:287`). -/
@[simp]
theorem dispersionWindowNum_zero_spread {ι : Type*} (W : Finset ι) (M_bar_f : ι → ℝ) :
    dispersionWindowNum W M_bar_f 0 = ∑ p ∈ W, M_bar_f p ^ 2 := by
  simp [dispersionWindowNum_def]

@[simp]
theorem dispersionWindowDen_zero_spread {ι : Type*} (W : Finset ι) (M_bar_f : ι → ℝ)
    (Y_obs : ι → ℕ) :
    dispersionWindowDen W M_bar_f 0 Y_obs =
      ∑ p ∈ W, (((Y_obs p : ℝ) - M_bar_f p) ^ 2 - M_bar_f p) := by
  simp [dispersionWindowDen_def]

/-- Clamped ratio estimator `\widehat r_k = r_{\max}` if `D_k ≤ 0`, else
`\mathrm{clip}(N_k / D_k, r_{\min}, r_{\max})` (`nbhawkes.tex:287`, Algorithm 1 line 22). -/
noncomputable def dispersionRatioEstimate (r_min r_max num den : ℝ) : ℝ :=
  if den ≤ 0 then r_max else max r_min (min r_max (num / den))

theorem dispersionRatioEstimate_def (r_min r_max num den : ℝ) :
    dispersionRatioEstimate r_min r_max num den =
      if den ≤ 0 then r_max else max r_min (min r_max (num / den)) := by
  rfl

/-- Clamped dispersion ratio estimate always lies in `[r_min, r_max]` whenever `r_min ≤ r_max`. -/
theorem dispersionRatioEstimate_mem_Icc {r_min r_max : ℝ} (hr : r_min ≤ r_max) (num den : ℝ) :
    r_min ≤ dispersionRatioEstimate r_min r_max num den ∧
      dispersionRatioEstimate r_min r_max num den ≤ r_max := by
  rw [dispersionRatioEstimate_def]
  split_ifs
  · exact ⟨hr, le_rfl⟩
  · exact ⟨le_max_left _ _, max_le hr (min_le_left _ _)⟩

theorem dispersionRatioEstimate_pos {r_min r_max : ℝ} (hr0 : 0 < r_min) (hr : r_min ≤ r_max)
    (num den : ℝ) :
    0 < dispersionRatioEstimate r_min r_max num den :=
  lt_of_lt_of_le hr0 (dispersionRatioEstimate_mem_Icc hr num den).1

/-- Windowed forecast-spread-adjusted dispersion estimate over window `W`. -/
noncomputable def windowDispersionEstimate {ι : Type*} (r_min r_max : ℝ) (W : Finset ι)
    (M_bar_f V_f : ι → ℝ) (Y_obs : ι → ℕ) : ℝ :=
  dispersionRatioEstimate r_min r_max (dispersionWindowNum W M_bar_f V_f)
    (dispersionWindowDen W M_bar_f V_f Y_obs)

theorem windowDispersionEstimate_def {ι : Type*} (r_min r_max : ℝ) (W : Finset ι)
    (M_bar_f V_f : ι → ℝ) (Y_obs : ι → ℕ) :
    windowDispersionEstimate r_min r_max W M_bar_f V_f Y_obs =
      dispersionRatioEstimate r_min r_max (dispersionWindowNum W M_bar_f V_f)
        (dispersionWindowDen W M_bar_f V_f Y_obs) := by
  rfl

/-- Consistency check (`eq:r_estimator`): if every pair `p ∈ W` satisfies the exact moment
relation `(Y_p - \bar M^f_p)^2 = \bar M^f_p + (\bar M^f_p)^2 / r + (1 + 1 / r) V^f_p` with
`0 < r`, `0 < N_k`, and `r ∈ [r_min, r_max]`, then `windowDispersionEstimate` recovers `r`
exactly. -/
theorem windowDispersionEstimate_eq_of_exact_moment {ι : Type*} {r_min r_max r : ℝ}
    (hr_pos : 0 < r) (hr_lo : r_min ≤ r) (hr_hi : r ≤ r_max) (W : Finset ι)
    (M_bar_f V_f : ι → ℝ) (Y_obs : ι → ℕ) (hnum : 0 < dispersionWindowNum W M_bar_f V_f)
    (hmom : ∀ p ∈ W, ((Y_obs p : ℝ) - M_bar_f p) ^ 2 =
      M_bar_f p + M_bar_f p ^ 2 / r + (1 + 1 / r) * V_f p) :
    windowDispersionEstimate r_min r_max W M_bar_f V_f Y_obs = r := by
  have hden :
      dispersionWindowDen W M_bar_f V_f Y_obs = dispersionWindowNum W M_bar_f V_f / r := by
    rw [dispersionWindowDen_def, dispersionWindowNum_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [hmom p hp]
    ring
  have hden_pos : 0 < dispersionWindowDen W M_bar_f V_f Y_obs := by
    rw [hden]
    exact div_pos hnum hr_pos
  have hrat :
      dispersionWindowNum W M_bar_f V_f / dispersionWindowDen W M_bar_f V_f Y_obs = r := by
    rw [hden]
    field_simp [hnum.ne', hr_pos.ne']
  rw [windowDispersionEstimate_def, dispersionRatioEstimate_def,
    ite_eq_right_iff.mpr fun h ↦ absurd hden_pos h.not_gt, hrat, min_eq_right hr_hi,
    max_eq_right hr_lo]

/-- Node-specific dispersion ratio estimator `\hat r_i` (`eq:r_node`) over step window `K`. -/
noncomputable def dispersionNodeRatio {m : ℕ} (K : Finset ℕ) (M_bar_f V_f : ℕ → Fin m → ℝ)
    (Y_obs : ℕ → Fin m → ℕ) (i : Fin m) : ℝ :=
  dispersionWindowNum K (fun k ↦ M_bar_f k i) (fun k ↦ V_f k i) /
    dispersionWindowDen K (fun k ↦ M_bar_f k i) (fun k ↦ V_f k i) (fun k ↦ Y_obs k i)

theorem dispersionNodeRatio_def {m : ℕ} (K : Finset ℕ) (M_bar_f V_f : ℕ → Fin m → ℝ)
    (Y_obs : ℕ → Fin m → ℕ) (i : Fin m) :
    dispersionNodeRatio K M_bar_f V_f Y_obs i =
      (∑ k ∈ K, (M_bar_f k i ^ 2 + V_f k i)) /
        ∑ k ∈ K, (((Y_obs k i : ℝ) - M_bar_f k i) ^ 2 - M_bar_f k i - V_f k i) := by
  rfl

/-- Clamped node-specific dispersion estimator over step window `K` (`eq:r_node`). -/
noncomputable def dispersionNodeEstimate {m : ℕ} (r_min r_max : ℝ) (K : Finset ℕ)
    (M_bar_f V_f : ℕ → Fin m → ℝ) (Y_obs : ℕ → Fin m → ℕ) (i : Fin m) : ℝ :=
  windowDispersionEstimate r_min r_max K (fun k ↦ M_bar_f k i) (fun k ↦ V_f k i)
    (fun k ↦ Y_obs k i)

theorem dispersionNodeEstimate_mem_Icc {m : ℕ} {r_min r_max : ℝ} (hr : r_min ≤ r_max)
    (K : Finset ℕ) (M_bar_f V_f : ℕ → Fin m → ℝ) (Y_obs : ℕ → Fin m → ℕ) (i : Fin m) :
    r_min ≤ dispersionNodeEstimate r_min r_max K M_bar_f V_f Y_obs i ∧
      dispersionNodeEstimate r_min r_max K M_bar_f V_f Y_obs i ≤ r_max :=
  dispersionRatioEstimate_mem_Icc hr _ _

/-- Log-damped online dispersion update `r_k = \exp((1 - \eta_r) \log r_{k-1} + \eta_r \log
\widehat r_k)` (`eq:r_update`). -/
noncomputable def dispersionLogDampedUpdate (η_r r_prev r_hat : ℝ) : ℝ :=
  Real.exp ((1 - η_r) * Real.log r_prev + η_r * Real.log r_hat)

theorem dispersionLogDampedUpdate_def (η_r r_prev r_hat : ℝ) :
    dispersionLogDampedUpdate η_r r_prev r_hat =
      Real.exp ((1 - η_r) * Real.log r_prev + η_r * Real.log r_hat) := by
  rfl

theorem dispersionLogDampedUpdate_pos (η_r r_prev r_hat : ℝ) :
    0 < dispersionLogDampedUpdate η_r r_prev r_hat :=
  Real.exp_pos _

/-- Exact log-scale update identity
`\log r_k = (1 - \eta_r)\log r_{k-1} + \eta_r \log \widehat r_k` (`eq:r_update`). -/
theorem log_dispersionLogDampedUpdate (η_r r_prev r_hat : ℝ) :
    Real.log (dispersionLogDampedUpdate η_r r_prev r_hat) =
      (1 - η_r) * Real.log r_prev + η_r * Real.log r_hat :=
  Real.log_exp _

/-- Invariance of `[r_min, r_max]` under log-damped updates with `0 ≤ η_r ≤ 1` and `0 < r_min`. -/
theorem dispersionLogDampedUpdate_mem_Icc {r_min r_max η_r r_prev r_hat : ℝ}
    (hr_min : 0 < r_min) (hprev_lo : r_min ≤ r_prev) (hprev_hi : r_prev ≤ r_max)
    (hhat_lo : r_min ≤ r_hat) (hhat_hi : r_hat ≤ r_max) (hη0 : 0 ≤ η_r) (hη1 : η_r ≤ 1) :
    r_min ≤ dispersionLogDampedUpdate η_r r_prev r_hat ∧
      dispersionLogDampedUpdate η_r r_prev r_hat ≤ r_max := by
  have hr_prev : 0 < r_prev := lt_of_lt_of_le hr_min hprev_lo
  have hr_hat : 0 < r_hat := lt_of_lt_of_le hr_min hhat_lo
  have hr_max : 0 < r_max := lt_of_lt_of_le hr_prev hprev_hi
  have h1η : 0 ≤ 1 - η_r := sub_nonneg.mpr hη1
  have hlog_lo :
      Real.log r_min ≤ (1 - η_r) * Real.log r_prev + η_r * Real.log r_hat := by
    have h1 := mul_le_mul_of_nonneg_left (Real.log_le_log hr_min hprev_lo) h1η
    have h2 := mul_le_mul_of_nonneg_left (Real.log_le_log hr_min hhat_lo) hη0
    linarith
  have hlog_hi :
      (1 - η_r) * Real.log r_prev + η_r * Real.log r_hat ≤ Real.log r_max := by
    have h1 := mul_le_mul_of_nonneg_left (Real.log_le_log hr_prev hprev_hi) h1η
    have h2 := mul_le_mul_of_nonneg_left (Real.log_le_log hr_hat hhat_hi) hη0
    linarith
  rw [dispersionLogDampedUpdate_def]
  exact ⟨by simpa [Real.exp_log hr_min] using Real.exp_le_exp.mpr hlog_lo,
    by simpa [Real.exp_log hr_max] using Real.exp_le_exp.mpr hlog_hi⟩

/-- Rolling window of the most recent `w_len` steps up to step `k` paired with all `m` nodes. -/
def rollingWindow (m w_len k : ℕ) : Finset (ℕ × Fin m) :=
  Finset.Icc (k + 1 - w_len) k ×ˢ (Finset.univ : Finset (Fin m))

theorem rollingWindow_def (m w_len k : ℕ) :
    rollingWindow m w_len k = Finset.Icc (k + 1 - w_len) k ×ˢ (Finset.univ : Finset (Fin m)) := by
  rfl

end DispersionEstimators

/-! ### 3. Algorithm 1 (`alg:nbenpgf`): step construction and trajectory invariants -/

section AlgorithmOne

/-- Ensemble of `N_e` members `(λ^{(s)}, μ^{(s)}, β^{(s)}, A^{(s)})` for an `m`-node
discrete-time Hawkes network (`alg:nbenpgf`). -/
@[ext]
structure NBHawkesEnsemble (m N_e : ℕ) where
  /-- Member conditional event rates `\lambda_i^{(s)}`. -/
  lam : Fin N_e → Fin m → ℝ
  /-- Member baseline rates `\mu_i^{(s)}`. -/
  mu : Fin N_e → Fin m → ℝ
  /-- Member decay rates `\beta_i^{(s)}`. -/
  beta : Fin N_e → Fin m → ℝ
  /-- Member excitation matrices `A^{(s)}`. -/
  A : Fin N_e → Matrix (Fin m) (Fin m) ℝ

/-- Membership of every ensemble member in the clipped admissible domain (`eq:domain`) together
with nonnegative member intensities. -/
def MemEnsembleClippedDomain {m N_e : ℕ} (μ_min β_min Δt : ℝ)
    (E : NBHawkesEnsemble m N_e) : Prop :=
  (∀ s, MemClippedHawkesDomain μ_min β_min Δt (E.mu s) (E.beta s) (E.A s)) ∧
    (∀ s i, 0 ≤ E.lam s i)

/-- Membership of every ensemble member in the admissible Hawkes domain `MemHawkesDomain`
together with strictly positive member intensities. -/
def MemEnsembleHawkesDomain {m N_e : ℕ} (Δt : ℝ) (E : NBHawkesEnsemble m N_e) : Prop :=
  (∀ s, MemHawkesDomain (E.mu s) (E.beta s) (E.A s) Δt) ∧ (∀ s i, 0 < E.lam s i)

/-- Truncates the empirical Beta-coordinate mean `\bar u^f` into `[ε_u, 1 - ε_u] ⊂ (0, 1)`
(`nbhawkes.tex:209`). -/
def truncateUnitMean (ε_u u_bar : ℝ) : ℝ :=
  min (1 - ε_u) (max ε_u u_bar)

theorem truncateUnitMean_def (ε_u u_bar : ℝ) :
    truncateUnitMean ε_u u_bar = min (1 - ε_u) (max ε_u u_bar) := by
  rfl

theorem truncateUnitMean_mem_Ioo {ε_u : ℝ} (hε0 : 0 < ε_u) (hε1 : ε_u < 1 / 2) (u_bar : ℝ) :
    truncateUnitMean ε_u u_bar ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [truncateUnitMean_def]
  have hle : ε_u ≤ 1 - ε_u := by linarith
  refine ⟨lt_of_lt_of_le hε0 (le_min hle (le_max_left _ _)),
    lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩

theorem truncateUnitMean_eq_self {ε_u u_bar : ℝ} (hlo : ε_u ≤ u_bar) (hhi : u_bar ≤ 1 - ε_u) :
    truncateUnitMean ε_u u_bar = u_bar := by
  rw [truncateUnitMean_def, max_eq_right hlo, min_eq_right hhi]

/-- Truncates the empirical Beta-coordinate variance `v_u^f` from below at `v_min > 0`
(`nbhawkes.tex:209`). -/
def truncatePosVar (v_min v_u : ℝ) : ℝ :=
  max v_min v_u

theorem truncatePosVar_def (v_min v_u : ℝ) : truncatePosVar v_min v_u = max v_min v_u := by
  rfl

theorem truncatePosVar_pos {v_min : ℝ} (hv : 0 < v_min) (v_u : ℝ) :
    0 < truncatePosVar v_min v_u :=
  lt_of_lt_of_le hv (le_max_left _ _)

theorem truncatePosVar_eq_self {v_min v_u : ℝ} (h : v_min ≤ v_u) :
    truncatePosVar v_min v_u = v_u :=
  max_eq_right h

/-- Pre-projection parameter forecast (Steps 4--8 of Algorithm 1): applies multiplicative Gamma
jitter to `μ` and `β`, and evolves each row `i` of `A` either by `compositionRowForecast`
(`useComposition = true`) or by multiplicative Gamma jitter (`useComposition = false`). -/
noncomputable def nbEnPGFParamForecastPre {m N_e : ℕ} (useComposition : Bool) (p_min : ℝ)
    (ζ_μ ζ_β : Fin N_e → Fin m → ℝ) (ζ_A : Fin N_e → Matrix (Fin m) (Fin m) ℝ)
    (ξ : Fin N_e → Fin m → Fin m → ℝ) (E : NBHawkesEnsemble m N_e) :
    NBHawkesEnsemble m N_e where
  lam := E.lam
  mu := fun s i ↦ ζ_μ s i * E.mu s i
  beta := fun s i ↦ ζ_β s i * E.beta s i
  A := fun s ↦ Matrix.of fun i j ↦
    if useComposition then compositionRowForecast (E.A s i) p_min (ξ s i) j
    else ζ_A s i j * E.A s i j

/-- When the composition forecast is enabled (`useComposition = true`) on `0 < m` nodes, Step 6
preserves every member's row totals (`eq:composition`) and both row-wise stability bounds
(`eq:first_order`, `eq:second_order_row`) prior to domain projection. -/
theorem nbEnPGFParamForecastPre_rowTotal_and_bounds {m N_e : ℕ} (hm : 0 < m)
    (p_min Δt r : ℝ) (ζ_μ ζ_β : Fin N_e → Fin m → ℝ)
    (ζ_A : Fin N_e → Matrix (Fin m) (Fin m) ℝ) (ξ : Fin N_e → Fin m → Fin m → ℝ)
    (E : NBHawkesEnsemble m N_e) (s : Fin N_e) (i : Fin m) :
    let E_pre := nbEnPGFParamForecastPre true p_min ζ_μ ζ_β ζ_A ξ E
    rowTotal (E_pre.A s) i = rowTotal (E.A s) i ∧
      firstOrderRowBound (E.beta s) (E_pre.A s) Δt i =
        firstOrderRowBound (E.beta s) (E.A s) Δt i ∧
      secondOrderRowBound (E.beta s) (E_pre.A s) Δt r i =
        secondOrderRowBound (E.beta s) (E.A s) Δt r i := by
  dsimp only [nbEnPGFParamForecastPre]
  have hrow : ∀ i' j' : Fin m,
      (Matrix.of fun r c ↦ compositionRowForecast (E.A s r) p_min (ξ s r) c) i' j' =
        compositionRowForecast (E.A s i') p_min (ξ s i') j' := fun _ _ ↦ rfl
  have htot :
      rowTotal (Matrix.of fun r c ↦ compositionRowForecast (E.A s r) p_min (ξ s r) c) i =
        rowTotal (E.A s) i := by
    simp only [rowTotal_def, Matrix.of_apply]
    exact sum_compositionRowForecast_eq hm (E.A s i) p_min (ξ s i)
  have hb := compositionRowForecast_preserves_rowBounds hm (E.beta s) (E.A s) _ Δt r p_min
    (ξ s) hrow i
  simpa using ⟨htot, hb.1, hb.2⟩

/-- Full Step 4--10 parameter forecast: applies `nbEnPGFParamForecastPre` followed by projection
onto the clipped admissible domain (`projectHawkesDomain`, `eq:domain`). -/
noncomputable def nbEnPGFParamForecast {m N_e : ℕ} (useComposition : Bool)
    (μ_min β_min Δt p_min : ℝ) (ζ_μ ζ_β : Fin N_e → Fin m → ℝ)
    (ζ_A : Fin N_e → Matrix (Fin m) (Fin m) ℝ) (ξ : Fin N_e → Fin m → Fin m → ℝ)
    (E : NBHawkesEnsemble m N_e) : NBHawkesEnsemble m N_e :=
  let E_pre := nbEnPGFParamForecastPre useComposition p_min ζ_μ ζ_β ζ_A ξ E
  let proj := fun s ↦ projectHawkesDomain μ_min β_min Δt (E_pre.mu s) (E_pre.beta s) (E_pre.A s)
  ⟨E.lam, fun s ↦ (proj s).1, fun s ↦ (proj s).2.1, fun s ↦ (proj s).2.2⟩

theorem memClippedDomain_nbEnPGFParamForecast {m N_e : ℕ} (useComposition : Bool)
    {μ_min β_min Δt : ℝ} (hΔt : 0 < Δt) (hβmax : β_min * Δt ≤ 1) (p_min : ℝ)
    (ζ_μ ζ_β : Fin N_e → Fin m → ℝ) (ζ_A : Fin N_e → Matrix (Fin m) (Fin m) ℝ)
    (ξ : Fin N_e → Fin m → Fin m → ℝ) (E : NBHawkesEnsemble m N_e)
    (hlam : ∀ s i, 0 ≤ E.lam s i) :
    MemEnsembleClippedDomain μ_min β_min Δt
      (nbEnPGFParamForecast useComposition μ_min β_min Δt p_min ζ_μ ζ_β ζ_A ξ E) :=
  ⟨fun _ ↦ memClippedHawkesDomain_projectHawkesDomain hΔt hβmax _ _ _, hlam⟩

theorem memHawkesDomain_nbEnPGFParamForecast {m N_e : ℕ} (useComposition : Bool)
    {μ_min β_min Δt : ℝ} (hΔt : 0 < Δt) (hμ : 0 < μ_min) (hβpos : 0 < β_min)
    (hβmax : β_min * Δt ≤ 1) (p_min : ℝ) (ζ_μ ζ_β : Fin N_e → Fin m → ℝ)
    (ζ_A : Fin N_e → Matrix (Fin m) (Fin m) ℝ) (ξ : Fin N_e → Fin m → Fin m → ℝ)
    (E : NBHawkesEnsemble m N_e) (s : Fin N_e) :
    let E_f := nbEnPGFParamForecast useComposition μ_min β_min Δt p_min ζ_μ ζ_β ζ_A ξ E
    MemHawkesDomain (E_f.mu s) (E_f.beta s) (E_f.A s) Δt :=
  memHawkesDomain_projectHawkesDomain hΔt hμ hβpos hβmax _ _ _

/-- Step 11: memberwise conditional intensity forecast `\lambda_{k+1,i}^{f,(s)}` (`eq:model`). -/
def nbEnPGFLambdaForecast {m N_e : ℕ} (E_f : NBHawkesEnsemble m N_e) (Δt : ℝ)
    (Y_prev : Fin m → ℕ) (s : Fin N_e) (i : Fin m) : ℝ :=
  forecastIntensityStep (E_f.mu s) (E_f.beta s) (E_f.A s) Δt (E_f.lam s) Y_prev i

/-- Step 12a: memberwise forecast count mean `M^{f,(s)}_i = \lambda^{f,(s)}_{k+1,i} \Delta t`. -/
def nbEnPGFCountMeanForecast {m N_e : ℕ} (E_f : NBHawkesEnsemble m N_e) (Δt : ℝ)
    (Y_prev : Fin m → ℕ) (i : Fin m) (s : Fin N_e) : ℝ :=
  nbEnPGFLambdaForecast E_f Δt Y_prev s i * Δt

/-- Step 12b: transformed Beta-scale forecast ensemble `u^{f,(s)}_i = M^{f,(s)}_i / (r +
M^{f,(s)}_i)`. -/
noncomputable def nbEnPGFBetaCoordForecast {m N_e : ℕ} (E_f : NBHawkesEnsemble m N_e) (Δt r : ℝ)
    (Y_prev : Fin m → ℕ) (i : Fin m) (s : Fin N_e) : ℝ :=
  meanToBetaCoord r (nbEnPGFCountMeanForecast E_f Δt Y_prev i s)

theorem nbEnPGFLambdaForecast_pos {m N_e : ℕ} {E_f : NBHawkesEnsemble m N_e} {Δt : ℝ}
    (hdom : ∀ s, MemHawkesDomain (E_f.mu s) (E_f.beta s) (E_f.A s) Δt)
    (hlam : ∀ s j, 0 ≤ E_f.lam s j) (Y_prev : Fin m → ℕ) (s : Fin N_e) (i : Fin m) :
    0 < nbEnPGFLambdaForecast E_f Δt Y_prev s i :=
  forecastIntensityStep_pos (hdom s) (hlam s) Y_prev i

theorem nbEnPGFCountMeanForecast_pos {m N_e : ℕ} {E_f : NBHawkesEnsemble m N_e} {Δt : ℝ}
    (hΔt : 0 < Δt) (hdom : ∀ s, MemHawkesDomain (E_f.mu s) (E_f.beta s) (E_f.A s) Δt)
    (hlam : ∀ s j, 0 ≤ E_f.lam s j) (Y_prev : Fin m → ℕ) (i : Fin m) (s : Fin N_e) :
    0 < nbEnPGFCountMeanForecast E_f Δt Y_prev i s :=
  mul_pos (nbEnPGFLambdaForecast_pos hdom hlam Y_prev s i) hΔt

theorem nbEnPGFBetaCoordForecast_mem_Ioo {m N_e : ℕ} {E_f : NBHawkesEnsemble m N_e}
    {Δt r : ℝ} (hΔt : 0 < Δt) (hr : 0 < r)
    (hdom : ∀ s, MemHawkesDomain (E_f.mu s) (E_f.beta s) (E_f.A s) Δt)
    (hlam : ∀ s j, 0 ≤ E_f.lam s j) (Y_prev : Fin m → ℕ) (i : Fin m) (s : Fin N_e) :
    nbEnPGFBetaCoordForecast E_f Δt r Y_prev i s ∈ Set.Ioo (0 : ℝ) 1 :=
  meanToBetaCoord_mem_Ioo hr (nbEnPGFCountMeanForecast_pos hΔt hdom hlam Y_prev i s)

/-- Step 13: moment-matched Beta approximation parameters `(a_f, b_f)` with truncated ensemble
mean/variance and concentration floor `b_\star(r)` (`eq:concentration_floor`). -/
noncomputable def nbEnPGFNodeBetaParams {N_e : ℕ} (r ε_b ε_u v_min : ℝ)
    (u_f : Fin N_e → ℝ) : ℝ × ℝ :=
  concentrationFloorParams r ε_b (truncateUnitMean ε_u (ensembleMean u_f))
    (truncatePosVar v_min (ensembleVar u_f))

theorem nbEnPGFNodeBetaParams_spec {N_e : ℕ} {r ε_b ε_u v_min : ℝ} (hεb : 0 < ε_b)
    (hεu0 : 0 < ε_u) (hεu1 : ε_u < 1 / 2) (hv : 0 < v_min) (u_f : Fin N_e → ℝ) :
    let ab := nbEnPGFNodeBetaParams r ε_b ε_u v_min u_f
    0 < ab.1 ∧ 0 < ab.2 ∧
      ab.1 / (ab.1 + ab.2) = truncateUnitMean ε_u (ensembleMean u_f) ∧
      2 + ε_b ≤ ab.2 + r := by
  have hu := truncateUnitMean_mem_Ioo hεu0 hεu1 (ensembleMean u_f)
  have hspec := concentrationFloorParams_spec (r := r) hεb hu.1 hu.2
    (truncatePosVar_pos hv (ensembleVar u_f))
  exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1⟩

/-- Step 15a: sorts posterior Beta draws `u_draws` and assigns them by the rank permutation
`Tuple.sort u_f` of the forecast ensemble (`eq:rank`). -/
noncomputable def nbEnPGFNodeBetaCoordAnalysis {N_e : ℕ} (u_f u_draws : Fin N_e → ℝ)
    (s : Fin N_e) : ℝ :=
  rankAssign (Tuple.sort u_f) (u_draws ∘ Tuple.sort u_draws) s

theorem nbEnPGFNodeBetaCoordAnalysis_mem_Ioo {N_e : ℕ} {u_f u_draws : Fin N_e → ℝ}
    (hu : ∀ s, u_draws s ∈ Set.Ioo (0 : ℝ) 1) (s : Fin N_e) :
    nbEnPGFNodeBetaCoordAnalysis u_f u_draws s ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [nbEnPGFNodeBetaCoordAnalysis]
  set π_f := Tuple.sort u_f
  have hinv :
      rankAssign π_f (u_draws ∘ Tuple.sort u_draws) s =
        (u_draws ∘ Tuple.sort u_draws) (π_f.symm s) := by
    calc
      rankAssign π_f (u_draws ∘ Tuple.sort u_draws) s
          = rankAssign π_f (u_draws ∘ Tuple.sort u_draws) (π_f (π_f.symm s)) := by
            rw [Equiv.apply_symm_apply]
      _ = (u_draws ∘ Tuple.sort u_draws) (π_f.symm s) := rankAssign_apply_perm _ _ _
  rw [hinv]
  exact hu _

/-- Rearrangement optimality (`eq:rank`) of the rank-assigned Beta posterior in Step 15. -/
theorem nbEnPGFNodeBetaCoordAnalysis_optimal {N_e : ℕ} (u_f u_draws : Fin N_e → ℝ)
    (σ : Equiv.Perm (Fin N_e)) :
    ∑ s : Fin N_e, (nbEnPGFNodeBetaCoordAnalysis u_f u_draws s - u_f s) ^ 2 ≤
      ∑ s : Fin N_e, (nbEnPGFNodeBetaCoordAnalysis u_f u_draws (σ s) - u_f s) ^ 2 :=
  sum_sq_diff_rankAssign_le_perm (Tuple.monotone_sort u_f) (Tuple.monotone_sort u_draws) σ

/-- Step 15b: inverse Beta-to-mean transform `M^{a,(s)} = r u^{a,(s)} / (1 - u^{a,(s)})` and
analysed intensity `\lambda^{a,(s)} = M^{a,(s)} / \Delta t`. -/
noncomputable def nbEnPGFNodeCountMeanAnalysis {N_e : ℕ} (r : ℝ) (u_f u_draws : Fin N_e → ℝ)
    (s : Fin N_e) : ℝ :=
  betaCoordToMean r (nbEnPGFNodeBetaCoordAnalysis u_f u_draws s)

/-- Step 15b (intensity): analysed conditional rate `\lambda^{a,(s)} = M^{a,(s)} / \Delta t`. -/
noncomputable def nbEnPGFNodeLambdaAnalysis {N_e : ℕ} (r Δt : ℝ) (u_f u_draws : Fin N_e → ℝ)
    (s : Fin N_e) : ℝ :=
  nbEnPGFNodeCountMeanAnalysis r u_f u_draws s / Δt

theorem nbEnPGFNodeCountMeanAnalysis_pos {N_e : ℕ} {r : ℝ} (hr : 0 < r)
    {u_f u_draws : Fin N_e → ℝ} (hu : ∀ s, u_draws s ∈ Set.Ioo (0 : ℝ) 1) (s : Fin N_e) :
    0 < nbEnPGFNodeCountMeanAnalysis r u_f u_draws s := by
  have hm := nbEnPGFNodeBetaCoordAnalysis_mem_Ioo (u_f := u_f) hu s
  exact betaCoordToMean_pos hr hm.1 hm.2

theorem nbEnPGFNodeLambdaAnalysis_pos {N_e : ℕ} {r Δt : ℝ} (hr : 0 < r) (hΔt : 0 < Δt)
    {u_f u_draws : Fin N_e → ℝ} (hu : ∀ s, u_draws s ∈ Set.Ioo (0 : ℝ) 1) (s : Fin N_e) :
    0 < nbEnPGFNodeLambdaAnalysis r Δt u_f u_draws s :=
  div_pos (nbEnPGFNodeCountMeanAnalysis_pos hr hu s) hΔt

/-- Steps 16--17: finite-ensemble linear regression update of `μ_i, β_i, α_{ij}` (`eq:regression`)
followed by projection onto the clipped admissible domain (`projectHawkesDomain`, `eq:domain`),
paired with the analysed intensities `\lambda^{a,(s)}`. -/
noncomputable def nbEnPGFAnalysisEnsemble {m N_e : ℕ} (μ_min β_min Δt r : ℝ)
    (E_f : NBHawkesEnsemble m N_e) (M_f u_f u_draws : Fin m → Fin N_e → ℝ) :
    NBHawkesEnsemble m N_e :=
  let M_a : Fin m → Fin N_e → ℝ := fun i s ↦ nbEnPGFNodeCountMeanAnalysis r (u_f i) (u_draws i) s
  let lam_a : Fin N_e → Fin m → ℝ :=
    fun s i ↦ nbEnPGFNodeLambdaAnalysis r Δt (u_f i) (u_draws i) s
  let mu_reg : Fin N_e → Fin m → ℝ :=
    fun s i ↦ regressionUpdate (fun t ↦ E_f.mu t i) (M_f i) (M_a i) s
  let beta_reg : Fin N_e → Fin m → ℝ :=
    fun s i ↦ regressionUpdate (fun t ↦ E_f.beta t i) (M_f i) (M_a i) s
  let A_reg : Fin N_e → Matrix (Fin m) (Fin m) ℝ :=
    fun s ↦ Matrix.of fun i j ↦ regressionUpdate (fun t ↦ E_f.A t i j) (M_f i) (M_a i) s
  let proj := fun s ↦ projectHawkesDomain μ_min β_min Δt (mu_reg s) (beta_reg s) (A_reg s)
  ⟨lam_a, fun s ↦ (proj s).1, fun s ↦ (proj s).2.1, fun s ↦ (proj s).2.2⟩

theorem memClippedDomain_nbEnPGFAnalysisEnsemble {m N_e : ℕ} {μ_min β_min Δt r : ℝ}
    (hΔt : 0 < Δt) (hβmax : β_min * Δt ≤ 1) (hr : 0 < r) (E_f : NBHawkesEnsemble m N_e)
    (M_f u_f u_draws : Fin m → Fin N_e → ℝ) (hu : ∀ i s, u_draws i s ∈ Set.Ioo (0 : ℝ) 1) :
    MemEnsembleClippedDomain μ_min β_min Δt
      (nbEnPGFAnalysisEnsemble μ_min β_min Δt r E_f M_f u_f u_draws) :=
  ⟨fun _ ↦ memClippedHawkesDomain_projectHawkesDomain hΔt hβmax _ _ _,
   fun s i ↦ (nbEnPGFNodeLambdaAnalysis_pos hr hΔt (hu i) s).le⟩

theorem memHawkesDomain_nbEnPGFAnalysisEnsemble {m N_e : ℕ} {μ_min β_min Δt r : ℝ}
    (hΔt : 0 < Δt) (hμ : 0 < μ_min) (hβpos : 0 < β_min) (hβmax : β_min * Δt ≤ 1)
    (hr : 0 < r) (E_f : NBHawkesEnsemble m N_e) (M_f u_f u_draws : Fin m → Fin N_e → ℝ)
    (hu : ∀ i s, u_draws i s ∈ Set.Ioo (0 : ℝ) 1) :
    MemEnsembleHawkesDomain Δt (nbEnPGFAnalysisEnsemble μ_min β_min Δt r E_f M_f u_f u_draws) :=
  ⟨fun _ ↦ memHawkesDomain_projectHawkesDomain hΔt hμ hβpos hβmax _ _ _,
   fun s i ↦ nbEnPGFNodeLambdaAnalysis_pos hr hΔt (hu i) s⟩

/-- Filter iterate carried across steps `k = 0, 1, ..., n` of Algorithm 1 (`alg:nbenpgf`). -/
@[ext]
structure NBEnPGFIterate (m N_e : ℕ) where
  /-- Current parameter and intensity ensemble. -/
  ensemble : NBHawkesEnsemble m N_e
  /-- Current dispersion estimate `r_k`. -/
  dispersion : ℝ
  /-- Recomputed concentration floor `b_\star(r_k)` (`eq:concentration_floor`). -/
  bStarVal : ℝ
  /-- Stored forecast count-mean ensemble means `\bar M^f_{\ell,i}` (`eq:r_estimator`). -/
  forecastMean : ℕ → Fin m → ℝ
  /-- Stored forecast count-mean ensemble variances `V^f_{\ell,i}` (`eq:r_estimator`). -/
  forecastVar : ℕ → Fin m → ℝ

/-- Initial iterate at `k = 0` (`r ← r_0`, `b_\star(r_0)`). -/
def nbEnPGFInit {m N_e : ℕ} (E₀ : NBHawkesEnsemble m N_e) (r₀ ε_b : ℝ) :
    NBEnPGFIterate m N_e where
  ensemble := E₀
  dispersion := r₀
  bStarVal := bStar r₀ ε_b
  forecastMean := fun _ _ ↦ 0
  forecastVar := fun _ _ ↦ 0

/-- One assimilation step `k ↦ k + 1` of Algorithm 1 (`alg:nbenpgf`, lines 3--25). -/
noncomputable def nbEnPGFStep {m N_e : ℕ} (useComposition : Bool)
    (μ_min β_min Δt p_min ε_b r_min r_max f_r η_r : ℝ) (w_len n : ℕ)
    (isScheduled : ℕ → Bool) (Y : ℕ → Fin m → ℕ)
    (ζ_μ ζ_β : Fin N_e → Fin m → ℝ) (ζ_A : Fin N_e → Matrix (Fin m) (Fin m) ℝ)
    (ξ : Fin N_e → Fin m → Fin m → ℝ) (u_draws : Fin m → Fin N_e → ℝ)
    (k : ℕ) (it : NBEnPGFIterate m N_e) : NBEnPGFIterate m N_e :=
  let E_f := nbEnPGFParamForecast useComposition μ_min β_min Δt p_min ζ_μ ζ_β ζ_A ξ it.ensemble
  let M_f : Fin m → Fin N_e → ℝ := fun i s ↦ nbEnPGFCountMeanForecast E_f Δt (Y k) i s
  let u_f : Fin m → Fin N_e → ℝ :=
    fun i s ↦ nbEnPGFBetaCoordForecast E_f Δt it.dispersion (Y k) i s
  let E_a := nbEnPGFAnalysisEnsemble μ_min β_min Δt it.dispersion E_f M_f u_f u_draws
  let M_bar_k : Fin m → ℝ := fun i ↦ ensembleMean (M_f i)
  let V_f_k : Fin m → ℝ := fun i ↦ ensembleVar (M_f i)
  let meanHist : ℕ → Fin m → ℝ := fun ℓ ↦ if ℓ = k then M_bar_k else it.forecastMean ℓ
  let varHist : ℕ → Fin m → ℝ := fun ℓ ↦ if ℓ = k then V_f_k else it.forecastVar ℓ
  let doUpdate : Bool := decide (Int.floor (f_r * (n : ℝ)) ≤ (k : ℤ)) && isScheduled k
  let r_next : ℝ :=
    if doUpdate then
      let W_k := rollingWindow m w_len k
      let r_hat := windowDispersionEstimate r_min r_max W_k
        (fun p ↦ meanHist p.1 p.2) (fun p ↦ varHist p.1 p.2) (fun p ↦ Y (p.1 + 1) p.2)
      dispersionLogDampedUpdate η_r it.dispersion r_hat
    else
      it.dispersion
  { ensemble := E_a
    dispersion := r_next
    bStarVal := bStar r_next ε_b
    forecastMean := meanHist
    forecastVar := varHist }

/-- Multi-step trajectory of Algorithm 1 (`alg:nbenpgf`) starting from `(E₀, r₀)`. -/
noncomputable def nbEnPGFRun {m N_e : ℕ} (useComposition : Bool)
    (μ_min β_min Δt p_min ε_b r_min r_max f_r η_r : ℝ) (w_len n : ℕ)
    (isScheduled : ℕ → Bool) (Y : ℕ → Fin m → ℕ)
    (ζ_μ ζ_β : ℕ → Fin N_e → Fin m → ℝ) (ζ_A : ℕ → Fin N_e → Matrix (Fin m) (Fin m) ℝ)
    (ξ : ℕ → Fin N_e → Fin m → Fin m → ℝ) (u_draws : ℕ → Fin m → Fin N_e → ℝ)
    (E₀ : NBHawkesEnsemble m N_e) (r₀ : ℝ) : ℕ → NBEnPGFIterate m N_e
  | 0 => nbEnPGFInit E₀ r₀ ε_b
  | k + 1 =>
      nbEnPGFStep useComposition μ_min β_min Δt p_min ε_b r_min r_max f_r η_r w_len n
        isScheduled Y (ζ_μ k) (ζ_β k) (ζ_A k) (ξ k) (u_draws k) k
        (nbEnPGFRun useComposition μ_min β_min Δt p_min ε_b r_min r_max f_r η_r w_len n
          isScheduled Y ζ_μ ζ_β ζ_A ξ u_draws E₀ r₀ k)

@[simp]
theorem nbEnPGFRun_zero {m N_e : ℕ} (useComposition : Bool)
    (μ_min β_min Δt p_min ε_b r_min r_max f_r η_r : ℝ) (w_len n : ℕ)
    (isScheduled : ℕ → Bool) (Y : ℕ → Fin m → ℕ)
    (ζ_μ ζ_β : ℕ → Fin N_e → Fin m → ℝ) (ζ_A : ℕ → Fin N_e → Matrix (Fin m) (Fin m) ℝ)
    (ξ : ℕ → Fin N_e → Fin m → Fin m → ℝ) (u_draws : ℕ → Fin m → Fin N_e → ℝ)
    (E₀ : NBHawkesEnsemble m N_e) (r₀ : ℝ) :
    nbEnPGFRun useComposition μ_min β_min Δt p_min ε_b r_min r_max f_r η_r w_len n
        isScheduled Y ζ_μ ζ_β ζ_A ξ u_draws E₀ r₀ 0 =
      nbEnPGFInit E₀ r₀ ε_b := by
  rfl

@[simp]
theorem nbEnPGFRun_succ {m N_e : ℕ} (useComposition : Bool)
    (μ_min β_min Δt p_min ε_b r_min r_max f_r η_r : ℝ) (w_len n : ℕ)
    (isScheduled : ℕ → Bool) (Y : ℕ → Fin m → ℕ)
    (ζ_μ ζ_β : ℕ → Fin N_e → Fin m → ℝ) (ζ_A : ℕ → Fin N_e → Matrix (Fin m) (Fin m) ℝ)
    (ξ : ℕ → Fin N_e → Fin m → Fin m → ℝ) (u_draws : ℕ → Fin m → Fin N_e → ℝ)
    (E₀ : NBHawkesEnsemble m N_e) (r₀ : ℝ) (k : ℕ) :
    nbEnPGFRun useComposition μ_min β_min Δt p_min ε_b r_min r_max f_r η_r w_len n
        isScheduled Y ζ_μ ζ_β ζ_A ξ u_draws E₀ r₀ (k + 1) =
      nbEnPGFStep useComposition μ_min β_min Δt p_min ε_b r_min r_max f_r η_r w_len n
        isScheduled Y (ζ_μ k) (ζ_β k) (ζ_A k) (ξ k) (u_draws k) k
        (nbEnPGFRun useComposition μ_min β_min Δt p_min ε_b r_min r_max f_r η_r w_len n
          isScheduled Y ζ_μ ζ_β ζ_A ξ u_draws E₀ r₀ k) := by
  rfl

private theorem nbEnPGFStep_dispersion_mem_Icc {m N_e : ℕ} (useComposition : Bool)
    (μ_min β_min Δt p_min ε_b : ℝ) {r_min r_max : ℝ} (f_r : ℝ) {η_r : ℝ} (hr_pos : 0 < r_min)
    (hr_le : r_min ≤ r_max) (hη0 : 0 ≤ η_r) (hη1 : η_r ≤ 1) (w_len n : ℕ)
    (isScheduled : ℕ → Bool) (Y : ℕ → Fin m → ℕ)
    (ζ_μ ζ_β : Fin N_e → Fin m → ℝ) (ζ_A : Fin N_e → Matrix (Fin m) (Fin m) ℝ)
    (ξ : Fin N_e → Fin m → Fin m → ℝ) (u_draws : Fin m → Fin N_e → ℝ) (k : ℕ)
    {it : NBEnPGFIterate m N_e} (hlo : r_min ≤ it.dispersion) (hhi : it.dispersion ≤ r_max) :
    let it' := nbEnPGFStep useComposition μ_min β_min Δt p_min ε_b r_min r_max f_r η_r w_len n
      isScheduled Y ζ_μ ζ_β ζ_A ξ u_draws k it
    r_min ≤ it'.dispersion ∧ it'.dispersion ≤ r_max := by
  let E_f := nbEnPGFParamForecast useComposition μ_min β_min Δt p_min ζ_μ ζ_β ζ_A ξ it.ensemble
  let M_f : Fin m → Fin N_e → ℝ := fun i s ↦ nbEnPGFCountMeanForecast E_f Δt (Y k) i s
  let M_bar_k : Fin m → ℝ := fun i ↦ ensembleMean (M_f i)
  let V_f_k : Fin m → ℝ := fun i ↦ ensembleVar (M_f i)
  let meanHist : ℕ → Fin m → ℝ := fun ℓ ↦ if ℓ = k then M_bar_k else it.forecastMean ℓ
  let varHist : ℕ → Fin m → ℝ := fun ℓ ↦ if ℓ = k then V_f_k else it.forecastVar ℓ
  dsimp only [nbEnPGFStep]
  split_ifs with hupd
  · rw [windowDispersionEstimate_def]
    have hhat := dispersionRatioEstimate_mem_Icc hr_le
      (dispersionWindowNum (rollingWindow m w_len k)
        (fun p ↦ meanHist p.1 p.2) (fun p ↦ varHist p.1 p.2))
      (dispersionWindowDen (rollingWindow m w_len k)
        (fun p ↦ meanHist p.1 p.2) (fun p ↦ varHist p.1 p.2) (fun p ↦ Y (p.1 + 1) p.2))
    exact dispersionLogDampedUpdate_mem_Icc hr_pos hlo hhi hhat.1 hhat.2 hη0 hη1
  · exact ⟨hlo, hhi⟩

/-- Complete trajectory invariants of Algorithm 1 (`alg:nbenpgf`):
1. Dispersion bounds `r_min ≤ r_k ≤ r_max` (hence `0 < r_k`),
2. Exact recomputation of `b_\star(r_k)`,
3. Clipped and admissible Hawkes parameter domains (`eq:domain`) and strictly positive analysed
   intensities at every assimilation step `k + 1`,
4. Beta approximation positivity `0 < a_f, 0 < b_f` and finite-variance floor
   `2 + ε_b ≤ b_f + r_k` (`eq:bf_condition`),
5. Nonnegativity of stored forecast count-mean variances `V^f_{k,i}`. -/
theorem nbEnPGFRun_invariants {m N_e : ℕ} (useComposition : Bool)
    {μ_min β_min Δt p_min ε_b ε_u v_min r_min r_max f_r η_r : ℝ}
    (hΔt : 0 < Δt) (hμ : 0 < μ_min) (hβpos : 0 < β_min) (hβmax : β_min * Δt ≤ 1)
    (hεb : 0 < ε_b) (hεu0 : 0 < ε_u) (hεu1 : ε_u < 1 / 2) (hv : 0 < v_min)
    (hr_pos : 0 < r_min) (hη0 : 0 ≤ η_r) (hη1 : η_r ≤ 1) (w_len n : ℕ)
    (isScheduled : ℕ → Bool) (Y : ℕ → Fin m → ℕ)
    (ζ_μ ζ_β : ℕ → Fin N_e → Fin m → ℝ) (ζ_A : ℕ → Fin N_e → Matrix (Fin m) (Fin m) ℝ)
    (ξ : ℕ → Fin N_e → Fin m → Fin m → ℝ) (u_draws : ℕ → Fin m → Fin N_e → ℝ)
    (hu : ∀ k i s, u_draws k i s ∈ Set.Ioo (0 : ℝ) 1)
    {E₀ : NBHawkesEnsemble m N_e} (hlam₀ : ∀ s i, 0 ≤ E₀.lam s i)
    {r₀ : ℝ} (hr₀_lo : r_min ≤ r₀) (hr₀_hi : r₀ ≤ r_max) (k : ℕ) :
    let run := nbEnPGFRun useComposition μ_min β_min Δt p_min ε_b r_min r_max f_r η_r w_len n
      isScheduled Y ζ_μ ζ_β ζ_A ξ u_draws E₀ r₀
    let it := run k
    let it_next := run (k + 1)
    let E_f := nbEnPGFParamForecast useComposition μ_min β_min Δt p_min (ζ_μ k) (ζ_β k) (ζ_A k)
      (ξ k) it.ensemble
    (r_min ≤ it.dispersion ∧ it.dispersion ≤ r_max) ∧
      it.bStarVal = bStar it.dispersion ε_b ∧
      (∀ s i, 0 ≤ it.ensemble.lam s i) ∧
      MemEnsembleClippedDomain μ_min β_min Δt it_next.ensemble ∧
      MemEnsembleHawkesDomain Δt it_next.ensemble ∧
      (∀ i : Fin m,
        let u_f := fun s ↦ nbEnPGFBetaCoordForecast E_f Δt it.dispersion (Y k) i s
        let ab := nbEnPGFNodeBetaParams r_min ε_b ε_u v_min u_f
        let ab_k := nbEnPGFNodeBetaParams it.dispersion ε_b ε_u v_min u_f
        0 < ab_k.1 ∧ 0 < ab_k.2 ∧ 2 + ε_b ≤ ab_k.2 + it.dispersion ∧ 0 < ab.1) ∧
      (∀ i : Fin m, 0 ≤ it_next.forecastVar k i) := by
  have hr_le : r_min ≤ r_max := le_trans hr₀_lo hr₀_hi
  have hbase :
      ∀ q : ℕ,
        let it := nbEnPGFRun useComposition μ_min β_min Δt p_min ε_b r_min r_max f_r η_r w_len n
          isScheduled Y ζ_μ ζ_β ζ_A ξ u_draws E₀ r₀ q
        (r_min ≤ it.dispersion ∧ it.dispersion ≤ r_max) ∧
          it.bStarVal = bStar it.dispersion ε_b ∧
          (∀ s i, 0 ≤ it.ensemble.lam s i) := by
    intro q
    induction q with
    | zero => exact ⟨⟨hr₀_lo, hr₀_hi⟩, rfl, hlam₀⟩
    | succ q ih =>
      rcases ih with ⟨⟨hlo, hhi⟩, _, _⟩
      have hr_q : 0 < (nbEnPGFRun useComposition μ_min β_min Δt p_min ε_b r_min r_max f_r η_r
          w_len n isScheduled Y ζ_μ ζ_β ζ_A ξ u_draws E₀ r₀ q).dispersion :=
        lt_of_lt_of_le hr_pos hlo
      have hdisp := nbEnPGFStep_dispersion_mem_Icc useComposition μ_min β_min Δt p_min ε_b f_r
        hr_pos hr_le hη0 hη1 w_len n isScheduled Y (ζ_μ q) (ζ_β q) (ζ_A q) (ξ q) (u_draws q) q
        hlo hhi
      refine ⟨hdisp, rfl, fun s i ↦ ?_⟩
      exact (nbEnPGFNodeLambdaAnalysis_pos hr_q hΔt (hu q i) s).le
  rcases hbase k with ⟨⟨hlo, hhi⟩, hbstar, hlam⟩
  have hr_k : 0 < (nbEnPGFRun useComposition μ_min β_min Δt p_min ε_b r_min r_max f_r η_r
      w_len n isScheduled Y ζ_μ ζ_β ζ_A ξ u_draws E₀ r₀ k).dispersion :=
    lt_of_lt_of_le hr_pos hlo
  refine ⟨⟨hlo, hhi⟩, hbstar, hlam, ?_, ?_, ?_, ?_⟩
  · exact memClippedDomain_nbEnPGFAnalysisEnsemble hΔt hβmax hr_k _ _ _ _ (hu k)
  · exact memHawkesDomain_nbEnPGFAnalysisEnsemble hΔt hμ hβpos hβmax hr_k _ _ _ _ (hu k)
  · intro i
    dsimp only
    let it_k := nbEnPGFRun useComposition μ_min β_min Δt p_min ε_b r_min r_max f_r η_r w_len n
      isScheduled Y ζ_μ ζ_β ζ_A ξ u_draws E₀ r₀ k
    let E_f := nbEnPGFParamForecast useComposition μ_min β_min Δt p_min (ζ_μ k) (ζ_β k)
      (ζ_A k) (ξ k) it_k.ensemble
    let u_f : Fin N_e → ℝ := fun s ↦ nbEnPGFBetaCoordForecast E_f Δt it_k.dispersion (Y k) i s
    have h1 :=
      nbEnPGFNodeBetaParams_spec (N_e := N_e) (r := it_k.dispersion) hεb hεu0 hεu1 hv u_f
    have h2 := nbEnPGFNodeBetaParams_spec (N_e := N_e) (r := r_min) hεb hεu0 hεu1 hv u_f
    exact ⟨h1.1, h1.2.1, h1.2.2.2, h2.1⟩
  · intro i
    rw [nbEnPGFRun_succ]
    dsimp only [nbEnPGFStep]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact ensembleVar_nonneg _

/-- During the burn-in window `k < ⌊f_r * n⌋` or on unscheduled steps, Algorithm 1 leaves `r`
and `b_\star(r)` unchanged. -/
theorem nbEnPGFRun_dispersion_of_not_scheduled {m N_e : ℕ} (useComposition : Bool)
    (μ_min β_min Δt p_min ε_b r_min r_max f_r η_r : ℝ) (w_len n : ℕ)
    (isScheduled : ℕ → Bool) (Y : ℕ → Fin m → ℕ)
    (ζ_μ ζ_β : ℕ → Fin N_e → Fin m → ℝ) (ζ_A : ℕ → Fin N_e → Matrix (Fin m) (Fin m) ℝ)
    (ξ : ℕ → Fin N_e → Fin m → Fin m → ℝ) (u_draws : ℕ → Fin m → Fin N_e → ℝ)
    (E₀ : NBHawkesEnsemble m N_e) (r₀ : ℝ) {k : ℕ}
    (hnot : (k : ℤ) < Int.floor (f_r * (n : ℝ)) ∨ isScheduled k = false) :
    let run := nbEnPGFRun useComposition μ_min β_min Δt p_min ε_b r_min r_max f_r η_r w_len n
      isScheduled Y ζ_μ ζ_β ζ_A ξ u_draws E₀ r₀
    (run (k + 1)).dispersion = (run k).dispersion ∧
      (run (k + 1)).bStarVal = (run k).bStarVal := by
  have hcond : (decide (Int.floor (f_r * (n : ℝ)) ≤ (k : ℤ)) && isScheduled k) = false := by
    rcases hnot with hk | hsched
    · simp [not_le.mpr hk]
    · simp [hsched]
  have hne : ¬((decide (Int.floor (f_r * (n : ℝ)) ≤ (k : ℤ)) && isScheduled k) = true) := by
    simp [hcond]
  have hbstar :
      (nbEnPGFRun useComposition μ_min β_min Δt p_min ε_b r_min r_max f_r η_r w_len n
        isScheduled Y ζ_μ ζ_β ζ_A ξ u_draws E₀ r₀ k).bStarVal =
        bStar (nbEnPGFRun useComposition μ_min β_min Δt p_min ε_b r_min r_max f_r η_r w_len n
          isScheduled Y ζ_μ ζ_β ζ_A ξ u_draws E₀ r₀ k).dispersion ε_b := by
    cases k <;> rfl
  dsimp only
  rw [nbEnPGFRun_succ]
  dsimp only [nbEnPGFStep]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  exact ⟨rfl, hbstar.symm⟩

/-! ### 4. Non-degenerate two-node, two-member instantiation check -/

private noncomputable def twoNodeWitnessEnsemble : NBHawkesEnsemble 2 2 where
  lam := fun s i ↦ if s = 0 then (if i = 0 then 1 else 2) else (if i = 0 then 1.5 else 2.5)
  mu := fun s i ↦ if s = 0 then (if i = 0 then 0.8 else 1.0) else (if i = 0 then 1.1 else 0.9)
  beta := fun s i ↦ if s = 0 then (if i = 0 then 0.5 else 0.6) else (if i = 0 then 0.55 else 0.45)
  A := fun s ↦ Matrix.of fun i j ↦
    if s = 0 then (if i = j then 0.1 else 0.2) else (if i = j then 0.15 else 0.05)

/-- Non-degenerate instantiation check: `twoNodeWitnessEnsemble` satisfies
`MemEnsembleHawkesDomain` and its single-step Algorithm 1 forecast and analysis updates satisfy all
step invariants. -/
theorem exists_nontrivial_nbEnPGF_step_witness :
    ∃ E₀ : NBHawkesEnsemble 2 2,
      MemEnsembleHawkesDomain 1 E₀ ∧
      let E_next := (nbEnPGFRun true 0.1 0.1 1 1e-3 1e-4 0.5 500 0.1 0.03 10 100
        (fun _ ↦ true) (fun _ _ ↦ 2) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1)
        (fun _ _ ↦ Matrix.of fun _ _ ↦ 1) (fun _ _ _ _ ↦ 0)
        (fun _ _ s ↦ if s = 0 then 0.3 else 0.7) E₀ 2.0 1).ensemble
      MemEnsembleHawkesDomain 1 E_next ∧
      (∀ s, rowTotal (nbEnPGFParamForecastPre true 1e-3 (fun _ _ ↦ 1) (fun _ _ ↦ 1)
        (fun _ ↦ Matrix.of fun _ _ ↦ 1) (fun _ _ _ ↦ 0) E₀ |>.A s) 0 =
        rowTotal (E₀.A s) 0) := by
  refine ⟨twoNodeWitnessEnsemble, ?_, ?_, ?_⟩
  · refine ⟨fun s ↦ ?_, fun s i ↦ ?_⟩
    · rw [memHawkesDomain_iff]
      fin_cases s <;> refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩ <;>
        fin_cases i <;> (try fin_cases j) <;> simp [twoNodeWitnessEnsemble] <;> norm_num
    · fin_cases s <;> fin_cases i <;> simp [twoNodeWitnessEnsemble] <;> norm_num
  · have hinv := nbEnPGFRun_invariants true (μ_min := 0.1) (β_min := 0.1) (Δt := 1)
      (p_min := 1e-3) (ε_b := 1e-4) (ε_u := 1e-4) (v_min := 0.05) (r_min := 0.5)
      (r_max := 500) (f_r := 0.1) (η_r := 0.03) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) 10 100 (fun _ ↦ true) (fun _ _ ↦ 2)
      (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ _ ↦ Matrix.of fun _ _ ↦ 1)
      (fun _ _ _ _ ↦ 0) (fun _ _ s ↦ if s = 0 then 0.3 else 0.7)
      (fun _ _ s ↦ by fin_cases s <;> constructor <;> simp <;> norm_num)
      (E₀ := twoNodeWitnessEnsemble)
      (fun s i ↦ by fin_cases s <;> fin_cases i <;> simp [twoNodeWitnessEnsemble] <;> norm_num)
      (r₀ := 2.0) (by norm_num) (by norm_num) 0
    exact hinv.2.2.2.2.1
  · intro s
    exact (nbEnPGFParamForecastPre_rowTotal_and_bounds (by norm_num) 1e-3 1 2.0
      (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ Matrix.of fun _ _ ↦ 1) (fun _ _ _ ↦ 0)
      twoNodeWitnessEnsemble s 0).1

end AlgorithmOne

end Papers.arxiv_2610_22742
