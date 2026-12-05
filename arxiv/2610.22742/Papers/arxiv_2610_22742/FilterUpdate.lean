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

public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2610_22742.Model
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Parameter Forecast, Beta--Negative-Binomial Update, and Ensemble Regression

Formalizes Sections 3.1--3.3 (`sec:adaptability`, `sec:analysis`, `sec:regression`) of
`arXiv:2610.22742v1` under standard Lean axioms:

1. Mean-one multiplicative Gamma jitter (`eq:jitter`) and its mean, variance, and expectation
   invariance.
2. Projection onto the clipped admissible Hawkes parameter domain (`eq:domain`) and idempotence.
3. Memberwise discrete-time Hawkes intensity forecast (`eq:intensity_forecast`).
4. Row-composition excitation forecast (`eq:composition`) via probability flooring, centred
   log-ratio (CLR) perturbation, and softmax renormalisation, including exact CLR--softmax
   inversion on the positive simplex, row-total conservation, positivity, and invariance of the
   first- and second-moment stability row bounds (`eq:first_order`, `eq:second_order_row`).
5. Stage 1 Beta--negative-binomial coordinate transform, exact Beta--NB conjugacy
   (`eq:beta_update`), Beta-prime first and second moments (`eq:bf_condition`), and the
   mean-preserving concentration floor (`eq:concentration_floor`).
6. Rank-ordered posterior assignment (`eq:rank`) and optimality for total squared memberwise
   increment via the rearrangement inequality.
7. Stage 2 finite-ensemble linear regression update (`eq:regression`) and Cauchy--Schwarz
   ensemble-collapse bound (`eq:collapse`).

## Main declarations

* `Papers.«arxiv-2610.22742».gammaJitterMeasure`: multiplicative Gamma jitter law
  `\mathrm{Gamma}(\sigma^{-2}, \sigma^{-2})`.
* `Papers.«arxiv-2610.22742».projectHawkesDomain`: projection onto the clipped admissible domain.
* `Papers.«arxiv-2610.22742».forecastIntensityStep`: memberwise intensity forecast step.
* `Papers.«arxiv-2610.22742».compositionRowForecast`: row-composition forecast on the simplex.
* `Papers.«arxiv-2610.22742».betaPDFReal_mul_nbKernel_eq`: exact Beta--NB likelihood conjugacy.
* `Papers.«arxiv-2610.22742».concentrationFloorParams`: mean-preserving concentration floor.
* `Papers.«arxiv-2610.22742».rankAssign`,
  `Papers.«arxiv-2610.22742».sum_sq_diff_rankAssign_le_perm`: rank-ordered posterior assignment
  and rearrangement optimality.
* `Papers.«arxiv-2610.22742».regressionUpdate`,
  `Papers.«arxiv-2610.22742».abs_regressionIncrement_le`: Stage 2 ensemble regression and
  collapse bound.

## Source correspondence

* `arXiv:2610.22742v1`, Section `sec:adaptability`:
  equations `eq:jitter`, `eq:domain`, `eq:intensity_forecast`, `eq:composition`.
* `arXiv:2610.22742v1`, Section `sec:analysis`:
  equations `eq:beta_update`, `eq:bf_condition`, `eq:concentration_floor`, `eq:rank`.
* `arXiv:2610.22742v1`, Section `sec:regression`:
  equations `eq:regression`, `eq:collapse`.
-/

public section

namespace Papers.arxiv_2610_22742

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal BigOperators

/-! ### 1. Multiplicative Gamma jitter (`eq:jitter`) -/

/-- Mean-one Gamma jitter law `\mathrm{Gamma}(\text{shape } \sigma^{-2},\ \text{scale } \sigma^2)`
parameterised by shape `\sigma^{-2}` and rate `\sigma^{-2}` (`eq:jitter`). -/
noncomputable def gammaJitterMeasure (σ : ℝ) : Measure ℝ :=
  gammaMeasure (σ⁻¹ ^ 2) (σ⁻¹ ^ 2)

theorem gammaJitterMeasure_def (σ : ℝ) :
    gammaJitterMeasure σ = gammaMeasure (σ⁻¹ ^ 2) (σ⁻¹ ^ 2) := by
  rfl

theorem isProbabilityMeasure_gammaJitterMeasure {σ : ℝ} (hσ : 0 < σ) :
    IsProbabilityMeasure (gammaJitterMeasure σ) :=
  isProbabilityMeasure_gammaMeasure (by positivity) (by positivity)

/-- The Gamma jitter multiplier has unit expectation `\mathbb{E}[\zeta] = 1`. -/
theorem integral_id_gammaJitterMeasure {σ : ℝ} (hσ : 0 < σ) :
    ∫ ζ, ζ ∂gammaJitterMeasure σ = 1 := by
  rw [gammaJitterMeasure_def,
    TauCeti.Probability.integral_id_gammaMeasure (by positivity) (by positivity),
    div_self (by positivity)]

/-- The Gamma jitter multiplier has variance `\mathrm{Var}(\zeta) = \sigma^2`. -/
theorem variance_id_gammaJitterMeasure {σ : ℝ} (hσ : 0 < σ) :
    variance id (gammaJitterMeasure σ) = σ ^ 2 := by
  rw [gammaJitterMeasure_def,
    TauCeti.Probability.variance_id_gammaMeasure (by positivity) (by positivity)]
  field_simp [hσ.ne']

/-- Multiplying any parameter value `q` by `\zeta \sim \mathrm{gammaJitterMeasure}(\sigma)`
preserves its expectation `\mathbb{E}[\zeta q] = q`. -/
theorem integral_mul_const_gammaJitterMeasure {σ : ℝ} (hσ : 0 < σ) (q : ℝ) :
    ∫ ζ, ζ * q ∂gammaJitterMeasure σ = q := by
  rw [integral_mul_const, integral_id_gammaJitterMeasure hσ, one_mul]

/-! ### 2. Domain projection (`eq:domain`) and 3. Intensity forecast (`eq:intensity_forecast`) -/

/-- Clipped admissible Hawkes parameter domain `\mu_i \ge \mu_{\min}`,
`\beta_{\min} \le \beta_i \le 1 / \Delta t`, and `A_{ij} \ge 0`. -/
def MemClippedHawkesDomain {m : ℕ} (μ_min β_min Δt : ℝ) (μ β : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ i, μ_min ≤ μ i) ∧ (∀ i, β_min ≤ β i ∧ β i ≤ 1 / Δt) ∧ (∀ i j, 0 ≤ A i j)

/-- Projection of `(μ, β, A)` onto the clipped admissible Hawkes parameter domain (`eq:domain`). -/
noncomputable def projectHawkesDomain {m : ℕ} (μ_min β_min Δt : ℝ) (μ β : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) :
    (Fin m → ℝ) × (Fin m → ℝ) × Matrix (Fin m) (Fin m) ℝ :=
  (fun i ↦ max μ_min (μ i),
   fun i ↦ min (1 / Δt) (max β_min (β i)),
   Matrix.of fun i j ↦ max 0 (A i j))

/-- `projectHawkesDomain` maps any parameter triple into `MemClippedHawkesDomain`. -/
theorem memClippedHawkesDomain_projectHawkesDomain {m : ℕ} {μ_min β_min Δt : ℝ}
    (hΔt : 0 < Δt) (hβmax : β_min * Δt ≤ 1) (μ β : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) :
    let p := projectHawkesDomain μ_min β_min Δt μ β A
    MemClippedHawkesDomain μ_min β_min Δt p.1 p.2.1 p.2.2 := by
  refine ⟨fun i ↦ le_max_left _ _, fun i ↦ ⟨?_, min_le_left _ _⟩, fun i j ↦ le_max_left _ _⟩
  exact le_min ((le_div_iff₀ hΔt).mpr hβmax) (le_max_left _ _)

/-- `projectHawkesDomain` maps any parameter triple into `MemHawkesDomain` whenever
`0 < μ_min`, `0 < β_min`, `β_min * Δt ≤ 1`, and `0 < Δt`. -/
theorem memHawkesDomain_projectHawkesDomain {m : ℕ} {μ_min β_min Δt : ℝ}
    (hΔt : 0 < Δt) (hμ : 0 < μ_min) (hβpos : 0 < β_min) (hβmax : β_min * Δt ≤ 1)
    (μ β : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    let p := projectHawkesDomain μ_min β_min Δt μ β A
    MemHawkesDomain p.1 p.2.1 p.2.2 Δt := by
  have hc := memClippedHawkesDomain_projectHawkesDomain (μ_min := μ_min) hΔt hβmax μ β A
  rw [memHawkesDomain_iff]
  refine ⟨fun i ↦ lt_of_lt_of_le hμ (hc.1 i), fun i ↦ ⟨?_, ?_⟩, hc.2.2⟩
  · exact mul_pos (lt_of_lt_of_le hβpos (hc.2.1 i).1) hΔt
  · calc
      min (1 / Δt) (max β_min (β i)) * Δt ≤ (1 / Δt) * Δt :=
        mul_le_mul_of_nonneg_right (hc.2.1 i).2 hΔt.le
      _ = 1 := one_div_mul_cancel hΔt.ne'

/-- `projectHawkesDomain` fixes every point already in `MemClippedHawkesDomain`. -/
theorem projectHawkesDomain_eq_self_of_memClipped {m : ℕ} {μ_min β_min Δt : ℝ}
    {μ β : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    (h : MemClippedHawkesDomain μ_min β_min Δt μ β A) :
    projectHawkesDomain μ_min β_min Δt μ β A = (μ, β, A) := by
  dsimp only [projectHawkesDomain]
  refine Prod.ext (funext fun i ↦ max_eq_right (h.1 i)) (Prod.ext ?_ ?_)
  · dsimp only
    funext i
    rw [max_eq_right (h.2.1 i).1, min_eq_right (h.2.1 i).2]
  · dsimp only
    ext i j
    exact max_eq_right (h.2.2 i j)

/-- Exact idempotence of `projectHawkesDomain`. -/
theorem projectHawkesDomain_idem {m : ℕ} {μ_min β_min Δt : ℝ}
    (hΔt : 0 < Δt) (hβmax : β_min * Δt ≤ 1) (μ β : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) :
    let p := projectHawkesDomain μ_min β_min Δt μ β A
    projectHawkesDomain μ_min β_min Δt p.1 p.2.1 p.2.2 = p :=
  projectHawkesDomain_eq_self_of_memClipped
    (memClippedHawkesDomain_projectHawkesDomain hΔt hβmax μ β A)

/-- Memberwise discrete-time Hawkes intensity forecast (`eq:intensity_forecast`). -/
def forecastIntensityStep {m : ℕ} (μ_f β_f : Fin m → ℝ) (A_f : Matrix (Fin m) (Fin m) ℝ)
    (Δt : ℝ) (lam_a : Fin m → ℝ) (Y : Fin m → ℕ) : Fin m → ℝ :=
  hawkesRateStep μ_f β_f A_f Δt lam_a Y

theorem forecastIntensityStep_def {m : ℕ} (μ_f β_f : Fin m → ℝ)
    (A_f : Matrix (Fin m) (Fin m) ℝ) (Δt : ℝ) (lam_a : Fin m → ℝ) (Y : Fin m → ℕ) :
    forecastIntensityStep μ_f β_f A_f Δt lam_a Y = hawkesRateStep μ_f β_f A_f Δt lam_a Y := by
  rfl

@[simp]
theorem forecastIntensityStep_apply {m : ℕ} (μ_f β_f : Fin m → ℝ)
    (A_f : Matrix (Fin m) (Fin m) ℝ) (Δt : ℝ) (lam_a : Fin m → ℝ) (Y : Fin m → ℕ) (i : Fin m) :
    forecastIntensityStep μ_f β_f A_f Δt lam_a Y i =
      μ_f i + (1 - β_f i * Δt) * (lam_a i - μ_f i) + ∑ j : Fin m, A_f i j * (Y j : ℝ) := by
  rw [forecastIntensityStep_def, hawkesRateStep_apply]

theorem forecastIntensityStep_pos {m : ℕ} {μ_f β_f : Fin m → ℝ}
    {A_f : Matrix (Fin m) (Fin m) ℝ} {Δt : ℝ} (hdom : MemHawkesDomain μ_f β_f A_f Δt)
    {lam_a : Fin m → ℝ} (hlam : ∀ i, 0 ≤ lam_a i) (Y : Fin m → ℕ) (i : Fin m) :
    0 < forecastIntensityStep μ_f β_f A_f Δt lam_a Y i := by
  rw [forecastIntensityStep_def]
  have h := hawkesRateStep_ge_beta_mul_mu hdom hlam Y i
  exact lt_of_lt_of_le h.2 h.1

/-! ### 4. Row-composition parameter forecast (`eq:composition`) -/

/-- Row sum `S_i = \sum_{j=1}^m A_{ij}` of the excitation matrix. -/
def rowTotal {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) : ℝ :=
  ∑ j : Fin m, A i j

theorem rowTotal_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    rowTotal A i = ∑ j : Fin m, A i j := by
  rfl

/-- Row composition `p_{ij} = A_{ij} / S_i` when `S_i > 0`, and uniform `1 / m` otherwise. -/
noncomputable def rowComposition {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) : ℝ :=
  if 0 < rowTotal A i then A i j / rowTotal A i else (m : ℝ)⁻¹

theorem rowComposition_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    rowComposition A i j =
      if 0 < rowTotal A i then A i j / rowTotal A i else (m : ℝ)⁻¹ := by
  rfl

theorem sum_rowComposition_eq_one {m : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin m) ℝ)
    (i : Fin m) :
    ∑ j : Fin m, rowComposition A i j = 1 := by
  unfold rowComposition
  split_ifs with hS
  · rw [← Finset.sum_div, ← rowTotal_def, div_self hS.ne']
  · simp [hm.ne']

/-- Probability floor and renormalisation
`\tilde p_j = \max(p_j, p_{\min}) / \sum_\ell \max(p_\ell, p_{\min})`. -/
noncomputable def floorRenormSimplex {m : ℕ} (p : Fin m → ℝ) (p_min : ℝ) (j : Fin m) : ℝ :=
  max (p j) p_min / ∑ l : Fin m, max (p l) p_min

theorem sum_floorRenormSimplex_eq_one {m : ℕ} (p : Fin m → ℝ) (hp : ∑ j : Fin m, p j = 1)
    (p_min : ℝ) :
    ∑ j : Fin m, floorRenormSimplex p p_min j = 1 := by
  have hden : 1 ≤ ∑ l : Fin m, max (p l) p_min := by
    calc
      (1 : ℝ) = ∑ l : Fin m, p l := hp.symm
      _ ≤ ∑ l : Fin m, max (p l) p_min := Finset.sum_le_sum fun l _ ↦ le_max_left _ _
  unfold floorRenormSimplex
  rw [← Finset.sum_div, div_self (by linarith)]

theorem floorRenormSimplex_pos {m : ℕ} (p : Fin m → ℝ) (hp : ∑ j : Fin m, p j = 1)
    {p_min : ℝ} (hpmin : 0 < p_min) (j : Fin m) :
    0 < floorRenormSimplex p p_min j := by
  have hden : 1 ≤ ∑ l : Fin m, max (p l) p_min := by
    calc
      (1 : ℝ) = ∑ l : Fin m, p l := hp.symm
      _ ≤ ∑ l : Fin m, max (p l) p_min := Finset.sum_le_sum fun l _ ↦ le_max_left _ _
  exact div_pos (lt_of_lt_of_le hpmin (le_max_right _ _)) (by linarith)

theorem floorRenormSimplex_zero {m : ℕ} {p : Fin m → ℝ} (hp0 : ∀ j, 0 ≤ p j)
    (hp1 : ∑ j : Fin m, p j = 1) :
    floorRenormSimplex p 0 = p := by
  ext j
  have hmax : ∀ l : Fin m, max (p l) 0 = p l := fun l ↦ max_eq_left (hp0 l)
  simp [floorRenormSimplex, hmax, hp1]

/-- Centred log-ratio (CLR) transform
`\mathrm{clr}(p)_j = \log p_j - \frac{1}{m}\sum_\ell \log p_\ell`. -/
noncomputable def clrTransform {m : ℕ} (p : Fin m → ℝ) (j : Fin m) : ℝ :=
  Real.log (p j) - (m : ℝ)⁻¹ * ∑ l : Fin m, Real.log (p l)

/-- Softmax transform `\mathrm{softmax}(z)_j = \exp(z_j) / \sum_\ell \exp(z_\ell)`. -/
noncomputable def softmaxTransform {m : ℕ} (z : Fin m → ℝ) (j : Fin m) : ℝ :=
  Real.exp (z j) / ∑ l : Fin m, Real.exp (z l)

/-- CLR coordinates lie in the sum-zero subspace. -/
theorem sum_clrTransform_eq_zero {m : ℕ} (hm : 0 < m) (p : Fin m → ℝ) :
    ∑ j : Fin m, clrTransform p j = 0 := by
  unfold clrTransform
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_mul, sub_self]

theorem sum_softmaxTransform_eq_one {m : ℕ} (hm : 0 < m) (z : Fin m → ℝ) :
    ∑ j : Fin m, softmaxTransform z j = 1 := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hden : 0 < ∑ l : Fin m, Real.exp (z l) :=
    Finset.sum_pos (fun l _ ↦ Real.exp_pos _) Finset.univ_nonempty
  unfold softmaxTransform
  rw [← Finset.sum_div, div_self hden.ne']

/-- Softmax is the exact inverse of the CLR transform on the positive simplex. -/
theorem softmaxTransform_clrTransform_eq {m : ℕ} {p : Fin m → ℝ}
    (hp_pos : ∀ j, 0 < p j) (hp_sum : ∑ j : Fin m, p j = 1) (j : Fin m) :
    softmaxTransform (clrTransform p) j = p j := by
  set c : ℝ := (m : ℝ)⁻¹ * ∑ l : Fin m, Real.log (p l)
  have hexp : ∀ l : Fin m, Real.exp (clrTransform p l) = p l / Real.exp c := by
    intro l
    rw [clrTransform, Real.exp_sub, Real.exp_log (hp_pos l)]
  unfold softmaxTransform
  simp_rw [hexp, ← Finset.sum_div, hp_sum]
  field_simp [(Real.exp_pos c).ne']

/-- Row-composition forecast (`eq:composition`) for row `a_row` with probability floor `p_min`
and log-ratio perturbation `ξ`. -/
noncomputable def compositionRowForecast {m : ℕ} (a_row : Fin m → ℝ) (p_min : ℝ)
    (ξ : Fin m → ℝ) (j : Fin m) : ℝ :=
  let S := ∑ l : Fin m, a_row l
  let p : Fin m → ℝ := fun l ↦ if 0 < S then a_row l / S else (m : ℝ)⁻¹
  let p_tilde := floorRenormSimplex p p_min
  let z_f : Fin m → ℝ :=
    fun l ↦ clrTransform p_tilde l + (ξ l - (m : ℝ)⁻¹ * ∑ k : Fin m, ξ k)
  S * softmaxTransform z_f j

/-- At zero perturbation `ξ = 0` and positive floor `p_min > 0`, `compositionRowForecast` recovers
the floored and renormalised composition scaled by the row total. -/
theorem compositionRowForecast_zero_noise {m : ℕ} (hm : 0 < m) {a_row : Fin m → ℝ}
    {p_min : ℝ} (hpmin : 0 < p_min) (j : Fin m) :
    compositionRowForecast a_row p_min 0 j =
      (∑ l : Fin m, a_row l) *
        floorRenormSimplex (fun l ↦ if 0 < ∑ k : Fin m, a_row k then
          a_row l / ∑ k : Fin m, a_row k else (m : ℝ)⁻¹) p_min j := by
  dsimp only [compositionRowForecast]
  let S := ∑ l : Fin m, a_row l
  let p : Fin m → ℝ := fun l ↦ if 0 < S then a_row l / S else (m : ℝ)⁻¹
  have hp_sum : ∑ l : Fin m, p l = 1 := by
    dsimp [p]
    split_ifs with hS
    · rw [← Finset.sum_div, div_self hS.ne']
    · simp [hm.ne']
  have hz :
      (fun l ↦ clrTransform (floorRenormSimplex p p_min) l +
        ((0 : Fin m → ℝ) l - (m : ℝ)⁻¹ * ∑ k : Fin m, (0 : Fin m → ℝ) k)) =
      clrTransform (floorRenormSimplex p p_min) := by
    ext l
    simp
  change S * softmaxTransform _ j = S * floorRenormSimplex p p_min j
  rw [hz, softmaxTransform_clrTransform_eq (floorRenormSimplex_pos p hp_sum hpmin)
    (sum_floorRenormSimplex_eq_one p hp_sum p_min)]

/-- At `ξ = 0` and `p_min = 0`, `compositionRowForecast` reproduces any strictly positive row. -/
theorem compositionRowForecast_zero_noise_zero_min {m : ℕ} {a_row : Fin m → ℝ}
    (ha : ∀ j, 0 < a_row j) (j : Fin m) :
    compositionRowForecast a_row 0 0 j = a_row j := by
  have : Nonempty (Fin m) := ⟨j⟩
  have hS : 0 < ∑ l : Fin m, a_row l := Finset.sum_pos (fun l _ ↦ ha l) Finset.univ_nonempty
  dsimp only [compositionRowForecast]
  let S := ∑ l : Fin m, a_row l
  let p : Fin m → ℝ := fun l ↦ if 0 < S then a_row l / S else (m : ℝ)⁻¹
  have hp_eq : p = fun l ↦ a_row l / S := by
    ext l
    dsimp [p]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hS h
  have hp_pos : ∀ l, 0 < p l := fun l ↦ by
    rw [hp_eq]
    exact div_pos (ha l) hS
  have hp_sum : ∑ l : Fin m, p l = 1 := by
    simp_rw [hp_eq, ← Finset.sum_div]
    exact div_self hS.ne'
  have hfloor : floorRenormSimplex p 0 = p :=
    floorRenormSimplex_zero (fun l ↦ (hp_pos l).le) hp_sum
  have hz :
      (fun l ↦ clrTransform (floorRenormSimplex p 0) l +
        ((0 : Fin m → ℝ) l - (m : ℝ)⁻¹ * ∑ k : Fin m, (0 : Fin m → ℝ) k)) =
      clrTransform p := by
    ext l
    simp [hfloor]
  change S * softmaxTransform _ j = a_row j
  rw [hz, softmaxTransform_clrTransform_eq hp_pos hp_sum, hp_eq, mul_div_cancel₀ _ hS.ne']

/-- Exact conservation of the row total `\sum_j \alpha_{ij}^f = \sum_j \alpha_{ij}^a`. -/
theorem sum_compositionRowForecast_eq {m : ℕ} (hm : 0 < m) (a_row : Fin m → ℝ)
    (p_min : ℝ) (ξ : Fin m → ℝ) :
    ∑ j : Fin m, compositionRowForecast a_row p_min ξ j = ∑ j : Fin m, a_row j := by
  dsimp only [compositionRowForecast]
  rw [← Finset.mul_sum, sum_softmaxTransform_eq_one hm, mul_one]

/-- Every entry produced by `compositionRowForecast` is strictly positive whenever the row total
is strictly positive. -/
theorem compositionRowForecast_pos {m : ℕ} {a_row : Fin m → ℝ}
    (hS : 0 < ∑ j : Fin m, a_row j) (p_min : ℝ) (ξ : Fin m → ℝ) (j : Fin m) :
    0 < compositionRowForecast a_row p_min ξ j := by
  have : Nonempty (Fin m) := ⟨j⟩
  dsimp only [compositionRowForecast]
  set z_f : Fin m → ℝ :=
    fun l ↦ clrTransform
      (floorRenormSimplex
        (fun k ↦ if 0 < ∑ i : Fin m, a_row i then a_row k / ∑ i : Fin m, a_row i else (m : ℝ)⁻¹)
        p_min) l +
      (ξ l - (m : ℝ)⁻¹ * ∑ k : Fin m, ξ k)
  change 0 < (∑ l : Fin m, a_row l) * softmaxTransform z_f j
  unfold softmaxTransform
  exact mul_pos hS (div_pos (Real.exp_pos _)
    (Finset.sum_pos (fun l _ ↦ Real.exp_pos (z_f l)) Finset.univ_nonempty))

/-- Row-wise first-moment stability functional `1 - \beta_i \Delta t + \Delta t \sum_j A_{ij}`
from `eq:first_order`. -/
def firstOrderRowBound {m : ℕ} (β : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (Δt : ℝ) (i : Fin m) : ℝ :=
  1 - β i * Δt + Δt * rowTotal A i

/-- Row-wise second-moment stability functional
`(1 - \beta_i \Delta t + \Delta t \sum_j A_{ij})^2 + (\Delta t^2 / r)(\sum_j A_{ij})^2`
from `eq:second_order_row`. -/
noncomputable def secondOrderRowBound {m : ℕ} (β : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (Δt r : ℝ) (i : Fin m) : ℝ :=
  (firstOrderRowBound β A Δt i) ^ 2 + (Δt ^ 2 / r) * (rowTotal A i) ^ 2

/-- Holding the row total fixed preserves both the first-order (`eq:first_order`) and
second-order (`eq:second_order_row`) row-wise stability quantities for fixed `\beta, r`. -/
theorem compositionRowForecast_preserves_rowBounds {m : ℕ} (hm : 0 < m)
    (β : Fin m → ℝ) (A_a A_f : Matrix (Fin m) (Fin m) ℝ) (Δt r p_min : ℝ)
    (ξ : Fin m → Fin m → ℝ)
    (hrow : ∀ i j, A_f i j = compositionRowForecast (A_a i) p_min (ξ i) j) (i : Fin m) :
    firstOrderRowBound β A_f Δt i = firstOrderRowBound β A_a Δt i ∧
      secondOrderRowBound β A_f Δt r i = secondOrderRowBound β A_a Δt r i := by
  have htot : rowTotal A_f i = rowTotal A_a i := by
    simp only [rowTotal, hrow i]
    exact sum_compositionRowForecast_eq hm (A_a i) p_min (ξ i)
  have h1 : firstOrderRowBound β A_f Δt i = firstOrderRowBound β A_a Δt i := by
    simp [firstOrderRowBound, htot]
  refine ⟨h1, ?_⟩
  simp [secondOrderRowBound, h1, htot]

/-! ### 5. Stage 1 Beta--NB transform, conjugacy, Beta-prime moments, and concentration floor -/

/-- Forward mean-to-Beta probability transform `u = M / (r + M)` (`eq:beta_update`). -/
noncomputable def meanToBetaCoord (r M : ℝ) : ℝ :=
  M / (r + M)

/-- Inverse Beta-to-mean transform `M = r u / (1 - u)` (`eq:beta_update`). -/
noncomputable def betaCoordToMean (r u : ℝ) : ℝ :=
  r * u / (1 - u)

theorem meanToBetaCoord_mem_Ioo {r M : ℝ} (hr : 0 < r) (hM : 0 < M) :
    meanToBetaCoord r M ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨div_pos hM (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

theorem betaCoordToMean_pos {r u : ℝ} (hr : 0 < r) (hu0 : 0 < u) (hu1 : u < 1) :
    0 < betaCoordToMean r u :=
  div_pos (mul_pos hr hu0) (by linarith)

theorem betaCoordToMean_meanToBetaCoord {r M : ℝ} (hr : 0 < r) (hM : 0 < M) :
    betaCoordToMean r (meanToBetaCoord r M) = M := by
  have hrm : r + M ≠ 0 := by linarith
  simp only [meanToBetaCoord, betaCoordToMean]
  field_simp [hr.ne', hrm]
  ring

theorem meanToBetaCoord_betaCoordToMean {r u : ℝ} (hr : 0 < r) (hu1 : u < 1) :
    meanToBetaCoord r (betaCoordToMean r u) = u := by
  have h1u : 1 - u ≠ 0 := by linarith
  simp only [meanToBetaCoord, betaCoordToMean]
  field_simp [hr.ne', h1u]
  ring

/-- Exact Beta--negative-binomial likelihood conjugacy (`eq:beta_update`):
multiplying `\mathrm{Beta}(a, b)` density by `u^y (1 - u)^r` yields `\mathrm{Beta}(a + y, b + r)`
density scaled by the marginal likelihood ratio `\mathrm{B}(a + y, b + r) / \mathrm{B}(a, b)`. -/
theorem betaPDFReal_mul_nbKernel_eq {a b r u : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hu0 : 0 < u) (hu1 : u < 1) (y : ℕ) :
    betaPDFReal a b u * (u ^ y * (1 - u) ^ r) =
      (beta (a + (y : ℝ)) (b + r) / beta a b) * betaPDFReal (a + (y : ℝ)) (b + r) u := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hb1 : beta a b ≠ 0 := (beta_pos ha hb).ne'
  have hb2 : beta (a + (y : ℝ)) (b + r) ≠ 0 :=
    (beta_pos (by positivity) (by positivity)).ne'
  have hu : 0 < u ∧ u < 1 := ⟨hu0, hu1⟩
  simp only [betaPDFReal, ite_eq_left hu]
  rw [← Real.rpow_natCast u y]
  have hpu : u ^ (a - 1) * u ^ (y : ℝ) = u ^ (a + (y : ℝ) - 1) := by
    rw [← Real.rpow_add hu0]
    ring_nf
  have hp1u : (1 - u) ^ (b - 1) * (1 - u) ^ r = (1 - u) ^ (b + r - 1) := by
    rw [← Real.rpow_add h1u]
    ring_nf
  calc
    1 / beta a b * u ^ (a - 1) * (1 - u) ^ (b - 1) * (u ^ (y : ℝ) * (1 - u) ^ r)
      = (1 / beta a b) * (u ^ (a - 1) * u ^ (y : ℝ)) * ((1 - u) ^ (b - 1) * (1 - u) ^ r) := by
          ring
    _ = (1 / beta a b) * u ^ (a + (y : ℝ) - 1) * (1 - u) ^ (b + r - 1) := by
          rw [hpu, hp1u]
    _ = (beta (a + (y : ℝ)) (b + r) / beta a b) *
          (1 / beta (a + (y : ℝ)) (b + r) * u ^ (a + (y : ℝ) - 1) * (1 - u) ^ (b + r - 1)) := by
          field_simp [hb1, hb2]

/-- First moment of the Beta-prime ratio `M / r = u / (1 - u)` under `u \sim \mathrm{Beta}(a, b)`
for `a > 0` and `b > 1` (`eq:bf_condition`). -/
theorem integral_div_one_sub_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 1 < b) :
    ∫ u, (u / (1 - u)) ∂betaMeasure a b = a / (b - 1) := by
  have hb1 : 0 < b - 1 := sub_pos.mpr hb
  have hae : (fun u : ℝ ↦ u / (1 - u)) =ᵐ[betaMeasure a b]
      fun u : ℝ ↦ u ^ (1 : ℝ) * (1 - u) ^ (-1 : ℝ) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure a b] with u _
    rw [Real.rpow_one, Real.rpow_neg_one, div_eq_mul_inv]
  rw [integral_congr_ae hae,
    TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure
      ha (by linarith) (by linarith) (by linarith),
    ← sub_eq_add_neg]
  simp only [beta]
  rw [Real.Gamma_add_one ha.ne', show a + 1 + (b - 1) = a + b by ring,
    show b = (b - 1) + 1 by ring, Real.Gamma_add_one hb1.ne']
  have hab : a + (b - 1 + 1) = a + b := by ring
  have hb1_eq : b - 1 + 1 - 1 = b - 1 := by ring
  have hg1 : Real.Gamma (b - 1) ≠ 0 := (Real.Gamma_pos_of_pos hb1).ne'
  have hg2 : Real.Gamma (a + b) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith : 0 < a + b)).ne'
  have hg3 : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  rw [hab, hb1_eq, div_div_div_cancel_right₀ hg2]
  have hden : Real.Gamma a * ((b - 1) * Real.Gamma (b - 1)) ≠ 0 :=
    mul_ne_zero hg3 (mul_ne_zero hb1.ne' hg1)
  rw [div_eq_div_iff hden hb1.ne']
  ring

/-- Second moment of the Beta-prime ratio `M / r = u / (1 - u)` under `u \sim \mathrm{Beta}(a, b)`
for `a > 0` and `b > 2` (`eq:bf_condition`). -/
theorem integral_sq_div_one_sub_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 2 < b) :
    ∫ u, (u / (1 - u)) ^ 2 ∂betaMeasure a b = a * (a + 1) / ((b - 1) * (b - 2)) := by
  have hb1 : 0 < b - 1 := by linarith
  have hb2 : 0 < b - 2 := by linarith
  have hae : (fun u : ℝ ↦ (u / (1 - u)) ^ 2) =ᵐ[betaMeasure a b]
      fun u : ℝ ↦ u ^ (2 : ℝ) * (1 - u) ^ (-2 : ℝ) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure a b] with u hu
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2.le
    rw [div_pow, div_eq_mul_inv, Real.rpow_two, Real.rpow_neg h1u, Real.rpow_two]
  rw [integral_congr_ae hae,
    TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure
      ha (by linarith) (by linarith) (by linarith),
    ← sub_eq_add_neg]
  simp only [beta]
  rw [show a + 2 = (a + 1) + 1 by ring, Real.Gamma_add_one (by linarith),
    Real.Gamma_add_one ha.ne', show (a + 1) + 1 + (b - 2) = a + b by ring,
    show b = (b - 1) + 1 by ring, Real.Gamma_add_one hb1.ne',
    show b - 1 = (b - 2) + 1 by ring, Real.Gamma_add_one hb2.ne']
  have hab : a + (b - 2 + 1 + 1) = a + b := by ring
  have hb1_eq : b - 2 + 1 = b - 1 := by ring
  have hb1_sub : b - 1 + 1 - 1 = b - 1 := by ring
  have hb2_sub : b - 1 + 1 - 2 = b - 2 := by ring
  have hg1 : Real.Gamma (b - 2) ≠ 0 := (Real.Gamma_pos_of_pos hb2).ne'
  have hg2 : Real.Gamma (a + b) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith : 0 < a + b)).ne'
  have hg3 : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  rw [hab, hb1_eq, hb1_sub, hb2_sub, div_div_div_cancel_right₀ hg2]
  have hden1 : Real.Gamma a * ((b - 1) * ((b - 2) * Real.Gamma (b - 2))) ≠ 0 :=
    mul_ne_zero hg3 (mul_ne_zero hb1.ne' (mul_ne_zero hb2.ne' hg1))
  have hden2 : (b - 1) * (b - 2) ≠ 0 := mul_ne_zero hb1.ne' hb2.ne'
  rw [div_eq_div_iff hden1 hden2]
  ring

/-- Dispersion-dependent shape floor `b_\star(r) = \max\{\epsilon_b,\ 2 - r + \epsilon_b\}`
(`eq:concentration_floor`). -/
def bStar (r ε_b : ℝ) : ℝ :=
  max ε_b (2 - r + ε_b)

/-- Mean-preserving concentration floor `(a_f, b_f)` (`eq:concentration_floor`). -/
noncomputable def concentrationFloorParams (r ε_b u_bar v_u : ℝ) : ℝ × ℝ :=
  let κ_f := max (u_bar * (1 - u_bar) / v_u - 1) (bStar r ε_b / (1 - u_bar))
  (κ_f * u_bar, κ_f * (1 - u_bar))

/-- Properties of `concentrationFloorParams`: positivity of `(a_f, b_f)`, exact preservation of
the Beta mean `\bar u^f`, satisfaction of the finite-variance floor `b_f + r \ge 2 + \epsilon_b`
(`eq:bf_condition`), and variance bound `\bar u^f(1 - \bar u^f) / (\kappa_f + 1) \le v_u^f`. -/
theorem concentrationFloorParams_spec {r ε_b u_bar v_u : ℝ} (hε : 0 < ε_b)
    (hu0 : 0 < u_bar) (hu1 : u_bar < 1) (hv : 0 < v_u) :
    let ab := concentrationFloorParams r ε_b u_bar v_u
    let κ_f := max (u_bar * (1 - u_bar) / v_u - 1) (bStar r ε_b / (1 - u_bar))
    0 < ab.1 ∧ 0 < ab.2 ∧ ab.1 / (ab.1 + ab.2) = u_bar ∧
      2 + ε_b ≤ ab.2 + r ∧ u_bar * (1 - u_bar) / (κ_f + 1) ≤ v_u := by
  dsimp only [concentrationFloorParams]
  set κ_f := max (u_bar * (1 - u_bar) / v_u - 1) (bStar r ε_b / (1 - u_bar))
  have h1u : 0 < 1 - u_bar := sub_pos.mpr hu1
  have hbstar_pos : 0 < bStar r ε_b := lt_of_lt_of_le hε (le_max_left _ _)
  have hκ_ge : bStar r ε_b / (1 - u_bar) ≤ κ_f := le_max_right _ _
  have hκ_pos : 0 < κ_f := lt_of_lt_of_le (div_pos hbstar_pos h1u) hκ_ge
  have hsum : κ_f * u_bar + κ_f * (1 - u_bar) = κ_f := by ring
  refine ⟨mul_pos hκ_pos hu0, mul_pos hκ_pos h1u, ?_, ?_, ?_⟩
  · rw [hsum, mul_div_cancel_left₀ _ hκ_pos.ne']
  · have hbf : bStar r ε_b ≤ κ_f * (1 - u_bar) := (div_le_iff₀ h1u).mp hκ_ge
    have hb2 : 2 - r + ε_b ≤ bStar r ε_b := le_max_right _ _
    linarith
  · have hκ_var : u_bar * (1 - u_bar) / v_u - 1 ≤ κ_f := le_max_left _ _
    have h1 : u_bar * (1 - u_bar) ≤ (κ_f + 1) * v_u := (div_le_iff₀ hv).mp (by linarith)
    exact (div_le_iff₀ (by linarith : 0 < κ_f + 1)).mpr (by linarith)

/-! ### 6. Rank-ordered assignment (`eq:rank`) and rearrangement optimality -/

/-- Rank-ordered posterior assignment (`eq:rank`): given a permutation `\pi_f` ordering the
forecast ensemble `u_f \circ \pi_f` and sorted posterior draws `u_tilde`, assigns
`u_a (\pi_f q) = u_tilde q`, i.e. `u_a s = u_tilde (\pi_f^{-1} s)`. -/
def rankAssign {N_e : ℕ} (π_f : Equiv.Perm (Fin N_e)) (u_tilde : Fin N_e → ℝ)
    (s : Fin N_e) : ℝ :=
  u_tilde (π_f.symm s)

@[simp]
theorem rankAssign_apply_perm {N_e : ℕ} (π_f : Equiv.Perm (Fin N_e))
    (u_tilde : Fin N_e → ℝ) (q : Fin N_e) :
    rankAssign π_f u_tilde (π_f q) = u_tilde q := by
  simp [rankAssign]

/-- `rankAssign` preserves monotonicity along the forecast rank ordering `\pi_f`. -/
theorem monotone_rankAssign_comp {N_e : ℕ} (π_f : Equiv.Perm (Fin N_e))
    {u_tilde : Fin N_e → ℝ} (hu_tilde : Monotone u_tilde) :
    Monotone (rankAssign π_f u_tilde ∘ π_f) := by
  intro q₁ q₂ hq
  simpa [rankAssign] using hu_tilde hq

/-- Forecast `u_f` and rank-assigned posterior `rankAssign π_f u_tilde` co-vary monotonically. -/
theorem monovary_forecast_rankAssign {N_e : ℕ} {u_f u_tilde : Fin N_e → ℝ}
    {π_f : Equiv.Perm (Fin N_e)} (hu_f : Monotone (u_f ∘ π_f)) (hu_tilde : Monotone u_tilde) :
    Monovary u_f (rankAssign π_f u_tilde) := by
  intro s₁ s₂ hlt
  have hnot : ¬ π_f.symm s₂ ≤ π_f.symm s₁ := by
    intro hle
    have hmon := hu_tilde hle
    simp only [rankAssign] at hlt
    linarith
  have hq : π_f.symm s₁ < π_f.symm s₂ := lt_of_not_ge hnot
  have huf := hu_f hq.le
  simpa using huf

/-- Rearrangement optimality (`eq:rank`): among all permutations `\sigma` of the same sorted
posterior sample, the rank-ordered assignment `u_a = rankAssign π_f u_tilde` minimises the total
squared memberwise increment `\sum_{s=1}^{N_e} (u_a^{(s)} - u_f^{(s)})^2`. -/
theorem sum_sq_diff_rankAssign_le_perm {N_e : ℕ} {u_f u_tilde : Fin N_e → ℝ}
    {π_f : Equiv.Perm (Fin N_e)} (hu_f : Monotone (u_f ∘ π_f)) (hu_tilde : Monotone u_tilde)
    (σ : Equiv.Perm (Fin N_e)) :
    ∑ s : Fin N_e, (rankAssign π_f u_tilde s - u_f s) ^ 2 ≤
      ∑ s : Fin N_e, (rankAssign π_f u_tilde (σ s) - u_f s) ^ 2 := by
  set u_a := rankAssign π_f u_tilde
  have hrearr :
      ∑ s : Fin N_e, u_f s * u_a (σ s) ≤ ∑ s : Fin N_e, u_f s * u_a s :=
    (monovary_forecast_rankAssign hu_f hu_tilde).sum_mul_comp_perm_le_sum_mul
  have hsq : ∑ s : Fin N_e, u_a (σ s) ^ 2 = ∑ s : Fin N_e, u_a s ^ 2 :=
    Equiv.sum_comp σ (fun s ↦ u_a s ^ 2)
  have hexp1 :
      ∑ s : Fin N_e, (u_a s - u_f s) ^ 2 =
        (∑ s : Fin N_e, u_a s ^ 2) + (∑ s : Fin N_e, u_f s ^ 2) -
          2 * ∑ s : Fin N_e, u_f s * u_a s := by
    have hterm :
        ∀ s : Fin N_e, (u_a s - u_f s) ^ 2 = u_a s ^ 2 + u_f s ^ 2 - 2 * (u_f s * u_a s) :=
      fun s ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hexp2 :
      ∑ s : Fin N_e, (u_a (σ s) - u_f s) ^ 2 =
        (∑ s : Fin N_e, u_a (σ s) ^ 2) + (∑ s : Fin N_e, u_f s ^ 2) -
          2 * ∑ s : Fin N_e, u_f s * u_a (σ s) := by
    have hterm :
        ∀ s : Fin N_e,
          (u_a (σ s) - u_f s) ^ 2 = u_a (σ s) ^ 2 + u_f s ^ 2 - 2 * (u_f s * u_a (σ s)) :=
      fun s ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-! ### 7. Stage 2 ensemble regression (`eq:regression`) and collapse bound (`eq:collapse`) -/

/-- Empirical ensemble mean `\bar x = N_e^{-1} \sum_{s=1}^{N_e} x^{(s)}`. -/
noncomputable def ensembleMean {N_e : ℕ} (x : Fin N_e → ℝ) : ℝ :=
  (N_e : ℝ)⁻¹ * ∑ s : Fin N_e, x s

/-- Empirical ensemble variance `\mathrm{Var}(x) = N_e^{-1} \sum_{s=1}^{N_e} (x^{(s)} - \bar x)^2`.
-/
noncomputable def ensembleVar {N_e : ℕ} (x : Fin N_e → ℝ) : ℝ :=
  (N_e : ℝ)⁻¹ * ∑ s : Fin N_e, (x s - ensembleMean x) ^ 2

/-- Empirical ensemble covariance
`\mathrm{Cov}(x, y) = N_e^{-1} \sum_{s=1}^{N_e} (x^{(s)} - \bar x)(y^{(s)} - \bar y)`. -/
noncomputable def ensembleCov {N_e : ℕ} (x y : Fin N_e → ℝ) : ℝ :=
  (N_e : ℝ)⁻¹ * ∑ s : Fin N_e, (x s - ensembleMean x) * (y s - ensembleMean y)

/-- Stage 2 linear regression gain `K = \mathrm{Cov}(q^f, M^f) / \mathrm{Var}(M^f)`
(`eq:regression`). -/
noncomputable def regressionGain {N_e : ℕ} (q_f M_f : Fin N_e → ℝ) : ℝ :=
  ensembleCov q_f M_f / ensembleVar M_f

/-- Stage 2 memberwise parameter regression update (`eq:regression`):
`q^{a,(s)} = q^{f,(s)} + \frac{\mathrm{Cov}(q^f, M^f)}{\mathrm{Var}(M^f)} (M^{a,(s)} - M^{f,(s)})`.
-/
noncomputable def regressionUpdate {N_e : ℕ} (q_f M_f M_a : Fin N_e → ℝ) (s : Fin N_e) : ℝ :=
  q_f s + regressionGain q_f M_f * (M_a s - M_f s)

theorem ensembleVar_nonneg {N_e : ℕ} (x : Fin N_e → ℝ) : 0 ≤ ensembleVar x :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma sum_mul_sq_le_sq_mul_sq {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hid :
      ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 =
        2 * ((∑ i ∈ s, a i ^ 2) * (∑ j ∈ s, b j ^ 2) - (∑ i ∈ s, a i * b i) ^ 2) := by
    have hterm :
        ∀ i j : ι,
          (a i * b j - a j * b i) ^ 2 =
            a i ^ 2 * b j ^ 2 + a j ^ 2 * b i ^ 2 - 2 * ((a i * b i) * (a j * b j)) :=
      fun i j ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    rw [← Finset.mul_sum]
    ring
  linarith

/-- Ensemble Cauchy--Schwarz inequality
`|\mathrm{Cov}(x, y)| \le \{\mathrm{Var}(x)\,\mathrm{Var}(y)\}^{1/2}`. -/
theorem abs_ensembleCov_le_sqrt_mul {N_e : ℕ} (x y : Fin N_e → ℝ) :
    |ensembleCov x y| ≤ Real.sqrt (ensembleVar x * ensembleVar y) := by
  have hcs := sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun s ↦ x s - ensembleMean x) (fun s ↦ y s - ensembleMean y)
  have hsq : (ensembleCov x y) ^ 2 ≤ ensembleVar x * ensembleVar y := by
    unfold ensembleCov ensembleVar
    have hrew :
        ((N_e : ℝ)⁻¹ * ∑ s : Fin N_e, (x s - ensembleMean x) * (y s - ensembleMean y)) ^ 2 =
          ((N_e : ℝ)⁻¹) ^ 2 *
            (∑ s : Fin N_e, (x s - ensembleMean x) * (y s - ensembleMean y)) ^ 2 := by
      ring
    have hrew2 :
        ((N_e : ℝ)⁻¹ * ∑ s : Fin N_e, (x s - ensembleMean x) ^ 2) *
            ((N_e : ℝ)⁻¹ * ∑ s : Fin N_e, (y s - ensembleMean y) ^ 2) =
          ((N_e : ℝ)⁻¹) ^ 2 *
            ((∑ s : Fin N_e, (x s - ensembleMean x) ^ 2) *
              (∑ s : Fin N_e, (y s - ensembleMean y) ^ 2)) := by
      ring
    rw [hrew, hrew2]
    exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-- Ensemble-collapse bound (`eq:collapse`): when `\mathrm{Var}(M^f) \ge d_0 > 0` and
`|M^{a,(s)} - M^{f,(s)}| \le C`, the regression increment obeys
`|K_{\alpha,ij}(M^{a,(s)} - M^{f,(s)})| \le C \{\mathrm{Var}(\alpha_{ij}^f) / d_0\}^{1/2}`. -/
theorem abs_regressionIncrement_le {N_e : ℕ} {α_f M_f M_a : Fin N_e → ℝ} {d₀ C : ℝ}
    (hd₀ : 0 < d₀) (hvarM : d₀ ≤ ensembleVar M_f) {s : Fin N_e}
    (hC : |M_a s - M_f s| ≤ C) :
    |regressionGain α_f M_f * (M_a s - M_f s)| ≤ C * Real.sqrt (ensembleVar α_f / d₀) := by
  have hVM : 0 < ensembleVar M_f := lt_of_lt_of_le hd₀ hvarM
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) hC
  have hgain : |regressionGain α_f M_f| ≤ Real.sqrt (ensembleVar α_f / ensembleVar M_f) := by
    rw [regressionGain, abs_div, abs_of_pos hVM]
    have hcs := abs_ensembleCov_le_sqrt_mul α_f M_f
    rw [Real.sqrt_mul (ensembleVar_nonneg α_f)] at hcs
    calc
      |ensembleCov α_f M_f| / ensembleVar M_f ≤
          (Real.sqrt (ensembleVar α_f) * Real.sqrt (ensembleVar M_f)) / ensembleVar M_f :=
        div_le_div_of_nonneg_right hcs hVM.le
      _ = Real.sqrt (ensembleVar α_f) / Real.sqrt (ensembleVar M_f) := by
        conv_lhs => arg 2; rw [← Real.mul_self_sqrt hVM.le]
        exact mul_div_mul_right _ _ (Real.sqrt_ne_zero'.mpr hVM)
      _ = Real.sqrt (ensembleVar α_f / ensembleVar M_f) :=
        (Real.sqrt_div (ensembleVar_nonneg α_f) _).symm
  have hmon :
      Real.sqrt (ensembleVar α_f / ensembleVar M_f) ≤ Real.sqrt (ensembleVar α_f / d₀) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (ensembleVar_nonneg α_f) hd₀ hvarM)
  calc
    |regressionGain α_f M_f * (M_a s - M_f s)| =
        |regressionGain α_f M_f| * |M_a s - M_f s| := abs_mul _ _
    _ ≤ Real.sqrt (ensembleVar α_f / ensembleVar M_f) * C :=
        mul_le_mul hgain hC (abs_nonneg _) (Real.sqrt_nonneg _)
    _ = C * Real.sqrt (ensembleVar α_f / ensembleVar M_f) := mul_comm _ _
    _ ≤ C * Real.sqrt (ensembleVar α_f / d₀) := mul_le_mul_of_nonneg_left hmon hC0

end Papers.arxiv_2610_22742
