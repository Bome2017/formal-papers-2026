module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balazs Hoffmann, Miklos Rasonyi,
   "Exponential investors with weakly mean-reverting prices", arXiv:2610.08631 (v1),
   https://arxiv.org/abs/2610.08631v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_08631.WeakMeanRevSDE

import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.Novikov
import PaperLib.Probability.StochasticCalculus.StochasticExponential

/-!
# Exponential Moment of the Occupation Functional (Section 7, Lemma 7.1)

This module formalizes Section 7 (Lemma 7.1, equations (7.1)–(7.3)) of Balázs Hoffmann and
Miklós Rásonyi, *"Exponential investors with weakly mean-reverting prices"* (`arXiv:2610.08631v1`),
under standard Lean axioms.

## Main Definitions

* `Papers.arxiv_2610_08631.occupationFunctional`: the occupation functional
  $\Xi_t := \int_0^t |X_s|^{2\beta}\,ds$ from equation (7.1).

## Main Results

* `Papers.arxiv_2610_08631.lem_7_1_exponential_moment`: Lemma 7.1 (`\label{lem:7.1}`, first
  inequality of (7.2)), establishing uniform exponential integrability
  $\mathbb{E}[\exp(\delta_0 \Xi_t)] \le C_0 e^{c_0 t}$ for explicit model-dependent constants
  $\delta_0, c_0, C_0 > 0$ depending only on $\alpha$ and $\beta$.
* `Papers.arxiv_2610_08631.lem_7_1_tail_bound`: Lemma 7.1 (`\label{lem:7.1}`, second
  inequality of (7.2)), establishing the exponential tail bound
  $\mathbb{P}(\Xi_t \ge r) \le C_0 \exp(c_0 t - \delta_0 r)$ via Markov's inequality.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2610_08631

section OccupationFunctional

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- Occupation functional $\Xi_t := \int_0^t |X_s|^{2\beta}\,ds$ defined in (7.1). -/
@[expose] noncomputable def occupationFunctional (β : ℝ) (X : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in Ioc 0 t, |X s ω| ^ (2 * β) ∂nnvolume

/-- Definitional unfolding lemma for `occupationFunctional`. -/
theorem occupationFunctional_def (β : ℝ) (X : ℝ≥0 → Ω → ℝ) :
    occupationFunctional β X = fun t ω ↦ ∫ s in Ioc 0 t, |X s ω| ^ (2 * β) ∂nnvolume := rfl

/-- Pointwise evaluation formula for `occupationFunctional`. -/
@[simp]
theorem occupationFunctional_apply (β : ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    occupationFunctional β X t ω = ∫ s in Ioc 0 t, |X s ω| ^ (2 * β) ∂nnvolume := rfl

/-- The occupation functional $\Xi_t$ is nonnegative everywhere. -/
theorem occupationFunctional_nonneg (β : ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 ≤ occupationFunctional β X t ω :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _

/-- Sample paths $t \mapsto \Xi_t(\omega)$ of the occupation functional are continuous when
$X(\cdot, \omega)$ is continuous and $\beta > 0$. -/
theorem continuous_occupationFunctional {β : ℝ} (hβ : 0 < β) {X : ℝ≥0 → Ω → ℝ}
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) (ω : Ω) :
    Continuous (fun t ↦ occupationFunctional β X t ω) :=
  continuous_integral_Ioc_of_forall_integrable fun T ↦
    (((Real.continuous_rpow_const (by positivity)).comp
      (continuous_abs.comp (hX_cont ω))).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self)

/-- The occupation functional $\Xi_t$ is `ℱ`-adapted when $X$ is `ℱ`-adapted and pathwise
continuous with $\beta > 0$. -/
theorem stronglyAdapted_occupationFunctional {β : ℝ} (hβ : 0 < β) {X : ℝ≥0 → Ω → ℝ}
    (hX_adap : StronglyAdapted ℱ X) (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) :
    StronglyAdapted ℱ (occupationFunctional β X) := by
  have hcont : Continuous (fun x : ℝ ↦ |x| ^ (2 * β)) :=
    (Real.continuous_rpow_const (by positivity)).comp continuous_abs
  have hpred : IsStronglyPredictable ℱ (fun s ω ↦ |X s ω| ^ (2 * β)) :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun t ↦ hcont.comp_stronglyMeasurable (hX_adap t))
      (fun ω ↦ hcont.comp (hX_cont ω))
  exact (isStronglyPredictable_integral_Ioc hpred).stronglyAdapted

end OccupationFunctional

/-! ### Foster–Lyapunov function and generator drift inequality (7.3) -/

section LyapunovHelpers

/-- Smooth Foster–Lyapunov function $V(x) := 1 + (\beta + 1) F_2(x)$ built from the $C^3$
smoothed primitive `smoothedPrimitive β 2` from Lemma 5.1. -/
private noncomputable def lyapunovV (β x : ℝ) : ℝ :=
  1 + (β + 1) * smoothedPrimitive β 2 x

/-- Generator $L V(x) = -\alpha\,\mathrm{sgn}(x)|x|^\beta V'(x) + \frac{1}{2} V''(x)$ of the
weak mean-reverting diffusion (2.2). -/
private noncomputable def lyapunovGen (α β x : ℝ) : ℝ :=
  weakMeanRevDrift α β x * deriv (lyapunovV β) x + (1 / 2) * deriv (deriv (lyapunovV β)) x

private lemma one_le_lyapunovV {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (x : ℝ) :
    1 ≤ lyapunovV β x := by
  have hnonneg : 0 ≤ smoothedPrimitive β 2 x :=
    smoothedPrimitive_nonneg hβ0 hβ1 zero_lt_two x
  have hβpos : 0 ≤ β + 1 := by linarith
  unfold lyapunovV
  linarith [mul_nonneg hβpos hnonneg]

private lemma contDiff_lyapunovV (β : ℝ) : ContDiff ℝ 2 (lyapunovV β) :=
  contDiff_const.add
    (contDiff_const.mul ((contDiff_smoothedPrimitive zero_lt_two).of_le (by norm_num)))

private lemma deriv_lyapunovV (β : ℝ) :
    deriv (lyapunovV β) = fun x ↦ (β + 1) * smoothedPower β 2 x := by
  ext x
  have hd : HasDerivAt (lyapunovV β) ((β + 1) * smoothedPower β 2 x) x :=
    ((hasDerivAt_smoothedPrimitive zero_lt_two x).const_mul (β + 1)).const_add 1
  exact hd.deriv

private lemma deriv2_lyapunovV (β : ℝ) :
    deriv (deriv (lyapunovV β)) = fun x ↦ (β + 1) * smoothedPowerDeriv β 2 x := by
  rw [deriv_lyapunovV]
  ext x
  exact ((hasDerivAt_smoothedPower zero_lt_two x).const_mul (β + 1)).deriv

private lemma continuous_lyapunovGen {α β : ℝ} (hβ0 : 0 < β) :
    Continuous (lyapunovGen α β) := by
  unfold lyapunovGen
  rw [deriv2_lyapunovV, deriv_lyapunovV]
  exact ((continuous_weakMeanRevDrift α hβ0).mul
      (continuous_const.mul (contDiff_smoothedPower zero_lt_two).continuous)).add
    (continuous_const.mul
      (continuous_const.mul (contDiff_smoothedPowerDeriv (β := β) zero_lt_two).continuous))

private lemma lyapunovGen_le_of_ge_two {α β x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hx : 2 ≤ |x|) :
    lyapunovGen α β x ≤ -α * (β + 1) * |x| ^ (2 * β) + (1 / 2) * β * (β + 1) := by
  unfold lyapunovGen
  rw [deriv2_lyapunovV, deriv_lyapunovV]
  dsimp only
  rw [weakMeanRevDrift_def, smoothedPower_of_ge zero_lt_two hx,
    smoothedPowerDeriv_of_ge zero_lt_two hx]
  have hterm1 : -α * signedPower β x * ((β + 1) * signedPower β x) =
      -α * (β + 1) * |x| ^ (2 * β) := by
    calc
      -α * signedPower β x * ((β + 1) * signedPower β x)
          = -α * (β + 1) * (signedPower β x ^ 2) := by ring
      _ = -α * (β + 1) * |x| ^ (2 * β) := by rw [sq_signedPower hβ0 x]
  have hrpow1 : |x| ^ (β - 1) ≤ (2 : ℝ) ^ (β - 1) :=
    Real.rpow_le_rpow_of_nonpos zero_lt_two hx (by linarith)
  have hrpow2 : (2 : ℝ) ^ (β - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  have hterm2 : (1 / 2 : ℝ) * ((β + 1) * (β * |x| ^ (β - 1))) ≤ (1 / 2) * β * (β + 1) := by
    have hmul : (1 / 2 : ℝ) * (β + 1) * β * |x| ^ (β - 1) ≤
        (1 / 2 : ℝ) * (β + 1) * β * 1 :=
      mul_le_mul_of_nonneg_left (hrpow1.trans hrpow2) (by positivity)
    linarith
  linarith

private lemma deriv_lyapunovV_sq_of_ge_two {β x : ℝ} (hβ0 : 0 < β) (hx : 2 ≤ |x|) :
    (deriv (lyapunovV β) x) ^ 2 = (β + 1) ^ 2 * |x| ^ (2 * β) := by
  rw [deriv_lyapunovV]
  dsimp only
  rw [smoothedPower_of_ge zero_lt_two hx]
  calc
    ((β + 1) * signedPower β x) ^ 2 = (β + 1) ^ 2 * (signedPower β x ^ 2) := by ring
    _ = (β + 1) ^ 2 * |x| ^ (2 * β) := by rw [sq_signedPower hβ0 x]

private lemma exists_lyapunov_drift_bounds {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ c₁ c₂ c₃ c₄ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧
      ∀ x : ℝ,
        lyapunovGen α β x ≤ -c₁ * |x| ^ (2 * β) + c₂ ∧
        (deriv (lyapunovV β) x) ^ 2 ≤ c₃ * |x| ^ (2 * β) + c₄ := by
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_lyapunovGen (α := α) hβ0).continuousOn
  have hd_cont : Continuous (deriv (lyapunovV β)) := by
    rw [deriv_lyapunovV]
    exact continuous_const.mul (contDiff_smoothedPower zero_lt_two).continuous
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hd_cont.continuousOn
  refine ⟨α * (β + 1),
    max ((1 / 2) * β * (β + 1)) (|M₁| + α * (β + 1) * (2 : ℝ) ^ (2 * β)),
    (β + 1) ^ 2, M₂ ^ 2 + 1,
    by positivity,
    lt_max_of_lt_left (by positivity),
    by positivity,
    by positivity,
    fun x ↦ ?_⟩
  rcases le_total 2 |x| with hge | hle
  · refine ⟨?_, ?_⟩
    · have h1 := lyapunovGen_le_of_ge_two (α := α) hβ0 hβ1 hge
      have h2 : (1 / 2 : ℝ) * β * (β + 1) ≤
          max ((1 / 2) * β * (β + 1)) (|M₁| + α * (β + 1) * (2 : ℝ) ^ (2 * β)) :=
        le_max_left _ _
      linarith
    · rw [deriv_lyapunovV_sq_of_ge_two hβ0 hge]
      linarith [sq_nonneg M₂]
  · have hx_mem : x ∈ Icc (-2 : ℝ) 2 := abs_le.mp hle
    refine ⟨?_, ?_⟩
    · have hgen_le : lyapunovGen α β x ≤ |M₁| :=
        (le_abs_self _).trans ((hM₁ x hx_mem).trans (le_abs_self M₁))
      have hrpow_le : |x| ^ (2 * β) ≤ (2 : ℝ) ^ (2 * β) :=
        Real.rpow_le_rpow (abs_nonneg x) hle (by positivity)
      have hmul_le : α * (β + 1) * |x| ^ (2 * β) ≤ α * (β + 1) * (2 : ℝ) ^ (2 * β) :=
        mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      have hmax : |M₁| + α * (β + 1) * (2 : ℝ) ^ (2 * β) ≤
          max ((1 / 2) * β * (β + 1)) (|M₁| + α * (β + 1) * (2 : ℝ) ^ (2 * β)) :=
        le_max_right _ _
      linarith
    · have hd_abs : |deriv (lyapunovV β) x| ≤ M₂ := hM₂ x hx_mem
      have hd_sq : (deriv (lyapunovV β) x) ^ 2 ≤ M₂ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hd_abs 2
      have hnonneg : 0 ≤ (β + 1) ^ 2 * |x| ^ (2 * β) := by positivity
      linarith

private lemma exists_lyapunov_exp_constants {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ δ₀ c₀ C₀ : ℝ, 0 < δ₀ ∧ 0 < c₀ ∧ 0 < C₀ ∧
      ∃ lam : ℝ, 0 < lam ∧ C₀ = Real.exp (lam * lyapunovV β 0) ∧
        ∀ x : ℝ,
          δ₀ * |x| ^ (2 * β) - c₀ + lam * lyapunovGen α β x +
            (lam ^ 2 / 2) * (deriv (lyapunovV β) x) ^ 2 ≤ 0 := by
  obtain ⟨c₁, c₂, c₃, c₄, hc₁, hc₂, hc₃, hc₄, hbnds⟩ :=
    exists_lyapunov_drift_bounds hα hβ0 hβ1
  let lam : ℝ := c₁ / c₃
  let δ₀ : ℝ := lam * c₁ - lam ^ 2 * c₃ / 2
  let c₀ : ℝ := lam * c₂ + lam ^ 2 * c₄ / 2
  let C₀ : ℝ := Real.exp (lam * lyapunovV β 0)
  have hlam : 0 < lam := div_pos hc₁ hc₃
  have hδ₀_eq : δ₀ = c₁ ^ 2 / (2 * c₃) := by
    dsimp [δ₀, lam]
    field_simp
    ring
  have hδ₀ : 0 < δ₀ := by
    rw [hδ₀_eq]
    positivity
  have hc₀ : 0 < c₀ := by
    dsimp [c₀]
    positivity
  refine ⟨δ₀, c₀, C₀, hδ₀, hc₀, Real.exp_pos _, lam, hlam, rfl, fun x ↦ ?_⟩
  obtain ⟨hgen, hdv⟩ := hbnds x
  have h1 : lam * lyapunovGen α β x ≤ lam * (-c₁ * |x| ^ (2 * β) + c₂) :=
    mul_le_mul_of_nonneg_left hgen hlam.le
  have h2 : (lam ^ 2 / 2) * (deriv (lyapunovV β) x) ^ 2 ≤
      (lam ^ 2 / 2) * (c₃ * |x| ^ (2 * β) + c₄) :=
    mul_le_mul_of_nonneg_left hdv (by positivity)
  have halg : δ₀ * |x| ^ (2 * β) - c₀ + lam * (-c₁ * |x| ^ (2 * β) + c₂) +
      (lam ^ 2 / 2) * (c₃ * |x| ^ (2 * β) + c₄) = 0 := by
    dsimp [δ₀, c₀]
    ring
  linarith

end LyapunovHelpers

/-! ### Main results of Section 7 (`\label{lem:7.1}`, equations (7.1)–(7.3)) -/

section MainResults

/-- **Lemma 7.1 (Exponential moment of the occupation functional)** (`\label{lem:7.1}`, equation
(7.1) and first inequality of (7.2)): for $0 < \alpha$ and $0 < \beta < 1$, there exist constants
$\delta_0, c_0, C_0 > 0$ depending only on $\alpha$ and $\beta$ such that for every strong solution
$X$ of (2.2) driven by a continuous filtered Brownian motion and every $t \ge 0$,
$\exp(\delta_0 \Xi_t) \in L^1(\mathbb{P})$ and
$\mathbb{E}[\exp(\delta_0 \Xi_t)] \le C_0 e^{c_0 t}$. -/
theorem lem_7_1_exponential_moment {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ δ₀ c₀ C₀ : ℝ, 0 < δ₀ ∧ 0 < c₀ ∧ 0 < C₀ ∧
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
        {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
        IsFilteredPreBrownianReal ℱ B P →
        (∀ ω, Continuous (fun t ↦ B t ω)) →
        ∀ t : ℝ≥0,
          Integrable (fun ω ↦
            Real.exp (δ₀ * occupationFunctional β (weakMeanRevFactor α β B) t ω)) P ∧
          ∫ ω, Real.exp (δ₀ * occupationFunctional β (weakMeanRevFactor α β B) t ω) ∂P ≤
            C₀ * Real.exp (c₀ * (t : ℝ)) := by
  obtain ⟨δ₀, c₀, C₀, hδ₀, hc₀, hC₀, lam, hlam, hC₀_eq, hD_nonpos⟩ :=
    exists_lyapunov_exp_constants hα hβ0 hβ1
  refine ⟨δ₀, c₀, C₀, hδ₀, hc₀, hC₀, ?_⟩
  intro Ω mΩ ℱ B P hB hcB t
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let X := weakMeanRevFactor α β B
  have hX_adap : StronglyAdapted ℱ X := stronglyAdapted_weakMeanRevFactor hB hcB hα hβ0 hβ1
  have hX_cont : ∀ ω, Continuous (fun s ↦ X s ω) := continuous_weakMeanRevFactor hα hβ0 hβ1 hcB
  have hX_ito := isItoProcess_weakMeanRevFactor hB hcB hα hβ0 hβ1
  have hV_ito := hX_ito.comp_contDiff (contDiff_lyapunovV β)
  let V'_X : ℝ≥0 → Ω → ℝ := fun s ω ↦ deriv (lyapunovV β) (X s ω)
  have hV'_eq : (fun s ω ↦ deriv (lyapunovV β) (X s ω) * (1 : ℝ≥0 → Ω → ℝ) s ω) = V'_X := by
    ext s ω; simp [V'_X]
  have hV'_loc : LocallyBrownianIntegrable ℱ P V'_X := by
    rw [← hV'_eq]
    exact hV_ito.locallyBrownianIntegrable_diff
  let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ lam * V'_X s ω
  have hH_loc : LocallyBrownianIntegrable ℱ P H := hV'_loc.const_mul lam
  let D : ℝ → ℝ := fun x ↦
    δ₀ * |x| ^ (2 * β) - c₀ + lam * lyapunovGen α β x +
      (lam ^ 2 / 2) * (deriv (lyapunovV β) x) ^ 2
  have hae_bound : ∀ᵐ ω ∂P,
      Real.exp (δ₀ * occupationFunctional β X t ω) ≤
        (C₀ * Real.exp (c₀ * (t : ℝ))) * hB.stochasticExp H t ω := by
    filter_upwards [hV_ito.eq_indist,
      hB.localItoIntegral_const_mul_indist (.of_forall hcB) lam hV'_loc] with ω hV_eq hH_eq
    have hV_t : lyapunovV β (X t ω) =
        lyapunovV β (X 0 ω) +
          (∫ s in Ioc 0 t,
            (deriv (lyapunovV β) (X s ω) * weakMeanRevDrift α β (X s ω) +
              (1 / 2) * deriv (deriv (lyapunovV β)) (X s ω) *
                ((1 : ℝ≥0 → Ω → ℝ) s ω) ^ 2) ∂nnvolume) +
          hB.localItoIntegral
            (fun s ω' ↦ deriv (lyapunovV β) (X s ω') * (1 : ℝ≥0 → Ω → ℝ) s ω') t ω :=
      hV_eq t
    have hX0 : X 0 ω = 0 := weakMeanRevFactor_zero hα hβ0 hβ1 hcB ω
    have hdrift_eq : (∫ s in Ioc 0 t,
          (deriv (lyapunovV β) (X s ω) * weakMeanRevDrift α β (X s ω) +
            (1 / 2) * deriv (deriv (lyapunovV β)) (X s ω) *
              ((1 : ℝ≥0 → Ω → ℝ) s ω) ^ 2) ∂nnvolume) =
        ∫ s in Ioc 0 t, lyapunovGen α β (X s ω) ∂nnvolume := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      simp [lyapunovGen, mul_comm]
    rw [hX0, hdrift_eq, hV'_eq] at hV_t
    have hint_rpow : IntegrableOn (fun s ↦ |X s ω| ^ (2 * β)) (Ioc 0 t) nnvolume :=
      (((Real.continuous_rpow_const (by positivity)).comp
        (continuous_abs.comp (hX_cont ω))).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self)
    have hint_const : IntegrableOn (fun _ : ℝ≥0 ↦ c₀) (Ioc 0 t) nnvolume :=
      integrableOn_const (hs := by simp [nnvolume_Ioc])
    have hint_gen : IntegrableOn (fun s ↦ lyapunovGen α β (X s ω)) (Ioc 0 t) nnvolume :=
      ((continuous_lyapunovGen (α := α) hβ0).comp
        (hX_cont ω)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint_dv2 : IntegrableOn (fun s ↦ (deriv (lyapunovV β) (X s ω)) ^ 2)
        (Ioc 0 t) nnvolume := by
      have hd_cont : Continuous (deriv (lyapunovV β)) := by
        rw [deriv_lyapunovV]
        exact continuous_const.mul (contDiff_smoothedPower zero_lt_two).continuous
      exact ((hd_cont.comp (hX_cont ω)).pow 2).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hint_c₀_val : (∫ _ in Ioc 0 t, c₀ ∂nnvolume) = c₀ * (t : ℝ) := by
      simp [Measure.real_def, nnvolume_Ioc, mul_comm]
    have hD_int : (∫ s in Ioc 0 t, D (X s ω) ∂nnvolume) =
        δ₀ * occupationFunctional β X t ω - c₀ * (t : ℝ) +
          lam * (∫ s in Ioc 0 t, lyapunovGen α β (X s ω) ∂nnvolume) +
          (lam ^ 2 / 2) *
            (∫ s in Ioc 0 t, (deriv (lyapunovV β) (X s ω)) ^ 2 ∂nnvolume) := by
      have h1 : (∫ s in Ioc 0 t,
            (δ₀ * |X s ω| ^ (2 * β) - c₀ + lam * lyapunovGen α β (X s ω) +
              (lam ^ 2 / 2) * (deriv (lyapunovV β) (X s ω)) ^ 2) ∂nnvolume) =
          (∫ s in Ioc 0 t,
            (δ₀ * |X s ω| ^ (2 * β) - c₀ + lam * lyapunovGen α β (X s ω)) ∂nnvolume) +
          (∫ s in Ioc 0 t,
            (lam ^ 2 / 2) * (deriv (lyapunovV β) (X s ω)) ^ 2 ∂nnvolume) :=
        integral_add
          (((hint_rpow.const_mul δ₀).sub hint_const).add (hint_gen.const_mul lam))
          (hint_dv2.const_mul (lam ^ 2 / 2))
      have h2 : (∫ s in Ioc 0 t,
            (δ₀ * |X s ω| ^ (2 * β) - c₀ + lam * lyapunovGen α β (X s ω)) ∂nnvolume) =
          (∫ s in Ioc 0 t, (δ₀ * |X s ω| ^ (2 * β) - c₀) ∂nnvolume) +
          (∫ s in Ioc 0 t, lam * lyapunovGen α β (X s ω) ∂nnvolume) :=
        integral_add ((hint_rpow.const_mul δ₀).sub hint_const) (hint_gen.const_mul lam)
      have h3 : (∫ s in Ioc 0 t, (δ₀ * |X s ω| ^ (2 * β) - c₀) ∂nnvolume) =
          (∫ s in Ioc 0 t, δ₀ * |X s ω| ^ (2 * β) ∂nnvolume) -
          (∫ _ in Ioc 0 t, c₀ ∂nnvolume) :=
        integral_sub (hint_rpow.const_mul δ₀) hint_const
      dsimp only [D, occupationFunctional]
      rw [h1, h2, h3, integral_const_mul, integral_const_mul, integral_const_mul, hint_c₀_val]
    have hQ_val : itoQuadVar H t ω =
        lam ^ 2 * ∫ s in Ioc 0 t, (deriv (lyapunovV β) (X s ω)) ^ 2 ∂nnvolume := by
      simp only [itoQuadVar_apply, H, V'_X, mul_pow, integral_const_mul]
    have hD_le : ∫ s in Ioc 0 t, D (X s ω) ∂nnvolume ≤ 0 :=
      integral_nonpos fun s ↦ hD_nonpos (X s ω)
    have hV_ge : 0 ≤ lam * lyapunovV β (X t ω) :=
      mul_nonneg hlam.le ((zero_le_one (α := ℝ)).trans (one_le_lyapunovV hβ0 hβ1 (X t ω)))
    have hexp_arg : δ₀ * occupationFunctional β X t ω - c₀ * (t : ℝ) ≤
        lam * lyapunovV β 0 + (hB.localItoIntegral H t ω - (1 / 2) * itoQuadVar H t ω) := by
      have hH_t : hB.localItoIntegral H t ω = lam * hB.localItoIntegral V'_X t ω := hH_eq t
      have hlamV : lam * lyapunovV β (X t ω) =
          lam * lyapunovV β 0 +
            lam * (∫ s in Ioc 0 t, lyapunovGen α β (X s ω) ∂nnvolume) +
            lam * hB.localItoIntegral V'_X t ω := by
        rw [hV_t]
        ring
      linarith [hD_int, hD_le, hV_ge, hlamV, hH_t, hQ_val]
    have hexp_le : Real.exp (δ₀ * occupationFunctional β X t ω - c₀ * (t : ℝ)) ≤
        C₀ * hB.stochasticExp H t ω := by
      rw [hC₀_eq, hB.stochasticExp_apply, ← Real.exp_add]
      exact Real.exp_le_exp.mpr hexp_arg
    have hmul := mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos (c₀ * (t : ℝ))).le
    have hcombine : Real.exp (δ₀ * occupationFunctional β X t ω - c₀ * (t : ℝ)) *
        Real.exp (c₀ * (t : ℝ)) = Real.exp (δ₀ * occupationFunctional β X t ω) := by
      rw [← Real.exp_add]
      ring_nf
    rw [hcombine] at hmul
    calc
      Real.exp (δ₀ * occupationFunctional β X t ω)
          ≤ C₀ * hB.stochasticExp H t ω * Real.exp (c₀ * (t : ℝ)) := hmul
      _ = (C₀ * Real.exp (c₀ * (t : ℝ))) * hB.stochasticExp H t ω := by ring
  have hZ_int : Integrable (hB.stochasticExp H t) P :=
    (hB.supermartingale_stochasticExp (.of_forall hcB) hH_loc).integrable t
  have hRHS_int : Integrable (fun ω ↦ (C₀ * Real.exp (c₀ * (t : ℝ))) * hB.stochasticExp H t ω) P :=
    hZ_int.const_mul _
  have hLHS_meas : AEStronglyMeasurable
      (fun ω ↦ Real.exp (δ₀ * occupationFunctional β X t ω)) P :=
    (Real.continuous_exp.comp_stronglyMeasurable
      (stronglyMeasurable_const.mul
        ((stronglyAdapted_occupationFunctional hβ0 hX_adap hX_cont t).mono
          (ℱ.le t)))).aestronglyMeasurable
  have hLHS_int : Integrable (fun ω ↦ Real.exp (δ₀ * occupationFunctional β X t ω)) P :=
    hRHS_int.mono' hLHS_meas (hae_bound.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact hω)
  refine ⟨hLHS_int, ?_⟩
  have hint_le : ∫ ω, Real.exp (δ₀ * occupationFunctional β X t ω) ∂P ≤
      ∫ ω, (C₀ * Real.exp (c₀ * (t : ℝ))) * hB.stochasticExp H t ω ∂P :=
    integral_mono_ae hLHS_int hRHS_int hae_bound
  rw [integral_const_mul] at hint_le
  have hZ_le : ∫ ω, hB.stochasticExp H t ω ∂P ≤ 1 :=
    hB.integral_stochasticExp_le_one (.of_forall hcB) hH_loc t
  calc
    ∫ ω, Real.exp (δ₀ * occupationFunctional β X t ω) ∂P
        ≤ (C₀ * Real.exp (c₀ * (t : ℝ))) * ∫ ω, hB.stochasticExp H t ω ∂P := hint_le
    _ ≤ (C₀ * Real.exp (c₀ * (t : ℝ))) * 1 :=
        mul_le_mul_of_nonneg_left hZ_le (by positivity)
    _ = C₀ * Real.exp (c₀ * (t : ℝ)) := mul_one _

/-- **Lemma 7.1 (Exponential tail bound for the occupation functional)** (`\label{lem:7.1}`,
equation (7.2)): with the same constants $\delta_0, c_0, C_0 > 0$ depending only on $\alpha$ and
$\beta$, for every $t \ge 0$ and $r \in \mathbb{R}$,
$\mathbb{P}(\Xi_t \ge r) \le C_0 \exp(c_0 t - \delta_0 r)$. -/
theorem lem_7_1_tail_bound {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ δ₀ c₀ C₀ : ℝ, 0 < δ₀ ∧ 0 < c₀ ∧ 0 < C₀ ∧
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
        {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
        IsFilteredPreBrownianReal ℱ B P →
        (∀ ω, Continuous (fun t ↦ B t ω)) →
        ∀ (t : ℝ≥0) (r : ℝ),
          Integrable (fun ω ↦
            Real.exp (δ₀ * occupationFunctional β (weakMeanRevFactor α β B) t ω)) P ∧
          ∫ ω, Real.exp (δ₀ * occupationFunctional β (weakMeanRevFactor α β B) t ω) ∂P ≤
            C₀ * Real.exp (c₀ * (t : ℝ)) ∧
          P.real {ω | r ≤ occupationFunctional β (weakMeanRevFactor α β B) t ω} ≤
            C₀ * Real.exp (c₀ * (t : ℝ) - δ₀ * r) := by
  obtain ⟨δ₀, c₀, C₀, hδ₀, hc₀, hC₀, hmain⟩ := lem_7_1_exponential_moment hα hβ0 hβ1
  refine ⟨δ₀, c₀, C₀, hδ₀, hc₀, hC₀, fun {Ω mΩ ℱ B P} hB hcB t r ↦ ?_⟩
  obtain ⟨hint, hexp_le⟩ := hmain hB hcB t
  refine ⟨hint, hexp_le, ?_⟩
  let X := weakMeanRevFactor α β B
  have hset_eq : {ω | r ≤ occupationFunctional β X t ω} =
      {ω | Real.exp (δ₀ * r) ≤ Real.exp (δ₀ * occupationFunctional β X t ω)} := by
    ext ω
    simp only [mem_ofPred_eq, Real.exp_le_exp, mul_le_mul_iff_right₀ hδ₀]
  have hmarkov : Real.exp (δ₀ * r) *
      P.real {ω | Real.exp (δ₀ * r) ≤ Real.exp (δ₀ * occupationFunctional β X t ω)} ≤
      ∫ ω, Real.exp (δ₀ * occupationFunctional β X t ω) ∂P :=
    mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ Real.exp_nonneg _) hint
      (Real.exp (δ₀ * r))
  rw [← hset_eq] at hmarkov
  have hle : Real.exp (δ₀ * r) * P.real {ω | r ≤ occupationFunctional β X t ω} ≤
      C₀ * Real.exp (c₀ * (t : ℝ)) := hmarkov.trans hexp_le
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-(δ₀ * r))).le
  have hcancel : Real.exp (-(δ₀ * r)) *
      (Real.exp (δ₀ * r) * P.real {ω | r ≤ occupationFunctional β X t ω}) =
      P.real {ω | r ≤ occupationFunctional β X t ω} := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hrhs : Real.exp (-(δ₀ * r)) * (C₀ * Real.exp (c₀ * (t : ℝ))) =
      C₀ * Real.exp (c₀ * (t : ℝ) - δ₀ * r) := by
    calc
      Real.exp (-(δ₀ * r)) * (C₀ * Real.exp (c₀ * (t : ℝ)))
          = C₀ * (Real.exp (c₀ * (t : ℝ)) * Real.exp (-(δ₀ * r))) := by ring
      _ = C₀ * Real.exp (c₀ * (t : ℝ) + -(δ₀ * r)) := by rw [← Real.exp_add]
      _ = C₀ * Real.exp (c₀ * (t : ℝ) - δ₀ * r) := by rw [sub_eq_add_neg]
  rwa [hcancel, hrhs] at hmul

end MainResults

end Papers.arxiv_2610_08631
