module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramón Guevara, Marco Zenari, Giorgio
   Nicoletti, Elisa Marini, Samir Suweis, Sandro Azaele, Marco Formentin, "Pulse
   desynchronization of neural populations by targeting the centroid of the limit cycle in phase
   space", arXiv:2603.12878 (v1), https://arxiv.org/abs/2603.12878v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12878.Model
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.ODE.Gronwall

/-!
# Driven FitzHugh–Nagumo Mean-Field ODE and Stability Estimates

This module establishes global existence, uniqueness, quadratic Lyapunov energy bounds,
Lipschitz dependence on the mean-field curve, and uniform Lipschitz dependence on initial
conditions and quenched input currents for the driven 2D FitzHugh–Nagumo ODE in the dissipative
cubic regime $\delta \le 0$ (`arXiv:2603.12878v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_12878.meanFieldDriftX`, `meanFieldDriftY`, `IsMeanFieldSolution`:
  the McKean–Vlasov mean-field drift and pathwise solution predicate on $[0, T]$.
* `Papers.arxiv_2603_12878.existsUnique_drivenMeanFieldODE`, `drivenSol`,
  `drivenMeanFieldODE_energy_bound`, `drivenSol_abs_le`,
  `drivenMeanFieldODE_lipschitz_in_mean_of_sol`, `drivenMeanFieldODE_lipschitz_in_mean`,
  `lipschitz_drivenMeanFieldODE_init`, `continuous_drivenMeanFieldODE_init`: global
  well-posedness and quantitative energy and stability estimates for the driven 2D ODE.

## Source correspondence

* `main_2026_03_05.tex` (`arXiv:2603.12878v1`), Section 3.2.2
  Eq. `\eqref{eq:FitzHugh-Nagumo_Mean_Field}` and Appendix A (`Propagation of chaos`, lines
  434–475).

## Formalization Notes

* In `arXiv:2603.12878v1`, Appendix A omits the dissipative cubic sign assumption $\delta \le 0$
  and writes $\exp(\xi T)$ instead of $\exp(\max(\xi, 0)\,T)$ in the integrating-factor bound
  when $\xi < 0$. Here $\delta \le 0$ is explicit and `drivenMeanFieldLipConst` uses
  $\exp(\max(\xi, 0)\,T)$ (see `Papers/arxiv_2603_12878/Errata.lean`).
-/

@[expose] public section

open Filter Finset MeasureTheory Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2603_12878

/-! ### McKean–Vlasov Mean-Field Drift and Solution Predicate -/

/-- Fast-variable drift of the McKean–Vlasov FitzHugh–Nagumo equation given mean field `m`,
quenched input current `I`, and state `(x, y)`. -/
noncomputable def meanFieldDriftX (P : FitzHughNagumoParams) (m I x y : ℝ) : ℝ :=
  P.ξ * x + P.δ * x ^ 3 + P.ν * y + P.ε * m + P.μ + P.σ * I

/-- Slow-variable recovery drift of the McKean–Vlasov FitzHugh–Nagumo equation at `(x, y)`. -/
def meanFieldDriftY (P : FitzHughNagumoParams) (x y : ℝ) : ℝ :=
  P.α * (x + P.β * y + P.γ)

/-- Unfolding equation for `meanFieldDriftX`. -/
theorem meanFieldDriftX_def (P : FitzHughNagumoParams) (m I x y : ℝ) :
    meanFieldDriftX P m I x y =
      P.ξ * x + P.δ * x ^ 3 + P.ν * y + P.ε * m + P.μ + P.σ * I := rfl

/-- Unfolding equation for `meanFieldDriftY`. -/
theorem meanFieldDriftY_def (P : FitzHughNagumoParams) (x y : ℝ) :
    meanFieldDriftY P x y = P.α * (x + P.β * y + P.γ) := rfl

/-- Classical pathwise solution predicate on `[0, T]` for the McKean–Vlasov mean-field
FitzHugh–Nagumo system driven by initial data `(x₀, y₀)` and quenched input current `I`. -/
def IsMeanFieldSolution (P : FitzHughNagumoParams) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (xhat yhat : ℝ → Ω → ℝ) (x₀ y₀ I : Ω → ℝ) (T : ℝ) : Prop :=
  (∀ ω, xhat 0 ω = x₀ ω ∧ yhat 0 ω = y₀ ω) ∧
  (∀ t ∈ Set.Icc 0 T, MeasureTheory.Integrable (xhat t) μ) ∧
  ContinuousOn (fun t ↦ ∫ ω', xhat t ω' ∂μ) (Set.Icc 0 T) ∧
  (∀ ω, ∀ t ∈ Set.Icc 0 T,
    HasDerivAt (fun s ↦ xhat s ω)
      (meanFieldDriftX P (∫ ω', xhat t ω' ∂μ) (I ω) (xhat t ω) (yhat t ω)) t ∧
    HasDerivAt (fun s ↦ yhat s ω) (meanFieldDriftY P (xhat t ω) (yhat t ω)) t)

/-- Unfolding characterization of `IsMeanFieldSolution`. -/
theorem isMeanFieldSolution_def (P : FitzHughNagumoParams) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (xhat yhat : ℝ → Ω → ℝ) (x₀ y₀ I : Ω → ℝ) (T : ℝ) :
    IsMeanFieldSolution P μ xhat yhat x₀ y₀ I T ↔
      (∀ ω, xhat 0 ω = x₀ ω ∧ yhat 0 ω = y₀ ω) ∧
      (∀ t ∈ Set.Icc 0 T, MeasureTheory.Integrable (xhat t) μ) ∧
      ContinuousOn (fun t ↦ ∫ ω', xhat t ω' ∂μ) (Set.Icc 0 T) ∧
      (∀ ω, ∀ t ∈ Set.Icc 0 T,
        HasDerivAt (fun s ↦ xhat s ω)
          (meanFieldDriftX P (∫ ω', xhat t ω' ∂μ) (I ω) (xhat t ω) (yhat t ω)) t ∧
        HasDerivAt (fun s ↦ yhat s ω) (meanFieldDriftY P (xhat t ω) (yhat t ω)) t) :=
  Iff.rfl

/-! ### Clamping and Global Picard–Lindelöf Infrastructure -/

/-- Radial coordinate clamp to `[-R, R]`. -/
def clampReal (R x : ℝ) : ℝ := max (-R) (min R x)

/-- Upper bound `|clampReal R x| ≤ R` for `0 ≤ R`. -/
theorem abs_clampReal_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clampReal R x| ≤ R :=
  abs_le.mpr ⟨le_max_left (-R) (min R x), max_le (by linarith) (min_le_left R x)⟩

/-- Contraction bound `|clampReal R x| ≤ |x|` for `0 ≤ R`. -/
theorem abs_clampReal_le_abs {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clampReal R x| ≤ |x| := by
  rcases le_total 0 x with hx | hx
  · have h1 : 0 ≤ clampReal R x := le_max_of_le_right (le_min hR hx)
    have h2 : clampReal R x ≤ x := max_le (by linarith) (min_le_right R x)
    rw [abs_of_nonneg h1, abs_of_nonneg hx]
    exact h2
  · have hmin : min R x = x := min_eq_right (hx.trans hR)
    have h1 : clampReal R x ≤ 0 := by rw [clampReal, hmin]; exact max_le (by linarith) hx
    have h2 : x ≤ clampReal R x := by rw [clampReal, hmin]; exact le_max_right (-R) x
    rw [abs_of_nonpos h1, abs_of_nonpos hx]
    linarith

/-- Sign preservation `0 ≤ x * (clampReal R x) ^ 3` for `0 ≤ R`. -/
theorem zero_le_mul_clampReal_cube {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    0 ≤ x * (clampReal R x) ^ 3 := by
  have hsq : 0 ≤ (clampReal R x) ^ 2 := sq_nonneg _
  have hprod : 0 ≤ x * clampReal R x := by
    rcases le_total 0 x with hx | hx
    · exact mul_nonneg hx (le_max_of_le_right (le_min hR hx))
    · have hmin : min R x = x := min_eq_right (hx.trans hR)
      have hc : clampReal R x ≤ 0 := by rw [clampReal, hmin]; exact max_le (by linarith) hx
      exact mul_nonneg_of_nonpos_of_nonpos hx hc
  calc 0 ≤ (x * clampReal R x) * (clampReal R x) ^ 2 := mul_nonneg hprod hsq
    _ = x * (clampReal R x) ^ 3 := by ring

/-- Global 1-Lipschitz bound `|clampReal R x - clampReal R y| ≤ |x - y|`. -/
theorem abs_clampReal_sub_le (R x y : ℝ) : |clampReal R x - clampReal R y| ≤ |x - y| := by
  have hmin : |min R x - min R y| ≤ |x - y| := by
    rcases le_total x y with hxy | hxy
    · rw [abs_of_nonpos (sub_nonpos.mpr (min_le_min_left R hxy)),
        abs_of_nonpos (sub_nonpos.mpr hxy)]
      rcases le_total R x with hRx | hRx
      · rw [min_eq_left hRx, min_eq_left (hRx.trans hxy)]
        linarith
      · rw [min_eq_right hRx]
        linarith [min_le_right R y]
    · rw [abs_of_nonneg (sub_nonneg.mpr (min_le_min_left R hxy)),
        abs_of_nonneg (sub_nonneg.mpr hxy)]
      rcases le_total R y with hRy | hRy
      · rw [min_eq_left hRy, min_eq_left (hRy.trans hxy)]
        linarith
      · rw [min_eq_right hRy]
        linarith [min_le_right R x]
  have hmax : |max (-R) (min R x) - max (-R) (min R y)| ≤ |min R x - min R y| := by
    rw [max_comm (-R) (min R x), max_comm (-R) (min R y)]
    exact abs_max_sub_max_le_abs (min R x) (min R y) (-R)
  exact hmax.trans hmin

/-- Identity `clampReal R x = x` on `[-R, R]`. -/
theorem clampReal_eq_self {R x : ℝ} (hx : |x| ≤ R) : clampReal R x = x := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  rw [clampReal, min_eq_right h2, max_eq_right h1]

/-- Local Lipschitz bound `|x ^ 3 - y ^ 3| ≤ 3 * R ^ 2 * |x - y|` on `[-R, R]`. -/
theorem abs_cube_sub_cube_le {R x y : ℝ} (hR : 0 ≤ R) (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |x ^ 3 - y ^ 3| ≤ 3 * R ^ 2 * |x - y| := by
  have hfac : x ^ 3 - y ^ 3 = (x - y) * (x ^ 2 + x * y + y ^ 2) := by ring
  have hquad : |x ^ 2 + x * y + y ^ 2| ≤ 3 * R ^ 2 := by
    calc |x ^ 2 + x * y + y ^ 2|
        ≤ |x ^ 2| + |x * y| + |y ^ 2| := (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
      _ = |x| ^ 2 + |x| * |y| + |y| ^ 2 := by simp only [abs_pow, abs_mul]
      _ ≤ R ^ 2 + R * R + R ^ 2 := by gcongr
      _ = 3 * R ^ 2 := by ring
  rw [hfac, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hquad (abs_nonneg _)

private theorem gronwallBound_le_mul_exp {δ K C x T : ℝ}
    (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hC : 0 ≤ C) (hx0 : 0 ≤ x) (hxT : x ≤ T) :
    gronwallBound δ K C x ≤ (δ + T * C) * Real.exp (K * T) := by
  have hexp_le : Real.exp (K * x) ≤ Real.exp (K * T) := Real.exp_le_exp.mpr (by gcongr)
  rcases eq_or_lt_of_le hK with rfl | hKpos
  · rw [gronwallBound_K0, zero_mul, Real.exp_zero, mul_one]
    have : x * C ≤ T * C := mul_le_mul_of_nonneg_right hxT hC
    linarith
  · rw [gronwallBound_of_K_ne_0 hKpos.ne']
    have hexp1 : Real.exp (K * x) - 1 ≤ K * x * Real.exp (K * x) := by
      have h1 := Real.add_one_le_exp (-(K * x))
      rw [Real.exp_neg] at h1
      have hpos : 0 < Real.exp (K * x) := Real.exp_pos _
      have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
      rw [inv_mul_cancel₀ hpos.ne'] at hmul
      linarith
    have h2 : C / K * (Real.exp (K * x) - 1) ≤ x * C * Real.exp (K * x) := by
      have hCK : 0 ≤ C / K := div_nonneg hC hKpos.le
      calc C / K * (Real.exp (K * x) - 1)
          ≤ C / K * (K * x * Real.exp (K * x)) := mul_le_mul_of_nonneg_left hexp1 hCK
        _ = x * C * Real.exp (K * x) := by field_simp
    calc δ * Real.exp (K * x) + C / K * (Real.exp (K * x) - 1)
        ≤ δ * Real.exp (K * x) + x * C * Real.exp (K * x) := add_le_add le_rfl h2
      _ = (δ + x * C) * Real.exp (K * x) := by ring
      _ ≤ (δ + T * C) * Real.exp (K * T) := by
          gcongr
          exact add_nonneg hδ (mul_nonneg (hx0.trans hxT) hC)

/-- Differential Gronwall inequality on `[0, T]` in exponential-multiplier form. -/
theorem gronwall_deriv_bound {E E' : ℝ → ℝ} {K C T : ℝ}
    (hE0 : 0 ≤ E 0) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivAt E (E' t) t)
    (hle : ∀ t ∈ Icc 0 T, E' t ≤ K * E t + C) :
    ∀ t ∈ Icc 0 T, E t ≤ (E 0 + T * C) * Real.exp (K * T) := by
  intro t ht
  have hcont : ContinuousOn E (Icc 0 T) :=
    fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt
  have hg := le_gronwallBound_of_liminf_deriv_right_le hcont
    (fun s hs r hr ↦ (hderiv s (Ico_subset_Icc_self hs)).hasDerivWithinAt.liminf_right_slope_le hr)
    le_rfl (fun s hs ↦ hle s (Ico_subset_Icc_self hs)) t ht
  rw [sub_zero] at hg
  exact hg.trans (gronwallBound_le_mul_exp hE0 hK hC ht.1 ht.2)

/-- Global existence and uniqueness on `[0, T]` for a locally Lipschitz ODE on a finite-dimensional
normed space via radial clamping and an a priori uniform bound on clamped solutions. -/
theorem existsUnique_ode_of_apriori_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    (clamp : ℝ → E → E) (F : ℝ → E → E) {T : ℝ} (hT : 0 < T) (z₀ : E)
    (hclamp_lip : ∀ R : ℝ, 0 ≤ R → LipschitzWith 1 (clamp R))
    (hclamp_norm : ∀ R : ℝ, 0 ≤ R → ∀ z, ‖clamp R z‖ ≤ R)
    (hclamp_self : ∀ R : ℝ, 0 ≤ R → ∀ z, ‖z‖ ≤ R → clamp R z = z)
    (hF_cont : Continuous (Function.uncurry F))
    (hF_lip : ∀ R : ℝ, 0 ≤ R →
      ∃ K : ℝ≥0, ∀ t ∈ Icc (-1) (T + 1), LipschitzOnWith K (F t) (closedBall 0 R))
    (hapriori : ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, 1 ≤ R → ∀ z : ℝ → E, z 0 = z₀ →
      (∀ t ∈ Icc (-1) (T + 1), HasDerivWithinAt z (F t (clamp R (z t))) (Icc (-1) (T + 1)) t) →
      ∀ t ∈ Icc 0 T, ‖z t‖ ≤ B) :
    ∃ z : ℝ → E,
      (z 0 = z₀ ∧ ContinuousOn z (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, HasDerivAt z (F t (z t)) t) ∧
      ∀ z' : ℝ → E, z' 0 = z₀ → (∀ t ∈ Icc 0 T, HasDerivAt z' (F t (z' t)) t) →
        EqOn z z' (Icc 0 T) := by
  obtain ⟨B, hB0, hB⟩ := hapriori
  set R : ℝ := max B 1
  have hR1 : 1 ≤ R := le_max_right B 1
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hBR : B ≤ R := le_max_left B 1
  obtain ⟨K, hK⟩ := hF_lip R hR0
  let F_R : ℝ → E → E := fun t z ↦ F t (clamp R z)
  have hS_compact : IsCompact (Icc (-1 : ℝ) (T + 1) ×ˢ closedBall (0 : E) R) :=
    isCompact_Icc.prod (isCompact_closedBall 0 R)
  obtain ⟨C, hC⟩ := hS_compact.exists_bound_of_continuousOn hF_cont.continuousOn
  set L : ℝ≥0 := Real.toNNReal (max C 0)
  set a : ℝ≥0 := L * ⟨max ((T + 1) - 0) (0 - (-1)), by positivity⟩
  have h0_mem : (0 : ℝ) ∈ Icc (-1 : ℝ) (T + 1) := ⟨by linarith, by linarith⟩
  have hPL : IsPicardLindelof F_R ⟨0, h0_mem⟩ z₀ a 0 L K :=
    { lipschitzOnWith := fun t ht z₁ _ z₂ _ ↦ by
        have hz₁ : clamp R z₁ ∈ closedBall (0 : E) R :=
          mem_closedBall_zero_iff.mpr (hclamp_norm R hR0 z₁)
        have hz₂ : clamp R z₂ ∈ closedBall (0 : E) R :=
          mem_closedBall_zero_iff.mpr (hclamp_norm R hR0 z₂)
        calc edist (F t (clamp R z₁)) (F t (clamp R z₂))
            ≤ K * edist (clamp R z₁) (clamp R z₂) := hK t ht hz₁ hz₂
          _ ≤ K * (1 * edist z₁ z₂) := by gcongr; exact (hclamp_lip R hR0) z₁ z₂
          _ = K * edist z₁ z₂ := by rw [one_mul]
      continuousOn := fun z _ ↦
        (hF_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
      norm_le := fun t ht z _ ↦ by
        have hmem : (t, clamp R z) ∈ Icc (-1 : ℝ) (T + 1) ×ˢ closedBall (0 : E) R :=
          ⟨ht, mem_closedBall_zero_iff.mpr (hclamp_norm R hR0 z)⟩
        exact (hC (t, clamp R z) hmem).trans ((le_max_left C 0).trans (Real.le_coe_toNNReal _))
      mul_max_le := by
        simp only [a, NNReal.coe_zero, sub_zero]
        exact le_rfl }
  obtain ⟨z, hz0, hz_deriv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hz_bound : ∀ t ∈ Icc 0 T, ‖z t‖ ≤ B := hB R hR1 z hz0 hz_deriv
  have hz_sol : ∀ t ∈ Icc 0 T, HasDerivAt z (F t (z t)) t := by
    intro t ht
    have hnhds : Icc (-1 : ℝ) (T + 1) ∈ 𝓝 t :=
      Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
    have hd := (hz_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivAt hnhds
    dsimp only [F_R] at hd
    have hclamp_eq : clamp R (z t) = z t := hclamp_self R hR0 (z t) ((hz_bound t ht).trans hBR)
    rwa [hclamp_eq] at hd
  have hz_cont : ContinuousOn z (Icc 0 T) :=
    fun t ht ↦ (hz_sol t ht).continuousAt.continuousWithinAt
  refine ⟨z, ⟨hz0, hz_cont, hz_sol⟩, fun z' hz'0 hz'_sol ↦ ?_⟩
  have hz'_cont : ContinuousOn z' (Icc 0 T) :=
    fun t ht ↦ (hz'_sol t ht).continuousAt.continuousWithinAt
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hz_cont
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hz'_cont
  set R_u : ℝ := max (max R₁ R₂) 0
  have hRu0 : 0 ≤ R_u := le_max_right _ 0
  obtain ⟨K_u, hK_u⟩ := hF_lip R_u hRu0
  refine ODE_solution_unique_of_mem_Icc_right
    (fun t ht ↦ hK_u t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    hz_cont (fun t ht ↦ (hz_sol t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht ↦ mem_closedBall_zero_iff.mpr
      ((hR₁ t (Ico_subset_Icc_self ht)).trans ((le_max_left R₁ R₂).trans (le_max_left _ 0))))
    hz'_cont (fun t ht ↦ (hz'_sol t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht ↦ mem_closedBall_zero_iff.mpr
      ((hR₂ t (Ico_subset_Icc_self ht)).trans ((le_max_right R₁ R₂).trans (le_max_left _ 0))))
    (hz0.trans hz'0.symm)

/-! ### Driven 2D FitzHugh–Nagumo Mean-Field ODE -/

private def clampPair (R : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (clampReal R z.1, clampReal R z.2)

private theorem lipschitzWith_clampPair (R : ℝ) : LipschitzWith 1 (clampPair R) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  simp only [NNReal.coe_one, one_mul, Prod.dist_eq, Real.dist_eq]
  exact max_le ((abs_clampReal_sub_le R z₁.1 z₂.1).trans (le_max_left _ _))
    ((abs_clampReal_sub_le R z₁.2 z₂.2).trans (le_max_right _ _))

private theorem norm_clampPair_le {R : ℝ} (hR : 0 ≤ R) (z : ℝ × ℝ) : ‖clampPair R z‖ ≤ R := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (abs_clampReal_le hR z.1) (abs_clampReal_le hR z.2)

private theorem clampPair_eq_self {R : ℝ} {z : ℝ × ℝ} (hz : ‖z‖ ≤ R) : clampPair R z = z := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hz
  ext
  · exact clampReal_eq_self ((le_max_left _ _).trans hz)
  · exact clampReal_eq_self ((le_max_right _ _).trans hz)

/-- Linear quadratic Lyapunov growth rate `K₁ ≥ 0` for FitzHugh–Nagumo oscillators. -/
def drivenLyapunovRate (P : FitzHughNagumoParams) : ℝ :=
  2 * |P.ξ| + |P.ν| + |P.α| + 2 * |P.α * P.β| + 1

/-- Nonnegativity of `drivenLyapunovRate P`. -/
theorem drivenLyapunovRate_nonneg (P : FitzHughNagumoParams) :
    0 ≤ drivenLyapunovRate P := by
  dsimp only [drivenLyapunovRate]
  positivity

/-- Pointwise quadratic Lyapunov inequality for a single FitzHugh–Nagumo oscillator pair. -/
theorem fhn_pair_lyapunov (P : FitzHughNagumoParams)
    (u uc v vc cubic_term ext γ_eff : ℝ)
    (huc : |uc| ≤ |u|) (hvc : |vc| ≤ |v|) (hcube : P.δ * (u * cubic_term) ≤ 0) :
    2 * u * (P.ξ * uc + P.δ * cubic_term + P.ν * vc + ext) +
      2 * v * (P.α * (uc + P.β * vc + γ_eff)) ≤
      drivenLyapunovRate P * (u ^ 2 + v ^ 2) + (ext ^ 2 + (P.α * γ_eff) ^ 2) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h1 : 2 * u * (P.ξ * uc) ≤ 2 * |P.ξ| * u ^ 2 := by
    calc 2 * u * (P.ξ * uc) ≤ |2 * u * (P.ξ * uc)| := le_abs_self _
      _ = 2 * |P.ξ| * (|u| * |uc|) := by simp only [abs_mul, abs_of_pos h2pos]; ring
      _ ≤ 2 * |P.ξ| * (|u| * |u|) := by gcongr
      _ = 2 * |P.ξ| * u ^ 2 := by rw [← sq, sq_abs]
  have h2 : 2 * u * (P.ν * vc) ≤ |P.ν| * (u ^ 2 + v ^ 2) := by
    have huv : 2 * |u| * |vc| ≤ u ^ 2 + v ^ 2 := by
      have := two_mul_le_add_sq |u| |vc|
      have hvc2 : |vc| ^ 2 ≤ |v| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hvc 2
      rw [sq_abs, sq_abs] at this hvc2
      linarith
    calc 2 * u * (P.ν * vc) ≤ |2 * u * (P.ν * vc)| := le_abs_self _
      _ = |P.ν| * (2 * |u| * |vc|) := by simp only [abs_mul, abs_of_pos h2pos]; ring
      _ ≤ |P.ν| * (u ^ 2 + v ^ 2) := mul_le_mul_of_nonneg_left huv (abs_nonneg _)
  have h3 : 2 * u * ext ≤ u ^ 2 + ext ^ 2 := by nlinarith [sq_nonneg (u - ext)]
  have h4 : 2 * v * (P.α * uc) ≤ |P.α| * (u ^ 2 + v ^ 2) := by
    have hvu : 2 * |v| * |uc| ≤ u ^ 2 + v ^ 2 := by
      have := two_mul_le_add_sq |v| |uc|
      have huc2 : |uc| ^ 2 ≤ |u| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) huc 2
      rw [sq_abs, sq_abs] at this huc2
      linarith
    calc 2 * v * (P.α * uc) ≤ |2 * v * (P.α * uc)| := le_abs_self _
      _ = |P.α| * (2 * |v| * |uc|) := by simp only [abs_mul, abs_of_pos h2pos]; ring
      _ ≤ |P.α| * (u ^ 2 + v ^ 2) := mul_le_mul_of_nonneg_left hvu (abs_nonneg _)
  have h5 : 2 * v * (P.α * (P.β * vc)) ≤ 2 * |P.α * P.β| * v ^ 2 := by
    calc 2 * v * (P.α * (P.β * vc)) ≤ |2 * v * (P.α * (P.β * vc))| := le_abs_self _
      _ = 2 * |P.α * P.β| * (|v| * |vc|) := by simp only [abs_mul, abs_of_pos h2pos]; ring
      _ ≤ 2 * |P.α * P.β| * (|v| * |v|) := by gcongr
      _ = 2 * |P.α * P.β| * v ^ 2 := by rw [← sq, sq_abs]
  have h6 : 2 * v * (P.α * γ_eff) ≤ v ^ 2 + (P.α * γ_eff) ^ 2 := by
    nlinarith [sq_nonneg (v - P.α * γ_eff)]
  have hsplit1 : 2 * u * (P.ξ * uc + P.δ * cubic_term + P.ν * vc + ext) =
      2 * u * (P.ξ * uc) + 2 * (P.δ * (u * cubic_term)) + 2 * u * (P.ν * vc) + 2 * u * ext := by
    ring
  have hsplit2 : 2 * v * (P.α * (uc + P.β * vc + γ_eff)) =
      2 * v * (P.α * uc) + 2 * v * (P.α * (P.β * vc)) + 2 * v * (P.α * γ_eff) := by ring
  have hvu_sq : 2 * |P.ξ| * u ^ 2 + 2 * |P.α * P.β| * v ^ 2 ≤
      (2 * |P.ξ| + 2 * |P.α * P.β|) * (u ^ 2 + v ^ 2) := by
    nlinarith [abs_nonneg P.ξ, abs_nonneg (P.α * P.β), sq_nonneg u, sq_nonneg v]
  dsimp only [drivenLyapunovRate]
  linarith

private theorem driven_lyapunov_pointwise (P : FitzHughNagumoParams) (hδ : P.δ ≤ 0)
    {R : ℝ} (hR : 0 ≤ R) (m_val η u v : ℝ) :
    2 * u * meanFieldDriftX P m_val η (clampReal R u) (clampReal R v) +
      2 * v * meanFieldDriftY P (clampReal R u) (clampReal R v) ≤
      drivenLyapunovRate P * (u ^ 2 + v ^ 2) +
        (3 * P.ε ^ 2 * m_val ^ 2 + 3 * P.σ ^ 2 * η ^ 2 + 3 * P.μ ^ 2 + (P.α * P.γ) ^ 2) := by
  rw [meanFieldDriftX_def, meanFieldDriftY_def]
  have hpair := fhn_pair_lyapunov P u (clampReal R u) v (clampReal R v) ((clampReal R u) ^ 3)
    (P.ε * m_val + P.μ + P.σ * η) P.γ (abs_clampReal_le_abs hR u) (abs_clampReal_le_abs hR v)
    (mul_nonpos_of_nonpos_of_nonneg hδ (zero_le_mul_clampReal_cube hR u))
  have hsq : (P.ε * m_val + P.μ + P.σ * η) ^ 2 ≤
      3 * P.ε ^ 2 * m_val ^ 2 + 3 * P.σ ^ 2 * η ^ 2 + 3 * P.μ ^ 2 := by
    nlinarith [sq_nonneg (P.ε * m_val - P.μ), sq_nonneg (P.μ - P.σ * η),
      sq_nonneg (P.ε * m_val - P.σ * η)]
  linarith

/-- Global existence and uniqueness on `[0, T]` for the 2D FitzHugh–Nagumo ODE driven by a
continuous mean-field trajectory `m` when `P.δ ≤ 0`. -/
theorem existsUnique_drivenMeanFieldODE (P : FitzHughNagumoParams) (hδ : P.δ ≤ 0)
    {T : ℝ} (hT : 0 < T) (m : C(Set.Icc (0 : ℝ) T, ℝ)) (u₀ v₀ η : ℝ) :
    ∃ z : ℝ → ℝ × ℝ,
      (z 0 = (u₀, v₀) ∧ ContinuousOn z (Set.Icc 0 T) ∧
        ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 T),
          HasDerivAt (fun s ↦ (z s).1) (meanFieldDriftX P (m ⟨t, ht⟩) η (z t).1 (z t).2) t ∧
          HasDerivAt (fun s ↦ (z s).2) (meanFieldDriftY P (z t).1 (z t).2) t) ∧
      ∀ z' : ℝ → ℝ × ℝ, z' 0 = (u₀, v₀) →
        (∀ (t : ℝ) (ht : t ∈ Set.Icc 0 T),
          HasDerivAt (fun s ↦ (z' s).1) (meanFieldDriftX P (m ⟨t, ht⟩) η (z' t).1 (z' t).2) t ∧
          HasDerivAt (fun s ↦ (z' s).2) (meanFieldDriftY P (z' t).1 (z' t).2) t) →
        Set.EqOn z z' (Set.Icc 0 T) := by
  let mExt : ℝ → ℝ := fun t ↦ m (Set.projIcc 0 T hT.le t)
  have hmExt_cont : Continuous mExt := m.continuous.comp continuous_projIcc
  let F : ℝ → ℝ × ℝ → ℝ × ℝ := fun t z ↦ (meanFieldDriftX P (mExt t) η z.1 z.2,
    meanFieldDriftY P z.1 z.2)
  have hF_cont : Continuous (Function.uncurry F) := by
    simp only [F, meanFieldDriftX_def, meanFieldDriftY_def]
    fun_prop
  have hF_lip : ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0, ∀ t ∈ Icc (-1) (T + 1),
      LipschitzOnWith K (F t) (closedBall 0 R) := by
    intro R hR
    refine ⟨Real.toNNReal (|P.ξ| + 3 * |P.δ| * R ^ 2 + |P.ν| + |P.α| + |P.α * P.β|),
      fun t _ z₁ hz₁ z₂ hz₂ ↦ ?_⟩
    rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hz₁ hz₂
    have hu₁ : |z₁.1| ≤ R := (le_max_left _ _).trans hz₁
    have hv₁ : |z₁.2| ≤ R := (le_max_right _ _).trans hz₁
    have hu₂ : |z₂.1| ≤ R := (le_max_left _ _).trans hz₂
    have hv₂ : |z₂.2| ≤ R := (le_max_right _ _).trans hz₂
    have hdu : |z₁.1 - z₂.1| ≤ dist z₁ z₂ := by
      rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
    have hdv : |z₁.2 - z₂.2| ≤ dist z₁ z₂ := by
      rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
    have hcub : |z₁.1 ^ 3 - z₂.1 ^ 3| ≤ 3 * R ^ 2 * dist z₁ z₂ :=
      (abs_cube_sub_cube_le hR hu₁ hu₂).trans (by gcongr)
    have hdx : |(F t z₁).1 - (F t z₂).1| ≤
        (|P.ξ| + 3 * |P.δ| * R ^ 2 + |P.ν| + |P.α| + |P.α * P.β|) * dist z₁ z₂ := by
      have heq : (F t z₁).1 - (F t z₂).1 =
          P.ξ * (z₁.1 - z₂.1) + P.δ * (z₁.1 ^ 3 - z₂.1 ^ 3) + P.ν * (z₁.2 - z₂.2) := by
        simp only [F, meanFieldDriftX_def]; ring
      rw [heq]
      calc |P.ξ * (z₁.1 - z₂.1) + P.δ * (z₁.1 ^ 3 - z₂.1 ^ 3) + P.ν * (z₁.2 - z₂.2)|
          ≤ |P.ξ * (z₁.1 - z₂.1)| + |P.δ * (z₁.1 ^ 3 - z₂.1 ^ 3)| + |P.ν * (z₁.2 - z₂.2)| :=
            (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
        _ = |P.ξ| * |z₁.1 - z₂.1| + |P.δ| * |z₁.1 ^ 3 - z₂.1 ^ 3| + |P.ν| * |z₁.2 - z₂.2| := by
            simp only [abs_mul]
        _ ≤ |P.ξ| * dist z₁ z₂ + |P.δ| * (3 * R ^ 2 * dist z₁ z₂) + |P.ν| * dist z₁ z₂ := by
            gcongr
        _ ≤ (|P.ξ| + 3 * |P.δ| * R ^ 2 + |P.ν| + |P.α| + |P.α * P.β|) * dist z₁ z₂ := by
            have hnn : 0 ≤ (|P.α| + |P.α * P.β|) * dist z₁ z₂ := by positivity
            linarith
    have hdy : |(F t z₁).2 - (F t z₂).2| ≤
        (|P.ξ| + 3 * |P.δ| * R ^ 2 + |P.ν| + |P.α| + |P.α * P.β|) * dist z₁ z₂ := by
      have heq : (F t z₁).2 - (F t z₂).2 =
          P.α * (z₁.1 - z₂.1) + (P.α * P.β) * (z₁.2 - z₂.2) := by
        simp only [F, meanFieldDriftY_def]; ring
      rw [heq]
      calc |P.α * (z₁.1 - z₂.1) + (P.α * P.β) * (z₁.2 - z₂.2)|
          ≤ |P.α * (z₁.1 - z₂.1)| + |(P.α * P.β) * (z₁.2 - z₂.2)| := abs_add_le _ _
        _ = |P.α| * |z₁.1 - z₂.1| + |P.α * P.β| * |z₁.2 - z₂.2| := by simp only [abs_mul]
        _ ≤ |P.α| * dist z₁ z₂ + |P.α * P.β| * dist z₁ z₂ := by gcongr
        _ ≤ (|P.ξ| + 3 * |P.δ| * R ^ 2 + |P.ν| + |P.α| + |P.α * P.β|) * dist z₁ z₂ := by
            have hnn : 0 ≤ (|P.ξ| + 3 * |P.δ| * R ^ 2 + |P.ν|) * dist z₁ z₂ := by positivity
            linarith
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact (max_le hdx hdy).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
  have hapriori : ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, 1 ≤ R → ∀ z : ℝ → ℝ × ℝ, z 0 = (u₀, v₀) →
      (∀ t ∈ Icc (-1) (T + 1), HasDerivWithinAt z (F t (clampPair R (z t))) (Icc (-1) (T + 1)) t) →
      ∀ t ∈ Icc 0 T, ‖z t‖ ≤ B := by
    let K₁ : ℝ := drivenLyapunovRate P
    let C₁ : ℝ := 3 * P.ε ^ 2 * ‖m‖ ^ 2 + 3 * P.σ ^ 2 * η ^ 2 + 3 * P.μ ^ 2 + (P.α * P.γ) ^ 2
    let B₀ : ℝ := (u₀ ^ 2 + v₀ ^ 2 + T * C₁) * Real.exp (K₁ * T)
    refine ⟨B₀ + 1, by positivity, fun R hR1 z hz0 hz_deriv t ht ↦ ?_⟩
    have hR0 : 0 ≤ R := zero_le_one.trans hR1
    let E : ℝ → ℝ := fun s ↦ (z s).1 ^ 2 + (z s).2 ^ 2
    let E' : ℝ → ℝ := fun s ↦
      2 * (z s).1 * (F s (clampPair R (z s))).1 + 2 * (z s).2 * (F s (clampPair R (z s))).2
    have hE_deriv : ∀ s ∈ Icc 0 T, HasDerivAt E (E' s) s := by
      intro s hs
      have hnhds : Icc (-1 : ℝ) (T + 1) ∈ 𝓝 s :=
        Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2])
      have hd := (hz_deriv s ⟨by linarith [hs.1], by linarith [hs.2]⟩).hasDerivAt hnhds
      have hd1 : HasDerivAt (fun r ↦ (z r).1) (F s (clampPair R (z s))).1 s :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd
      have hd2 : HasDerivAt (fun r ↦ (z r).2) (F s (clampPair R (z s))).2 s :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd
      convert (hd1.pow 2).add (hd2.pow 2) using 1
      ring
    have hE_le : ∀ s ∈ Icc 0 T, E' s ≤ K₁ * E s + C₁ := by
      intro s _
      have hm_le : mExt s ^ 2 ≤ ‖m‖ ^ 2 := by
        have hab : |mExt s| ≤ ‖m‖ := m.norm_coe_le_norm (Set.projIcc 0 T hT.le s)
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2
      have hpt := driven_lyapunov_pointwise P hδ hR0 (mExt s) η (z s).1 (z s).2
      dsimp only [K₁, E, drivenLyapunovRate] at hpt ⊢
      have hC_le : 3 * P.ε ^ 2 * mExt s ^ 2 + 3 * P.σ ^ 2 * η ^ 2 + 3 * P.μ ^ 2 + (P.α * P.γ) ^ 2 ≤
          C₁ := by
        dsimp only [C₁]
        gcongr
      exact hpt.trans (by linarith)
    have hE0 : E 0 = u₀ ^ 2 + v₀ ^ 2 := by simp [E, hz0]
    have hEt : E t ≤ B₀ := by
      have hg := gronwall_deriv_bound (by positivity : 0 ≤ E 0) (drivenLyapunovRate_nonneg P)
        (by positivity : 0 ≤ C₁) hE_deriv hE_le t ht
      rwa [hE0] at hg
    have hu_sq : (z t).1 ^ 2 ≤ B₀ := (le_add_of_nonneg_right (sq_nonneg _)).trans hEt
    have hv_sq : (z t).2 ^ 2 ≤ B₀ := (le_add_of_nonneg_left (sq_nonneg _)).trans hEt
    have hsq_le : ∀ x : ℝ, x ^ 2 ≤ B₀ → |x| ≤ B₀ + 1 := fun x hx ↦ by
      rcases le_total |x| 1 with hx1 | hx1
      · linarith [show 0 ≤ B₀ by positivity]
      · calc |x| = 1 * |x| := (one_mul _).symm
          _ ≤ |x| * |x| := mul_le_mul_of_nonneg_right hx1 (abs_nonneg _)
          _ = x ^ 2 := by rw [← sq, sq_abs]
          _ ≤ B₀ + 1 := by linarith
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (hsq_le _ hu_sq) (hsq_le _ hv_sq)
  obtain ⟨z, ⟨hz0, hz_cont, hz_sol⟩, hz_uniq⟩ := existsUnique_ode_of_apriori_bound clampPair F hT
    (u₀, v₀) (fun R _ ↦ lipschitzWith_clampPair R) (fun _ hR ↦ norm_clampPair_le hR)
    (fun _ _ _ h ↦ clampPair_eq_self h) hF_cont hF_lip hapriori
  refine ⟨z, ⟨hz0, hz_cont, fun t ht ↦ ?_⟩, fun z' hz'0 hz'_sol ↦ hz_uniq z' hz'0 fun t ht ↦ ?_⟩
  · have h := hz_sol t ht
    have hproj : Set.projIcc 0 T hT.le t = ⟨t, ht⟩ := Set.projIcc_of_mem hT.le ht
    simp only [F, mExt, hproj] at h
    exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h,
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h⟩
  · have hproj : Set.projIcc 0 T hT.le t = ⟨t, ht⟩ := Set.projIcc_of_mem hT.le ht
    have h := (hz'_sol t ht).1.prodMk (hz'_sol t ht).2
    dsimp only [F, mExt]
    rwa [hproj]

/-- Global unique solution operator `(u, v) : ℝ → ℝ × ℝ` on `[0, T]` for the driven 2D
FitzHugh–Nagumo ODE with parameter tuple `P`, time horizon `T`, mean trajectory `m`, initial state
`(u₀, v₀)`, and quenched input current `η`. -/
noncomputable def drivenSol (P : FitzHughNagumoParams) (T : ℝ)
    (m : C(Set.Icc (0 : ℝ) T, ℝ)) (u₀ v₀ η : ℝ) : ℝ → ℝ × ℝ :=
  if h : P.δ ≤ 0 ∧ 0 < T then
    Classical.choose (existsUnique_drivenMeanFieldODE P h.1 h.2 m u₀ v₀ η)
  else
    fun _ ↦ (u₀, v₀)

/-- Initial condition `drivenSol P T m u₀ v₀ η 0 = (u₀, v₀)` when `P.δ ≤ 0` and `0 < T`. -/
theorem drivenSol_zero (P : FitzHughNagumoParams) (hδ : P.δ ≤ 0) {T : ℝ} (hT : 0 < T)
    (m : C(Set.Icc (0 : ℝ) T, ℝ)) (u₀ v₀ η : ℝ) :
    drivenSol P T m u₀ v₀ η 0 = (u₀, v₀) := by
  rw [drivenSol, dite_eq_left ⟨hδ, hT⟩]
  exact (Classical.choose_spec (existsUnique_drivenMeanFieldODE P hδ hT m u₀ v₀ η)).1.1

/-- Continuity of `drivenSol P T m u₀ v₀ η` on `[0, T]` when `P.δ ≤ 0` and `0 < T`. -/
theorem drivenSol_continuousOn (P : FitzHughNagumoParams) (hδ : P.δ ≤ 0) {T : ℝ} (hT : 0 < T)
    (m : C(Set.Icc (0 : ℝ) T, ℝ)) (u₀ v₀ η : ℝ) :
    ContinuousOn (drivenSol P T m u₀ v₀ η) (Set.Icc 0 T) := by
  rw [drivenSol, dite_eq_left ⟨hδ, hT⟩]
  exact (Classical.choose_spec (existsUnique_drivenMeanFieldODE P hδ hT m u₀ v₀ η)).1.2.1

/-- Pointwise derivative property of `drivenSol P T m u₀ v₀ η` on `[0, T]` when `P.δ ≤ 0`. -/
theorem drivenSol_hasDerivAt (P : FitzHughNagumoParams) (hδ : P.δ ≤ 0) {T : ℝ} (hT : 0 < T)
    (m : C(Set.Icc (0 : ℝ) T, ℝ)) (u₀ v₀ η : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (fun s ↦ (drivenSol P T m u₀ v₀ η s).1)
      (meanFieldDriftX P (m ⟨t, ht⟩) η (drivenSol P T m u₀ v₀ η t).1
        (drivenSol P T m u₀ v₀ η t).2) t ∧
    HasDerivAt (fun s ↦ (drivenSol P T m u₀ v₀ η s).2)
      (meanFieldDriftY P (drivenSol P T m u₀ v₀ η t).1 (drivenSol P T m u₀ v₀ η t).2) t := by
  rw [drivenSol, dite_eq_left ⟨hδ, hT⟩]
  exact (Classical.choose_spec (existsUnique_drivenMeanFieldODE P hδ hT m u₀ v₀ η)).1.2.2 t ht

/-- Uniqueness characterization: any classical solution `z` on `[0, T]` with initial value
`(u₀, v₀)` agrees with `drivenSol P T m u₀ v₀ η` on `[0, T]` when `P.δ ≤ 0`. -/
theorem drivenSol_eq_of_hasDerivAt (P : FitzHughNagumoParams) (hδ : P.δ ≤ 0) {T : ℝ} (hT : 0 < T)
    (m : C(Set.Icc (0 : ℝ) T, ℝ)) (u₀ v₀ η : ℝ) {z : ℝ → ℝ × ℝ} (hz0 : z 0 = (u₀, v₀))
    (hz : ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 T),
      HasDerivAt (fun s ↦ (z s).1) (meanFieldDriftX P (m ⟨t, ht⟩) η (z t).1 (z t).2) t ∧
      HasDerivAt (fun s ↦ (z s).2) (meanFieldDriftY P (z t).1 (z t).2) t) :
    Set.EqOn z (drivenSol P T m u₀ v₀ η) (Set.Icc 0 T) := by
  rw [drivenSol, dite_eq_left ⟨hδ, hT⟩]
  exact ((Classical.choose_spec
    (existsUnique_drivenMeanFieldODE P hδ hT m u₀ v₀ η)).2 z hz0 hz).symm

/-- Explicit quadratic energy-bound constant `C_T ≥ 0` depending only on `P` and `T` for the
driven 2D FitzHugh–Nagumo ODE. -/
noncomputable def drivenEnergyConst (P : FitzHughNagumoParams) (T : ℝ) : ℝ :=
  let T₀ := max T 0
  let K₁ := 2 * |P.ξ| + |P.ν| + |P.α| + 2 * |P.α * P.β| + 1
  let S₁ := 3 * P.ε ^ 2
  let S₂ := 3 * P.σ ^ 2
  let M₁ := 3 * P.μ ^ 2 + (P.α * P.γ) ^ 2
  max 1 (max (T₀ * S₁) (max (T₀ * S₂) (T₀ * M₁))) * Real.exp (K₁ * T₀)

/-- Nonnegativity of `drivenEnergyConst P T`. -/
theorem drivenEnergyConst_nonneg (P : FitzHughNagumoParams) (T : ℝ) :
    0 ≤ drivenEnergyConst P T := by
  dsimp only [drivenEnergyConst]
  positivity

private theorem drivenMeanFieldODE_energy_integral_bound (P : FitzHughNagumoParams)
    (hδ : P.δ ≤ 0) {T : ℝ} (hT : 0 < T) (m : C(Set.Icc (0 : ℝ) T, ℝ)) (u₀ v₀ η : ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (drivenSol P T m u₀ v₀ η t).1 ^ 2 + (drivenSol P T m u₀ v₀ η t).2 ^ 2 ≤
      (u₀ ^ 2 + v₀ ^ 2 +
        3 * P.ε ^ 2 * (∫ s in (0 : ℝ)..t, m (Set.projIcc 0 T hT.le s) ^ 2) +
        T * (3 * P.σ ^ 2 * η ^ 2 + 3 * P.μ ^ 2 + (P.α * P.γ) ^ 2)) *
        Real.exp (drivenLyapunovRate P * T) := by
  let u : ℝ → ℝ := fun s ↦ (drivenSol P T m u₀ v₀ η s).1
  let v : ℝ → ℝ := fun s ↦ (drivenSol P T m u₀ v₀ η s).2
  let p : ℝ → Set.Icc (0 : ℝ) T := Set.projIcc 0 T hT.le
  let E : ℝ → ℝ := fun s ↦ u s ^ 2 + v s ^ 2
  let E' : ℝ → ℝ := fun s ↦
    2 * u s * meanFieldDriftX P (m (p s)) η (u s) (v s) +
    2 * v s * meanFieldDriftY P (u s) (v s)
  have hu_cont : ContinuousOn u (Icc 0 T) :=
    continuous_fst.comp_continuousOn (drivenSol_continuousOn P hδ hT m u₀ v₀ η)
  have hv_cont : ContinuousOn v (Icc 0 T) :=
    continuous_snd.comp_continuousOn (drivenSol_continuousOn P hδ hT m u₀ v₀ η)
  have hE_cont : ContinuousOn E (Icc 0 T) := (hu_cont.pow 2).add (hv_cont.pow 2)
  have hm_cont : Continuous (fun s ↦ m (p s)) := m.continuous.comp continuous_projIcc
  have hE'_cont : ContinuousOn E' (Icc 0 T) := by
    dsimp only [E', meanFieldDriftX_def, meanFieldDriftY_def]
    fun_prop
  have hE_deriv : ∀ s ∈ Icc 0 T, HasDerivAt E (E' s) s := by
    intro s hs
    have hd := drivenSol_hasDerivAt P hδ hT m u₀ v₀ η hs
    have hproj : p s = ⟨s, hs⟩ := Set.projIcc_of_mem hT.le hs
    dsimp only [E, E']
    rw [hproj]
    convert (hd.1.pow 2).add (hd.2.pow 2) using 1
    ring
  let I_m : ℝ := ∫ s in (0 : ℝ)..t, m (p s) ^ 2
  let C₀ : ℝ := 3 * P.σ ^ 2 * η ^ 2 + 3 * P.μ ^ 2 + (P.α * P.γ) ^ 2
  let A : ℝ := u₀ ^ 2 + v₀ ^ 2 + 3 * P.ε ^ 2 * I_m + T * C₀
  have hgr : ∀ τ ∈ Icc 0 t, E τ ≤ A + drivenLyapunovRate P * ∫ s in (0 : ℝ)..τ, E s := by
    intro τ hτ
    have hsub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc le_rfl (hτ.2.trans ht.2)
    have hint_E' : IntervalIntegrable E' volume 0 τ :=
      (hE'_cont.mono hsub).intervalIntegrable_of_Icc hτ.1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.1
      (hE_cont.mono hsub) (fun s hs ↦ hE_deriv s (hsub (Ioo_subset_Icc_self hs))) hint_E'
    have hE0 : E 0 = u₀ ^ 2 + v₀ ^ 2 := by
      simp [E, u, v, drivenSol_zero P hδ hT m u₀ v₀ η]
    let rhs : ℝ → ℝ := fun s ↦ drivenLyapunovRate P * E s + 3 * P.ε ^ 2 * m (p s) ^ 2 + C₀
    have hrhs_cont : ContinuousOn rhs (Icc 0 T) := by
      dsimp only [rhs]
      fun_prop
    have hint_rhs : IntervalIntegrable rhs volume 0 τ :=
      (hrhs_cont.mono hsub).intervalIntegrable_of_Icc hτ.1
    have hle_on : ∀ s ∈ Icc 0 τ, E' s ≤ rhs s := by
      intro s _
      let R : ℝ := |u s| + |v s|
      have hR : 0 ≤ R := by positivity
      have hpt := driven_lyapunov_pointwise P hδ hR (m (p s)) η (u s) (v s)
      rw [clampReal_eq_self (le_add_of_nonneg_right (abs_nonneg _)),
        clampReal_eq_self (le_add_of_nonneg_left (abs_nonneg _))] at hpt
      dsimp only [E', rhs, C₀]
      linarith
    have hint_mono : ∫ s in (0 : ℝ)..τ, E' s ≤ ∫ s in (0 : ℝ)..τ, rhs s :=
      intervalIntegral.integral_mono_on hτ.1 hint_E' hint_rhs hle_on
    have hint_E : IntervalIntegrable E volume 0 τ :=
      (hE_cont.mono hsub).intervalIntegrable_of_Icc hτ.1
    have hint_m : IntervalIntegrable (fun s ↦ m (p s) ^ 2) volume 0 τ :=
      (hm_cont.pow 2).intervalIntegrable 0 τ
    have hint_C0 : IntervalIntegrable (fun _ : ℝ ↦ C₀) volume 0 τ :=
      intervalIntegrable_const
    have hrhs_eq : ∫ s in (0 : ℝ)..τ, rhs s =
        drivenLyapunovRate P * (∫ s in (0 : ℝ)..τ, E s) +
        3 * P.ε ^ 2 * (∫ s in (0 : ℝ)..τ, m (p s) ^ 2) + τ * C₀ := by
      have ha := intervalIntegral.integral_add
        ((hint_E.const_mul (drivenLyapunovRate P)).add (hint_m.const_mul (3 * P.ε ^ 2))) hint_C0
      have hb := intervalIntegral.integral_add
        (hint_E.const_mul (drivenLyapunovRate P)) (hint_m.const_mul (3 * P.ε ^ 2))
      rw [intervalIntegral.integral_const_mul] at hb
      rw [intervalIntegral.integral_const_mul] at hb
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at ha
      dsimp only [rhs]
      linarith
    have hm_mono : ∫ s in (0 : ℝ)..τ, m (p s) ^ 2 ≤ I_m := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        ((hm_cont.pow 2).intervalIntegrable (μ := volume) 0 τ)
        ((hm_cont.pow 2).intervalIntegrable (μ := volume) τ t)
      have htail : 0 ≤ ∫ s in τ..t, m (p s) ^ 2 :=
        intervalIntegral.integral_nonneg hτ.2 fun _ _ ↦ sq_nonneg _
      dsimp only [Pi.pow_apply] at hadd
      dsimp only [I_m]
      linarith
    have hτC0 : τ * C₀ ≤ T * C₀ := mul_le_mul_of_nonneg_right (hτ.2.trans ht.2) (by positivity)
    have h3ε : 3 * P.ε ^ 2 * ∫ s in (0 : ℝ)..τ, m (p s) ^ 2 ≤ 3 * P.ε ^ 2 * I_m :=
      mul_le_mul_of_nonneg_left hm_mono (by positivity)
    dsimp only [A]
    rw [hE0] at hftc
    linarith
  have hbound := TauCeti.le_mul_exp_of_le_add_mul_integral
    (hE_cont.mono (Icc_subset_Icc le_rfl ht.2)) (drivenLyapunovRate_nonneg P) hgr t
    ⟨ht.1, le_rfl⟩
  rw [sub_zero] at hbound
  have hexp_le : Real.exp (drivenLyapunovRate P * t) ≤ Real.exp (drivenLyapunovRate P * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (drivenLyapunovRate_nonneg P))
  have hIm_nn : 0 ≤ I_m := intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _
  have hA_nn : 0 ≤ A := by dsimp only [A, C₀]; positivity
  dsimp only [A, C₀, I_m, p] at hbound hA_nn
  exact hbound.trans (mul_le_mul_of_nonneg_left hexp_le hA_nn)

/-- Explicit quadratic Lyapunov energy bound on `[0, T]` for the driven 2D FitzHugh–Nagumo ODE
when `P.δ ≤ 0`. -/
theorem drivenMeanFieldODE_energy_bound (P : FitzHughNagumoParams) (hδ : P.δ ≤ 0)
    {T : ℝ} (hT : 0 < T) (m : C(Set.Icc (0 : ℝ) T, ℝ)) (u₀ v₀ η : ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (drivenSol P T m u₀ v₀ η t).1 ^ 2 + (drivenSol P T m u₀ v₀ η t).2 ^ 2 ≤
      drivenEnergyConst P T * (u₀ ^ 2 + v₀ ^ 2 + ‖m‖ ^ 2 + η ^ 2 + 1) := by
  have hint := drivenMeanFieldODE_energy_integral_bound P hδ hT m u₀ v₀ η ht
  let p : ℝ → Set.Icc (0 : ℝ) T := Set.projIcc 0 T hT.le
  have hm_cont : Continuous (fun s ↦ m (p s)) := m.continuous.comp continuous_projIcc
  have hm_int : ∫ s in (0 : ℝ)..t, m (p s) ^ 2 ≤ T * ‖m‖ ^ 2 := by
    have hle : ∀ s ∈ Icc 0 t, m (p s) ^ 2 ≤ ‖m‖ ^ 2 := fun s _ ↦ by
      have hab : |m (p s)| ≤ ‖m‖ := m.norm_coe_le_norm (p s)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2
    have hmono := intervalIntegral.integral_mono_on ht.1
      ((hm_cont.pow 2).intervalIntegrable 0 t)
      (intervalIntegrable_const (μ := volume) : IntervalIntegrable (fun _ ↦ ‖m‖ ^ 2) volume 0 t)
      hle
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_right ht.2 (sq_nonneg _))
  have hT0 : max T 0 = T := max_eq_left hT.le
  let S₁ := 3 * P.ε ^ 2
  let S₂ := 3 * P.σ ^ 2
  let M₁ := 3 * P.μ ^ 2 + (P.α * P.γ) ^ 2
  let M := max 1 (max (T * S₁) (max (T * S₂) (T * M₁)))
  have h1 : 1 ≤ M := le_max_left _ _
  have h2 : T * S₁ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : T * S₂ ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have h4 : T * M₁ ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hpoly : u₀ ^ 2 + v₀ ^ 2 +
      3 * P.ε ^ 2 * (∫ s in (0 : ℝ)..t, m (Set.projIcc 0 T hT.le s) ^ 2) +
      T * (3 * P.σ ^ 2 * η ^ 2 + 3 * P.μ ^ 2 + (P.α * P.γ) ^ 2) ≤
      M * (u₀ ^ 2 + v₀ ^ 2 + ‖m‖ ^ 2 + η ^ 2 + 1) := by
    have hεm : 3 * P.ε ^ 2 * (∫ s in (0 : ℝ)..t, m (p s) ^ 2) ≤ (T * S₁) * ‖m‖ ^ 2 := by
      calc 3 * P.ε ^ 2 * (∫ s in (0 : ℝ)..t, m (p s) ^ 2)
          ≤ S₁ * (T * ‖m‖ ^ 2) := mul_le_mul_of_nonneg_left hm_int (by positivity)
        _ = (T * S₁) * ‖m‖ ^ 2 := by ring
    have hsplit : T * (3 * P.σ ^ 2 * η ^ 2 + 3 * P.μ ^ 2 + (P.α * P.γ) ^ 2) =
        (T * S₂) * η ^ 2 + T * M₁ := by
      dsimp only [S₂, M₁]; ring
    have hsum_le : u₀ ^ 2 + v₀ ^ 2 + (T * S₁) * ‖m‖ ^ 2 + ((T * S₂) * η ^ 2 + T * M₁) ≤
        M * u₀ ^ 2 + M * v₀ ^ 2 + M * ‖m‖ ^ 2 + M * η ^ 2 + M * 1 := by
      have ha : u₀ ^ 2 ≤ M * u₀ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) h1
      have hb : v₀ ^ 2 ≤ M * v₀ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) h1
      have hc : (T * S₁) * ‖m‖ ^ 2 ≤ M * ‖m‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      have hd : (T * S₂) * η ^ 2 ≤ M * η ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      have he : T * M₁ ≤ M * 1 := by simpa only [mul_one] using h4
      linarith
    dsimp only [p] at hεm
    linarith
  have hconst_eq : drivenEnergyConst P T = M * Real.exp (drivenLyapunovRate P * T) := by
    dsimp only [drivenEnergyConst, drivenLyapunovRate, M, S₁, S₂, M₁]
    rw [hT0]
  rw [hconst_eq]
  exact (hint.trans (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le)).trans_eq (by ring)

/-- Linear amplitude bound on `(drivenSol P T m u₀ v₀ η t).1` and `.2` on `[0, T]` when
`P.δ ≤ 0`. -/
theorem drivenSol_abs_le (P : FitzHughNagumoParams) (hδ : P.δ ≤ 0)
    {T : ℝ} (hT : 0 < T) (m : C(Set.Icc (0 : ℝ) T, ℝ)) (u₀ v₀ η : ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |(drivenSol P T m u₀ v₀ η t).1| ≤
        √(drivenEnergyConst P T) * (|u₀| + |v₀| + ‖m‖ + |η| + 1) ∧
      |(drivenSol P T m u₀ v₀ η t).2| ≤
        √(drivenEnergyConst P T) * (|u₀| + |v₀| + ‖m‖ + |η| + 1) := by
  have he := drivenMeanFieldODE_energy_bound P hδ hT m u₀ v₀ η ht
  set S : ℝ := |u₀| + |v₀| + ‖m‖ + |η| + 1
  have hS_nn : 0 ≤ S := by positivity
  have hpoly_sq : u₀ ^ 2 + v₀ ^ 2 + ‖m‖ ^ 2 + η ^ 2 + 1 ≤ S ^ 2 := by
    have hexp : S ^ 2 = u₀ ^ 2 + v₀ ^ 2 + ‖m‖ ^ 2 + η ^ 2 + 1 +
        2 * (|u₀| * |v₀| + |u₀| * ‖m‖ + |u₀| * |η| + |u₀| + |v₀| * ‖m‖ +
          |v₀| * |η| + |v₀| + ‖m‖ * |η| + ‖m‖ + |η|) := by
      dsimp only [S]
      rw [← sq_abs u₀, ← sq_abs v₀, ← sq_abs η]
      ring
    have hcross : 0 ≤ 2 * (|u₀| * |v₀| + |u₀| * ‖m‖ + |u₀| * |η| + |u₀| + |v₀| * ‖m‖ +
        |v₀| * |η| + |v₀| + ‖m‖ * |η| + ‖m‖ + |η|) := by positivity
    linarith
  have hC_nn : 0 ≤ drivenEnergyConst P T := drivenEnergyConst_nonneg P T
  have hbound : (drivenSol P T m u₀ v₀ η t).1 ^ 2 + (drivenSol P T m u₀ v₀ η t).2 ^ 2 ≤
      (√(drivenEnergyConst P T) * S) ^ 2 := by
    calc (drivenSol P T m u₀ v₀ η t).1 ^ 2 + (drivenSol P T m u₀ v₀ η t).2 ^ 2
        ≤ drivenEnergyConst P T * (u₀ ^ 2 + v₀ ^ 2 + ‖m‖ ^ 2 + η ^ 2 + 1) := he
      _ ≤ drivenEnergyConst P T * S ^ 2 := mul_le_mul_of_nonneg_left hpoly_sq hC_nn
      _ = (√(drivenEnergyConst P T) * S) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hC_nn]
  have hrhs_nn : 0 ≤ √(drivenEnergyConst P T) * S := mul_nonneg (Real.sqrt_nonneg _) hS_nn
  refine ⟨?_, ?_⟩
  · exact abs_le.mpr (abs_le_of_sq_le_sq'
      ((le_add_of_nonneg_right (sq_nonneg _)).trans hbound) hrhs_nn)
  · exact abs_le.mpr (abs_le_of_sq_le_sq'
      ((le_add_of_nonneg_left (sq_nonneg _)).trans hbound) hrhs_nn)

/-- Explicit Lipschitz constant `C_lip ≥ 0` depending only on `P` and `T` for the dependence of
the driven 2D FitzHugh–Nagumo trajectory on the continuous mean-field curve `m`. -/
noncomputable def drivenMeanFieldLipConst (P : FitzHughNagumoParams) (T : ℝ) : ℝ :=
  let T₀ := max T 0
  let E_ξ := Real.exp (max P.ξ 0 * T₀)
  let K_lip := max (E_ξ * |P.ν| + |P.α * P.β|) |P.α|
  E_ξ * |P.ε| * Real.exp (K_lip * T₀)

/-- Nonnegativity of `drivenMeanFieldLipConst P T`. -/
theorem drivenMeanFieldLipConst_nonneg (P : FitzHughNagumoParams) (T : ℝ) :
    0 ≤ drivenMeanFieldLipConst P T := by
  dsimp only [drivenMeanFieldLipConst]
  positivity

/-- Lipschitz dependence of any pair of classical solutions `(u₁, v₁)` and `(u₂, v₂)` of the
driven 2D FitzHugh–Nagumo ODE on their continuous mean-field drives `m₁, m₂` when `P.δ ≤ 0`. -/
theorem drivenMeanFieldODE_lipschitz_in_mean_of_sol (P : FitzHughNagumoParams) (hδ : P.δ ≤ 0)
    {T : ℝ} (hT : 0 < T) (m₁ m₂ : C(Set.Icc (0 : ℝ) T, ℝ)) (η : ℝ)
    {u₁ v₁ u₂ v₂ : ℝ → ℝ} (hu0 : u₁ 0 = u₂ 0) (hv0 : v₁ 0 = v₂ 0)
    (h1 : ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 T),
      HasDerivAt u₁ (meanFieldDriftX P (m₁ ⟨t, ht⟩) η (u₁ t) (v₁ t)) t ∧
      HasDerivAt v₁ (meanFieldDriftY P (u₁ t) (v₁ t)) t)
    (h2 : ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 T),
      HasDerivAt u₂ (meanFieldDriftX P (m₂ ⟨t, ht⟩) η (u₂ t) (v₂ t)) t ∧
      HasDerivAt v₂ (meanFieldDriftY P (u₂ t) (v₂ t)) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |u₁ t - u₂ t| + |v₁ t - v₂ t| ≤
      drivenMeanFieldLipConst P T *
        ∫ s in (0 : ℝ)..t, |m₁ (Set.projIcc 0 T hT.le s) - m₂ (Set.projIcc 0 T hT.le s)| := by
  let p : ℝ → Set.Icc (0 : ℝ) T := Set.projIcc 0 T hT.le
  have hu₁_cont : ContinuousOn u₁ (Icc 0 T) :=
    fun s hs ↦ (h1 s hs).1.continuousAt.continuousWithinAt
  have hv₁_cont : ContinuousOn v₁ (Icc 0 T) :=
    fun s hs ↦ (h1 s hs).2.continuousAt.continuousWithinAt
  have hu₂_cont : ContinuousOn u₂ (Icc 0 T) :=
    fun s hs ↦ (h2 s hs).1.continuousAt.continuousWithinAt
  have hv₂_cont : ContinuousOn v₂ (Icc 0 T) :=
    fun s hs ↦ (h2 s hs).2.continuousAt.continuousWithinAt
  let u₁e : ℝ → ℝ := fun s ↦ u₁ (p s)
  let v₁e : ℝ → ℝ := fun s ↦ v₁ (p s)
  let u₂e : ℝ → ℝ := fun s ↦ u₂ (p s)
  let v₂e : ℝ → ℝ := fun s ↦ v₂ (p s)
  have hu₁e_cont : Continuous u₁e :=
    (hu₁_cont.comp_continuous continuous_subtype_val fun x ↦ x.2).comp continuous_projIcc
  have hv₁e_cont : Continuous v₁e :=
    (hv₁_cont.comp_continuous continuous_subtype_val fun x ↦ x.2).comp continuous_projIcc
  have hu₂e_cont : Continuous u₂e :=
    (hu₂_cont.comp_continuous continuous_subtype_val fun x ↦ x.2).comp continuous_projIcc
  have hv₂e_cont : Continuous v₂e :=
    (hv₂_cont.comp_continuous continuous_subtype_val fun x ↦ x.2).comp continuous_projIcc
  have hm₁_cont : Continuous (fun s ↦ m₁ (p s)) := m₁.continuous.comp continuous_projIcc
  have hm₂_cont : Continuous (fun s ↦ m₂ (p s)) := m₂.continuous.comp continuous_projIcc
  let g : ℝ → ℝ := fun s ↦ P.ξ + P.δ * (u₁e s ^ 2 + u₁e s * u₂e s + u₂e s ^ 2)
  let f : ℝ → ℝ := fun s ↦ P.ν * (v₁e s - v₂e s) + P.ε * (m₁ (p s) - m₂ (p s))
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  let G : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, g r
  have hG_deriv : ∀ s : ℝ, HasDerivAt G (g s) s :=
    fun s ↦ (hg_cont.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun s ↦ (hG_deriv s).continuousAt
  let E_ξ : ℝ := Real.exp (max P.ξ 0 * T)
  have hE_ξ_nn : 0 ≤ E_ξ := (Real.exp_pos _).le
  have h_u_bound : ∀ τ ∈ Icc 0 t, |u₁ τ - u₂ τ| ≤ E_ξ * ∫ s in (0 : ℝ)..τ, |f s| := by
    intro τ hτ
    have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans ht.2⟩
    let h : ℝ → ℝ := fun s ↦ Real.exp (-G s) * (u₁ s - u₂ s)
    have hexp_cont : Continuous (fun s ↦ Real.exp (-G s)) := Real.continuous_exp.comp hG_cont.neg
    have hh_cont : ContinuousOn h (Icc 0 τ) :=
      hexp_cont.continuousOn.mul ((hu₁_cont.sub hu₂_cont).mono (Icc_subset_Icc le_rfl hτT.2))
    have hh_deriv : ∀ s ∈ Ico 0 τ, HasDerivAt h (Real.exp (-G s) * f s) s := by
      intro s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.le.trans hτT.2⟩
      have hproj : p s = ⟨s, hsT⟩ := Set.projIcc_of_mem hT.le hsT
      have hexp_d : HasDerivAt (fun r ↦ Real.exp (-G r)) (Real.exp (-G s) * (-g s)) s :=
        (hG_deriv s).neg.exp
      have hu_d : HasDerivAt (fun r ↦ u₁ r - u₂ r) (g s * (u₁ s - u₂ s) + f s) s := by
        convert (h1 s hsT).1.sub (h2 s hsT).1 using 1
        simp only [g, f, u₁e, v₁e, u₂e, v₂e, hproj, meanFieldDriftX_def]
        ring
      convert hexp_d.mul hu_d using 1
      ring
    have hint_f : IntervalIntegrable (fun s ↦ Real.exp (-G s) * f s) volume 0 τ :=
      (hexp_cont.mul hf_cont).intervalIntegrable 0 τ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.1 hh_cont
      (fun s hs ↦ hh_deriv s (Ioo_subset_Ico_self hs)) hint_f
    have hh0 : h 0 = 0 := by simp [h, hu0]
    rw [hh0, sub_zero] at hftc
    dsimp only [h] at hftc
    have hu_eq : u₁ τ - u₂ τ = ∫ s in (0 : ℝ)..τ, Real.exp (G τ - G s) * f s := by
      calc u₁ τ - u₂ τ = Real.exp (G τ) * (Real.exp (-G τ) * (u₁ τ - u₂ τ)) := by
            rw [← mul_assoc, Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]
        _ = Real.exp (G τ) * ∫ s in (0 : ℝ)..τ, Real.exp (-G s) * f s := by rw [← hftc]
        _ = ∫ s in (0 : ℝ)..τ, Real.exp (G τ) * (Real.exp (-G s) * f s) :=
            (intervalIntegral.integral_const_mul _ _).symm
        _ = ∫ s in (0 : ℝ)..τ, Real.exp (G τ - G s) * f s := by
            refine intervalIntegral.integral_congr fun s _ ↦ ?_
            rw [← mul_assoc, ← Real.exp_add, sub_eq_add_neg]
    have hexp_bound : ∀ s ∈ Icc 0 τ, Real.exp (G τ - G s) ≤ E_ξ := by
      intro s hs
      have hG_sub : G τ - G s = ∫ r in s..τ, g r := by
        dsimp only [G]
        rw [intervalIntegral.integral_interval_sub_left
          (hg_cont.intervalIntegrable 0 τ) (hg_cont.intervalIntegrable 0 s)]
      have hg_le : ∀ r ∈ Icc s τ, g r ≤ max P.ξ 0 := fun r _ ↦ by
        have hquad : 0 ≤ u₁e r ^ 2 + u₁e r * u₂e r + u₂e r ^ 2 := by
          nlinarith [sq_nonneg (u₁e r + u₂e r / 2), sq_nonneg (u₂e r)]
        have hδ_le : P.δ * (u₁e r ^ 2 + u₁e r * u₂e r + u₂e r ^ 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hδ hquad
        have hξ_le : P.ξ ≤ max P.ξ 0 := le_max_left _ _
        dsimp only [g]
        linarith
      have hint_g : ∫ r in s..τ, g r ≤ (τ - s) * max P.ξ 0 := by
        have hm := intervalIntegral.integral_mono_on hs.2 (hg_cont.intervalIntegrable s τ)
          (intervalIntegrable_const (μ := volume) :
            IntervalIntegrable (fun _ ↦ max P.ξ 0) volume s τ)
          hg_le
        simpa only [intervalIntegral.integral_const, smul_eq_mul] using hm
      have hτs_le : (τ - s) * max P.ξ 0 ≤ max P.ξ 0 * T := by
        have h1' : τ - s ≤ T := by linarith [hs.1, hτT.2]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left h1' (le_max_right _ _)
      rw [hG_sub]
      exact Real.exp_le_exp.mpr (hint_g.trans hτs_le)
    have hnorm := intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := fun s ↦ Real.exp (G τ - G s) * f s) hτ.1
    rw [← hu_eq, Real.norm_eq_abs] at hnorm
    have hmono : ∫ s in (0 : ℝ)..τ, ‖Real.exp (G τ - G s) * f s‖ ≤
        ∫ s in (0 : ℝ)..τ, E_ξ * |f s| := by
      have hexp_sub_cont : Continuous (fun s ↦ Real.exp (G τ - G s)) :=
        Real.continuous_exp.comp (continuous_const.sub hG_cont)
      refine intervalIntegral.integral_mono_on hτ.1
        ((hexp_sub_cont.mul hf_cont).norm.intervalIntegrable 0 τ)
        ((hf_cont.abs.const_mul E_ξ).intervalIntegrable 0 τ) fun s hs ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (hexp_bound s hs) (abs_nonneg _)
    rw [intervalIntegral.integral_const_mul] at hmono
    exact hnorm.trans hmono
  have h_v_bound : ∀ τ ∈ Icc 0 t, |v₁ τ - v₂ τ| ≤
      ∫ s in (0 : ℝ)..τ, (|P.α| * |u₁e s - u₂e s| + |P.α * P.β| * |v₁e s - v₂e s|) := by
    intro τ hτ
    have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans ht.2⟩
    let dv : ℝ → ℝ := fun s ↦ P.α * (u₁e s - u₂e s) + (P.α * P.β) * (v₁e s - v₂e s)
    have hdv_cont : Continuous dv := by dsimp only [dv]; fun_prop
    have hv_deriv : ∀ s ∈ Ioo 0 τ, HasDerivAt (fun r ↦ v₁ r - v₂ r) (dv s) s := by
      intro s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans hτT.2⟩
      have hproj : p s = ⟨s, hsT⟩ := Set.projIcc_of_mem hT.le hsT
      convert (h1 s hsT).2.sub (h2 s hsT).2 using 1
      simp only [dv, u₁e, v₁e, u₂e, v₂e, hproj, meanFieldDriftY_def]
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.1
      ((hv₁_cont.sub hv₂_cont).mono (Icc_subset_Icc le_rfl hτT.2)) hv_deriv
      (hdv_cont.intervalIntegrable 0 τ)
    have hv0' : v₁ 0 - v₂ 0 = 0 := sub_eq_zero.mpr hv0
    dsimp only [Pi.sub_apply] at hftc
    rw [hv0', sub_zero] at hftc
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := dv) hτ.1
    rw [hftc, Real.norm_eq_abs] at hnorm
    have h_v_int_cont : Continuous fun s ↦
        |P.α| * |u₁e s - u₂e s| + |P.α * P.β| * |v₁e s - v₂e s| := by fun_prop
    refine hnorm.trans (intervalIntegral.integral_mono_on hτ.1
      (hdv_cont.norm.intervalIntegrable 0 τ) (h_v_int_cont.intervalIntegrable 0 τ) fun s _ ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |P.α * (u₁e s - u₂e s) + (P.α * P.β) * (v₁e s - v₂e s)|
        ≤ |P.α * (u₁e s - u₂e s)| + |(P.α * P.β) * (v₁e s - v₂e s)| := abs_add_le _ _
      _ = |P.α| * |u₁e s - u₂e s| + |P.α * P.β| * |v₁e s - v₂e s| := by simp only [abs_mul]
  let W : ℝ → ℝ := fun s ↦ |u₁e s - u₂e s| + |v₁e s - v₂e s|
  have hW_cont : Continuous W := (hu₁e_cont.sub hu₂e_cont).abs.add (hv₁e_cont.sub hv₂e_cont).abs
  let K_lip : ℝ := max (E_ξ * |P.ν| + |P.α * P.β|) |P.α|
  have hK_nn : 0 ≤ K_lip := le_max_of_le_right (abs_nonneg _)
  let I_dm : ℝ := ∫ s in (0 : ℝ)..t, |m₁ (p s) - m₂ (p s)|
  have hIdm_nn : 0 ≤ I_dm := intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ abs_nonneg _
  let A : ℝ := E_ξ * |P.ε| * I_dm
  have hW_gr : ∀ τ ∈ Icc 0 t, W τ ≤ A + K_lip * ∫ s in (0 : ℝ)..τ, W s := by
    intro τ hτ
    have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans ht.2⟩
    have hproj : p τ = ⟨τ, hτT⟩ := Set.projIcc_of_mem hT.le hτT
    have hW_eq : W τ = |u₁ τ - u₂ τ| + |v₁ τ - v₂ τ| := by
      simp only [W, u₁e, v₁e, u₂e, v₂e, hproj]
    have hint_v : IntervalIntegrable (fun s ↦ |v₁e s - v₂e s|) volume 0 τ :=
      (hv₁e_cont.sub hv₂e_cont).abs.intervalIntegrable 0 τ
    have hint_u : IntervalIntegrable (fun s ↦ |u₁e s - u₂e s|) volume 0 τ :=
      (hu₁e_cont.sub hu₂e_cont).abs.intervalIntegrable 0 τ
    have hint_m : IntervalIntegrable (fun s ↦ |m₁ (p s) - m₂ (p s)|) volume 0 τ :=
      (hm₁_cont.sub hm₂_cont).abs.intervalIntegrable 0 τ
    have hu_int : ∫ s in (0 : ℝ)..τ, |f s| ≤
        ∫ s in (0 : ℝ)..τ, (|P.ν| * |v₁e s - v₂e s| + |P.ε| * |m₁ (p s) - m₂ (p s)|) := by
      have h_u_int_cont : Continuous fun s ↦
          |P.ν| * |v₁e s - v₂e s| + |P.ε| * |m₁ (p s) - m₂ (p s)| := by fun_prop
      refine intervalIntegral.integral_mono_on hτ.1 (hf_cont.abs.intervalIntegrable 0 τ)
        (h_u_int_cont.intervalIntegrable 0 τ) fun s _ ↦ ?_
      calc |P.ν * (v₁e s - v₂e s) + P.ε * (m₁ (p s) - m₂ (p s))|
          ≤ |P.ν * (v₁e s - v₂e s)| + |P.ε * (m₁ (p s) - m₂ (p s))| := abs_add_le _ _
        _ = |P.ν| * |v₁e s - v₂e s| + |P.ε| * |m₁ (p s) - m₂ (p s)| := by simp only [abs_mul]
    have hu_split : E_ξ * ∫ s in (0 : ℝ)..τ, |f s| ≤
        E_ξ * |P.ν| * (∫ s in (0 : ℝ)..τ, |v₁e s - v₂e s|) +
        E_ξ * |P.ε| * (∫ s in (0 : ℝ)..τ, |m₁ (p s) - m₂ (p s)|) := by
      have h1' := mul_le_mul_of_nonneg_left hu_int hE_ξ_nn
      rw [intervalIntegral.integral_add (hint_v.const_mul _) (hint_m.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1'
      linarith
    have hv_split : ∫ s in (0 : ℝ)..τ, (|P.α| * |u₁e s - u₂e s| + |P.α * P.β| * |v₁e s - v₂e s|) =
        |P.α| * (∫ s in (0 : ℝ)..τ, |u₁e s - u₂e s|) +
        |P.α * P.β| * (∫ s in (0 : ℝ)..τ, |v₁e s - v₂e s|) := by
      rw [intervalIntegral.integral_add (hint_u.const_mul _) (hint_v.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hm_mono : ∫ s in (0 : ℝ)..τ, |m₁ (p s) - m₂ (p s)| ≤ I_dm := by
      have hdm_cont : Continuous (fun s ↦ |m₁ (p s) - m₂ (p s)|) := (hm₁_cont.sub hm₂_cont).abs
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hdm_cont.intervalIntegrable (μ := volume) 0 τ)
        (hdm_cont.intervalIntegrable (μ := volume) τ t)
      have htail : 0 ≤ ∫ s in τ..t, |m₁ (p s) - m₂ (p s)| :=
        intervalIntegral.integral_nonneg hτ.2 fun _ _ ↦ abs_nonneg _
      dsimp only [I_dm]
      linarith
    have hW_split : K_lip * ∫ s in (0 : ℝ)..τ, W s =
        K_lip * (∫ s in (0 : ℝ)..τ, |u₁e s - u₂e s|) +
        K_lip * (∫ s in (0 : ℝ)..τ, |v₁e s - v₂e s|) := by
      rw [intervalIntegral.integral_add hint_u hint_v, mul_add]
    have hIu_nn : 0 ≤ ∫ s in (0 : ℝ)..τ, |u₁e s - u₂e s| :=
      intervalIntegral.integral_nonneg hτ.1 fun _ _ ↦ abs_nonneg _
    have hIv_nn : 0 ≤ ∫ s in (0 : ℝ)..τ, |v₁e s - v₂e s| :=
      intervalIntegral.integral_nonneg hτ.1 fun _ _ ↦ abs_nonneg _
    have hKu : |P.α| * (∫ s in (0 : ℝ)..τ, |u₁e s - u₂e s|) ≤
        K_lip * (∫ s in (0 : ℝ)..τ, |u₁e s - u₂e s|) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hIu_nn
    have hKv : E_ξ * |P.ν| * (∫ s in (0 : ℝ)..τ, |v₁e s - v₂e s|) +
        |P.α * P.β| * (∫ s in (0 : ℝ)..τ, |v₁e s - v₂e s|) ≤
        K_lip * (∫ s in (0 : ℝ)..τ, |v₁e s - v₂e s|) := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hIv_nn
    have hAm : E_ξ * |P.ε| * (∫ s in (0 : ℝ)..τ, |m₁ (p s) - m₂ (p s)|) ≤ A :=
      mul_le_mul_of_nonneg_left hm_mono (mul_nonneg hE_ξ_nn (abs_nonneg _))
    linarith [h_u_bound τ hτ, h_v_bound τ hτ]
  have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral hW_cont.continuousOn hK_nn hW_gr t
    ⟨ht.1, le_rfl⟩
  rw [sub_zero] at hgr
  have hproj_t : p t = ⟨t, ht⟩ := Set.projIcc_of_mem hT.le ht
  have hW_t : W t = |u₁ t - u₂ t| + |v₁ t - v₂ t| := by
    simp only [W, u₁e, v₁e, u₂e, v₂e, hproj_t]
  have hexp_t : Real.exp (K_lip * t) ≤ Real.exp (K_lip * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK_nn)
  have hA_nn : 0 ≤ A := mul_nonneg (mul_nonneg hE_ξ_nn (abs_nonneg _)) hIdm_nn
  have hT0 : max T 0 = T := max_eq_left hT.le
  have hconst_eq : drivenMeanFieldLipConst P T = E_ξ * |P.ε| * Real.exp (K_lip * T) := by
    simp only [drivenMeanFieldLipConst, hT0, E_ξ, K_lip]
  rw [hconst_eq]
  calc |u₁ t - u₂ t| + |v₁ t - v₂ t| = W t := hW_t.symm
    _ ≤ A * Real.exp (K_lip * t) := hgr
    _ ≤ A * Real.exp (K_lip * T) := mul_le_mul_of_nonneg_left hexp_t hA_nn
    _ = E_ξ * |P.ε| * Real.exp (K_lip * T) * I_dm := by dsimp only [A]; ring

/-- Lipschitz dependence of `drivenSol` on the continuous mean-field curve `m` on `[0, T]` when
`P.δ ≤ 0`. -/
theorem drivenMeanFieldODE_lipschitz_in_mean (P : FitzHughNagumoParams) (hδ : P.δ ≤ 0)
    {T : ℝ} (hT : 0 < T) (m₁ m₂ : C(Set.Icc (0 : ℝ) T, ℝ)) (u₀ v₀ η : ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |(drivenSol P T m₁ u₀ v₀ η t).1 - (drivenSol P T m₂ u₀ v₀ η t).1| +
      |(drivenSol P T m₁ u₀ v₀ η t).2 - (drivenSol P T m₂ u₀ v₀ η t).2| ≤
      drivenMeanFieldLipConst P T *
        ∫ s in (0 : ℝ)..t, |m₁ (Set.projIcc 0 T hT.le s) - m₂ (Set.projIcc 0 T hT.le s)| :=
  drivenMeanFieldODE_lipschitz_in_mean_of_sol P hδ hT m₁ m₂ η
    ((congrArg Prod.fst (drivenSol_zero P hδ hT m₁ u₀ v₀ η)).trans
      (congrArg Prod.fst (drivenSol_zero P hδ hT m₂ u₀ v₀ η)).symm)
    ((congrArg Prod.snd (drivenSol_zero P hδ hT m₁ u₀ v₀ η)).trans
      (congrArg Prod.snd (drivenSol_zero P hδ hT m₂ u₀ v₀ η)).symm)
    (fun _ hs ↦ drivenSol_hasDerivAt P hδ hT m₁ u₀ v₀ η hs)
    (fun _ hs ↦ drivenSol_hasDerivAt P hδ hT m₂ u₀ v₀ η hs) ht

/-- Global Lipschitz constant with respect to `(u₀, v₀, η)` uniformly over `t ∈ [0, T]` for
`drivenSol P T m`. -/
noncomputable def drivenInitLipConst (P : FitzHughNagumoParams) (T : ℝ) : ℝ≥0 :=
  Real.toNNReal √((2 + max T 0 * P.σ ^ 2) * Real.exp (drivenLyapunovRate P * max T 0))

/-- Uniform global Lipschitz dependence of `drivenSol P T m u₀ v₀ η t` on `(u₀, v₀, η)` across
all `t ∈ [0, T]` when `P.δ ≤ 0`. -/
theorem lipschitz_drivenMeanFieldODE_init (P : FitzHughNagumoParams) (hδ : P.δ ≤ 0)
    {T : ℝ} (hT : 0 < T) (m : C(Set.Icc (0 : ℝ) T, ℝ)) :
    ∀ t ∈ Set.Icc 0 T, LipschitzWith (drivenInitLipConst P T)
      (fun p : ℝ × ℝ × ℝ ↦ drivenSol P T m p.1 p.2.1 p.2.2 t) := by
  intro t ht
  let K₁ : ℝ := drivenLyapunovRate P
  let L_sq : ℝ := (2 + T * P.σ ^ 2) * Real.exp (K₁ * T)
  have hL_nn : 0 ≤ L_sq := by positivity
  have hT0 : max T 0 = T := max_eq_left hT.le
  have hK_eq : drivenInitLipConst P T = Real.toNNReal √L_sq := by
    simp only [drivenInitLipConst, hT0, L_sq, K₁]
  rw [hK_eq]
  refine LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_
  obtain ⟨u₁, v₁, η₁⟩ := p₁
  obtain ⟨u₂, v₂, η₂⟩ := p₂
  let du : ℝ → ℝ := fun s ↦ (drivenSol P T m u₁ v₁ η₁ s).1 - (drivenSol P T m u₂ v₂ η₂ s).1
  let dv : ℝ → ℝ := fun s ↦ (drivenSol P T m u₁ v₁ η₁ s).2 - (drivenSol P T m u₂ v₂ η₂ s).2
  let Δ : ℝ → ℝ := fun s ↦ du s ^ 2 + dv s ^ 2
  let Δ' : ℝ → ℝ := fun s ↦
    2 * du s * (P.ξ * du s + P.δ * ((drivenSol P T m u₁ v₁ η₁ s).1 ^ 3 -
      (drivenSol P T m u₂ v₂ η₂ s).1 ^ 3) + P.ν * dv s + P.σ * (η₁ - η₂)) +
    2 * dv s * (P.α * (du s + P.β * dv s))
  have hΔ_deriv : ∀ s ∈ Icc 0 T, HasDerivAt Δ (Δ' s) s := by
    intro s hs
    have hd1 := drivenSol_hasDerivAt P hδ hT m u₁ v₁ η₁ hs
    have hd2 := drivenSol_hasDerivAt P hδ hT m u₂ v₂ η₂ hs
    have hdu : HasDerivAt du
        (P.ξ * du s + P.δ * ((drivenSol P T m u₁ v₁ η₁ s).1 ^ 3 -
          (drivenSol P T m u₂ v₂ η₂ s).1 ^ 3) + P.ν * dv s + P.σ * (η₁ - η₂)) s := by
      convert hd1.1.sub hd2.1 using 1
      simp only [meanFieldDriftX_def, du, dv]
      ring
    have hdv : HasDerivAt dv (P.α * (du s + P.β * dv s)) s := by
      convert hd1.2.sub hd2.2 using 1
      simp only [meanFieldDriftY_def, du, dv]
      ring
    convert (hdu.pow 2).add (hdv.pow 2) using 1
    dsimp only [Δ']
    ring
  have hΔ_le : ∀ s ∈ Icc 0 T, Δ' s ≤ K₁ * Δ s + P.σ ^ 2 * (η₁ - η₂) ^ 2 := by
    intro s _
    set a := (drivenSol P T m u₁ v₁ η₁ s).1
    set b := (drivenSol P T m u₂ v₂ η₂ s).1
    have hquad : 0 ≤ (a - b) ^ 2 * (a ^ 2 + a * b + b ^ 2) :=
      mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg (a + b / 2), sq_nonneg b])
    have hcube : P.δ * (du s * (a ^ 3 - b ^ 3)) ≤ 0 := by
      have heq : du s * (a ^ 3 - b ^ 3) = (a - b) ^ 2 * (a ^ 2 + a * b + b ^ 2) := by
        dsimp only [du, a, b]; ring
      rw [heq]
      exact mul_nonpos_of_nonpos_of_nonneg hδ hquad
    have hpair := fhn_pair_lyapunov P (du s) (du s) (dv s) (dv s) (a ^ 3 - b ^ 3)
      (P.σ * (η₁ - η₂)) 0 le_rfl le_rfl hcube
    simp only [add_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hpair
    dsimp only [Δ', Δ, K₁, a, b]
    linarith
  have hΔ0 : Δ 0 = (u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2 := by
    simp [Δ, du, dv, drivenSol_zero P hδ hT m]
  have hΔt := gronwall_deriv_bound (by positivity : 0 ≤ Δ 0) (drivenLyapunovRate_nonneg P)
    (by positivity : 0 ≤ P.σ ^ 2 * (η₁ - η₂) ^ 2) hΔ_deriv hΔ_le t ht
  rw [hΔ0] at hΔt
  have hd_u : |u₁ - u₂| ≤ dist (u₁, v₁, η₁) (u₂, v₂, η₂) := by
    rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
  have hd_v : |v₁ - v₂| ≤ dist (u₁, v₁, η₁) (u₂, v₂, η₂) := by
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hd_η : |η₁ - η₂| ≤ dist (u₁, v₁, η₁) (u₂, v₂, η₂) := by
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq]
    exact (le_max_right _ _).trans (le_max_right _ _)
  set d := dist (u₁, v₁, η₁) (u₂, v₂, η₂)
  have hΔ_d : Δ t ≤ L_sq * d ^ 2 := by
    have hu2 : (u₁ - u₂) ^ 2 ≤ d ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd_u 2
    have hv2 : (v₁ - v₂) ^ 2 ≤ d ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd_v 2
    have hη2 : (η₁ - η₂) ^ 2 ≤ d ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd_η 2
    have hpoly : (u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2 + T * (P.σ ^ 2 * (η₁ - η₂) ^ 2) ≤
        (2 + T * P.σ ^ 2) * d ^ 2 := by
      have hTσ : T * (P.σ ^ 2 * (η₁ - η₂) ^ 2) ≤ T * (P.σ ^ 2 * d ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη2 (sq_nonneg _)) hT.le
      linarith
    calc Δ t ≤ ((u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2 + T * (P.σ ^ 2 * (η₁ - η₂) ^ 2)) *
          Real.exp (K₁ * T) := hΔt
      _ ≤ ((2 + T * P.σ ^ 2) * d ^ 2) * Real.exp (K₁ * T) :=
          mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ = L_sq * d ^ 2 := by dsimp only [L_sq]; ring
  have hdist_sq : dist (drivenSol P T m u₁ v₁ η₁ t) (drivenSol P T m u₂ v₂ η₂ t) ^ 2 ≤ Δ t := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    rcases max_cases |du t| |dv t| with ⟨hmax, _⟩ | ⟨hmax, _⟩
    · rw [hmax, sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [hmax, sq_abs]; exact le_add_of_nonneg_left (sq_nonneg _)
  have hdist_le : dist (drivenSol P T m u₁ v₁ η₁ t) (drivenSol P T m u₂ v₂ η₂ t) ≤ √L_sq * d := by
    rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, Real.sq_sqrt hL_nn]
    exact hdist_sq.trans hΔ_d
  exact hdist_le.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)

/-- Continuous dependence of `drivenSol P T m u₀ v₀ η t` on `(u₀, v₀, η) : ℝ × ℝ × ℝ` when
`P.δ ≤ 0`. -/
theorem continuous_drivenMeanFieldODE_init (P : FitzHughNagumoParams) (hδ : P.δ ≤ 0)
    {T : ℝ} (hT : 0 < T) (m : C(Set.Icc (0 : ℝ) T, ℝ)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ drivenSol P T m p.1 p.2.1 p.2.2 t) :=
  (lipschitz_drivenMeanFieldODE_init P hδ hT m t ht).continuous

end Papers.arxiv_2603_12878
