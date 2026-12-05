module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Liu, William Kyle Barker, "The
   traveling wave solutions of the 1D hyperbolic Keller-Segel equations", arXiv:2608.12226,
   https://arxiv.org/abs/2608.12226. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12226.Defs
public import Papers.arxiv_2608_12226.NonVacuumCurves
public import Papers.arxiv_2608_12226.NonVacuumWaves
public import Papers.arxiv_2608_12226.Stationary
public import Papers.arxiv_2608_12226.VacuumJumps
public import Papers.arxiv_2608_12226.VacuumLeftGoing
public import Papers.arxiv_2608_12226.VacuumRightGoing
public import Papers.arxiv_2608_12226.VacuumRightGoingJump
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.OrderClosed

/-!
# Errata Counterexamples

Machine-checked counterexamples on genuine traveling-wave solutions of the 1D hyperbolic
Keller–Segel system documenting the source discrepancies recorded in `README.md#formalization-notes`
for `arXiv:2608.12226`. All results are proved under standard Lean axioms.

## Main declarations

- `counterexample_eq_RH_3_and_thm_stn_sol_neg_A0`: direct distributional integration-by-parts
  counterexample to the sign-inverted jump inequality `eq:RH-3` / `prop:jump-entropy` (`main.tex`
  L246–L248, L268) on the genuine single-jump vacuum stationary profile `(vacuumStationarySigma 0,
  vacuumStationaryS 0 1)` ($A_0 = 1$, $S'(0) = 1 > 0$, $\sigma^- = 0 < 1 = \sigma^+$) and
  disproof of distributional entropy admissibility for `A₀ = -1` (Theorem 1.1(1), `main.tex`
  L119–L133) with an explicit smooth nonnegative test function.
- `counterexample_stationary_two_jump_vacuum`: genuine admissible two-jump stationary wave with
  vacuum left far field (`A₀ = 0`, jumps at $x_0 = 0$ and $x_1 = 1$), refuting the single-jump
  uniqueness claim in Section 3.1–3.2 (`main.tex` L614–L618) under `(2.4)`.
- `counterexample_stationary_two_jump_nonvacuum_typeI`,
  `counterexample_stationary_two_jump_nonvacuum_typeII`: genuine admissible two-jump stationary
  waves with non-vacuum left far field $\sigma_\infty \in (0, 1)$ (Type III $\to$ Type I $\to$
  Type II and Type III $\to$ Type II $\to$ Type I, jumping at $x_0 = 0$ and $x_1 = 1$), refuting
  the single-jump exclusions in Section 5.2 (`main.tex` L2200, L2280) under `(2.4)`.
- `counterexample_prop_rg_jump_tw_rarefaction`: refutation of the downward-jump right-going
  traveling wave of Proposition `prop:rg-jump-tw` (`main.tex` L1803–L1809) under `(2.4)`.
- `counterexample_prop_lg_jump_tw_rarefaction`: refutation of the upward-jump left-going
  traveling wave of Proposition `prop:lg-jump-tw` (`main.tex` L2013–L2020) under `(2.4)`.
- `counterexample_prop_tw_global_same_param_bound`,
  `counterexample_prop_tw_neg_global_same_param_bound`: impossibility of the literal global
  two-sided exponential inequalities in Propositions `prop:tw++`, `prop:tw+-`, `prop:tw-+`, and
  `prop:tw--` item 2 bullet 3 (`main.tex` L2646, L2734, L2784, L2833).
- `counterexample_prop_tw_pp_decoupled_global_exp_bound`,
  `counterexample_prop_tw_pp_actual_solution`: impossibility of any decoupled global two-sided
  exponential bound $a_1 e^{\lambda_1 \xi} \le R_c(\xi) \le a_2 e^{\lambda_2 \xi}$ on an actual
  Proposition `prop:tw++` traveling-wave solution.
- `counterexample_eq_013_tw_nv`: direct counterexample to the additive-rate differential
  inequality `013-tw-nv` (`main.tex` L2571) on an actual Proposition `prop:tw++` solution.
- `formula203`, `counterexample_prop_tw_mp_wrong_branch`,
  `counterexample_prop_tw_mp_concrete_point`: direct counterexample to `\eqref{203-tw-nv}` in
  Proposition `prop:tw-+` item 2 (`main.tex` L2779).
- `counterexample_cnt_tw_l_012`: direct counterexample to the intermediate exponential estimate
  `cnt-tw-l:012` (`main.tex` L1917) near $\xi = 0^+$ on every actual Proposition `prop:lg-cnt-tw`
  continuous left-going traveling wave.
-/

@[expose] public section

namespace Papers.arxiv_2608_12226

open Filter Set Topology

/-! ### Erratum 2: Global two-sided exponential bounds (`prop:tw++`/`+-`/`-+`/`--`, `013-tw-nv`) -/

private lemma exp_rate_le_of_eventually_atTop {A B r s : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h : ∀ᶠ ξ in atTop, A * Real.exp (r * ξ) ≤ B * Real.exp (s * ξ)) : r ≤ s := by
  by_contra hlt
  have hrs : 0 < r - s := sub_pos.mpr (not_le.mp hlt)
  obtain ⟨M, hM⟩ := eventually_atTop.mp h
  let ξ := max M ((max (Real.log (B / A)) 0 + 1) / (r - s))
  have hle : A * Real.exp (r * ξ) ≤ B * Real.exp (s * ξ) := hM ξ (le_max_left _ _)
  have hξ_ge : (max (Real.log (B / A)) 0 + 1) / (r - s) ≤ ξ := le_max_right _ _
  have hmul : Real.log (B / A) < (r - s) * ξ := by
    have h1 := (div_le_iff₀ hrs).mp hξ_ge
    linarith [le_max_left (Real.log (B / A)) 0]
  have hexp : B / A < Real.exp ((r - s) * ξ) := by
    have h1 := Real.exp_lt_exp.mpr hmul
    rwa [Real.exp_log (div_pos hB hA)] at h1
  have hgt : B * Real.exp (s * ξ) < A * Real.exp (r * ξ) := by
    have h1 : B < A * Real.exp ((r - s) * ξ) := by
      have := (div_lt_iff₀ hA).mp hexp; linarith
    have h2 : B * Real.exp (s * ξ) < A * Real.exp ((r - s) * ξ) * Real.exp (s * ξ) :=
      mul_lt_mul_of_pos_right h1 (Real.exp_pos (s * ξ))
    rwa [mul_assoc, ← Real.exp_add, show (r - s) * ξ + s * ξ = r * ξ by ring] at h2
  linarith

private lemma exp_rate_ge_of_eventually_atBot {A B r s : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h : ∀ᶠ ξ in atBot, A * Real.exp (r * ξ) ≤ B * Real.exp (s * ξ)) : s ≤ r := by
  have htop : ∀ᶠ t in atTop, A * Real.exp ((-r) * t) ≤ B * Real.exp ((-s) * t) := by
    obtain ⟨M, hM⟩ := eventually_atBot.mp h
    refine eventually_atTop.mpr ⟨-M, fun t ht ↦ ?_⟩
    simpa [mul_neg, neg_mul] using hM (-t) (by linarith)
  linarith [exp_rate_le_of_eventually_atTop hA hB htop]

/-- Erratum 2a (positive families `prop:tw++` L2646 and `prop:tw--` L2833): no function
$f : \mathbb{R} \to \mathbb{R}$ can satisfy $c_1 e^{c_1 \xi} < f(\xi) < c_2 e^{c_2 \xi}$ for all
$\xi \in \mathbb{R}$ with $c_1, c_2 > 0$. -/
theorem counterexample_prop_tw_global_same_param_bound (f : ℝ → ℝ) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : ∀ ξ, c₁ * Real.exp (c₁ * ξ) < f ξ ∧ f ξ < c₂ * Real.exp (c₂ * ξ)) : False := by
  have h0 := h 0
  simp only [mul_zero, Real.exp_zero, mul_one] at h0
  have hlt : c₁ < c₂ := h0.1.trans h0.2
  have hge : c₂ ≤ c₁ := exp_rate_ge_of_eventually_atBot hc₁ hc₂
    (Eventually.of_forall fun ξ ↦ (h ξ).1.le.trans (h ξ).2.le)
  linarith

/-- Erratum 2a (negative families `prop:tw+-` L2734 and `prop:tw-+` L2784): no function
$f : \mathbb{R} \to \mathbb{R}$ can satisfy $-c_1 e^{c_1 \xi} < f(\xi) < -c_2 e^{c_2 \xi}$ for
all $\xi \in \mathbb{R}$ with $c_1, c_2 > 0$. -/
theorem counterexample_prop_tw_neg_global_same_param_bound (f : ℝ → ℝ) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : ∀ ξ, -c₁ * Real.exp (c₁ * ξ) < f ξ ∧ f ξ < -c₂ * Real.exp (c₂ * ξ)) : False := by
  have h0 := h 0
  simp only [mul_zero, Real.exp_zero, mul_one] at h0
  have hlt : c₂ < c₁ := by linarith [h0.1, h0.2]
  have hge : c₁ ≤ c₂ := exp_rate_ge_of_eventually_atBot hc₂ hc₁
    (Eventually.of_forall fun ξ ↦ by linarith [(h ξ).1, (h ξ).2])
  linarith

/-- Erratum 2b (decoupled global exponential bound on any `prop:tw++` ODE solution): even when the
prefactors and exponents are decoupled, no global two-sided exponential bound
$a_1 e^{\lambda_1 \xi} \le R_c(\xi) \le a_2 e^{\lambda_2 \xi}$ ($\forall \xi \in \mathbb{R}$,
$a_1, a_2 > 0$) holds on any `++` traveling-wave solution, because its asymptotic slope
$T_c / R_c$ is strictly bounded below $1$ as $\xi \to -\infty$ while tending to $1$ as
$\xi \to +\infty$. -/
theorem counterexample_prop_tw_pp_decoupled_global_exp_bound {c σ_inf : ℝ} {R_c T_c : ℝ → ℝ}
    (hc : 0 < c) (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) (hpos : ∀ ξ, 0 < R_c ξ ∧ 0 < T_c ξ)
    (hR_deriv : ∀ ξ, HasDerivAt R_c (T_c ξ) ξ)
    (hT_deriv : ∀ ξ, HasDerivAt T_c (R_c ξ + σ_inf - sigmaBranchPos c σ_inf (T_c ξ)) ξ)
    (hR_bot : Tendsto R_c atBot (𝓝 0)) (hT_bot : Tendsto T_c atBot (𝓝 0))
    (hR_top : Tendsto R_c atTop atTop)
    {a₁ a₂ lam₁ lam₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (h : ∀ ξ, a₁ * Real.exp (lam₁ * ξ) ≤ R_c ξ ∧ R_c ξ ≤ a₂ * Real.exp (lam₂ * ξ)) : False := by
  have hlam_le : lam₁ ≤ lam₂ :=
    exp_rate_le_of_eventually_atTop ha₁ ha₂ (Eventually.of_forall fun ξ ↦ (h ξ).1.trans (h ξ).2)
  have hlam_ge : lam₂ ≤ lam₁ :=
    exp_rate_ge_of_eventually_atBot ha₁ ha₂ (Eventually.of_forall fun ξ ↦ (h ξ).1.trans (h ξ).2)
  have hlam_eq : lam₁ = lam₂ := le_antisymm hlam_le hlam_ge
  obtain ⟨μ, hμ_lt, hbot, htop⟩ :=
    tw_pos_pos_asymptotic_slope_gap hc hσ_inf hpos hR_deriv hT_deriv hR_bot hT_bot hR_top
  obtain ⟨ξ₀, hξ₀⟩ := eventually_atBot.mp hbot
  let g₁ : ℝ → ℝ := fun ξ ↦ R_c ξ * Real.exp (-μ * ξ)
  have hg₁_deriv : ∀ ξ, HasDerivAt g₁ ((T_c ξ - μ * R_c ξ) * Real.exp (-μ * ξ)) ξ := fun ξ ↦ by
    have h1 := (hR_deriv ξ).mul ((Real.hasDerivAt_exp (-μ * ξ)).comp ξ
      ((hasDerivAt_id ξ).const_mul (-μ)))
    exact h1.congr_deriv (by dsimp only [Function.comp_def]; ring)
  have hg₁_anti : AntitoneOn g₁ (Iic ξ₀) :=
    antitoneOn_of_deriv_nonpos (convex_Iic ξ₀)
      (continuous_iff_continuousAt.mpr fun ξ ↦ (hg₁_deriv ξ).continuousAt).continuousOn
      (fun ξ _ ↦ (hg₁_deriv ξ).differentiableAt.differentiableWithinAt) fun ξ hξ ↦ by
        rw [(hg₁_deriv ξ).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hξ₀ ξ (interior_subset hξ)])
          (Real.exp_pos _).le
  have hlam_le_μ : lam₂ ≤ μ := by
    refine exp_rate_ge_of_eventually_atBot
      (mul_pos (hpos ξ₀).1 (Real.exp_pos (-μ * ξ₀))) ha₂ (eventually_atBot.mpr ⟨ξ₀, fun ξ hξ ↦ ?_⟩)
    have h1 : g₁ ξ₀ ≤ g₁ ξ := hg₁_anti hξ le_rfl hξ
    have h2 : g₁ ξ₀ * Real.exp (μ * ξ) ≤ R_c ξ := by
      have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (μ * ξ)).le
      have hcancel : g₁ ξ * Real.exp (μ * ξ) = R_c ξ := by
        dsimp only [g₁]
        rw [mul_assoc, ← Real.exp_add, show -μ * ξ + μ * ξ = 0 by ring, Real.exp_zero, mul_one]
      rwa [hcancel] at h3
    exact h2.trans (h ξ).2
  let ε : ℝ := (1 - μ) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  let ν : ℝ := 1 - ε
  obtain ⟨ξ₁, hξ₁⟩ := eventually_atTop.mp (htop ε hε_pos)
  let g₂ : ℝ → ℝ := fun ξ ↦ R_c ξ * Real.exp (-ν * ξ)
  have hg₂_deriv : ∀ ξ, HasDerivAt g₂ ((T_c ξ - ν * R_c ξ) * Real.exp (-ν * ξ)) ξ := fun ξ ↦ by
    have h1 := (hR_deriv ξ).mul ((Real.hasDerivAt_exp (-ν * ξ)).comp ξ
      ((hasDerivAt_id ξ).const_mul (-ν)))
    exact h1.congr_deriv (by dsimp only [Function.comp_def]; ring)
  have hg₂_mono : MonotoneOn g₂ (Ici ξ₁) :=
    monotoneOn_of_deriv_nonneg (convex_Ici ξ₁)
      (continuous_iff_continuousAt.mpr fun ξ ↦ (hg₂_deriv ξ).continuousAt).continuousOn
      (fun ξ _ ↦ (hg₂_deriv ξ).differentiableAt.differentiableWithinAt) fun ξ hξ ↦ by
        rw [(hg₂_deriv ξ).deriv]
        exact mul_nonneg (by linarith [hξ₁ ξ (interior_subset hξ)]) (Real.exp_pos _).le
  have hν_le_lam : ν ≤ lam₂ := by
    refine exp_rate_le_of_eventually_atTop
      (mul_pos (hpos ξ₁).1 (Real.exp_pos (-ν * ξ₁))) ha₂ (eventually_atTop.mpr ⟨ξ₁, fun ξ hξ ↦ ?_⟩)
    have h1 : g₂ ξ₁ ≤ g₂ ξ := hg₂_mono le_rfl hξ hξ
    have h2 : g₂ ξ₁ * Real.exp (ν * ξ) ≤ R_c ξ := by
      have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (ν * ξ)).le
      have hcancel : g₂ ξ * Real.exp (ν * ξ) = R_c ξ := by
        dsimp only [g₂]
        rw [mul_assoc, ← Real.exp_add, show -ν * ξ + ν * ξ = 0 by ring, Real.exp_zero, mul_one]
      rwa [hcancel] at h3
    exact h2.trans (h ξ).2
  have hμ_lt_ν : μ < ν := by dsimp only [ν, ε]; linarith
  linarith [hlam_eq]

/-- Erratum 2b instantiated directly on a genuine constructed Proposition `prop:tw++` traveling-wave
solution at $c = 1, \sigma_\infty = 1/2, R_0 = 1$. -/
theorem counterexample_prop_tw_pp_actual_solution :
    ∃ R_c T_c σ_c S_c : ℝ → ℝ,
      IsEntropyTravelingWave 1 ∅ σ_c S_c ∧ IsLeftFarField (1 / 2) σ_c S_c ∧
      (∀ ξ, σ_c ξ = sigmaBranchPos 1 (1 / 2) (T_c ξ) ∧ S_c ξ = R_c ξ + 1 / 2) ∧
      (∀ ξ, 0 < R_c ξ ∧ 0 < T_c ξ) ∧
      ∀ a₁ a₂ lam₁ lam₂ : ℝ, 0 < a₁ → 0 < a₂ →
        ¬ ∀ ξ, a₁ * Real.exp (lam₁ * ξ) ≤ R_c ξ ∧ R_c ξ ≤ a₂ * Real.exp (lam₂ * ξ) := by
  have hσ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨R_c, T_c, σ_c, S_c, _, _, hpos, _, hderiv, hR_bot, hT_bot, hR_top, _, _, hform, _, _, _,
      htw, hff, _, _⟩ := prop_tw_pos_pos zero_lt_one hσ zero_lt_one
  refine ⟨R_c, T_c, σ_c, S_c, htw, hff, hform, hpos, fun a₁ a₂ lam₁ lam₂ ha₁ ha₂ h ↦ ?_⟩
  exact counterexample_prop_tw_pp_decoupled_global_exp_bound zero_lt_one hσ hpos
    (fun ξ ↦ (hderiv ξ).1) (fun ξ ↦ (hform ξ).1 ▸ (hderiv ξ).2.1) hR_bot hT_bot hR_top ha₁ ha₂ h

/-- Erratum 2c (`013-tw-nv`, `main.tex` L2571): on an actual Proposition `prop:tw++` traveling-wave
solution at $c = 1, \sigma_\infty = 1/2, R_0 = 1$, the literal lower bound
$\left(\frac{1}{4c} + 2c\right)\left(T_c + \frac{1}{2c} R_c\right) \le
\partial_\xi \left(T_c + \frac{1}{2c} R_c\right)$ fails strictly at every $\xi \in \mathbb{R}$. -/
theorem counterexample_eq_013_tw_nv :
    ∃ R_c T_c σ_c S_c : ℝ → ℝ,
      IsEntropyTravelingWave 1 ∅ σ_c S_c ∧ IsLeftFarField (1 / 2) σ_c S_c ∧
      (∀ ξ, σ_c ξ = sigmaBranchPos 1 (1 / 2) (T_c ξ) ∧ S_c ξ = R_c ξ + 1 / 2) ∧
      ∀ ξ : ℝ,
        deriv (fun x ↦ T_c x + (1 / (2 * 1)) * R_c x) ξ <
          (1 / (4 * 1) + 2 * 1) * (T_c ξ + (1 / (2 * 1)) * R_c ξ) := by
  have hσ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨R_c, T_c, σ_c, S_c, _, _, hpos, _, hderiv, _, _, _, _, _, hform, hrange, _, _,
      htw, hff, _, _⟩ := prop_tw_pos_pos zero_lt_one hσ zero_lt_one
  refine ⟨R_c, T_c, σ_c, S_c, htw, hff, hform, fun ξ ↦ ?_⟩
  have hσ_mem : σ_c ξ ∈ Ioo (0 : ℝ) 1 := ⟨hσ.1.trans (hrange ξ).1, (hrange ξ).2⟩
  obtain ⟨_, _, hlt⟩ := eq_012_tw_nv zero_lt_one (hpos ξ).2 hσ_mem (hderiv ξ).1
    ((hderiv ξ).2.2 ▸ (hderiv ξ).2.1)
  linarith [(hpos ξ).1, (hpos ξ).2]

/-! ### Erratum 3: Wrong branch citation `\eqref{203-tw-nv}` in Proposition `prop:tw-+` item 2 -/

/-- Literal algebraic expression in `\eqref{203-tw-nv}` (`main.tex` L2708). -/
noncomputable def formula203 (c σ_inf T : ℝ) : ℝ :=
  ((T - c) - Real.sqrt ((c - T) ^ 2 + 4 * c * T * σ_inf)) / (2 * T)

/-- Definitional expansion of `formula203`. -/
theorem formula203_def (c σ_inf T : ℝ) :
    formula203 c σ_inf T =
      ((T - c) - Real.sqrt ((c - T) ^ 2 + 4 * c * T * σ_inf)) / (2 * T) := rfl

/-- Erratum 3 (general failure on the entire `-+` regime): for every $c > 0$,
$\sigma_\infty \in (0, 1)$, and $T < 0$, the formula `\eqref{203-tw-nv}` cited in Proposition
`prop:tw-+` item 2 (`main.tex` L2779) evaluates strictly above $1$ (violating the density range
$\sigma \in [0, 1]$), whereas the correct branch `\eqref{303-tw-nv}` (`sigmaBranchPos`) lies in
$(0, \sigma_\infty)$. -/
theorem counterexample_prop_tw_mp_wrong_branch {c σ_inf T : ℝ} (hc : 0 < c)
    (hσ_inf : σ_inf ∈ Ioo (0 : ℝ) 1) (hT : T < 0) :
    1 < formula203 c σ_inf T ∧
      formula203 c σ_inf T = sigmaBranchNeg c σ_inf T ∧
      sigmaBranchPos c σ_inf T ∈ Ioo (0 : ℝ) σ_inf := by
  set Δ := (c - T) ^ 2 + 4 * c * T * σ_inf
  have hΔ_pos : 0 < Δ := sigmaBranch_disc_pos hc.ne' hσ_inf T
  have hΔ_gt : (c + T) ^ 2 < Δ := by
    have hdiff : Δ - (c + T) ^ 2 = 4 * c * (-T) * (1 - σ_inf) := by dsimp only [Δ]; ring
    have hpos : 0 < 4 * c * (-T) * (1 - σ_inf) :=
      mul_pos (mul_pos (mul_pos (by norm_num) hc) (neg_pos.mpr hT)) (sub_pos.mpr hσ_inf.2)
    linarith
  have hsqrt_gt : -(c + T) < Real.sqrt Δ := by
    nlinarith [Real.sq_sqrt hΔ_pos.le, Real.sqrt_pos.mpr hΔ_pos]
  have h1_lt : 1 < formula203 c σ_inf T := by
    dsimp only [formula203]
    rw [one_lt_div_of_neg (by linarith : 2 * T < 0)]
    linarith
  have hden_ne : (T - c) + Real.sqrt Δ ≠ 0 := by
    have hlt : Δ < (c - T) ^ 2 := by
      have : 4 * c * T * σ_inf < 0 := mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (mul_pos (by norm_num) hc) hT) hσ_inf.1
      dsimp only [Δ]; linarith
    have hs_lt : Real.sqrt Δ < c - T := by
      nlinarith [Real.sq_sqrt hΔ_pos.le, Real.sqrt_nonneg Δ]
    linarith
  have heq : formula203 c σ_inf T = sigmaBranchNeg c σ_inf T := by
    rw [formula203_def, sigmaBranchNeg_def]
    rw [div_eq_div_iff (by linarith : 2 * T ≠ 0) hden_ne]
    have hsq := Real.sq_sqrt hΔ_pos.le
    have hprod : ((T - c) - Real.sqrt Δ) * ((T - c) + Real.sqrt Δ) = (T - c) ^ 2 - Δ := by
      linear_combination -hsq
    rw [hprod]; dsimp only [Δ]; ring
  exact ⟨h1_lt, heq, (sigmaBranchPos_mem_Ioo hc hσ_inf T).1,
    sigmaBranchPos_lt_of_neg hc hσ_inf hT⟩

/-- Erratum 3 concrete evaluation at $c = 1$, $\sigma_\infty = 1/2$, $T = -1$:
`\eqref{203-tw-nv}` evaluates to $1 + \sqrt{2}/2 > 1$, whereas `\eqref{303-tw-nv}` evaluates to
$1 - \sqrt{2}/2 \in (0, 1/2)$. -/
theorem counterexample_prop_tw_mp_concrete_point :
    formula203 1 (1 / 2) (-1) = 1 + Real.sqrt 2 / 2 ∧
      1 < formula203 1 (1 / 2) (-1) ∧
      sigmaBranchPos 1 (1 / 2) (-1) = 1 - Real.sqrt 2 / 2 ∧
      sigmaBranchPos 1 (1 / 2) (-1) ∈ Ioo (0 : ℝ) (1 / 2) := by
  have hΔ : ((1 : ℝ) - (-1)) ^ 2 + 4 * 1 * (-1) * (1 / 2) = 2 := by norm_num
  have h203 : formula203 1 (1 / 2) (-1) = 1 + Real.sqrt 2 / 2 := by
    rw [formula203_def, hΔ]; ring
  have h303 : sigmaBranchPos 1 (1 / 2) (-1) = 1 - Real.sqrt 2 / 2 := by
    rw [sigmaBranchPos_def, hΔ]
    have hne : (1 : ℝ) - -1 + Real.sqrt 2 ≠ 0 := by positivity
    rw [div_eq_iff hne]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hσ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hgen := counterexample_prop_tw_mp_wrong_branch zero_lt_one hσ (by norm_num : (-1 : ℝ) < 0)
  exact ⟨h203, hgen.1, h303, hgen.2.2⟩

/-! ### Erratum 4: Intermediate estimate `cnt-tw-l:012` (`main.tex` L1917) near $\xi = 0^+$ -/

/-- Erratum 4 (`cnt-tw-l:012`, `main.tex` L1917): for every $c < 0$, on the actual continuous
left-going traveling wave `(leftContSigma c, leftContS c)` of Proposition `prop:lg-cnt-tw`, there
exists $\delta > 0$ such that for all $\xi \in (0, \delta)$, all three one-sided inequalities
$S_c(\xi) < 2 c e^\xi$, $Y_c(\xi) < 2 c e^\xi$, and $1 - \frac{1}{2 e^\xi} < \sigma_c(\xi)$
claimed in `cnt-tw-l:012` fail strictly. -/
theorem counterexample_cnt_tw_l_012 {c : ℝ} (hc : c < 0) :
    IsEntropyTravelingWave c {0} (leftContSigma c) (leftContS c) ∧
      IsLeftFarField 0 (leftContSigma c) (leftContS c) ∧
      ∃ δ > 0, ∀ ξ ∈ Ioo (0 : ℝ) δ,
        2 * c * Real.exp ξ < leftContS c ξ ∧
        2 * c * Real.exp ξ < deriv (leftContS c) ξ ∧
        leftContSigma c ξ < 1 - 1 / (2 * Real.exp ξ) := by
  have htw := leftCont_isEntropyTravelingWave hc
  have hff := leftCont_isLeftFarField hc
  have hS_cont : Continuous (fun ξ ↦ leftContS c ξ - 2 * c * Real.exp ξ) :=
    (contDiff_leftContS hc).continuous.sub ((continuous_const.mul Real.continuous_exp))
  have hY_cont : Continuous (fun ξ ↦ deriv (leftContS c) ξ - 2 * c * Real.exp ξ) :=
    ((contDiff_leftContS hc).continuous_deriv le_rfl).sub
      (continuous_const.mul Real.continuous_exp)
  have hσ_cont : Continuous (fun ξ ↦ (1 - 1 / (2 * Real.exp ξ)) - leftContSigma c ξ) :=
    (continuous_const.sub (continuous_const.div (continuous_const.mul Real.continuous_exp)
      fun ξ ↦ (mul_pos zero_lt_two (Real.exp_pos ξ)).ne')).sub (continuous_leftContSigma hc)
  have hS0 : 0 < leftContS c 0 - 2 * c * Real.exp 0 := by
    rw [leftContS_zero, Real.exp_zero]; linarith
  have hY0 : 0 < deriv (leftContS c) 0 - 2 * c * Real.exp 0 := by
    rw [deriv_leftContS hc, ite_eq_left le_rfl, Real.exp_zero]; linarith
  have hσ0 : 0 < (1 - 1 / (2 * Real.exp 0)) - leftContSigma c 0 := by
    rw [leftContSigma_zero, Real.exp_zero]; norm_num
  have h1 : ∀ᶠ ξ in 𝓝 (0 : ℝ), 0 < leftContS c ξ - 2 * c * Real.exp ξ :=
    hS_cont.continuousAt.eventually (Ioi_mem_nhds hS0)
  have h2 : ∀ᶠ ξ in 𝓝 (0 : ℝ), 0 < deriv (leftContS c) ξ - 2 * c * Real.exp ξ :=
    hY_cont.continuousAt.eventually (Ioi_mem_nhds hY0)
  have h3 : ∀ᶠ ξ in 𝓝 (0 : ℝ), 0 < (1 - 1 / (2 * Real.exp ξ)) - leftContSigma c ξ :=
    hσ_cont.continuousAt.eventually (Ioi_mem_nhds hσ0)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp (h1.and (h2.and h3))
  refine ⟨htw, hff, δ, hδ_pos, fun ξ hξ ↦ ?_⟩
  have hdist : dist ξ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hξ.1]; exact hξ.2
  obtain ⟨hs, hy, hsig⟩ := hball hdist
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ### Erratum 1: Sign inversion in `eq:RH-3` / `prop:jump-entropy` and downstream consequences -/

/-- Smooth convex entropy pair $(\eta(\sigma), q(\sigma)) = (\sigma^2 / 2, \sigma^2 / 2 -
2 \sigma^3 / 3)$ for the logistic flux $g(\sigma) = \sigma(1 - \sigma)$:
$q'(\sigma) = \sigma(1 - 2\sigma) = g'(\sigma)\eta'(\sigma)$. -/
private lemma quadEntropyPair_isSmoothConvex :
    TauCeti.PDE.IsSmoothConvexEntropyPair logisticFlux
      (fun u : ℝ ↦ u ^ 2 / 2) (fun u : ℝ ↦ u ^ 2 / 2 - 2 * u ^ 3 / 3) := by
  rw [TauCeti.PDE.isSmoothConvexEntropyPair_iff]
  have hη_d : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) u u := fun u ↦
    ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by ring)
  have hq_d : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 - 2 * x ^ 3 / 3)
      (u * (1 - 2 * u)) u := fun u ↦ by
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 3 / 3) (2 * u ^ 2) u :=
      (((hasDerivAt_pow 3 u).const_mul 2).div_const 3).congr_deriv (by ring)
    exact ((hη_d u).sub h2).congr_deriv (by ring)
  have hconv : ConvexOn ℝ univ (fun x : ℝ ↦ x ^ 2 / 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hmul : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
      have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
        calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
            = (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 := by rw [hab, one_mul]
          _ = a * b * (x - y) ^ 2 := by ring
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
    simp only [smul_eq_mul]; linarith
  exact ⟨hconv, fun u ↦ (hη_d u).differentiableAt, differentiable_logisticFlux,
    fun u ↦ (hq_d u).differentiableAt,
    fun u ↦ by rw [(hq_d u).deriv, (hη_d u).deriv, deriv_logisticFlux]⟩

/-- Global derivative and $C^1$ regularity of `vacuumStationaryS 0 A₀` for arbitrary $A_0 \in
\mathbb{R}$ (including $A_0 < 0$). -/
private lemma vacuumStationaryS_zero_hasDerivAt (A₀ : ℝ) :
    (∀ x : ℝ, HasDerivAt (vacuumStationaryS 0 A₀)
      (if x ≤ 0 then A₀ * Real.exp x
       else (A₀ - 1 / 2) * Real.exp x + 1 / 2 * Real.exp (-x)) x) ∧
      ContDiff ℝ 1 (vacuumStationaryS 0 A₀) := by
  let f : ℝ → ℝ := fun x ↦ A₀ * Real.exp x
  let f' : ℝ → ℝ := fun x ↦ A₀ * Real.exp x
  let g : ℝ → ℝ := fun x ↦ 1 + (A₀ - 1 / 2) * Real.exp x - 1 / 2 * Real.exp (-x)
  let g' : ℝ → ℝ := fun x ↦ (A₀ - 1 / 2) * Real.exp x + 1 / 2 * Real.exp (-x)
  have hf : ∀ x, HasDerivAt f (f' x) x := fun x ↦ (Real.hasDerivAt_exp x).const_mul A₀
  have hg : ∀ x, HasDerivAt g (g' x) x := fun x ↦ by
    have hneg : HasDerivAt (fun y ↦ Real.exp (-y)) (-Real.exp (-x)) x :=
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
    exact (((hasDerivAt_const x (1 : ℝ)).add ((Real.hasDerivAt_exp x).const_mul (A₀ - 1 / 2))).sub
      (hneg.const_mul (1 / 2))).congr_deriv (by ring)
  have heq : vacuumStationaryS 0 A₀ = fun x ↦ if x ≤ 0 then f x else g x := by
    ext x
    by_cases h : x ≤ 0
    · rw [vacuumStationaryS_of_le h, ite_eq_left h]
    · rw [vacuumStationaryS_of_gt (lt_of_not_ge h), ite_eq_right h]; simp [g]
  have hval : f 0 = g 0 := by simp [f, g]; ring
  have hder : f' 0 = g' 0 := by simp [f', g']
  have hd : ∀ x, HasDerivAt (fun y ↦ if y ≤ 0 then f y else g y)
      (if x ≤ 0 then f' x else g' x) x := fun x ↦ by
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · rw [ite_eq_left hlt.le]
      exact (hf x).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun _ hy ↦ ite_eq_left hy.le)
    · rw [ite_eq_left le_rfl]
      have hL : HasDerivWithinAt (fun y ↦ if y ≤ 0 then f y else g y) (f' 0) (Iic 0) 0 :=
        (hf 0).hasDerivWithinAt.congr (fun _ hy ↦ ite_eq_left hy) (ite_eq_left le_rfl)
      have hR : HasDerivWithinAt (fun y ↦ if y ≤ 0 then f y else g y) (f' 0) (Ici 0) 0 :=
        (hder ▸ (hg 0).hasDerivWithinAt).congr (fun y hy ↦ by
          rcases eq_or_lt_of_le hy with rfl | hgt
          · rw [ite_eq_left le_rfl, hval]
          · exact ite_eq_right hgt.not_ge) (by rw [ite_eq_left le_rfl, hval])
      simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hL.union hR
    · rw [ite_eq_right hgt.not_ge]
      exact (hg x).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun _ hy ↦ ite_eq_right hy.not_ge)
  have hf'_c : Continuous f' := continuous_const.mul Real.continuous_exp
  have hg'_c : Continuous g' := (continuous_const.mul Real.continuous_exp).add
    (continuous_const.mul (Real.continuous_exp.comp continuous_neg))
  rw [heq]
  refine ⟨hd, contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hd x).differentiableAt, ?_⟩⟩
  rw [show deriv (fun y ↦ if y ≤ 0 then f y else g y) = fun x ↦ if x ≤ 0 then f' x else g' x
    from funext fun x ↦ (hd x).deriv]
  exact hf'_c.if_le hg'_c continuous_id continuous_const fun _ hx ↦ hx ▸ hder

/-- Direct distributional counterexample to the sign-inverted jump inequality `eq:RH-3` and
Proposition `prop:jump-entropy` (`main.tex` L246–L248, L268) and to Theorem 1.1(1) for $A_0 < 0$
(`main.tex` L119–L133):
1. On the genuine stationary profile `(vacuumStationarySigma 0, vacuumStationaryS 0 (-1))`
   ($A_0 = -1 < 0$, $S'(0) = -1 < 0$, $\sigma(0^-) = 0 < 1 = \sigma(0^+)$), the distributional
   pairing of `eq:entropy_inequality` against the nonnegative smooth test function
   $\psi(\xi) = ((\xi + 1)(1 - \xi))^2$ on $[-1, 1]$ with the smooth convex entropy pair
   $(\eta(\sigma), q(\sigma)) = (\sigma^2 / 2, \sigma^2 / 2 - 2\sigma^3 / 3)$ evaluates strictly
   positive ($+1/6 > 0$), violating `SatisfiesDistributionalEntropyIneq`.
2. Conversely, at $A_0 = 1 > 0$ ($S'(0) = 1 > 0$, $\sigma(0^-) = 0 < 1 = \sigma(0^+)$), the
   distributional pairing equals $-1/6 < 0$ and the profile satisfies `IsEntropyTravelingWave`,
   while `deriv (vacuumStationaryS 0 1) 0 = 1 > 0` violates the sign-inverted `eq:jump-3`
   ($\partial_x S \le 0$ when $\sigma^+ > \sigma^-$). -/
theorem counterexample_eq_RH_3_and_thm_stn_sol_neg_A0 :
    let η : ℝ → ℝ := fun u ↦ u ^ 2 / 2
    let q : ℝ → ℝ := fun u ↦ u ^ 2 / 2 - 2 * u ^ 3 / 3
    let ψ : ℝ → ℝ := fun ξ ↦ ((ξ - (-1)) * (1 - ξ)) ^ 2
    TauCeti.PDE.IsSmoothConvexEntropyPair logisticFlux η q ∧
      ContDiff ℝ 1 ψ ∧ (∀ ξ, 0 ≤ ψ ξ) ∧ ψ (-1) = 0 ∧ ψ 1 = 0 ∧
      distributionalEntropyPairing 0 (vacuumStationarySigma 0) (vacuumStationaryS 0 (-1))
        η q ψ (-1) 1 = 1 / 6 ∧
      ¬ SatisfiesDistributionalEntropyIneq 0 (vacuumStationarySigma 0) (vacuumStationaryS 0 (-1))
        η q ∧
      ¬ IsEntropyTravelingWave 0 {0} (vacuumStationarySigma 0) (vacuumStationaryS 0 (-1)) ∧
      IsEntropyTravelingWave 0 {0} (vacuumStationarySigma 0) (vacuumStationaryS 0 1) ∧
      distributionalEntropyPairing 0 (vacuumStationarySigma 0) (vacuumStationaryS 0 1)
        η q ψ (-1) 1 = -(1 / 6) ∧
      0 < deriv (vacuumStationaryS 0 1) 0 := by
  intro η q ψ
  have hent := quadEntropyPair_isSmoothConvex
  have hψ_c1 : ContDiff ℝ 1 ψ :=
    (((contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id)).pow 2)
  have hψ_nn : ∀ ξ, 0 ≤ ψ ξ := fun ξ ↦ sq_nonneg _
  have hψa : ψ (-1) = 0 := by simp [ψ]
  have hψb : ψ 1 = 0 := by simp [ψ]
  have hψ0 : ψ 0 = 1 := by norm_num [ψ]
  have hpair : ∀ A₀ : ℝ,
      distributionalEntropyPairing 0 (vacuumStationarySigma 0) (vacuumStationaryS 0 A₀)
        η q ψ (-1) 1 = -(A₀ / 6) := fun A₀ ↦ by
    obtain ⟨hS_d, hS_c1⟩ := vacuumStationaryS_zero_hasDerivAt A₀
    have hS'0 : deriv (vacuumStationaryS 0 A₀) 0 = A₀ := by
      rw [(hS_d 0).deriv, ite_eq_left le_rfl, Real.exp_zero, mul_one]
    have hσL_cont : ContinuousOn (vacuumStationarySigma 0) (Ico (-1) 0) :=
      continuousOn_const.congr fun _ hy ↦ vacuumStationarySigma_of_le hy.2.le
    have hσR_cont : ContinuousOn (vacuumStationarySigma 0) (Ioc 0 1) :=
      continuousOn_const.congr fun _ hy ↦ vacuumStationarySigma_of_gt hy.1
    have hlimL : Tendsto (vacuumStationarySigma 0) (𝓝[<] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hy ↦
        (vacuumStationarySigma_of_le hy.le).symm)
    have hlimR : Tendsto (vacuumStationarySigma 0) (𝓝[>] 0) (𝓝 1) :=
      tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hy ↦
        (vacuumStationarySigma_of_gt hy).symm)
    have hode : ∀ ξ ∈ Ioo (-1 : ℝ) 0 ∪ Ioo 0 1,
        DifferentiableAt ℝ (vacuumStationarySigma 0) ξ ∧
          HasDerivAt (fun y ↦ -0 * vacuumStationarySigma 0 y +
            logisticFlux (vacuumStationarySigma 0 y) * deriv (vacuumStationaryS 0 A₀) y) 0 ξ ∧
          HasDerivAt (deriv (vacuumStationaryS 0 A₀))
            (vacuumStationaryS 0 A₀ ξ - vacuumStationarySigma 0 ξ) ξ := by
      intro ξ hξ
      have hflux0 : (fun y ↦ -0 * vacuumStationarySigma 0 y +
          logisticFlux (vacuumStationarySigma 0 y) * deriv (vacuumStationaryS 0 A₀) y) =
          fun _ ↦ 0 := funext fun y ↦ by
        by_cases hy : y ≤ 0
        · rw [vacuumStationarySigma_of_le hy, logisticFlux_zero]; ring
        · rw [vacuumStationarySigma_of_gt (lt_of_not_ge hy), logisticFlux_one]; ring
      rcases hξ with hL | hR
      · refine ⟨(differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Iio_mem_nhds hL.2) fun _ hy ↦
              vacuumStationarySigma_of_le hy.le),
          by rw [hflux0]; exact hasDerivAt_const ξ 0, ?_⟩
        rw [vacuumStationaryS_of_le hL.2.le, vacuumStationarySigma_of_le hL.2.le, sub_zero]
        exact ((Real.hasDerivAt_exp ξ).const_mul A₀).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Iio_mem_nhds hL.2) fun y hy ↦ by
            rw [(hS_d y).deriv, ite_eq_left hy.le])
      · refine ⟨(differentiableAt_const (1 : ℝ)).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Ioi_mem_nhds hR.1) fun _ hy ↦
              vacuumStationarySigma_of_gt hy),
          by rw [hflux0]; exact hasDerivAt_const ξ 0, ?_⟩
        rw [vacuumStationaryS_of_gt hR.1, vacuumStationarySigma_of_gt hR.1]
        have hneg : HasDerivAt (fun y ↦ Real.exp (-y)) (-Real.exp (-ξ)) ξ :=
          ((Real.hasDerivAt_exp (-ξ)).comp ξ (hasDerivAt_neg ξ)).congr_deriv (by ring)
        have h2 : HasDerivAt (fun y ↦ (A₀ - 1 / 2) * Real.exp y + 1 / 2 * Real.exp (-y))
            (1 + (A₀ - 1 / 2 * Real.exp (-0)) * Real.exp ξ - 1 / 2 * Real.exp (0 - ξ) - 1) ξ :=
          (((Real.hasDerivAt_exp ξ).const_mul (A₀ - 1 / 2)).add
            (hneg.const_mul (1 / 2))).congr_deriv (by simp; ring)
        exact h2.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hR.1) fun y hy ↦ by
          rw [(hS_d y).deriv, ite_eq_right hy.not_ge])
    rw [distributional_entropy_pairing_single_jump (by norm_num : (-1 : ℝ) < 0) zero_lt_one
      hS_c1 hψ_c1 hψa hψb hσL_cont hσR_cont hlimL hlimR hode hent, hS'0, hψ0]
    norm_num [η, q]; ring
  have hpair_neg := hpair (-1)
  have hpair_pos := hpair 1
  have hnot_tw : ¬ IsEntropyTravelingWave 0 {0} (vacuumStationarySigma 0)
      (vacuumStationaryS 0 (-1)) := by
    intro htw
    obtain ⟨σM, σP, hM, hP, hlim, _, hRH, hEnt⟩ := htw.2.2.2 0 rfl
    have hσM : σM = 0 := tendsto_nhds_unique hlim.1 (tendsto_const_nhds.congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hy ↦
        (vacuumStationarySigma_of_le hy.le).symm))
    have hσP : σP = 1 := tendsto_nhds_unique hlim.2 (tendsto_const_nhds.congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hy ↦
        (vacuumStationarySigma_of_gt hy).symm))
    subst hσM; subst hσP
    have hup := (prop_jump_conditions hM hP one_ne_zero hRH hEnt).2.2.2.1 zero_lt_one
    have hS'0 : deriv (vacuumStationaryS 0 (-1)) 0 = -1 := by
      rw [((vacuumStationaryS_zero_hasDerivAt (-1)).1 0).deriv, ite_eq_left le_rfl,
        Real.exp_zero, mul_one]
    linarith
  have htw_pos : IsEntropyTravelingWave 0 {0} (vacuumStationarySigma 0)
      (vacuumStationaryS 0 1) := vacuumStationary_isEntropyTravelingWave 0 zero_le_one
  have hS'0_pos : deriv (vacuumStationaryS 0 1) 0 = 1 := by
    rw [((vacuumStationaryS_zero_hasDerivAt 1).1 0).deriv, ite_eq_left le_rfl,
      Real.exp_zero, mul_one]
  refine ⟨hent, hψ_c1, hψ_nn, hψa, hψb, by linarith,
    fun hdist ↦ by linarith [hdist (-1) 1 ψ (by norm_num) hψ_c1 hψ_nn hψa hψb],
    hnot_tw, htw_pos, by linarith, by linarith⟩

/-- Genuine admissible two-jump stationary wave with vacuum left far field ($A_0 = 0$, jumps at
$x_0 = 0$ and $x_1 = 1$), showing that under the distributional entropy inequality `(2.4)` the
single-jump exclusion of Section 3.2 (`main.tex` L614–L618) fails whenever $0 \le A_0 e^{x_0} <
1/2$:
- $\sigma(x) = 0$ for $x \le 0$ and $x > 1$, $\sigma(x) = 1$ for $x \in (0, 1]$;
- $S(x) = 0$ for $x \le 0$, $S(x) = 1 - \frac{1}{2} e^x - \frac{1}{2} e^{-x}$ for $x \in (0, 1]$,
  and $S(x) = \frac{1}{2}(e^{-1} - 1) e^x + \frac{1}{2}(e - 1) e^{-x}$ for $x > 1$.
At $x_0 = 0$, $\sigma$ jumps $0 \to 1$ with $S'(0) = 0 \ge 0$; at $x_1 = 1$, $\sigma$ jumps
$1 \to 0$ with $S'(1) = \frac{1}{2}(e^{-1} - e) < 0$. -/
theorem counterexample_stationary_two_jump_vacuum :
    ∃ σ S : ℝ → ℝ,
      IsEntropyTravelingWave 0 {0, 1} σ S ∧
      IsLeftFarField 0 σ S ∧
      IsOneSidedTravelingSemiWave 0 0 {0, 1} σ S ∧
      ¬ ContinuousAt σ 0 ∧ ¬ ContinuousAt σ 1 ∧
      (∀ x ≤ 0, σ x = 0 ∧ S x = 0) ∧
      (∀ x ∈ Ioc (0 : ℝ) 1, σ x = 1) ∧
      (∀ x > 1, σ x = 0) := by
  let a₁ : ℝ := (Real.exp (-1) - 1) / 2
  let b₁ : ℝ := (Real.exp 1 - 1) / 2
  let σ : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else if x ≤ 1 then 1 else 0
  let f₂ : ℝ → ℝ := fun x ↦ 1 - 1 / 2 * Real.exp x - 1 / 2 * Real.exp (-x)
  let f₂' : ℝ → ℝ := fun x ↦ -(1 / 2) * Real.exp x + 1 / 2 * Real.exp (-x)
  let f₃ : ℝ → ℝ := fun x ↦ a₁ * Real.exp x + b₁ * Real.exp (-x)
  let f₃' : ℝ → ℝ := fun x ↦ a₁ * Real.exp x - b₁ * Real.exp (-x)
  let S : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else if x ≤ 1 then f₂ x else f₃ x
  let S' : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else if x ≤ 1 then f₂' x else f₃' x
  have hexp1 : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hf₂_d : ∀ x, HasDerivAt f₂ (f₂' x) x := fun x ↦ by
    have hn : HasDerivAt (fun y ↦ Real.exp (-y)) (-Real.exp (-x)) x :=
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
    exact (((hasDerivAt_const x (1 : ℝ)).sub ((Real.hasDerivAt_exp x).const_mul (1 / 2))).sub
      (hn.const_mul (1 / 2))).congr_deriv (by dsimp [f₂']; ring)
  have hf₃_d : ∀ x, HasDerivAt f₃ (f₃' x) x := fun x ↦ by
    have hn : HasDerivAt (fun y ↦ Real.exp (-y)) (-Real.exp (-x)) x :=
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
    exact (((Real.hasDerivAt_exp x).const_mul a₁).add (hn.const_mul b₁)).congr_deriv
      (by dsimp [f₃']; ring)
  have hf₂_0 : f₂ 0 = 0 := by simp [f₂]; ring
  have hf₂'_0 : f₂' 0 = 0 := by simp [f₂']
  have hf₂₃_1 : f₂ 1 = f₃ 1 := by
    dsimp [f₂, f₃, a₁, b₁]; linear_combination -hexp1
  have hf₂₃'_1 : f₂' 1 = f₃' 1 := by
    dsimp [f₂', f₃', a₁, b₁]; linarith
  have hS_d : ∀ x, HasDerivAt S (S' x) x := fun x ↦ by
    rcases lt_trichotomy x 0 with h0 | rfl | h0
    · rw [show S' x = 0 from ite_eq_left h0.le]
      exact (hasDerivAt_const x 0).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds h0) fun _ hy ↦ ite_eq_left hy.le)
    · rw [show S' 0 = 0 from ite_eq_left le_rfl]
      have hL : HasDerivWithinAt S 0 (Iic 0) 0 :=
        (hasDerivAt_const 0 0).hasDerivWithinAt.congr (fun _ hy ↦ ite_eq_left hy)
          (ite_eq_left le_rfl)
      have hR : HasDerivWithinAt S 0 (Ici 0) 0 :=
        (hf₂'_0 ▸ (hf₂_d 0).hasDerivWithinAt).congr_of_eventuallyEq
          (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))) fun y hy ↦ by
            rcases eq_or_lt_of_le hy.1 with rfl | hgt
            · simp [S, hf₂_0]
            · simp [S, hgt.not_ge, hy.2.le]) (by simp [S, hf₂_0])
      simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hL.union hR
    · rcases lt_trichotomy x 1 with h1 | rfl | h1
      · rw [show S' x = f₂' x from by simp [S', h0.not_ge, h1.le]]
        exact (hf₂_d x).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioo_mem_nhds h0 h1) fun _ hy ↦ by
            simp [S, hy.1.not_ge, hy.2.le])
      · rw [show S' 1 = f₂' 1 from by simp [S', (zero_lt_one : (0 : ℝ) < 1).not_ge]]
        have hL : HasDerivWithinAt S (f₂' 1) (Iic 1) 1 :=
          (hf₂_d 1).hasDerivWithinAt.congr_of_eventuallyEq
            (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin
              (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one))) fun y hy ↦ by
              simp [S, hy.2.not_ge, mem_Iic.mp hy.1])
            (by simp [S, (zero_lt_one : (0 : ℝ) < 1).not_ge])
        have hR : HasDerivWithinAt S (f₂' 1) (Ici 1) 1 :=
          (hf₂₃'_1 ▸ (hf₃_d 1).hasDerivWithinAt).congr (fun y hy ↦ by
            rcases eq_or_lt_of_le hy with rfl | hgt
            · simp [S, (zero_lt_one : (0 : ℝ) < 1).not_ge, hf₂₃_1]
            · simp [S, (zero_lt_one.trans hgt).not_ge, hgt.not_ge])
            (by simp [S, (zero_lt_one : (0 : ℝ) < 1).not_ge, hf₂₃_1])
        simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hL.union hR
      · rw [show S' x = f₃' x from by simp [S', (zero_lt_one.trans h1).not_ge, h1.not_ge]]
        exact (hf₃_d x).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioi_mem_nhds h1) fun _ hy ↦ by
            simp [S, (zero_lt_one.trans hy).not_ge, hy.not_ge])
  have hS_c1 : ContDiff ℝ 1 S := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hS_d x).differentiableAt, ?_⟩
    rw [show deriv S = S' from funext fun x ↦ (hS_d x).deriv]
    have hf₂'_c : Continuous f₂' := (continuous_const.mul Real.continuous_exp).add
      (continuous_const.mul (Real.continuous_exp.comp continuous_neg))
    have hf₃'_c : Continuous f₃' := (continuous_const.mul Real.continuous_exp).sub
      (continuous_const.mul (Real.continuous_exp.comp continuous_neg))
    have hmid : Continuous (fun x ↦ if x ≤ 1 then f₂' x else f₃' x) :=
      hf₂'_c.if_le hf₃'_c continuous_id continuous_const fun _ hx ↦ hx ▸ hf₂₃'_1
    exact continuous_const.if_le hmid continuous_id continuous_const fun _ hx ↦ by
      simp [hx, hf₂'_0]
  have hflux0 : (fun y ↦ -0 * σ y + logisticFlux (σ y) * deriv S y) = fun _ ↦ 0 := funext fun y ↦ by
    dsimp [σ]
    split_ifs <;> simp
  have hlim0L : Tendsto σ (𝓝[<] 0) (𝓝 0) := tendsto_const_nhds.congr'
    (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hy ↦ (ite_eq_left hy.le).symm)
  have hlim0R : Tendsto σ (𝓝[>] 0) (𝓝 1) := tendsto_const_nhds.congr'
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun _ hy ↦ by
      simp [σ, hy.1.not_ge, hy.2.le])
  have hlim1L : Tendsto σ (𝓝[<] 1) (𝓝 1) := tendsto_const_nhds.congr'
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun _ hy ↦ by
      simp [σ, hy.1.not_ge, hy.2.le])
  have hlim1R : Tendsto σ (𝓝[>] 1) (𝓝 0) := tendsto_const_nhds.congr'
    (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hy ↦ by
      simp [σ, (zero_lt_one.trans hy).not_ge, hy.not_ge])
  have htw : IsEntropyTravelingWave 0 {0, 1} σ S := by
    refine ⟨fun x ↦ by dsimp [σ]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩,
      hS_c1, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hne0 : x ≠ 0 := fun h ↦ hx (by simp [h])
      have hne1 : x ≠ 1 := fun h ↦ hx (by simp [h])
      have hfl : HasDerivAt (fun y ↦ -0 * σ y + logisticFlux (σ y) * deriv S y) 0 x := by
        rw [hflux0]; exact hasDerivAt_const x 0
      rcases lt_or_gt_of_ne hne0 with h0 | h0
      · refine ⟨(differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Iio_mem_nhds h0) fun _ hy ↦ ite_eq_left hy.le), hfl, ?_⟩
        simp only [S, σ, ite_eq_left h0.le, sub_self]
        exact (hasDerivAt_const x 0).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Iio_mem_nhds h0) fun y hy ↦ by
            rw [(hS_d y).deriv]; exact ite_eq_left hy.le)
      · rcases lt_or_gt_of_ne hne1 with h1 | h1
        · refine ⟨(differentiableAt_const (1 : ℝ)).congr_of_eventuallyEq
              (Filter.eventually_of_mem (Ioo_mem_nhds h0 h1) fun _ hy ↦ by
                simp [σ, hy.1.not_ge, hy.2.le]), hfl, ?_⟩
          simp only [S, σ, ite_eq_right h0.not_ge, ite_eq_left h1.le]
          have hn : HasDerivAt (fun y ↦ Real.exp (-y)) (-Real.exp (-x)) x :=
            ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
          exact ((((Real.hasDerivAt_exp x).const_mul (-(1 / 2))).add
            (hn.const_mul (1 / 2))).congr_deriv (by dsimp [f₂]; ring)).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Ioo_mem_nhds h0 h1) fun y hy ↦ by
              rw [(hS_d y).deriv]; simp [S', f₂', hy.1.not_ge, hy.2.le])
        · refine ⟨(differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
              (Filter.eventually_of_mem (Ioi_mem_nhds h1) fun _ hy ↦ by
                simp [σ, (zero_lt_one.trans hy).not_ge, hy.not_ge]), hfl, ?_⟩
          simp only [S, σ, ite_eq_right h0.not_ge, ite_eq_right h1.not_ge, sub_zero]
          have hn : HasDerivAt (fun y ↦ Real.exp (-y)) (-Real.exp (-x)) x :=
            ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
          exact ((((Real.hasDerivAt_exp x).const_mul a₁).sub
            (hn.const_mul b₁)).congr_deriv (by dsimp [f₃]; ring)).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Ioi_mem_nhds h1) fun y hy ↦ by
              rw [(hS_d y).deriv]; simp [S', f₃', (zero_lt_one.trans hy).not_ge, hy.not_ge])
    · rcases hx with rfl | rfl
      · have hS'0 : deriv S 0 = 0 := by rw [(hS_d 0).deriv]; exact ite_eq_left le_rfl
        have hadm : HasAdmissibleJump 0 0 1 (S 0) (S 0) (deriv S 0) (deriv S 0) := by
          rw [hasAdmissibleJump_iff, hS'0]
          exact ⟨sub_self _, sub_self _, fun _ ↦ by ring, fun _ ↦ le_rfl, fun h ↦ by linarith⟩
        obtain ⟨hRH, hEnt⟩ := (hasRHJump_and_kruzkov_iff_admissible ⟨le_rfl, zero_le_one⟩
          ⟨zero_le_one, le_rfl⟩).mpr hadm
        exact ⟨0, 1, ⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, ⟨hlim0L, hlim0R⟩,
          Or.inl (ite_eq_left le_rfl), hRH, hEnt⟩
      · have hS'1 : deriv S 1 = -(1 / 2) * Real.exp 1 + 1 / 2 * Real.exp (-1) := by
          rw [(hS_d 1).deriv]; simp [S', f₂', (zero_lt_one : (0 : ℝ) < 1).not_ge]
        have hS'1_neg : deriv S 1 < 0 := by
          rw [hS'1]; linarith [Real.exp_strictMono (by norm_num : (-1 : ℝ) < 1)]
        have hadm : HasAdmissibleJump 0 1 0 (S 1) (S 1) (deriv S 1) (deriv S 1) := by
          rw [hasAdmissibleJump_iff]
          exact ⟨sub_self _, sub_self _, fun _ ↦ by ring, fun h ↦ by linarith, fun _ ↦ hS'1_neg.le⟩
        obtain ⟨hRH, hEnt⟩ := (hasRHJump_and_kruzkov_iff_admissible ⟨zero_le_one, le_rfl⟩
          ⟨le_rfl, zero_le_one⟩).mpr hadm
        exact ⟨1, 0, ⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩, ⟨hlim1L, hlim1R⟩,
          Or.inl (by simp [σ, (zero_lt_one : (0 : ℝ) < 1).not_ge]), hRH, hEnt⟩
  have hff : IsLeftFarField 0 σ S :=
    ⟨tendsto_const_nhds.congr'
        ((eventually_le_atBot (0 : ℝ)).mono fun _ hx ↦ (ite_eq_left hx).symm),
      tendsto_const_nhds.congr'
        ((eventually_le_atBot (0 : ℝ)).mono fun _ hx ↦ (ite_eq_left hx).symm),
      tendsto_const_nhds.congr' ((eventually_le_atBot (0 : ℝ)).mono fun x hx ↦ by
        rw [(hS_d x).deriv]; exact (ite_eq_left hx).symm)⟩
  refine ⟨σ, S, htw, hff, ⟨⟨le_rfl, zero_le_one⟩, htw, Or.inl hff⟩,
    fun hct ↦ by
      have h0 := tendsto_nhds_unique (hct.tendsto.mono_left nhdsWithin_le_nhds) hlim0L
      have h1 := tendsto_nhds_unique (hct.tendsto.mono_left nhdsWithin_le_nhds) hlim0R
      linarith,
    fun hct ↦ by
      have h0 := tendsto_nhds_unique (hct.tendsto.mono_left nhdsWithin_le_nhds) hlim1L
      have h1 := tendsto_nhds_unique (hct.tendsto.mono_left nhdsWithin_le_nhds) hlim1R
      linarith,
    fun _ hx ↦ ⟨ite_eq_left hx, ite_eq_left hx⟩,
    fun _ hx ↦ by simp [σ, hx.1.not_ge, hx.2],
    fun _ hx ↦ by simp [σ, (zero_lt_one.trans hx).not_ge, hx.not_ge]⟩

/-- Genuine admissible two-jump stationary wave with non-vacuum left far field
$\sigma_\infty \in (0, 1)$ starting with Type III $\to$ Type I $\to$ Type II (jumps at $x_0 = 0$
and $x_1 = 1$), refuting the single-jump exclusion in Section 5.2 Case 1 (`main.tex` L2200) under
the distributional entropy inequality `(2.4)`:
- $\sigma(x) = \sigma_\infty$ for $x \le 0$, $\sigma(x) = 0$ for $x \in (0, 1]$, and
  $\sigma(x) = 1$ for $x > 1$;
- $S(x) = \sigma_\infty$ for $x \le 0$, $S(x) = \frac{\sigma_\infty}{2}(e^x + e^{-x})$ for
  $x \in (0, 1]$, and $S(x) = 1 + c_1 e^x + d_1 e^{-x}$ for $x > 1$ with
  $c_1 = \frac{\sigma_\infty - e^{-1}}{2}$, $d_1 = \frac{\sigma_\infty - e}{2}$.
At $x_0 = 0$, $\sigma$ jumps $\sigma_\infty \to 0$ with $S'(0) = 0 \le 0$; at $x_1 = 1$,
$\sigma$ jumps $0 \to 1$ with $S'(1) = \frac{\sigma_\infty}{2}(e - e^{-1}) > 0$. -/
theorem counterexample_stationary_two_jump_nonvacuum_typeI {σ_inf : ℝ}
    (hσ : σ_inf ∈ Ioo (0 : ℝ) 1) :
    ∃ σ S : ℝ → ℝ,
      IsEntropyTravelingWave 0 {0, 1} σ S ∧
      IsLeftFarField σ_inf σ S ∧
      IsOneSidedTravelingSemiWave 0 σ_inf {0, 1} σ S ∧
      ¬ ContinuousAt σ 0 ∧ ¬ ContinuousAt σ 1 ∧
      (∀ x ≤ 0, σ x = σ_inf ∧ S x = σ_inf) ∧
      (∀ x ∈ Ioc (0 : ℝ) 1, σ x = 0) ∧
      (∀ x > 1, σ x = 1) := by
  let c₁ : ℝ := (σ_inf - Real.exp (-1)) / 2
  let d₁ : ℝ := (σ_inf - Real.exp 1) / 2
  let σ : ℝ → ℝ := fun x ↦ if x ≤ 0 then σ_inf else if x ≤ 1 then 0 else 1
  let f₂ : ℝ → ℝ := fun x ↦ (σ_inf / 2) * Real.exp x + (σ_inf / 2) * Real.exp (-x)
  let f₂' : ℝ → ℝ := fun x ↦ (σ_inf / 2) * Real.exp x - (σ_inf / 2) * Real.exp (-x)
  let f₃ : ℝ → ℝ := fun x ↦ 1 + c₁ * Real.exp x + d₁ * Real.exp (-x)
  let f₃' : ℝ → ℝ := fun x ↦ c₁ * Real.exp x - d₁ * Real.exp (-x)
  let S : ℝ → ℝ := fun x ↦ if x ≤ 0 then σ_inf else if x ≤ 1 then f₂ x else f₃ x
  let S' : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else if x ≤ 1 then f₂' x else f₃' x
  have hexp1 : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hf₂_d : ∀ x, HasDerivAt f₂ (f₂' x) x := fun x ↦ by
    have hn : HasDerivAt (fun y ↦ Real.exp (-y)) (-Real.exp (-x)) x :=
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
    exact (((Real.hasDerivAt_exp x).const_mul (σ_inf / 2)).add
      (hn.const_mul (σ_inf / 2))).congr_deriv (by dsimp [f₂']; ring)
  have hf₃_d : ∀ x, HasDerivAt f₃ (f₃' x) x := fun x ↦ by
    have hn : HasDerivAt (fun y ↦ Real.exp (-y)) (-Real.exp (-x)) x :=
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
    exact (((hasDerivAt_const x (1 : ℝ)).add ((Real.hasDerivAt_exp x).const_mul c₁)).add
      (hn.const_mul d₁)).congr_deriv (by dsimp [f₃']; ring)
  have hf₂_0 : f₂ 0 = σ_inf := by simp [f₂]
  have hf₂'_0 : f₂' 0 = 0 := by simp [f₂']
  have hf₂₃_1 : f₂ 1 = f₃ 1 := by
    dsimp [f₂, f₃, c₁, d₁]; linear_combination hexp1
  have hf₂₃'_1 : f₂' 1 = f₃' 1 := by
    dsimp [f₂', f₃', c₁, d₁]; linarith
  have hS_d : ∀ x, HasDerivAt S (S' x) x := fun x ↦ by
    rcases lt_trichotomy x 0 with h0 | rfl | h0
    · rw [show S' x = 0 from ite_eq_left h0.le]
      exact (hasDerivAt_const x σ_inf).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds h0) fun _ hy ↦ ite_eq_left hy.le)
    · rw [show S' 0 = 0 from ite_eq_left le_rfl]
      have hL : HasDerivWithinAt S 0 (Iic 0) 0 :=
        (hasDerivAt_const 0 σ_inf).hasDerivWithinAt.congr (fun _ hy ↦ ite_eq_left hy)
          (ite_eq_left le_rfl)
      have hR : HasDerivWithinAt S 0 (Ici 0) 0 :=
        (hf₂'_0 ▸ (hf₂_d 0).hasDerivWithinAt).congr_of_eventuallyEq
          (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))) fun y hy ↦ by
            rcases eq_or_lt_of_le hy.1 with rfl | hgt
            · simp [S, hf₂_0]
            · simp [S, hgt.not_ge, hy.2.le]) (by simp [S, hf₂_0])
      simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hL.union hR
    · rcases lt_trichotomy x 1 with h1 | rfl | h1
      · rw [show S' x = f₂' x from by simp [S', h0.not_ge, h1.le]]
        exact (hf₂_d x).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioo_mem_nhds h0 h1) fun _ hy ↦ by
            simp [S, hy.1.not_ge, hy.2.le])
      · rw [show S' 1 = f₂' 1 from by simp [S', (zero_lt_one : (0 : ℝ) < 1).not_ge]]
        have hL : HasDerivWithinAt S (f₂' 1) (Iic 1) 1 :=
          (hf₂_d 1).hasDerivWithinAt.congr_of_eventuallyEq
            (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin
              (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one))) fun y hy ↦ by
              simp [S, hy.2.not_ge, mem_Iic.mp hy.1])
            (by simp [S, (zero_lt_one : (0 : ℝ) < 1).not_ge])
        have hR : HasDerivWithinAt S (f₂' 1) (Ici 1) 1 :=
          (hf₂₃'_1 ▸ (hf₃_d 1).hasDerivWithinAt).congr (fun y hy ↦ by
            rcases eq_or_lt_of_le hy with rfl | hgt
            · simp [S, (zero_lt_one : (0 : ℝ) < 1).not_ge, hf₂₃_1]
            · simp [S, (zero_lt_one.trans hgt).not_ge, hgt.not_ge])
            (by simp [S, (zero_lt_one : (0 : ℝ) < 1).not_ge, hf₂₃_1])
        simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hL.union hR
      · rw [show S' x = f₃' x from by simp [S', (zero_lt_one.trans h1).not_ge, h1.not_ge]]
        exact (hf₃_d x).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioi_mem_nhds h1) fun _ hy ↦ by
            simp [S, (zero_lt_one.trans hy).not_ge, hy.not_ge])
  have hS_c1 : ContDiff ℝ 1 S := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hS_d x).differentiableAt, ?_⟩
    rw [show deriv S = S' from funext fun x ↦ (hS_d x).deriv]
    have hf₂'_c : Continuous f₂' := (continuous_const.mul Real.continuous_exp).sub
      (continuous_const.mul (Real.continuous_exp.comp continuous_neg))
    have hf₃'_c : Continuous f₃' := (continuous_const.mul Real.continuous_exp).sub
      (continuous_const.mul (Real.continuous_exp.comp continuous_neg))
    have hmid : Continuous (fun x ↦ if x ≤ 1 then f₂' x else f₃' x) :=
      hf₂'_c.if_le hf₃'_c continuous_id continuous_const fun _ hx ↦ hx ▸ hf₂₃'_1
    exact continuous_const.if_le hmid continuous_id continuous_const fun _ hx ↦ by
      simp [hx, hf₂'_0]
  have hflux0 : (fun y ↦ -0 * σ y + logisticFlux (σ y) * deriv S y) = fun _ ↦ 0 :=
    funext fun y ↦ by
      rw [(hS_d y).deriv]; dsimp [σ, S']
      split_ifs <;> simp
  have hlim0L : Tendsto σ (𝓝[<] 0) (𝓝 σ_inf) := tendsto_const_nhds.congr'
    (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hy ↦ (ite_eq_left hy.le).symm)
  have hlim0R : Tendsto σ (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds.congr'
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun _ hy ↦ by
      simp [σ, hy.1.not_ge, hy.2.le])
  have hlim1L : Tendsto σ (𝓝[<] 1) (𝓝 0) := tendsto_const_nhds.congr'
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun _ hy ↦ by
      simp [σ, hy.1.not_ge, hy.2.le])
  have hlim1R : Tendsto σ (𝓝[>] 1) (𝓝 1) := tendsto_const_nhds.congr'
    (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hy ↦ by
      simp [σ, (zero_lt_one.trans hy).not_ge, hy.not_ge])
  have htw : IsEntropyTravelingWave 0 {0, 1} σ S := by
    refine ⟨fun x ↦ by
        dsimp [σ]; split_ifs
        · exact ⟨hσ.1.le, hσ.2.le⟩
        · exact ⟨le_rfl, zero_le_one⟩
        · exact ⟨zero_le_one, le_rfl⟩,
      hS_c1, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hne0 : x ≠ 0 := fun h ↦ hx (by simp [h])
      have hne1 : x ≠ 1 := fun h ↦ hx (by simp [h])
      have hfl : HasDerivAt (fun y ↦ -0 * σ y + logisticFlux (σ y) * deriv S y) 0 x := by
        rw [hflux0]; exact hasDerivAt_const x 0
      rcases lt_or_gt_of_ne hne0 with h0 | h0
      · refine ⟨(differentiableAt_const σ_inf).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Iio_mem_nhds h0) fun _ hy ↦ ite_eq_left hy.le), hfl, ?_⟩
        simp only [S, σ, ite_eq_left h0.le, sub_self]
        exact (hasDerivAt_const x 0).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Iio_mem_nhds h0) fun y hy ↦ by
            rw [(hS_d y).deriv]; exact ite_eq_left hy.le)
      · rcases lt_or_gt_of_ne hne1 with h1 | h1
        · refine ⟨(differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
              (Filter.eventually_of_mem (Ioo_mem_nhds h0 h1) fun _ hy ↦ by
                simp [σ, hy.1.not_ge, hy.2.le]), hfl, ?_⟩
          simp only [S, σ, ite_eq_right h0.not_ge, ite_eq_left h1.le, sub_zero]
          have hn : HasDerivAt (fun y ↦ Real.exp (-y)) (-Real.exp (-x)) x :=
            ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
          exact ((((Real.hasDerivAt_exp x).const_mul (σ_inf / 2)).sub
            (hn.const_mul (σ_inf / 2))).congr_deriv (by dsimp [f₂]; ring)).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Ioo_mem_nhds h0 h1) fun y hy ↦ by
              rw [(hS_d y).deriv]; simp [S', f₂', hy.1.not_ge, hy.2.le])
        · refine ⟨(differentiableAt_const (1 : ℝ)).congr_of_eventuallyEq
              (Filter.eventually_of_mem (Ioi_mem_nhds h1) fun _ hy ↦ by
                simp [σ, (zero_lt_one.trans hy).not_ge, hy.not_ge]), hfl, ?_⟩
          simp only [S, σ, ite_eq_right h0.not_ge, ite_eq_right h1.not_ge]
          have hn : HasDerivAt (fun y ↦ Real.exp (-y)) (-Real.exp (-x)) x :=
            ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
          exact ((((Real.hasDerivAt_exp x).const_mul c₁).sub
            (hn.const_mul d₁)).congr_deriv (by dsimp [f₃]; ring)).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Ioi_mem_nhds h1) fun y hy ↦ by
              rw [(hS_d y).deriv]; simp [S', f₃', (zero_lt_one.trans hy).not_ge, hy.not_ge])
    · rcases hx with rfl | rfl
      · have hS'0 : deriv S 0 = 0 := by rw [(hS_d 0).deriv]; exact ite_eq_left le_rfl
        have hadm : HasAdmissibleJump 0 σ_inf 0 (S 0) (S 0) (deriv S 0) (deriv S 0) := by
          rw [hasAdmissibleJump_iff, hS'0]
          exact ⟨sub_self _, sub_self _, fun _ ↦ by ring,
            fun h ↦ by linarith [hσ.1], fun _ ↦ le_rfl⟩
        obtain ⟨hRH, hEnt⟩ := (hasRHJump_and_kruzkov_iff_admissible ⟨hσ.1.le, hσ.2.le⟩
          ⟨le_rfl, zero_le_one⟩).mpr hadm
        exact ⟨σ_inf, 0, ⟨hσ.1.le, hσ.2.le⟩, ⟨le_rfl, zero_le_one⟩, ⟨hlim0L, hlim0R⟩,
          Or.inl (ite_eq_left le_rfl), hRH, hEnt⟩
      · have hS'1 : deriv S 1 = (σ_inf / 2) * Real.exp 1 - (σ_inf / 2) * Real.exp (-1) := by
          rw [(hS_d 1).deriv]; simp [S', f₂', (zero_lt_one : (0 : ℝ) < 1).not_ge]
        have hS'1_pos : 0 < deriv S 1 := by
          rw [hS'1]
          have hexp_lt := Real.exp_strictMono (by norm_num : (-1 : ℝ) < 1)
          nlinarith [hσ.1]
        have hadm : HasAdmissibleJump 0 0 1 (S 1) (S 1) (deriv S 1) (deriv S 1) := by
          rw [hasAdmissibleJump_iff]
          exact ⟨sub_self _, sub_self _, fun _ ↦ by ring, fun _ ↦ hS'1_pos.le, fun h ↦ by linarith⟩
        obtain ⟨hRH, hEnt⟩ := (hasRHJump_and_kruzkov_iff_admissible ⟨le_rfl, zero_le_one⟩
          ⟨zero_le_one, le_rfl⟩).mpr hadm
        exact ⟨0, 1, ⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, ⟨hlim1L, hlim1R⟩,
          Or.inl (by simp [σ, (zero_lt_one : (0 : ℝ) < 1).not_ge]), hRH, hEnt⟩
  have hff : IsLeftFarField σ_inf σ S :=
    ⟨tendsto_const_nhds.congr'
        ((eventually_le_atBot (0 : ℝ)).mono fun _ hx ↦ (ite_eq_left hx).symm),
      tendsto_const_nhds.congr'
        ((eventually_le_atBot (0 : ℝ)).mono fun _ hx ↦ (ite_eq_left hx).symm),
      tendsto_const_nhds.congr' ((eventually_le_atBot (0 : ℝ)).mono fun x hx ↦ by
        rw [(hS_d x).deriv]; exact (ite_eq_left hx).symm)⟩
  refine ⟨σ, S, htw, hff, ⟨⟨hσ.1.le, hσ.2.le⟩, htw, Or.inl hff⟩,
    fun hct ↦ by
      have h0 := tendsto_nhds_unique (hct.tendsto.mono_left nhdsWithin_le_nhds) hlim0L
      have h1 := tendsto_nhds_unique (hct.tendsto.mono_left nhdsWithin_le_nhds) hlim0R
      linarith [hσ.1],
    fun hct ↦ by
      have h0 := tendsto_nhds_unique (hct.tendsto.mono_left nhdsWithin_le_nhds) hlim1L
      have h1 := tendsto_nhds_unique (hct.tendsto.mono_left nhdsWithin_le_nhds) hlim1R
      linarith,
    fun _ hx ↦ ⟨ite_eq_left hx, ite_eq_left hx⟩,
    fun _ hx ↦ by simp [σ, hx.1.not_ge, hx.2],
    fun _ hx ↦ by simp [σ, (zero_lt_one.trans hx).not_ge, hx.not_ge]⟩

/-- Genuine admissible two-jump stationary wave with non-vacuum left far field
$\sigma_\infty \in (0, 1)$ starting with Type III $\to$ Type II $\to$ Type I (jumps at $x_0 = 0$
and $x_1 = 1$), refuting the single-jump exclusion in Section 5.2 Case 2 (`main.tex` L2280) under
the distributional entropy inequality `(2.4)`. Obtained directly from
`counterexample_stationary_two_jump_nonvacuum_typeI` at $1 - \sigma_\infty$ via the saturation
complement symmetry `IsEntropyTravelingWave.complement`. -/
theorem counterexample_stationary_two_jump_nonvacuum_typeII {σ_inf : ℝ}
    (hσ : σ_inf ∈ Ioo (0 : ℝ) 1) :
    ∃ σ S : ℝ → ℝ,
      IsEntropyTravelingWave 0 {0, 1} σ S ∧
      IsLeftFarField σ_inf σ S ∧
      IsOneSidedTravelingSemiWave 0 σ_inf {0, 1} σ S ∧
      ¬ ContinuousAt σ 0 ∧ ¬ ContinuousAt σ 1 ∧
      (∀ x ≤ 0, σ x = σ_inf ∧ S x = σ_inf) ∧
      (∀ x ∈ Ioc (0 : ℝ) 1, σ x = 1) ∧
      (∀ x > 1, σ x = 0) := by
  have hσ' : 1 - σ_inf ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hσ.2, sub_lt_self 1 hσ.1⟩
  obtain ⟨σ₀, S₀, htw₀, hff₀, _, hnot0, hnot1, hle, hmid, hgt⟩ :=
    counterexample_stationary_two_jump_nonvacuum_typeI hσ'
  let σ := (complementProfile σ₀ S₀).1
  let S := (complementProfile σ₀ S₀).2
  have htw : IsEntropyTravelingWave 0 {0, 1} σ S := htw₀.complement
  have hff : IsLeftFarField σ_inf σ S := by
    have h := hff₀.complement htw₀.2.1
    rwa [sub_sub_cancel] at h
  refine ⟨σ, S, htw, hff, ⟨⟨hσ.1.le, hσ.2.le⟩, htw, Or.inl hff⟩,
    fun hct ↦ hnot0 (by
      have hsub : ContinuousAt (fun x ↦ 1 - (1 - σ₀ x)) 0 := continuousAt_const.sub hct
      simpa only [sub_sub_cancel] using hsub),
    fun hct ↦ hnot1 (by
      have hsub : ContinuousAt (fun x ↦ 1 - (1 - σ₀ x)) 1 := continuousAt_const.sub hct
      simpa only [sub_sub_cancel] using hsub),
    fun x hx ↦ ⟨by simp [σ, (hle x hx).1], by simp [S, (hle x hx).2]⟩,
    fun x hx ↦ by simp [σ, hmid x hx],
    fun x hx ↦ by simp [σ, hgt x hx]⟩

/-- Direct counterexample to Proposition `prop:rg-jump-tw` (`main.tex` L1803–L1809) under the
distributional entropy inequality `(2.4)`: for any $c > 0$, no finite-jump entropy traveling wave
with vacuum left far field can jump downward from a positive density $\sigma(\xi_1^-) > 0$ to
vacuum $\sigma(\xi_1^+) = 0$. -/
theorem counterexample_prop_rg_jump_tw_rarefaction {c : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (hc : 0 < c) (htw : IsEntropyTravelingWave c J σ S) (hJ : J.Finite)
    (hff : IsLeftFarField 0 σ S) {ξ₁ σMinus : ℝ}
    (hlim : HasOneSidedLimits σ ξ₁ σMinus 0) (hpos : 0 < σMinus) : False :=
  no_active_to_vacuum_jump_of_pos hc htw hJ hff hlim hpos

/-- Direct counterexample to Proposition `prop:lg-jump-tw` (`main.tex` L2013–L2020) under the
distributional entropy inequality `(2.4)`: for any $c < 0$, no finite-jump entropy traveling wave
with vacuum left far field can jump upward from vacuum $\sigma(\xi_0^-) = 0$ to a positive density
$\sigma(\xi_0^+) > 0$. -/
theorem counterexample_prop_lg_jump_tw_rarefaction {c : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (hc : c < 0) (htw : IsEntropyTravelingWave c J σ S) (hJ : J.Finite)
    (hff : IsLeftFarField 0 σ S) {ξ₀ σPlus : ℝ}
    (hlim : HasOneSidedLimits σ ξ₀ 0 σPlus) (hpos : 0 < σPlus) : False :=
  no_vacuum_to_active_jump_of_neg hc htw hJ hff hlim hpos

end Papers.arxiv_2608_12226
