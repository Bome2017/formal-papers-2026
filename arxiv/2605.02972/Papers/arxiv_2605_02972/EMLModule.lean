module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Erez, "Non-Monotone Response Modules
   and Cascades from the EML Operator for Reduced Models of Biological Dynamics",
   arXiv:2605.02972, https://arxiv.org/abs/2605.02972. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# EML Operator, Activation-Suppression Modules, and Hill Comparators

Formalizes the elementary EML binary operator, the one-gate and centered EML
activation-suppression modules, the monotone recruitment input, the Hill static response, and the
depth-one structural asymmetry between single Hill blocks and EML gates.

## Main declarations

- `Papers.arxiv_2605_02972.eml`: EML binary operator $\mathrm{eml}(x, y) = \exp(x) - \ln(y)$
  with elementary algebraic identities.
- `Papers.arxiv_2605_02972.oneGateM`, `Papers.arxiv_2605_02972.oneGateMOpt`:
  one-gate module $M_1(R) = R^\alpha - \beta R$, its unique global maximizer
  $R_* = (\alpha/\beta)^{1/(1-\alpha)}$ on $[0, \infty)$ for $0 < \alpha < 1$, $\beta > 0$,
  first and second derivatives, strict concavity, and decay to $-\infty$.
- `Papers.arxiv_2605_02972.centeredGate`, `Papers.arxiv_2605_02972.centeredGateOpt`:
  centered EML gate $G_{a,b,c}(x) = (c + x)^a - bx - c^a$ with zero baseline at $x = 0$,
  unimodality on $[-c, \infty)$, strict concavity, and non-monotonicity on $[0, \infty)$.
- `Papers.arxiv_2605_02972.recruitmentInput`, `Papers.arxiv_2605_02972.hillStatic`:
  monotone recruitment input $R(t) = R_\infty (1 - e^{-k_R t})$ and Hill comparator
  $H(R) = A R^h / (K_d^h + R^h)$, together with the depth-one asymmetry theorems showing that
  single Hill blocks cannot rise and then fall under monotone input, whereas single EML gates and
  differences of two Hill blocks can.

## Source correspondence

From `main.tex`:

- Section 1, Eq. (1): `eml` and algebraic identities.
- Section 1, Eq. (2) and Appendix A: `oneGateM`, `eml_oneGateM`,
  `oneGateMOpt`, `hasDerivAt_oneGateM`, `hasDerivAt_oneGateM_deriv`, `deriv_oneGateM_eq_zero_iff`,
  unimodality, global maximizer, and `strictConcaveOn_oneGateM`.
- Section 2, Eq. (4): `recruitmentInput` and monotonicity/limit properties.
- Section 2.1, Eq. (6) and Section 2.5, Eq. (22): `centeredGate`, `eml_centeredGate`,
  `centeredGate_zero`, `centeredGateOpt`, and non-monotonicity on $[0, \infty)$.
- Section 2.1, Eq. (11) and depth-one structural asymmetry: `hillStatic`,
  `monotoneOn_hillStatic_comp`, `antitoneOn_hillStatic_comp`, `hillStatic_comp_no_rise_then_fall`,
  `centeredGate_comp_recruitment_rise_then_fall`, and `hill_diff_rise_then_fall`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2605_02972

/-! ### EML binary operator -/

/-- The elementary binary EML operator `eml x y = Real.exp x - Real.log y`. -/
noncomputable def eml (x y : ℝ) : ℝ :=
  Real.exp x - Real.log y

theorem eml_def (x y : ℝ) : eml x y = Real.exp x - Real.log y :=
  rfl

@[simp, grind =]
theorem eml_apply (x y : ℝ) : eml x y = Real.exp x - Real.log y :=
  rfl

/-- On positive `x`, `eml (Real.log x) (Real.exp y)` recovers subtraction `x - y`. -/
theorem eml_log_exp {x : ℝ} (hx : 0 < x) (y : ℝ) :
    eml (Real.log x) (Real.exp y) = x - y := by
  rw [eml_def, Real.exp_log hx, Real.log_exp]

/-- Evaluating `eml` with right argument `1` yields `Real.exp x`. -/
theorem eml_one_right (x : ℝ) : eml x 1 = Real.exp x := by
  rw [eml_def, Real.log_one, sub_zero]

/-- Evaluating `eml` with left argument `0` yields `1 - Real.log y`. -/
theorem eml_zero_left (y : ℝ) : eml 0 y = 1 - Real.log y := by
  rw [eml_def, Real.exp_zero]

/-- Evaluating `eml` at `(0, 1)` yields `1`. -/
theorem eml_zero_one : eml 0 1 = 1 := by
  rw [eml_one_right, Real.exp_zero]

/-- Additive splitting of `eml` on `Real.exp` inputs. -/
theorem eml_exp_add (x y u v : ℝ) :
    eml (x + y) (Real.exp (u + v)) = Real.exp x * Real.exp y - (u + v) := by
  rw [eml_def, Real.exp_add, Real.log_exp]

/-- Multiplicative-to-additive conversion in the second argument for positive `y, z`. -/
theorem eml_mul_right {y z : ℝ} (hy : 0 < y) (hz : 0 < z) (x : ℝ) :
    eml x (y * z) = Real.exp x - (Real.log y + Real.log z) := by
  rw [eml_def, Real.log_mul hy.ne' hz.ne']

/-! ### One-gate EML activation-suppression module -/

/-- One-gate EML activation-suppression module `M₁(R) = R ^ α - β * R`. -/
noncomputable def oneGateM (α β R : ℝ) : ℝ :=
  R ^ α - β * R

theorem oneGateM_def (α β R : ℝ) : oneGateM α β R = R ^ α - β * R :=
  rfl

@[simp, grind =]
theorem oneGateM_apply (α β R : ℝ) : oneGateM α β R = R ^ α - β * R :=
  rfl

/-- Optimal input `R_* = (α / β) ^ (1 / (1 - α))` maximizing the one-gate module. -/
noncomputable def oneGateMOpt (α β : ℝ) : ℝ :=
  (α / β) ^ (1 / (1 - α))

theorem oneGateMOpt_def (α β : ℝ) : oneGateMOpt α β = (α / β) ^ (1 / (1 - α)) :=
  rfl

@[simp, grind =]
theorem oneGateMOpt_apply (α β : ℝ) : oneGateMOpt α β = (α / β) ^ (1 / (1 - α)) :=
  rfl

/-- At `R = 0` with `α ≠ 0`, `oneGateM α β 0 = 0`. -/
theorem oneGateM_zero {α : ℝ} (hα : α ≠ 0) (β : ℝ) : oneGateM α β 0 = 0 := by
  rw [oneGateM_def, Real.zero_rpow hα, mul_zero, sub_zero]

/-- For `0 < R`, `eml (α * Real.log R) (Real.exp (β * R))` equals `oneGateM α β R`. -/
theorem eml_oneGateM {R : ℝ} (hR : 0 < R) (α β : ℝ) :
    eml (α * Real.log R) (Real.exp (β * R)) = oneGateM α β R := by
  rw [eml_def, oneGateM_def, mul_comm α (Real.log R), ← Real.rpow_def_of_pos hR, Real.log_exp]

/-- At `R = 0` with `0 < α`, the EML representation evaluates to `1` while `oneGateM α β 0 = 0`,
showing that the domain restriction `0 < R` in `eml_oneGateM` is sharp. -/
theorem eml_oneGateM_zero_ne {α : ℝ} (hα : 0 < α) (β : ℝ) :
    eml (α * Real.log 0) (Real.exp (β * 0)) ≠ oneGateM α β 0 := by
  rw [eml_def, Real.log_zero, mul_zero, Real.exp_zero, mul_zero, Real.exp_zero, Real.log_one,
    sub_zero, oneGateM_zero hα.ne']
  exact one_ne_zero

/-- Positivity of the optimal input `oneGateMOpt α β` for `0 < α` and `0 < β`. -/
theorem oneGateMOpt_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : 0 < oneGateMOpt α β := by
  rw [oneGateMOpt_def]
  exact Real.rpow_pos_of_pos (div_pos hα hβ) _

/-- First derivative of `oneGateM α β` at `R > 0`. -/
theorem hasDerivAt_oneGateM (α β : ℝ) {R : ℝ} (hR : 0 < R) :
    HasDerivAt (oneGateM α β) (α * R ^ (α - 1) - β) R := by
  have hrpow : HasDerivAt (fun r : ℝ ↦ r ^ α) (α * R ^ (α - 1)) R := by
    simpa only [mul_one] using Real.hasDerivAt_rpow_const (p := α) (Or.inl hR.ne')
  have hlin : HasDerivAt (fun r : ℝ ↦ β * r) β R := by
    simpa only [mul_one] using (hasDerivAt_id' R).const_mul β
  exact (hrpow.sub hlin).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

/-- Derivative of the derivative expression `r ↦ α * r ^ (α - 1) - β` at `R > 0`. -/
theorem hasDerivAt_oneGateM_deriv (α β : ℝ) {R : ℝ} (hR : 0 < R) :
    HasDerivAt (fun r : ℝ ↦ α * r ^ (α - 1) - β) (α * (α - 1) * R ^ (α - 2)) R := by
  have hrpow : HasDerivAt (fun r : ℝ ↦ r ^ (α - 1)) ((α - 1) * R ^ (α - 1 - 1)) R := by
    simpa only [mul_one] using Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hR.ne')
  have hmul : HasDerivAt (fun r : ℝ ↦ α * r ^ (α - 1)) (α * ((α - 1) * R ^ (α - 2))) R := by
    convert hrpow.const_mul α using 2
    ring_nf
  simpa only [mul_assoc] using hmul.sub_const β

/-- Second derivative of `oneGateM α β` via `deriv` at `R > 0`. -/
theorem hasDerivAt_deriv_oneGateM (α β : ℝ) {R : ℝ} (hR : 0 < R) :
    HasDerivAt (deriv (oneGateM α β)) (α * (α - 1) * R ^ (α - 2)) R := by
  have heq : deriv (oneGateM α β) =ᶠ[𝓝 R] fun r : ℝ ↦ α * r ^ (α - 1) - β := by
    filter_upwards [isOpen_Ioi.mem_nhds hR] with r hr
    exact (hasDerivAt_oneGateM α β hr).deriv
  exact (hasDerivAt_oneGateM_deriv α β hR).congr_of_eventuallyEq heq

/-- The second derivative of `oneGateM α β` is strictly negative for `0 < α < 1` and `0 < R`. -/
theorem oneGateM_deriv2_neg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {R : ℝ} (hR : 0 < R) :
    α * (α - 1) * R ^ (α - 2) < 0 := by
  have h1 : α - 1 < 0 := sub_neg.mpr hα1
  have h2 : α * (α - 1) < 0 := mul_neg_of_pos_of_neg hα0 h1
  have h3 : 0 < R ^ (α - 2) := Real.rpow_pos_of_pos hR _
  exact mul_neg_of_neg_of_pos h2 h3

/-- Value of `(oneGateMOpt α β) ^ (α - 1)` is `β / α`. -/
private theorem oneGateMOpt_rpow_sub_one {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    (oneGateMOpt α β) ^ (α - 1) = β / α := by
  have hdiv : 0 < α / β := div_pos hα0 hβ
  have hne : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  rw [oneGateMOpt_def, ← Real.rpow_mul hdiv.le]
  have hexp : (1 / (1 - α)) * (α - 1) = -1 := by
    field_simp
    ring
  rw [hexp, Real.rpow_neg_one, inv_div]

/-- Critical-point characterization: for `0 < α < 1`, `0 < β`, and `0 < R`, the derivative of
`oneGateM α β` vanishes at `R` if and only if `R = oneGateMOpt α β`. -/
theorem deriv_oneGateM_eq_zero_iff {α β R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hR : 0 < R) :
    α * R ^ (α - 1) - β = 0 ↔ R = oneGateMOpt α β := by
  have hopt_pos : 0 < oneGateMOpt α β := oneGateMOpt_pos hα0 hβ
  have hopt_pow : (oneGateMOpt α β) ^ (α - 1) = β / α :=
    oneGateMOpt_rpow_sub_one hα0 hα1 hβ
  have hne : α - 1 ≠ 0 := (sub_neg.mpr hα1).ne
  constructor
  · intro h
    have h1 : R ^ (α - 1) = β / α := by
      have : α * R ^ (α - 1) = β := sub_eq_zero.mp h
      exact (eq_div_iff hα0.ne').mpr (by linarith)
    rw [← hopt_pow] at h1
    exact (Real.rpow_left_inj hR.le hopt_pos.le hne).mp h1
  · intro h
    rw [h, hopt_pow]
    field_simp [hα0.ne']
    ring

/-- The derivative of `oneGateM α β` is strictly positive on `(0, oneGateMOpt α β)`. -/
theorem deriv_oneGateM_pos {α β R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hR0 : 0 < R) (hR : R < oneGateMOpt α β) :
    0 < α * R ^ (α - 1) - β := by
  have hopt_pow : (oneGateMOpt α β) ^ (α - 1) = β / α :=
    oneGateMOpt_rpow_sub_one hα0 hα1 hβ
  have hrpow : (oneGateMOpt α β) ^ (α - 1) < R ^ (α - 1) :=
    Real.rpow_lt_rpow_of_neg hR0 hR (sub_neg.mpr hα1)
  rw [hopt_pow] at hrpow
  have hmul : α * (β / α) < α * R ^ (α - 1) := mul_lt_mul_of_pos_left hrpow hα0
  have hsimp : α * (β / α) = β := by field_simp [hα0.ne']
  linarith

/-- The derivative of `oneGateM α β` is strictly negative on `(oneGateMOpt α β, ∞)`. -/
theorem deriv_oneGateM_neg {α β R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hR : oneGateMOpt α β < R) :
    α * R ^ (α - 1) - β < 0 := by
  have hopt_pos : 0 < oneGateMOpt α β := oneGateMOpt_pos hα0 hβ
  have hopt_pow : (oneGateMOpt α β) ^ (α - 1) = β / α :=
    oneGateMOpt_rpow_sub_one hα0 hα1 hβ
  have hrpow : R ^ (α - 1) < (oneGateMOpt α β) ^ (α - 1) :=
    Real.rpow_lt_rpow_of_neg hopt_pos hR (sub_neg.mpr hα1)
  rw [hopt_pow] at hrpow
  have hmul : α * R ^ (α - 1) < α * (β / α) := mul_lt_mul_of_pos_left hrpow hα0
  have hsimp : α * (β / α) = β := by field_simp [hα0.ne']
  linarith

/-- Continuity of `oneGateM α β` on `ℝ` when `0 ≤ α`. -/
theorem continuous_oneGateM {α : ℝ} (hα : 0 ≤ α) (β : ℝ) : Continuous (oneGateM α β) := by
  have hfun : oneGateM α β = fun R : ℝ ↦ R ^ α - β * R := rfl
  rw [hfun]
  exact (Real.continuous_rpow_const hα).sub (continuous_const.mul continuous_id)

/-- `oneGateM α β` is strictly increasing on `(0, oneGateMOpt α β]`. -/
theorem strictMonoOn_oneGateM_Ioc {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    StrictMonoOn (oneGateM α β) (Ioc 0 (oneGateMOpt α β)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioc 0 (oneGateMOpt α β))
    (f' := fun r ↦ α * r ^ (α - 1) - β)
    (continuous_oneGateM hα0.le β).continuousOn ?_ ?_
  · intro x hx
    rw [interior_Ioc] at hx
    exact (hasDerivAt_oneGateM α β hx.1).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    exact deriv_oneGateM_pos hα0 hα1 hβ hx.1 hx.2

/-- `oneGateM α β` is strictly increasing on `[0, oneGateMOpt α β]`. -/
theorem strictMonoOn_oneGateM_Icc {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    StrictMonoOn (oneGateM α β) (Icc 0 (oneGateMOpt α β)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 (oneGateMOpt α β))
    (f' := fun r ↦ α * r ^ (α - 1) - β)
    (continuous_oneGateM hα0.le β).continuousOn ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_oneGateM α β hx.1).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact deriv_oneGateM_pos hα0 hα1 hβ hx.1 hx.2

/-- `oneGateM α β` is strictly decreasing on `[oneGateMOpt α β, ∞)`. -/
theorem strictAntiOn_oneGateM_Ici {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    StrictAntiOn (oneGateM α β) (Ici (oneGateMOpt α β)) := by
  have hopt_pos : 0 < oneGateMOpt α β := oneGateMOpt_pos hα0 hβ
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici (oneGateMOpt α β))
    (f' := fun r ↦ α * r ^ (α - 1) - β)
    (continuous_oneGateM hα0.le β).continuousOn ?_ ?_
  · intro x hx
    rw [interior_Ici] at hx
    exact (hasDerivAt_oneGateM α β (hopt_pos.trans hx)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact deriv_oneGateM_neg hα0 hα1 hβ hx

/-- Global maximum on `[0, ∞)`: `oneGateM α β R ≤ oneGateM α β (oneGateMOpt α β)` for `0 ≤ R`. -/
theorem oneGateM_le_oneGateMOpt {α β R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hR : 0 ≤ R) :
    oneGateM α β R ≤ oneGateM α β (oneGateMOpt α β) := by
  have hopt_pos : 0 < oneGateMOpt α β := oneGateMOpt_pos hα0 hβ
  rcases le_total R (oneGateMOpt α β) with hle | hge
  · exact (strictMonoOn_oneGateM_Icc hα0 hα1 hβ).monotoneOn
      ⟨hR, hle⟩ ⟨hopt_pos.le, le_rfl⟩ hle
  · exact (strictAntiOn_oneGateM_Ici hα0 hα1 hβ).antitoneOn
      (mem_Ici.mpr le_rfl) hge hge

/-- Strict global maximum on `[0, ∞)`: for `0 ≤ R` and `R ≠ oneGateMOpt α β`,
`oneGateM α β R < oneGateM α β (oneGateMOpt α β)`. -/
theorem oneGateM_lt_oneGateMOpt {α β R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hR : 0 ≤ R) (hne : R ≠ oneGateMOpt α β) :
    oneGateM α β R < oneGateM α β (oneGateMOpt α β) := by
  have hopt_pos : 0 < oneGateMOpt α β := oneGateMOpt_pos hα0 hβ
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictMonoOn_oneGateM_Icc hα0 hα1 hβ ⟨hR, hlt.le⟩ ⟨hopt_pos.le, le_rfl⟩ hlt
  · exact strictAntiOn_oneGateM_Ici hα0 hα1 hβ (mem_Ici.mpr le_rfl) hgt.le hgt

/-- The peak value `oneGateM α β (oneGateMOpt α β)` is strictly positive for `0 < α < 1`,
`0 < β`. -/
theorem oneGateMOpt_val_pos {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    0 < oneGateM α β (oneGateMOpt α β) := by
  have h0 : oneGateM α β 0 = 0 := oneGateM_zero hα0.ne' β
  have hopt_pos : 0 < oneGateMOpt α β := oneGateMOpt_pos hα0 hβ
  rw [← h0]
  exact oneGateM_lt_oneGateMOpt hα0 hα1 hβ le_rfl hopt_pos.ne

/-- `oneGateM α β` is strictly concave on `[0, ∞)` for `0 < α < 1`. -/
theorem strictConcaveOn_oneGateM {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (β : ℝ) :
    StrictConcaveOn ℝ (Ici (0 : ℝ)) (oneGateM α β) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ici (0 : ℝ))
    (continuous_oneGateM hα0.le β).continuousOn ?_
  intro x hx
  rw [interior_Ici] at hx
  change deriv (deriv (oneGateM α β)) x < 0
  rw [(hasDerivAt_deriv_oneGateM α β hx).deriv]
  exact oneGateM_deriv2_neg hα0 hα1 hx

/-- Asymptotic decay: `oneGateM α β R → -∞` as `R → +∞` whenever `α < 1` and `0 < β`. -/
theorem oneGateM_tendsto_atTop {α β : ℝ} (hα : α < 1) (hβ : 0 < β) :
    Tendsto (oneGateM α β) atTop atBot := by
  have hpos : 0 < 1 - α := sub_pos.mpr hα
  have hrpow : Tendsto (fun R : ℝ ↦ R ^ (α - 1)) atTop (𝓝 0) := by
    have h := tendsto_rpow_neg_atTop hpos
    simpa only [neg_sub] using h
  have hfac : Tendsto (fun R : ℝ ↦ R ^ (α - 1) - β) atTop (𝓝 (-β)) := by
    simpa only [zero_sub] using hrpow.sub_const β
  have hprod : Tendsto (fun R : ℝ ↦ R * (R ^ (α - 1) - β)) atTop atBot :=
    tendsto_id.atTop_mul_neg (neg_lt_zero.mpr hβ) hfac
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [oneGateM_def, mul_sub]
  have hpow : R * R ^ (α - 1) = R ^ α := by
    calc R * R ^ (α - 1) = R ^ (1 : ℝ) * R ^ (α - 1) := by rw [Real.rpow_one]
      _ = R ^ (1 + (α - 1)) := (Real.rpow_add hR _ _).symm
      _ = R ^ α := by ring_nf
  rw [hpow]
  ring

/-! ### Centered EML gate -/

/-- Centered EML gate `G_{a,b,c}(x) = (c + x) ^ a - b * x - c ^ a`. -/
noncomputable def centeredGate (a b c x : ℝ) : ℝ :=
  (c + x) ^ a - b * x - c ^ a

theorem centeredGate_def (a b c x : ℝ) :
    centeredGate a b c x = (c + x) ^ a - b * x - c ^ a :=
  rfl

@[simp, grind =]
theorem centeredGate_apply (a b c x : ℝ) :
    centeredGate a b c x = (c + x) ^ a - b * x - c ^ a :=
  rfl

/-- Optimal input `x_* = (a / b) ^ (1 / (1 - a)) - c` maximizing `centeredGate a b c`. -/
noncomputable def centeredGateOpt (a b c : ℝ) : ℝ :=
  (a / b) ^ (1 / (1 - a)) - c

theorem centeredGateOpt_def (a b c : ℝ) :
    centeredGateOpt a b c = (a / b) ^ (1 / (1 - a)) - c :=
  rfl

@[simp, grind =]
theorem centeredGateOpt_apply (a b c : ℝ) :
    centeredGateOpt a b c = (a / b) ^ (1 / (1 - a)) - c :=
  rfl

/-- Shift identity relating `centeredGate` to `oneGateM`. -/
theorem centeredGate_eq_oneGateM (a b c x : ℝ) :
    centeredGate a b c x = oneGateM a b (c + x) + (b * c - c ^ a) := by
  rw [centeredGate_def, oneGateM_def]
  ring

/-- Shift identity relating `centeredGateOpt` to `oneGateMOpt`. -/
theorem centeredGateOpt_eq_oneGateMOpt (a b c : ℝ) :
    centeredGateOpt a b c = oneGateMOpt a b - c :=
  rfl

/-- For `0 < c + x`, `eml (a * Real.log (c + x)) (Real.exp (b * x)) - c ^ a` equals
`centeredGate a b c x`. -/
theorem eml_centeredGate {c x : ℝ} (hcx : 0 < c + x) (a b : ℝ) :
    eml (a * Real.log (c + x)) (Real.exp (b * x)) - c ^ a = centeredGate a b c x := by
  rw [eml_def, centeredGate_def, mul_comm a (Real.log (c + x)), ← Real.rpow_def_of_pos hcx,
    Real.log_exp]

/-- Baseline centering: `centeredGate a b c 0 = 0`. -/
theorem centeredGate_zero (a b c : ℝ) : centeredGate a b c 0 = 0 := by
  rw [centeredGate_def, add_zero, mul_zero, sub_zero, sub_self]

/-- First derivative of `centeredGate a b c` at `x` with `0 < c + x`. -/
theorem hasDerivAt_centeredGate (a b c : ℝ) {x : ℝ} (hcx : 0 < c + x) :
    HasDerivAt (centeredGate a b c) (a * (c + x) ^ (a - 1) - b) x := by
  have hshift : HasDerivAt (fun y : ℝ ↦ c + y) 1 x := (hasDerivAt_id' x).const_add c
  have hrpow : HasDerivAt (fun y : ℝ ↦ (c + y) ^ a) (a * (c + x) ^ (a - 1)) x := by
    simpa only [one_mul] using hshift.rpow_const (p := a) (Or.inl hcx.ne')
  have hlin : HasDerivAt (fun y : ℝ ↦ b * y) b x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul b
  exact ((hrpow.sub hlin).sub_const (c ^ a)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

/-- Second derivative of `centeredGate a b c` via the derivative expression at `0 < c + x`. -/
theorem hasDerivAt_centeredGate_deriv (a b c : ℝ) {x : ℝ} (hcx : 0 < c + x) :
    HasDerivAt (fun y : ℝ ↦ a * (c + y) ^ (a - 1) - b)
      (a * (a - 1) * (c + x) ^ (a - 2)) x := by
  have hshift : HasDerivAt (fun y : ℝ ↦ c + y) 1 x := (hasDerivAt_id' x).const_add c
  have hrpow : HasDerivAt (fun y : ℝ ↦ (c + y) ^ (a - 1))
      ((a - 1) * (c + x) ^ (a - 1 - 1)) x := by
    simpa only [one_mul] using hshift.rpow_const (p := a - 1) (Or.inl hcx.ne')
  have hmul : HasDerivAt (fun y : ℝ ↦ a * (c + y) ^ (a - 1))
      (a * ((a - 1) * (c + x) ^ (a - 2))) x := by
    convert hrpow.const_mul a using 2
    ring_nf
  simpa only [mul_assoc] using hmul.sub_const b

/-- `centeredGate a b c` is strictly increasing on `(-c, centeredGateOpt a b c]`. -/
theorem strictMonoOn_centeredGate_Ioc {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (c : ℝ) :
    StrictMonoOn (centeredGate a b c) (Ioc (-c) (centeredGateOpt a b c)) := by
  intro x hx y hy hxy
  rw [centeredGate_eq_oneGateM, centeredGate_eq_oneGateM]
  have hx' : c + x ∈ Ioc 0 (oneGateMOpt a b) := by
    refine ⟨by linarith [hx.1], ?_⟩
    linarith [hx.2, centeredGateOpt_eq_oneGateMOpt a b c]
  have hy' : c + y ∈ Ioc 0 (oneGateMOpt a b) := by
    refine ⟨by linarith [hy.1], ?_⟩
    linarith [hy.2, centeredGateOpt_eq_oneGateMOpt a b c]
  have hlt := strictMonoOn_oneGateM_Ioc ha0 ha1 hb hx' hy' (by linarith)
  linarith

/-- `centeredGate a b c` is strictly increasing on `[-c, centeredGateOpt a b c]`. -/
theorem strictMonoOn_centeredGate_Icc {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (c : ℝ) :
    StrictMonoOn (centeredGate a b c) (Icc (-c) (centeredGateOpt a b c)) := by
  intro x hx y hy hxy
  rw [centeredGate_eq_oneGateM, centeredGate_eq_oneGateM]
  have hx' : c + x ∈ Icc 0 (oneGateMOpt a b) := by
    refine ⟨by linarith [hx.1], ?_⟩
    linarith [hx.2, centeredGateOpt_eq_oneGateMOpt a b c]
  have hy' : c + y ∈ Icc 0 (oneGateMOpt a b) := by
    refine ⟨by linarith [hy.1], ?_⟩
    linarith [hy.2, centeredGateOpt_eq_oneGateMOpt a b c]
  have hlt := strictMonoOn_oneGateM_Icc ha0 ha1 hb hx' hy' (by linarith)
  linarith

/-- `centeredGate a b c` is strictly decreasing on `[centeredGateOpt a b c, ∞)`. -/
theorem strictAntiOn_centeredGate_Ici {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (c : ℝ) :
    StrictAntiOn (centeredGate a b c) (Ici (centeredGateOpt a b c)) := by
  intro x hx y hy hxy
  rw [centeredGate_eq_oneGateM, centeredGate_eq_oneGateM]
  have hx' : c + x ∈ Ici (oneGateMOpt a b) := by
    change oneGateMOpt a b ≤ c + x
    linarith [mem_Ici.mp hx, centeredGateOpt_eq_oneGateMOpt a b c]
  have hy' : c + y ∈ Ici (oneGateMOpt a b) := by
    change oneGateMOpt a b ≤ c + y
    linarith [mem_Ici.mp hy, centeredGateOpt_eq_oneGateMOpt a b c]
  have hlt := strictAntiOn_oneGateM_Ici ha0 ha1 hb hx' hy' (by linarith)
  linarith

/-- Global maximum of `centeredGate a b c` on `[-c, ∞)` at `centeredGateOpt a b c`. -/
theorem centeredGate_le_centeredGateOpt {a b c x : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (hx : -c ≤ x) :
    centeredGate a b c x ≤ centeredGate a b c (centeredGateOpt a b c) := by
  rw [centeredGate_eq_oneGateM, centeredGate_eq_oneGateM]
  have hsum : c + centeredGateOpt a b c = oneGateMOpt a b := by
    rw [centeredGateOpt_eq_oneGateMOpt]
    ring
  rw [hsum]
  exact add_le_add_left (oneGateM_le_oneGateMOpt ha0 ha1 hb (by linarith)) _

/-- Strict global maximum of `centeredGate a b c` on `[-c, ∞)` away from
`centeredGateOpt a b c`. -/
theorem centeredGate_lt_centeredGateOpt {a b c x : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (hx : -c ≤ x) (hne : x ≠ centeredGateOpt a b c) :
    centeredGate a b c x < centeredGate a b c (centeredGateOpt a b c) := by
  rw [centeredGate_eq_oneGateM, centeredGate_eq_oneGateM]
  have hsum : c + centeredGateOpt a b c = oneGateMOpt a b := by
    rw [centeredGateOpt_eq_oneGateMOpt]
    ring
  have hne' : c + x ≠ oneGateMOpt a b := by
    intro heq
    apply hne
    rw [centeredGateOpt_eq_oneGateMOpt]
    linarith
  rw [hsum]
  exact add_lt_add_left (oneGateM_lt_oneGateMOpt ha0 ha1 hb (by linarith) hne') _

/-- `centeredGate a b c` is strictly concave on `[-c, ∞)` for `0 < a < 1`. -/
theorem strictConcaveOn_centeredGate {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (b c : ℝ) :
    StrictConcaveOn ℝ (Ici (-c)) (centeredGate a b c) := by
  have htr : StrictConcaveOn ℝ ((fun z : ℝ ↦ c + z) ⁻¹' Ici (0 : ℝ))
      (oneGateM a b ∘ fun z : ℝ ↦ c + z) :=
    (strictConcaveOn_oneGateM ha0 ha1 b).translate_right c
  have hset : (fun z : ℝ ↦ c + z) ⁻¹' Ici (0 : ℝ) = Ici (-c) := by
    ext z
    simp [neg_le_iff_add_nonneg]
  have hadd := htr.add_const (b * c - c ^ a)
  rw [hset] at hadd
  refine hadd.congr fun x _ ↦ ?_
  simp only [Pi.add_apply, Function.comp_apply, centeredGate_eq_oneGateM]

/-- Asymptotic decay: `centeredGate a b c x → -∞` as `x → +∞` whenever `a < 1` and `0 < b`. -/
theorem centeredGate_tendsto_atTop {a b : ℝ} (ha : a < 1) (hb : 0 < b) (c : ℝ) :
    Tendsto (centeredGate a b c) atTop atBot := by
  have hshift : Tendsto (fun x : ℝ ↦ c + x) atTop atTop :=
    tendsto_atTop_add_const_left atTop c tendsto_id
  have hcomp : Tendsto (fun x : ℝ ↦ oneGateM a b (c + x) + (b * c - c ^ a)) atTop atBot :=
    ((oneGateM_tendsto_atTop ha hb).comp hshift).atBot_add tendsto_const_nhds
  refine hcomp.congr fun x ↦ ?_
  exact (centeredGate_eq_oneGateM a b c x).symm

/-- When `0 ≤ c` and `c ^ (1 - a) < a / b` (with `0 < a < 1`, `0 < b`), the optimal input
`centeredGateOpt a b c` is strictly positive. -/
theorem centeredGateOpt_pos {a b c : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hc : 0 ≤ c)
    (hpeak : c ^ (1 - a) < a / b) :
    0 < centeredGateOpt a b c := by
  have hpos : 0 < 1 - a := sub_pos.mpr ha1
  have hab : 0 ≤ a / b := (div_pos ha0 hb).le
  have hlt : c < (a / b) ^ (1 - a)⁻¹ := (Real.lt_rpow_inv_iff_of_pos hc hab hpos).mpr hpeak
  rw [centeredGateOpt_def, one_div]
  exact sub_pos.mpr hlt

/-- When `0 ≤ c` and `c ^ (1 - a) < a / b` (with `0 < a < 1`, `0 < b`), the peak value
`centeredGate a b c (centeredGateOpt a b c)` is strictly positive. -/
theorem centeredGate_opt_pos {a b c : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hc : 0 ≤ c)
    (hpeak : c ^ (1 - a) < a / b) :
    0 < centeredGate a b c (centeredGateOpt a b c) := by
  have hopt : 0 < centeredGateOpt a b c := centeredGateOpt_pos ha0 ha1 hb hc hpeak
  rw [← centeredGate_zero a b c]
  exact centeredGate_lt_centeredGateOpt ha0 ha1 hb (by linarith) hopt.ne

/-- Under `0 < a < 1`, `0 < b`, `0 ≤ c`, and `c ^ (1 - a) < a / b`, `centeredGate a b c` is not
monotone on `[0, ∞)`. -/
theorem not_monotoneOn_centeredGate {a b c : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (hc : 0 ≤ c) (hpeak : c ^ (1 - a) < a / b) :
    ¬ MonotoneOn (centeredGate a b c) (Ici 0) := by
  intro hmono
  have hopt : 0 < centeredGateOpt a b c := centeredGateOpt_pos ha0 ha1 hb hc hpeak
  have hx₁ : centeredGateOpt a b c ∈ Ici (0 : ℝ) := mem_Ici.mpr hopt.le
  have hx₂ : centeredGateOpt a b c + 1 ∈ Ici (0 : ℝ) := mem_Ici.mpr (by linarith)
  have hle : centeredGate a b c (centeredGateOpt a b c) ≤
      centeredGate a b c (centeredGateOpt a b c + 1) :=
    hmono hx₁ hx₂ (by linarith)
  have hlt : centeredGate a b c (centeredGateOpt a b c + 1) <
      centeredGate a b c (centeredGateOpt a b c) :=
    strictAntiOn_centeredGate_Ici ha0 ha1 hb c (mem_Ici.mpr le_rfl)
      (mem_Ici.mpr (by linarith)) (by linarith)
  linarith

/-- Under `0 < a < 1`, `0 < b`, `0 ≤ c`, and `c ^ (1 - a) < a / b`, `centeredGate a b c` is not
antitone on `[0, ∞)`. -/
theorem not_antitoneOn_centeredGate {a b c : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (hc : 0 ≤ c) (hpeak : c ^ (1 - a) < a / b) :
    ¬ AntitoneOn (centeredGate a b c) (Ici 0) := by
  intro hanti
  have hopt : 0 < centeredGateOpt a b c := centeredGateOpt_pos ha0 ha1 hb hc hpeak
  have hpos : 0 < centeredGate a b c (centeredGateOpt a b c) :=
    centeredGate_opt_pos ha0 ha1 hb hc hpeak
  have hle : centeredGate a b c (centeredGateOpt a b c) ≤ centeredGate a b c 0 :=
    hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hopt.le) hopt.le
  rw [centeredGate_zero] at hle
  linarith

/-! ### Monotone recruitment input and Hill comparator -/

/-- Monotone recruitment input `R(t) = R_∞ * (1 - exp (-k_R * t))`. -/
noncomputable def recruitmentInput (Rinf kR t : ℝ) : ℝ :=
  Rinf * (1 - Real.exp (-kR * t))

theorem recruitmentInput_def (Rinf kR t : ℝ) :
    recruitmentInput Rinf kR t = Rinf * (1 - Real.exp (-kR * t)) :=
  rfl

@[simp, grind =]
theorem recruitmentInput_apply (Rinf kR t : ℝ) :
    recruitmentInput Rinf kR t = Rinf * (1 - Real.exp (-kR * t)) :=
  rfl

/-- At `t = 0`, the recruitment input is `0`. -/
theorem recruitmentInput_zero (Rinf kR : ℝ) : recruitmentInput Rinf kR 0 = 0 := by
  rw [recruitmentInput_def, mul_zero, Real.exp_zero, sub_self, mul_zero]

/-- Nonnegativity of `recruitmentInput Rinf kR t` for `0 ≤ Rinf`, `0 ≤ kR`, `0 ≤ t`. -/
theorem recruitmentInput_nonneg {Rinf kR t : ℝ} (hR : 0 ≤ Rinf) (hk : 0 ≤ kR) (ht : 0 ≤ t) :
    0 ≤ recruitmentInput Rinf kR t := by
  rw [recruitmentInput_def]
  have hexp : Real.exp (-kR * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  exact mul_nonneg hR (sub_nonneg.mpr hexp)

/-- Strict upper bound `recruitmentInput Rinf kR t < Rinf` for `0 < Rinf`. -/
theorem recruitmentInput_lt {Rinf : ℝ} (hR : 0 < Rinf) (kR t : ℝ) :
    recruitmentInput Rinf kR t < Rinf := by
  rw [recruitmentInput_def]
  have hexp : 0 < Real.exp (-kR * t) := Real.exp_pos _
  have h1 : 1 - Real.exp (-kR * t) < 1 := by linarith
  simpa only [mul_one] using mul_lt_mul_of_pos_left h1 hR

/-- `recruitmentInput Rinf kR` is strictly increasing on `ℝ` for `0 < Rinf` and `0 < kR`. -/
theorem strictMono_recruitmentInput {Rinf kR : ℝ} (hR : 0 < Rinf) (hk : 0 < kR) :
    StrictMono (recruitmentInput Rinf kR) := by
  intro t₁ t₂ ht
  rw [recruitmentInput_def, recruitmentInput_def]
  have h1 : -kR * t₂ < -kR * t₁ := by nlinarith
  have h2 : Real.exp (-kR * t₂) < Real.exp (-kR * t₁) := Real.exp_lt_exp.mpr h1
  exact mul_lt_mul_of_pos_left (by linarith) hR

/-- `recruitmentInput Rinf kR` is strictly increasing on `[0, ∞)` for `0 < Rinf` and `0 < kR`. -/
theorem strictMonoOn_recruitmentInput {Rinf kR : ℝ} (hR : 0 < Rinf) (hk : 0 < kR) :
    StrictMonoOn (recruitmentInput Rinf kR) (Ici 0) :=
  (strictMono_recruitmentInput hR hk).strictMonoOn (Ici 0)

/-- Asymptotic saturation: `recruitmentInput Rinf kR t → Rinf` as `t → +∞` for `0 < kR`. -/
theorem tendsto_recruitmentInput_atTop (Rinf : ℝ) {kR : ℝ} (hk : 0 < kR) :
    Tendsto (recruitmentInput Rinf kR) atTop (𝓝 Rinf) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-kR * t)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ ↦ -kR * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hk)
    exact Real.tendsto_exp_atBot.comp hneg
  have hsub : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-kR * t)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hexp
  change Tendsto (fun t : ℝ ↦ Rinf * (1 - Real.exp (-kR * t))) atTop (𝓝 Rinf)
  simpa only [mul_one] using hsub.const_mul Rinf

/-- Derivative of `recruitmentInput Rinf kR` at `t`. -/
theorem hasDerivAt_recruitmentInput (Rinf kR t : ℝ) :
    HasDerivAt (recruitmentInput Rinf kR) (Rinf * kR * Real.exp (-kR * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -kR * s) (-kR) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-kR)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-kR * s)) (Real.exp (-kR * t) * (-kR)) t :=
    hlin.exp
  have hsub : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-kR * s)) (-(Real.exp (-kR * t) * (-kR))) t :=
    hexp.const_sub 1
  refine ((hsub.const_mul Rinf).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  ring

/-- Static Hill comparator `H(R) = A * R ^ h / (K_d ^ h + R ^ h)`. -/
noncomputable def hillStatic (A Kd h R : ℝ) : ℝ :=
  A * R ^ h / (Kd ^ h + R ^ h)

theorem hillStatic_def (A Kd h R : ℝ) :
    hillStatic A Kd h R = A * R ^ h / (Kd ^ h + R ^ h) :=
  rfl

@[simp, grind =]
theorem hillStatic_apply (A Kd h R : ℝ) :
    hillStatic A Kd h R = A * R ^ h / (Kd ^ h + R ^ h) :=
  rfl

/-- Strict positivity of the Hill denominator `Kd ^ h + R ^ h` for `0 < Kd` and `0 ≤ R`. -/
theorem hillStatic_denom_pos {Kd : ℝ} (hKd : 0 < Kd) (h : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    0 < Kd ^ h + R ^ h :=
  add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hKd h) (Real.rpow_nonneg hR h)

/-- At `R = 0` with `0 < h`, `hillStatic A Kd h 0 = 0`. -/
theorem hillStatic_zero (A Kd : ℝ) {h : ℝ} (hh : 0 < h) : hillStatic A Kd h 0 = 0 := by
  rw [hillStatic_def, Real.zero_rpow hh.ne', mul_zero, zero_div]

/-- Continuity of `hillStatic A Kd h` on `[0, ∞)` for `0 < Kd` and `0 ≤ h`. -/
theorem continuousOn_hillStatic (A : ℝ) {Kd h : ℝ} (hKd : 0 < Kd) (hh : 0 ≤ h) :
    ContinuousOn (hillStatic A Kd h) (Ici 0) := by
  intro R hR
  have hnum : ContinuousAt (fun r : ℝ ↦ A * r ^ h) R :=
    continuousAt_const.mul (Real.continuous_rpow_const hh).continuousAt
  have hden : ContinuousAt (fun r : ℝ ↦ Kd ^ h + r ^ h) R :=
    continuousAt_const.add (Real.continuous_rpow_const hh).continuousAt
  have hne : Kd ^ h + R ^ h ≠ 0 := (hillStatic_denom_pos hKd h hR).ne'
  exact (hnum.div hden hne).continuousWithinAt

/-- Derivative of `hillStatic A Kd h` at `R > 0` (with `0 < Kd`). -/
theorem hasDerivAt_hillStatic (A : ℝ) {Kd : ℝ} (hKd : 0 < Kd) (h : ℝ) {R : ℝ} (hR : 0 < R) :
    HasDerivAt (hillStatic A Kd h)
      (A * h * Kd ^ h * R ^ (h - 1) / (Kd ^ h + R ^ h) ^ 2) R := by
  have hrpow : HasDerivAt (fun r : ℝ ↦ r ^ h) (h * R ^ (h - 1)) R := by
    simpa only [mul_one] using Real.hasDerivAt_rpow_const (p := h) (Or.inl hR.ne')
  have hnum : HasDerivAt (fun r : ℝ ↦ A * r ^ h) (A * (h * R ^ (h - 1))) R :=
    hrpow.const_mul A
  have hden : HasDerivAt (fun r : ℝ ↦ Kd ^ h + r ^ h) (h * R ^ (h - 1)) R :=
    hrpow.const_add (Kd ^ h)
  have hne : Kd ^ h + R ^ h ≠ 0 := (hillStatic_denom_pos hKd h hR.le).ne'
  refine ((hnum.div hden hne).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  ring

/-- For `0 < A`, `0 < Kd`, `0 < h`, `hillStatic A Kd h` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_hillStatic {A Kd h : ℝ} (hA : 0 < A) (hKd : 0 < Kd) (hh : 0 < h) :
    StrictMonoOn (hillStatic A Kd h) (Ici 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (0 : ℝ))
    (f' := fun R ↦ A * h * Kd ^ h * R ^ (h - 1) / (Kd ^ h + R ^ h) ^ 2)
    (continuousOn_hillStatic A hKd hh.le) ?_ ?_
  · intro R hR
    rw [interior_Ici] at hR
    exact (hasDerivAt_hillStatic A hKd h hR).hasDerivWithinAt
  · intro R hR
    rw [interior_Ici] at hR
    have hnum : 0 < A * h * Kd ^ h * R ^ (h - 1) :=
      mul_pos (mul_pos (mul_pos hA hh) (Real.rpow_pos_of_pos hKd h))
        (Real.rpow_pos_of_pos hR (h - 1))
    have hden : 0 < (Kd ^ h + R ^ h) ^ 2 :=
      pow_pos (hillStatic_denom_pos hKd h hR.le) 2
    exact div_pos hnum hden

/-- For `A < 0`, `0 < Kd`, `0 < h`, `hillStatic A Kd h` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_hillStatic {A Kd h : ℝ} (hA : A < 0) (hKd : 0 < Kd) (hh : 0 < h) :
    StrictAntiOn (hillStatic A Kd h) (Ici 0) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici (0 : ℝ))
    (f' := fun R ↦ A * h * Kd ^ h * R ^ (h - 1) / (Kd ^ h + R ^ h) ^ 2)
    (continuousOn_hillStatic A hKd hh.le) ?_ ?_
  · intro R hR
    rw [interior_Ici] at hR
    exact (hasDerivAt_hillStatic A hKd h hR).hasDerivWithinAt
  · intro R hR
    rw [interior_Ici] at hR
    have hpos : 0 < h * Kd ^ h * R ^ (h - 1) :=
      mul_pos (mul_pos hh (Real.rpow_pos_of_pos hKd h)) (Real.rpow_pos_of_pos hR (h - 1))
    have hnum : A * h * Kd ^ h * R ^ (h - 1) < 0 := by
      rw [mul_assoc A, mul_assoc A]
      exact mul_neg_of_neg_of_pos hA hpos
    have hden : 0 < (Kd ^ h + R ^ h) ^ 2 :=
      pow_pos (hillStatic_denom_pos hKd h hR.le) 2
    exact div_neg_of_neg_of_pos hnum hden

/-- For `0 ≤ A`, `0 < Kd`, `0 < h`, `hillStatic A Kd h` is monotone on `[0, ∞)`. -/
theorem monotoneOn_hillStatic {A Kd h : ℝ} (hA : 0 ≤ A) (hKd : 0 < Kd) (hh : 0 < h) :
    MonotoneOn (hillStatic A Kd h) (Ici 0) := by
  rcases hA.eq_or_lt with rfl | hpos
  · intro x _ y _ _
    simp
  · exact (strictMonoOn_hillStatic hpos hKd hh).monotoneOn

/-- For `A ≤ 0`, `0 < Kd`, `0 < h`, `hillStatic A Kd h` is antitone on `[0, ∞)`. -/
theorem antitoneOn_hillStatic {A Kd h : ℝ} (hA : A ≤ 0) (hKd : 0 < Kd) (hh : 0 < h) :
    AntitoneOn (hillStatic A Kd h) (Ici 0) := by
  rcases hA.eq_or_lt with rfl | hneg
  · intro x _ y _ _
    simp
  · exact (strictAntiOn_hillStatic hneg hKd hh).antitoneOn

/-- For `0 ≤ A`, `0 < Kd`, `0 ≤ R`, `0 ≤ hillStatic A Kd h R`. -/
theorem hillStatic_nonneg_of_nonneg {A Kd R : ℝ} (hA : 0 ≤ A) (hKd : 0 < Kd) (h : ℝ)
    (hR : 0 ≤ R) :
    0 ≤ hillStatic A Kd h R := by
  rw [hillStatic_def]
  exact div_nonneg (mul_nonneg hA (Real.rpow_nonneg hR h)) (hillStatic_denom_pos hKd h hR).le

/-- Strict saturation bound `hillStatic A Kd h R < A` for `0 < A`, `0 < Kd`, `0 ≤ R`. -/
theorem hillStatic_lt_of_pos {A Kd R : ℝ} (hA : 0 < A) (hKd : 0 < Kd) (h : ℝ) (hR : 0 ≤ R) :
    hillStatic A Kd h R < A := by
  rw [hillStatic_def]
  have hden : 0 < Kd ^ h + R ^ h := hillStatic_denom_pos hKd h hR
  rw [div_lt_iff₀ hden]
  have hKd_pos : 0 < Kd ^ h := Real.rpow_pos_of_pos hKd h
  nlinarith

/-! ### Depth-one structural asymmetry -/

/-- Any monotone nonnegative input `R` composed with a nonnegative-amplitude Hill block stays
monotone on `s`. -/
theorem monotoneOn_hillStatic_comp {R : ℝ → ℝ} {s : Set ℝ} (hRmono : MonotoneOn R s)
    (hRnonneg : ∀ t ∈ s, 0 ≤ R t) {A Kd h : ℝ} (hA : 0 ≤ A) (hKd : 0 < Kd) (hh : 0 < h) :
    MonotoneOn (fun t ↦ hillStatic A Kd h (R t)) s :=
  fun t₁ ht₁ t₂ ht₂ hle ↦
    monotoneOn_hillStatic hA hKd hh (hRnonneg t₁ ht₁) (hRnonneg t₂ ht₂) (hRmono ht₁ ht₂ hle)

/-- Any monotone nonnegative input `R` composed with a nonpositive-amplitude Hill block stays
antitone on `s`. -/
theorem antitoneOn_hillStatic_comp {R : ℝ → ℝ} {s : Set ℝ} (hRmono : MonotoneOn R s)
    (hRnonneg : ∀ t ∈ s, 0 ≤ R t) {A Kd h : ℝ} (hA : A ≤ 0) (hKd : 0 < Kd) (hh : 0 < h) :
    AntitoneOn (fun t ↦ hillStatic A Kd h (R t)) s :=
  fun t₁ ht₁ t₂ ht₂ hle ↦
    antitoneOn_hillStatic hA hKd hh (hRnonneg t₁ ht₁) (hRnonneg t₂ ht₂) (hRmono ht₁ ht₂ hle)

/-- A function that is monotone on `s` cannot rise and then fall on `s`. -/
private lemma no_rise_then_fall_of_monotoneOn {f : ℝ → ℝ} {s : Set ℝ} (hf : MonotoneOn f s) :
    ¬ ∃ t₁ ∈ s, ∃ t₂ ∈ s, ∃ t₃ ∈ s, t₁ < t₂ ∧ t₂ < t₃ ∧ f t₁ < f t₂ ∧ f t₃ < f t₂ := by
  rintro ⟨t₁, _, t₂, ht₂, t₃, ht₃, _, h23, _, h32⟩
  have hle : f t₂ ≤ f t₃ := hf ht₂ ht₃ h23.le
  linarith

/-- A function that is antitone on `s` cannot rise and then fall on `s`. -/
private lemma no_rise_then_fall_of_antitoneOn {f : ℝ → ℝ} {s : Set ℝ} (hf : AntitoneOn f s) :
    ¬ ∃ t₁ ∈ s, ∃ t₂ ∈ s, ∃ t₃ ∈ s, t₁ < t₂ ∧ t₂ < t₃ ∧ f t₁ < f t₂ ∧ f t₃ < f t₂ := by
  rintro ⟨t₁, ht₁, t₂, ht₂, t₃, _, h12, _, h12', _⟩
  have hle : f t₂ ≤ f t₁ := hf ht₁ ht₂ h12.le
  linarith

/-- Depth-one limitation of Hill blocks: for any amplitude `A : ℝ`, `0 < Kd`, `0 < h`, and any
monotone nonnegative input `R` on `[0, ∞)`, `t ↦ hillStatic A Kd h (R t)` cannot rise and then
fall on `[0, ∞)`. -/
theorem hillStatic_comp_no_rise_then_fall {R : ℝ → ℝ} (hRmono : MonotoneOn R (Ici 0))
    (hRnonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ R t) (A : ℝ) {Kd h : ℝ} (hKd : 0 < Kd) (hh : 0 < h) :
    ¬ ∃ t₁ ∈ Ici (0 : ℝ), ∃ t₂ ∈ Ici (0 : ℝ), ∃ t₃ ∈ Ici (0 : ℝ),
      t₁ < t₂ ∧ t₂ < t₃ ∧
      hillStatic A Kd h (R t₁) < hillStatic A Kd h (R t₂) ∧
      hillStatic A Kd h (R t₃) < hillStatic A Kd h (R t₂) := by
  rcases le_total 0 A with hA | hA
  · exact no_rise_then_fall_of_monotoneOn
      (monotoneOn_hillStatic_comp hRmono hRnonneg hA hKd hh)
  · exact no_rise_then_fall_of_antitoneOn
      (antitoneOn_hillStatic_comp hRmono hRnonneg hA hKd hh)

/-- Auxiliary witness construction: for `0 < R_peak < Rinf` and `0 < kR`, there exist
`0 < t₂ < t₃` with `recruitmentInput Rinf kR t₂ = R_peak`. -/
private theorem exists_recruitmentInput_eq_and_gt {Rinf kR R_peak : ℝ} (hk : 0 < kR)
    (hRp0 : 0 < R_peak) (hRpInf : R_peak < Rinf) :
    ∃ t₂ t₃ : ℝ, 0 < t₂ ∧ t₂ < t₃ ∧ recruitmentInput Rinf kR t₂ = R_peak := by
  have hRinf : 0 < Rinf := hRp0.trans hRpInf
  have hdiv_pos : 0 < R_peak / Rinf := div_pos hRp0 hRinf
  have hdiv_lt : R_peak / Rinf < 1 := (div_lt_one hRinf).mpr hRpInf
  have harg_pos : 0 < 1 - R_peak / Rinf := sub_pos.mpr hdiv_lt
  have harg_lt : 1 - R_peak / Rinf < 1 := by linarith
  have hlog_neg : Real.log (1 - R_peak / Rinf) < 0 := Real.log_neg harg_pos harg_lt
  refine ⟨-Real.log (1 - R_peak / Rinf) / kR, -Real.log (1 - R_peak / Rinf) / kR + 1,
    div_pos (neg_pos.mpr hlog_neg) hk, lt_add_one _, ?_⟩
  rw [recruitmentInput_def]
  have hexp_arg : -kR * (-Real.log (1 - R_peak / Rinf) / kR) = Real.log (1 - R_peak / Rinf) := by
    field_simp [hk.ne']
  rw [hexp_arg, Real.exp_log harg_pos]
  field_simp [hRinf.ne']
  ring

/-- A single centered EML gate composed with a monotone recruitment input rises and then falls
whenever `0 < a < 1`, `0 < b`, `0 ≤ c`, `c ^ (1 - a) < a / b`, `centeredGateOpt a b c < Rinf`,
and `0 < kR`. -/
theorem centeredGate_comp_recruitment_rise_then_fall {a b c Rinf kR : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hc : 0 ≤ c) (hpeak : c ^ (1 - a) < a / b)
    (hRinf : centeredGateOpt a b c < Rinf) (hk : 0 < kR) :
    ∃ t₁ t₂ t₃ : ℝ, 0 ≤ t₁ ∧ t₁ < t₂ ∧ t₂ < t₃ ∧
      centeredGate a b c (recruitmentInput Rinf kR t₁) <
        centeredGate a b c (recruitmentInput Rinf kR t₂) ∧
      centeredGate a b c (recruitmentInput Rinf kR t₃) <
        centeredGate a b c (recruitmentInput Rinf kR t₂) := by
  have hopt_pos : 0 < centeredGateOpt a b c := centeredGateOpt_pos ha0 ha1 hb hc hpeak
  have hRinf_pos : 0 < Rinf := hopt_pos.trans hRinf
  obtain ⟨t₂, t₃, ht₂_pos, ht₂₃, ht₂_eq⟩ :=
    exists_recruitmentInput_eq_and_gt hk hopt_pos hRinf
  refine ⟨0, t₂, t₃, le_rfl, ht₂_pos, ht₂₃, ?_, ?_⟩
  · rw [recruitmentInput_zero, ht₂_eq]
    exact centeredGate_lt_centeredGateOpt ha0 ha1 hb (by linarith) hopt_pos.ne
  · rw [ht₂_eq]
    have hR₃_gt : centeredGateOpt a b c < recruitmentInput Rinf kR t₃ := by
      rw [← ht₂_eq]
      exact strictMono_recruitmentInput hRinf_pos hk ht₂₃
    exact centeredGate_lt_centeredGateOpt ha0 ha1 hb (by linarith) hR₃_gt.ne'

/-- A single uncentered one-gate EML module composed with a monotone recruitment input rises and
then falls whenever `0 < α < 1`, `0 < β`, `oneGateMOpt α β < Rinf`, and `0 < kR`. -/
theorem oneGateM_comp_recruitment_rise_then_fall {α β Rinf kR : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hRinf : oneGateMOpt α β < Rinf)
    (hk : 0 < kR) :
    ∃ t₁ t₂ t₃ : ℝ, 0 ≤ t₁ ∧ t₁ < t₂ ∧ t₂ < t₃ ∧
      oneGateM α β (recruitmentInput Rinf kR t₁) <
        oneGateM α β (recruitmentInput Rinf kR t₂) ∧
      oneGateM α β (recruitmentInput Rinf kR t₃) <
        oneGateM α β (recruitmentInput Rinf kR t₂) := by
  have hopt_pos : 0 < oneGateMOpt α β := oneGateMOpt_pos hα0 hβ
  have hRinf_pos : 0 < Rinf := hopt_pos.trans hRinf
  obtain ⟨t₂, t₃, ht₂_pos, ht₂₃, ht₂_eq⟩ :=
    exists_recruitmentInput_eq_and_gt hk hopt_pos hRinf
  refine ⟨0, t₂, t₃, le_rfl, ht₂_pos, ht₂₃, ?_, ?_⟩
  · rw [recruitmentInput_zero, ht₂_eq]
    exact oneGateM_lt_oneGateMOpt hα0 hα1 hβ le_rfl hopt_pos.ne
  · rw [ht₂_eq]
    have hR₃_gt : oneGateMOpt α β < recruitmentInput Rinf kR t₃ := by
      rw [← ht₂_eq]
      exact strictMono_recruitmentInput hRinf_pos hk ht₂₃
    exact oneGateM_lt_oneGateMOpt hα0 hα1 hβ (hopt_pos.trans hR₃_gt).le hR₃_gt.ne'

/-- A difference of two Hill blocks with opposing amplitudes can produce a rise-then-fall
response on `[0, ∞)`, as witnessed explicitly by `(A₁, K_d1, h₁) = (1, 1, 1)` and
`(A₂, K_d2, h₂) = (1, 2, 2)`. -/
theorem hill_diff_rise_then_fall :
    ∃ (A₁ Kd₁ h₁ A₂ Kd₂ h₂ : ℝ),
      0 < Kd₁ ∧ 0 < h₁ ∧ 0 < Kd₂ ∧ 0 < h₂ ∧
      ∃ R₁ R₂ R₃ : ℝ, 0 ≤ R₁ ∧ R₁ < R₂ ∧ R₂ < R₃ ∧
        (hillStatic A₁ Kd₁ h₁ R₁ - hillStatic A₂ Kd₂ h₂ R₁) <
          (hillStatic A₁ Kd₁ h₁ R₂ - hillStatic A₂ Kd₂ h₂ R₂) ∧
        (hillStatic A₁ Kd₁ h₁ R₃ - hillStatic A₂ Kd₂ h₂ R₃) <
          (hillStatic A₁ Kd₁ h₁ R₂ - hillStatic A₂ Kd₂ h₂ R₂) := by
  refine ⟨1, 1, 1, 1, 2, 2, one_pos, one_pos, two_pos, two_pos, 0, 1, 4, le_rfl, zero_lt_one,
    by norm_num, ?_, ?_⟩
  · simp
    norm_num
  · simp [show (4 : ℝ) ^ (2 : ℝ) = 16 by norm_num]
    norm_num

/-- Under a monotone recruitment input `recruitmentInput Rinf kR` with `4 < Rinf` and `0 < kR`,
the explicit difference of two Hill blocks rises and then falls in time `t ≥ 0`. -/
theorem hill_diff_comp_recruitment_rise_then_fall {Rinf kR : ℝ} (hRinf : 4 < Rinf) (hk : 0 < kR) :
    ∃ (A₁ Kd₁ h₁ A₂ Kd₂ h₂ : ℝ),
      0 < Kd₁ ∧ 0 < h₁ ∧ 0 < Kd₂ ∧ 0 < h₂ ∧
      ∃ t₁ t₂ t₃ : ℝ, 0 ≤ t₁ ∧ t₁ < t₂ ∧ t₂ < t₃ ∧
        let f := fun t ↦
          hillStatic A₁ Kd₁ h₁ (recruitmentInput Rinf kR t) -
            hillStatic A₂ Kd₂ h₂ (recruitmentInput Rinf kR t)
        f t₁ < f t₂ ∧ f t₃ < f t₂ := by
  have h1_lt : (1 : ℝ) < Rinf := by linarith
  obtain ⟨t₂, _, ht₂_pos, _, ht₂_eq⟩ := exists_recruitmentInput_eq_and_gt hk one_pos h1_lt
  obtain ⟨t₃, _, ht₃_pos, _, ht₃_eq⟩ :=
    exists_recruitmentInput_eq_and_gt hk (by norm_num : (0 : ℝ) < 4) hRinf
  have hRinf_pos : 0 < Rinf := by linarith
  have ht₂₃ : t₂ < t₃ := by
    by_contra hle
    have hle' : t₃ ≤ t₂ := not_lt.mp hle
    have hmono := (strictMono_recruitmentInput hRinf_pos hk).monotone hle'
    rw [ht₂_eq, ht₃_eq] at hmono
    linarith
  refine ⟨1, 1, 1, 1, 2, 2, one_pos, one_pos, two_pos, two_pos, 0, t₂, t₃, le_rfl, ht₂_pos,
    ht₂₃, ?_⟩
  dsimp only
  rw [recruitmentInput_zero, ht₂_eq, ht₃_eq]
  refine ⟨?_, ?_⟩
  · simp
    norm_num
  · simp [show (4 : ℝ) ^ (2 : ℝ) = 16 by norm_num]
    norm_num

end Papers.arxiv_2605_02972
