module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grégoire Nadin, David Nahmani, Nicolas
   Vauchelet, "Optimal Dirac controls for time-periodic bistable ODEs, application to population
   replacement", arXiv:2601.08630v1, https://arxiv.org/abs/2601.08630. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08630.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Wolbachia Population Replacement Model and Standing Hypotheses

Formalizes the scalar control model for *Wolbachia*-infected mosquito replacement from
Section 4 (`application_wolbachia.tex`) of `arXiv:2601.08630v1`:

* `WolbachiaParams` and concrete parameter instantiations (`defaultWolbachiaParams`, matching
  Figure 1, and `equalDeathWolbachiaParams`).
* `wolbachiaDenom`, `wolbachiaAlpha`, `wolbachiaBeta`, `wolbachiaF`, `wolbachiaG`, and
  `wolbachiaThetaBar` (using `derivWithin K (Ici 0) t` so `K` need only be specified on `ℝ₊`).
* Verification of `(H1')` (`HasSpatialC2Regularity`), `(H2)` (`IsTimePeriodic`), `(H3)`
  (`HasZeroBoundary`), `(H4)` (`HasNegBoundaryMeanDeriv`), `(H7)` (`HasBistableMean`),
  and `(H5)` (`HasControlWeightHyp`) under `HasC2CarryingCapacity K T`.
* Explicit counterexample `counterexampleCarryingCapacity` refuting the claim in
  `application_wolbachia.tex:161, 249` that `HasC2CarryingCapacity K T` yields joint `C²`
  regularity `(H1)` (`HasJointC2Regularity (wolbachiaF params K)`).
* Verification of both `HasC2CarryingCapacity` and `HasJointC2Regularity` for the seasonal
  cosine carrying capacity `cosineCarryingCapacity K0 A T`.

## Source correspondence

* `application_wolbachia.tex`: parameter assumptions and CI threshold
  (`application_wolbachia.tex:63`), `hyp_Kreg` (`application_wolbachia.tex:46`), model formulas
  `deffetg` (`application_wolbachia.tex:150`), mean nonlinearity `f_m` and threshold `\bar{\theta}`,
  and cosine carrying capacity.
-/

public section

namespace Papers.arxiv_2601_08630

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Interval NNReal

/-! ### Biological parameters and threshold inequalities -/

/-- Biological parameters `(b₁⁰, b₂⁰, d₁, d₂, s_h)` for the *Wolbachia* population replacement
model, satisfying survival, fecundity-cost, mortality-ordering, and CI conditions. -/
@[ext]
structure WolbachiaParams where
  /-- Wild mosquito rescaled birth rate `b₁⁰`. -/
  b1 : ℝ
  /-- *Wolbachia*-infected mosquito rescaled birth rate `b₂⁰`. -/
  b2 : ℝ
  /-- Wild mosquito mortality rate `d₁`. -/
  d1 : ℝ
  /-- *Wolbachia*-infected mosquito mortality rate `d₂`. -/
  d2 : ℝ
  /-- Cytoplasmic incompatibility (CI) rate `s_h`. -/
  sh : ℝ
  /-- Positivity of wild mortality rate `0 < d₁`. -/
  d1_pos : 0 < d1
  /-- Mortality ordering `d₁ ≤ d₂`. -/
  d1_le_d2 : d1 ≤ d2
  /-- Wild population persistence `d₁ < b₁⁰`. -/
  d1_lt_b1 : d1 < b1
  /-- Infected population persistence `d₂ < b₂⁰`. -/
  d2_lt_b2 : d2 < b2
  /-- Reduced fecundity of infected mosquitoes `b₂⁰ < b₁⁰`. -/
  b2_lt_b1 : b2 < b1
  /-- Positivity of CI rate `0 < s_h`. -/
  sh_pos : 0 < sh
  /-- Upper bound on CI rate `s_h ≤ 1`. -/
  sh_le_one : sh ≤ 1
  /-- CI threshold condition `1 - s_h < (d₁ * b₂⁰) / (d₂ * b₁⁰)`. -/
  ci_cond : 1 - sh < (d1 * b2) / (d2 * b1)

namespace WolbachiaParams

/-- Infected mortality rate `d₂` is positive. -/
theorem d2_pos (params : WolbachiaParams) : 0 < params.d2 :=
  params.d1_pos.trans_le params.d1_le_d2

/-- Infected rescaled birth rate `b₂⁰` is positive. -/
theorem b2_pos (params : WolbachiaParams) : 0 < params.b2 :=
  params.d2_pos.trans params.d2_lt_b2

/-- Wild rescaled birth rate `b₁⁰` is positive. -/
theorem b1_pos (params : WolbachiaParams) : 0 < params.b1 :=
  params.b2_pos.trans params.b2_lt_b1

/-- Positivity of the denominator `d₂ * b₁⁰`. -/
theorem d2_mul_b1_pos (params : WolbachiaParams) : 0 < params.d2 * params.b1 :=
  mul_pos params.d2_pos params.b1_pos

/-- Product comparison `d₁ * b₂⁰ < d₂ * b₁⁰`. -/
theorem bistable_cond_zero (params : WolbachiaParams) :
    params.d1 * params.b2 < params.d2 * params.b1 :=
  mul_lt_mul' params.d1_le_d2 params.b2_lt_b1 params.b2_pos.le params.d2_pos

/-- Positivity of the ratio `(d₁ * b₂⁰) / (d₂ * b₁⁰)`. -/
theorem ci_ratio_pos (params : WolbachiaParams) :
    0 < (params.d1 * params.b2) / (params.d2 * params.b1) :=
  div_pos (mul_pos params.d1_pos params.b2_pos) params.d2_mul_b1_pos

/-- Upper bound `(d₁ * b₂⁰) / (d₂ * b₁⁰) < 1`. -/
theorem ci_ratio_lt_one (params : WolbachiaParams) :
    (params.d1 * params.b2) / (params.d2 * params.b1) < 1 :=
  (div_lt_one params.d2_mul_b1_pos).mpr params.bistable_cond_zero

/-- Rearranged CI threshold inequality `d₂ * b₁⁰ * (1 - s_h) < d₁ * b₂⁰`. -/
theorem bistable_cond_one (params : WolbachiaParams) :
    params.d2 * params.b1 * (1 - params.sh) < params.d1 * params.b2 := by
  have h := (lt_div_iff₀ params.d2_mul_b1_pos).mp params.ci_cond
  linarith

end WolbachiaParams

/-- Concrete parameter choice matching the numerical experiments (`b₁⁰ = 0.8`, `b₂⁰ = 0.6`,
`d₁ = 0.27`, `d₂ = 0.3`, `s_h = 0.9`). -/
noncomputable def defaultWolbachiaParams : WolbachiaParams where
  b1 := 0.8
  b2 := 0.6
  d1 := 0.27
  d2 := 0.3
  sh := 0.9
  d1_pos := by norm_num
  d1_le_d2 := by norm_num
  d1_lt_b1 := by norm_num
  d2_lt_b2 := by norm_num
  b2_lt_b1 := by norm_num
  sh_pos := by norm_num
  sh_le_one := by norm_num
  ci_cond := by norm_num

/-- Strict mortality inequality `d₁ < d₂` holds for `defaultWolbachiaParams`. -/
theorem defaultWolbachiaParams_d1_lt_d2 :
    defaultWolbachiaParams.d1 < defaultWolbachiaParams.d2 := by
  dsimp [defaultWolbachiaParams]
  norm_num

/-- Equal-death parameter choice (`b₁⁰ = 0.8`, `b₂⁰ = 0.6`, `d₁ = d₂ = 0.3`, `s_h = 0.9`). -/
noncomputable def equalDeathWolbachiaParams : WolbachiaParams where
  b1 := 0.8
  b2 := 0.6
  d1 := 0.3
  d2 := 0.3
  sh := 0.9
  d1_pos := by norm_num
  d1_le_d2 := by norm_num
  d1_lt_b1 := by norm_num
  d2_lt_b2 := by norm_num
  b2_lt_b1 := by norm_num
  sh_pos := by norm_num
  sh_le_one := by norm_num
  ci_cond := by norm_num

/-- Death rates agree in `equalDeathWolbachiaParams`. -/
theorem equalDeathWolbachiaParams_d1_eq_d2 :
    equalDeathWolbachiaParams.d1 = equalDeathWolbachiaParams.d2 := by rfl

/-! ### Model functions `f`, `g`, `α`, `β`, denominator, and threshold `θ̄` -/

/-- Common positive denominator `b₁⁰ (1 - p)(1 - s_h p) + b₂⁰ p` of the *Wolbachia* model. -/
noncomputable def wolbachiaDenom (params : WolbachiaParams) (p : ℝ) : ℝ :=
  params.b1 * (1 - p) * (1 - params.sh * p) + params.b2 * p

theorem wolbachiaDenom_def (params : WolbachiaParams) :
    wolbachiaDenom params = fun p ↦ params.b1 * (1 - p) * (1 - params.sh * p) + params.b2 * p :=
  by rfl

@[simp, grind =]
theorem wolbachiaDenom_apply (params : WolbachiaParams) (p : ℝ) :
    wolbachiaDenom params p = params.b1 * (1 - p) * (1 - params.sh * p) + params.b2 * p := by rfl

theorem wolbachiaDenom_zero (params : WolbachiaParams) : wolbachiaDenom params 0 = params.b1 := by
  rw [wolbachiaDenom_apply params]; ring

theorem wolbachiaDenom_one (params : WolbachiaParams) : wolbachiaDenom params 1 = params.b2 := by
  rw [wolbachiaDenom_apply params]; ring

/-- Positivity of `wolbachiaDenom params p` for all `p ∈ [0, 1]`. -/
theorem wolbachiaDenom_pos (params : WolbachiaParams) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    0 < wolbachiaDenom params p := by
  rw [wolbachiaDenom_apply]
  rcases eq_or_lt_of_le hp.2 with rfl | hp_lt
  · simpa using params.b2_pos
  · have h1p : 0 < 1 - p := sub_pos.mpr hp_lt
    have hshp : 0 < 1 - params.sh * p := by
      have : params.sh * p ≤ 1 * p := mul_le_mul_of_nonneg_right params.sh_le_one hp.1
      linarith
    have hb1 : 0 < params.b1 := params.b1_pos
    have hb2p : 0 ≤ params.b2 * p := mul_nonneg params.b2_pos.le hp.1
    exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos hb1 h1p) hshp) hb2p

/-- Nonvanishing of `wolbachiaDenom params p` on `[0, 1]`. -/
theorem wolbachiaDenom_ne_zero (params : WolbachiaParams) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    wolbachiaDenom params p ≠ 0 :=
  (wolbachiaDenom_pos params hp).ne'

/-- Coefficient `α(t) = s_h (d₂ b₁⁰ + (K'(t) / K(t)) b₁⁰)` using the derivative within `ℝ₊`. -/
noncomputable def wolbachiaAlpha (params : WolbachiaParams) (K : ℝ → ℝ) (t : ℝ) : ℝ :=
  params.sh * (params.d2 * params.b1 + (derivWithin K (Ici (0 : ℝ)) t / K t) * params.b1)

theorem wolbachiaAlpha_def (params : WolbachiaParams) (K : ℝ → ℝ) :
    wolbachiaAlpha params K = fun t ↦
      params.sh * (params.d2 * params.b1 + (derivWithin K (Ici (0 : ℝ)) t / K t) * params.b1) :=
  by rfl

@[simp, grind =]
theorem wolbachiaAlpha_apply (params : WolbachiaParams) (K : ℝ → ℝ) (t : ℝ) :
    wolbachiaAlpha params K t =
      params.sh * (params.d2 * params.b1 + (derivWithin K (Ici (0 : ℝ)) t / K t) * params.b1) :=
  by rfl

/-- Coefficient `β(t) = d₂ b₁⁰ - d₁ b₂⁰ + (K'(t) / K(t)) (b₁⁰ - b₂⁰)` within `ℝ₊`. -/
noncomputable def wolbachiaBeta (params : WolbachiaParams) (K : ℝ → ℝ) (t : ℝ) : ℝ :=
  params.d2 * params.b1 - params.d1 * params.b2 +
    (derivWithin K (Ici (0 : ℝ)) t / K t) * (params.b1 - params.b2)

theorem wolbachiaBeta_def (params : WolbachiaParams) (K : ℝ → ℝ) :
    wolbachiaBeta params K = fun t ↦
      params.d2 * params.b1 - params.d1 * params.b2 +
        (derivWithin K (Ici (0 : ℝ)) t / K t) * (params.b1 - params.b2) := by rfl

@[simp, grind =]
theorem wolbachiaBeta_apply (params : WolbachiaParams) (K : ℝ → ℝ) (t : ℝ) :
    wolbachiaBeta params K t =
      params.d2 * params.b1 - params.d1 * params.b2 +
        (derivWithin K (Ici (0 : ℝ)) t / K t) * (params.b1 - params.b2) := by rfl

/-- Bistable nonlinearity `f(t, p)` for the *Wolbachia* population replacement ODE. -/
noncomputable def wolbachiaF (params : WolbachiaParams) (K : ℝ → ℝ) (t p : ℝ) : ℝ :=
  (p * (1 - p) / wolbachiaDenom params p) *
    (wolbachiaAlpha params K t * p - wolbachiaBeta params K t)

theorem wolbachiaF_def (params : WolbachiaParams) (K : ℝ → ℝ) :
    wolbachiaF params K = fun t p ↦
      (p * (1 - p) / wolbachiaDenom params p) *
        (wolbachiaAlpha params K t * p - wolbachiaBeta params K t) := by rfl

@[simp, grind =]
theorem wolbachiaF_apply (params : WolbachiaParams) (K : ℝ → ℝ) (t p : ℝ) :
    wolbachiaF params K t p =
      (p * (1 - p) / wolbachiaDenom params p) *
        (wolbachiaAlpha params K t * p - wolbachiaBeta params K t) := by rfl

theorem wolbachiaF_zero (params : WolbachiaParams) (K : ℝ → ℝ) (t : ℝ) :
    wolbachiaF params K t 0 = 0 := by
  rw [wolbachiaF_apply params]; simp

theorem wolbachiaF_one (params : WolbachiaParams) (K : ℝ → ℝ) (t : ℝ) :
    wolbachiaF params K t 1 = 0 := by
  rw [wolbachiaF_apply params]; simp

/-- Control weight `g(p) = b₁⁰ (1 - p)(1 - s_h p) / wolbachiaDenom params p`. -/
noncomputable def wolbachiaG (params : WolbachiaParams) (p : ℝ) : ℝ :=
  params.b1 * (1 - p) * (1 - params.sh * p) / wolbachiaDenom params p

theorem wolbachiaG_def (params : WolbachiaParams) :
    wolbachiaG params = fun p ↦
      params.b1 * (1 - p) * (1 - params.sh * p) / wolbachiaDenom params p := by rfl

@[simp, grind =]
theorem wolbachiaG_apply (params : WolbachiaParams) (p : ℝ) :
    wolbachiaG params p =
      params.b1 * (1 - p) * (1 - params.sh * p) / wolbachiaDenom params p := by rfl

theorem wolbachiaG_zero (params : WolbachiaParams) : wolbachiaG params 0 = 1 := by
  simp [div_self params.b1_pos.ne']

theorem wolbachiaG_one (params : WolbachiaParams) : wolbachiaG params 1 = 0 := by
  rw [wolbachiaG_apply params]; simp

/-- Mean bistability threshold `θ̄ = (1 / s_h) (1 - (d₁ b₂⁰) / (d₂ b₁⁰))`. -/
noncomputable def wolbachiaThetaBar (params : WolbachiaParams) : ℝ :=
  (1 / params.sh) * (1 - (params.d1 * params.b2) / (params.d2 * params.b1))

theorem wolbachiaThetaBar_def :
    wolbachiaThetaBar = fun params : WolbachiaParams ↦
      (1 / params.sh) * (1 - (params.d1 * params.b2) / (params.d2 * params.b1)) := by rfl

@[simp, grind =]
theorem wolbachiaThetaBar_apply (params : WolbachiaParams) :
    wolbachiaThetaBar params =
      (1 / params.sh) * (1 - (params.d1 * params.b2) / (params.d2 * params.b1)) := by rfl

/-- Positivity `0 < θ̄`. -/
theorem wolbachiaThetaBar_pos (params : WolbachiaParams) : 0 < wolbachiaThetaBar params := by
  rw [wolbachiaThetaBar_apply]
  exact mul_pos (one_div_pos.mpr params.sh_pos) (sub_pos.mpr params.ci_ratio_lt_one)

/-- Strict upper bound `θ̄ < 1`. -/
theorem wolbachiaThetaBar_lt_one (params : WolbachiaParams) : wolbachiaThetaBar params < 1 := by
  rw [wolbachiaThetaBar_apply, one_div, inv_mul_lt_one₀ params.sh_pos]
  linarith [params.ci_cond]

/-- `wolbachiaThetaBar params` lies in `(0, 1)`. -/
theorem wolbachiaThetaBar_mem_Ioo (params : WolbachiaParams) :
    wolbachiaThetaBar params ∈ Ioo (0 : ℝ) 1 :=
  ⟨wolbachiaThetaBar_pos params, wolbachiaThetaBar_lt_one params⟩

/-- Simplification of `θ̄` in the equal-death regime `d₁ = d₂`. -/
theorem wolbachiaThetaBar_eq_of_d1_eq_d2 (params : WolbachiaParams)
    (hd : params.d1 = params.d2) :
    wolbachiaThetaBar params = (params.b1 - params.b2) / (params.sh * params.b1) := by
  rw [wolbachiaThetaBar_apply, hd]
  have hd2 : params.d2 ≠ 0 := params.d2_pos.ne'
  have hb1 : params.b1 ≠ 0 := params.b1_pos.ne'
  have hsh : params.sh ≠ 0 := params.sh_pos.ne'
  field_simp

/-- Decomposition `β(t) = ((b₁⁰ - b₂⁰) / (s_h b₁⁰)) α(t) + (d₂ - d₁) b₂⁰`. -/
theorem wolbachiaBeta_decomp (params : WolbachiaParams) (K : ℝ → ℝ) (t : ℝ) :
    wolbachiaBeta params K t =
      ((params.b1 - params.b2) / (params.sh * params.b1)) * wolbachiaAlpha params K t +
        (params.d2 - params.d1) * params.b2 := by
  simp only [wolbachiaBeta_apply, wolbachiaAlpha_apply]
  have hb1 : params.b1 ≠ 0 := params.b1_pos.ne'
  have hsh : params.sh ≠ 0 := params.sh_pos.ne'
  field_simp
  ring

/-- Separated-variables form of `wolbachiaF` when `d₁ = d₂`. -/
theorem wolbachiaF_eq_separated_of_d1_eq_d2 (params : WolbachiaParams)
    (hd : params.d1 = params.d2) (K : ℝ → ℝ) (t p : ℝ) :
    wolbachiaF params K t p =
      wolbachiaAlpha params K t *
        ((p * (1 - p) / wolbachiaDenom params p) * (p - wolbachiaThetaBar params)) := by
  rw [wolbachiaF_apply, wolbachiaBeta_decomp, hd, sub_self, zero_mul, add_zero,
    ← wolbachiaThetaBar_eq_of_d1_eq_d2 params hd]
  ring

/-! ### Periodicity of `derivWithin K (Ici 0)` and spatial `C²` regularity -/

/-- Any `T`-periodic function on `Ici 0` that is differentiable on `Ici 0` has `T`-periodic
within-derivative `derivWithin K (Ici 0)` on `Ici 0`, including at `t = 0`. -/
theorem derivWithin_Ici_zero_periodic {K : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hdiff : DifferentiableOn ℝ K (Ici (0 : ℝ)))
    (hper : ∀ t ∈ Ici (0 : ℝ), K (t + T) = K t) :
    ∀ t ∈ Ici (0 : ℝ), derivWithin K (Ici (0 : ℝ)) (t + T) = derivWithin K (Ici (0 : ℝ)) t := by
  intro t ht
  have htT : t + T ∈ Ici (0 : ℝ) := add_nonneg ht hT.le
  have hd_tT : HasDerivWithinAt K (derivWithin K (Ici (0 : ℝ)) (t + T)) (Ici (0 : ℝ)) (t + T) :=
    (hdiff (t + T) htT).hasDerivWithinAt
  have hd_shift : HasDerivWithinAt (fun s ↦ K (s + T))
      (derivWithin K (Ici (0 : ℝ)) (t + T) * 1) (Ici (0 : ℝ)) t :=
    hd_tT.comp t ((hasDerivAt_id t).add_const T).hasDerivWithinAt (fun s hs ↦ add_nonneg hs hT.le)
  have hd_K : HasDerivWithinAt K (derivWithin K (Ici (0 : ℝ)) (t + T)) (Ici (0 : ℝ)) t := by
    have hcongr : EqOn K (fun s ↦ K (s + T)) (Ici (0 : ℝ)) := fun s hs ↦ (hper s hs).symm
    simpa only [mul_one] using hd_shift.congr hcongr (hper t ht).symm
  exact (hd_K.derivWithin ((uniqueDiffOn_Ici (0 : ℝ)) t ht)).symm

/-- `T`-periodicity of `derivWithin K (Ici 0)` under `HasC2CarryingCapacity K T`. -/
theorem HasC2CarryingCapacity.derivWithin_periodic {K : ℝ → ℝ} {T : ℝ}
    (hK : HasC2CarryingCapacity K T) :
    ∀ t ∈ Ici (0 : ℝ), derivWithin K (Ici (0 : ℝ)) (t + T) = derivWithin K (Ici (0 : ℝ)) t := by
  obtain ⟨hKc, hKcd⟩ := hasC2CarryingCapacity_iff.mp hK
  obtain ⟨hT, -, hKper, -⟩ := hasCarryingCapacityHyp_iff.mp hKc
  exact derivWithin_Ici_zero_periodic hT (hKcd.differentiableOn (by norm_num)) hKper

/-- `t ↦ derivWithin K (Ici 0) t / K t` is `C¹` on `ℝ₊` under `(H12)` (`hyp_Kreg`). -/
theorem HasC2CarryingCapacity.contDiffOn_logDeriv {K : ℝ → ℝ} {T : ℝ}
    (hK : HasC2CarryingCapacity K T) :
    ContDiffOn ℝ 1 (fun t ↦ derivWithin K (Ici (0 : ℝ)) t / K t) (Ici (0 : ℝ)) := by
  obtain ⟨hKc, hKcd⟩ := hasC2CarryingCapacity_iff.mp hK
  have hd : ContDiffOn ℝ 1 (derivWithin K (Ici (0 : ℝ))) (Ici (0 : ℝ)) :=
    hKcd.derivWithin (uniqueDiffOn_Ici (0 : ℝ)) (by norm_num)
  have hK1 : ContDiffOn ℝ 1 K (Ici (0 : ℝ)) := hKcd.of_le (by norm_num)
  exact hd.div hK1 (fun t ht ↦ (hKc.pos_of_nonneg ht).ne')

/-- Continuity of `wolbachiaAlpha params K` on `ℝ₊` under `(H12)` (`hyp_Kreg`). -/
theorem HasC2CarryingCapacity.continuousOn_wolbachiaAlpha (params : WolbachiaParams)
    {K : ℝ → ℝ} {T : ℝ} (hK : HasC2CarryingCapacity K T) :
    ContinuousOn (wolbachiaAlpha params K) (Ici (0 : ℝ)) := by
  have hcd := hK.contDiffOn_logDeriv.continuousOn
  have heq : wolbachiaAlpha params K = fun t ↦
      params.sh * (params.d2 * params.b1 + (derivWithin K (Ici (0 : ℝ)) t / K t) * params.b1) :=
    wolbachiaAlpha_def params K
  rw [heq]
  exact continuousOn_const.mul (continuousOn_const.add (hcd.mul continuousOn_const))

/-- Continuity of `wolbachiaBeta params K` on `ℝ₊` under `(H12)` (`hyp_Kreg`). -/
theorem HasC2CarryingCapacity.continuousOn_wolbachiaBeta (params : WolbachiaParams)
    {K : ℝ → ℝ} {T : ℝ} (hK : HasC2CarryingCapacity K T) :
    ContinuousOn (wolbachiaBeta params K) (Ici (0 : ℝ)) := by
  have hcd := hK.contDiffOn_logDeriv.continuousOn
  have heq : wolbachiaBeta params K = fun t ↦
      params.d2 * params.b1 - params.d1 * params.b2 +
        (derivWithin K (Ici (0 : ℝ)) t / K t) * (params.b1 - params.b2) :=
    wolbachiaBeta_def params K
  rw [heq]
  exact continuousOn_const.add (hcd.mul continuousOn_const)

private noncomputable def kernelPhi0 (params : WolbachiaParams) (p : ℝ) : ℝ :=
  p * (1 - p) / wolbachiaDenom params p

private noncomputable def kernelPhi1 (params : WolbachiaParams) (p : ℝ) : ℝ :=
  p * kernelPhi0 params p

private lemma wolbachiaF_eq_kernel (params : WolbachiaParams) (K : ℝ → ℝ) (t p : ℝ) :
    wolbachiaF params K t p =
      wolbachiaAlpha params K t * kernelPhi1 params p -
        wolbachiaBeta params K t * kernelPhi0 params p := by
  simp only [wolbachiaF_apply, kernelPhi1, kernelPhi0]
  ring

private lemma continuous_wolbachiaDenom (params : WolbachiaParams) :
    Continuous (wolbachiaDenom params) := by
  have heq : wolbachiaDenom params = fun p ↦
      params.b1 * (1 - p) * (1 - params.sh * p) + params.b2 * p := wolbachiaDenom_def params
  rw [heq]
  fun_prop

private lemma isOpen_denom_ne_zero (params : WolbachiaParams) :
    IsOpen {p : ℝ | wolbachiaDenom params p ≠ 0} :=
  isOpen_ne.preimage (continuous_wolbachiaDenom params)

private lemma contDiffOn_wolbachiaDenom (params : WolbachiaParams) :
    ContDiffOn ℝ 2 (wolbachiaDenom params) univ := by
  have heq : wolbachiaDenom params = fun p ↦
      params.b1 * (1 - p) * (1 - params.sh * p) + params.b2 * p := wolbachiaDenom_def params
  rw [heq]
  exact (((contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_id)).mul
    (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id))).add
    (contDiffOn_const.mul contDiffOn_id))

private lemma contDiffOn_kernelPhi0 (params : WolbachiaParams) :
    ContDiffOn ℝ 2 (kernelPhi0 params) {p : ℝ | wolbachiaDenom params p ≠ 0} := by
  have hnum : ContDiffOn ℝ 2 (fun p : ℝ ↦ p * (1 - p)) {p : ℝ | wolbachiaDenom params p ≠ 0} :=
    contDiffOn_id.mul (contDiffOn_const.sub contDiffOn_id)
  have hden : ContDiffOn ℝ 2 (wolbachiaDenom params) {p : ℝ | wolbachiaDenom params p ≠ 0} :=
    (contDiffOn_wolbachiaDenom params).mono (subset_univ _)
  exact hnum.div hden (fun _ hp ↦ hp)

private lemma contDiffOn_kernelPhi1 (params : WolbachiaParams) :
    ContDiffOn ℝ 2 (kernelPhi1 params) {p : ℝ | wolbachiaDenom params p ≠ 0} :=
  contDiffOn_id.mul (contDiffOn_kernelPhi0 params)

private lemma continuousOn_kernel_Icc (params : WolbachiaParams) :
    ContinuousOn (kernelPhi0 params) (Icc (0 : ℝ) 1) ∧
    ContinuousOn (kernelPhi1 params) (Icc (0 : ℝ) 1) ∧
    ContinuousOn (deriv (kernelPhi0 params)) (Icc (0 : ℝ) 1) ∧
    ContinuousOn (deriv (kernelPhi1 params)) (Icc (0 : ℝ) 1) ∧
    ContinuousOn (deriv (deriv (kernelPhi0 params))) (Icc (0 : ℝ) 1) ∧
    ContinuousOn (deriv (deriv (kernelPhi1 params))) (Icc (0 : ℝ) 1) := by
  let U := {p : ℝ | wolbachiaDenom params p ≠ 0}
  have hU : IsOpen U := isOpen_denom_ne_zero params
  have hIU : Icc (0 : ℝ) 1 ⊆ U := fun p hp ↦ wolbachiaDenom_ne_zero params hp
  have h0 : ContDiffOn ℝ 2 (kernelPhi0 params) U := contDiffOn_kernelPhi0 params
  have h1 : ContDiffOn ℝ 2 (kernelPhi1 params) U := contDiffOn_kernelPhi1 params
  have hd0 : ContDiffOn ℝ 1 (deriv (kernelPhi0 params)) U := by
    have hdw : ContDiffOn ℝ 1 (derivWithin (kernelPhi0 params) U) U :=
      h0.derivWithin hU.uniqueDiffOn (by norm_num)
    refine hdw.congr fun p hp ↦ ?_
    exact (derivWithin_of_isOpen hU hp).symm
  have hd1 : ContDiffOn ℝ 1 (deriv (kernelPhi1 params)) U := by
    have hdw : ContDiffOn ℝ 1 (derivWithin (kernelPhi1 params) U) U :=
      h1.derivWithin hU.uniqueDiffOn (by norm_num)
    refine hdw.congr fun p hp ↦ ?_
    exact (derivWithin_of_isOpen hU hp).symm
  have hdd0 : ContDiffOn ℝ 0 (deriv (deriv (kernelPhi0 params))) U := by
    have hdw : ContDiffOn ℝ 0 (derivWithin (deriv (kernelPhi0 params)) U) U :=
      hd0.derivWithin hU.uniqueDiffOn (by norm_num)
    refine hdw.congr fun p hp ↦ ?_
    exact (derivWithin_of_isOpen hU hp).symm
  have hdd1 : ContDiffOn ℝ 0 (deriv (deriv (kernelPhi1 params))) U := by
    have hdw : ContDiffOn ℝ 0 (derivWithin (deriv (kernelPhi1 params)) U) U :=
      hd1.derivWithin hU.uniqueDiffOn (by norm_num)
    refine hdw.congr fun p hp ↦ ?_
    exact (derivWithin_of_isOpen hU hp).symm
  exact ⟨(h0.continuousOn).mono hIU, (h1.continuousOn).mono hIU, (hd0.continuousOn).mono hIU,
    (hd1.continuousOn).mono hIU, (hdd0.continuousOn).mono hIU, (hdd1.continuousOn).mono hIU⟩

private lemma partialP_wolbachiaF_on_Icc (params : WolbachiaParams) (K : ℝ → ℝ) (t : ℝ)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    partialP (wolbachiaF params K) t p =
      wolbachiaAlpha params K t * deriv (kernelPhi1 params) p -
        wolbachiaBeta params K t * deriv (kernelPhi0 params) p := by
  let U := {q : ℝ | wolbachiaDenom params q ≠ 0}
  have hU : IsOpen U := isOpen_denom_ne_zero params
  have hpU : p ∈ U := wolbachiaDenom_ne_zero params hp
  have hd0 : HasDerivAt (kernelPhi0 params) (deriv (kernelPhi0 params) p) p :=
    (((contDiffOn_kernelPhi0 params).contDiffAt (hU.mem_nhds hpU)).differentiableAt
      (by norm_num)).hasDerivAt
  have hd1 : HasDerivAt (kernelPhi1 params) (deriv (kernelPhi1 params) p) p :=
    (((contDiffOn_kernelPhi1 params).contDiffAt (hU.mem_nhds hpU)).differentiableAt
      (by norm_num)).hasDerivAt
  have hF : HasDerivAt (wolbachiaF params K t)
      (wolbachiaAlpha params K t * deriv (kernelPhi1 params) p -
        wolbachiaBeta params K t * deriv (kernelPhi0 params) p) p := by
    have heq : wolbachiaF params K t = fun q ↦
        wolbachiaAlpha params K t * kernelPhi1 params q -
          wolbachiaBeta params K t * kernelPhi0 params q :=
      funext (wolbachiaF_eq_kernel params K t)
    rw [heq]
    exact (hd1.const_mul _).sub (hd0.const_mul _)
  rw [partialP_def]
  exact hF.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one p hp)

private lemma partialPP_wolbachiaF_on_Icc (params : WolbachiaParams) (K : ℝ → ℝ) (t : ℝ)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    partialPP (wolbachiaF params K) t p =
      wolbachiaAlpha params K t * deriv (deriv (kernelPhi1 params)) p -
        wolbachiaBeta params K t * deriv (deriv (kernelPhi0 params)) p := by
  let U := {q : ℝ | wolbachiaDenom params q ≠ 0}
  have hU : IsOpen U := isOpen_denom_ne_zero params
  have hpU : p ∈ U := wolbachiaDenom_ne_zero params hp
  have hcd0 : ContDiffOn ℝ 1 (deriv (kernelPhi0 params)) U :=
    ((contDiffOn_kernelPhi0 params).derivWithin hU.uniqueDiffOn (by norm_num)).congr
      (fun q hq ↦ (derivWithin_of_isOpen hU hq).symm)
  have hcd1 : ContDiffOn ℝ 1 (deriv (kernelPhi1 params)) U :=
    ((contDiffOn_kernelPhi1 params).derivWithin hU.uniqueDiffOn (by norm_num)).congr
      (fun q hq ↦ (derivWithin_of_isOpen hU hq).symm)
  have hd0 : HasDerivAt (deriv (kernelPhi0 params)) (deriv (deriv (kernelPhi0 params)) p) p :=
    ((hcd0.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by norm_num)).hasDerivAt
  have hd1 : HasDerivAt (deriv (kernelPhi1 params)) (deriv (deriv (kernelPhi1 params)) p) p :=
    ((hcd1.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by norm_num)).hasDerivAt
  have hP : HasDerivWithinAt (partialP (wolbachiaF params K) t)
      (wolbachiaAlpha params K t * deriv (deriv (kernelPhi1 params)) p -
        wolbachiaBeta params K t * deriv (deriv (kernelPhi0 params)) p)
      (Icc (0 : ℝ) 1) p := by
    have haux := ((hd1.const_mul (wolbachiaAlpha params K t)).sub
      (hd0.const_mul (wolbachiaBeta params K t))).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
    refine haux.congr (fun q hq ↦ ?_) (partialP_wolbachiaF_on_Icc params K t hp)
    exact partialP_wolbachiaF_on_Icc params K t hq
  rw [partialPP_def]
  exact hP.derivWithin (uniqueDiffOn_Icc_zero_one p hp)

/-- Spatial `C²` regularity `(H1')` of `wolbachiaF params K` under `HasC2CarryingCapacity K T`. -/
theorem hasSpatialC2Regularity_wolbachiaF (params : WolbachiaParams) {K : ℝ → ℝ} {T : ℝ}
    (hK : HasC2CarryingCapacity K T) :
    HasSpatialC2Regularity (wolbachiaF params K) := by
  have hα := hK.continuousOn_wolbachiaAlpha params
  have hβ := hK.continuousOn_wolbachiaBeta params
  obtain ⟨hc0, hc1, hdc0, hdc1, hddc0, hddc1⟩ := continuousOn_kernel_Icc params
  let S : Set (ℝ × ℝ) := Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1
  have hα_fst : ContinuousOn (fun q : ℝ × ℝ ↦ wolbachiaAlpha params K q.1) S :=
    hα.comp continuous_fst.continuousOn (fun _ hq ↦ hq.1)
  have hβ_fst : ContinuousOn (fun q : ℝ × ℝ ↦ wolbachiaBeta params K q.1) S :=
    hβ.comp continuous_fst.continuousOn (fun _ hq ↦ hq.1)
  have hcont_f : ContinuousOn (Function.uncurry (wolbachiaF params K)) S := by
    have heq : Function.uncurry (wolbachiaF params K) = fun q : ℝ × ℝ ↦
        wolbachiaAlpha params K q.1 * kernelPhi1 params q.2 -
          wolbachiaBeta params K q.1 * kernelPhi0 params q.2 := by
      ext ⟨t, p⟩
      exact wolbachiaF_eq_kernel params K t p
    rw [heq]
    exact (hα_fst.mul (hc1.comp continuous_snd.continuousOn (fun _ hq ↦ hq.2))).sub
      (hβ_fst.mul (hc0.comp continuous_snd.continuousOn (fun _ hq ↦ hq.2)))
  have hslice : ∀ t ∈ Ici (0 : ℝ), ContDiffOn ℝ 2 (wolbachiaF params K t) (Icc (0 : ℝ) 1) := by
    intro t _
    have hIU : Icc (0 : ℝ) 1 ⊆ {p : ℝ | wolbachiaDenom params p ≠ 0} :=
      fun p hp ↦ wolbachiaDenom_ne_zero params hp
    have heq : wolbachiaF params K t = fun p ↦
        wolbachiaAlpha params K t * kernelPhi1 params p -
          wolbachiaBeta params K t * kernelPhi0 params p :=
      funext (wolbachiaF_eq_kernel params K t)
    rw [heq]
    exact (contDiffOn_const.mul ((contDiffOn_kernelPhi1 params).mono hIU)).sub
      (contDiffOn_const.mul ((contDiffOn_kernelPhi0 params).mono hIU))
  have hcont_P : ContinuousOn (fun q : ℝ × ℝ ↦ partialP (wolbachiaF params K) q.1 q.2) S := by
    have hbase := (hα_fst.mul (hdc1.comp continuous_snd.continuousOn (fun _ hq ↦ hq.2))).sub
      (hβ_fst.mul (hdc0.comp continuous_snd.continuousOn (fun _ hq ↦ hq.2)))
    refine hbase.congr fun ⟨t, p⟩ htp ↦ ?_
    exact partialP_wolbachiaF_on_Icc params K t htp.2
  have hcont_PP : ContinuousOn (fun q : ℝ × ℝ ↦ partialPP (wolbachiaF params K) q.1 q.2) S := by
    have hbase := (hα_fst.mul (hddc1.comp continuous_snd.continuousOn (fun _ hq ↦ hq.2))).sub
      (hβ_fst.mul (hddc0.comp continuous_snd.continuousOn (fun _ hq ↦ hq.2)))
    refine hbase.congr fun ⟨t, p⟩ htp ↦ ?_
    exact partialPP_wolbachiaF_on_Icc params K t htp.2
  exact hasSpatialC2Regularity_iff.mpr ⟨hcont_f, hslice, hcont_P, hcont_PP⟩

/-- Time `T`-periodicity `(H2)` of `wolbachiaF params K` under `HasC2CarryingCapacity K T`. -/
theorem isTimePeriodic_wolbachiaF (params : WolbachiaParams) {K : ℝ → ℝ} {T : ℝ}
    (hK : HasC2CarryingCapacity K T) :
    IsTimePeriodic (wolbachiaF params K) T := by
  obtain ⟨hKc, -⟩ := hasC2CarryingCapacity_iff.mp hK
  obtain ⟨hT, -, hKper, -⟩ := hasCarryingCapacityHyp_iff.mp hKc
  refine isTimePeriodic_iff.mpr ⟨hT, fun t ht p _ ↦ ?_⟩
  have hd_per := hK.derivWithin_periodic t ht
  have hK_per := hKper t ht
  simp only [wolbachiaF_apply, wolbachiaAlpha_apply, wolbachiaBeta_apply, hd_per, hK_per]

/-- Zero-boundary hypothesis `(H3)` for `wolbachiaF params K`. -/
theorem hasZeroBoundary_wolbachiaF (params : WolbachiaParams) (K : ℝ → ℝ) :
    HasZeroBoundary (wolbachiaF params K) :=
  hasZeroBoundary_iff.mpr fun t _ ↦ ⟨wolbachiaF_zero params K t, wolbachiaF_one params K t⟩

/-! ### Boundary derivatives, period integrals, `(H4)`, `(H6)`, and `(H5)` -/

/-- Exact boundary derivative `∂_p f(t, 0) = -β(t) / b₁⁰`. -/
theorem partialP_wolbachiaF_zero (params : WolbachiaParams) (K : ℝ → ℝ) (t : ℝ) :
    partialP (wolbachiaF params K) t 0 = -wolbachiaBeta params K t / params.b1 := by
  let H0 : ℝ → ℝ := fun p ↦
    ((1 - p) / wolbachiaDenom params p) * (wolbachiaAlpha params K t * p - wolbachiaBeta params K t)
  have hd_den : DifferentiableAt ℝ (wolbachiaDenom params) 0 :=
    ((contDiffOn_wolbachiaDenom params).differentiableOn (by norm_num) 0
      (mem_univ 0)).differentiableAt univ_mem
  have hd_H0 : DifferentiableAt ℝ H0 0 := by
    have hden0 : wolbachiaDenom params 0 ≠ 0 := by
      rw [wolbachiaDenom_zero]
      exact params.b1_pos.ne'
    exact ((differentiableAt_const 1 |>.sub differentiableAt_id).div hd_den hden0).mul
      ((differentiableAt_const _ |>.mul differentiableAt_id).sub (differentiableAt_const _))
  have hd_prod : HasDerivAt (fun p ↦ p * H0 p) (1 * H0 0 + 0 * deriv H0 0) 0 :=
    (hasDerivAt_id 0).mul hd_H0.hasDerivAt
  have heq : wolbachiaF params K t = fun p ↦ p * H0 p := by
    ext p
    simp only [wolbachiaF_apply, H0]
    ring
  rw [partialP_def, heq]
  have hd_within := hd_prod.hasDerivWithinAt (s := Icc (0 : ℝ) 1)
  rw [hd_within.derivWithin (uniqueDiffOn_Icc_zero_one 0 (left_mem_Icc.mpr zero_le_one))]
  simp only [H0, sub_zero, wolbachiaDenom_zero, mul_zero, zero_sub, one_mul]
  ring

/-- Exact boundary derivative `∂_p f(t, 1) = (β(t) - α(t)) / b₂⁰`. -/
theorem partialP_wolbachiaF_one (params : WolbachiaParams) (K : ℝ → ℝ) (t : ℝ) :
    partialP (wolbachiaF params K) t 1 =
      (wolbachiaBeta params K t - wolbachiaAlpha params K t) / params.b2 := by
  let H1 : ℝ → ℝ := fun p ↦
    (p / wolbachiaDenom params p) * (wolbachiaAlpha params K t * p - wolbachiaBeta params K t)
  have hd_den : DifferentiableAt ℝ (wolbachiaDenom params) 1 :=
    ((contDiffOn_wolbachiaDenom params).differentiableOn (by norm_num) 1
      (mem_univ 1)).differentiableAt univ_mem
  have hd_H1 : DifferentiableAt ℝ H1 1 := by
    have hden1 : wolbachiaDenom params 1 ≠ 0 := by
      rw [wolbachiaDenom_one]
      exact params.b2_pos.ne'
    exact (differentiableAt_id.div hd_den hden1).mul
      ((differentiableAt_const _ |>.mul differentiableAt_id).sub (differentiableAt_const _))
  have hd_1mp : HasDerivAt (fun p : ℝ ↦ 1 - p) (-1) 1 :=
    (hasDerivAt_id (1 : ℝ)).const_sub (1 : ℝ)
  have hd_prod : HasDerivAt (fun p ↦ (1 - p) * H1 p)
      ((-1) * H1 1 + (1 - 1) * deriv H1 1) 1 :=
    hd_1mp.mul hd_H1.hasDerivAt
  have heq : wolbachiaF params K t = fun p ↦ (1 - p) * H1 p := by
    ext p
    simp only [wolbachiaF_apply, H1]
    ring
  rw [partialP_def, heq]
  have hd_within := hd_prod.hasDerivWithinAt (s := Icc (0 : ℝ) 1)
  rw [hd_within.derivWithin (uniqueDiffOn_Icc_zero_one 1 (right_mem_Icc.mpr zero_le_one))]
  simp only [H1, sub_self, zero_mul, add_zero, wolbachiaDenom_one, mul_one]
  ring

/-- Vanishing period integral `∫₀ᵀ (K'(t) / K(t)) dt = 0` via `log K(T) - log K(0) = 0`. -/
theorem integral_derivWithin_div_self_eq_zero {K : ℝ → ℝ} {T : ℝ}
    (hK : HasC2CarryingCapacity K T) :
    ∫ t in (0 : ℝ)..T, derivWithin K (Ici (0 : ℝ)) t / K t = 0 := by
  obtain ⟨hKc, hKcd⟩ := hasC2CarryingCapacity_iff.mp hK
  obtain ⟨hT, hKcont, hKper, -⟩ := hasCarryingCapacityHyp_iff.mp hKc
  have hcont_log : ContinuousOn (fun t ↦ Real.log (K t)) (Icc (0 : ℝ) T) := fun t ht ↦
    ((hKcont t (Icc_subset_Ici_self ht)).mono Icc_subset_Ici_self).log
      (hKc.pos_of_nonneg ht.1).ne'
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt (fun s ↦ Real.log (K s)) (derivWithin K (Ici (0 : ℝ)) t / K t) t := by
    intro t ht
    have ht_nonneg : t ∈ Ici (0 : ℝ) := le_of_lt ht.1
    have hd_K : HasDerivAt K (derivWithin K (Ici (0 : ℝ)) t) t :=
      ((hKcd.differentiableOn (by norm_num) t ht_nonneg).hasDerivWithinAt).hasDerivAt
        (Ici_mem_nhds ht.1)
    exact (Real.hasDerivAt_log (hKc.pos_of_nonneg ht_nonneg).ne').comp t hd_K |>.congr_deriv
      (by rw [div_eq_mul_inv, mul_comm])
  have hint : IntervalIntegrable (fun t ↦ derivWithin K (Ici (0 : ℝ)) t / K t) volume 0 T :=
    (hK.contDiffOn_logDeriv.continuousOn.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
      hT.le
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hcont_log hderiv hint]
  have hKT : K T = K 0 := by simpa using hKper 0 le_rfl
  rw [hKT, sub_self]

/-- Period integral of `wolbachiaAlpha params K`. -/
theorem integral_wolbachiaAlpha (params : WolbachiaParams) {K : ℝ → ℝ} {T : ℝ}
    (hK : HasC2CarryingCapacity K T) :
    ∫ t in (0 : ℝ)..T, wolbachiaAlpha params K t = params.sh * params.d2 * params.b1 * T := by
  have hT : 0 < T := (hasCarryingCapacityHyp_iff.mp (hasC2CarryingCapacity_iff.mp hK).1).1
  have hint_ld : IntervalIntegrable (fun t ↦ derivWithin K (Ici (0 : ℝ)) t / K t) volume 0 T :=
    (hK.contDiffOn_logDeriv.continuousOn.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
      hT.le
  have heq : (fun t ↦ wolbachiaAlpha params K t) = fun t ↦
      params.sh * params.d2 * params.b1 +
        (params.sh * params.b1) * (derivWithin K (Ici (0 : ℝ)) t / K t) := by
    ext t
    simp only [wolbachiaAlpha_apply]
    ring
  rw [heq, intervalIntegral.integral_add intervalIntegrable_const (hint_ld.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_derivWithin_div_self_eq_zero hK, mul_zero, add_zero, sub_zero, smul_eq_mul]
  ring

/-- Period integral of `wolbachiaBeta params K`. -/
theorem integral_wolbachiaBeta (params : WolbachiaParams) {K : ℝ → ℝ} {T : ℝ}
    (hK : HasC2CarryingCapacity K T) :
    ∫ t in (0 : ℝ)..T, wolbachiaBeta params K t =
      (params.d2 * params.b1 - params.d1 * params.b2) * T := by
  have hT : 0 < T := (hasCarryingCapacityHyp_iff.mp (hasC2CarryingCapacity_iff.mp hK).1).1
  have hint_ld : IntervalIntegrable (fun t ↦ derivWithin K (Ici (0 : ℝ)) t / K t) volume 0 T :=
    (hK.contDiffOn_logDeriv.continuousOn.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
      hT.le
  have heq : (fun t ↦ wolbachiaBeta params K t) = fun t ↦
      (params.d2 * params.b1 - params.d1 * params.b2) +
        (params.b1 - params.b2) * (derivWithin K (Ici (0 : ℝ)) t / K t) := by
    ext t
    simp only [wolbachiaBeta_apply]
    ring
  rw [heq, intervalIntegral.integral_add intervalIntegrable_const (hint_ld.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_derivWithin_div_self_eq_zero hK, mul_zero, add_zero, sub_zero, smul_eq_mul]
  ring

/-- Mean boundary derivative at `p = 0`. -/
theorem mean_partialP_wolbachiaF_zero (params : WolbachiaParams) {K : ℝ → ℝ} {T : ℝ}
    (hK : HasC2CarryingCapacity K T) :
    (1 / T) * (∫ t in (0 : ℝ)..T, partialP (wolbachiaF params K) t 0) =
      params.d1 * params.b2 / params.b1 - params.d2 := by
  have heq : (fun t ↦ partialP (wolbachiaF params K) t 0) =
      fun t ↦ (-1 / params.b1) * wolbachiaBeta params K t := by
    ext t
    rw [partialP_wolbachiaF_zero]
    ring
  rw [heq, intervalIntegral.integral_const_mul, integral_wolbachiaBeta params hK]
  have hT : T ≠ 0 := (hasCarryingCapacityHyp_iff.mp (hasC2CarryingCapacity_iff.mp hK).1).1.ne'
  have hb1 : params.b1 ≠ 0 := params.b1_pos.ne'
  field_simp
  ring

/-- Mean boundary derivative at `p = 1`. -/
theorem mean_partialP_wolbachiaF_one (params : WolbachiaParams) {K : ℝ → ℝ} {T : ℝ}
    (hK : HasC2CarryingCapacity K T) :
    (1 / T) * (∫ t in (0 : ℝ)..T, partialP (wolbachiaF params K) t 1) =
      (params.d2 * params.b1 / params.b2) * (1 - params.sh) - params.d1 := by
  have hTpos : 0 < T := (hasCarryingCapacityHyp_iff.mp (hasC2CarryingCapacity_iff.mp hK).1).1
  have hint_α : IntervalIntegrable (wolbachiaAlpha params K) volume 0 T :=
    ((hK.continuousOn_wolbachiaAlpha params).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
      hTpos.le
  have hint_β : IntervalIntegrable (wolbachiaBeta params K) volume 0 T :=
    ((hK.continuousOn_wolbachiaBeta params).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
      hTpos.le
  have heq : (fun t ↦ partialP (wolbachiaF params K) t 1) =
      fun t ↦ (1 / params.b2) * (wolbachiaBeta params K t - wolbachiaAlpha params K t) := by
    ext t
    rw [partialP_wolbachiaF_one]
    ring
  rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint_β hint_α,
    integral_wolbachiaBeta params hK, integral_wolbachiaAlpha params hK]
  have hT : T ≠ 0 := hTpos.ne'
  have hb2 : params.b2 ≠ 0 := params.b2_pos.ne'
  field_simp
  ring

/-- Negative boundary mean derivative hypothesis `(H4)` for `wolbachiaF params K`. -/
theorem hasNegBoundaryMeanDeriv_wolbachiaF (params : WolbachiaParams) {K : ℝ → ℝ} {T : ℝ}
    (hK : HasC2CarryingCapacity K T) :
    HasNegBoundaryMeanDeriv (wolbachiaF params K) T := by
  rw [hasNegBoundaryMeanDeriv_iff, mean_partialP_wolbachiaF_zero params hK,
    mean_partialP_wolbachiaF_one params hK]
  refine ⟨?_, ?_⟩
  · have h := (div_lt_iff₀ params.b1_pos).mpr params.bistable_cond_zero
    linarith
  · have h := (div_lt_iff₀ params.b2_pos).mpr params.bistable_cond_one
    rw [mul_div_right_comm] at h
    linarith

/-- Standing ODE hypotheses `(H1')` + `(H2)`–`(H4)` for `wolbachiaF params K` under `(H12)`. -/
theorem hasBistableODEHyps_wolbachiaF (params : WolbachiaParams) {K : ℝ → ℝ} {T : ℝ}
    (hK : HasC2CarryingCapacity K T) :
    HasBistableODEHyps (wolbachiaF params K) T :=
  hasBistableODEHyps_iff.mpr ⟨hasSpatialC2Regularity_wolbachiaF params hK,
    isTimePeriodic_wolbachiaF params hK, hasZeroBoundary_wolbachiaF params K,
    hasNegBoundaryMeanDeriv_wolbachiaF params hK⟩

/-- Explicit closed form of `meanNonlinearity (wolbachiaF params K) T p`. -/
theorem meanNonlinearity_wolbachiaF (params : WolbachiaParams) {K : ℝ → ℝ} {T : ℝ}
    (hK : HasC2CarryingCapacity K T) (p : ℝ) :
    meanNonlinearity (wolbachiaF params K) T p =
      (p * (1 - p) / wolbachiaDenom params p) *
        (params.sh * params.d2 * params.b1 * (p - wolbachiaThetaBar params)) := by
  have hTpos : 0 < T := (hasCarryingCapacityHyp_iff.mp (hasC2CarryingCapacity_iff.mp hK).1).1
  have hint_α : IntervalIntegrable (wolbachiaAlpha params K) volume 0 T :=
    ((hK.continuousOn_wolbachiaAlpha params).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
      hTpos.le
  have hint_β : IntervalIntegrable (wolbachiaBeta params K) volume 0 T :=
    ((hK.continuousOn_wolbachiaBeta params).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
      hTpos.le
  have heq : (fun t ↦ wolbachiaF params K t p) = fun t ↦
      (p * (1 - p) / wolbachiaDenom params p) *
        (p * wolbachiaAlpha params K t - wolbachiaBeta params K t) := by
    ext t
    simp only [wolbachiaF_apply]
    ring
  rw [meanNonlinearity_def, heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hint_α.const_mul p) hint_β,
    intervalIntegral.integral_const_mul, integral_wolbachiaAlpha params hK,
    integral_wolbachiaBeta params hK, wolbachiaThetaBar_apply]
  have hT : T ≠ 0 := hTpos.ne'
  have hsh : params.sh ≠ 0 := params.sh_pos.ne'
  have hd2 : params.d2 ≠ 0 := params.d2_pos.ne'
  have hb1 : params.b1 ≠ 0 := params.b1_pos.ne'
  field_simp

/-- Mean nonlinearity bistability `(H6)` for `wolbachiaF params K` with threshold
`wolbachiaThetaBar params`. -/
theorem hasBistableMean_wolbachiaF (params : WolbachiaParams) {K : ℝ → ℝ} {T : ℝ}
    (hK : HasC2CarryingCapacity K T) :
    HasBistableMean (meanNonlinearity (wolbachiaF params K) T) := by
  let θ := wolbachiaThetaBar params
  have hθ : θ ∈ Ioo (0 : ℝ) 1 := wolbachiaThetaBar_mem_Ioo params
  have hfm : ∀ p : ℝ, meanNonlinearity (wolbachiaF params K) T p =
      (p * (1 - p) / wolbachiaDenom params p) * (params.sh * params.d2 * params.b1 * (p - θ)) :=
    meanNonlinearity_wolbachiaF params hK
  have hcoeff_pos : 0 < params.sh * params.d2 * params.b1 :=
    mul_pos (mul_pos params.sh_pos params.d2_pos) params.b1_pos
  have hderiv : 0 < derivWithin (meanNonlinearity (wolbachiaF params K) T) (Icc (0 : ℝ) 1) θ := by
    let H : ℝ → ℝ := fun p ↦
      (p * (1 - p) / wolbachiaDenom params p) * (params.sh * params.d2 * params.b1)
    have hden_θ : wolbachiaDenom params θ ≠ 0 :=
      wolbachiaDenom_ne_zero params (Ioo_subset_Icc_self hθ)
    have hd_den : DifferentiableAt ℝ (wolbachiaDenom params) θ :=
      ((contDiffOn_wolbachiaDenom params).differentiableOn (by norm_num) θ
        (mem_univ θ)).differentiableAt univ_mem
    have hd_H : DifferentiableAt ℝ H θ :=
      (((differentiableAt_id.mul (differentiableAt_const 1 |>.sub differentiableAt_id)).div
        hd_den hden_θ).mul (differentiableAt_const _))
    have hd_lin : HasDerivAt (fun p : ℝ ↦ p - θ) 1 θ :=
      (hasDerivAt_id θ).sub_const θ
    have hd_prod : HasDerivAt (fun p ↦ H p * (p - θ))
        (deriv H θ * (θ - θ) + H θ * 1) θ :=
      hd_H.hasDerivAt.mul hd_lin
    have hfm_eq : meanNonlinearity (wolbachiaF params K) T = fun p ↦ H p * (p - θ) := by
      ext p
      rw [hfm p]
      simp only [H]
      ring
    rw [hfm_eq, (hd_prod.hasDerivWithinAt (s := Icc (0 : ℝ) 1)).derivWithin
      (uniqueDiffOn_Icc_zero_one θ (Ioo_subset_Icc_self hθ))]
    simp only [H, sub_self, mul_zero, zero_add, mul_one]
    have hden_pos : 0 < wolbachiaDenom params θ :=
      wolbachiaDenom_pos params (Ioo_subset_Icc_self hθ)
    exact mul_pos (div_pos (mul_pos hθ.1 (sub_pos.mpr hθ.2)) hden_pos) hcoeff_pos
  refine hasBistableMean_iff.mpr ⟨θ, hθ, ?_, ?_, ?_, ?_, ?_, hderiv⟩
  · rw [hfm 0]
    simp
  · rw [hfm θ]
    simp
  · rw [hfm 1]
    simp
  · intro p hp
    rw [hfm p]
    have hpIcc : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le, (hp.2.trans hθ.2).le⟩
    have h1p : 0 < 1 - p := sub_pos.mpr (hp.2.trans hθ.2)
    have hden : 0 < wolbachiaDenom params p := wolbachiaDenom_pos params hpIcc
    have hfac : 0 < p * (1 - p) / wolbachiaDenom params p := div_pos (mul_pos hp.1 h1p) hden
    have hneg : params.sh * params.d2 * params.b1 * (p - θ) < 0 :=
      mul_neg_of_pos_of_neg hcoeff_pos (sub_neg.mpr hp.2)
    exact mul_neg_of_pos_of_neg hfac hneg
  · intro p hp
    rw [hfm p]
    have hpIcc : p ∈ Icc (0 : ℝ) 1 := ⟨(hθ.1.trans hp.1).le, hp.2.le⟩
    have h1p : 0 < 1 - p := sub_pos.mpr hp.2
    have hden : 0 < wolbachiaDenom params p := wolbachiaDenom_pos params hpIcc
    have hfac : 0 < p * (1 - p) / wolbachiaDenom params p :=
      div_pos (mul_pos (hθ.1.trans hp.1) h1p) hden
    have hpos : 0 < params.sh * params.d2 * params.b1 * (p - θ) :=
      mul_pos hcoeff_pos (sub_pos.mpr hp.1)
    exact mul_pos hfac hpos

/-- Control weight hypothesis `(H5)` for `wolbachiaG params`. -/
theorem hasControlWeightHyp_wolbachiaG (params : WolbachiaParams) :
    HasControlWeightHyp (wolbachiaG params) := by
  have hcont_num : ContDiffOn ℝ 1 (fun p : ℝ ↦ params.b1 * (1 - p) * (1 - params.sh * p))
      (Icc (0 : ℝ) 1) :=
    (contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_id)).mul
      (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id))
  have hcont_den : ContDiffOn ℝ 1 (wolbachiaDenom params) (Icc (0 : ℝ) 1) :=
    ((contDiffOn_wolbachiaDenom params).of_le (by norm_num)).mono (subset_univ _)
  have hcd : ContDiffOn ℝ 1 (wolbachiaG params) (Icc (0 : ℝ) 1) := by
    have heq : wolbachiaG params = fun p ↦
        params.b1 * (1 - p) * (1 - params.sh * p) / wolbachiaDenom params p :=
      wolbachiaG_def params
    rw [heq]
    exact hcont_num.div hcont_den (fun _ hp ↦ wolbachiaDenom_ne_zero params hp)
  have hLip : ∃ L : ℝ≥0, LipschitzOnWith L (wolbachiaG params) (Icc (0 : ℝ) 1) :=
    hcd.exists_lipschitzOnWith one_ne_zero (convex_Icc (0 : ℝ) 1) isCompact_Icc
  have hAnti : StrictAntiOn (wolbachiaG params) (Icc (0 : ℝ) 1) := by
    intro q hq p hp hqp
    simp only [wolbachiaG_apply]
    have hDq : 0 < wolbachiaDenom params q := wolbachiaDenom_pos params hq
    have hDp : 0 < wolbachiaDenom params p := wolbachiaDenom_pos params hp
    rw [div_lt_div_iff₀ hDp hDq]
    let N : ℝ → ℝ := fun x ↦ params.b1 * (1 - x) * (1 - params.sh * x)
    have hNq_pos : 0 < N q := by
      have h1q : 0 < 1 - q := sub_pos.mpr (hqp.trans_le hp.2)
      have hshq : 0 < 1 - params.sh * q := by
        have : params.sh * q ≤ 1 * q := mul_le_mul_of_nonneg_right params.sh_le_one hq.1
        linarith
      exact mul_pos (mul_pos params.b1_pos h1q) hshq
    have hNq_gt_Np : N p < N q := by
      have h1p_nonneg : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
      have hshp_nonneg : 0 ≤ 1 - params.sh * p := by
        have : params.sh * p ≤ 1 * p := mul_le_mul_of_nonneg_right params.sh_le_one hp.1
        linarith
      have h1p_lt : 1 - p < 1 - q := sub_lt_sub_left hqp 1
      have hshp_le : 1 - params.sh * p ≤ 1 - params.sh * q := by
        linarith [mul_le_mul_of_nonneg_left hqp.le params.sh_pos.le]
      have h1 : params.b1 * (1 - p) < params.b1 * (1 - q) :=
        mul_lt_mul_of_pos_left h1p_lt params.b1_pos
      have h2 : params.b1 * (1 - p) * (1 - params.sh * p) ≤
          params.b1 * (1 - p) * (1 - params.sh * q) :=
        mul_le_mul_of_nonneg_left hshp_le (mul_nonneg params.b1_pos.le h1p_nonneg)
      have h3 : params.b1 * (1 - p) * (1 - params.sh * q) <
          params.b1 * (1 - q) * (1 - params.sh * q) :=
        mul_lt_mul_of_pos_right h1 (lt_of_le_of_lt hshp_nonneg (by
          linarith [mul_lt_mul_of_pos_left hqp params.sh_pos]))
      exact h2.trans_lt h3
    have hdiff_id : N q * wolbachiaDenom params p - N p * wolbachiaDenom params q =
        params.b2 * ((p - q) * N q + q * (N q - N p)) := by
      simp only [N, wolbachiaDenom_apply]
      ring
    have hpos : 0 < params.b2 * ((p - q) * N q + q * (N q - N p)) :=
      mul_pos params.b2_pos (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hqp) hNq_pos)
        (mul_nonneg hq.1 (sub_pos.mpr hNq_gt_Np).le))
    linarith [hdiff_id]
  exact hasControlWeightHyp_iff.mpr ⟨hLip, hAnti, wolbachiaG_zero params, wolbachiaG_one params⟩

/-! ### Erratum counterexample: `HasC2CarryingCapacity` does not imply `HasJointC2Regularity` -/

/-- Explicit `2`-periodic `C²` carrying capacity `K(t) = 2 + sin²(π t) |sin(π t)|` which fails
to be `C³` at `t = 1`. -/
noncomputable def counterexampleCarryingCapacity (t : ℝ) : ℝ :=
  2 + (Real.sin (Real.pi * t)) ^ 2 * |Real.sin (Real.pi * t)|

theorem counterexampleCarryingCapacity_def :
    counterexampleCarryingCapacity = fun t ↦
      2 + (Real.sin (Real.pi * t)) ^ 2 * |Real.sin (Real.pi * t)| := by rfl

@[simp, grind =]
theorem counterexampleCarryingCapacity_apply (t : ℝ) :
    counterexampleCarryingCapacity t =
      2 + (Real.sin (Real.pi * t)) ^ 2 * |Real.sin (Real.pi * t)| := by rfl

private lemma hasDerivAt_sin_pi_mul (t : ℝ) :
    HasDerivAt (fun x ↦ Real.sin (Real.pi * x)) (Real.pi * Real.cos (Real.pi * t)) t := by
  have h := (Real.hasDerivAt_sin (Real.pi * t)).comp t ((hasDerivAt_id t).const_mul Real.pi)
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_sq_mul_abs (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y ^ 2 * |y|) (3 * x * |x|) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun y : ℝ ↦ y ^ 2 * |y|) =ᶠ[𝓝 x] (fun y : ℝ ↦ (-1 : ℝ) * y ^ 3) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [abs_of_neg hy]
      ring
    have hd : HasDerivAt (fun y : ℝ ↦ (-1 : ℝ) * y ^ 3) (-(3 * x ^ 2)) x :=
      ((hasDerivAt_pow 3 x).const_mul (-1 : ℝ)).congr_deriv (by norm_num)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg hx]
    ring
  · rw [mul_zero, zero_mul]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, sub_zero, smul_eq_mul, mul_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one hc)] with y hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [zero_pow (by norm_num : 2 ≠ 0), abs_zero, mul_zero, sub_zero]
    rw [abs_mul, abs_pow, abs_abs]
    have hy_lt : |y| < min 1 c := by simpa [Real.dist_eq] using hy
    have hy1 : |y| < 1 := lt_of_lt_of_le hy_lt (min_le_left _ _)
    have hyc : |y| < c := lt_of_lt_of_le hy_lt (min_le_right _ _)
    have hy2 : |y| ^ 2 ≤ c := by nlinarith [abs_nonneg y]
    nlinarith [abs_nonneg y]
  · have hev : (fun y : ℝ ↦ y ^ 2 * |y|) =ᶠ[𝓝 x] (fun y : ℝ ↦ y ^ 3) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [abs_of_pos hy]
      ring
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * x ^ 2) x :=
      (hasDerivAt_pow 3 x).congr_deriv (by norm_num)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos hx]
    ring

private lemma hasDerivAt_three_mul_abs (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ 3 * y * |y|) (6 * |x|) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun y : ℝ ↦ 3 * y * |y|) =ᶠ[𝓝 x] (fun y : ℝ ↦ -3 * y ^ 2) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [abs_of_neg hy]
      ring
    have hd : HasDerivAt (fun y : ℝ ↦ -3 * y ^ 2) (-3 * (2 * x)) x :=
      ((hasDerivAt_pow 2 x).const_mul (-3 : ℝ)).congr_deriv (by norm_num)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg hx]
    ring
  · rw [abs_zero, mul_zero]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, mul_zero, sub_zero, smul_eq_mul]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hc (by norm_num : (0 : ℝ) < 3))] with y hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [abs_zero, mul_zero, sub_zero]
    rw [abs_mul, abs_mul, abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hyc : |y| < c / 3 := by simpa [Real.dist_eq] using hy
    nlinarith [abs_nonneg y]
  · have hev : (fun y : ℝ ↦ 3 * y * |y|) =ᶠ[𝓝 x] (fun y : ℝ ↦ 3 * y ^ 2) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [abs_of_pos hy]
      ring
    have hd : HasDerivAt (fun y : ℝ ↦ 3 * y ^ 2) (3 * (2 * x)) x :=
      ((hasDerivAt_pow 2 x).const_mul (3 : ℝ)).congr_deriv (by norm_num)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos hx]
    ring

private lemma contDiff_sq_mul_abs : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2 * |x|) := by
  have h1 : deriv (fun x : ℝ ↦ x ^ 2 * |x|) = fun x : ℝ ↦ 3 * x * |x| :=
    funext fun x ↦ (hasDerivAt_sq_mul_abs x).deriv
  have h2 : deriv (fun x : ℝ ↦ 3 * x * |x|) = fun x : ℝ ↦ 6 * |x| :=
    funext fun x ↦ (hasDerivAt_three_mul_abs x).deriv
  have hd0 : Differentiable ℝ (fun x : ℝ ↦ x ^ 2 * |x|) :=
    fun x ↦ (hasDerivAt_sq_mul_abs x).differentiableAt
  have hd1 : Differentiable ℝ (fun x : ℝ ↦ 3 * x * |x|) :=
    fun x ↦ (hasDerivAt_three_mul_abs x).differentiableAt
  have hc2 : ContDiff ℝ 0 (fun x : ℝ ↦ 6 * |x|) :=
    contDiff_zero.mpr (continuous_const.mul continuous_abs)
  have hc1 : ContDiff ℝ 1 (fun x : ℝ ↦ 3 * x * |x|) :=
    (contDiff_succ_iff_deriv (n := (0 : ℕ∞ω))).mpr ⟨hd1, by simp, by rw [h2]; exact hc2⟩
  exact (contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mpr ⟨hd0, by simp, by rw [h1]; exact hc1⟩

private lemma contDiff_counterexample : ContDiff ℝ 2 counterexampleCarryingCapacity := by
  have hsin : ContDiff ℝ 2 (fun t : ℝ ↦ Real.sin (Real.pi * t)) :=
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).of_le le_top
  have heq : counterexampleCarryingCapacity =
      fun t ↦ 2 + (fun x : ℝ ↦ x ^ 2 * |x|) (Real.sin (Real.pi * t)) := by
    ext t
    simp only [counterexampleCarryingCapacity_apply]
  rw [heq]
  exact contDiff_const.add (contDiff_sq_mul_abs.comp hsin)

/-- `counterexampleCarryingCapacity` satisfies `(H12)` (`hyp_Kreg`) with period `T = 2`. -/
theorem counterexampleCarryingCapacity_hasC2 :
    HasC2CarryingCapacity counterexampleCarryingCapacity 2 := by
  have hpos : ∀ t : ℝ, 0 < counterexampleCarryingCapacity t := by
    intro t
    rw [counterexampleCarryingCapacity_apply]
    have hnn : 0 ≤ (Real.sin (Real.pi * t)) ^ 2 * |Real.sin (Real.pi * t)| :=
      mul_nonneg (sq_nonneg _) (abs_nonneg _)
    linarith
  have hper : ∀ t ∈ Ici (0 : ℝ),
      counterexampleCarryingCapacity (t + 2) = counterexampleCarryingCapacity t := by
    intro t _
    simp only [counterexampleCarryingCapacity_apply]
    have hs : Real.sin (Real.pi * (t + 2)) = Real.sin (Real.pi * t) := by
      have : Real.pi * (t + 2) = Real.pi * t + 2 * Real.pi := by ring
      rw [this, Real.sin_add_two_pi]
    rw [hs]
  refine hasC2CarryingCapacity_iff.mpr ⟨hasCarryingCapacityHyp_iff.mpr
    ⟨by norm_num, contDiff_counterexample.continuous.continuousOn, hper, fun t _ ↦ hpos t⟩,
    contDiff_counterexample.contDiffOn⟩

private lemma not_differentiableAt_abs_sin_pi :
    ¬ DifferentiableAt ℝ (fun t ↦ |Real.sin (Real.pi * t)|) 1 := by
  intro hd
  have hL : HasDerivWithinAt (fun t ↦ |Real.sin (Real.pi * t)|) (-Real.pi)
      (Icc (1 / 2 : ℝ) 1) 1 := by
    have hEq : EqOn (fun t ↦ |Real.sin (Real.pi * t)|) (fun t ↦ Real.sin (Real.pi * t))
        (Icc (1 / 2 : ℝ) 1) := fun t ht ↦
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, ht.1])
        (by nlinarith [Real.pi_pos, ht.2]))
    have hd1 : HasDerivWithinAt (fun t ↦ Real.sin (Real.pi * t)) (-Real.pi)
        (Icc (1 / 2 : ℝ) 1) 1 := by
      have h := (hasDerivAt_sin_pi_mul 1).hasDerivWithinAt (s := Icc (1 / 2 : ℝ) 1)
      exact h.congr_deriv (by simp [Real.cos_pi])
    exact hd1.congr hEq (hEq ⟨by norm_num, le_rfl⟩)
  have hR : HasDerivWithinAt (fun t ↦ |Real.sin (Real.pi * t)|) Real.pi
      (Icc (1 : ℝ) (3 / 2)) 1 := by
    have hEq : EqOn (fun t ↦ |Real.sin (Real.pi * t)|) (fun t ↦ (-1 : ℝ) * Real.sin (Real.pi * t))
        (Icc (1 : ℝ) (3 / 2)) := fun t ht ↦ by
      dsimp only
      rw [neg_one_mul]
      apply abs_of_nonpos
      have hsub : Real.sin (Real.pi * t) = -Real.sin (Real.pi * t - Real.pi) := by
        rw [← Real.sin_add_pi (Real.pi * t - Real.pi)]
        ring_nf
      rw [hsub, neg_nonpos]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, ht.1])
        (by nlinarith [Real.pi_pos, ht.2])
    have hd1 : HasDerivWithinAt (fun t ↦ (-1 : ℝ) * Real.sin (Real.pi * t)) Real.pi
        (Icc (1 : ℝ) (3 / 2)) 1 := by
      have h := ((hasDerivAt_sin_pi_mul 1).const_mul (-1 : ℝ)).hasDerivWithinAt
        (s := Icc (1 : ℝ) (3 / 2))
      exact h.congr_deriv (by simp [Real.cos_pi])
    exact hd1.congr hEq (hEq ⟨le_rfl, by norm_num⟩)
  have huniqL := (uniqueDiffOn_Icc (by norm_num : (1 / 2 : ℝ) < 1) 1 ⟨by norm_num, le_rfl⟩)
  have huniqR := (uniqueDiffOn_Icc (by norm_num : (1 : ℝ) < 3 / 2) 1 ⟨le_rfl, by norm_num⟩)
  have hd_eqL := huniqL.eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hL
  have hd_eqR := huniqR.eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hR
  linarith [Real.pi_pos]

private lemma not_differentiableAt_deriv2_counterexample :
    ¬ DifferentiableAt ℝ (deriv (deriv counterexampleCarryingCapacity)) 1 := by
  let K := counterexampleCarryingCapacity
  have hd1 : ∀ t : ℝ, deriv K t =
      3 * Real.sin (Real.pi * t) * |Real.sin (Real.pi * t)| * (Real.pi * Real.cos (Real.pi * t)) :=
    fun t ↦ by
      have hg := (hasDerivAt_sq_mul_abs (Real.sin (Real.pi * t))).comp t (hasDerivAt_sin_pi_mul t)
      have heq : K = fun x ↦ 2 + (fun y : ℝ ↦ y ^ 2 * |y|) (Real.sin (Real.pi * x)) := by
        ext x
        simp only [K, counterexampleCarryingCapacity_apply]
      rw [heq]
      exact (hg.const_add (2 : ℝ)).deriv
  have hd2 : ∀ t : ℝ, deriv (deriv K) t =
      6 * |Real.sin (Real.pi * t)| * (Real.pi * Real.cos (Real.pi * t)) ^ 2 -
        3 * Real.pi ^ 2 * (Real.sin (Real.pi * t)) ^ 2 * |Real.sin (Real.pi * t)| := fun t ↦ by
    have heq : deriv K = fun x ↦
        (fun y : ℝ ↦ 3 * y * |y|) (Real.sin (Real.pi * x)) * (Real.pi * Real.cos (Real.pi * x)) :=
      funext hd1
    have hcos : HasDerivAt (fun x ↦ Real.pi * Real.cos (Real.pi * x))
        (-Real.pi ^ 2 * Real.sin (Real.pi * t)) t := by
      have h := ((Real.hasDerivAt_cos (Real.pi * t)).comp t
        (hasDerivAt_id t |>.const_mul Real.pi)).const_mul Real.pi
      exact h.congr_deriv (by ring)
    have hprod : HasDerivAt (deriv K)
        (6 * |Real.sin (Real.pi * t)| * (Real.pi * Real.cos (Real.pi * t)) *
          (Real.pi * Real.cos (Real.pi * t)) +
          3 * Real.sin (Real.pi * t) * |Real.sin (Real.pi * t)| *
            (-Real.pi ^ 2 * Real.sin (Real.pi * t))) t := by
      rw [heq]
      exact ((hasDerivAt_three_mul_abs (Real.sin (Real.pi * t))).comp t
        (hasDerivAt_sin_pi_mul t)).mul hcos
    rw [hprod.deriv]
    ring
  intro hd
  have heq2 : deriv (deriv K) = fun t ↦
      6 * |Real.sin (Real.pi * t)| * (Real.pi * Real.cos (Real.pi * t)) ^ 2 -
        3 * Real.pi ^ 2 * ((fun y : ℝ ↦ y ^ 2 * |y|) (Real.sin (Real.pi * t))) := by
    ext t
    rw [hd2 t]
    ring
  have hsmooth_tail : DifferentiableAt ℝ
      (fun t ↦ 3 * Real.pi ^ 2 * ((fun y : ℝ ↦ y ^ 2 * |y|) (Real.sin (Real.pi * t)))) 1 :=
    (((hasDerivAt_sq_mul_abs (Real.sin (Real.pi * 1))).comp 1
      (hasDerivAt_sin_pi_mul 1)).const_mul (3 * Real.pi ^ 2)).differentiableAt
  have hfirst : DifferentiableAt ℝ
      (fun t ↦ 6 * |Real.sin (Real.pi * t)| * (Real.pi * Real.cos (Real.pi * t)) ^ 2) 1 := by
    have hsum := hd.add hsmooth_tail
    refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    simp only [Pi.add_apply]
    rw [heq2]
    ring
  have hden_diff : DifferentiableAt ℝ
      (fun t ↦ 6 * (Real.pi * Real.cos (Real.pi * t)) ^ 2) 1 := by
    have hcos : DifferentiableAt ℝ (fun x ↦ Real.pi * Real.cos (Real.pi * x)) 1 :=
      ((Real.differentiableAt_cos).comp 1
        (differentiableAt_id.const_mul Real.pi)).const_mul Real.pi
    exact (hcos.pow 2).const_mul 6
  have hden_ne : 6 * (Real.pi * Real.cos (Real.pi * 1)) ^ 2 ≠ 0 := by
    simp only [mul_one, Real.cos_pi, mul_neg, mul_one, neg_sq, ne_eq, mul_eq_zero,
      OfNat.ofNat_ne_zero, pow_eq_zero_iff, Real.pi_ne_zero, or_self, not_false_eq_true]
  have habs_diff : DifferentiableAt ℝ (fun t ↦ |Real.sin (Real.pi * t)|) 1 := by
    refine (hfirst.div hden_diff hden_ne).congr_of_eventuallyEq ?_
    have hne : ∀ᶠ t in 𝓝 (1 : ℝ), 6 * (Real.pi * Real.cos (Real.pi * t)) ^ 2 ≠ 0 :=
      hden_diff.continuousAt.eventually_ne hden_ne
    filter_upwards [hne] with t ht
    have hcos_ne : Real.cos (Real.pi * t) ≠ 0 := by
      intro h0
      apply ht
      simp [h0]
    simp only [Pi.div_apply]
    field_simp [hcos_ne, Real.pi_ne_zero]
  exact not_differentiableAt_abs_sin_pi habs_diff

/-- For every `WolbachiaParams`, `wolbachiaF params counterexampleCarryingCapacity` fails `(H1)`. -/
theorem counterexampleCarryingCapacity_not_jointC2 (params : WolbachiaParams) :
    ¬ HasJointC2Regularity (wolbachiaF params counterexampleCarryingCapacity) := by
  intro hJoint
  let K := counterexampleCarryingCapacity
  let C : ℝ → ℝ := fun p ↦ params.sh * params.b1 * p - (params.b1 - params.b2)
  have hC_diff : C (1 / 2) - C (1 / 3) = (1 / 6) * params.sh * params.b1 := by
    simp only [C]
    ring
  have hC_pos : 0 < C (1 / 2) - C (1 / 3) := by
    rw [hC_diff]
    exact mul_pos (mul_pos (by norm_num) params.sh_pos) params.b1_pos
  have hp0 : ∃ p₀ ∈ Icc (0 : ℝ) 1, C p₀ ≠ 0 ∧ p₀ * (1 - p₀) ≠ 0 := by
    by_cases h12 : C (1 / 2) = 0
    · refine ⟨1 / 3, ⟨by norm_num, by norm_num⟩, ?_, by norm_num⟩
      linarith
    · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, h12, by norm_num⟩
  obtain ⟨p₀, hp₀, hCp₀, hp01⟩ := hp0
  have hslice : ContDiffOn ℝ 2 (fun t ↦ wolbachiaF params K t p₀) (Ici (0 : ℝ)) :=
    (hasJointC2Regularity_iff.mp hJoint).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun t ht ↦ ⟨ht, hp₀⟩)
  let φ0 := p₀ * (1 - p₀) / wolbachiaDenom params p₀
  have hφ0_ne : φ0 ≠ 0 := div_ne_zero hp01 (wolbachiaDenom_ne_zero params hp₀)
  let c1 := φ0 * C p₀
  have hc1_ne : c1 ≠ 0 := mul_ne_zero hφ0_ne hCp₀
  let c0 := φ0 * (params.sh * params.d2 * params.b1 * p₀ -
    (params.d2 * params.b1 - params.d1 * params.b2))
  have hF_aff : ∀ t : ℝ, wolbachiaF params K t p₀ =
      c0 + c1 * (derivWithin K (Ici (0 : ℝ)) t / K t) := fun t ↦ by
    simp only [c0, c1, φ0, C, wolbachiaF_apply, wolbachiaAlpha_apply, wolbachiaBeta_apply]
    ring
  have hlog_cd : ContDiffOn ℝ 2 (fun t ↦ derivWithin K (Ici (0 : ℝ)) t / K t) (Ici (0 : ℝ)) := by
    have heq : (fun t ↦ derivWithin K (Ici (0 : ℝ)) t / K t) =
        fun t ↦ (wolbachiaF params K t p₀ - c0) / c1 := by
      ext t
      rw [hF_aff t]
      field_simp [hc1_ne]
      ring
    rw [heq]
    exact (hslice.sub contDiffOn_const).div_const c1
  obtain ⟨hK_hyp, hK_cd⟩ := hasC2CarryingCapacity_iff.mp counterexampleCarryingCapacity_hasC2
  have hd_cd : ContDiffOn ℝ 2 (derivWithin K (Ici (0 : ℝ))) (Ici (0 : ℝ)) := by
    have hmul : ContDiffOn ℝ 2 (fun t ↦ (derivWithin K (Ici (0 : ℝ)) t / K t) * K t)
        (Ici (0 : ℝ)) :=
      hlog_cd.mul hK_cd
    refine hmul.congr fun t ht ↦ ?_
    have hKt : K t ≠ 0 := (hK_hyp.pos_of_nonneg ht).ne'
    exact (div_mul_cancel₀ _ hKt).symm
  have hd_at : ContDiffAt ℝ 2 (deriv K) 1 := by
    have hcdAt := hd_cd.contDiffAt (Ici_mem_nhds (by norm_num : (0 : ℝ) < 1))
    refine hcdAt.congr_of_eventuallyEq ?_
    filter_upwards [Ici_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
    exact ((contDiff_counterexample.differentiable (by norm_num)
      t).hasDerivAt.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici (0 : ℝ)) t ht)).symm
  obtain ⟨f', ⟨u, hu, hf'⟩, hf'_cd⟩ :=
    (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mp hd_at
  have hderiv_eq : deriv (deriv K) =ᶠ[𝓝 1] fun t ↦ f' t 1 := by
    filter_upwards [hu] with t ht
    exact ((hf' t ht).hasDerivAt).deriv
  have hdiff2 : DifferentiableAt ℝ (deriv (deriv K)) 1 := by
    have hcd1 : ContDiffAt ℝ 1 (fun t ↦ f' t 1) 1 := hf'_cd.clm_apply contDiffAt_const
    exact (hcd1.differentiableAt (by norm_num)).congr_of_eventuallyEq hderiv_eq
  exact not_differentiableAt_deriv2_counterexample hdiff2

/-- Refutation of `application_wolbachia.tex:161, 249`: `(H12)` (`hyp_Kreg`) and `WolbachiaParams`
do not imply joint `C²` regularity `(H1)`. -/
theorem exists_hasC2CarryingCapacity_not_jointC2 :
    ∃ (params : WolbachiaParams) (K : ℝ → ℝ) (T : ℝ),
      HasC2CarryingCapacity K T ∧ ¬ HasJointC2Regularity (wolbachiaF params K) :=
  ⟨defaultWolbachiaParams, counterexampleCarryingCapacity, 2,
    counterexampleCarryingCapacity_hasC2,
    counterexampleCarryingCapacity_not_jointC2 defaultWolbachiaParams⟩

/-! ### Seasonal cosine carrying capacity `K(t) = K₀ + A cos(2π t / T)` -/

/-- Sinusoidal seasonal carrying capacity `K(t) = K₀ + A cos(2π t / T)`. -/
noncomputable def cosineCarryingCapacity (K0 A T t : ℝ) : ℝ :=
  K0 + A * Real.cos (2 * Real.pi * t / T)

theorem cosineCarryingCapacity_def (K0 A T : ℝ) :
    cosineCarryingCapacity K0 A T = fun t ↦ K0 + A * Real.cos (2 * Real.pi * t / T) := by rfl

@[simp, grind =]
theorem cosineCarryingCapacity_apply (K0 A T t : ℝ) :
    cosineCarryingCapacity K0 A T t = K0 + A * Real.cos (2 * Real.pi * t / T) := by rfl

private lemma contDiff_cosineCarryingCapacity (K0 A T : ℝ) :
    ContDiff ℝ ⊤ (cosineCarryingCapacity K0 A T) := by
  have heq : cosineCarryingCapacity K0 A T =
      fun t ↦ K0 + A * Real.cos ((2 * Real.pi / T) * t) := by
    ext t
    simp only [cosineCarryingCapacity_apply]
    ring_nf
  rw [heq]
  exact contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp
    (contDiff_const.mul contDiff_id)))

/-- Lower bound `K₀ - A ≤ cosineCarryingCapacity K0 A T t` for `0 < A`. -/
theorem cosineCarryingCapacity_ge {K0 A T : ℝ} (hA : 0 < A) (t : ℝ) :
    K0 - A ≤ cosineCarryingCapacity K0 A T t := by
  rw [cosineCarryingCapacity_apply]
  have hcos := Real.neg_one_le_cos (2 * Real.pi * t / T)
  nlinarith

/-- Positivity of `cosineCarryingCapacity K0 A T` when `0 < A < K₀`. -/
theorem cosineCarryingCapacity_pos {K0 A T : ℝ} (hA : 0 < A) (hAK : A < K0) (t : ℝ) :
    0 < cosineCarryingCapacity K0 A T t :=
  lt_of_lt_of_le (sub_pos.mpr hAK) (cosineCarryingCapacity_ge hA t)

/-- Periodicity of `cosineCarryingCapacity K0 A T` when `T ≠ 0`. -/
theorem cosineCarryingCapacity_periodic {K0 A T : ℝ} (hT : T ≠ 0) (t : ℝ) :
    cosineCarryingCapacity K0 A T (t + T) = cosineCarryingCapacity K0 A T t := by
  simp only [cosineCarryingCapacity_apply]
  have heq : 2 * Real.pi * (t + T) / T = 2 * Real.pi * t / T + 2 * Real.pi := by
    field_simp
  rw [heq, Real.cos_add_two_pi]

/-- Verification of `(H12)` (`HasC2CarryingCapacity`) for `cosineCarryingCapacity K0 A T`. -/
theorem cosineCarryingCapacity_hasC2CarryingCapacity {K0 A T : ℝ}
    (hT : 0 < T) (hA : 0 < A) (hAK : A < K0) :
    HasC2CarryingCapacity (cosineCarryingCapacity K0 A T) T := by
  have hcd := contDiff_cosineCarryingCapacity K0 A T
  refine hasC2CarryingCapacity_iff.mpr ⟨hasCarryingCapacityHyp_iff.mpr
    ⟨hT, hcd.continuous.continuousOn, fun t _ ↦ cosineCarryingCapacity_periodic hT.ne' t,
      fun t _ ↦ cosineCarryingCapacity_pos hA hAK t⟩,
    (hcd.of_le le_top).contDiffOn⟩

/-- Verification of joint `C²` regularity `(H1)` for `wolbachiaF` with
`cosineCarryingCapacity K0 A T` when `0 < A < K₀`. -/
theorem cosineCarryingCapacity_hasJointC2Regularity (params : WolbachiaParams) {K0 A T : ℝ}
    (hA : 0 < A) (hAK : A < K0) :
    HasJointC2Regularity (wolbachiaF params (cosineCarryingCapacity K0 A T)) := by
  let K := cosineCarryingCapacity K0 A T
  have hK_cd : ContDiff ℝ ⊤ K := contDiff_cosineCarryingCapacity K0 A T
  have hd_cd : ContDiff ℝ 3 (deriv K) := by
    have hcd4 : ContDiff ℝ 4 K := hK_cd.of_le le_top
    have hd_succ := contDiff_succ_iff_deriv (n := (3 : ℕ∞ω)).mp hcd4
    exact hd_succ.2.2
  have hK3 : ContDiff ℝ 3 K := hK_cd.of_le le_top
  have hlog_cd : ContDiff ℝ 2 (fun t ↦ deriv K t / K t) :=
    (hd_cd.div hK3 (fun t ↦ (cosineCarryingCapacity_pos hA hAK t).ne')).of_le (by norm_num)
  let αsmooth : ℝ → ℝ := fun t ↦
    params.sh * (params.d2 * params.b1 + (deriv K t / K t) * params.b1)
  let βsmooth : ℝ → ℝ := fun t ↦
    params.d2 * params.b1 - params.d1 * params.b2 + (deriv K t / K t) * (params.b1 - params.b2)
  have hα_cd : ContDiff ℝ 2 αsmooth :=
    contDiff_const.mul (contDiff_const.add (hlog_cd.mul contDiff_const))
  have hβ_cd : ContDiff ℝ 2 βsmooth :=
    contDiff_const.add (hlog_cd.mul contDiff_const)
  let S : Set (ℝ × ℝ) := Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1
  have hα_S : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ αsmooth q.1) S :=
    (hα_cd.comp contDiff_fst).contDiffOn
  have hβ_S : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ βsmooth q.1) S :=
    (hβ_cd.comp contDiff_fst).contDiffOn
  have hIU : Icc (0 : ℝ) 1 ⊆ {p : ℝ | wolbachiaDenom params p ≠ 0} :=
    fun p hp ↦ wolbachiaDenom_ne_zero params hp
  have hφ0_S : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ kernelPhi0 params q.2) S :=
    ((contDiffOn_kernelPhi0 params).mono hIU).comp contDiff_snd.contDiffOn (fun _ hq ↦ hq.2)
  have hφ1_S : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ kernelPhi1 params q.2) S :=
    ((contDiffOn_kernelPhi1 params).mono hIU).comp contDiff_snd.contDiffOn (fun _ hq ↦ hq.2)
  have hsmooth_S : ContDiffOn ℝ 2
      (fun q : ℝ × ℝ ↦ αsmooth q.1 * kernelPhi1 params q.2 - βsmooth q.1 * kernelPhi0 params q.2)
      S :=
    (hα_S.mul hφ1_S).sub (hβ_S.mul hφ0_S)
  refine hasJointC2Regularity_iff.mpr (hsmooth_S.congr fun ⟨t, p⟩ htp ↦ ?_)
  have hd_eq : derivWithin K (Ici (0 : ℝ)) t = deriv K t :=
    (hK_cd.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Ici (0 : ℝ)) t htp.1)
  change wolbachiaF params K t p = _
  rw [wolbachiaF_eq_kernel]
  simp only [αsmooth, βsmooth, wolbachiaAlpha_apply, wolbachiaBeta_apply, hd_eq]

end Papers.arxiv_2601_08630
