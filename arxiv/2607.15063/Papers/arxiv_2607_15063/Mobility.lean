module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhao Huang, Eric Chung, Wing Tat Leung,
   "An Adaptive and Physics-Preserving Multiscale Method for Two-Phase Flow Simulations in
   High-Contrast Heterogeneous Porous Media", arXiv:2607.15063,
   https://arxiv.org/abs/2607.15063. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Two-Phase Constitutive Mobility, Fractional-Flow Bounds, and Hoteit–Firoozabadi Model

This module formalizes the two-phase constitutive mobility and fractional-flow theory for
incompressible, immiscible porous-media flow under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_15063.Phase`: two-phase index (`wetting` and `nonwetting`) with opposite
  phase involution `Phase.other`, capillary coupling sign `Phase.sign`, and phase saturation
  `Phase.sat`.
* `Papers.arxiv_2607_15063.TwoPhaseFluid`: constitutive structure bundling medium porosity,
  phase viscosities, relative permeabilities, positive total-mobility lower bound, and
  Lipschitz-regular wetting fractional-flow derivative, together with phase mobility `phaseMob`,
  total mobility `totalMob`, fractional flow `fracFlow`, and unbiased phase swap `swapPhases`.
* `Papers.arxiv_2607_15063.TwoPhaseFluid.exists_fracFlow_le_linear`: linear upper bound
  $f_\alpha(S_w) \le l_\alpha S_\alpha$ on $[0, 1]$ with explicit constant `linearFracFlowBound`.
* `Papers.arxiv_2607_15063.TwoPhaseFluid.peacemanSink`,
  `Papers.arxiv_2607_15063.TwoPhaseFluid.exists_peacemanSink_upper_bound`,
  `Papers.arxiv_2607_15063.TwoPhaseFluid.exists_peacemanSink_two_sided_bound`,
  `Papers.arxiv_2607_15063.not_lemma42_bare_nonpos_sink`, and
  `Papers.arxiv_2607_15063.not_lemma42_lower_bound_quadratic_corey`: Peaceman production sink
  bounds and counterexamples to the unguarded two-sided sink inequality.
* `Papers.arxiv_2607_15063.TwoPhaseFluid.secantFracFlow` and
  `Papers.arxiv_2607_15063.TwoPhaseFluid.abs_secantFracFlow_sub_le`: integral secant
  difference quotient of wetting fractional flow and its $C^{1,1}$ perturbation bound, followed
  by relative, ratio, and inverse-square-root perturbation bounds for total mobility.
* `Papers.arxiv_2607_15063.hoteitFluid`, `Papers.arxiv_2607_15063.sec5HoteitFluid`, and
  `Papers.arxiv_2607_15063.hoteitCapillaryPressure`: quadratic Corey relative-permeability
  fluid and logarithmic Hoteit–Firoozabadi capillary pressure model.

## Source correspondence

* `main.tex` (`arXiv:2607.15063v1`), Section 2.1:
  phase saturations, mobilities $\lambda_\alpha$, total mobility $\lambda_t$, and fractional flow
  functions $f_\alpha$.
* `main.tex`, Section 4.1: unbiased phase-swap
  symmetry between wetting and non-wetting formulations.
* `main.tex`, Section 4.2, Lemmas 4.1–4.2 (lines 690–705):
  linear fractional-flow upper bound and production-sink saturation bounds.
* `main.tex`, Section 4.3 (lines 1066–1116, 1713–1725, 1854–1886):
  secant difference-quotient Lipschitz estimate and total-mobility perturbation bounds.
* `main.tex`, Section 5 (`\label{sec 5}`, line 2131):
  Hoteit–Firoozabadi quadratic Corey constitutive parameters and capillary pressure formula.

## Formalization Notes

* Lemma 4.2 (`main.tex:700–705`) states $l_1 S_\alpha \le |F_\alpha| \le l_2 S_\alpha$ under the
  sole condition $F_\alpha \le 0$. Under bare $F_\alpha \le 0$, $F_\alpha = 0$ violates the lower
  bound and constant $F_\alpha = -1$ violates the upper bound as $S_\alpha \to 0^+$
  (`not_lemma42_bare_nonpos_sink`). Even under the Peaceman fractional-flow production sink law
  $F_\alpha = f_\alpha(S_w) F_t$, the global lower bound on $(0, 1)$ fails for quadratic Corey
  mobilities because $f_w(S_w) / S_w \to 0$ as $S_w \to 0^+$
  (`not_lemma42_lower_bound_quadratic_corey`). Theorem 4.1 (`main.tex:788`) uses only the upper
  bound $F_\alpha \ge -l_2 S_\alpha$, which holds on $[0, 1]$ for every bounded Peaceman sink
  (`exists_peacemanSink_upper_bound`), while the two-sided bound holds on $[S_{t\alpha}, 1]$
  whenever $F_t \le -c_0 < 0$ and $f_\alpha > 0$ at the threshold saturation
  (`exists_peacemanSink_two_sided_bound`).
-/

public section

namespace Papers.arxiv_2607_15063

/-! ### 1. Two-phase index and saturation kinematics -/

/-- Index of the two immiscible fluid phases in porous media: `wetting` ($w$) and
`nonwetting` ($n$). -/
inductive Phase : Type
  | wetting
  | nonwetting
  deriving DecidableEq, Repr

/-- Explicit two-element `Fintype` structure on `Phase` ordered as `{wetting, nonwetting}`. -/
instance instFintypePhase : Fintype Phase where
  elems := Finset.cons .wetting {.nonwetting} (by decide)
  complete α := by cases α <;> simp

namespace Phase

/-- Summation over `Phase` expands into wetting plus non-wetting contributions. -/
@[simp]
theorem sum_phase {M : Type*} [AddCommMonoid M] (g : Phase → M) :
    (∑ α : Phase, g α) = g .wetting + g .nonwetting := by
  change (Finset.cons .wetting {.nonwetting} (by decide)).sum g = g .wetting + g .nonwetting
  rw [Finset.sum_cons, Finset.sum_singleton]

/-- Opposite fluid phase (`wetting ↦ nonwetting`, `nonwetting ↦ wetting`). -/
def other : Phase → Phase
  | .wetting => .nonwetting
  | .nonwetting => .wetting

theorem other_def :
    other = fun α ↦ match α with | .wetting => .nonwetting | .nonwetting => .wetting := by rfl

@[simp] theorem other_wetting : Phase.wetting.other = .nonwetting := by rfl
@[simp] theorem other_nonwetting : Phase.nonwetting.other = .wetting := by rfl
@[simp] theorem other_other (α : Phase) : α.other.other = α := by cases α <;> rfl

/-- Phase swapping is an involution on `Phase`. -/
theorem other_involutive : Function.Involutive other := other_other

theorem other_ne (α : Phase) : α.other ≠ α := by cases α <;> decide

/-- Capillary coupling sign $\sigma_\alpha \in \{1, -1\}$, equal to $+1$ for `wetting` and $-1$
for `nonwetting`. -/
def sign : Phase → ℝ
  | .wetting => 1
  | .nonwetting => -1

theorem sign_def : sign = fun α ↦ match α with | .wetting => 1 | .nonwetting => -1 := by rfl

@[simp] theorem sign_wetting : Phase.wetting.sign = 1 := by rfl
@[simp] theorem sign_nonwetting : Phase.nonwetting.sign = -1 := by rfl
@[simp] theorem sign_other (α : Phase) : α.other.sign = -α.sign := by cases α <;> simp
theorem sum_sign : (∑ α : Phase, α.sign) = 0 := by simp
@[simp] theorem abs_sign (α : Phase) : |α.sign| = 1 := by cases α <;> simp

/-- Saturation $S_\alpha$ of phase $\alpha$ expressed in terms of wetting saturation $S_w$:
$S_w$ for `wetting` and $1 - S_w$ for `nonwetting`. -/
def sat (α : Phase) (Sw : ℝ) : ℝ :=
  match α with
  | .wetting => Sw
  | .nonwetting => 1 - Sw

theorem sat_def :
    sat = fun α Sw ↦ match α with | .wetting => Sw | .nonwetting => 1 - Sw := by rfl

@[simp] theorem sat_wetting (Sw : ℝ) : Phase.wetting.sat Sw = Sw := by rfl
@[simp] theorem sat_nonwetting (Sw : ℝ) : Phase.nonwetting.sat Sw = 1 - Sw := by rfl
@[simp] theorem sat_other (α : Phase) (Sw : ℝ) : α.other.sat Sw = 1 - α.sat Sw := by
  cases α <;> simp
@[simp] theorem sat_one_sub (α : Phase) (Sw : ℝ) : α.sat (1 - Sw) = α.other.sat Sw := by
  cases α <;> simp
@[simp] theorem sat_sat (α : Phase) (s : ℝ) : α.sat (α.sat s) = s := by cases α <;> simp
theorem sat_wetting_add_sat_nonwetting (Sw : ℝ) :
    Phase.wetting.sat Sw + Phase.nonwetting.sat Sw = 1 := by simp
theorem sum_sat (Sw : ℝ) : (∑ α : Phase, α.sat Sw) = 1 := by simp

@[simp]
theorem sat_nonneg_and_le_one_iff (α : Phase) (Sw : ℝ) :
    (0 ≤ α.sat Sw ∧ α.sat Sw ≤ 1) ↔ (0 ≤ Sw ∧ Sw ≤ 1) := by
  cases α
  · simp only [sat_wetting]
  · simp only [sat_nonwetting]
    constructor <;> intro h <;> constructor <;> linarith

theorem sat_mem_Icc_iff (α : Phase) (Sw : ℝ) :
    α.sat Sw ∈ Set.Icc (0 : ℝ) 1 ↔ Sw ∈ Set.Icc (0 : ℝ) 1 :=
  sat_nonneg_and_le_one_iff α Sw

@[simp]
theorem sat_pos_and_lt_one_iff (α : Phase) (Sw : ℝ) :
    (0 < α.sat Sw ∧ α.sat Sw < 1) ↔ (0 < Sw ∧ Sw < 1) := by
  cases α
  · simp only [sat_wetting]
  · simp only [sat_nonwetting]
    constructor <;> intro h <;> constructor <;> linarith

theorem sat_mem_Ioo_iff (α : Phase) (Sw : ℝ) :
    α.sat Sw ∈ Set.Ioo (0 : ℝ) 1 ↔ Sw ∈ Set.Ioo (0 : ℝ) 1 :=
  sat_pos_and_lt_one_iff α Sw

end Phase

/-! ### 2. Physical constitutive structure `TwoPhaseFluid` -/

/-- Constitutive parameters and relative-permeability laws for incompressible, immiscible
two-phase porous-media flow. -/
structure TwoPhaseFluid where
  /-- Constant medium porosity $\phi \in (0, 1)$. -/
  porosity : ℝ
  /-- Strict positivity of the medium porosity $\phi > 0$. -/
  porosity_pos : 0 < porosity
  /-- Upper physical bound $\phi < 1$ on the medium porosity. -/
  porosity_lt_one : porosity < 1
  /-- Dynamic viscosity $\mu_w > 0$ of the wetting phase. -/
  viscW : ℝ
  /-- Dynamic viscosity $\mu_n > 0$ of the non-wetting phase. -/
  viscN : ℝ
  /-- Strict positivity of wetting viscosity $\mu_w > 0$. -/
  viscW_pos : 0 < viscW
  /-- Strict positivity of non-wetting viscosity $\mu_n > 0$. -/
  viscN_pos : 0 < viscN
  /-- Wetting-phase relative permeability $k_{rw}(S_w)$. -/
  krW : ℝ → ℝ
  /-- Non-wetting-phase relative permeability $k_{rn}(S_w)$ as a function of $S_w$. -/
  krN : ℝ → ℝ
  /-- Nonnegativity of wetting relative permeability. -/
  krW_nonneg : ∀ s, 0 ≤ krW s
  /-- Nonnegativity of non-wetting relative permeability. -/
  krN_nonneg : ∀ s, 0 ≤ krN s
  /-- Vanishing of wetting relative permeability for $S_w \le 0$. -/
  krW_zero_of_nonpos : ∀ s, s ≤ 0 → krW s = 0
  /-- Vanishing of non-wetting relative permeability for $1 \le S_w$ ($S_n \le 0$). -/
  krN_zero_of_one_le : ∀ s, 1 ≤ s → krN s = 0
  /-- Monotonicity of wetting relative permeability with respect to $S_w$. -/
  krW_mono : Monotone krW
  /-- Antitonicity of non-wetting relative permeability with respect to $S_w$. -/
  krN_anti : Antitone krN
  /-- Lipschitz constant $L_{k,w} \ge 0$ of $k_{rw}$ on $[0, 1]$. -/
  LkrW : ℝ
  /-- Lipschitz constant $L_{k,n} \ge 0$ of $k_{rn}$ on $[0, 1]$. -/
  LkrN : ℝ
  /-- Nonnegativity of $L_{k,w}$. -/
  LkrW_nonneg : 0 ≤ LkrW
  /-- Nonnegativity of $L_{k,n}$. -/
  LkrN_nonneg : 0 ≤ LkrN
  /-- Lipschitz continuity of $k_{rw}$ on $[0, 1]$. -/
  abs_krW_sub_le : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
    |krW a - krW b| ≤ LkrW * |a - b|
  /-- Lipschitz continuity of $k_{rn}$ on $[0, 1]$. -/
  abs_krN_sub_le : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
    |krN a - krN b| ≤ LkrN * |a - b|
  /-- Uniform positive lower bound $\lambda_{\min} > 0$ on total mobility. -/
  mobMin : ℝ
  /-- Strict positivity of $\lambda_{\min}$. -/
  mobMin_pos : 0 < mobMin
  /-- Uniform lower bound $\lambda_{\min} \le k_{rw}(s)/\mu_w + k_{rn}(s)/\mu_n$. -/
  mobMin_le : ∀ s, mobMin ≤ krW s / viscW + krN s / viscN
  /-- Derivative $f_w'$ of the wetting fractional flow function. -/
  dfW : ℝ → ℝ
  /-- Pointwise derivative law for the wetting fractional flow function on $\mathbb{R}$. -/
  hasDerivAt_fracFlowW : ∀ s,
    HasDerivAt (fun x ↦ (krW x / viscW) / (krW x / viscW + krN x / viscN)) (dfW s) s
  /-- Lipschitz constant $L_{df,w} \ge 0$ of $f_w'$ on $[0, 1]$. -/
  LdfW : ℝ
  /-- Nonnegativity of $L_{df,w}$. -/
  LdfW_nonneg : 0 ≤ LdfW
  /-- Lipschitz continuity of $f_w'$ on $[0, 1]$. -/
  abs_dfW_sub_le : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
    |dfW a - dfW b| ≤ LdfW * |a - b|

namespace TwoPhaseFluid

/-- Phase mobility $\lambda_\alpha(S_w) = k_{r\alpha}(S_w) / \mu_\alpha$. -/
noncomputable def phaseMob (F : TwoPhaseFluid) (α : Phase) (Sw : ℝ) : ℝ :=
  match α with
  | .wetting => F.krW Sw / F.viscW
  | .nonwetting => F.krN Sw / F.viscN

theorem phaseMob_def (F : TwoPhaseFluid) :
    F.phaseMob = fun α Sw ↦
      match α with | .wetting => F.krW Sw / F.viscW | .nonwetting => F.krN Sw / F.viscN := by rfl

theorem phaseMob_apply (F : TwoPhaseFluid) (α : Phase) (Sw : ℝ) :
    F.phaseMob α Sw =
      match α with | .wetting => F.krW Sw / F.viscW | .nonwetting => F.krN Sw / F.viscN := by rfl

@[simp] theorem phaseMob_wetting (F : TwoPhaseFluid) (Sw : ℝ) :
    F.phaseMob .wetting Sw = F.krW Sw / F.viscW := by rfl

@[simp] theorem phaseMob_nonwetting (F : TwoPhaseFluid) (Sw : ℝ) :
    F.phaseMob .nonwetting Sw = F.krN Sw / F.viscN := by rfl

theorem phaseMob_nonneg (F : TwoPhaseFluid) (α : Phase) (Sw : ℝ) : 0 ≤ F.phaseMob α Sw := by
  cases α
  · exact div_nonneg (F.krW_nonneg Sw) F.viscW_pos.le
  · exact div_nonneg (F.krN_nonneg Sw) F.viscN_pos.le

@[simp] theorem krW_zero (F : TwoPhaseFluid) : F.krW 0 = 0 := F.krW_zero_of_nonpos 0 le_rfl

@[simp] theorem krN_one (F : TwoPhaseFluid) : F.krN 1 = 0 := F.krN_zero_of_one_le 1 le_rfl

theorem phaseMob_wetting_zero (F : TwoPhaseFluid) : F.phaseMob .wetting 0 = 0 := by simp

theorem phaseMob_nonwetting_one (F : TwoPhaseFluid) : F.phaseMob .nonwetting 1 = 0 := by simp

theorem phaseMob_wetting_mono (F : TwoPhaseFluid) : Monotone (F.phaseMob .wetting) :=
  fun _ _ hab ↦ div_le_div_of_nonneg_right (F.krW_mono hab) F.viscW_pos.le

theorem phaseMob_nonwetting_anti (F : TwoPhaseFluid) : Antitone (F.phaseMob .nonwetting) :=
  fun _ _ hab ↦ div_le_div_of_nonneg_right (F.krN_anti hab) F.viscN_pos.le

/-- Total mobility $\lambda_t(S_w) = \lambda_w(S_w) + \lambda_n(S_w)$. -/
noncomputable def totalMob (F : TwoPhaseFluid) (Sw : ℝ) : ℝ :=
  F.phaseMob .wetting Sw + F.phaseMob .nonwetting Sw

theorem totalMob_def (F : TwoPhaseFluid) :
    F.totalMob = fun Sw ↦ F.phaseMob .wetting Sw + F.phaseMob .nonwetting Sw := by rfl

theorem totalMob_apply (F : TwoPhaseFluid) (Sw : ℝ) :
    F.totalMob Sw = F.phaseMob .wetting Sw + F.phaseMob .nonwetting Sw := by rfl

theorem sum_phaseMob (F : TwoPhaseFluid) (Sw : ℝ) :
    (∑ α : Phase, F.phaseMob α Sw) = F.totalMob Sw := by
  rw [Phase.sum_phase, totalMob_apply]

theorem mobMin_le_totalMob (F : TwoPhaseFluid) (Sw : ℝ) : F.mobMin ≤ F.totalMob Sw := by
  rw [totalMob_apply, phaseMob_wetting, phaseMob_nonwetting]
  exact F.mobMin_le Sw

theorem totalMob_pos (F : TwoPhaseFluid) (Sw : ℝ) : 0 < F.totalMob Sw :=
  F.mobMin_pos.trans_le (F.mobMin_le_totalMob Sw)

theorem totalMob_ne_zero (F : TwoPhaseFluid) (Sw : ℝ) : F.totalMob Sw ≠ 0 :=
  (F.totalMob_pos Sw).ne'

/-- Upper bound $\lambda_{\max} = k_{rw}(1)/\mu_w + k_{rn}(0)/\mu_n$ for total mobility on
$[0, 1]$. -/
noncomputable def mobMax (F : TwoPhaseFluid) : ℝ :=
  F.krW 1 / F.viscW + F.krN 0 / F.viscN

theorem mobMax_def (F : TwoPhaseFluid) : F.mobMax = F.krW 1 / F.viscW + F.krN 0 / F.viscN := by rfl

theorem totalMob_le_mobMax (F : TwoPhaseFluid) {Sw : ℝ} (hSw : Sw ∈ Set.Icc (0 : ℝ) 1) :
    F.totalMob Sw ≤ F.mobMax := by
  rw [totalMob_apply, phaseMob_wetting, phaseMob_nonwetting, mobMax_def]
  exact add_le_add (div_le_div_of_nonneg_right (F.krW_mono hSw.2) F.viscW_pos.le)
    (div_le_div_of_nonneg_right (F.krN_anti hSw.1) F.viscN_pos.le)

theorem mobMin_le_mobMax (F : TwoPhaseFluid) : F.mobMin ≤ F.mobMax :=
  (F.mobMin_le_totalMob 0).trans (F.totalMob_le_mobMax ⟨le_rfl, zero_le_one⟩)

theorem mobMax_pos (F : TwoPhaseFluid) : 0 < F.mobMax := F.mobMin_pos.trans_le F.mobMin_le_mobMax

/-- Lipschitz constant $L_{\lambda_t} = L_{k,w}/\mu_w + L_{k,n}/\mu_n$ of total mobility on
$[0, 1]$. -/
noncomputable def lipTotalMob (F : TwoPhaseFluid) : ℝ :=
  F.LkrW / F.viscW + F.LkrN / F.viscN

theorem lipTotalMob_def (F : TwoPhaseFluid) :
    F.lipTotalMob = F.LkrW / F.viscW + F.LkrN / F.viscN := by rfl

theorem lipTotalMob_nonneg (F : TwoPhaseFluid) : 0 ≤ F.lipTotalMob :=
  add_nonneg (div_nonneg F.LkrW_nonneg F.viscW_pos.le) (div_nonneg F.LkrN_nonneg F.viscN_pos.le)

private lemma sum_abs_phaseMob_sub_le (F : TwoPhaseFluid) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    |F.phaseMob .wetting a - F.phaseMob .wetting b| +
      |F.phaseMob .nonwetting a - F.phaseMob .nonwetting b| ≤ F.lipTotalMob * |a - b| := by
  rw [phaseMob_wetting, phaseMob_wetting, phaseMob_nonwetting, phaseMob_nonwetting,
    ← sub_div, ← sub_div, abs_div, abs_div, abs_of_pos F.viscW_pos, abs_of_pos F.viscN_pos,
    lipTotalMob_def]
  calc |F.krW a - F.krW b| / F.viscW + |F.krN a - F.krN b| / F.viscN
      ≤ (F.LkrW * |a - b|) / F.viscW + (F.LkrN * |a - b|) / F.viscN := add_le_add
          (div_le_div_of_nonneg_right (F.abs_krW_sub_le a ha b hb) F.viscW_pos.le)
          (div_le_div_of_nonneg_right (F.abs_krN_sub_le a ha b hb) F.viscN_pos.le)
    _ = (F.LkrW / F.viscW + F.LkrN / F.viscN) * |a - b| := by ring

/-- Total mobility is Lipschitz continuous on $[0, 1]$ with constant `lipTotalMob`. -/
theorem abs_totalMob_sub_le (F : TwoPhaseFluid) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    |F.totalMob a - F.totalMob b| ≤ F.lipTotalMob * |a - b| := by
  rw [totalMob_apply, totalMob_apply,
    show (F.phaseMob .wetting a + F.phaseMob .nonwetting a) -
      (F.phaseMob .wetting b + F.phaseMob .nonwetting b) =
      (F.phaseMob .wetting a - F.phaseMob .wetting b) +
      (F.phaseMob .nonwetting a - F.phaseMob .nonwetting b) by ring]
  exact (abs_add_le _ _).trans (F.sum_abs_phaseMob_sub_le ha hb)

/-- Fractional flow function $f_\alpha(S_w) = \lambda_\alpha(S_w) / \lambda_t(S_w)$. -/
noncomputable def fracFlow (F : TwoPhaseFluid) (α : Phase) (Sw : ℝ) : ℝ :=
  F.phaseMob α Sw / F.totalMob Sw

theorem fracFlow_def (F : TwoPhaseFluid) :
    F.fracFlow = fun α Sw ↦ F.phaseMob α Sw / F.totalMob Sw := by rfl

theorem fracFlow_apply (F : TwoPhaseFluid) (α : Phase) (Sw : ℝ) :
    F.fracFlow α Sw = F.phaseMob α Sw / F.totalMob Sw := by rfl

theorem fracFlow_nonneg (F : TwoPhaseFluid) (α : Phase) (Sw : ℝ) : 0 ≤ F.fracFlow α Sw :=
  div_nonneg (F.phaseMob_nonneg α Sw) (F.totalMob_pos Sw).le

theorem phaseMob_le_totalMob (F : TwoPhaseFluid) (α : Phase) (Sw : ℝ) :
    F.phaseMob α Sw ≤ F.totalMob Sw := by
  rw [totalMob_apply]
  cases α <;> linarith [F.phaseMob_nonneg .nonwetting Sw, F.phaseMob_nonneg .wetting Sw]

theorem fracFlow_le_one (F : TwoPhaseFluid) (α : Phase) (Sw : ℝ) : F.fracFlow α Sw ≤ 1 := by
  rw [fracFlow_apply, div_le_one (F.totalMob_pos Sw)]
  exact F.phaseMob_le_totalMob α Sw

@[simp] theorem fracFlow_wetting_add_nonwetting (F : TwoPhaseFluid) (Sw : ℝ) :
    F.fracFlow .wetting Sw + F.fracFlow .nonwetting Sw = 1 := by
  rw [fracFlow_apply, fracFlow_apply, ← add_div, ← totalMob_apply, div_self (F.totalMob_ne_zero Sw)]

theorem sum_fracFlow (F : TwoPhaseFluid) (Sw : ℝ) : (∑ α : Phase, F.fracFlow α Sw) = 1 := by
  rw [Phase.sum_phase, fracFlow_wetting_add_nonwetting]

theorem fracFlow_other (F : TwoPhaseFluid) (α : Phase) (Sw : ℝ) :
    F.fracFlow α.other Sw = 1 - F.fracFlow α Sw := by
  cases α <;> simp only [Phase.other_wetting, Phase.other_nonwetting] <;>
    linarith [F.fracFlow_wetting_add_nonwetting Sw]

@[simp] theorem fracFlow_wetting_zero (F : TwoPhaseFluid) : F.fracFlow .wetting 0 = 0 := by
  rw [fracFlow_apply, phaseMob_wetting_zero, zero_div]

@[simp] theorem fracFlow_nonwetting_one (F : TwoPhaseFluid) : F.fracFlow .nonwetting 1 = 0 := by
  rw [fracFlow_apply, phaseMob_nonwetting_one, zero_div]

@[simp] theorem fracFlow_nonwetting_zero (F : TwoPhaseFluid) : F.fracFlow .nonwetting 0 = 1 := by
  linarith [F.fracFlow_wetting_add_nonwetting 0, F.fracFlow_wetting_zero]

@[simp] theorem fracFlow_wetting_one (F : TwoPhaseFluid) : F.fracFlow .wetting 1 = 1 := by
  linarith [F.fracFlow_wetting_add_nonwetting 1, F.fracFlow_nonwetting_one]

/-- Wetting fractional flow $f_w$ is globally monotone on $\mathbb{R}$. -/
theorem fracFlow_wetting_mono (F : TwoPhaseFluid) : Monotone (F.fracFlow .wetting) := by
  intro a b hab
  rw [fracFlow_apply, fracFlow_apply, div_le_div_iff₀ (F.totalMob_pos a) (F.totalMob_pos b),
    totalMob_apply, totalMob_apply]
  nlinarith [F.phaseMob_wetting_mono hab, F.phaseMob_nonwetting_anti hab,
    F.phaseMob_nonneg .wetting a, F.phaseMob_nonneg .nonwetting b]

/-- Non-wetting fractional flow $f_n$ is globally antitone with respect to $S_w$. -/
theorem fracFlow_nonwetting_anti (F : TwoPhaseFluid) : Antitone (F.fracFlow .nonwetting) :=
  fun a b hab ↦ by
    linarith [F.fracFlow_wetting_mono hab, F.fracFlow_wetting_add_nonwetting a,
      F.fracFlow_wetting_add_nonwetting b]

/-- Each phase fractional flow $f_\alpha$ is monotone with respect to its own phase saturation
$S_\alpha$. -/
theorem fracFlow_mono_of_sat_le (F : TwoPhaseFluid) (α : Phase) {a b : ℝ}
    (h : α.sat a ≤ α.sat b) : F.fracFlow α a ≤ F.fracFlow α b := by
  cases α
  · exact F.fracFlow_wetting_mono h
  · simp only [Phase.sat_nonwetting] at h
    exact F.fracFlow_nonwetting_anti (by linarith)

theorem hasDerivAt_fracFlow_wetting (F : TwoPhaseFluid) (Sw : ℝ) :
    HasDerivAt (F.fracFlow .wetting) (F.dfW Sw) Sw :=
  F.hasDerivAt_fracFlowW Sw

/-- Lipschitz constant $L_f = L_{\lambda_t} / \lambda_{\min}$ of fractional flow on $[0, 1]$. -/
noncomputable def lipFracFlow (F : TwoPhaseFluid) : ℝ := F.lipTotalMob / F.mobMin

theorem lipFracFlow_def (F : TwoPhaseFluid) : F.lipFracFlow = F.lipTotalMob / F.mobMin := by rfl

/-- Both phase fractional flow functions $f_w$ and $f_n$ are Lipschitz continuous on $[0, 1]$
with constant `lipFracFlow`. -/
theorem abs_fracFlow_sub_le (F : TwoPhaseFluid) (α : Phase) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    |F.fracFlow α a - F.fracFlow α b| ≤ F.lipFracFlow * |a - b| := by
  suffices hw : |F.fracFlow .wetting a - F.fracFlow .wetting b| ≤ F.lipFracFlow * |a - b| by
    cases α
    · exact hw
    · rw [show F.fracFlow .nonwetting a - F.fracFlow .nonwetting b =
        -(F.fracFlow .wetting a - F.fracFlow .wetting b) by
        linarith [F.fracFlow_wetting_add_nonwetting a, F.fracFlow_wetting_add_nonwetting b],
        abs_neg]
      exact hw
  have hta : 0 < F.totalMob a := F.totalMob_pos a
  have htb : 0 < F.totalMob b := F.totalMob_pos b
  have hquot : F.fracFlow .wetting a - F.fracFlow .wetting b =
      ((F.phaseMob .wetting a - F.phaseMob .wetting b) * F.phaseMob .nonwetting b -
        F.phaseMob .wetting b * (F.phaseMob .nonwetting a - F.phaseMob .nonwetting b)) /
        (F.totalMob a * F.totalMob b) := by
    rw [fracFlow_apply, fracFlow_apply, div_sub_div _ _ hta.ne' htb.ne']
    congr 1; rw [totalMob_apply, totalMob_apply]; ring
  rw [hquot, abs_div, abs_of_pos (mul_pos hta htb)]
  have hnum :
      |(F.phaseMob .wetting a - F.phaseMob .wetting b) * F.phaseMob .nonwetting b -
          F.phaseMob .wetting b * (F.phaseMob .nonwetting a - F.phaseMob .nonwetting b)| ≤
        (|F.phaseMob .wetting a - F.phaseMob .wetting b| +
          |F.phaseMob .nonwetting a - F.phaseMob .nonwetting b|) * F.totalMob b := by
    calc |(F.phaseMob .wetting a - F.phaseMob .wetting b) * F.phaseMob .nonwetting b -
            F.phaseMob .wetting b * (F.phaseMob .nonwetting a - F.phaseMob .nonwetting b)|
        ≤ |(F.phaseMob .wetting a - F.phaseMob .wetting b) * F.phaseMob .nonwetting b| +
            |F.phaseMob .wetting b * (F.phaseMob .nonwetting a - F.phaseMob .nonwetting b)| :=
          abs_sub _ _
      _ = |F.phaseMob .wetting a - F.phaseMob .wetting b| * F.phaseMob .nonwetting b +
            F.phaseMob .wetting b * |F.phaseMob .nonwetting a - F.phaseMob .nonwetting b| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (a := F.phaseMob .nonwetting b)
            (F.phaseMob_nonneg .nonwetting b), abs_of_nonneg (a := F.phaseMob .wetting b)
            (F.phaseMob_nonneg .wetting b)]
      _ ≤ |F.phaseMob .wetting a - F.phaseMob .wetting b| * F.totalMob b +
            F.totalMob b * |F.phaseMob .nonwetting a - F.phaseMob .nonwetting b| := add_le_add
          (mul_le_mul_of_nonneg_left (F.phaseMob_le_totalMob .nonwetting b) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (F.phaseMob_le_totalMob .wetting b) (abs_nonneg _))
      _ = (|F.phaseMob .wetting a - F.phaseMob .wetting b| +
            |F.phaseMob .nonwetting a - F.phaseMob .nonwetting b|) * F.totalMob b := by ring
  calc _ ≤ ((|F.phaseMob .wetting a - F.phaseMob .wetting b| +
            |F.phaseMob .nonwetting a - F.phaseMob .nonwetting b|) * F.totalMob b) /
            (F.totalMob a * F.totalMob b) :=
          div_le_div_of_nonneg_right hnum (mul_pos hta htb).le
    _ = (|F.phaseMob .wetting a - F.phaseMob .wetting b| +
          |F.phaseMob .nonwetting a - F.phaseMob .nonwetting b|) / F.totalMob a :=
        mul_div_mul_right _ _ htb.ne'
    _ ≤ (F.lipTotalMob * |a - b|) / F.mobMin :=
        div_le_div₀ (mul_nonneg F.lipTotalMob_nonneg (abs_nonneg _))
          (F.sum_abs_phaseMob_sub_le ha hb) F.mobMin_pos (F.mobMin_le_totalMob a)
    _ = F.lipFracFlow * |a - b| := by rw [lipFracFlow_def, mul_div_right_comm]

theorem one_le_lipFracFlow (F : TwoPhaseFluid) : 1 ≤ F.lipFracFlow := by
  have h := F.abs_fracFlow_sub_le .wetting ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  simpa using h

theorem lipFracFlow_pos (F : TwoPhaseFluid) : 0 < F.lipFracFlow :=
  zero_lt_one.trans_le F.one_le_lipFracFlow

theorem lipFracFlow_nonneg (F : TwoPhaseFluid) : 0 ≤ F.lipFracFlow := F.lipFracFlow_pos.le

private lemma one_sub_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩

private lemma abs_one_sub_sub_one_sub (a b : ℝ) : |(1 - a) - (1 - b)| = |a - b| := by
  rw [show (1 - a) - (1 - b) = -(a - b) by ring, abs_neg]

/-- Phase-swapped two-phase fluid exchanging wetting and non-wetting roles under $S \mapsto 1 - S$.
This realizes the unbiased phase symmetry of the P-IMPES constitutive laws. -/
noncomputable def swapPhases (F : TwoPhaseFluid) : TwoPhaseFluid where
  porosity := F.porosity
  porosity_pos := F.porosity_pos
  porosity_lt_one := F.porosity_lt_one
  viscW := F.viscN
  viscN := F.viscW
  viscW_pos := F.viscN_pos
  viscN_pos := F.viscW_pos
  krW := fun s ↦ F.krN (1 - s)
  krN := fun s ↦ F.krW (1 - s)
  krW_nonneg := fun s ↦ F.krN_nonneg (1 - s)
  krN_nonneg := fun s ↦ F.krW_nonneg (1 - s)
  krW_zero_of_nonpos := fun s hs ↦ F.krN_zero_of_one_le (1 - s) (by linarith)
  krN_zero_of_one_le := fun s hs ↦ F.krW_zero_of_nonpos (1 - s) (by linarith)
  krW_mono := fun _ _ hab ↦ F.krN_anti (by linarith)
  krN_anti := fun _ _ hab ↦ F.krW_mono (by linarith)
  LkrW := F.LkrN
  LkrN := F.LkrW
  LkrW_nonneg := F.LkrN_nonneg
  LkrN_nonneg := F.LkrW_nonneg
  abs_krW_sub_le := fun a ha b hb ↦ by
    rw [← abs_one_sub_sub_one_sub a b]
    exact F.abs_krN_sub_le (1 - a) (one_sub_mem_Icc ha) (1 - b) (one_sub_mem_Icc hb)
  abs_krN_sub_le := fun a ha b hb ↦ by
    rw [← abs_one_sub_sub_one_sub a b]
    exact F.abs_krW_sub_le (1 - a) (one_sub_mem_Icc ha) (1 - b) (one_sub_mem_Icc hb)
  mobMin := F.mobMin
  mobMin_pos := F.mobMin_pos
  mobMin_le := fun s ↦ by rw [add_comm]; exact F.mobMin_le (1 - s)
  dfW := fun s ↦ F.dfW (1 - s)
  hasDerivAt_fracFlowW := fun s ↦ by
    have hfun : (fun x ↦ (F.krN (1 - x) / F.viscN) /
        (F.krN (1 - x) / F.viscN + F.krW (1 - x) / F.viscW)) =
        (fun x ↦ 1 - F.fracFlow .wetting (1 - x)) := by
      funext x
      have hsum := F.fracFlow_wetting_add_nonwetting (1 - x)
      rw [fracFlow_apply, fracFlow_apply, totalMob_apply, phaseMob_wetting,
        phaseMob_nonwetting] at hsum
      rw [fracFlow_apply, totalMob_apply, phaseMob_wetting, phaseMob_nonwetting,
        add_comm (F.krN (1 - x) / F.viscN)]
      linarith
    rw [hfun]
    have hinner : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := by
      convert (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s) using 1
      · funext x; simp [Pi.sub_apply]
      · ring
    have hcomp : HasDerivAt (fun x ↦ F.fracFlow .wetting (1 - x)) (F.dfW (1 - s) * (-1)) s :=
      (F.hasDerivAt_fracFlow_wetting (1 - s)).comp s hinner
    convert (hasDerivAt_const s (1 : ℝ)).sub hcomp using 1
    ring
  LdfW := F.LdfW
  LdfW_nonneg := F.LdfW_nonneg
  abs_dfW_sub_le := fun a ha b hb ↦ by
    rw [← abs_one_sub_sub_one_sub a b]
    exact F.abs_dfW_sub_le (1 - a) (one_sub_mem_Icc ha) (1 - b) (one_sub_mem_Icc hb)

@[simp] theorem swapPhases_porosity (F : TwoPhaseFluid) : F.swapPhases.porosity = F.porosity := by
  rfl
@[simp] theorem swapPhases_viscW (F : TwoPhaseFluid) : F.swapPhases.viscW = F.viscN := by rfl
@[simp] theorem swapPhases_viscN (F : TwoPhaseFluid) : F.swapPhases.viscN = F.viscW := by rfl
@[simp] theorem swapPhases_mobMin (F : TwoPhaseFluid) : F.swapPhases.mobMin = F.mobMin := by rfl
@[simp] theorem swapPhases_LdfW (F : TwoPhaseFluid) : F.swapPhases.LdfW = F.LdfW := by rfl

@[simp]
theorem swapPhases_phaseMob (F : TwoPhaseFluid) (α : Phase) (Sw : ℝ) :
    F.swapPhases.phaseMob α (1 - Sw) = F.phaseMob α.other Sw := by
  cases α
  · rw [phaseMob_wetting, Phase.other_wetting, phaseMob_nonwetting]
    dsimp only [swapPhases]; ring_nf
  · rw [phaseMob_nonwetting, Phase.other_nonwetting, phaseMob_wetting]
    dsimp only [swapPhases]; ring_nf

@[simp]
theorem swapPhases_totalMob (F : TwoPhaseFluid) (Sw : ℝ) :
    F.swapPhases.totalMob (1 - Sw) = F.totalMob Sw := by
  rw [totalMob_apply, swapPhases_phaseMob, swapPhases_phaseMob, Phase.other_wetting,
    Phase.other_nonwetting, add_comm, ← totalMob_apply]

@[simp]
theorem swapPhases_fracFlow (F : TwoPhaseFluid) (α : Phase) (Sw : ℝ) :
    F.swapPhases.fracFlow α (1 - Sw) = F.fracFlow α.other Sw := by
  rw [fracFlow_apply, swapPhases_phaseMob, swapPhases_totalMob, ← fracFlow_apply]

@[simp]
theorem swapPhases_swapPhases (F : TwoPhaseFluid) : F.swapPhases.swapPhases = F := by
  cases F
  dsimp only [swapPhases]
  congr <;> funext s <;> ring_nf

/-! ### 3. Linear upper bound on fractional flow -/

/-- Explicit linear upper-bound constant $l_\alpha = L_{k,\alpha} / (\mu_\alpha \lambda_{\min})$
satisfying $f_\alpha(S_w) \le l_\alpha S_\alpha$ on $[0, 1]$. -/
noncomputable def linearFracFlowBound (F : TwoPhaseFluid) (α : Phase) : ℝ :=
  match α with
  | .wetting => F.LkrW / (F.viscW * F.mobMin)
  | .nonwetting => F.LkrN / (F.viscN * F.mobMin)

theorem linearFracFlowBound_def (F : TwoPhaseFluid) :
    F.linearFracFlowBound = fun α ↦
      match α with
      | .wetting => F.LkrW / (F.viscW * F.mobMin)
      | .nonwetting => F.LkrN / (F.viscN * F.mobMin) := by rfl

theorem linearFracFlowBound_apply (F : TwoPhaseFluid) (α : Phase) :
    F.linearFracFlowBound α =
      match α with
      | .wetting => F.LkrW / (F.viscW * F.mobMin)
      | .nonwetting => F.LkrN / (F.viscN * F.mobMin) := by rfl

/-- Explicit linear upper bound $f_\alpha(S_w) \le l_\alpha S_\alpha$ on $[0, 1]$. -/
theorem fracFlow_le_linearFracFlowBound_mul_sat (F : TwoPhaseFluid) (α : Phase) {Sw : ℝ}
    (hSw : Sw ∈ Set.Icc (0 : ℝ) 1) :
    F.fracFlow α Sw ≤ F.linearFracFlowBound α * α.sat Sw := by
  cases α
  · rw [fracFlow_apply, phaseMob_wetting, linearFracFlowBound_apply, Phase.sat_wetting]
    have hkr : F.krW Sw ≤ F.LkrW * Sw := by
      have h0 := F.abs_krW_sub_le Sw hSw 0 ⟨le_rfl, zero_le_one⟩
      rw [F.krW_zero_of_nonpos 0 le_rfl, sub_zero, sub_zero, abs_of_nonneg (F.krW_nonneg Sw),
        abs_of_nonneg hSw.1] at h0
      exact h0
    calc (F.krW Sw / F.viscW) / F.totalMob Sw
        ≤ (F.krW Sw / F.viscW) / F.mobMin :=
          div_le_div_of_nonneg_left (div_nonneg (F.krW_nonneg Sw) F.viscW_pos.le)
            F.mobMin_pos (F.mobMin_le_totalMob Sw)
      _ ≤ ((F.LkrW * Sw) / F.viscW) / F.mobMin :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hkr F.viscW_pos.le) F.mobMin_pos.le
      _ = (F.LkrW / (F.viscW * F.mobMin)) * Sw := by ring
  · rw [fracFlow_apply, phaseMob_nonwetting, linearFracFlowBound_apply, Phase.sat_nonwetting]
    have hkr : F.krN Sw ≤ F.LkrN * (1 - Sw) := by
      have h1 := F.abs_krN_sub_le Sw hSw 1 ⟨zero_le_one, le_rfl⟩
      rw [F.krN_zero_of_one_le 1 le_rfl, sub_zero, abs_of_nonneg (F.krN_nonneg Sw),
        show Sw - 1 = -(1 - Sw) by ring, abs_neg, abs_of_nonneg (by linarith [hSw.2])] at h1
      exact h1
    calc (F.krN Sw / F.viscN) / F.totalMob Sw
        ≤ (F.krN Sw / F.viscN) / F.mobMin :=
          div_le_div_of_nonneg_left (div_nonneg (F.krN_nonneg Sw) F.viscN_pos.le)
            F.mobMin_pos (F.mobMin_le_totalMob Sw)
      _ ≤ ((F.LkrN * (1 - Sw)) / F.viscN) / F.mobMin :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hkr F.viscN_pos.le) F.mobMin_pos.le
      _ = (F.LkrN / (F.viscN * F.mobMin)) * (1 - Sw) := by ring

theorem one_le_linearFracFlowBound (F : TwoPhaseFluid) (α : Phase) :
    1 ≤ F.linearFracFlowBound α := by
  cases α
  · simpa using F.fracFlow_le_linearFracFlowBound_mul_sat .wetting ⟨zero_le_one, le_rfl⟩
  · simpa using F.fracFlow_le_linearFracFlowBound_mul_sat .nonwetting ⟨le_rfl, zero_le_one⟩

theorem linearFracFlowBound_pos (F : TwoPhaseFluid) (α : Phase) :
    0 < F.linearFracFlowBound α := zero_lt_one.trans_le (F.one_le_linearFracFlowBound α)

/-- For each fluid phase $\alpha$, there exists a strictly positive constant $l_\alpha > 0$
bounding the fractional flow linearly in the phase saturation on $[0, 1]$. -/
theorem exists_fracFlow_le_linear (F : TwoPhaseFluid) (α : Phase) :
    ∃ l > 0, ∀ Sw ∈ Set.Icc (0 : ℝ) 1, F.fracFlow α Sw ≤ l * α.sat Sw :=
  ⟨F.linearFracFlowBound α, F.linearFracFlowBound_pos α,
    fun _ hSw ↦ F.fracFlow_le_linearFracFlowBound_mul_sat α hSw⟩

/-! ### 4. Peaceman production sink bounds and counterexamples -/

/-- Peaceman fractional-flow production sink law $F_\alpha(S_w) = f_\alpha(S_w) F_t$, expressing
phase withdrawal proportionally to phase fractional mobility. -/
noncomputable def peacemanSink (F : TwoPhaseFluid) (α : Phase) (Ft Sw : ℝ) : ℝ :=
  F.fracFlow α Sw * Ft

theorem peacemanSink_def (F : TwoPhaseFluid) :
    F.peacemanSink = fun α Ft Sw ↦ F.fracFlow α Sw * Ft := by rfl

@[simp] theorem peacemanSink_apply (F : TwoPhaseFluid) (α : Phase) (Ft Sw : ℝ) :
    F.peacemanSink α Ft Sw = F.fracFlow α Sw * Ft := by rfl

theorem sum_peacemanSink (F : TwoPhaseFluid) (Ft Sw : ℝ) :
    (∑ α : Phase, F.peacemanSink α Ft Sw) = Ft := by
  rw [Phase.sum_phase, peacemanSink_apply, peacemanSink_apply, ← add_mul,
    fracFlow_wetting_add_nonwetting, one_mul]

/-- Explicit upper bound $|F_\alpha(S_w)| \le (l_\alpha M) S_\alpha$ for any bounded total source
or sink $|F_t| \le M$ on $[0, 1]$. -/
theorem abs_peacemanSink_le (F : TwoPhaseFluid) (α : Phase) {Ft M Sw : ℝ}
    (hFt : |Ft| ≤ M) (hSw : Sw ∈ Set.Icc (0 : ℝ) 1) :
    |F.peacemanSink α Ft Sw| ≤ (F.linearFracFlowBound α * M) * α.sat Sw := by
  rw [peacemanSink_apply, abs_mul, abs_of_nonneg (F.fracFlow_nonneg α Sw)]
  calc F.fracFlow α Sw * |Ft|
      ≤ (F.linearFracFlowBound α * α.sat Sw) * M :=
        mul_le_mul (F.fracFlow_le_linearFracFlowBound_mul_sat α hSw) hFt (abs_nonneg Ft)
          (mul_nonneg (F.linearFracFlowBound_pos α).le
            ((Phase.sat_nonneg_and_le_one_iff α Sw).mpr hSw).1)
    _ = (F.linearFracFlowBound α * M) * α.sat Sw := by ring

/-- Lower signed bound $F_\alpha(S_w) \ge -(l_\alpha M) S_\alpha$ for any bounded Peaceman sink. -/
theorem neg_mul_le_peacemanSink (F : TwoPhaseFluid) (α : Phase) {Ft M Sw : ℝ}
    (hFt : |Ft| ≤ M) (hSw : Sw ∈ Set.Icc (0 : ℝ) 1) :
    -(F.linearFracFlowBound α * M) * α.sat Sw ≤ F.peacemanSink α Ft Sw := by
  linarith [F.abs_peacemanSink_le α hFt hSw, neg_abs_le (F.peacemanSink α Ft Sw)]

/-- Sharp upper bound on the Peaceman production sink: for any bounded sink $F_t \le 0$ with
$|F_t| \le M$ ($M > 0$), there exists $l_2 > 0$ such that $|F_\alpha(S_w)| \le l_2 S_\alpha$ and
$F_\alpha(S_w) \ge -l_2 S_\alpha$ across $S_w \in [0, 1]$. -/
theorem exists_peacemanSink_upper_bound (F : TwoPhaseFluid) (α : Phase) {Ft M : ℝ}
    (_hSink : Ft ≤ 0) (hM : 0 < M) (hFt : |Ft| ≤ M) :
    ∃ l₂ > 0, ∀ Sw ∈ Set.Icc (0 : ℝ) 1,
      |F.peacemanSink α Ft Sw| ≤ l₂ * α.sat Sw ∧
      -l₂ * α.sat Sw ≤ F.peacemanSink α Ft Sw :=
  ⟨F.linearFracFlowBound α * M, mul_pos (F.linearFracFlowBound_pos α) hM,
    fun _ hSw ↦ ⟨F.abs_peacemanSink_le α hFt hSw, F.neg_mul_le_peacemanSink α hFt hSw⟩⟩

/-- Sharp two-sided bound on the Peaceman production sink above a threshold saturation: when
$F_t \le -c_0 < 0$ and $f_\alpha(S_{w,0}) > 0$ at $\alpha.\mathrm{sat}(S_{w,0}) = S_t$, there
exist $l_1, l_2 > 0$ such that $l_1 S_\alpha \le |F_\alpha(S_w)| \le l_2 S_\alpha$ for all
$S_w \in [0, 1]$ satisfying $S_\alpha \ge S_t$. -/
theorem exists_peacemanSink_two_sided_bound (F : TwoPhaseFluid) (α : Phase)
    {Ft c₀ St Sw₀ : ℝ} (hc₀ : 0 < c₀) (hFt : Ft ≤ -c₀)
    (hSw₀ : α.sat Sw₀ = St) (hf₀ : 0 < F.fracFlow α Sw₀) :
    ∃ l₁ > 0, ∃ l₂ > 0, ∀ Sw ∈ Set.Icc (0 : ℝ) 1, St ≤ α.sat Sw →
      l₁ * α.sat Sw ≤ |F.peacemanSink α Ft Sw| ∧
      |F.peacemanSink α Ft Sw| ≤ l₂ * α.sat Sw := by
  have habs_Ft : c₀ ≤ |Ft| := by rw [abs_of_neg (by linarith)]; linarith
  refine ⟨F.fracFlow α Sw₀ * c₀, mul_pos hf₀ hc₀,
    F.linearFracFlowBound α * |Ft|, mul_pos (F.linearFracFlowBound_pos α) (hc₀.trans_le habs_Ft),
    fun Sw hSw hSt_le ↦ ⟨?_, F.abs_peacemanSink_le α le_rfl hSw⟩⟩
  have hsat : 0 ≤ α.sat Sw ∧ α.sat Sw ≤ 1 := (Phase.sat_nonneg_and_le_one_iff α Sw).mpr hSw
  have hmono : F.fracFlow α Sw₀ ≤ F.fracFlow α Sw :=
    F.fracFlow_mono_of_sat_le α (by linarith [hSw₀])
  rw [peacemanSink_apply, abs_mul, abs_of_nonneg (F.fracFlow_nonneg α Sw)]
  calc (F.fracFlow α Sw₀ * c₀) * α.sat Sw
      ≤ F.fracFlow α Sw₀ * c₀ := by nlinarith [mul_pos hf₀ hc₀, hsat.2]
    _ ≤ F.fracFlow α Sw * |Ft| := mul_le_mul hmono habs_Ft hc₀.le (F.fracFlow_nonneg α Sw)

end TwoPhaseFluid

/-- Disproof of the unguarded two-sided sink bound under bare $F_\alpha \le 0$:
(a) $F_\alpha = 0 \le 0$ at $S_\alpha = 1/2 \in (0, 1)$ refutes
$\exists l_1 > 0, l_1 S_\alpha \le |F_\alpha|$;
(b) constant sink $F_\alpha = -1 \le 0$ refutes
$\exists l_2 > 0, \forall S_\alpha \in (0, 1), |F_\alpha| \le l_2 S_\alpha$. -/
theorem not_lemma42_bare_nonpos_sink :
    ((0 : ℝ) ≤ 0 ∧ (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      ¬ ∃ l₁ > (0 : ℝ), l₁ * (1 / 2) ≤ |(0 : ℝ)|) ∧
    ((-1 : ℝ) ≤ 0 ∧
      ¬ ∃ l₂ > (0 : ℝ), ∀ Sα ∈ Set.Ioo (0 : ℝ) 1, |(-1 : ℝ)| ≤ l₂ * Sα) := by
  refine ⟨⟨le_rfl, ⟨by norm_num, by norm_num⟩, ?_⟩, ⟨by norm_num, ?_⟩⟩
  · rintro ⟨l₁, hl₁, hle⟩
    rw [abs_zero] at hle; linarith
  · rintro ⟨l₂, hl₂, hle⟩
    set Sα : ℝ := min (1 / 2) (1 / (2 * l₂))
    have hmem : Sα ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_min (by norm_num) (div_pos one_pos (by linarith)),
        (min_le_left _ _).trans_lt (by norm_num)⟩
    have hbound := hle Sα hmem
    have hmul : l₂ * Sα ≤ 1 / 2 := by
      calc l₂ * Sα ≤ l₂ * (1 / (2 * l₂)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hl₂.le
        _ = 1 / 2 := by field_simp [hl₂.ne']
    rw [abs_neg, abs_one] at hbound; linarith

/-! ### 5. Secant difference quotient and total-mobility perturbation bounds -/

namespace TwoPhaseFluid

/-- Integral secant difference quotient
$\theta(a, b) = \int_0^1 f_w'((1 - t) b + t a)\,dt$ of the wetting fractional flow. -/
noncomputable def secantFracFlow (F : TwoPhaseFluid) (a b : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, F.dfW ((1 - t) * b + t * a)

theorem secantFracFlow_def (F : TwoPhaseFluid) :
    F.secantFracFlow = fun a b ↦ ∫ t in (0 : ℝ)..1, F.dfW ((1 - t) * b + t * a) := by rfl

theorem secantFracFlow_apply (F : TwoPhaseFluid) (a b : ℝ) :
    F.secantFracFlow a b = ∫ t in (0 : ℝ)..1, F.dfW ((1 - t) * b + t * a) := by rfl

/-- Wetting fractional-flow derivative $f_w'$ is globally nonnegative. -/
theorem dfW_nonneg (F : TwoPhaseFluid) (s : ℝ) : 0 ≤ F.dfW s :=
  (F.hasDerivAt_fracFlow_wetting s).nonneg_of_monotone F.fracFlow_wetting_mono

private lemma convex_comb_mem_Icc {a b t : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * b + t * a ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hb.1) (mul_nonneg ht.1 ha.1),
    by nlinarith [ha.2, hb.2, ht.1, ht.2]⟩

private lemma continuousOn_dfW_Icc (F : TwoPhaseFluid) :
    ContinuousOn F.dfW (Set.Icc (0 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨ε / (F.LdfW + 1), div_pos hε (by linarith [F.LdfW_nonneg]), fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc |F.dfW y - F.dfW x|
      ≤ F.LdfW * |y - x| := F.abs_dfW_sub_le y hy x hx
    _ ≤ (F.LdfW + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
    _ < (F.LdfW + 1) * (ε / (F.LdfW + 1)) :=
        mul_lt_mul_of_pos_left hdist (by linarith [F.LdfW_nonneg])
    _ = ε := mul_div_cancel₀ ε (by linarith [F.LdfW_nonneg])

private lemma intervalIntegrable_dfW_seg (F : TwoPhaseFluid) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun t ↦ F.dfW ((1 - t) * b + t * a)) MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  refine F.continuousOn_dfW_Icc.comp ?_ (fun t ht ↦ convex_comb_mem_Icc ha hb ht)
  exact (((continuous_const.sub continuous_id).mul continuous_const).add
    (continuous_id.mul continuous_const)).continuousOn

/-- Exact fundamental-theorem-of-calculus factorization
$f_w(a) - f_w(b) = \theta(a, b)(a - b)$ on $[0, 1]$. -/
theorem fracFlow_sub_eq_secantFracFlow_mul (F : TwoPhaseFluid) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    F.fracFlow .wetting a - F.fracFlow .wetting b = F.secantFracFlow a b * (a - b) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ F.fracFlow .wetting ((1 - s) * b + s * a))
        (F.dfW ((1 - t) * b + t * a) * (a - b)) t := by
    intro t _
    have hseg : HasDerivAt (fun s : ℝ ↦ (1 - s) * b + s * a) (a - b) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * b) (-b) t := by
        convert ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const b using 1
        · funext s; simp [Pi.sub_apply]
        · ring
      have h2 : HasDerivAt (fun s : ℝ ↦ s * a) a t := by
        simpa using (hasDerivAt_id t).mul_const a
      convert h1.add h2 using 1
      ring
    exact (F.hasDerivAt_fracFlow_wetting ((1 - t) * b + t * a)).comp t hseg
  have hint := (F.intervalIntegrable_dfW_seg ha hb).mul_const (a - b)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [sub_self, sub_zero, zero_mul, one_mul, zero_add, add_zero] at hftc
  rw [← hftc, intervalIntegral.integral_mul_const, secantFracFlow_apply]

/-- Nonnegativity of the secant difference quotient $\theta(a, b) \ge 0$ on $[0, 1]$. -/
theorem secantFracFlow_nonneg (F : TwoPhaseFluid) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ F.secantFracFlow a b := by
  rw [secantFracFlow_apply]
  simpa using intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
    (F.intervalIntegrable_dfW_seg ha hb) (fun t _ ↦ F.dfW_nonneg _)

/-- Perturbation bound $|\theta(a_1, b_1) - \theta(a_2, b_2)| \le \frac{L_{df,w}}{2}(|a_1 - a_2| +
|b_1 - b_2|)$ for the secant difference quotient on $[0, 1]$. -/
theorem abs_secantFracFlow_sub_le (F : TwoPhaseFluid) {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : a₁ ∈ Set.Icc (0 : ℝ) 1) (hb₁ : b₁ ∈ Set.Icc (0 : ℝ) 1)
    (ha₂ : a₂ ∈ Set.Icc (0 : ℝ) 1) (hb₂ : b₂ ∈ Set.Icc (0 : ℝ) 1) :
    |F.secantFracFlow a₁ b₁ - F.secantFracFlow a₂ b₂| ≤
      (F.LdfW / 2) * (|a₁ - a₂| + |b₁ - b₂|) := by
  rw [secantFracFlow_apply, secantFracFlow_apply,
    ← intervalIntegral.integral_sub (F.intervalIntegrable_dfW_seg ha₁ hb₁)
      (F.intervalIntegrable_dfW_seg ha₂ hb₂)]
  set A := |a₁ - a₂|
  set B := |b₁ - b₂|
  let maj : ℝ → ℝ := fun t ↦ F.LdfW * ((1 - t) * B + t * A)
  have hmaj_int : IntervalIntegrable maj MeasureTheory.volume 0 1 :=
    (continuous_const.mul (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  have hnorm :
      ‖∫ t in (0 : ℝ)..1,
          (F.dfW ((1 - t) * b₁ + t * a₁) - F.dfW ((1 - t) * b₂ + t * a₂))‖ ≤
        ∫ t in (0 : ℝ)..1, maj t := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ hmaj_int
    refine Filter.Eventually.of_forall (fun t ht ↦ ?_)
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    rw [Real.norm_eq_abs]
    calc |F.dfW ((1 - t) * b₁ + t * a₁) - F.dfW ((1 - t) * b₂ + t * a₂)|
        ≤ F.LdfW * |((1 - t) * b₁ + t * a₁) - ((1 - t) * b₂ + t * a₂)| :=
          F.abs_dfW_sub_le _ (convex_comb_mem_Icc ha₁ hb₁ htIcc)
            _ (convex_comb_mem_Icc ha₂ hb₂ htIcc)
      _ = F.LdfW * |(1 - t) * (b₁ - b₂) + t * (a₁ - a₂)| := by congr 2; ring
      _ ≤ F.LdfW * ((1 - t) * B + t * A) := by
          refine mul_le_mul_of_nonneg_left ?_ F.LdfW_nonneg
          calc |(1 - t) * (b₁ - b₂) + t * (a₁ - a₂)|
              ≤ |(1 - t) * (b₁ - b₂)| + |t * (a₁ - a₂)| := abs_add_le _ _
            _ = (1 - t) * B + t * A := by
                rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr htIcc.2),
                  abs_of_nonneg htIcc.1]
  have heval : (∫ t in (0 : ℝ)..1, maj t) = (F.LdfW / 2) * (A + B) := by
    let G : ℝ → ℝ := fun t ↦ F.LdfW * ((t - t ^ 2 / 2) * B + (t ^ 2 / 2) * A)
    have hG : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (maj t) t := by
      intro t _
      have ht2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1
        ring
      exact ((((hasDerivAt_id t).sub ht2).mul_const B).add (ht2.mul_const A)).const_mul F.LdfW
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hmaj_int]
    dsimp only [G]; ring
  rw [Real.norm_eq_abs] at hnorm
  exact hnorm.trans_eq heval

/-- Uniform upper bound $\theta(a, b) \le L_f$ for the secant difference quotient on $[0, 1]$. -/
theorem secantFracFlow_le_lipFracFlow (F : TwoPhaseFluid) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    F.secantFracFlow a b ≤ F.lipFracFlow := by
  have hne : ∀ {x y : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 → x ≠ y →
      F.secantFracFlow x y ≤ F.lipFracFlow := by
    intro x y hx hy hxy
    have hlip := F.abs_fracFlow_sub_le .wetting hx hy
    rw [F.fracFlow_sub_eq_secantFracFlow_mul hx hy, abs_mul] at hlip
    exact (le_abs_self _).trans (le_of_mul_le_mul_right hlip (abs_pos.mpr (sub_ne_zero.mpr hxy)))
  by_cases hab : a ≠ b
  · exact hne ha hb hab
  · push Not at hab; subst hab
    by_contra hlt; push Not at hlt
    set δ : ℝ := F.secantFracFlow a a - F.lipFracFlow
    have hδ : 0 < δ := sub_pos.mpr hlt
    have hLpos : 0 < F.LdfW + 1 := by linarith [F.LdfW_nonneg]
    set r : ℝ := min (1 / 4) (δ / (F.LdfW + 1))
    have hr_pos : 0 < r := lt_min (by norm_num) (div_pos hδ hLpos)
    have hr_q : r ≤ 1 / 4 := min_le_left _ _
    set c : ℝ := if a ≤ 1 / 2 then a + r else a - r
    have hc_mem : c ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [c]; split_ifs <;> exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have hca_ne : c ≠ a := by dsimp only [c]; split_ifs <;> linarith
    have hdist : |a - c| = r := by
      dsimp only [c]; split_ifs
      · rw [show a - (a + r) = -r by ring, abs_neg, abs_of_pos hr_pos]
      · rw [show a - (a - r) = r by ring, abs_of_pos hr_pos]
    have hsec_ca : F.secantFracFlow c a ≤ F.lipFracFlow := hne hc_mem ha hca_ne
    have hdiff := F.abs_secantFracFlow_sub_le ha ha hc_mem ha
    rw [hdist, sub_self, abs_zero, add_zero] at hdiff
    have h2 : (F.LdfW + 1) * r ≤ δ := by
      calc (F.LdfW + 1) * r ≤ (F.LdfW + 1) * (δ / (F.LdfW + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hLpos.le
        _ = δ := mul_div_cancel₀ δ hLpos.ne'
    have hstep : (F.LdfW / 2) * r < δ := by nlinarith [F.LdfW_nonneg]
    linarith [(le_abs_self _).trans hdiff]

/-- Relative total-mobility perturbation bound
$|(\lambda_t(a) - \lambda_t(b)) / \lambda_t(b)| \le (L_{\lambda_t} / \lambda_{\min}) |a - b|$
on $[0, 1]$. -/
theorem abs_totalMob_rel_sub_le (F : TwoPhaseFluid) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    |(F.totalMob a - F.totalMob b) / F.totalMob b| ≤
      (F.lipTotalMob / F.mobMin) * |a - b| := by
  rw [abs_div, abs_of_pos (F.totalMob_pos b)]
  calc |F.totalMob a - F.totalMob b| / F.totalMob b
      ≤ (F.lipTotalMob * |a - b|) / F.mobMin :=
        div_le_div₀ (mul_nonneg F.lipTotalMob_nonneg (abs_nonneg _))
          (F.abs_totalMob_sub_le ha hb) F.mobMin_pos (F.mobMin_le_totalMob b)
    _ = (F.lipTotalMob / F.mobMin) * |a - b| := mul_div_right_comm _ _ _

/-- Total-mobility ratio bound $\lambda_t(a) / \lambda_t(b) \le \lambda_{\max} / \lambda_{\min}$
on $[0, 1]$. -/
theorem totalMob_div_le (F : TwoPhaseFluid) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (_hb : b ∈ Set.Icc (0 : ℝ) 1) :
    F.totalMob a / F.totalMob b ≤ F.mobMax / F.mobMin :=
  div_le_div₀ F.mobMax_pos.le (F.totalMob_le_mobMax ha) F.mobMin_pos (F.mobMin_le_totalMob b)

/-- Lipschitz bound on the inverse square root of total mobility:
$|(\lambda_t(a))^{-1/2} - (\lambda_t(b))^{-1/2}| \le
\frac{L_{\lambda_t}}{2 \lambda_{\min} \sqrt{\lambda_{\min}}} |a - b|$ on $[0, 1]$. -/
theorem abs_inv_sqrt_totalMob_sub_le (F : TwoPhaseFluid) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    |(F.totalMob a)⁻¹.sqrt - (F.totalMob b)⁻¹.sqrt| ≤
      (F.lipTotalMob / (2 * F.mobMin * F.mobMin.sqrt)) * |a - b| := by
  set ta := F.totalMob a; set tb := F.totalMob b; set m := F.mobMin
  have hm : 0 < m := F.mobMin_pos
  have hta : 0 < ta := F.totalMob_pos a
  have htb : 0 < tb := F.totalMob_pos b
  have hsm : 0 < m.sqrt := Real.sqrt_pos.mpr hm
  have hsta : 0 < ta.sqrt := Real.sqrt_pos.mpr hta
  have hstb : 0 < tb.sqrt := Real.sqrt_pos.mpr htb
  have hconj :
      ta⁻¹.sqrt - tb⁻¹.sqrt = (tb - ta) / (ta.sqrt * tb.sqrt * (ta.sqrt + tb.sqrt)) := by
    rw [Real.sqrt_inv, Real.sqrt_inv, inv_sub_inv hsta.ne' hstb.ne']
    have hdiff : tb - ta = (tb.sqrt - ta.sqrt) * (ta.sqrt + tb.sqrt) := by
      linear_combination -(Real.mul_self_sqrt htb.le) + Real.mul_self_sqrt hta.le
    rw [hdiff, mul_div_mul_right _ _ (add_pos hsta hstb).ne']
  have hden_pos : 0 < ta.sqrt * tb.sqrt * (ta.sqrt + tb.sqrt) :=
    mul_pos (mul_pos hsta hstb) (add_pos hsta hstb)
  have hden_ge : 2 * m * m.sqrt ≤ ta.sqrt * tb.sqrt * (ta.sqrt + tb.sqrt) := by
    have hprod : m ≤ ta.sqrt * tb.sqrt := by
      calc m = m.sqrt * m.sqrt := (Real.mul_self_sqrt hm.le).symm
        _ ≤ ta.sqrt * tb.sqrt := mul_le_mul (Real.sqrt_le_sqrt (F.mobMin_le_totalMob a))
            (Real.sqrt_le_sqrt (F.mobMin_le_totalMob b)) hsm.le hsta.le
    calc 2 * m * m.sqrt = m * (2 * m.sqrt) := by ring
      _ ≤ (ta.sqrt * tb.sqrt) * (ta.sqrt + tb.sqrt) := mul_le_mul hprod
          (by linarith [Real.sqrt_le_sqrt (F.mobMin_le_totalMob a),
            Real.sqrt_le_sqrt (F.mobMin_le_totalMob b)]) (by positivity) (mul_pos hsta hstb).le
  rw [hconj, abs_div, abs_of_pos hden_pos, abs_sub_comm]
  calc |ta - tb| / (ta.sqrt * tb.sqrt * (ta.sqrt + tb.sqrt))
      ≤ (F.lipTotalMob * |a - b|) / (2 * m * m.sqrt) :=
        div_le_div₀ (mul_nonneg F.lipTotalMob_nonneg (abs_nonneg _))
          (F.abs_totalMob_sub_le ha hb) (by positivity) hden_ge
    _ = (F.lipTotalMob / (2 * m * m.sqrt)) * |a - b| := mul_div_right_comm _ _ _

end TwoPhaseFluid

/-! ### 6. Hoteit–Firoozabadi quadratic Corey fluid and capillary pressure model -/

/-- Effective wetting saturation $\bar S_w = (S_w - S_{rw}) / (1 - S_{rw} - S_{rn})$. -/
noncomputable def effSatW (Srw Srn Sw : ℝ) : ℝ := (Sw - Srw) / (1 - Srw - Srn)

theorem effSatW_def : effSatW = fun Srw Srn Sw ↦ (Sw - Srw) / (1 - Srw - Srn) := by rfl

@[simp] theorem effSatW_apply (Srw Srn Sw : ℝ) :
    effSatW Srw Srn Sw = (Sw - Srw) / (1 - Srw - Srn) := by rfl

theorem one_sub_effSatW {Srw Srn : ℝ} (hsum : Srw + Srn < 1) (Sw : ℝ) :
    1 - effSatW Srw Srn Sw = (1 - Sw - Srn) / (1 - Srw - Srn) := by
  have hΔ : 1 - Srw - Srn ≠ 0 := by linarith
  rw [effSatW_apply]; field_simp [hΔ]; ring

private lemma abs_max_zero_sub_le (x y : ℝ) : |max 0 x - max 0 y| ≤ |x - y| := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · simp only [max_eq_right hx, max_eq_right hy, le_rfl]
  · simp only [max_eq_right hx, max_eq_left hy, sub_zero]
    rw [abs_of_nonneg hx, abs_of_nonneg (by linarith)]; linarith
  · simp only [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg]
    rw [abs_of_nonneg hy, abs_of_nonpos (by linarith)]; linarith
  · simp only [max_eq_left hx, max_eq_left hy, sub_self, abs_zero, abs_nonneg]

private lemma abs_posSq_sub_le {u v M : ℝ} (hu : u ≤ M) (hv : v ≤ M) (hM : 0 ≤ M) :
    |(max 0 u) ^ 2 - (max 0 v) ^ 2| ≤ (2 * M) * |u - v| := by
  have hsum_nn : 0 ≤ max (0 : ℝ) u + max (0 : ℝ) v :=
    add_nonneg (le_max_left (0 : ℝ) u) (le_max_left (0 : ℝ) v)
  have hsum_le : max (0 : ℝ) u + max (0 : ℝ) v ≤ 2 * M := by
    linarith [max_le hM hu, max_le hM hv]
  calc |(max 0 u) ^ 2 - (max 0 v) ^ 2|
      = |max 0 u - max 0 v| * (max 0 u + max 0 v) := by
        rw [show (max 0 u) ^ 2 - (max 0 v) ^ 2 =
          (max 0 u - max 0 v) * (max 0 u + max 0 v) by ring, abs_mul,
          abs_of_nonneg (a := max 0 u + max 0 v) hsum_nn]
    _ ≤ |u - v| * (2 * M) :=
        mul_le_mul (abs_max_zero_sub_le u v) hsum_le hsum_nn (abs_nonneg _)
    _ = (2 * M) * |u - v| := mul_comm _ _

private lemma hasDerivAt_posSq (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (max 0 x) ^ 2) (2 * max 0 u) u := by
  rcases lt_trichotomy 0 u with hu | rfl | hu
  · have hev : (fun x : ℝ ↦ (max 0 x) ^ 2) =ᶠ[nhds u] (fun x : ℝ ↦ x ^ 2) := by
      filter_upwards [lt_mem_nhds hu] with x hx; simp [max_eq_right hx.le]
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    simpa [max_eq_right hu.le] using hd.congr_of_eventuallyEq hev
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hsl : (fun t : ℝ ↦ t⁻¹ • ((max 0 (0 + t)) ^ 2 - (max 0 (0 : ℝ)) ^ 2)) =
        fun t : ℝ ↦ max 0 t := by
      funext t
      simp only [zero_add, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero, smul_eq_mul]
      rcases le_or_gt t 0 with ht | ht
      · simp [max_eq_left ht]
      · rw [max_eq_right ht.le]; field_simp [ht.ne']
    rw [hsl]
    have hc : Filter.Tendsto (fun t : ℝ ↦ max 0 t) (nhds 0) (nhds (max 0 0)) :=
      (continuous_const.max continuous_id).tendsto (0 : ℝ)
    rw [max_self] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  · have hev : (fun x : ℝ ↦ (max 0 x) ^ 2) =ᶠ[nhds u] (fun _ : ℝ ↦ (0 : ℝ)) := by
      filter_upwards [gt_mem_nhds hu] with x hx; simp [max_eq_left hx.le]
    simpa [max_eq_left hu.le] using (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev

private lemma abs_mul_sub_le_on_Icc {f g : ℝ → ℝ} {Mf Mg Lf Lg : ℝ}
    (hMf0 : 0 ≤ Mf)
    (hfM : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ Mf) (hgM : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ Mg)
    (hfL : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, |f a - f b| ≤ Lf * |a - b|)
    (hgL : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, |g a - g b| ≤ Lg * |a - b|)
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    |f a * g a - f b * g b| ≤ (Lf * Mg + Mf * Lg) * |a - b| := by
  have hLf_nn : 0 ≤ Lf * |a - b| := (abs_nonneg (f a - f b)).trans (hfL a ha b hb)
  calc |f a * g a - f b * g b|
      = |(f a - f b) * g a + f b * (g a - g b)| := by ring_nf
    _ ≤ |(f a - f b) * g a| + |f b * (g a - g b)| := abs_add_le _ _
    _ = |f a - f b| * |g a| + |f b| * |g a - g b| := by rw [abs_mul, abs_mul]
    _ ≤ (Lf * |a - b|) * Mg + Mf * (Lg * |a - b|) := add_le_add
        (mul_le_mul (hfL a ha b hb) (hgM a ha) (abs_nonneg _) hLf_nn)
        (mul_le_mul (hfM b hb) (hgL a ha b hb) (abs_nonneg _) hMf0)
    _ = (Lf * Mg + Mf * Lg) * |a - b| := by ring

private lemma abs_div_sub_le_on_Icc {N D : ℝ → ℝ} {MN mD LN LD : ℝ}
    (hmD : 0 < mD) (hMN0 : 0 ≤ MN) (hLN0 : 0 ≤ LN) (hLD0 : 0 ≤ LD)
    (hNM : ∀ x ∈ Set.Icc (0 : ℝ) 1, |N x| ≤ MN) (hDm : ∀ x ∈ Set.Icc (0 : ℝ) 1, mD ≤ D x)
    (hNL : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, |N a - N b| ≤ LN * |a - b|)
    (hDL : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, |D a - D b| ≤ LD * |a - b|)
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    |N a / D a - N b / D b| ≤ (LN / mD + MN * LD / mD ^ 2) * |a - b| := by
  have hDa : 0 < D a := hmD.trans_le (hDm a ha)
  have hDb : 0 < D b := hmD.trans_le (hDm b hb)
  rw [show N a / D a - N b / D b = (N a - N b) / D a + (N b * (D b - D a)) / (D a * D b) by
    field_simp [hDa.ne', hDb.ne']; ring]
  have h1 : |(N a - N b) / D a| ≤ (LN / mD) * |a - b| := by
    rw [abs_div, abs_of_pos hDa, ← mul_div_right_comm]
    exact div_le_div₀ (mul_nonneg hLN0 (abs_nonneg _)) (hNL a ha b hb) hmD (hDm a ha)
  have h2 : |(N b * (D b - D a)) / (D a * D b)| ≤ (MN * LD / mD ^ 2) * |a - b| := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hDa hDb), abs_sub_comm]
    calc (|N b| * |D a - D b|) / (D a * D b)
        ≤ (MN * (LD * |a - b|)) / mD ^ 2 := div_le_div₀
          (mul_nonneg hMN0 (mul_nonneg hLD0 (abs_nonneg _)))
          (mul_le_mul (hNM b hb) (hDL a ha b hb) (abs_nonneg _) hMN0) (sq_pos_of_pos hmD)
          (by rw [sq]; exact mul_le_mul (hDm a ha) (hDm b hb) hmD.le hDa.le)
      _ = (MN * LD / mD ^ 2) * |a - b| := by ring
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma hoteit_totalMob_lower {Srw Srn : ℝ} (hsum : Srw + Srn < 1) (s : ℝ) :
    (1 / 20 : ℝ) ≤ (max 0 ((s - Srw) / (1 - Srw - Srn))) ^ 2 / 1 +
      (max 0 ((1 - s - Srn) / (1 - Srw - Srn))) ^ 2 / 5 := by
  set Δ := 1 - Srw - Srn
  have hΔ : 0 < Δ := by dsimp only [Δ]; linarith
  have hpart : (s - Srw) / Δ + (1 - s - Srn) / Δ = 1 := by
    rw [← add_div, show (s - Srw) + (1 - s - Srn) = Δ by dsimp only [Δ]; ring, div_self hΔ.ne']
  rcases le_or_gt (1 / 2 : ℝ) ((s - Srw) / Δ) with hw | hw
  · have hkw : (1 / 4 : ℝ) ≤ (max 0 ((s - Srw) / Δ)) ^ 2 := by
      calc (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) (hw.trans (le_max_right (0 : ℝ) _)) 2
    linarith [div_nonneg (sq_nonneg (max 0 ((1 - s - Srn) / Δ))) (by norm_num : (0 : ℝ) ≤ 5)]
  · have hv : (1 / 2 : ℝ) ≤ (1 - s - Srn) / Δ := by linarith
    have hkn : (1 / 4 : ℝ) ≤ (max 0 ((1 - s - Srn) / Δ)) ^ 2 := by
      calc (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) (hv.trans (le_max_right (0 : ℝ) _)) 2
    linarith [sq_nonneg (max 0 ((s - Srw) / Δ))]

private lemma posSq_le_inv_sq {u Δ : ℝ} (hΔ : 0 < Δ) (hu : u ≤ 1 / Δ) :
    (max 0 u) ^ 2 ≤ 1 / Δ ^ 2 := by
  calc (max 0 u) ^ 2 ≤ (1 / Δ) ^ 2 :=
        pow_le_pow_left₀ (le_max_left (0 : ℝ) u) (max_le (by positivity) hu) 2
    _ = 1 / Δ ^ 2 := by ring

private lemma abs_posSq_sub_le_inv_sq {u v Δ d : ℝ} (hΔ : 0 < Δ) (hu : u ≤ 1 / Δ)
    (hv : v ≤ 1 / Δ) (hsub : |u - v| = d / Δ) :
    |(max 0 u) ^ 2 - (max 0 v) ^ 2| ≤ (2 / Δ ^ 2) * d := by
  calc |(max 0 u) ^ 2 - (max 0 v) ^ 2| ≤ (2 * (1 / Δ)) * |u - v| :=
        abs_posSq_sub_le hu hv (by positivity)
    _ = (2 / Δ ^ 2) * d := by rw [hsub]; ring

private noncomputable def mkHoteitFluid (Srw Srn Δ : ℝ) (h0w : 0 ≤ Srw) (h0n : 0 ≤ Srn)
    (hsum : Srw + Srn < 1) (hΔ : 0 < Δ) (hΔ_eq : Δ = 1 - Srw - Srn) : TwoPhaseFluid where
  porosity := 1 / 5
  porosity_pos := by norm_num
  porosity_lt_one := by norm_num
  viscW := 1
  viscN := 5
  viscW_pos := by norm_num
  viscN_pos := by norm_num
  krW s := (max 0 ((s - Srw) / Δ)) ^ 2
  krN s := (max 0 ((1 - s - Srn) / Δ)) ^ 2
  krW_nonneg _ := sq_nonneg _
  krN_nonneg _ := sq_nonneg _
  krW_zero_of_nonpos s hs := by
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ.le), zero_pow (by decide)]
  krN_zero_of_one_le s hs := by
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ.le), zero_pow (by decide)]
  krW_mono _ _ hab := pow_le_pow_left₀ (le_max_left (0 : ℝ) _)
    (max_le_max_left 0 (div_le_div_of_nonneg_right (by linarith) hΔ.le)) 2
  krN_anti _ _ hab := pow_le_pow_left₀ (le_max_left (0 : ℝ) _)
    (max_le_max_left 0 (div_le_div_of_nonneg_right (by linarith) hΔ.le)) 2
  LkrW := 2 / Δ ^ 2
  LkrN := 2 / Δ ^ 2
  LkrW_nonneg := by positivity
  LkrN_nonneg := by positivity
  abs_krW_sub_le a ha b hb := abs_posSq_sub_le_inv_sq hΔ
    (div_le_div_of_nonneg_right (by linarith [ha.2]) hΔ.le)
    (div_le_div_of_nonneg_right (by linarith [hb.2]) hΔ.le)
    (by rw [show (a - Srw) / Δ - (b - Srw) / Δ = (a - b) / Δ by ring, abs_div, abs_of_pos hΔ])
  abs_krN_sub_le a ha b hb := abs_posSq_sub_le_inv_sq hΔ
    (div_le_div_of_nonneg_right (by linarith [ha.1]) hΔ.le)
    (div_le_div_of_nonneg_right (by linarith [hb.1]) hΔ.le)
    (by rw [show (1 - a - Srn) / Δ - (1 - b - Srn) / Δ = -(a - b) / Δ by ring,
      abs_div, abs_neg, abs_of_pos hΔ])
  mobMin := 1 / 20
  mobMin_pos := by norm_num
  mobMin_le s := by rw [hΔ_eq]; exact hoteit_totalMob_lower hsum s
  dfW s :=
    (((2 / Δ) * max 0 ((s - Srw) / Δ)) * ((max 0 ((1 - s - Srn) / Δ)) ^ 2 / 5) -
      ((max 0 ((s - Srw) / Δ)) ^ 2 / 1) * (-(2 / (5 * Δ)) * max 0 ((1 - s - Srn) / Δ))) /
      ((max 0 ((s - Srw) / Δ)) ^ 2 / 1 + (max 0 ((1 - s - Srn) / Δ)) ^ 2 / 5) ^ 2
  hasDerivAt_fracFlowW s := by
    have hu : HasDerivAt (fun x ↦ (x - Srw) / Δ) (1 / Δ) s := by
      simpa [one_div] using ((hasDerivAt_id s).sub_const Srw).div_const Δ
    have hv : HasDerivAt (fun x ↦ (1 - x - Srn) / Δ) (-1 / Δ) s := by
      have h1x : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := by
        convert (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s) using 1
        · funext x; simp [Pi.sub_apply]
        · ring
      convert (h1x.sub_const Srn).div_const Δ using 1
    have hlw : HasDerivAt (fun x ↦ (max 0 ((x - Srw) / Δ)) ^ 2 / 1)
        ((2 / Δ) * max 0 ((s - Srw) / Δ)) s := by
      convert ((hasDerivAt_posSq ((s - Srw) / Δ)).comp s hu).div_const 1 using 1
      · rfl
      · ring
    have hln : HasDerivAt (fun x ↦ (max 0 ((1 - x - Srn) / Δ)) ^ 2 / 5)
        (-(2 / (5 * Δ)) * max 0 ((1 - s - Srn) / Δ)) s := by
      convert ((hasDerivAt_posSq ((1 - s - Srn) / Δ)).comp s hv).div_const 5 using 1
      · rfl
      · ring
    have hlt_pos : (1 / 20 : ℝ) ≤
        (max 0 ((s - Srw) / Δ)) ^ 2 / 1 + (max 0 ((1 - s - Srn) / Δ)) ^ 2 / 5 := by
      rw [hΔ_eq]; exact hoteit_totalMob_lower hsum s
    convert hlw.div (hlw.add hln) (by simp only [Pi.add_apply]; linarith) using 1
    simp only [Pi.add_apply]; ring
  LdfW := (12 / Δ ^ 4) / (1 / 400) + (4 / Δ ^ 4) * (16 / Δ ^ 4) / (1 / 400) ^ 2
  LdfW_nonneg := by positivity
  abs_dfW_sub_le a ha b hb := by
    let lw : ℝ → ℝ := fun x ↦ (max 0 ((x - Srw) / Δ)) ^ 2 / 1
    let ln : ℝ → ℝ := fun x ↦ (max 0 ((1 - x - Srn) / Δ)) ^ 2 / 5
    let dLw : ℝ → ℝ := fun x ↦ (2 / Δ) * max 0 ((x - Srw) / Δ)
    let dLn : ℝ → ℝ := fun x ↦ -(2 / (5 * Δ)) * max 0 ((1 - x - Srn) / Δ)
    let Lt : ℝ → ℝ := fun x ↦ lw x + ln x
    have huw : ∀ x ∈ Set.Icc (0 : ℝ) 1, (x - Srw) / Δ ≤ 1 / Δ := fun x hx ↦
      div_le_div_of_nonneg_right (by linarith [hx.2]) hΔ.le
    have hun : ∀ x ∈ Set.Icc (0 : ℝ) 1, (1 - x - Srn) / Δ ≤ 1 / Δ := fun x hx ↦
      div_le_div_of_nonneg_right (by linarith [hx.1]) hΔ.le
    have hsubw : ∀ x y : ℝ, |(x - Srw) / Δ - (y - Srw) / Δ| = |x - y| / Δ := fun x y ↦ by
      rw [show (x - Srw) / Δ - (y - Srw) / Δ = (x - y) / Δ by ring, abs_div, abs_of_pos hΔ]
    have hsubn : ∀ x y : ℝ, |(1 - x - Srn) / Δ - (1 - y - Srn) / Δ| = |x - y| / Δ := fun x y ↦ by
      rw [show (1 - x - Srn) / Δ - (1 - y - Srn) / Δ = -(x - y) / Δ by ring,
        abs_div, abs_neg, abs_of_pos hΔ]
    have hlwM : ∀ x ∈ Set.Icc (0 : ℝ) 1, |lw x| ≤ 1 / Δ ^ 2 := fun x hx ↦ by
      dsimp only [lw]; rw [div_one, abs_of_nonneg (sq_nonneg _)]
      exact posSq_le_inv_sq hΔ (huw x hx)
    have hlnM : ∀ x ∈ Set.Icc (0 : ℝ) 1, |ln x| ≤ 1 / Δ ^ 2 := fun x hx ↦ by
      dsimp only [ln]; rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num))]
      linarith [posSq_le_inv_sq hΔ (hun x hx), sq_nonneg (max 0 ((1 - x - Srn) / Δ))]
    have hlwL : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        |lw x - lw y| ≤ (2 / Δ ^ 2) * |x - y| := fun x hx y hy ↦ by
      dsimp only [lw]; rw [div_one, div_one]
      exact abs_posSq_sub_le_inv_sq hΔ (huw x hx) (huw y hy) (hsubw x y)
    have hlnL : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        |ln x - ln y| ≤ (2 / Δ ^ 2) * |x - y| := fun x hx y hy ↦ by
      dsimp only [ln]; rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
      have hsq := abs_posSq_sub_le_inv_sq hΔ (hun x hx) (hun y hy) (hsubn x y)
      linarith [abs_nonneg ((max 0 ((1 - x - Srn) / Δ)) ^ 2 - (max 0 ((1 - y - Srn) / Δ)) ^ 2)]
    have hdLwM : ∀ x ∈ Set.Icc (0 : ℝ) 1, |dLw x| ≤ 2 / Δ ^ 2 := fun x hx ↦ by
      dsimp only [dLw]; rw [abs_of_nonneg (mul_nonneg (by positivity) (le_max_left (0 : ℝ) _))]
      calc (2 / Δ) * max 0 ((x - Srw) / Δ) ≤ (2 / Δ) * (1 / Δ) :=
            mul_le_mul_of_nonneg_left (max_le (by positivity) (huw x hx)) (by positivity)
        _ = 2 / Δ ^ 2 := by ring
    have hdLnM : ∀ x ∈ Set.Icc (0 : ℝ) 1, |dLn x| ≤ 2 / Δ ^ 2 := fun x hx ↦ by
      dsimp only [dLn]
      rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (le_max_left (0 : ℝ) _))]
      have h1 := mul_le_mul_of_nonneg_left (max_le (by positivity) (hun x hx))
        (by positivity : 0 ≤ 2 / (5 * Δ))
      have h2 : (2 / (5 * Δ)) * (1 / Δ) = (2 / Δ ^ 2) / 5 := by ring
      have h3 : 0 ≤ 2 / Δ ^ 2 := by positivity
      linarith
    have hdLwL : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        |dLw x - dLw y| ≤ (2 / Δ ^ 2) * |x - y| := fun x _ y _ ↦ by
      dsimp only [dLw]; rw [← mul_sub, abs_mul, abs_of_pos (div_pos two_pos hΔ)]
      calc (2 / Δ) * |max 0 ((x - Srw) / Δ) - max 0 ((y - Srw) / Δ)|
          ≤ (2 / Δ) * (|x - y| / Δ) := mul_le_mul_of_nonneg_left
            ((abs_max_zero_sub_le _ _).trans_eq (hsubw x y)) (by positivity)
        _ = (2 / Δ ^ 2) * |x - y| := by ring
    have hdLnL : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        |dLn x - dLn y| ≤ (2 / Δ ^ 2) * |x - y| := fun x _ y _ ↦ by
      dsimp only [dLn]
      rw [← mul_sub, neg_mul, abs_neg, abs_mul,
        abs_of_pos (div_pos two_pos (mul_pos (by norm_num) hΔ))]
      have h1 : (2 / (5 * Δ)) * |max 0 ((1 - x - Srn) / Δ) - max 0 ((1 - y - Srn) / Δ)| ≤
          ((2 / Δ ^ 2) * |x - y|) / 5 := by
        calc (2 / (5 * Δ)) * |max 0 ((1 - x - Srn) / Δ) - max 0 ((1 - y - Srn) / Δ)|
            ≤ (2 / (5 * Δ)) * (|x - y| / Δ) := mul_le_mul_of_nonneg_left
              ((abs_max_zero_sub_le _ _).trans_eq (hsubn x y)) (by positivity)
          _ = ((2 / Δ ^ 2) * |x - y|) / 5 := by ring
      have h2 : 0 ≤ (2 / Δ ^ 2) * |x - y| := by positivity
      linarith
    have hnumM : ∀ x ∈ Set.Icc (0 : ℝ) 1, |dLw x * ln x - lw x * dLn x| ≤ 4 / Δ ^ 4 :=
      fun x hx ↦ by
        calc |dLw x * ln x - lw x * dLn x|
            ≤ |dLw x * ln x| + |lw x * dLn x| := abs_sub _ _
          _ = |dLw x| * |ln x| + |lw x| * |dLn x| := by
              rw [abs_mul (dLw x) (ln x), abs_mul (lw x) (dLn x)]
          _ ≤ (2 / Δ ^ 2) * (1 / Δ ^ 2) + (1 / Δ ^ 2) * (2 / Δ ^ 2) := add_le_add
              (mul_le_mul (hdLwM x hx) (hlnM x hx) (abs_nonneg _) (by positivity))
              (mul_le_mul (hlwM x hx) (hdLnM x hx) (abs_nonneg _) (by positivity))
          _ = 4 / Δ ^ 4 := by ring
    have hnumL : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        |(dLw x * ln x - lw x * dLn x) - (dLw y * ln y - lw y * dLn y)| ≤
          (12 / Δ ^ 4) * |x - y| := fun x hx y hy ↦ by
      have hp1 := abs_mul_sub_le_on_Icc (by positivity) hdLwM hlnM hdLwL hlnL hx hy
      have hp2 := abs_mul_sub_le_on_Icc (by positivity) hlwM hdLnM hlwL hdLnL hx hy
      calc |(dLw x * ln x - lw x * dLn x) - (dLw y * ln y - lw y * dLn y)|
          = |(dLw x * ln x - dLw y * ln y) - (lw x * dLn x - lw y * dLn y)| := by ring_nf
        _ ≤ |dLw x * ln x - dLw y * ln y| + |lw x * dLn x - lw y * dLn y| := abs_sub _ _
        _ ≤ _ := add_le_add hp1 hp2
        _ = (12 / Δ ^ 4) * |x - y| := by ring
    have hden_ge : ∀ x ∈ Set.Icc (0 : ℝ) 1, (1 / 400 : ℝ) ≤ (Lt x) ^ 2 := fun x _ ↦ by
      have h20 : (1 / 20 : ℝ) ≤ Lt x := by
        dsimp only [Lt, lw, ln]; rw [hΔ_eq]; exact hoteit_totalMob_lower hsum x
      calc (1 / 400 : ℝ) = (1 / 20) ^ 2 := by norm_num
        _ ≤ (Lt x) ^ 2 := pow_le_pow_left₀ (by norm_num) h20 2
    have hLtM : ∀ x ∈ Set.Icc (0 : ℝ) 1, |Lt x| ≤ 2 / Δ ^ 2 := fun x hx ↦ by
      calc |lw x + ln x| ≤ |lw x| + |ln x| := abs_add_le _ _
        _ ≤ 1 / Δ ^ 2 + 1 / Δ ^ 2 := add_le_add (hlwM x hx) (hlnM x hx)
        _ = 2 / Δ ^ 2 := by ring
    have hLtL : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        |Lt x - Lt y| ≤ (4 / Δ ^ 2) * |x - y| := fun x hx y hy ↦ by
      calc |(lw x + ln x) - (lw y + ln y)|
          = |(lw x - lw y) + (ln x - ln y)| := by ring_nf
        _ ≤ |lw x - lw y| + |ln x - ln y| := abs_add_le _ _
        _ ≤ _ := add_le_add (hlwL x hx y hy) (hlnL x hx y hy)
        _ = (4 / Δ ^ 2) * |x - y| := by ring
    have hdenL : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        |(Lt x) ^ 2 - (Lt y) ^ 2| ≤ (16 / Δ ^ 4) * |x - y| := fun x hx y hy ↦ by
      calc |(Lt x) ^ 2 - (Lt y) ^ 2|
          = |Lt x * Lt x - Lt y * Lt y| := by rw [sq, sq]
        _ ≤ ((4 / Δ ^ 2) * (2 / Δ ^ 2) + (2 / Δ ^ 2) * (4 / Δ ^ 2)) * |x - y| :=
            abs_mul_sub_le_on_Icc (by positivity) hLtM hLtM hLtL hLtL hx hy
        _ = (16 / Δ ^ 4) * |x - y| := by ring
    exact abs_div_sub_le_on_Icc (by norm_num) (by positivity) (by positivity) (by positivity)
      hnumM hden_ge hnumL hdenL ha hb

/-- Hoteit–Firoozabadi quadratic Corey two-phase fluid with residual saturations
$S_{rw}, S_{rn} \ge 0$ ($S_{rw} + S_{rn} < 1$), porosity $\phi = 1/5$, viscosities $\mu_w = 1$,
$\mu_n = 5$, and globally $C^1$ truncated quadratic relative permeabilities
$k_{rw}(s) = \max(0, \bar S_w(s))^2$, $k_{rn}(s) = \max(0, 1 - \bar S_w(s))^2$. -/
noncomputable def hoteitFluid (Srw Srn : ℝ) (h0w : 0 ≤ Srw) (h0n : 0 ≤ Srn)
    (hsum : Srw + Srn < 1) : TwoPhaseFluid :=
  mkHoteitFluid Srw Srn (1 - Srw - Srn) h0w h0n hsum (by linarith) rfl

@[simp] theorem hoteitFluid_porosity (Srw Srn : ℝ) (h0w : 0 ≤ Srw) (h0n : 0 ≤ Srn)
    (hsum : Srw + Srn < 1) : (hoteitFluid Srw Srn h0w h0n hsum).porosity = 1 / 5 := by rfl

@[simp] theorem hoteitFluid_viscW (Srw Srn : ℝ) (h0w : 0 ≤ Srw) (h0n : 0 ≤ Srn)
    (hsum : Srw + Srn < 1) : (hoteitFluid Srw Srn h0w h0n hsum).viscW = 1 := by rfl

@[simp] theorem hoteitFluid_viscN (Srw Srn : ℝ) (h0w : 0 ≤ Srw) (h0n : 0 ≤ Srn)
    (hsum : Srw + Srn < 1) : (hoteitFluid Srw Srn h0w h0n hsum).viscN = 5 := by rfl

@[simp] theorem hoteitFluid_mobMin (Srw Srn : ℝ) (h0w : 0 ≤ Srw) (h0n : 0 ≤ Srn)
    (hsum : Srw + Srn < 1) : (hoteitFluid Srw Srn h0w h0n hsum).mobMin = 1 / 20 := by rfl

theorem hoteitFluid_krW_apply (Srw Srn : ℝ) (h0w : 0 ≤ Srw) (h0n : 0 ≤ Srn)
    (hsum : Srw + Srn < 1) (Sw : ℝ) :
    (hoteitFluid Srw Srn h0w h0n hsum).krW Sw = (max 0 (effSatW Srw Srn Sw)) ^ 2 := by rfl

theorem hoteitFluid_krN_apply (Srw Srn : ℝ) (h0w : 0 ≤ Srw) (h0n : 0 ≤ Srn)
    (hsum : Srw + Srn < 1) (Sw : ℝ) :
    (hoteitFluid Srw Srn h0w h0n hsum).krN Sw =
      (max 0 ((1 - Sw - Srn) / (1 - Srw - Srn))) ^ 2 := by rfl

/-- On the mobile saturation interval $[S_{rw}, 1 - S_{rn}]$, the wetting and non-wetting
relative permeabilities of `hoteitFluid` coincide with the quadratic laws $\bar S_w^2$ and
$(1 - \bar S_w)^2$. -/
theorem hoteitFluid_kr_eq_effSatW_sq {Srw Srn Sw : ℝ} (h0w : 0 ≤ Srw) (h0n : 0 ≤ Srn)
    (hsum : Srw + Srn < 1) (hSw : Sw ∈ Set.Icc Srw (1 - Srn)) :
    (hoteitFluid Srw Srn h0w h0n hsum).krW Sw = (effSatW Srw Srn Sw) ^ 2 ∧
    (hoteitFluid Srw Srn h0w h0n hsum).krN Sw = (1 - effSatW Srw Srn Sw) ^ 2 := by
  have hΔ : 0 < 1 - Srw - Srn := by linarith
  have heff0 : 0 ≤ effSatW Srw Srn Sw := div_nonneg (sub_nonneg.mpr hSw.1) hΔ.le
  have heff1 : 0 ≤ 1 - effSatW Srw Srn Sw := by
    rw [one_sub_effSatW hsum Sw]; exact div_nonneg (by linarith [hSw.2]) hΔ.le
  exact ⟨by rw [hoteitFluid_krW_apply, max_eq_right heff0],
    by rw [hoteitFluid_krN_apply, ← one_sub_effSatW hsum Sw, max_eq_right heff1]⟩

/-- Numerical benchmark Hoteit–Firoozabadi fluid with $S_{rw} = S_{rn} = 10^{-6}$,
$\phi = 0.2$, $\mu_w = 1$, and $\mu_n = 5$. -/
noncomputable def sec5HoteitFluid : TwoPhaseFluid :=
  hoteitFluid ((10 : ℝ)⁻¹ ^ 6) ((10 : ℝ)⁻¹ ^ 6) (by positivity) (by positivity) (by norm_num)

/-- Disproof of the global linear lower bound on $(0, 1)$ for the Peaceman production sink
under quadratic Corey mobilities: because $f_w(S_w) \le 20 (S_w / \Delta)^2$, the ratio
$|F_w(S_w)| / S_w \to 0$ as $S_w \to 0^+$, refuting
$\exists l_1 > 0, \forall S_w \in (0, 1), l_1 S_w \le |f_w(S_w) \cdot (-1)|$ for every
`hoteitFluid` instance (including zero residual saturations $S_{rw} = S_{rn} = 0$). -/
theorem not_lemma42_lower_bound_quadratic_corey (Srw Srn : ℝ) (h0w : 0 ≤ Srw) (h0n : 0 ≤ Srn)
    (hsum : Srw + Srn < 1) :
    ¬ ∃ l₁ > 0, ∀ Sw ∈ Set.Ioo (0 : ℝ) 1,
      l₁ * Sw ≤ |(hoteitFluid Srw Srn h0w h0n hsum).peacemanSink .wetting (-1) Sw| := by
  rintro ⟨l₁, hl₁, hlow⟩
  set F := hoteitFluid Srw Srn h0w h0n hsum
  have hΔ : 0 < 1 - Srw - Srn := by linarith
  set Sw : ℝ := min (1 / 2) (l₁ * (1 - Srw - Srn) ^ 2 / 40)
  have hSw_pos : 0 < Sw := lt_min (by norm_num) (by positivity)
  have hSw_mem : Sw ∈ Set.Ioo (0 : ℝ) 1 := ⟨hSw_pos, (min_le_left _ _).trans_lt (by norm_num)⟩
  have hkr_le : F.krW Sw ≤ (Sw / (1 - Srw - Srn)) ^ 2 := by
    rw [hoteitFluid_krW_apply, effSatW_apply]
    exact pow_le_pow_left₀ (le_max_left (0 : ℝ) _)
      (max_le (div_nonneg hSw_pos.le hΔ.le) (div_le_div_of_nonneg_right (by linarith) hΔ.le)) 2
  have hfw_le : F.fracFlow .wetting Sw ≤ (20 / (1 - Srw - Srn) ^ 2) * Sw ^ 2 := by
    rw [TwoPhaseFluid.fracFlow_apply, TwoPhaseFluid.phaseMob_wetting, hoteitFluid_viscW, div_one]
    calc F.krW Sw / F.totalMob Sw
        ≤ F.krW Sw / F.mobMin :=
          div_le_div_of_nonneg_left (F.krW_nonneg Sw) F.mobMin_pos (F.mobMin_le_totalMob Sw)
      _ ≤ (Sw / (1 - Srw - Srn)) ^ 2 / ((1 : ℝ) / 20) := by
          rw [hoteitFluid_mobMin]; exact div_le_div_of_nonneg_right hkr_le (by norm_num)
      _ = (20 / (1 - Srw - Srn) ^ 2) * Sw ^ 2 := by field_simp [hΔ.ne']
  have hspec := hlow Sw hSw_mem
  rw [TwoPhaseFluid.peacemanSink_apply, mul_neg, mul_one, abs_neg,
    abs_of_nonneg (F.fracFlow_nonneg .wetting Sw)] at hspec
  have h1 : (20 / (1 - Srw - Srn) ^ 2) * Sw ≤ l₁ / 2 := by
    calc (20 / (1 - Srw - Srn) ^ 2) * Sw
        ≤ (20 / (1 - Srw - Srn) ^ 2) * (l₁ * (1 - Srw - Srn) ^ 2 / 40) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = l₁ / 2 := by field_simp [hΔ.ne']; ring
  have hquad : (20 / (1 - Srw - Srn) ^ 2) * Sw ^ 2 ≤ (l₁ / 2) * Sw := by
    calc (20 / (1 - Srw - Srn) ^ 2) * Sw ^ 2
        = ((20 / (1 - Srw - Srn) ^ 2) * Sw) * Sw := by ring
      _ ≤ (l₁ / 2) * Sw := mul_le_mul_of_nonneg_right h1 hSw_pos.le
  linarith [le_of_mul_le_mul_right (hspec.trans (hfw_le.trans hquad)) hSw_pos]

/-- Specialization of `not_lemma42_lower_bound_quadratic_corey` to the benchmark fluid
`sec5HoteitFluid`. -/
theorem not_lemma42_lower_bound_sec5HoteitFluid :
    ¬ ∃ l₁ > 0, ∀ Sw ∈ Set.Ioo (0 : ℝ) 1,
      l₁ * Sw ≤ |sec5HoteitFluid.peacemanSink .wetting (-1) Sw| :=
  not_lemma42_lower_bound_quadratic_corey _ _ _ _ _

/-- Logarithmic Hoteit–Firoozabadi capillary pressure law
$p_c(S_w) = -(B_c / \sqrt{K}) \log \bar S_w$. -/
noncomputable def hoteitCapillaryPressure (Bc K Srw Srn Sw : ℝ) : ℝ :=
  -(Bc / Real.sqrt K) * Real.log (effSatW Srw Srn Sw)

theorem hoteitCapillaryPressure_def :
    hoteitCapillaryPressure =
      fun Bc K Srw Srn Sw ↦ -(Bc / Real.sqrt K) * Real.log (effSatW Srw Srn Sw) := by rfl

@[simp] theorem hoteitCapillaryPressure_apply (Bc K Srw Srn Sw : ℝ) :
    hoteitCapillaryPressure Bc K Srw Srn Sw =
      -(Bc / Real.sqrt K) * Real.log (effSatW Srw Srn Sw) := by rfl

theorem hoteitCapillaryPressure_zero_bc (K Srw Srn Sw : ℝ) :
    hoteitCapillaryPressure 0 K Srw Srn Sw = 0 := by simp

/-- On the mobile interval $(S_{rw}, 1 - S_{rn}]$ with $B_c \ge 0$ and $K > 0$, the
Hoteit–Firoozabadi capillary pressure is nonnegative. -/
theorem hoteitCapillaryPressure_nonneg {Bc K Srw Srn Sw : ℝ}
    (hBc : 0 ≤ Bc) (hK : 0 < K) (hsum : Srw + Srn < 1)
    (hSw : Sw ∈ Set.Ioc Srw (1 - Srn)) :
    0 ≤ hoteitCapillaryPressure Bc K Srw Srn Sw := by
  have hΔ : 0 < 1 - Srw - Srn := by linarith
  have heff_pos : 0 < effSatW Srw Srn Sw := div_pos (sub_pos.mpr hSw.1) hΔ
  have heff_le : effSatW Srw Srn Sw ≤ 1 := by
    rw [effSatW_apply, div_le_one hΔ]; linarith [hSw.2]
  have hlog : Real.log (effSatW Srw Srn Sw) ≤ 0 := Real.log_nonpos heff_pos.le heff_le
  have hcoef : 0 ≤ Bc / Real.sqrt K := div_nonneg hBc (Real.sqrt_pos.mpr hK).le
  rw [hoteitCapillaryPressure_apply]
  nlinarith

end Papers.arxiv_2607_15063
