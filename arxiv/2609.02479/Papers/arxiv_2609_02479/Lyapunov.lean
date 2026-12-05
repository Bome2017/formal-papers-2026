module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Tang, Jun Dong, "Accelerated
   Convergence of a Second-Order Dynamical System and its Application to Splitting Algorithms
   for Comonotone Inclusions", arXiv:2609.02479, https://arxiv.org/abs/2609.02479. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_02479.WellPosedness
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Generalized Lyapunov Energy Estimates and Asymptotic Operator Magnitudes

This module formalizes under standard Lean axioms the generalized Lyapunov energy functional,
its dissipation inequality and integral/uniform trajectory bounds, and the asymptotic operator and
velocity magnitude estimates for `arXiv:2609.02479` on arbitrary complete real Hilbert spaces `H`
(without finite-dimensionality or separability assumptions):

- Generalized velocity $v(t) = \dot{x}(t) + \beta(t) T_{\lambda(t), \gamma(t)}(x(t))$, auxiliary
  scalar weights $\mathcal{H}(t)$, $\mathcal{Q}_1(t)$, $\mathcal{Q}_2(t)$, $\mathcal{W}_v(t)$,
  $\mathcal{W}_T(t)$, and generalized Lyapunov energy functional $\mathcal{E}(t)$.
- Regularity and parameter conditions `(C1)`–`(C7)` on the Lyapunov weights $a, m, c$ and
  splitting/damping parameters, together with continuity promotion and logarithmic integral
  divergence consequences of `(C6)`.
- Almost-everywhere Lyapunov derivative identity and dissipation inequality along strong global
  solutions, monotonicity of $\mathcal{E}(t)$, uniform trajectory and composite-state boundedness,
  and global integrability of $\mathcal{W}_T(t)\|T_{\lambda(t), \gamma(t)}(x(t))\|^2$ and
  $\mathcal{W}_v(t)\|v(t)\|^2$ on $[t_0, +\infty)$.
- Pointwise and asymptotic $\mathcal{O}(1 / \lambda(t))$ residual bounds, $\mathcal{O}(1 / m(t))$
  velocity bounds, and $\mathcal{O}(\dot{m}(t) / (m(t)\lambda(t)))$ time-derivative bounds for
  $T_{\lambda(t), \gamma(t)}(x(t))$.

## Main declarations

- `Papers.«arxiv-2609.02479».shdsVelocityV`, `Papers.«arxiv-2609.02479».lyapunovEnergy`
- `Papers.«arxiv-2609.02479».shdsAuxH`, `Papers.«arxiv-2609.02479».shdsAuxQ1`,
  `Papers.«arxiv-2609.02479».shdsAuxQ2`, `Papers.«arxiv-2609.02479».shdsWeightV`,
  `Papers.«arxiv-2609.02479».shdsWeightT`
- `Papers.«arxiv-2609.02479».LyapunovFuncReg`, `Papers.«arxiv-2609.02479».ConditionC1`,
  `Papers.«arxiv-2609.02479».ConditionC2`, `Papers.«arxiv-2609.02479».ConditionC3`,
  `Papers.«arxiv-2609.02479».ConditionC4`, `Papers.«arxiv-2609.02479».ConditionC5`,
  `Papers.«arxiv-2609.02479».ConditionC6`, `Papers.«arxiv-2609.02479».ConditionC7`
- `Papers.«arxiv-2609.02479».ae_deriv_lyapunovEnergy_eq`,
  `Papers.«arxiv-2609.02479».ae_deriv_lyapunovEnergy_le`,
  `Papers.«arxiv-2609.02479».antitoneOn_lyapunovEnergy`,
  `Papers.«arxiv-2609.02479».exists_tendsto_lyapunovEnergy_atTop`,
  `Papers.«arxiv-2609.02479».lyapunovEnergy_bounds_and_integrable`
- `Papers.«arxiv-2609.02479».exists_norm_splittingOp_le_div_lam`,
  `Papers.«arxiv-2609.02479».isBigO_splittingOp_inv_lam`,
  `Papers.«arxiv-2609.02479».exists_norm_m_smul_shdsVelocityV_le`,
  `Papers.«arxiv-2609.02479».exists_norm_derivWithin_x_le_div_m`,
  `Papers.«arxiv-2609.02479».isBigO_deriv_x_inv_m`,
  `Papers.«arxiv-2609.02479».ae_norm_deriv_lam_smul_splittingOp_bigO`,
  `Papers.«arxiv-2609.02479».ae_norm_deriv_splittingOp_le`,
  `Papers.«arxiv-2609.02479».isBigO_ae_deriv_splittingOp`,
  `Papers.«arxiv-2609.02479».isBigO_ae_deriv_lam_smul_splittingOp`

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.02479`):
- Equation (18) (`\label{eq:energy_functional_01}`, lines 667–675): `shdsVelocityV`,
  `shdsAuxH`, `shdsAuxQ1`, `shdsAuxQ2`, `shdsWeightV`, `shdsWeightT`, `lyapunovEnergy`,
  `LyapunovFuncReg`.
- Theorem 4.1 (`\label{thm:m_weight_bounds}`, lines 676–721): `ConditionC1`, `ConditionC2`,
  `ConditionC3`, `ConditionC4`, `ae_deriv_lyapunovEnergy_eq`, `ae_deriv_lyapunovEnergy_le`,
  `antitoneOn_lyapunovEnergy`, `lyapunovEnergy_bounds_and_integrable`.
- Theorem 4.2(1)–(2) (`\label{thm:pointwise_magnitudes_layered}`(i)–(iii), lines 726–741 &
  755–786): `ConditionC5`, `ConditionC6`, `ConditionC7`, `isBigO_splittingOp_inv_lam`,
  `isBigO_deriv_x_inv_m`, `ae_norm_deriv_lam_smul_splittingOp_bigO`,
  `isBigO_ae_deriv_splittingOp`.

-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped Asymptotics ContDiff ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2609_02479

/-! ### 1. Generalized velocity, auxiliary scalar weights, and Lyapunov energy -/

section EnergyAndWeights

private lemma ae_gt_of_restrict_Ici (t₀ : ℝ) : ∀ᵐ t ∂volume.restrict (Ici t₀), t₀ < t := by
  have hne : ∀ᵐ t : ℝ, t ≠ t₀ := by simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Ici] with t ht_ne ht_ge
  exact lt_of_le_of_ne ht_ge (Ne.symm ht_ne)

/-- Auxiliary scalar weight $\mathcal{H}(t) = b(t) - \dot{\beta}(t) - \alpha(t)\beta(t)$. -/
noncomputable def shdsAuxH (α β b : ℝ → ℝ) (t : ℝ) : ℝ :=
  b t - deriv β t - α t * β t

/-- Definitional unfolding of `shdsAuxH`. -/
theorem shdsAuxH_def (α β b : ℝ → ℝ) :
    shdsAuxH α β b = fun t ↦ b t - deriv β t - α t * β t := rfl

/-- Pointwise evaluation formula for `shdsAuxH`. -/
@[simp, grind =] theorem shdsAuxH_apply (α β b : ℝ → ℝ) (t : ℝ) :
    shdsAuxH α β b t = b t - deriv β t - α t * β t := rfl

/-- Auxiliary scalar weight
$\mathcal{Q}_1(t) = a(t)\bigl(a(t)\beta(t) + m(t)\mathcal{H}(t)\bigr) + c(t)\beta(t)$. -/
noncomputable def shdsAuxQ1 (α β b a m c : ℝ → ℝ) (t : ℝ) : ℝ :=
  a t * (a t * β t + m t * shdsAuxH α β b t) + c t * β t

/-- Definitional unfolding of `shdsAuxQ1`. -/
theorem shdsAuxQ1_def (α β b a m c : ℝ → ℝ) :
    shdsAuxQ1 α β b a m c = fun t ↦ a t * (a t * β t + m t * shdsAuxH α β b t) + c t * β t := rfl

/-- Pointwise evaluation formula for `shdsAuxQ1`. -/
@[simp, grind =] theorem shdsAuxQ1_apply (α β b a m c : ℝ → ℝ) (t : ℝ) :
    shdsAuxQ1 α β b a m c t = a t * (a t * β t + m t * shdsAuxH α β b t) + c t * β t := rfl

/-- Auxiliary scalar weight
$\mathcal{Q}_2(t) = m(t)\bigl(a(t)\beta(t) + m(t)\mathcal{H}(t)\bigr)$. -/
noncomputable def shdsAuxQ2 (α β b a m : ℝ → ℝ) (t : ℝ) : ℝ :=
  m t * (a t * β t + m t * shdsAuxH α β b t)

/-- Definitional unfolding of `shdsAuxQ2`. -/
theorem shdsAuxQ2_def (α β b a m : ℝ → ℝ) :
    shdsAuxQ2 α β b a m = fun t ↦ m t * (a t * β t + m t * shdsAuxH α β b t) := rfl

/-- Pointwise evaluation formula for `shdsAuxQ2`. -/
@[simp, grind =] theorem shdsAuxQ2_apply (α β b a m : ℝ → ℝ) (t : ℝ) :
    shdsAuxQ2 α β b a m t = m t * (a t * β t + m t * shdsAuxH α β b t) := rfl

/-- Dissipation weight $\mathcal{W}_v(t) = -m(t)\bigl(a(t) + \dot{m}(t) - m(t)\alpha(t)\bigr)$
on $\|v(t)\|^2$. -/
noncomputable def shdsWeightV (α a m : ℝ → ℝ) (t : ℝ) : ℝ :=
  -m t * (a t + deriv m t - m t * α t)

/-- Definitional unfolding of `shdsWeightV`. -/
theorem shdsWeightV_def (α a m : ℝ → ℝ) :
    shdsWeightV α a m = fun t ↦ -m t * (a t + deriv m t - m t * α t) := rfl

/-- Pointwise evaluation formula for `shdsWeightV`. -/
@[simp, grind =] theorem shdsWeightV_apply (α a m : ℝ → ℝ) (t : ℝ) :
    shdsWeightV α a m t = -m t * (a t + deriv m t - m t * α t) := rfl

/-- Dissipation weight
$\mathcal{W}_T(t) = \mathcal{Q}_1(t)\Lambda(t) - \frac{\mathcal{Q}_2(t)^2}{2\mathcal{W}_v(t)}$
on $\|T_{\lambda(t), \gamma(t)}(x(t))\|^2$. -/
noncomputable def shdsWeightT (ρ ν : ℝ) (lam γ α β b a m c : ℝ → ℝ) (t : ℝ) : ℝ :=
  shdsAuxQ1 α β b a m c t * cocoercivityConst ρ ν (lam t) (γ t) -
    shdsAuxQ2 α β b a m t ^ 2 / (2 * shdsWeightV α a m t)

/-- Definitional unfolding of `shdsWeightT`. -/
theorem shdsWeightT_def (ρ ν : ℝ) (lam γ α β b a m c : ℝ → ℝ) :
    shdsWeightT ρ ν lam γ α β b a m c = fun t ↦
      shdsAuxQ1 α β b a m c t * cocoercivityConst ρ ν (lam t) (γ t) -
        shdsAuxQ2 α β b a m t ^ 2 / (2 * shdsWeightV α a m t) := rfl

/-- Pointwise evaluation formula for `shdsWeightT`. -/
@[simp, grind =] theorem shdsWeightT_apply (ρ ν : ℝ) (lam γ α β b a m c : ℝ → ℝ) (t : ℝ) :
    shdsWeightT ρ ν lam γ α β b a m c t =
      shdsAuxQ1 α β b a m c t * cocoercivityConst ρ ν (lam t) (γ t) -
        shdsAuxQ2 α β b a m t ^ 2 / (2 * shdsWeightV α a m t) := rfl

section InnerProductDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Generalized velocity $v(t) = \dot{x}(t) + \beta(t) T_{\lambda(t), \gamma(t)}(x(t))$ on
$[t_0, +\infty)$, using the right-hand derivative `derivWithin x (Ici t₀) t` at the initial
endpoint $t_0$. -/
noncomputable def shdsVelocityV (t₀ : ℝ) (A : H → Set H) (B : H → H) (lam γ β : ℝ → ℝ)
    (x : ℝ → H) (t : ℝ) : H :=
  derivWithin x (Ici t₀) t + β t • splittingOp A B (lam t) (γ t) (x t)

/-- Definitional unfolding of `shdsVelocityV`. -/
theorem shdsVelocityV_def (t₀ : ℝ) (A : H → Set H) (B : H → H) (lam γ β : ℝ → ℝ) (x : ℝ → H) :
    shdsVelocityV t₀ A B lam γ β x =
      fun t ↦ derivWithin x (Ici t₀) t + β t • splittingOp A B (lam t) (γ t) (x t) := rfl

/-- Pointwise evaluation formula for `shdsVelocityV`. -/
@[simp, grind =] theorem shdsVelocityV_apply (t₀ : ℝ) (A : H → Set H) (B : H → H)
    (lam γ β : ℝ → ℝ) (x : ℝ → H) (t : ℝ) :
    shdsVelocityV t₀ A B lam γ β x t =
      derivWithin x (Ici t₀) t + β t • splittingOp A B (lam t) (γ t) (x t) := rfl

/-- On $(t_0, +\infty)$, `shdsVelocityV` coincides with
`deriv x t + β t • splittingOp A B (lam t) (γ t) (x t)`. -/
theorem shdsVelocityV_eq_of_gt {t₀ : ℝ} {A : H → Set H} {B : H → H} {lam γ β : ℝ → ℝ}
    {x : ℝ → H} {t : ℝ} (ht : t₀ < t) :
    shdsVelocityV t₀ A B lam γ β x t =
      deriv x t + β t • splittingOp A B (lam t) (γ t) (x t) := by
  rw [shdsVelocityV_apply, derivWithin_of_mem_nhds (Ici_mem_nhds ht)]

/-- Generalized Lyapunov energy functional
$\mathcal{E}(t) = \frac{1}{2}\|a(t)(x(t) - \bar{x}) + m(t)v(t)\|^2 +
\frac{c(t)}{2}\|x(t) - \bar{x}\|^2$. -/
noncomputable def lyapunovEnergy (t₀ : ℝ) (A : H → Set H) (B : H → H)
    (lam γ β a m c : ℝ → ℝ) (xBar : H) (x : ℝ → H) (t : ℝ) : ℝ :=
  (1 / 2) * ‖a t • (x t - xBar) + m t • shdsVelocityV t₀ A B lam γ β x t‖ ^ 2 +
    (c t / 2) * ‖x t - xBar‖ ^ 2

/-- Definitional unfolding of `lyapunovEnergy`. -/
theorem lyapunovEnergy_def (t₀ : ℝ) (A : H → Set H) (B : H → H) (lam γ β a m c : ℝ → ℝ)
    (xBar : H) (x : ℝ → H) :
    lyapunovEnergy t₀ A B lam γ β a m c xBar x = fun t ↦
      (1 / 2) * ‖a t • (x t - xBar) + m t • shdsVelocityV t₀ A B lam γ β x t‖ ^ 2 +
        (c t / 2) * ‖x t - xBar‖ ^ 2 := rfl

/-- Pointwise evaluation formula for `lyapunovEnergy`. -/
@[simp, grind =] theorem lyapunovEnergy_apply (t₀ : ℝ) (A : H → Set H) (B : H → H)
    (lam γ β a m c : ℝ → ℝ) (xBar : H) (x : ℝ → H) (t : ℝ) :
    lyapunovEnergy t₀ A B lam γ β a m c xBar x t =
      (1 / 2) * ‖a t • (x t - xBar) + m t • shdsVelocityV t₀ A B lam γ β x t‖ ^ 2 +
        (c t / 2) * ‖x t - xBar‖ ^ 2 := rfl

/-- Nonnegativity of `lyapunovEnergy` whenever $c(t) \ge 0$. -/
theorem lyapunovEnergy_nonneg {t₀ : ℝ} {A : H → Set H} {B : H → H} {lam γ β a m c : ℝ → ℝ}
    {xBar : H} {x : ℝ → H} {t : ℝ} (hc : 0 ≤ c t) :
    0 ≤ lyapunovEnergy t₀ A B lam γ β a m c xBar x t := by
  rw [lyapunovEnergy_apply]
  positivity

/-- Expanded inner-product representation of `lyapunovEnergy`:
$\mathcal{E}(t) = \frac{a(t)^2 + c(t)}{2}\|x(t) - \bar{x}\|^2 +
a(t)\langle x(t) - \bar{x}, m(t)v(t)\rangle + \frac{1}{2}\|m(t)v(t)\|^2$. -/
theorem lyapunovEnergy_eq_expanded (t₀ : ℝ) (A : H → Set H) (B : H → H)
    (lam γ β a m c : ℝ → ℝ) (xBar : H) (x : ℝ → H) (t : ℝ) :
    lyapunovEnergy t₀ A B lam γ β a m c xBar x t =
      ((a t ^ 2 + c t) / 2) * ‖x t - xBar‖ ^ 2 +
        a t * ⟪x t - xBar, m t • shdsVelocityV t₀ A B lam γ β x t⟫_ℝ +
        (1 / 2) * ‖m t • shdsVelocityV t₀ A B lam γ β x t‖ ^ 2 := by
  rw [lyapunovEnergy_apply, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left]
  ring

end InnerProductDefs

section CompleteHilbertVelocity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Local absolute continuity of `shdsVelocityV` along a strong global solution. -/
theorem IsStrongGlobalSol.isLocallyACOnIci_shdsVelocityV {ρ ν t₀ γMin γMax : ℝ}
    {A : H → Set H} {B : H → H} {lam γ α β b : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (h : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x)
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b) :
    IsLocallyACOnIci t₀ (shdsVelocityV t₀ A B lam γ β x) :=
  h.2.1.add (hH3.2.2.2.smul (isLocallyACOnIci_splittingOp hH1 hH2 h.1))

/-- Almost-everywhere time derivative of `shdsVelocityV` along a strong global solution:
$\dot{v}(t) = -\alpha(t)v(t) - \mathcal{H}(t) T_{\lambda(t), \gamma(t)}(x(t))$. -/
theorem IsStrongGlobalSol.ae_hasDerivAt_shdsVelocityV {ρ ν t₀ γMin γMax : ℝ}
    {A : H → Set H} {B : H → H} {lam γ α β b : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (h : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x)
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b) :
    ∀ᵐ t ∂volume.restrict (Ici t₀),
      HasDerivAt (shdsVelocityV t₀ A B lam γ β x)
        (-α t • shdsVelocityV t₀ A B lam γ β x t -
          shdsAuxH α β b t • splittingOp A B (lam t) (γ t) (x t)) t := by
  let Tx : ℝ → H := fun s ↦ splittingOp A B (lam s) (γ s) (x s)
  have hTx_ac : IsLocallyACOnIci t₀ Tx := isLocallyACOnIci_splittingOp hH1 hH2 h.1
  filter_upwards [h.2.1.ae_hasDerivAt, hH3.2.2.2.ae_hasDerivAt_smul hTx_ac, h.2.2.1] with
    t hdx hd_prod hode
  have hd_sum : HasDerivAt (shdsVelocityV t₀ A B lam γ β x)
      (deriv (derivWithin x (Ici t₀)) t + (deriv β t • Tx t + β t • deriv Tx t)) t :=
    hdx.add hd_prod
  refine hd_sum.congr_deriv ?_
  have hode_eq : deriv (derivWithin x (Ici t₀)) t =
      -(α t • derivWithin x (Ici t₀) t + β t • deriv Tx t + b t • Tx t) :=
    eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hode)
  rw [hode_eq, shdsVelocityV_apply, shdsAuxH_apply]
  dsimp only [Tx]
  module

/-- Almost-everywhere `deriv` formula for `shdsVelocityV` along a strong global solution. -/
theorem IsStrongGlobalSol.ae_deriv_shdsVelocityV {ρ ν t₀ γMin γMax : ℝ}
    {A : H → Set H} {B : H → H} {lam γ α β b : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (h : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x)
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b) :
    ∀ᵐ t ∂volume.restrict (Ici t₀),
      deriv (shdsVelocityV t₀ A B lam γ β x) t =
        -α t • shdsVelocityV t₀ A B lam γ β x t -
          shdsAuxH α β b t • splittingOp A B (lam t) (γ t) (x t) := by
  filter_upwards [h.ae_hasDerivAt_shdsVelocityV hH1 hH2 hH3] with t ht using ht.deriv

end CompleteHilbertVelocity

end EnergyAndWeights

/-! ### 2. Regularity and parameter conditions `(C1)`–`(C7)` -/

section ParameterConditions

/-- Regularity and positivity hypothesis on the Lyapunov scaling functions $a, m, c$:
each is $C^1$ and strictly positive on $[t_0, +\infty)$. -/
def LyapunovFuncReg (t₀ : ℝ) (a m c : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 a (Ici t₀) ∧ ContDiffOn ℝ 1 m (Ici t₀) ∧ ContDiffOn ℝ 1 c (Ici t₀) ∧
    ∀ t ∈ Ici t₀, 0 < a t ∧ 0 < m t ∧ 0 < c t

/-- Definitional unfolding of `LyapunovFuncReg`. -/
theorem lyapunovFuncReg_def (t₀ : ℝ) (a m c : ℝ → ℝ) :
    LyapunovFuncReg t₀ a m c =
      (ContDiffOn ℝ 1 a (Ici t₀) ∧ ContDiffOn ℝ 1 m (Ici t₀) ∧ ContDiffOn ℝ 1 c (Ici t₀) ∧
        ∀ t ∈ Ici t₀, 0 < a t ∧ 0 < m t ∧ 0 < c t) := rfl

/-- Equivalence characterization of `LyapunovFuncReg`. -/
@[simp, grind =] theorem lyapunovFuncReg_iff {t₀ : ℝ} {a m c : ℝ → ℝ} :
    LyapunovFuncReg t₀ a m c ↔
      ContDiffOn ℝ 1 a (Ici t₀) ∧ ContDiffOn ℝ 1 m (Ici t₀) ∧ ContDiffOn ℝ 1 c (Ici t₀) ∧
        ∀ t ∈ Ici t₀, 0 < a t ∧ 0 < m t ∧ 0 < c t := Iff.rfl

/-- $C^1$ regularity of $a$ on $[t_0, +\infty)$. -/
theorem LyapunovFuncReg.contDiffOn_a {t₀ : ℝ} {a m c : ℝ → ℝ} (h : LyapunovFuncReg t₀ a m c) :
    ContDiffOn ℝ 1 a (Ici t₀) := h.1

/-- $C^1$ regularity of $m$ on $[t_0, +\infty)$. -/
theorem LyapunovFuncReg.contDiffOn_m {t₀ : ℝ} {a m c : ℝ → ℝ} (h : LyapunovFuncReg t₀ a m c) :
    ContDiffOn ℝ 1 m (Ici t₀) := h.2.1

/-- $C^1$ regularity of $c$ on $[t_0, +\infty)$. -/
theorem LyapunovFuncReg.contDiffOn_c {t₀ : ℝ} {a m c : ℝ → ℝ} (h : LyapunovFuncReg t₀ a m c) :
    ContDiffOn ℝ 1 c (Ici t₀) := h.2.2.1

/-- Pointwise positivity $a(t) > 0$ on $[t_0, +\infty)$. -/
theorem LyapunovFuncReg.a_pos {t₀ : ℝ} {a m c : ℝ → ℝ} (h : LyapunovFuncReg t₀ a m c)
    {t : ℝ} (ht : t ∈ Ici t₀) : 0 < a t := (h.2.2.2 t ht).1

/-- Pointwise positivity $m(t) > 0$ on $[t_0, +\infty)$. -/
theorem LyapunovFuncReg.m_pos {t₀ : ℝ} {a m c : ℝ → ℝ} (h : LyapunovFuncReg t₀ a m c)
    {t : ℝ} (ht : t ∈ Ici t₀) : 0 < m t := (h.2.2.2 t ht).2.1

/-- Pointwise positivity $c(t) > 0$ on $[t_0, +\infty)$. -/
theorem LyapunovFuncReg.c_pos {t₀ : ℝ} {a m c : ℝ → ℝ} (h : LyapunovFuncReg t₀ a m c)
    {t : ℝ} (ht : t ∈ Ici t₀) : 0 < c t := (h.2.2.2 t ht).2.2

/-- Local absolute continuity of $a$ on $[t_0, +\infty)$. -/
theorem LyapunovFuncReg.isLocallyACOnIci_a {t₀ : ℝ} {a m c : ℝ → ℝ}
    (h : LyapunovFuncReg t₀ a m c) : IsLocallyACOnIci t₀ a :=
  isLocallyACOnIci_of_contDiffOn h.contDiffOn_a

/-- Local absolute continuity of $m$ on $[t_0, +\infty)$. -/
theorem LyapunovFuncReg.isLocallyACOnIci_m {t₀ : ℝ} {a m c : ℝ → ℝ}
    (h : LyapunovFuncReg t₀ a m c) : IsLocallyACOnIci t₀ m :=
  isLocallyACOnIci_of_contDiffOn h.contDiffOn_m

/-- Local absolute continuity of $c$ on $[t_0, +\infty)$. -/
theorem LyapunovFuncReg.isLocallyACOnIci_c {t₀ : ℝ} {a m c : ℝ → ℝ}
    (h : LyapunovFuncReg t₀ a m c) : IsLocallyACOnIci t₀ c :=
  isLocallyACOnIci_of_contDiffOn h.contDiffOn_c

/-- Local absolute continuity of `lyapunovEnergy` along a strong global solution. -/
theorem IsStrongGlobalSol.isLocallyACOnIci_lyapunovEnergy {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ρ ν t₀ γMin γMax : ℝ}
    {A : H → Set H} {B : H → H} {lam γ α β b a m c : ℝ → ℝ} {x₀ u₀ xBar : H} {x : ℝ → H}
    (h : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x)
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b)
    (hReg : LyapunovFuncReg t₀ a m c) :
    IsLocallyACOnIci t₀ (lyapunovEnergy t₀ A B lam γ β a m c xBar x) := by
  have hx_sub : IsLocallyACOnIci t₀ (fun t ↦ x t - xBar) :=
    h.1.sub (isLocallyACOnIci_of_contDiffOn contDiffOn_const)
  have hw : IsLocallyACOnIci t₀
      (fun t ↦ a t • (x t - xBar) + m t • shdsVelocityV t₀ A B lam γ β x t) :=
    (hReg.isLocallyACOnIci_a.smul hx_sub).add
      (hReg.isLocallyACOnIci_m.smul (h.isLocallyACOnIci_shdsVelocityV hH1 hH2 hH3))
  have h1 : IsLocallyACOnIci t₀
      (fun t ↦ (1 / 2 : ℝ) • ⟪a t • (x t - xBar) + m t • shdsVelocityV t₀ A B lam γ β x t,
        a t • (x t - xBar) + m t • shdsVelocityV t₀ A B lam γ β x t⟫_ℝ) :=
    (hw.inner hw).const_smul (1 / 2 : ℝ)
  have h2 : IsLocallyACOnIci t₀
      (fun t ↦ ((1 / 2 : ℝ) • c t) • ⟪x t - xBar, x t - xBar⟫_ℝ) :=
    (hReg.isLocallyACOnIci_c.const_smul (1 / 2 : ℝ)).smul (hx_sub.inner hx_sub)
  intro T hT
  refine ((h1.add h2) T hT).congr fun s _ ↦ ?_
  simp only [lyapunovEnergy_apply, real_inner_self_eq_norm_sq, smul_eq_mul]
  ring

/-- Parameter condition `(C1)`:
$m(t)\dot{a}(t) + a(t)\bigl(a(t) + \dot{m}(t) - m(t)\alpha(t)\bigr) + c(t) = 0$ almost everywhere
on $[t_0, +\infty)$. -/
def ConditionC1 (t₀ : ℝ) (α a m c : ℝ → ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ici t₀),
    m t * deriv a t + a t * (a t + deriv m t - m t * α t) + c t = 0

/-- Definitional unfolding of `ConditionC1`. -/
theorem conditionC1_def (t₀ : ℝ) (α a m c : ℝ → ℝ) :
    ConditionC1 t₀ α a m c = (∀ᵐ t ∂volume.restrict (Ici t₀),
      m t * deriv a t + a t * (a t + deriv m t - m t * α t) + c t = 0) := rfl

/-- Equivalence characterization of `ConditionC1`. -/
@[simp, grind =] theorem conditionC1_iff {t₀ : ℝ} {α a m c : ℝ → ℝ} :
    ConditionC1 t₀ α a m c ↔ ∀ᵐ t ∂volume.restrict (Ici t₀),
      m t * deriv a t + a t * (a t + deriv m t - m t * α t) + c t = 0 := Iff.rfl

/-- Sufficient pointwise criterion on $(t_0, +\infty)$ for `ConditionC1`. -/
theorem conditionC1_of_forall {t₀ : ℝ} {α a m c : ℝ → ℝ}
    (h : ∀ t > t₀, m t * deriv a t + a t * (a t + deriv m t - m t * α t) + c t = 0) :
    ConditionC1 t₀ α a m c := by
  filter_upwards [ae_gt_of_restrict_Ici t₀] with t ht using h t ht

/-- Parameter condition `(C2)`: $\mathcal{W}_v(t) > 0$ and $\mathcal{W}_T(t) > 0$ almost everywhere
on $[t_0, +\infty)$. -/
def ConditionC2 (ρ ν t₀ : ℝ) (lam γ α β b a m c : ℝ → ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ici t₀),
    0 < shdsWeightV α a m t ∧ 0 < shdsWeightT ρ ν lam γ α β b a m c t

/-- Definitional unfolding of `ConditionC2`. -/
theorem conditionC2_def (ρ ν t₀ : ℝ) (lam γ α β b a m c : ℝ → ℝ) :
    ConditionC2 ρ ν t₀ lam γ α β b a m c = (∀ᵐ t ∂volume.restrict (Ici t₀),
      0 < shdsWeightV α a m t ∧ 0 < shdsWeightT ρ ν lam γ α β b a m c t) := rfl

/-- Equivalence characterization of `ConditionC2`. -/
@[simp, grind =] theorem conditionC2_iff {ρ ν t₀ : ℝ} {lam γ α β b a m c : ℝ → ℝ} :
    ConditionC2 ρ ν t₀ lam γ α β b a m c ↔ ∀ᵐ t ∂volume.restrict (Ici t₀),
      0 < shdsWeightV α a m t ∧ 0 < shdsWeightT ρ ν lam γ α β b a m c t := Iff.rfl

/-- Sufficient pointwise criterion on $(t_0, +\infty)$ for `ConditionC2`. -/
theorem conditionC2_of_forall {ρ ν t₀ : ℝ} {lam γ α β b a m c : ℝ → ℝ}
    (h : ∀ t > t₀, 0 < shdsWeightV α a m t ∧ 0 < shdsWeightT ρ ν lam γ α β b a m c t) :
    ConditionC2 ρ ν t₀ lam γ α β b a m c := by
  filter_upwards [ae_gt_of_restrict_Ici t₀] with t ht using h t ht

/-- Parameter condition `(C3)`: $a(t)\dot{a}(t) + \frac{1}{2}\dot{c}(t) \le 0$ almost everywhere on
$[t_0, +\infty)$. -/
def ConditionC3 (t₀ : ℝ) (a c : ℝ → ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ici t₀), a t * deriv a t + (1 / 2) * deriv c t ≤ 0

/-- Definitional unfolding of `ConditionC3`. -/
theorem conditionC3_def (t₀ : ℝ) (a c : ℝ → ℝ) :
    ConditionC3 t₀ a c =
      (∀ᵐ t ∂volume.restrict (Ici t₀), a t * deriv a t + (1 / 2) * deriv c t ≤ 0) := rfl

/-- Equivalence characterization of `ConditionC3`. -/
@[simp, grind =] theorem conditionC3_iff {t₀ : ℝ} {a c : ℝ → ℝ} :
    ConditionC3 t₀ a c ↔
      ∀ᵐ t ∂volume.restrict (Ici t₀), a t * deriv a t + (1 / 2) * deriv c t ≤ 0 := Iff.rfl

/-- Sufficient pointwise criterion on $(t_0, +\infty)$ for `ConditionC3`. -/
theorem conditionC3_of_forall {t₀ : ℝ} {a c : ℝ → ℝ}
    (h : ∀ t > t₀, a t * deriv a t + (1 / 2) * deriv c t ≤ 0) :
    ConditionC3 t₀ a c := by
  filter_upwards [ae_gt_of_restrict_Ici t₀] with t ht using h t ht

/-- Parameter condition `(C4)`: uniform positive lower bound $\inf_{t \ge t_0} c(t) > 0$. -/
def ConditionC4 (t₀ : ℝ) (c : ℝ → ℝ) : Prop :=
  ∃ cLow : ℝ, 0 < cLow ∧ ∀ t ∈ Ici t₀, cLow ≤ c t

/-- Definitional unfolding of `ConditionC4`. -/
theorem conditionC4_def (t₀ : ℝ) (c : ℝ → ℝ) :
    ConditionC4 t₀ c = (∃ cLow : ℝ, 0 < cLow ∧ ∀ t ∈ Ici t₀, cLow ≤ c t) := rfl

/-- Equivalence characterization of `ConditionC4`. -/
@[simp, grind =] theorem conditionC4_iff {t₀ : ℝ} {c : ℝ → ℝ} :
    ConditionC4 t₀ c ↔ ∃ cLow : ℝ, 0 < cLow ∧ ∀ t ∈ Ici t₀, cLow ≤ c t := Iff.rfl

/-- Equivalence between `ConditionC4` and `BddBelow (c '' Ici t₀) ∧ 0 < sInf (c '' Ici t₀)`. -/
theorem conditionC4_iff_sInf_pos {t₀ : ℝ} {c : ℝ → ℝ} :
    ConditionC4 t₀ c ↔ BddBelow (c '' Ici t₀) ∧ 0 < sInf (c '' Ici t₀) := by
  constructor
  · rintro ⟨cLow, hc_pos, hc_le⟩
    have hbdd : BddBelow (c '' Ici t₀) := ⟨cLow, fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ hc_le t ht⟩
    refine ⟨hbdd, lt_of_lt_of_le hc_pos ?_⟩
    exact le_csInf ⟨c t₀, t₀, le_rfl, rfl⟩ fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ hc_le t ht
  · rintro ⟨hbdd, hpos⟩
    exact ⟨sInf (c '' Ici t₀), hpos, fun t ht ↦ csInf_le hbdd ⟨t, ht, rfl⟩⟩

/-- Parameter condition `(C5)`: $\sup_{t \ge t_0} a(t) < +\infty$ and
$\sup_{t \ge t_0} \frac{m(t)\beta(t)}{\lambda(t)} < +\infty$. -/
def ConditionC5 (t₀ : ℝ) (lam β a m : ℝ → ℝ) : Prop :=
  (∃ aBar : ℝ, ∀ t ∈ Ici t₀, a t ≤ aBar) ∧ (∃ Mβ : ℝ, ∀ t ∈ Ici t₀, m t * β t / lam t ≤ Mβ)

/-- Definitional unfolding of `ConditionC5`. -/
theorem conditionC5_def (t₀ : ℝ) (lam β a m : ℝ → ℝ) :
    ConditionC5 t₀ lam β a m = ((∃ aBar : ℝ, ∀ t ∈ Ici t₀, a t ≤ aBar) ∧
      (∃ Mβ : ℝ, ∀ t ∈ Ici t₀, m t * β t / lam t ≤ Mβ)) := rfl

/-- Equivalence characterization of `ConditionC5`. -/
@[simp, grind =] theorem conditionC5_iff {t₀ : ℝ} {lam β a m : ℝ → ℝ} :
    ConditionC5 t₀ lam β a m ↔ (∃ aBar : ℝ, ∀ t ∈ Ici t₀, a t ≤ aBar) ∧
      (∃ Mβ : ℝ, ∀ t ∈ Ici t₀, m t * β t / lam t ≤ Mβ) := Iff.rfl

/-- Parameter condition `(C6)`: $0 < \underline{m}' \le \dot{m}(t) \le \bar{m}'$ and
$\dot{m}(t) \le m(t)$ almost everywhere on $[t_0, +\infty)$, together with
$\inf_{t \ge t_0} \gamma(t) > 0$. -/
def ConditionC6 (t₀ : ℝ) (γ m : ℝ → ℝ) : Prop :=
  (∃ m'Low m'High : ℝ, 0 < m'Low ∧ ∀ᵐ t ∂volume.restrict (Ici t₀),
    m'Low ≤ deriv m t ∧ deriv m t ≤ m'High ∧ deriv m t ≤ m t) ∧
    (∃ γLow : ℝ, 0 < γLow ∧ ∀ t ∈ Ici t₀, γLow ≤ γ t)

/-- Definitional unfolding of `ConditionC6`. -/
theorem conditionC6_def (t₀ : ℝ) (γ m : ℝ → ℝ) :
    ConditionC6 t₀ γ m = ((∃ m'Low m'High : ℝ, 0 < m'Low ∧ ∀ᵐ t ∂volume.restrict (Ici t₀),
      m'Low ≤ deriv m t ∧ deriv m t ≤ m'High ∧ deriv m t ≤ m t) ∧
      (∃ γLow : ℝ, 0 < γLow ∧ ∀ t ∈ Ici t₀, γLow ≤ γ t)) := rfl

/-- Equivalence characterization of `ConditionC6`. -/
@[simp, grind =] theorem conditionC6_iff {t₀ : ℝ} {γ m : ℝ → ℝ} :
    ConditionC6 t₀ γ m ↔ (∃ m'Low m'High : ℝ, 0 < m'Low ∧ ∀ᵐ t ∂volume.restrict (Ici t₀),
      m'Low ≤ deriv m t ∧ deriv m t ≤ m'High ∧ deriv m t ≤ m t) ∧
      (∃ γLow : ℝ, 0 < γLow ∧ ∀ t ∈ Ici t₀, γLow ≤ γ t) := Iff.rfl

/-- Sufficient pointwise criterion on $(t_0, +\infty)$ for `ConditionC6`. -/
theorem conditionC6_of_forall {t₀ : ℝ} {γ m : ℝ → ℝ} {m'Low m'High γLow : ℝ}
    (hm' : 0 < m'Low)
    (hm_bounds : ∀ t > t₀, m'Low ≤ deriv m t ∧ deriv m t ≤ m'High ∧ deriv m t ≤ m t)
    (hγ_pos : 0 < γLow) (hγ_le : ∀ t ∈ Ici t₀, γLow ≤ γ t) :
    ConditionC6 t₀ γ m := by
  refine ⟨⟨m'Low, m'High, hm', ?_⟩, ⟨γLow, hγ_pos, hγ_le⟩⟩
  filter_upwards [ae_gt_of_restrict_Ici t₀] with t ht using hm_bounds t ht

private lemma forall_gt_le_of_ae_le {t₀ : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi t₀)) (hg : ContinuousOn g (Ioi t₀))
    (hae : ∀ᵐ s ∂volume.restrict (Ici t₀), f s ≤ g s) :
    ∀ t > t₀, f t ≤ g t := by
  intro t ht
  by_contra hnot
  push Not at hnot
  let U : Set ℝ := Ioi t₀ ∩ (fun s ↦ f s - g s) ⁻¹' Ioi 0
  have hU_open : IsOpen U := (hf.sub hg).isOpen_inter_preimage isOpen_Ioi isOpen_Ioi
  have htU : t ∈ U := ⟨ht, sub_pos.mpr hnot⟩
  have hpos_vol : 0 < volume U := hU_open.measure_pos volume ⟨t, htU⟩
  have hae' : ∀ᵐ s, s ∈ Ici t₀ → f s ≤ g s := (ae_restrict_iff' measurableSet_Ici).mp hae
  have hnull : volume U = 0 := by
    refine measure_mono_null (fun s hs ↦ ?_) (ae_iff.mp hae')
    exact fun himp ↦ (not_le_of_gt (sub_pos.mp hs.2)) (himp (le_of_lt hs.1))
  exact hpos_vol.ne' hnull

/-- When $m$ is $C^1$ on $[t_0, +\infty)$, the almost-everywhere derivative bounds in `ConditionC6`
hold at every $t > t_0$ by continuity of `deriv m` on $(t_0, +\infty)$. -/
theorem ConditionC6.deriv_m_bounds_of_gt {t₀ : ℝ} {γ m : ℝ → ℝ}
    (hC6 : ConditionC6 t₀ γ m) (hm_c1 : ContDiffOn ℝ 1 m (Ici t₀)) :
    ∃ m'Low m'High : ℝ, 0 < m'Low ∧
      ∀ t > t₀, m'Low ≤ deriv m t ∧ deriv m t ≤ m'High ∧ deriv m t ≤ m t := by
  obtain ⟨⟨m'Low, m'High, hm'_pos, hae⟩, -⟩ := hC6
  have hdm_cont : ContinuousOn (deriv m) (Ioi t₀) := by
    refine ((hm_c1.continuousOn_derivWithin (uniqueDiffOn_Ici t₀) le_rfl).mono
      Ioi_subset_Ici_self).congr fun s hs ↦ ?_
    exact (derivWithin_of_mem_nhds (Ici_mem_nhds hs)).symm
  have hm_cont : ContinuousOn m (Ioi t₀) := hm_c1.continuousOn.mono Ioi_subset_Ici_self
  have h1 := forall_gt_le_of_ae_le continuousOn_const hdm_cont
    (hae.mono fun _ h ↦ h.1)
  have h2 := forall_gt_le_of_ae_le hdm_cont continuousOn_const
    (hae.mono fun _ h ↦ h.2.1)
  have h3 := forall_gt_le_of_ae_le hdm_cont hm_cont
    (hae.mono fun _ h ↦ h.2.2)
  exact ⟨m'Low, m'High, hm'_pos, fun t ht ↦ ⟨h1 t ht, h2 t ht, h3 t ht⟩⟩

/-- Under `ConditionC6` and $C^1$ regularity of $m$, $m(t) \ge m(t_0) + \underline{m}'(t - t_0)$
for all $t \ge t_0$, and in particular $\lim_{t \to +\infty} m(t) = +\infty$. -/
theorem ConditionC6.tendsto_m_atTop {t₀ : ℝ} {γ m : ℝ → ℝ}
    (hC6 : ConditionC6 t₀ γ m) (hm_c1 : ContDiffOn ℝ 1 m (Ici t₀)) :
    (∃ m'Low : ℝ, 0 < m'Low ∧ ∀ t ∈ Ici t₀, m t₀ + m'Low * (t - t₀) ≤ m t) ∧
      Tendsto m atTop atTop := by
  obtain ⟨m'Low, _, hm'_pos, hbounds⟩ := hC6.deriv_m_bounds_of_gt hm_c1
  have hm_ac : IsLocallyACOnIci t₀ m := isLocallyACOnIci_of_contDiffOn hm_c1
  have hlin : ∀ t ∈ Ici t₀, m t₀ + m'Low * (t - t₀) ≤ m t := by
    intro t ht
    rw [hm_ac.eq_add_intervalIntegral ht]
    have hconst : ∫ _ in t₀..t, m'Low = m'Low * (t - t₀) := by
      simp [intervalIntegral.integral_const, mul_comm]
    rw [← hconst]
    refine add_le_add_right ?_ (m t₀)
    rcases ht.eq_or_lt with rfl | hlt
    · simp
    · have hne : ∀ᵐ s : ℝ, s ≠ t₀ := by simp [ae_iff, measure_singleton]
      refine intervalIntegral.integral_mono_ae_restrict hlt.le intervalIntegrable_const
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mpr
          (hm_ac.locallyIntegrableOn_deriv hlt.le)) ?_
      filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Icc] with s hs_ne hs_mem
      exact (hbounds s (lt_of_le_of_ne hs_mem.1 (Ne.symm hs_ne))).1
  refine ⟨⟨m'Low, hm'_pos, hlin⟩,
    tendsto_atTop_mono' atTop (f₁ := fun t ↦ m t₀ + m'Low * (t - t₀)) ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop t₀] with t ht using hlin t ht
  · exact tendsto_const_nhds.add_atTop
      ((tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop hm'_pos)

/-- Under `ConditionC6` and `LyapunovFuncReg`, the logarithmic derivative $r(t) = \dot{m}(t)/m(t)$
is strictly positive on $(t_0, +\infty)$, locally integrable on $[t_1, +\infty)$ for every
$t_1 \ge t_0$, and satisfies $\int_{t_1}^T \frac{\dot{m}(t)}{m(t)}\,dt \to +\infty$ as
$T \to +\infty$ for every $t_1 > t_0$. -/
theorem ConditionC6.tendsto_integral_deriv_div_m_atTop {t₀ t₁ : ℝ} {a m c γ : ℝ → ℝ}
    (hC6 : ConditionC6 t₀ γ m) (hReg : LyapunovFuncReg t₀ a m c) (ht₁ : t₀ < t₁) :
    (∀ t ∈ Ici t₁, 0 < deriv m t / m t) ∧
      (∀ T ≥ t₁, IntegrableOn (fun t ↦ deriv m t / m t) (Icc t₁ T) volume) ∧
      Tendsto (fun T ↦ ∫ t in t₁..T, deriv m t / m t) atTop atTop := by
  obtain ⟨m'Low, _, hm'_pos, hbounds⟩ := hC6.deriv_m_bounds_of_gt hReg.contDiffOn_m
  have hr_pos : ∀ t ∈ Ici t₁, 0 < deriv m t / m t := fun t ht ↦
    div_pos (lt_of_lt_of_le hm'_pos (hbounds t (lt_of_lt_of_le ht₁ ht)).1)
      (hReg.m_pos (le_trans ht₁.le ht))
  have hdm_cont : ContinuousOn (deriv m) (Ici t₁) := by
    refine ((hReg.contDiffOn_m.continuousOn_derivWithin (uniqueDiffOn_Ici t₀) le_rfl).mono
      (Ici_subset_Ici.mpr ht₁.le)).congr fun s hs ↦ ?_
    exact (derivWithin_of_mem_nhds (Ici_mem_nhds (lt_of_lt_of_le ht₁ hs))).symm
  have hr_cont : ContinuousOn (fun t ↦ deriv m t / m t) (Ici t₁) :=
    hdm_cont.div (hReg.contDiffOn_m.continuousOn.mono (Ici_subset_Ici.mpr ht₁.le))
      fun t ht ↦ (hReg.m_pos (le_trans ht₁.le ht)).ne'
  have hr_loc : ∀ T ≥ t₁, IntegrableOn (fun t ↦ deriv m t / m t) (Icc t₁ T) volume :=
    fun T _ ↦ (hr_cont.mono Icc_subset_Ici_self).integrableOn_Icc
  refine ⟨hr_pos, hr_loc, ?_⟩
  have hftc : ∀ T ≥ t₁, ∫ t in t₁..T, deriv m t / m t = Real.log (m T) - Real.log (m t₁) := by
    intro T hT
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ Real.log (m s))
      (fun t ht ↦ ?_) ((hr_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT)
    rw [uIcc_of_le hT] at ht
    have ht_gt : t₀ < t := lt_of_lt_of_le ht₁ ht.1
    have hm_d : HasDerivAt m (deriv m t) t :=
      ((hReg.contDiffOn_m.differentiableOn one_ne_zero t ht_gt.le).hasDerivWithinAt.hasDerivAt
        (Ici_mem_nhds ht_gt)).congr_deriv (derivWithin_of_mem_nhds (Ici_mem_nhds ht_gt))
    exact hm_d.log (hReg.m_pos ht_gt.le).ne'
  have hlog_atTop : Tendsto (fun T ↦ Real.log (m T) - Real.log (m t₁)) atTop atTop :=
    (Real.tendsto_log_atTop.comp (hC6.tendsto_m_atTop hReg.contDiffOn_m).2).atTop_add
      tendsto_const_nhds
  refine hlog_atTop.congr' ?_
  filter_upwards [eventually_ge_atTop t₁] with T hT using (hftc T hT).symm

/-- Parameter condition `(C7)`:
$\frac{|\dot{\gamma}(t)|}{\gamma(t)} = \mathcal{O}\bigl(\frac{\dot{m}(t)}{m(t)}\bigr)$ and
$\frac{|\dot{\lambda}(t)|}{\lambda(t)} = \mathcal{O}\bigl(\frac{\dot{m}(t)}{m(t)}\bigr)$ as
$t \to +\infty$. -/
def ConditionC7 (lam γ m : ℝ → ℝ) : Prop :=
  (fun t ↦ |deriv γ t| / γ t) =O[atTop] (fun t ↦ deriv m t / m t) ∧
    (fun t ↦ |deriv lam t| / lam t) =O[atTop] (fun t ↦ deriv m t / m t)

/-- Definitional unfolding of `ConditionC7`. -/
theorem conditionC7_def (lam γ m : ℝ → ℝ) :
    ConditionC7 lam γ m =
      ((fun t ↦ |deriv γ t| / γ t) =O[atTop] (fun t ↦ deriv m t / m t) ∧
        (fun t ↦ |deriv lam t| / lam t) =O[atTop] (fun t ↦ deriv m t / m t)) := rfl

/-- Equivalence characterization of `ConditionC7`. -/
@[simp, grind =] theorem conditionC7_iff {lam γ m : ℝ → ℝ} :
    ConditionC7 lam γ m ↔
      (fun t ↦ |deriv γ t| / γ t) =O[atTop] (fun t ↦ deriv m t / m t) ∧
        (fun t ↦ |deriv lam t| / lam t) =O[atTop] (fun t ↦ deriv m t / m t) := Iff.rfl

end ParameterConditions

/-! ### 3. Lyapunov dissipation inequality, trajectory bounds, and weighted integrability -/

section LyapunovBounds

private lemma integrableOn_Ici_of_ae_nonneg_le_neg_deriv {t₀ : ℝ} {E g : ℝ → ℝ}
    (hE_ac : IsLocallyACOnIci t₀ E) (hE_nn : ∀ t ∈ Ici t₀, 0 ≤ E t)
    (hg_meas : ∀ T ≥ t₀, AEStronglyMeasurable g (volume.restrict (Icc t₀ T)))
    (hdom : ∀ᵐ t ∂volume.restrict (Ici t₀), 0 ≤ g t ∧ g t ≤ -deriv E t) :
    IntegrableOn g (Ici t₀) volume := by
  have hloc : ∀ T ≥ t₀, IntegrableOn g (Icc t₀ T) volume ∧ ∫ t in Icc t₀ T, ‖g t‖ ≤ E t₀ := by
    intro T hT
    have hdE_int : IntegrableOn (fun t ↦ -deriv E t) (Icc t₀ T) volume :=
      (hE_ac.locallyIntegrableOn_deriv hT).neg
    have hdom_T : ∀ᵐ t ∂volume.restrict (Icc t₀ T), 0 ≤ g t ∧ g t ≤ -deriv E t :=
      ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hdom
    have hg_int : IntegrableOn g (Icc t₀ T) volume := by
      refine hdE_int.mono' (hg_meas T hT) ?_
      filter_upwards [hdom_T] with t ht
      rw [Real.norm_of_nonneg ht.1]
      exact ht.2
    refine ⟨hg_int, ?_⟩
    have hnorm_eq : ∫ t in Icc t₀ T, ‖g t‖ = ∫ t in Icc t₀ T, g t :=
      integral_congr_ae (hdom_T.mono fun _ ht ↦ Real.norm_of_nonneg ht.1)
    have hmono : ∫ t in Icc t₀ T, g t ≤ ∫ t in Icc t₀ T, -deriv E t :=
      integral_mono_ae hg_int hdE_int (hdom_T.mono fun _ ht ↦ ht.2)
    have hftc : ∫ t in Icc t₀ T, -deriv E t = E t₀ - E T := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT,
        intervalIntegral.integral_neg]
      linarith [hE_ac.eq_add_intervalIntegral (show T ∈ Ici t₀ from hT)]
    linarith [hE_nn T hT]
  let s : ℕ → Set ℝ := fun n ↦ Icc t₀ (t₀ + (n : ℝ) + 1)
  have hcover : Ici t₀ = ⋃ n : ℕ, s n := by
    ext t
    simp only [mem_Ici, mem_iUnion, s, mem_Icc]
    refine ⟨fun ht ↦ ⟨⌊t - t₀⌋₊, ht, ?_⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
    linarith [Nat.lt_floor_add_one (t - t₀)]
  have hdir : Directed (· ⊆ ·) s := Monotone.directed_le fun i j hij ↦
    Icc_subset_Icc_right (by linarith [(Nat.cast_le (α := ℝ)).mpr hij])
  have hTn : ∀ n : ℕ, t₀ ≤ t₀ + (n : ℝ) + 1 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hmeas_all : AEStronglyMeasurable g (volume.restrict (Ici t₀)) := by
    rw [hcover]
    exact AEStronglyMeasurable.iUnion fun n ↦ hg_meas _ (hTn n)
  refine ⟨hmeas_all, ?_⟩
  rw [HasFiniteIntegral, hcover, setLIntegral_iUnion_of_directed _ hdir]
  refine lt_of_le_of_lt (iSup_le fun n ↦ ?_) (ENNReal.ofReal_lt_top (r := E t₀))
  obtain ⟨hgn_int, hgn_le⟩ := hloc (t₀ + (n : ℝ) + 1) (hTn n)
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hgn_int]
  exact ENNReal.ofReal_le_ofReal hgn_le

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Almost-everywhere time-derivative identity for `lyapunovEnergy` along any strong global
solution. -/
theorem ae_deriv_lyapunovEnergy_eq {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b a m c : ℝ → ℝ} {x₀ u₀ xBar : H} {x : ℝ → H}
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b)
    (hReg : LyapunovFuncReg t₀ a m c)
    (hSol : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x) :
    ∀ᵐ t ∂volume.restrict (Ici t₀),
      deriv (lyapunovEnergy t₀ A B lam γ β a m c xBar x) t =
        (a t * deriv a t + (1 / 2) * deriv c t) * ‖x t - xBar‖ ^ 2 -
          shdsWeightV α a m t * ‖shdsVelocityV t₀ A B lam γ β x t‖ ^ 2 +
          (m t * deriv a t + a t * (a t + deriv m t - m t * α t) + c t) *
            ⟪x t - xBar, shdsVelocityV t₀ A B lam γ β x t⟫_ℝ -
          shdsAuxQ1 α β b a m c t * ⟪x t - xBar, splittingOp A B (lam t) (γ t) (x t)⟫_ℝ -
          shdsAuxQ2 α β b a m t *
            ⟪shdsVelocityV t₀ A B lam γ β x t, splittingOp A B (lam t) (γ t) (x t)⟫_ℝ := by
  let u : ℝ → H := fun s ↦ x s - xBar
  let v : ℝ → H := shdsVelocityV t₀ A B lam γ β x
  let Tx : ℝ → H := fun s ↦ splittingOp A B (lam s) (γ s) (x s)
  let w : ℝ → H := fun s ↦ a s • u s + m s • v s
  filter_upwards [ae_gt_of_restrict_Ici t₀, hSol.1.ae_hasDerivAt,
    hReg.isLocallyACOnIci_a.ae_hasDerivAt, hReg.isLocallyACOnIci_m.ae_hasDerivAt,
    hReg.isLocallyACOnIci_c.ae_hasDerivAt, hSol.ae_hasDerivAt_shdsVelocityV hH1 hH2 hH3]
    with t ht hx_d ha_d hm_d hc_d hv_d
  have hdx_eq : deriv x t = v t - β t • Tx t := by
    dsimp only [v, Tx]
    rw [shdsVelocityV_eq_of_gt ht, add_sub_cancel_right]
  have hu_d : HasDerivAt u (v t - β t • Tx t) t := by
    simpa only [u, sub_zero, hdx_eq] using hx_d.sub_const xBar
  have hw_d : HasDerivAt w
      ((deriv a t • u t + a t • (v t - β t • Tx t)) +
        (deriv m t • v t + m t • (-α t • v t - shdsAuxH α β b t • Tx t))) t :=
    ((ha_d.smul hu_d).congr_deriv (add_comm _ _)).add
      ((hm_d.smul hv_d).congr_deriv (add_comm _ _))
  have hw_norm_d : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ⟪w s, w s⟫_ℝ)
      ((1 / 2 : ℝ) * (⟪w t, (deriv a t • u t + a t • (v t - β t • Tx t)) +
          (deriv m t • v t + m t • (-α t • v t - shdsAuxH α β b t • Tx t))⟫_ℝ +
        ⟪(deriv a t • u t + a t • (v t - β t • Tx t)) +
          (deriv m t • v t + m t • (-α t • v t - shdsAuxH α β b t • Tx t)), w t⟫_ℝ)) t :=
    (hw_d.inner ℝ hw_d).const_mul (1 / 2 : ℝ)
  have hu_norm_d : HasDerivAt (fun s ↦ (c s / 2) * ⟪u s, u s⟫_ℝ)
      ((deriv c t / 2) * ⟪u t, u t⟫_ℝ +
        (c t / 2) * (⟪u t, v t - β t • Tx t⟫_ℝ + ⟪v t - β t • Tx t, u t⟫_ℝ)) t :=
    (hc_d.div_const 2).mul (hu_d.inner ℝ hu_d)
  have hE_eq : lyapunovEnergy t₀ A B lam γ β a m c xBar x =
      (fun s ↦ (1 / 2 : ℝ) * ⟪w s, w s⟫_ℝ) + fun s ↦ (c s / 2) * ⟪u s, u s⟫_ℝ := by
    ext s; simp only [Pi.add_apply, lyapunovEnergy_apply, w, u, v, real_inner_self_eq_norm_sq]
  rw [hE_eq, (hw_norm_d.add hu_norm_d).deriv]
  dsimp only [w]
  set ut : H := u t
  set vt : H := v t
  set Txt : H := Tx t
  change (1 / 2 : ℝ) * (⟪a t • ut + m t • vt, (deriv a t • ut + a t • (vt - β t • Txt)) +
          (deriv m t • vt + m t • (-α t • vt - shdsAuxH α β b t • Txt))⟫_ℝ +
        ⟪(deriv a t • ut + a t • (vt - β t • Txt)) +
          (deriv m t • vt + m t • (-α t • vt - shdsAuxH α β b t • Txt)),
          a t • ut + m t • vt⟫_ℝ) +
      ((deriv c t / 2) * ⟪ut, ut⟫_ℝ +
        (c t / 2) * (⟪ut, vt - β t • Txt⟫_ℝ + ⟪vt - β t • Txt, ut⟫_ℝ)) =
    (a t * deriv a t + (1 / 2) * deriv c t) * ‖ut‖ ^ 2 -
      shdsWeightV α a m t * ‖vt‖ ^ 2 +
      (m t * deriv a t + a t * (a t + deriv m t - m t * α t) + c t) * ⟪ut, vt⟫_ℝ -
      shdsAuxQ1 α β b a m c t * ⟪ut, Txt⟫_ℝ - shdsAuxQ2 α β b a m t * ⟪vt, Txt⟫_ℝ
  simp only [shdsWeightV_apply, shdsAuxQ1_apply, shdsAuxQ2_apply, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  rw [real_inner_comm vt ut, real_inner_comm Txt ut, real_inner_comm Txt vt]
  ring

/-- Almost-everywhere Lyapunov dissipation inequality along a strong global solution under
`ConditionC1` and `ConditionC2`. -/
theorem ae_deriv_lyapunovEnergy_le {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b a m c : ℝ → ℝ} {x₀ u₀ xBar : H} {x : ℝ → H}
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH3 : AssumptionH3 t₀ α β b) (hReg : LyapunovFuncReg t₀ a m c)
    (hC1 : ConditionC1 t₀ α a m c) (hC2 : ConditionC2 ρ ν t₀ lam γ α β b a m c)
    (hSol : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x)
    (hxBar :
      xBar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) :
    ∀ᵐ t ∂volume.restrict (Ici t₀),
      deriv (lyapunovEnergy t₀ A B lam γ β a m c xBar x) t ≤
        (a t * deriv a t + (1 / 2) * deriv c t) * ‖x t - xBar‖ ^ 2 -
          (shdsWeightV α a m t / 2) * ‖shdsVelocityV t₀ A B lam γ β x t‖ ^ 2 -
          shdsWeightT ρ ν lam γ α β b a m c t * ‖splittingOp A B (lam t) (γ t) (x t)‖ ^ 2 := by
  have hH2 : AssumptionH2 A B := ⟨xBar, hxBar⟩
  filter_upwards [ae_gt_of_restrict_Ici t₀, ae_deriv_lyapunovEnergy_eq hH1 hH2 hH3 hReg hSol,
    hC1, hC2] with t ht hdE hc1 ⟨hWv_pos, hWT_pos⟩
  have ht_Ici : t ∈ Ici t₀ := ht.le
  set u : H := x t - xBar; set v : H := shdsVelocityV t₀ A B lam γ β x t
  set Tx : H := splittingOp A B (lam t) (γ t) (x t)
  set Λt : ℝ := cocoercivityConst ρ ν (lam t) (γ t)
  set Q1 : ℝ := shdsAuxQ1 α β b a m c t; set Q2 : ℝ := shdsAuxQ2 α β b a m t
  set Wv : ℝ := shdsWeightV α a m t; set WT : ℝ := shdsWeightT ρ ν lam γ α β b a m c t
  have hγ_Ioo := hH1.gamma_mem_Ioo ht_Ici
  have hlam_pos := hH1.lam_pos ht_Ici
  obtain ⟨hΛ_pos, hcoc⟩ := isCocoercive_splittingOp hH1.1 hH1.2.1 hH1.2.2.1 hlam_pos hγ_Ioo
  have hTxBar : splittingOp A B (lam t) (γ t) xBar = 0 :=
    (splittingOp_eq_zero_iff_mem_zeroSet hH1.1 hlam_pos.ne' (hH1.gamma_pos ht_Ici)
      (by linarith [(max_lt_iff.mp hγ_Ioo.1).1, (max_lt_iff.mp hγ_Ioo.1).2]) xBar).mpr hxBar
  have hcoc_tx : Λt * ‖Tx‖ ^ 2 ≤ ⟪u, Tx⟫_ℝ := by
    have h1 := hcoc (x t) xBar; rwa [hTxBar, sub_zero, real_inner_comm] at h1
  have hQ1Λ_eq : Q1 * Λt = WT + Q2 ^ 2 / (2 * Wv) := by
    dsimp only [WT, Q1, Q2, Wv, Λt]; rw [shdsWeightT_apply]; ring
  have hQ1_pos : 0 < Q1 := by
    have hprod_pos : 0 < Q1 * Λt := by
      rw [hQ1Λ_eq]
      exact add_pos_of_pos_of_nonneg hWT_pos (div_nonneg (sq_nonneg _) (by positivity))
    exact pos_of_mul_pos_left hprod_pos hΛ_pos.le
  have hQ1_ineq : Q1 * Λt * ‖Tx‖ ^ 2 ≤ Q1 * ⟪u, Tx⟫_ℝ := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hcoc_tx hQ1_pos.le
  have hyoung : -Q2 * ⟪v, Tx⟫_ℝ ≤ (Wv / 2) * ‖v‖ ^ 2 + (Q2 ^ 2 / (2 * Wv)) * ‖Tx‖ ^ 2 := by
    have hsq_nn : 0 ≤ ‖Wv • v + Q2 • Tx‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hWv_pos.le,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, real_inner_smul_left,
      real_inner_smul_right] at hsq_nn
    have hdiv := div_nonneg hsq_nn (show 0 ≤ 2 * Wv by positivity)
    have hrew : (Wv ^ 2 * ‖v‖ ^ 2 + 2 * (Wv * (Q2 * ⟪v, Tx⟫_ℝ)) + Q2 ^ 2 * ‖Tx‖ ^ 2) /
        (2 * Wv) =
        (Wv / 2) * ‖v‖ ^ 2 + Q2 * ⟪v, Tx⟫_ℝ + (Q2 ^ 2 / (2 * Wv)) * ‖Tx‖ ^ 2 := by
      field_simp [hWv_pos.ne']
    linarith
  rw [hdE, hc1, zero_mul, add_zero]
  change (a t * deriv a t + 1 / 2 * deriv c t) * ‖u‖ ^ 2 - Wv * ‖v‖ ^ 2 -
      Q1 * ⟪u, Tx⟫_ℝ - Q2 * ⟪v, Tx⟫_ℝ ≤
    (a t * deriv a t + 1 / 2 * deriv c t) * ‖u‖ ^ 2 - Wv / 2 * ‖v‖ ^ 2 - WT * ‖Tx‖ ^ 2
  have hWT_id : Q1 * Λt * ‖Tx‖ ^ 2 - (Q2 ^ 2 / (2 * Wv)) * ‖Tx‖ ^ 2 = WT * ‖Tx‖ ^ 2 := by
    rw [hQ1Λ_eq]; ring
  linarith

/-- Non-increasing property (`AntitoneOn`) of `lyapunovEnergy` on $[t_0, +\infty)$ under
`ConditionC1`–`ConditionC3`. -/
theorem antitoneOn_lyapunovEnergy {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b a m c : ℝ → ℝ} {x₀ u₀ xBar : H} {x : ℝ → H}
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH3 : AssumptionH3 t₀ α β b) (hReg : LyapunovFuncReg t₀ a m c)
    (hC1 : ConditionC1 t₀ α a m c) (hC2 : ConditionC2 ρ ν t₀ lam γ α β b a m c)
    (hC3 : ConditionC3 t₀ a c) (hSol : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x)
    (hxBar :
      xBar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) :
    AntitoneOn (lyapunovEnergy t₀ A B lam γ β a m c xBar x) (Ici t₀) := by
  let E : ℝ → ℝ := lyapunovEnergy t₀ A B lam γ β a m c xBar x
  have hE_ac : IsLocallyACOnIci t₀ E :=
    hSol.isLocallyACOnIci_lyapunovEnergy hH1 ⟨xBar, hxBar⟩ hH3 hReg
  have hdE_nonpos : ∀ᵐ t ∂volume.restrict (Ici t₀), deriv E t ≤ 0 := by
    filter_upwards [ae_deriv_lyapunovEnergy_le hH1 hH3 hReg hC1 hC2 hSol hxBar, hC2, hC3]
      with t hdE ⟨hWv, hWT⟩ hc3
    have h1 : (a t * deriv a t + (1 / 2) * deriv c t) * ‖x t - xBar‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hc3 (sq_nonneg _)
    have h2 : 0 ≤ (shdsWeightV α a m t / 2) * ‖shdsVelocityV t₀ A B lam γ β x t‖ ^ 2 := by
      positivity
    have h3 : 0 ≤ shdsWeightT ρ ν lam γ α β b a m c t *
        ‖splittingOp A B (lam t) (γ t) (x t)‖ ^ 2 := by positivity
    linarith
  intro s hs t ht hst
  have hs_eq := hE_ac.eq_add_intervalIntegral hs
  have ht_eq := hE_ac.eq_add_intervalIntegral ht
  have hi_s : IntervalIntegrable (deriv E) volume t₀ s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs).mpr (hE_ac.locallyIntegrableOn_deriv hs)
  have hi_st : IntervalIntegrable (deriv E) volume s t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr
      ((hE_ac.locallyIntegrableOn_deriv ht).mono_set (Icc_subset_Icc_left hs))
  have hadj := intervalIntegral.integral_add_adjacent_intervals hi_s hi_st
  have hdiff : E t - E s = ∫ u in s..t, deriv E u := by linarith
  have hint_nonpos : ∫ u in s..t, deriv E u ≤ 0 := by
    rw [← intervalIntegral.integral_zero (a := s) (b := t)]
    refine intervalIntegral.integral_mono_ae_restrict hst hi_st intervalIntegrable_const ?_
    exact ae_restrict_of_ae_restrict_of_subset (fun _ hu ↦ le_trans hs hu.1) hdE_nonpos
  linarith

/-- Convergence of `lyapunovEnergy` to a finite nonnegative limit $\mathcal{E}_\infty \ge 0$ as
$t \to +\infty$ under `ConditionC1`–`ConditionC3`. -/
theorem exists_tendsto_lyapunovEnergy_atTop {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b a m c : ℝ → ℝ} {x₀ u₀ xBar : H} {x : ℝ → H}
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH3 : AssumptionH3 t₀ α β b) (hReg : LyapunovFuncReg t₀ a m c)
    (hC1 : ConditionC1 t₀ α a m c) (hC2 : ConditionC2 ρ ν t₀ lam γ α β b a m c)
    (hC3 : ConditionC3 t₀ a c) (hSol : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x)
    (hxBar :
      xBar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) :
    ∃ EInf : ℝ, 0 ≤ EInf ∧
      Tendsto (lyapunovEnergy t₀ A B lam γ β a m c xBar x) atTop (𝓝 EInf) := by
  let E : ℝ → ℝ := lyapunovEnergy t₀ A B lam γ β a m c xBar x
  have hant := antitoneOn_lyapunovEnergy hH1 hH3 hReg hC1 hC2 hC3 hSol hxBar
  have hbdd : BddBelow (E '' Ici t₀) :=
    ⟨0, fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ lyapunovEnergy_nonneg (hReg.c_pos ht).le⟩
  let EInf : ℝ := sInf (E '' Ici t₀)
  have hEInf_nn : 0 ≤ EInf :=
    le_csInf ⟨E t₀, t₀, le_rfl, rfl⟩
      fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ lyapunovEnergy_nonneg (hReg.c_pos ht).le
  refine ⟨EInf, hEInf_nn, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨y, ⟨t₁, ht₁, rfl⟩, ht₁_lt⟩ :=
    exists_lt_of_csInf_lt (⟨E t₀, t₀, le_rfl, rfl⟩ : (E '' Ici t₀).Nonempty)
      (lt_add_of_pos_right EInf hε)
  refine ⟨t₁, fun t ht ↦ ?_⟩
  have ht_Ici : t ∈ Ici t₀ := le_trans ht₁ ht
  have hle : E t ≤ E t₁ := hant ht₁ ht_Ici ht
  have hge : EInf ≤ E t := csInf_le hbdd ⟨t, ht_Ici, rfl⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
  linarith

/-- Explicit uniform trajectory-to-anchor and composite-velocity bounds along a strong global
solution under `ConditionC1`–`ConditionC3` and a positive lower bound $\underline{c} \le c(t)$. -/
theorem norm_sub_and_composite_le_of_cLow {ρ ν t₀ γMin γMax cLow : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b a m c : ℝ → ℝ} {x₀ u₀ xBar : H} {x : ℝ → H}
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH3 : AssumptionH3 t₀ α β b) (hReg : LyapunovFuncReg t₀ a m c)
    (hC1 : ConditionC1 t₀ α a m c) (hC2 : ConditionC2 ρ ν t₀ lam γ α β b a m c)
    (hC3 : ConditionC3 t₀ a c) (hc_pos : 0 < cLow) (hc_le : ∀ t ∈ Ici t₀, cLow ≤ c t)
    (hSol : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x)
    (hxBar :
      xBar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)))
    {t : ℝ} (ht : t ∈ Ici t₀) :
    ‖x t - xBar‖ ≤
        Real.sqrt (2 * lyapunovEnergy t₀ A B lam γ β a m c xBar x t₀ / cLow) ∧
      ‖a t • (x t - xBar) + m t • shdsVelocityV t₀ A B lam γ β x t‖ ≤
        Real.sqrt (2 * lyapunovEnergy t₀ A B lam γ β a m c xBar x t₀) := by
  have hle_t0 : lyapunovEnergy t₀ A B lam γ β a m c xBar x t ≤
      lyapunovEnergy t₀ A B lam γ β a m c xBar x t₀ :=
    antitoneOn_lyapunovEnergy hH1 hH3 hReg hC1 hC2 hC3 hSol hxBar
      (show t₀ ∈ Ici t₀ from le_rfl) ht ht
  have hsq_x : ‖x t - xBar‖ ^ 2 ≤
      2 * lyapunovEnergy t₀ A B lam γ β a m c xBar x t₀ / cLow := by
    rw [le_div_iff₀ hc_pos]
    have h1 : (cLow / 2) * ‖x t - xBar‖ ^ 2 ≤ (c t / 2) * ‖x t - xBar‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [hc_le t ht]) (sq_nonneg _)
    have h2 : (c t / 2) * ‖x t - xBar‖ ^ 2 ≤ lyapunovEnergy t₀ A B lam γ β a m c xBar x t := by
      rw [lyapunovEnergy_apply]
      linarith [sq_nonneg ‖a t • (x t - xBar) + m t • shdsVelocityV t₀ A B lam γ β x t‖]
    linarith
  have hsq_w : ‖a t • (x t - xBar) + m t • shdsVelocityV t₀ A B lam γ β x t‖ ^ 2 ≤
      2 * lyapunovEnergy t₀ A B lam γ β a m c xBar x t₀ := by
    have h2 : (1 / 2) * ‖a t • (x t - xBar) + m t • shdsVelocityV t₀ A B lam γ β x t‖ ^ 2 ≤
        lyapunovEnergy t₀ A B lam γ β a m c xBar x t := by
      rw [lyapunovEnergy_apply]
      have hcnn : 0 ≤ (c t / 2) * ‖x t - xBar‖ ^ 2 := by
        have := (hReg.c_pos ht).le; positivity
      linarith
    linarith
  exact ⟨Real.le_sqrt_of_sq_le hsq_x, Real.le_sqrt_of_sq_le hsq_w⟩

private lemma aemeasurable_on_Icc_of_continuousOn_Ici {t₀ T : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici t₀)) : AEMeasurable f (volume.restrict (Icc t₀ T)) :=
  ((hf.mono Icc_subset_Ici_self).aestronglyMeasurable measurableSet_Icc).aemeasurable

/-- Global integrability of $\mathcal{W}_T(t)\|T_{\lambda(t), \gamma(t)}(x(t))\|^2$ and
$\mathcal{W}_v(t)\|v(t)\|^2$ on $[t_0, +\infty)$, together with monotonicity of `lyapunovEnergy`
and uniform trajectory and composite-velocity bounds. -/
theorem lyapunovEnergy_bounds_and_integrable {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b a m c : ℝ → ℝ} {x₀ u₀ xBar : H} {x : ℝ → H}
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH3 : AssumptionH3 t₀ α β b) (hReg : LyapunovFuncReg t₀ a m c)
    (hC1 : ConditionC1 t₀ α a m c) (hC2 : ConditionC2 ρ ν t₀ lam γ α β b a m c)
    (hC3 : ConditionC3 t₀ a c) (hC4 : ConditionC4 t₀ c)
    (hSol : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x)
    (hxBar :
      xBar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) :
    AntitoneOn (lyapunovEnergy t₀ A B lam γ β a m c xBar x) (Ici t₀) ∧
      (∃ Mx : ℝ, ∀ t ∈ Ici t₀, ‖x t - xBar‖ ≤ Mx) ∧
      (∃ Mv : ℝ, ∀ t ∈ Ici t₀,
        ‖a t • (x t - xBar) + m t • shdsVelocityV t₀ A B lam γ β x t‖ ≤ Mv) ∧
      IntegrableOn
        (fun t ↦ shdsWeightT ρ ν lam γ α β b a m c t *
          ‖splittingOp A B (lam t) (γ t) (x t)‖ ^ 2) (Ici t₀) volume ∧
      IntegrableOn
        (fun t ↦ shdsWeightV α a m t * ‖shdsVelocityV t₀ A B lam γ β x t‖ ^ 2)
        (Ici t₀) volume := by
  have hH2 : AssumptionH2 A B := ⟨xBar, hxBar⟩
  obtain ⟨cLow, hc_pos, hc_le⟩ := hC4
  have hant := antitoneOn_lyapunovEnergy hH1 hH3 hReg hC1 hC2 hC3 hSol hxBar
  have hMx : ∃ Mx : ℝ, ∀ t ∈ Ici t₀, ‖x t - xBar‖ ≤ Mx :=
    ⟨Real.sqrt (2 * lyapunovEnergy t₀ A B lam γ β a m c xBar x t₀ / cLow),
      fun t ht ↦ (norm_sub_and_composite_le_of_cLow hH1 hH3 hReg hC1 hC2 hC3 hc_pos hc_le
        hSol hxBar ht).1⟩
  have hMv : ∃ Mv : ℝ, ∀ t ∈ Ici t₀,
      ‖a t • (x t - xBar) + m t • shdsVelocityV t₀ A B lam γ β x t‖ ≤ Mv :=
    ⟨Real.sqrt (2 * lyapunovEnergy t₀ A B lam γ β a m c xBar x t₀),
      fun t ht ↦ (norm_sub_and_composite_le_of_cLow hH1 hH3 hReg hC1 hC2 hC3 hc_pos hc_le
        hSol hxBar ht).2⟩
  let E : ℝ → ℝ := lyapunovEnergy t₀ A B lam γ β a m c xBar x
  have hE_ac : IsLocallyACOnIci t₀ E := hSol.isLocallyACOnIci_lyapunovEnergy hH1 hH2 hH3 hReg
  have hE_nn : ∀ t ∈ Ici t₀, 0 ≤ E t := fun t ht ↦ lyapunovEnergy_nonneg (hReg.c_pos ht).le
  have h2E_ac : IsLocallyACOnIci t₀ (fun t ↦ (2 : ℝ) • E t) := hE_ac.const_smul 2
  have h2E_nn : ∀ t ∈ Ici t₀, 0 ≤ (2 : ℝ) • E t := fun t ht ↦ by
    simp only [smul_eq_mul]; exact mul_nonneg zero_le_two (hE_nn t ht)
  have hv_cont : ContinuousOn (shdsVelocityV t₀ A B lam γ β x) (Ici t₀) :=
    (hSol.isLocallyACOnIci_shdsVelocityV hH1 hH2 hH3).continuousOn
  have hT_cont : ContinuousOn (fun t ↦ splittingOp A B (lam t) (γ t) (x t)) (Ici t₀) :=
    (isLocallyACOnIci_splittingOp hH1 hH2 hSol.1).continuousOn
  have hWv_meas : ∀ T ≥ t₀, AEStronglyMeasurable (shdsWeightV α a m)
      (volume.restrict (Icc t₀ T)) := fun T hT ↦ by
    have ha_m := aemeasurable_on_Icc_of_continuousOn_Ici (T := T) hReg.contDiffOn_a.continuousOn
    have hm_m := aemeasurable_on_Icc_of_continuousOn_Ici (T := T) hReg.contDiffOn_m.continuousOn
    have hdm_m : AEMeasurable (deriv m) (volume.restrict (Icc t₀ T)) :=
      (measurable_deriv m).aemeasurable
    have hα_m : AEMeasurable α (volume.restrict (Icc t₀ T)) :=
      (hH3.2.1 T hT).aestronglyMeasurable.aemeasurable
    exact (hm_m.neg.mul ((ha_m.add hdm_m).sub (hm_m.mul hα_m))).aestronglyMeasurable
  have hWT_meas : ∀ T ≥ t₀, AEStronglyMeasurable (shdsWeightT ρ ν lam γ α β b a m c)
      (volume.restrict (Icc t₀ T)) := fun T hT ↦ by
    have ha_m := aemeasurable_on_Icc_of_continuousOn_Ici (T := T) hReg.contDiffOn_a.continuousOn
    have hm_m := aemeasurable_on_Icc_of_continuousOn_Ici (T := T) hReg.contDiffOn_m.continuousOn
    have hc_m := aemeasurable_on_Icc_of_continuousOn_Ici (T := T) hReg.contDiffOn_c.continuousOn
    have hβ_m := aemeasurable_on_Icc_of_continuousOn_Ici (T := T) hH3.2.2.2.continuousOn
    have hlam_m := aemeasurable_on_Icc_of_continuousOn_Ici (T := T) hH1.2.2.2.1.continuousOn
    have hγ_m := aemeasurable_on_Icc_of_continuousOn_Ici (T := T) hH1.2.2.2.2.1.continuousOn
    have hα_m := (hH3.2.1 T hT).aestronglyMeasurable.aemeasurable
    have hb_m := (hH3.2.2.1 T hT).aestronglyMeasurable.aemeasurable
    have hdβ_m : AEMeasurable (deriv β) (volume.restrict (Icc t₀ T)) :=
      (measurable_deriv β).aemeasurable
    have hH_m : AEMeasurable (shdsAuxH α β b) (volume.restrict (Icc t₀ T)) :=
      (hb_m.sub hdβ_m).sub (hα_m.mul hβ_m)
    have hQ1_m : AEMeasurable (shdsAuxQ1 α β b a m c) (volume.restrict (Icc t₀ T)) :=
      (ha_m.mul ((ha_m.mul hβ_m).add (hm_m.mul hH_m))).add (hc_m.mul hβ_m)
    have hQ2_m : AEMeasurable (shdsAuxQ2 α β b a m) (volume.restrict (Icc t₀ T)) :=
      hm_m.mul ((ha_m.mul hβ_m).add (hm_m.mul hH_m))
    have hΛ_m : AEMeasurable (fun t ↦ cocoercivityConst ρ ν (lam t) (γ t))
        (volume.restrict (Icc t₀ T)) :=
      hlam_m.mul (((aemeasurable_const.mul (aemeasurable_const.add hγ_m)).sub
        (hγ_m.pow_const 2)).div ((aemeasurable_const.mul hγ_m).mul aemeasurable_const))
    have hWv_aem := (hWv_meas T hT).aemeasurable
    exact ((hQ1_m.mul hΛ_m).sub
      ((hQ2_m.pow_const 2).div (aemeasurable_const.mul hWv_aem))).aestronglyMeasurable
  have hint_T : IntegrableOn
      (fun t ↦ shdsWeightT ρ ν lam γ α β b a m c t *
        ‖splittingOp A B (lam t) (γ t) (x t)‖ ^ 2) (Ici t₀) volume := by
    refine integrableOn_Ici_of_ae_nonneg_le_neg_deriv hE_ac hE_nn (fun T hT ↦ ?_) ?_
    · exact (hWT_meas T hT).mul
        (((hT_cont.mono Icc_subset_Ici_self).norm.pow 2).aestronglyMeasurable measurableSet_Icc)
    · filter_upwards [ae_deriv_lyapunovEnergy_le hH1 hH3 hReg hC1 hC2 hSol hxBar, hC2, hC3]
        with t hdE ⟨hWv, hWT⟩ hc3
      have h1 : (a t * deriv a t + (1 / 2) * deriv c t) * ‖x t - xBar‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hc3 (sq_nonneg _)
      have h2 : 0 ≤ (shdsWeightV α a m t / 2) * ‖shdsVelocityV t₀ A B lam γ β x t‖ ^ 2 := by
        positivity
      exact ⟨by positivity, by dsimp only [E]; linarith⟩
  have hint_v : IntegrableOn
      (fun t ↦ shdsWeightV α a m t * ‖shdsVelocityV t₀ A B lam γ β x t‖ ^ 2)
      (Ici t₀) volume := by
    refine integrableOn_Ici_of_ae_nonneg_le_neg_deriv h2E_ac h2E_nn (fun T hT ↦ ?_) ?_
    · exact (hWv_meas T hT).mul
        (((hv_cont.mono Icc_subset_Ici_self).norm.pow 2).aestronglyMeasurable measurableSet_Icc)
    · filter_upwards [hE_ac.ae_hasDerivAt,
        ae_deriv_lyapunovEnergy_le hH1 hH3 hReg hC1 hC2 hSol hxBar, hC2, hC3]
        with t hE_d hdE ⟨hWv, hWT⟩ hc3
      have hd2E : deriv (fun s ↦ (2 : ℝ) • E s) t = 2 * deriv E t :=
        (hE_d.const_mul 2).deriv
      have h1 : (a t * deriv a t + (1 / 2) * deriv c t) * ‖x t - xBar‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hc3 (sq_nonneg _)
      have h3 : 0 ≤ shdsWeightT ρ ν lam γ α β b a m c t *
          ‖splittingOp A B (lam t) (γ t) (x t)‖ ^ 2 := by positivity
      exact ⟨by positivity, by rw [hd2E]; dsimp only [E]; linarith⟩
  exact ⟨hant, hMx, hMv, hint_T, hint_v⟩

end LyapunovBounds

/-! ### 4. Asymptotic residual, velocity, and operator time-derivative magnitudes -/

section AsymptoticMagnitudes

private lemma isBigO_atTop_inf_ae_of_ae_restrict_Ici {t₁ C : ℝ} {f g : ℝ → ℝ}
    (hg_nn : ∀ t ∈ Ici t₁, 0 ≤ g t)
    (hae : ∀ᵐ t ∂volume.restrict (Ici t₁), |f t| ≤ C * g t) :
    f =O[atTop ⊓ ae volume] g := by
  refine Asymptotics.IsBigO.of_bound C ?_
  have hae_imp : ∀ᵐ t ∂volume, t ∈ Ici t₁ → |f t| ≤ C * g t :=
    (ae_restrict_iff' measurableSet_Ici).mp hae
  have hat : ∀ᶠ t in atTop, t ∈ Ici t₁ := eventually_ge_atTop t₁
  filter_upwards [hat.filter_mono inf_le_left, hae_imp.filter_mono inf_le_right] with t ht himp
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (hg_nn t ht)]
  exact himp ht

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Global bound $\|T_{\lambda(t), \gamma(t)}(x(t))\| \le C / \lambda(t)$ on $[t_0, +\infty)$
under Assumptions `(H1)`–`(H3)` and conditions `(C1)`–`(C4)`. -/
theorem exists_norm_splittingOp_le_div_lam {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b a m c : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b) (hReg : LyapunovFuncReg t₀ a m c)
    (hC1 : ConditionC1 t₀ α a m c) (hC2 : ConditionC2 ρ ν t₀ lam γ α β b a m c)
    (hC3 : ConditionC3 t₀ a c) (hC4 : ConditionC4 t₀ c)
    (hSol : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x) :
    ∃ C : ℝ, 0 < C ∧
      ∀ t ∈ Ici t₀, ‖splittingOp A B (lam t) (γ t) (x t)‖ ≤ C / lam t := by
  obtain ⟨xBar, hxBar⟩ := hH2
  obtain ⟨-, ⟨Mx, hMx⟩, -, -, -⟩ :=
    lyapunovEnergy_bounds_and_integrable hH1 hH3 hReg hC1 hC2 hC3 hC4 hSol hxBar
  obtain ⟨ΩLow, hΩ_pos, hΩ_le⟩ := hH1.exists_pos_le_omegaConst
  let C : ℝ := max Mx 0 / ΩLow + 1
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun t ht ↦ ?_⟩
  have hlam_pos := hH1.lam_pos ht
  have hγ_pos := hH1.gamma_pos ht
  have hγ_Ioo := hH1.gamma_mem_Ioo ht
  have hTxBar : splittingOp A B (lam t) (γ t) xBar = 0 :=
    (splittingOp_eq_zero_iff_mem_zeroSet hH1.1 hlam_pos.ne' hγ_pos
      (by linarith [(max_lt_iff.mp hγ_Ioo.1).2, hγ_pos]) xBar).mpr hxBar
  have hlip := norm_splittingOp_sub_le hH1.1 hH1.2.1 hH1.2.2.1 hlam_pos hγ_Ioo (x t) xBar
  rw [hTxBar, sub_zero, cocoercivityConst_def] at hlip
  have hinv_le : (lam t * omegaConst ρ ν (γ t))⁻¹ ≤ (lam t * ΩLow)⁻¹ :=
    inv_anti₀ (mul_pos hlam_pos hΩ_pos) (mul_le_mul_of_nonneg_left (hΩ_le t ht) hlam_pos.le)
  have hx_le : ‖x t - xBar‖ ≤ max Mx 0 := (hMx t ht).trans (le_max_left Mx 0)
  calc ‖splittingOp A B (lam t) (γ t) (x t)‖
      ≤ (lam t * omegaConst ρ ν (γ t))⁻¹ * ‖x t - xBar‖ := hlip
    _ ≤ (lam t * ΩLow)⁻¹ * max Mx 0 :=
        mul_le_mul hinv_le hx_le (norm_nonneg _) (inv_nonneg.mpr (mul_pos hlam_pos hΩ_pos).le)
    _ = (max Mx 0 / ΩLow) / lam t := by field_simp [hlam_pos.ne', hΩ_pos.ne']
    _ ≤ C / lam t := div_le_div_of_nonneg_right (by dsimp only [C]; linarith) hlam_pos.le

/-- Asymptotic residual magnitude
$\|T_{\lambda(t), \gamma(t)}(x(t))\| = \mathcal{O}(1 / \lambda(t))$ as $t \to +\infty$. -/
theorem isBigO_splittingOp_inv_lam {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b a m c : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b) (hReg : LyapunovFuncReg t₀ a m c)
    (hC1 : ConditionC1 t₀ α a m c) (hC2 : ConditionC2 ρ ν t₀ lam γ α β b a m c)
    (hC3 : ConditionC3 t₀ a c) (hC4 : ConditionC4 t₀ c)
    (hSol : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x) :
    (fun t ↦ ‖splittingOp A B (lam t) (γ t) (x t)‖) =O[atTop] (fun t ↦ 1 / lam t) := by
  obtain ⟨C, _, hC⟩ := exists_norm_splittingOp_le_div_lam hH1 hH2 hH3 hReg hC1 hC2 hC3 hC4 hSol
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  rw [Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (one_div_nonneg.mpr (hH1.lam_pos ht).le), mul_one_div]
  exact hC t ht

/-- Uniform boundedness of $m(t)v(t)$ on $[t_0, +\infty)$ under `(C1)`–`(C4)` and the upper bound
$\sup_{t \ge t_0} a(t) < +\infty$. -/
theorem exists_norm_m_smul_shdsVelocityV_le {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b a m c : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b) (hReg : LyapunovFuncReg t₀ a m c)
    (hC1 : ConditionC1 t₀ α a m c) (hC2 : ConditionC2 ρ ν t₀ lam γ α β b a m c)
    (hC3 : ConditionC3 t₀ a c) (hC4 : ConditionC4 t₀ c)
    (ha_bdd : ∃ aBar : ℝ, ∀ t ∈ Ici t₀, a t ≤ aBar)
    (hSol : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ici t₀, ‖m t • shdsVelocityV t₀ A B lam γ β x t‖ ≤ C := by
  obtain ⟨xBar, hxBar⟩ := hH2
  obtain ⟨-, ⟨Mx, hMx⟩, ⟨Mv, hMv⟩, -, -⟩ :=
    lyapunovEnergy_bounds_and_integrable hH1 hH3 hReg hC1 hC2 hC3 hC4 hSol hxBar
  obtain ⟨aBar, haBar⟩ := ha_bdd
  let C : ℝ := max Mv 0 + max aBar 0 * max Mx 0 + 1
  refine ⟨C, by dsimp only [C]; positivity, fun t ht ↦ ?_⟩
  have hid : m t • shdsVelocityV t₀ A B lam γ β x t =
      (a t • (x t - xBar) + m t • shdsVelocityV t₀ A B lam γ β x t) - a t • (x t - xBar) := by
    abel
  rw [hid]
  have htri := norm_sub_le
    (a t • (x t - xBar) + m t • shdsVelocityV t₀ A B lam γ β x t) (a t • (x t - xBar))
  rw [norm_smul, Real.norm_of_nonneg (hReg.a_pos ht).le] at htri
  have h1 : ‖a t • (x t - xBar) + m t • shdsVelocityV t₀ A B lam γ β x t‖ ≤ max Mv 0 :=
    (hMv t ht).trans (le_max_left Mv 0)
  have h2 : a t * ‖x t - xBar‖ ≤ max aBar 0 * max Mx 0 :=
    mul_le_mul ((haBar t ht).trans (le_max_left aBar 0)) ((hMx t ht).trans (le_max_left Mx 0))
      (norm_nonneg _) (le_max_right aBar 0)
  dsimp only [C]; linarith

/-- Global velocity bound $m(t)\|\dot{x}(t)\| \le C$ on $[t_0, +\infty)$ under `(C1)`–`(C5)`. -/
theorem exists_norm_derivWithin_x_le_div_m {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b a m c : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b) (hReg : LyapunovFuncReg t₀ a m c)
    (hC1 : ConditionC1 t₀ α a m c) (hC2 : ConditionC2 ρ ν t₀ lam γ α β b a m c)
    (hC3 : ConditionC3 t₀ a c) (hC4 : ConditionC4 t₀ c) (hC5 : ConditionC5 t₀ lam β a m)
    (hSol : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ici t₀, m t * ‖derivWithin x (Ici t₀) t‖ ≤ C := by
  obtain ⟨Mv_s, hMv_s_pos, hMv_s⟩ :=
    exists_norm_m_smul_shdsVelocityV_le hH1 hH2 hH3 hReg hC1 hC2 hC3 hC4 hC5.1 hSol
  obtain ⟨CT, hCT_pos, hCT⟩ :=
    exists_norm_splittingOp_le_div_lam hH1 hH2 hH3 hReg hC1 hC2 hC3 hC4 hSol
  obtain ⟨Mβ, hMβ⟩ := hC5.2
  let C : ℝ := Mv_s + CT * max Mβ 0 + 1
  refine ⟨C, by dsimp only [C]; positivity, fun t ht ↦ ?_⟩
  have hm_pos := hReg.m_pos ht
  have hβ_pos := (hH3.1 t ht).2.2
  have hid : m t • derivWithin x (Ici t₀) t =
      m t • shdsVelocityV t₀ A B lam γ β x t -
        (m t * β t) • splittingOp A B (lam t) (γ t) (x t) := by
    rw [shdsVelocityV_apply]; module
  have htri := norm_sub_le (m t • shdsVelocityV t₀ A B lam γ β x t)
    ((m t * β t) • splittingOp A B (lam t) (γ t) (x t))
  rw [← hid, norm_smul (m t) (derivWithin x (Ici t₀) t), Real.norm_of_nonneg hm_pos.le,
    norm_smul (m t * β t), Real.norm_of_nonneg (mul_pos hm_pos hβ_pos).le] at htri
  have hT_term : (m t * β t) * ‖splittingOp A B (lam t) (γ t) (x t)‖ ≤ CT * max Mβ 0 := by
    calc (m t * β t) * ‖splittingOp A B (lam t) (γ t) (x t)‖
        ≤ (m t * β t) * (CT / lam t) :=
          mul_le_mul_of_nonneg_left (hCT t ht) (mul_pos hm_pos hβ_pos).le
      _ = CT * (m t * β t / lam t) := by ring
      _ ≤ CT * max Mβ 0 :=
          mul_le_mul_of_nonneg_left ((hMβ t ht).trans (le_max_left Mβ 0)) hCT_pos.le
  have hv_term := hMv_s t ht
  dsimp only [C]; linarith

/-- Asymptotic velocity magnitude $\|\dot{x}(t)\| = \mathcal{O}(1 / m(t))$ as $t \to +\infty$ under
`(C1)`–`(C5)`. -/
theorem isBigO_deriv_x_inv_m {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b a m c : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b) (hReg : LyapunovFuncReg t₀ a m c)
    (hC1 : ConditionC1 t₀ α a m c) (hC2 : ConditionC2 ρ ν t₀ lam γ α β b a m c)
    (hC3 : ConditionC3 t₀ a c) (hC4 : ConditionC4 t₀ c) (hC5 : ConditionC5 t₀ lam β a m)
    (hSol : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x) :
    (fun t ↦ ‖deriv x t‖) =O[atTop] (fun t ↦ 1 / m t) := by
  obtain ⟨C, _, hC⟩ :=
    exists_norm_derivWithin_x_le_div_m hH1 hH2 hH3 hReg hC1 hC2 hC3 hC4 hC5 hSol
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_gt_atTop t₀] with t ht
  have hm_pos := hReg.m_pos ht.le
  rw [Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (one_div_nonneg.mpr hm_pos.le), mul_one_div, le_div_iff₀ hm_pos,
    mul_comm, ← hSol.derivWithin_eq_deriv_of_gt ht]
  exact hC t ht.le

/-- Almost-everywhere asymptotic bound
$\bigl\|\frac{d}{dt}\bigl(\lambda(t) T_{\lambda(t), \gamma(t)}(x(t))\bigr)\bigr\| \le
C \frac{\dot{m}(t)}{m(t)}$ on $[t_1, +\infty)$ for some $t_1 > t_0$ under `(C1)`–`(C7)`. -/
theorem ae_norm_deriv_lam_smul_splittingOp_bigO {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b a m c : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b) (hReg : LyapunovFuncReg t₀ a m c)
    (hC1 : ConditionC1 t₀ α a m c) (hC2 : ConditionC2 ρ ν t₀ lam γ α β b a m c)
    (hC3 : ConditionC3 t₀ a c) (hC4 : ConditionC4 t₀ c) (hC5 : ConditionC5 t₀ lam β a m)
    (hC6 : ConditionC6 t₀ γ m) (hC7 : ConditionC7 lam γ m)
    (hSol : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x) :
    ∃ t₁ > t₀, ∃ C > 0, ∀ᵐ t ∂volume.restrict (Ici t₁),
      ‖deriv (fun s ↦ lam s • splittingOp A B (lam s) (γ s) (x s)) t‖ ≤
        C * (deriv m t / m t) := by
  obtain ⟨xBar, hxBar⟩ := hH2
  obtain ⟨-, ⟨Mx, hMx⟩, -, -, -⟩ :=
    lyapunovEnergy_bounds_and_integrable hH1 hH3 hReg hC1 hC2 hC3 hC4 hSol hxBar
  obtain ⟨Cx, hCx_pos, hCx⟩ :=
    exists_norm_derivWithin_x_le_div_m hH1 ⟨xBar, hxBar⟩ hH3 hReg hC1 hC2 hC3 hC4 hC5 hSol
  obtain ⟨m'Low, _, hm'_pos, hm_bounds⟩ := hC6.deriv_m_bounds_of_gt hReg.contDiffOn_m
  obtain ⟨γLow, hγLow_pos, hγLow_le⟩ := hC6.2
  obtain ⟨Cγ, hCγ_ev⟩ := hC7.1.bound
  obtain ⟨tγ, htγ⟩ := eventually_atTop.mp hCγ_ev
  let t₁ : ℝ := max (t₀ + 1) tγ
  have ht₁_gt : t₀ < t₁ := lt_of_lt_of_le (lt_add_one t₀) (le_max_left _ _)
  have hν_pos : 0 < ν := hH1.2.1
  let Mx' : ℝ := max Mx 0
  let MB' : ℝ := ‖B xBar‖ + ν⁻¹ * Mx'
  let ΩLow : ℝ := sInf ((fun s ↦ omegaConst ρ ν (γ s)) '' Ici t₀)
  have hΩ_pos : 0 < ΩLow := hH1.sInf_omegaConst_pos
  let Cγ' : ℝ := max Cγ 0
  let C : ℝ :=
    4 * (1 / ΩLow + 4) * (ν * Cx / (γLow * m'Low)) + (2 * Mx' + 8 * ν * MB') * Cγ' + 1
  have hC_pos : 0 < C := by
    have hMx'_nn : 0 ≤ Mx' := le_max_right Mx 0
    have hMB'_nn : 0 ≤ MB' := by dsimp only [MB']; positivity
    have hCγ'_nn : 0 ≤ Cγ' := le_max_right Cγ 0
    dsimp only [C]; positivity
  refine ⟨t₁, ht₁_gt, C, hC_pos, ?_⟩
  have hsens_Ici1 : ∀ᵐ t ∂volume.restrict (Ici t₁),
      ‖deriv (fun s ↦ lam s • splittingOp A B (lam s) (γ s) (x s)) t‖ ≤
        4 * (1 / ΩLow + 4) * (ν / γ t) * ‖deriv x t‖ +
          2 * |deriv γ t| / γ t * ‖x t - xBar‖ + 8 * ν * |deriv γ t| / γ t * ‖B (x t)‖ :=
    ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr ht₁_gt.le)
      (hSol.ae_norm_deriv_lam_smul_splittingOp_le hH1 hxBar)
  filter_upwards [ae_restrict_mem measurableSet_Ici, hsens_Ici1] with t ht_Ici1 hsens
  have ht_gt : t₀ < t := lt_of_lt_of_le ht₁_gt ht_Ici1
  have ht_Ici0 : t ∈ Ici t₀ := ht_gt.le
  have hm_pos : 0 < m t := hReg.m_pos ht_Ici0
  have hdm_ge : m'Low ≤ deriv m t := (hm_bounds t ht_gt).1
  have hr_pos : 0 < deriv m t / m t := div_pos (lt_of_lt_of_le hm'_pos hdm_ge) hm_pos
  have hdx_le : ‖deriv x t‖ ≤ Cx / m t := by
    rw [← hSol.derivWithin_eq_deriv_of_gt ht_gt, le_div_iff₀ hm_pos, mul_comm]
    exact hCx t ht_Ici0
  have hinv_m_le : 1 / m t ≤ (1 / m'Low) * (deriv m t / m t) := by
    rw [show (1 / m'Low) * (deriv m t / m t) = (deriv m t / m'Low) / m t by ring]
    exact div_le_div_of_nonneg_right ((one_le_div hm'_pos).mpr hdm_ge) hm_pos.le
  have hterm1 : 4 * (1 / ΩLow + 4) * (ν / γ t) * ‖deriv x t‖ ≤
      4 * (1 / ΩLow + 4) * (ν * Cx / (γLow * m'Low)) * (deriv m t / m t) := by
    have hγ_le : ν / γ t ≤ ν / γLow :=
      div_le_div_of_nonneg_left hν_pos.le hγLow_pos (hγLow_le t ht_Ici0)
    have hv_le : (ν / γ t) * ‖deriv x t‖ ≤ (ν / γLow) * (Cx * (1 / m t)) := by
      rw [← mul_one_div Cx (m t)] at hdx_le
      exact mul_le_mul hγ_le hdx_le (norm_nonneg _) (by positivity)
    have hv_le2 : (ν / γ t) * ‖deriv x t‖ ≤
        (ν * Cx / (γLow * m'Low)) * (deriv m t / m t) := by
      calc (ν / γ t) * ‖deriv x t‖
          ≤ (ν / γLow) * (Cx * ((1 / m'Low) * (deriv m t / m t))) :=
            hv_le.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hinv_m_le hCx_pos.le) (by positivity))
        _ = (ν * Cx / (γLow * m'Low)) * (deriv m t / m t) := by ring
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left hv_le2 (by positivity : 0 ≤ 4 * (1 / ΩLow + 4))
  have hx_le : ‖x t - xBar‖ ≤ Mx' := (hMx t ht_Ici0).trans (le_max_left Mx 0)
  have hB_le : ‖B (x t)‖ ≤ MB' := by
    have htri := norm_le_norm_sub_add (B (x t)) (B xBar)
    have hlip := hH1.2.2.1.norm_sub_le hν_pos (x t) xBar
    have hm := mul_le_mul_of_nonneg_left hx_le (inv_nonneg.mpr hν_pos.le)
    dsimp only [MB']; linarith
  have hγ_bigO : |deriv γ t| / γ t ≤ Cγ' * (deriv m t / m t) := by
    have hb := htγ t (le_trans (le_max_right _ _) ht_Ici1)
    rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (hH1.gamma_pos ht_Ici0).le),
      Real.norm_of_nonneg hr_pos.le] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left Cγ 0) hr_pos.le)
  have hterm23 : 2 * |deriv γ t| / γ t * ‖x t - xBar‖ + 8 * ν * |deriv γ t| / γ t * ‖B (x t)‖ ≤
      (2 * Mx' + 8 * ν * MB') * Cγ' * (deriv m t / m t) := by
    have hrew : 2 * |deriv γ t| / γ t * ‖x t - xBar‖ + 8 * ν * |deriv γ t| / γ t * ‖B (x t)‖ =
        (2 * ‖x t - xBar‖ + 8 * ν * ‖B (x t)‖) * (|deriv γ t| / γ t) := by ring
    rw [hrew]
    have hsum_le : 2 * ‖x t - xBar‖ + 8 * ν * ‖B (x t)‖ ≤ 2 * Mx' + 8 * ν * MB' := by
      linarith [mul_le_mul_of_nonneg_left hB_le (show 0 ≤ 8 * ν by positivity)]
    have hm := mul_le_mul hsum_le hγ_bigO (div_nonneg (abs_nonneg _) (hH1.gamma_pos ht_Ici0).le)
      (by have : 0 ≤ Mx' := le_max_right Mx 0; have : 0 ≤ MB' := by dsimp [MB']; positivity
          positivity)
    linarith [show (2 * Mx' + 8 * ν * MB') * (Cγ' * (deriv m t / m t)) =
      (2 * Mx' + 8 * ν * MB') * Cγ' * (deriv m t / m t) by ring]
  have hextra : 0 ≤ 1 * (deriv m t / m t) := by linarith
  dsimp only [C]
  linarith [show (4 * (1 / ΩLow + 4) * (ν * Cx / (γLow * m'Low)) +
        (2 * Mx' + 8 * ν * MB') * Cγ' + 1) * (deriv m t / m t) =
      4 * (1 / ΩLow + 4) * (ν * Cx / (γLow * m'Low)) * (deriv m t / m t) +
        (2 * Mx' + 8 * ν * MB') * Cγ' * (deriv m t / m t) + 1 * (deriv m t / m t) by ring]

/-- Almost-everywhere asymptotic bound
$\bigl\|\frac{d}{dt} T_{\lambda(t), \gamma(t)}(x(t))\bigr\| \le
C \frac{\dot{m}(t)}{m(t)\lambda(t)}$ on $[t_1, +\infty)$ for some $t_1 > t_0$ under `(C1)`–`(C7)`.
-/
theorem ae_norm_deriv_splittingOp_le {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b a m c : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b) (hReg : LyapunovFuncReg t₀ a m c)
    (hC1 : ConditionC1 t₀ α a m c) (hC2 : ConditionC2 ρ ν t₀ lam γ α β b a m c)
    (hC3 : ConditionC3 t₀ a c) (hC4 : ConditionC4 t₀ c) (hC5 : ConditionC5 t₀ lam β a m)
    (hC6 : ConditionC6 t₀ γ m) (hC7 : ConditionC7 lam γ m)
    (hSol : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x) :
    ∃ t₁ > t₀, ∃ C > 0, ∀ᵐ t ∂volume.restrict (Ici t₁),
      ‖deriv (fun s ↦ splittingOp A B (lam s) (γ s) (x s)) t‖ ≤
        C * (deriv m t / (m t * lam t)) := by
  obtain ⟨tU, htU_gt, CU, hCU_pos, hU_ae⟩ :=
    ae_norm_deriv_lam_smul_splittingOp_bigO hH1 hH2 hH3 hReg hC1 hC2 hC3 hC4 hC5 hC6 hC7 hSol
  obtain ⟨CT, hCT_pos, hCT⟩ :=
    exists_norm_splittingOp_le_div_lam hH1 hH2 hH3 hReg hC1 hC2 hC3 hC4 hSol
  obtain ⟨m'Low, _, hm'_pos, hm_bounds⟩ := hC6.deriv_m_bounds_of_gt hReg.contDiffOn_m
  obtain ⟨Clam, hClam_ev⟩ := hC7.2.bound
  obtain ⟨tlam, htlam⟩ := eventually_atTop.mp hClam_ev
  let t₁ : ℝ := max tU tlam
  have ht₁_gt : t₀ < t₁ := lt_of_lt_of_le htU_gt (le_max_left _ _)
  let Clam' : ℝ := max Clam 0
  have hClam'_nn : 0 ≤ Clam' := le_max_right Clam 0
  let C : ℝ := CU + Clam' * CT + 1
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨t₁, ht₁_gt, C, hC_pos, ?_⟩
  let U : ℝ → H := fun s ↦ fbResidualOp A B (γ s) (x s)
  have hU_ac : IsLocallyACOnIci t₀ U := isLocallyACOnIci_fbResidualOp hH1 hH2 hSol.1
  filter_upwards [ae_restrict_mem measurableSet_Ici,
    ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr (le_max_left tU tlam)) hU_ae,
    ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr ht₁_gt.le) hU_ac.ae_hasDerivAt,
    ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr ht₁_gt.le)
      hH1.isLocallyACOnIci_lam.ae_hasDerivAt]
    with t ht_Ici1 hdU_bound hU_d hlam_d
  have ht_gt : t₀ < t := lt_of_lt_of_le ht₁_gt ht_Ici1
  have ht_Ici0 : t ∈ Ici t₀ := ht_gt.le
  have hlam_pos : 0 < lam t := hH1.lam_pos ht_Ici0
  have hm_pos : 0 < m t := hReg.m_pos ht_Ici0
  have hr_pos : 0 < deriv m t / m t :=
    div_pos (lt_of_lt_of_le hm'_pos (hm_bounds t ht_gt).1) hm_pos
  have hev_U : (fun s ↦ lam s • splittingOp A B (lam s) (γ s) (x s)) =ᶠ[𝓝 t] U := by
    filter_upwards [Ici_mem_nhds ht_gt] with s hs using
      lam_smul_splittingOp (hH1.lam_pos hs).ne' (x s)
  rw [hev_U.deriv_eq] at hdU_bound
  have hT_d : HasDerivAt (fun s ↦ splittingOp A B (lam s) (γ s) (x s))
      ((-deriv lam t / lam t ^ 2) • U t + (lam t)⁻¹ • deriv U t) t := by
    change HasDerivAt (lam⁻¹ • U)
      ((-deriv lam t / lam t ^ 2) • U t + lam⁻¹ t • deriv U t) t
    exact ((hlam_d.inv hlam_pos.ne').smul hU_d).congr_deriv (add_comm _ _)
  rw [hT_d.deriv]
  have htri := norm_add_le ((-deriv lam t / lam t ^ 2) • U t) ((lam t)⁻¹ • deriv U t)
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hlam_pos),
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le)] at htri
  have hU_norm : ‖U t‖ ≤ CT := by
    have h1 : U t = lam t • splittingOp A B (lam t) (γ t) (x t) :=
      (lam_smul_splittingOp hlam_pos.ne' (x t)).symm
    rw [h1, norm_smul, Real.norm_of_nonneg hlam_pos.le]
    exact (le_div_iff₀' hlam_pos).mp (hCT t ht_Ici0)
  have hlam_bigO : |deriv lam t| / lam t ≤ Clam' * (deriv m t / m t) := by
    have hb := htlam t (le_trans (le_max_right _ _) ht_Ici1)
    rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) hlam_pos.le),
      Real.norm_of_nonneg hr_pos.le] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left Clam 0) hr_pos.le)
  have hpart1 : (|deriv lam t| / lam t ^ 2) * ‖U t‖ ≤
      (Clam' * CT) * (deriv m t / (m t * lam t)) := by
    calc (|deriv lam t| / lam t ^ 2) * ‖U t‖
        = (1 / lam t) * ((|deriv lam t| / lam t) * ‖U t‖) := by field_simp [hlam_pos.ne']
      _ ≤ (1 / lam t) * ((Clam' * (deriv m t / m t)) * CT) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hlam_bigO hU_norm (norm_nonneg _) (mul_nonneg hClam'_nn hr_pos.le))
            (one_div_nonneg.mpr hlam_pos.le)
      _ = (Clam' * CT) * (deriv m t / (m t * lam t)) := by field_simp [hlam_pos.ne', hm_pos.ne']
  have hpart2 : (lam t)⁻¹ * ‖deriv U t‖ ≤ CU * (deriv m t / (m t * lam t)) := by
    calc (lam t)⁻¹ * ‖deriv U t‖
        ≤ (lam t)⁻¹ * (CU * (deriv m t / m t)) :=
          mul_le_mul_of_nonneg_left hdU_bound (inv_nonneg.mpr hlam_pos.le)
      _ = CU * (deriv m t / (m t * lam t)) := by field_simp [hlam_pos.ne', hm_pos.ne']
  have hextra : 0 ≤ 1 * (deriv m t / (m t * lam t)) := by
    rw [one_mul]
    exact div_nonneg (lt_of_lt_of_le hm'_pos (hm_bounds t ht_gt).1).le
      (mul_pos hm_pos hlam_pos).le
  dsimp only [C]
  linarith [show (CU + Clam' * CT + 1) * (deriv m t / (m t * lam t)) =
      CU * (deriv m t / (m t * lam t)) + (Clam' * CT) * (deriv m t / (m t * lam t)) +
        1 * (deriv m t / (m t * lam t)) by ring]

/-- Filter-asymptotic formulation (`atTop ⊓ ae volume`) of the operator time-derivative bound:
$\bigl\|\frac{d}{dt} T_{\lambda(t), \gamma(t)}(x(t))\bigr\| =
\mathcal{O}\bigl(\frac{\dot{m}(t)}{m(t)\lambda(t)}\bigr)$ almost everywhere as $t \to +\infty$
under `(C1)`–`(C7)`. -/
theorem isBigO_ae_deriv_splittingOp {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b a m c : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b) (hReg : LyapunovFuncReg t₀ a m c)
    (hC1 : ConditionC1 t₀ α a m c) (hC2 : ConditionC2 ρ ν t₀ lam γ α β b a m c)
    (hC3 : ConditionC3 t₀ a c) (hC4 : ConditionC4 t₀ c) (hC5 : ConditionC5 t₀ lam β a m)
    (hC6 : ConditionC6 t₀ γ m) (hC7 : ConditionC7 lam γ m)
    (hSol : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x) :
    (fun t ↦ ‖deriv (fun s ↦ splittingOp A B (lam s) (γ s) (x s)) t‖)
      =O[atTop ⊓ ae volume] (fun t ↦ deriv m t / (m t * lam t)) := by
  obtain ⟨t₁, ht₁_gt, C, _, hae⟩ :=
    ae_norm_deriv_splittingOp_le hH1 hH2 hH3 hReg hC1 hC2 hC3 hC4 hC5 hC6 hC7 hSol
  obtain ⟨m'Low, _, hm'_pos, hm_bounds⟩ := hC6.deriv_m_bounds_of_gt hReg.contDiffOn_m
  refine isBigO_atTop_inf_ae_of_ae_restrict_Ici (t₁ := t₁) (C := C) (fun t ht ↦ ?_) ?_
  · have ht_gt : t₀ < t := lt_of_lt_of_le ht₁_gt ht
    exact div_nonneg (lt_of_lt_of_le hm'_pos (hm_bounds t ht_gt).1).le
      (mul_pos (hReg.m_pos ht_gt.le) (hH1.lam_pos ht_gt.le)).le
  · filter_upwards [hae] with t ht
    rwa [abs_of_nonneg (norm_nonneg _)]

/-- Filter-asymptotic formulation (`atTop ⊓ ae volume`) for the unscaled operator derivative:
$\bigl\|\frac{d}{dt}\bigl(\lambda(t) T_{\lambda(t), \gamma(t)}(x(t))\bigr)\bigr\| =
\mathcal{O}\bigl(\frac{\dot{m}(t)}{m(t)}\bigr)$ almost everywhere as $t \to +\infty$. -/
theorem isBigO_ae_deriv_lam_smul_splittingOp {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b a m c : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b) (hReg : LyapunovFuncReg t₀ a m c)
    (hC1 : ConditionC1 t₀ α a m c) (hC2 : ConditionC2 ρ ν t₀ lam γ α β b a m c)
    (hC3 : ConditionC3 t₀ a c) (hC4 : ConditionC4 t₀ c) (hC5 : ConditionC5 t₀ lam β a m)
    (hC6 : ConditionC6 t₀ γ m) (hC7 : ConditionC7 lam γ m)
    (hSol : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x) :
    (fun t ↦ ‖deriv (fun s ↦ lam s • splittingOp A B (lam s) (γ s) (x s)) t‖)
      =O[atTop ⊓ ae volume] (fun t ↦ deriv m t / m t) := by
  obtain ⟨t₁, ht₁_gt, C, _, hae⟩ :=
    ae_norm_deriv_lam_smul_splittingOp_bigO hH1 hH2 hH3 hReg hC1 hC2 hC3 hC4 hC5 hC6 hC7 hSol
  obtain ⟨m'Low, _, hm'_pos, hm_bounds⟩ := hC6.deriv_m_bounds_of_gt hReg.contDiffOn_m
  refine isBigO_atTop_inf_ae_of_ae_restrict_Ici (t₁ := t₁) (C := C) (fun t ht ↦ ?_) ?_
  · have ht_gt : t₀ < t := lt_of_lt_of_le ht₁_gt ht
    exact div_nonneg (lt_of_lt_of_le hm'_pos (hm_bounds t ht_gt).1).le (hReg.m_pos ht_gt.le).le
  · filter_upwards [hae] with t ht
    rwa [abs_of_nonneg (norm_nonneg _)]

end AsymptoticMagnitudes

end Papers.arxiv_2609_02479
