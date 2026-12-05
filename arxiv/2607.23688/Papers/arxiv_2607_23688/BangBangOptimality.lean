module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohamed Akrout, Miguel Rodrigo Castellanos,
"Optimality of Bang-Bang Switching for Breaking the Chu Limit via Time-Modulated Matching",
arXiv:2607.23688 (v1), https://arxiv.org/abs/2607.23688v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.Control.Controllability.PiecewiseConstant
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2607_23688.SystemModel

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Optimality of Bang-Bang Switching and Counterexample for Unconstrained Modulation

This file formalizes Section V ("Optimality of Bang-Bang switching for inductive antenna
modulation") of Akrout and Castellanos (arXiv:2607.23688v1). It establishes how modulation
velocity $h'(t)$ shifts the effective resistance $R_{\mathrm{eff}}(t) = R_a + R_m + L_0 h'(t)$
above or below $R_a + R_m$ according to the sign of $R_{\mathrm{mod}}(t) = L_0 h'(t)$, grounds
the piecewise-constant and Bang-Bang modulation classes $\Psi$ in the canonical control carrier
`Dynamics.IsPiecewiseConstantOn`, proves that static maximum-inductance states maximize the
quality-factor excess functional $\mathcal{J}[h]$ within $\Psi$ (and over monotone trajectories
with $L_0 h'(t) \ge 0$), refutes the unconstrained maximization claim of Section V Lemma 2 via an
explicit $C^\infty$, $1$-Lipschitz, $2\pi$-periodic counterexample under all standing hypotheses,
exhibits joint non-vacuity of the full circuit model, and verifies zero energetic cost at current
zero-crossings $I(t_{\mathrm{sw}}) = 0$.

## Main declarations

- `Papers.arxiv_2607_23688.modulatedQFactor_eq_div_effectiveResistance`,
  `Papers.arxiv_2607_23688.effectiveResistance_gt_static_of_pos_modulationResistance`,
  `Papers.arxiv_2607_23688.modulatedQFactor_lt_zero_velocity_of_pos_modulationResistance`,
  `Papers.arxiv_2607_23688.modulatedQFactor_gt_zero_velocity_of_neg_modulationResistance`:
  representation $Q(t, h) = N(h(t)) / R_{\mathrm{eff}}(t)$, strict quality-factor suppression when
  $R_{\mathrm{mod}}(t) > 0$, and strict quality-factor amplification when $R_{\mathrm{mod}}(t) < 0$
  with $R_{\mathrm{eff}}(t) > 0$.
- `Papers.arxiv_2607_23688.staticMaxQFactor`,
  `Papers.arxiv_2607_23688.staticMaxExcessFunctional`: physical static-state quality-factor
  ceiling $Q_{\max} = \omega (L_a + L_0 (1 + h_{\max})) / (R_a + R_m)$ and the corresponding
  period-scaled excess functional ceiling $T_0 (Q_{\max} - Q_{\mathrm{Chu}})$.
- `Papers.arxiv_2607_23688.IsPiecewiseConstantOn`, `Papers.arxiv_2607_23688.IsBangBangOn`,
  `Papers.arxiv_2607_23688.IsPiecewiseConstantOn.exists_finset_deriv_eq_zero`,
  `Papers.arxiv_2607_23688.IsPiecewiseConstantOn.intervalIntegrable_modulatedQFactor`:
  the class $\Psi$ defined via `Dynamics.IsPiecewiseConstantOn`, two-state Bang-Bang switching
  profiles between $h_{\min}$ and $h_{\max}$, vanishing of `deriv h` off a finite set, interval
  integrability of $Q(t, h)$ for $h \in \Psi$, and concrete inhabitants
  `Papers.arxiv_2607_23688.isPiecewiseConstantOn_const`,
  `Papers.arxiv_2607_23688.isBangBangOn_const_max`,
  `Papers.arxiv_2607_23688.isBangBangOn_const_min`, and
  `Papers.arxiv_2607_23688.isBangBangOn_singleSwitch`.
- `Papers.arxiv_2607_23688.modulationResistance_const`,
  `Papers.arxiv_2607_23688.effectiveResistance_const`,
  `Papers.arxiv_2607_23688.modulatedQFactor_const_max`,
  `Papers.arxiv_2607_23688.excessFunctional_const_max`: vanishing of $R_{\mathrm{mod}}$ and
  evaluation of $R_{\mathrm{eff}}$, $Q$, and $\mathcal{J}$ on static states.
- `Papers.arxiv_2607_23688.IsPiecewiseConstantOn.excessFunctional_le_const_max`: optimality of
  the static maximum-inductance profile $t \mapsto h_{\max}$ within the piecewise-constant class
  $\Psi$.
- `Papers.arxiv_2607_23688.modulatedQFactor_le_staticMaxQFactor`,
  `Papers.arxiv_2607_23688.modulatedQFactor_lt_staticMaxQFactor_of_pos_deriv`,
  `Papers.arxiv_2607_23688.excessFunctional_le_const_max`: auxiliary diagnostic upper bounds
  under the extra non-physical monotonicity assumption $0 \le L_0 h'(t)$.
- `Papers.arxiv_2607_23688.not_piecewiseConstant_maximizes_excessFunctional`,
  `Papers.arxiv_2607_23688.not_exists_piecewiseConstant_maximizer_on_admissible`,
  `Papers.arxiv_2607_23688.chuModulatedSystem_nonvacuous`: Case-2 disproof of the unconstrained
  piecewise-constant optimality claim of Section V Lemma 2 under all standing hypotheses using
  $h(t) = \frac{4}{5}\cos t$ on $[0, 2\pi]$, together with joint non-vacuity of the full Chu
  circuit model.
- `Papers.arxiv_2607_23688.instantaneousModulationPower_eq_zero_of_current_zero`,
  `Papers.arxiv_2607_23688.realModulationPower_eq_zero_of_current_zero`,
  `Papers.arxiv_2607_23688.totalPower_eq_zero_of_current_zero`,
  `Papers.arxiv_2607_23688.storedEnergyTotal_eq_zero_of_current_zero`: zero energetic cost of
  switching at current zero-crossings $I(t_{\mathrm{sw}}) = 0$.

## Source correspondence

- Section V, lines 222–232:
  `Papers.arxiv_2607_23688.modulatedQFactor_eq_div_effectiveResistance`,
  `Papers.arxiv_2607_23688.effectiveResistance_gt_static_of_pos_modulationResistance`,
  `Papers.arxiv_2607_23688.modulatedQFactor_lt_zero_velocity_of_pos_modulationResistance`,
  `Papers.arxiv_2607_23688.modulatedQFactor_gt_zero_velocity_of_neg_modulationResistance`.
- Section V, Lemma 2 and proof, lines 233–238:
  `Papers.arxiv_2607_23688.IsPiecewiseConstantOn`, `Papers.arxiv_2607_23688.IsBangBangOn`,
  `Papers.arxiv_2607_23688.IsPiecewiseConstantOn.exists_finset_deriv_eq_zero`,
  `Papers.arxiv_2607_23688.IsPiecewiseConstantOn.intervalIntegrable_modulatedQFactor`,
  `Papers.arxiv_2607_23688.staticMaxQFactor`,
  `Papers.arxiv_2607_23688.staticMaxExcessFunctional`,
  `Papers.arxiv_2607_23688.IsPiecewiseConstantOn.excessFunctional_le_const_max`,
  `Papers.arxiv_2607_23688.modulatedQFactor_le_staticMaxQFactor` (auxiliary diagnostic),
  `Papers.arxiv_2607_23688.modulatedQFactor_lt_staticMaxQFactor_of_pos_deriv` (auxiliary),
  `Papers.arxiv_2607_23688.excessFunctional_le_const_max` (auxiliary diagnostic),
  `Papers.arxiv_2607_23688.not_piecewiseConstant_maximizes_excessFunctional` (Case-2 disproof),
  `Papers.arxiv_2607_23688.not_exists_piecewiseConstant_maximizer_on_admissible`,
  `Papers.arxiv_2607_23688.chuModulatedSystem_nonvacuous`.
- Section V, functional bifurcation bullets, lines 241–248:
  `Papers.arxiv_2607_23688.modulationResistance_const`,
  `Papers.arxiv_2607_23688.effectiveResistance_const`,
  `Papers.arxiv_2607_23688.modulatedQFactor_const_max`,
  `Papers.arxiv_2607_23688.excessFunctional_const_max`,
  `Papers.arxiv_2607_23688.instantaneousModulationPower_eq_zero_of_current_zero`,
  `Papers.arxiv_2607_23688.realModulationPower_eq_zero_of_current_zero`,
  `Papers.arxiv_2607_23688.totalPower_eq_zero_of_current_zero`,
  `Papers.arxiv_2607_23688.storedEnergyTotal_eq_zero_of_current_zero`.

## Formalization Notes

- In Section V, Lemma 2 (`main_arxiv.tex` lines 233–234 of `arXiv:2607.23688v1`), the paper
  claims that $\mathcal{J}[h]$ is maximized when $h(t)$ belongs to the class $\Psi$ of
  piecewise-constant functions. While every bounded $g \in \Psi$ satisfies $\mathcal{J}[g] \le
  \mathcal{J}[\mathrm{const}\,h_{\max}] = T_0 (Q_{\max} - Q_{\mathrm{Chu}})$
  (`Papers.arxiv_2607_23688.IsPiecewiseConstantOn.excessFunctional_le_const_max`), the printed
  proof accounts only for $h'(t) > 0$ (where $R_{\mathrm{mod}}(t) > 0$ decreases $Q(t, h)$) and
  omits negative modulation velocity $h'(t) < 0$, where $R_{\mathrm{mod}}(t) = L_0 h'(t) < 0$
  lowers $R_{\mathrm{eff}}(t)$ below $R_a + R_m$ while keeping $R_{\mathrm{eff}}(t) > 0$ and
  total power nonnegative
  (`Papers.arxiv_2607_23688.modulatedQFactor_gt_zero_velocity_of_neg_modulationResistance`).
  Consequently, on $\omega = 1$, $L_a = 10$, $L_0 = 1$, $R_a = 9/10$, $R_m = 1/10$,
  $Q_{\mathrm{Chu}} = 100/9$, $T_0 = 2\pi$, and $[-1, 1]$, the $C^\infty$, $1$-Lipschitz,
  $2\pi$-periodic trajectory $h(t) = \frac{4}{5}\cos t$ satisfies all standing admissibility
  and nonnegativity hypotheses and achieves $\mathcal{J}[g] < \mathcal{J}[h]$ for every
  piecewise-constant $g \in \Psi$ taking values in $[-1, 1]$
  (`Papers.arxiv_2607_23688.not_piecewiseConstant_maximizes_excessFunctional`,
  `Papers.arxiv_2607_23688.not_exists_piecewiseConstant_maximizer_on_admissible`). The
  auxiliary bounds `Papers.arxiv_2607_23688.modulatedQFactor_le_staticMaxQFactor`,
  `Papers.arxiv_2607_23688.modulatedQFactor_lt_staticMaxQFactor_of_pos_deriv`, and
  `Papers.arxiv_2607_23688.excessFunctional_le_const_max` require the extra non-physical
  monotonicity assumption $0 \le L_0 h'(t)$.
-/

public section

namespace Papers.arxiv_2607_23688

/-! ### Effective Resistance and Smooth Modulation Velocity Penalty -/

/-- The power-dissipation denominator $D(h'(t))$ of the modulated quality factor coincides with
the total effective resistance $R_{\mathrm{eff}}(t) = R_a + R_m + L_0 h'(t)$. -/
theorem modulationDenominator_eq_effectiveResistance
    (R_a R_m L₀ : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    modulationDenominator R_a R_m L₀ (deriv h t) = effectiveResistance R_a R_m L₀ h t := by
  rw [modulationDenominator_def, effectiveResistance_eq]

/-- The modulated quality factor $Q(t, h)$ is the ratio of the energy-storage numerator $N(h(t))$
to the total effective resistance $R_{\mathrm{eff}}(t) = R_a + R_m + R_{\mathrm{mod}}(t)$. -/
theorem modulatedQFactor_eq_div_effectiveResistance
    (ω L_a L₀ R_a R_m : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    modulatedQFactor ω L_a L₀ R_a R_m h t =
      modulationNumerator ω L_a L₀ (h t) / effectiveResistance R_a R_m L₀ h t := by
  rw [modulatedQFactor_def, modulationDenominator_eq_effectiveResistance]

/-- Whenever the modulation resistance $R_{\mathrm{mod}}(t) = L_0 h'(t)$ is strictly positive, the
total effective resistance $R_{\mathrm{eff}}(t)$ strictly exceeds its static physical minimum
$R_a + R_m$. -/
theorem effectiveResistance_gt_static_of_pos_modulationResistance
    (R_a R_m : ℝ) {L₀ : ℝ} {h : ℝ → ℝ} {t : ℝ}
    (hRmod : 0 < modulationResistance L₀ h t) :
    R_a + R_m < effectiveResistance R_a R_m L₀ h t := by
  rw [effectiveResistance_def]
  linarith

/-- Whenever the modulation resistance $R_{\mathrm{mod}}(t) = L_0 h'(t)$ is nonnegative, the total
effective resistance $R_{\mathrm{eff}}(t)$ is at least its static physical minimum $R_a + R_m$. -/
theorem static_le_effectiveResistance_of_nonneg_modulationResistance
    (R_a R_m : ℝ) {L₀ : ℝ} {h : ℝ → ℝ} {t : ℝ}
    (hRmod : 0 ≤ modulationResistance L₀ h t) :
    R_a + R_m ≤ effectiveResistance R_a R_m L₀ h t := by
  rw [effectiveResistance_def]
  linarith

/-- A strictly positive modulation resistance $R_{\mathrm{mod}}(t) > 0$ strictly suppresses the
instantaneous quality factor $Q(t, h)$ below its zero-velocity value
$N(h(t)) / (R_a + R_m)$ at the same modulation level $h(t)$. -/
theorem modulatedQFactor_lt_zero_velocity_of_pos_modulationResistance
    {ω L_a L₀ R_a R_m : ℝ} {h : ℝ → ℝ} {t : ℝ}
    (hN : 0 < modulationNumerator ω L_a L₀ (h t))
    (hR : 0 < R_a + R_m)
    (hRmod : 0 < modulationResistance L₀ h t) :
    modulatedQFactor ω L_a L₀ R_a R_m h t <
      modulationNumerator ω L_a L₀ (h t) / (R_a + R_m) := by
  rw [modulatedQFactor_eq_div_effectiveResistance]
  exact div_lt_div_of_pos_left hN hR
    (effectiveResistance_gt_static_of_pos_modulationResistance R_a R_m hRmod)

/-- A strictly negative modulation resistance $R_{\mathrm{mod}}(t) < 0$ with positive effective
resistance $R_{\mathrm{eff}}(t) = R_a + R_m + L_0 h'(t) > 0$ strictly amplifies the instantaneous
quality factor $Q(t, h)$ above its zero-velocity value $N(h(t)) / (R_a + R_m)$ at the same
modulation level $h(t)$. -/
theorem modulatedQFactor_gt_zero_velocity_of_neg_modulationResistance
    {ω L_a L₀ R_a R_m : ℝ} {h : ℝ → ℝ} {t : ℝ}
    (hN : 0 < modulationNumerator ω L_a L₀ (h t))
    (hReff : 0 < effectiveResistance R_a R_m L₀ h t)
    (hRmod : modulationResistance L₀ h t < 0) :
    modulationNumerator ω L_a L₀ (h t) / (R_a + R_m) <
      modulatedQFactor ω L_a L₀ R_a R_m h t := by
  rw [modulatedQFactor_eq_div_effectiveResistance]
  have hlt : effectiveResistance R_a R_m L₀ h t < R_a + R_m := by
    rw [effectiveResistance_def]
    linarith
  exact div_lt_div_of_pos_left hN hReff hlt

/-! ### Static-State Quality-Factor Ceiling and Piecewise-Constant / Bang-Bang Class $\Psi$ -/

/-- Physical static-state quality-factor ceiling
$Q_{\max} = \omega (L_a + L_0 (1 + h_{\max})) / (R_a + R_m)$ achieved when the matching inductor
is held at its maximum modulation state $h(t) = h_{\max}$ with zero velocity $h'(t) = 0$. -/
noncomputable def staticMaxQFactor (ω L_a L₀ R_a R_m h_max : ℝ) : ℝ :=
  (ω * (L_a + L₀ * (1 + h_max))) / (R_a + R_m)

/-- Unfolding equation for `staticMaxQFactor`. -/
theorem staticMaxQFactor_def (ω L_a L₀ R_a R_m h_max : ℝ) :
    staticMaxQFactor ω L_a L₀ R_a R_m h_max =
      (ω * (L_a + L₀ * (1 + h_max))) / (R_a + R_m) := by
  rfl

@[simp, grind =]
theorem staticMaxQFactor_zero_freq (L_a L₀ R_a R_m h_max : ℝ) :
    staticMaxQFactor 0 L_a L₀ R_a R_m h_max = 0 := by
  simp [staticMaxQFactor]

/-- Static-state upper ceiling $T_0 (Q_{\max} - Q_{\mathrm{Chu}})$ on the quality-factor excess
functional $\mathcal{J}[h]$ over a modulation period of duration $T_0$. -/
noncomputable def staticMaxExcessFunctional (ω L_a L₀ R_a R_m Q_Chu h_max T₀ : ℝ) : ℝ :=
  T₀ * (staticMaxQFactor ω L_a L₀ R_a R_m h_max - Q_Chu)

/-- Unfolding equation for `staticMaxExcessFunctional`. -/
theorem staticMaxExcessFunctional_def (ω L_a L₀ R_a R_m Q_Chu h_max T₀ : ℝ) :
    staticMaxExcessFunctional ω L_a L₀ R_a R_m Q_Chu h_max T₀ =
      T₀ * (staticMaxQFactor ω L_a L₀ R_a R_m h_max - Q_Chu) := by
  rfl

@[simp, grind =]
theorem staticMaxExcessFunctional_zero_period (ω L_a L₀ R_a R_m Q_Chu h_max : ℝ) :
    staticMaxExcessFunctional ω L_a L₀ R_a R_m Q_Chu h_max 0 = 0 := by
  simp [staticMaxExcessFunctional]

/-- A modulation waveform $h : \mathbb{R} \to \mathbb{R}$ belongs to the piecewise-constant class
$\Psi$ on $[a, b]$ if it is locally constant on $(a, b)$ outside a finite set of switching
instants, matching `Dynamics.IsPiecewiseConstantOn`. -/
def IsPiecewiseConstantOn (h : ℝ → ℝ) (a b : ℝ) : Prop :=
  Dynamics.IsPiecewiseConstantOn h a b

/-- Unfolding equation for `IsPiecewiseConstantOn`. -/
theorem isPiecewiseConstantOn_def (h : ℝ → ℝ) (a b : ℝ) :
    IsPiecewiseConstantOn h a b = Dynamics.IsPiecewiseConstantOn h a b := by
  rfl

@[simp, grind =]
theorem isPiecewiseConstantOn_iff (h : ℝ → ℝ) (a b : ℝ) :
    IsPiecewiseConstantOn h a b ↔ Dynamics.IsPiecewiseConstantOn h a b := by
  rfl

/-- Every piecewise-constant modulation waveform on $(a, b)$ has zero derivative at every
interior point outside a finite set of switching instants. -/
theorem IsPiecewiseConstantOn.exists_finset_deriv_eq_zero
    {h : ℝ → ℝ} {a b : ℝ} (hh : IsPiecewiseConstantOn h a b) :
    ∃ S : Finset ℝ, ∀ t ∈ Set.Ioo a b, t ∉ S → deriv h t = 0 := by
  obtain ⟨P, hP⟩ :=
    (Dynamics.isPiecewiseConstantOn_iff).mp ((isPiecewiseConstantOn_iff h a b).mp hh)
  refine ⟨P, fun t ht htP ↦ ?_⟩
  exact ((hP t ⟨ht, htP⟩).hasDerivAt_iff.mpr (hasDerivAt_const t (h t))).deriv

/-- The modulated quality factor $Q(t, h)$ of any piecewise-constant waveform $h \in \Psi$ on
$[a, b]$ ($a \le b$) is interval integrable on $[a, b]$. -/
theorem IsPiecewiseConstantOn.intervalIntegrable_modulatedQFactor
    {h : ℝ → ℝ} {a b : ℝ} (hh : IsPiecewiseConstantOn h a b) (hab : a ≤ b)
    (ω L_a L₀ R_a R_m : ℝ) :
    IntervalIntegrable (modulatedQFactor ω L_a L₀ R_a R_m h) MeasureTheory.volume a b := by
  obtain ⟨S, hS⟩ := hh.exists_finset_deriv_eq_zero
  let F : ℝ → ℝ → ℝ := fun _ v ↦ modulationNumerator ω L_a L₀ v / (R_a + R_m)
  have hF : ∀ v : ℝ, ContinuousOn (fun s ↦ F s v) (Set.Icc a b) := fun _ ↦ continuousOn_const
  have hF_int : IntervalIntegrable (fun s ↦ F s (h s)) MeasureTheory.volume a b :=
    Dynamics.IsPiecewiseConstantOn.intervalIntegrable
      ((isPiecewiseConstantOn_iff h a b).mp hh) hab hF
  have hnull : MeasureTheory.volume ((S : Set ℝ) ∪ ({a, b} : Set ℝ)) = 0 :=
    ((S.finite_toSet.union (Set.toFinite ({a, b} : Set ℝ))).countable).measure_zero
      MeasureTheory.volume
  have h_not_mem : ∀ᵐ s ∂MeasureTheory.volume, s ∉ ((S : Set ℝ) ∪ ({a, b} : Set ℝ)) := by
    rw [MeasureTheory.ae_iff]
    simp only [not_not]
    exact hnull
  have h_ae : (fun s ↦ F s (h s)) =ᵐ[MeasureTheory.volume.restrict (Set.uIoc a b)]
      modulatedQFactor ω L_a L₀ R_a R_m h := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc,
      MeasureTheory.ae_restrict_of_ae h_not_mem] with s hs_uIoc hs_not
    rw [Set.uIoc_of_le hab] at hs_uIoc
    have hne_b : s ≠ b := fun hsb ↦ hs_not (Or.inr (by simp [hsb]))
    have hs_Ioo : s ∈ Set.Ioo a b := ⟨hs_uIoc.1, lt_of_le_of_ne hs_uIoc.2 hne_b⟩
    have hs_not_S : s ∉ S := fun hsS ↦ hs_not (Or.inl hsS)
    have hderiv : deriv h s = 0 := hS s hs_Ioo hs_not_S
    dsimp only [F]
    rw [modulatedQFactor_def, modulationDenominator_def, hderiv, mul_zero, add_zero]
  exact hF_int.congr_ae h_ae

/-- A modulation waveform $h : \mathbb{R} \to \mathbb{R}$ is a Bang-Bang switching profile between
discrete extrema $h_{\min}$ and $h_{\max}$ on $[a, b]$ if it takes values in
$\{h_{\min}, h_{\max}\}$ throughout $[a, b]$ and is piecewise constant on $[a, b]$. -/
def IsBangBangOn (h : ℝ → ℝ) (h_min h_max a b : ℝ) : Prop :=
  (∀ t ∈ Set.Icc a b, h t = h_min ∨ h t = h_max) ∧ IsPiecewiseConstantOn h a b

/-- Unfolding equation for `IsBangBangOn`. -/
theorem isBangBangOn_def (h : ℝ → ℝ) (h_min h_max a b : ℝ) :
    IsBangBangOn h h_min h_max a b =
      ((∀ t ∈ Set.Icc a b, h t = h_min ∨ h t = h_max) ∧ IsPiecewiseConstantOn h a b) := by
  rfl

@[simp, grind =]
theorem isBangBangOn_iff (h : ℝ → ℝ) (h_min h_max a b : ℝ) :
    IsBangBangOn h h_min h_max a b ↔
      (∀ t ∈ Set.Icc a b, h t = h_min ∨ h t = h_max) ∧ IsPiecewiseConstantOn h a b := by
  rfl

/-- Every Bang-Bang switching profile on $[a, b]$ belongs to the piecewise-constant modulation
class $\Psi$ on $[a, b]$. -/
theorem IsBangBangOn.isPiecewiseConstantOn {h : ℝ → ℝ} {h_min h_max a b : ℝ}
    (hh : IsBangBangOn h h_min h_max a b) :
    IsPiecewiseConstantOn h a b :=
  hh.2

/-- Every constant function $t \mapsto c$ is piecewise constant on $[a, b]$ (with empty switching
set $S = \emptyset$). -/
theorem isPiecewiseConstantOn_const (c a b : ℝ) :
    IsPiecewiseConstantOn (fun _ ↦ c) a b :=
  Dynamics.isPiecewiseConstantOn_const c a b

/-- The steady maximum-inductance profile $t \mapsto h_{\max}$ is a Bang-Bang modulation function
on $[a, b]$. -/
theorem isBangBangOn_const_max (h_min h_max a b : ℝ) :
    IsBangBangOn (fun _ ↦ h_max) h_min h_max a b :=
  ⟨fun _ _ ↦ Or.inr rfl, isPiecewiseConstantOn_const h_max a b⟩

/-- The steady minimum-inductance profile $t \mapsto h_{\min}$ is a Bang-Bang modulation function
on $[a, b]$. -/
theorem isBangBangOn_const_min (h_min h_max a b : ℝ) :
    IsBangBangOn (fun _ ↦ h_min) h_min h_max a b :=
  ⟨fun _ _ ↦ Or.inl rfl, isPiecewiseConstantOn_const h_min a b⟩

/-- A single-switch step waveform transitioning from $h_{\min}$ to $h_{\max}$ at switching instant
$t_{\mathrm{sw}}$ is a Bang-Bang modulation profile on $[a, b]$ with switching set
$S = \{t_{\mathrm{sw}}\}$. -/
theorem isBangBangOn_singleSwitch (h_min h_max t_sw a b : ℝ) :
    IsBangBangOn (fun t ↦ if t < t_sw then h_min else h_max) h_min h_max a b := by
  refine ⟨fun t _ ↦ ?_, ?_⟩
  · by_cases hlt : t < t_sw
    · simp [hlt]
    · simp [hlt]
  · rw [isPiecewiseConstantOn_iff, Dynamics.isPiecewiseConstantOn_iff]
    refine ⟨{t_sw}, fun t ht ↦ ?_⟩
    have hne : t ≠ t_sw := by simpa using ht.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · filter_upwards [Iio_mem_nhds hlt] with s (hs : s < t_sw)
      simp [hlt, hs]
    · filter_upwards [Ioi_mem_nhds hgt] with s (hs : t_sw < s)
      simp [not_lt_of_gt hgt, not_lt_of_gt hs]

/-! ### Static-State Evaluation of Resistance, Quality Factor, and Excess Functional -/

/-- During any static state $h(t) = c$, the modulation velocity $h'(t)$ vanishes and the modulation
resistance $R_{\mathrm{mod}}(t) = L_0 h'(t)$ is zero. -/
@[simp]
theorem modulationResistance_const (L₀ c t : ℝ) :
    modulationResistance L₀ (fun _ ↦ c) t = 0 := by
  rw [modulationResistance_def, deriv_const, mul_zero]

/-- During any static state $h(t) = c$, the total effective resistance reduces to its physical
minimum $R_{\mathrm{eff}}(t) = R_a + R_m$. -/
@[simp]
theorem effectiveResistance_const (R_a R_m L₀ c t : ℝ) :
    effectiveResistance R_a R_m L₀ (fun _ ↦ c) t = R_a + R_m := by
  rw [effectiveResistance_def, modulationResistance_const, add_zero]

/-- In the static maximum-inductance state $h(t) = h_{\max}$, the modulated quality factor
$Q(t, h)$ equals the static-state ceiling `staticMaxQFactor`. -/
@[simp]
theorem modulatedQFactor_const_max (ω L_a L₀ R_a R_m h_max t : ℝ) :
    modulatedQFactor ω L_a L₀ R_a R_m (fun _ ↦ h_max) t =
      staticMaxQFactor ω L_a L₀ R_a R_m h_max := by
  rw [modulatedQFactor_eq, deriv_const, mul_zero, add_zero, staticMaxQFactor_def]

/-- In the static maximum-inductance state $h(t) = h_{\max}$, the quality-factor excess functional
$\mathcal{J}[h]$ over $[0, T_0]$ evaluates to `staticMaxExcessFunctional`. -/
theorem excessFunctional_const_max (ω L_a L₀ R_a R_m Q_Chu h_max T₀ : ℝ) :
    excessFunctional ω L_a L₀ R_a R_m Q_Chu (fun _ ↦ h_max) T₀ =
      staticMaxExcessFunctional ω L_a L₀ R_a R_m Q_Chu h_max T₀ := by
  rw [excessFunctional_def, staticMaxExcessFunctional_def]
  simp only [modulatedQFactor_const_max, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-! ### Auxiliary Monotone Bounds and Optimality Within Piecewise-Constant Class $\Psi$ -/

/-- Auxiliary diagnostic pointwise upper bound on the modulated quality factor under the extra
monotonicity assumption $0 \le L_0 h'(t)$: when $h(t) \le h_{\max}$ and $L_0 h'(t) \ge 0$, the
instantaneous quality factor $Q(t, h)$ is bounded above by the static maximum quality factor
$Q_{\max}$. Without $0 \le L_0 h'(t)$, this pointwise ceiling can be violated. -/
theorem modulatedQFactor_le_staticMaxQFactor
    {ω L_a L₀ R_a R_m h_max : ℝ} {h : ℝ → ℝ} {t : ℝ}
    (hω : 0 ≤ ω) (hL₀ : 0 ≤ L₀) (hL : 0 ≤ L_a + L₀ * (1 + h t))
    (hh : h t ≤ h_max) (hR : 0 < R_a + R_m) (hRmod : 0 ≤ L₀ * deriv h t) :
    modulatedQFactor ω L_a L₀ R_a R_m h t ≤ staticMaxQFactor ω L_a L₀ R_a R_m h_max := by
  rw [modulatedQFactor_eq, staticMaxQFactor_def]
  have hnum : ω * (L_a + L₀ * (1 + h t)) ≤ ω * (L_a + L₀ * (1 + h_max)) := by
    apply mul_le_mul_of_nonneg_left _ hω
    linarith [mul_le_mul_of_nonneg_left (by linarith : 1 + h t ≤ 1 + h_max) hL₀]
  have hden : R_a + R_m ≤ R_a + R_m + L₀ * deriv h t := by linarith
  have hnum_nonneg : 0 ≤ ω * (L_a + L₀ * (1 + h t)) := mul_nonneg hω hL
  calc
    (ω * (L_a + L₀ * (1 + h t))) / (R_a + R_m + L₀ * deriv h t)
        ≤ (ω * (L_a + L₀ * (1 + h t))) / (R_a + R_m) :=
      div_le_div_of_nonneg_left hnum_nonneg hR hden
    _ ≤ (ω * (L_a + L₀ * (1 + h_max))) / (R_a + R_m) :=
      div_le_div_of_nonneg_right hnum (le_of_lt hR)

/-- Auxiliary diagnostic strict suboptimality lemma for positive-velocity modulation: whenever the
stored-energy numerator $\omega (L_a + L_0 (1 + h(t)))$ is positive, $h(t) \le h_{\max}$, and
$L_0 h'(t) > 0$, the instantaneous quality factor $Q(t, h)$ is strictly smaller than the static
maximum $Q_{\max}$. -/
theorem modulatedQFactor_lt_staticMaxQFactor_of_pos_deriv
    {ω L_a L₀ R_a R_m h_max : ℝ} {h : ℝ → ℝ} {t : ℝ}
    (hN : 0 < ω * (L_a + L₀ * (1 + h t)))
    (hω : 0 ≤ ω) (hL₀ : 0 ≤ L₀) (hh : h t ≤ h_max)
    (hR : 0 < R_a + R_m) (hRmod : 0 < L₀ * deriv h t) :
    modulatedQFactor ω L_a L₀ R_a R_m h t < staticMaxQFactor ω L_a L₀ R_a R_m h_max := by
  rw [modulatedQFactor_eq, staticMaxQFactor_def]
  have hnum : ω * (L_a + L₀ * (1 + h t)) ≤ ω * (L_a + L₀ * (1 + h_max)) := by
    apply mul_le_mul_of_nonneg_left _ hω
    linarith [mul_le_mul_of_nonneg_left (by linarith : 1 + h t ≤ 1 + h_max) hL₀]
  have hden : R_a + R_m < R_a + R_m + L₀ * deriv h t := by linarith
  calc
    (ω * (L_a + L₀ * (1 + h t))) / (R_a + R_m + L₀ * deriv h t)
        < (ω * (L_a + L₀ * (1 + h t))) / (R_a + R_m) :=
      div_lt_div_of_pos_left hN hR hden
    _ ≤ (ω * (L_a + L₀ * (1 + h_max))) / (R_a + R_m) :=
      div_le_div_of_nonneg_right hnum (le_of_lt hR)

/-- Auxiliary diagnostic integral upper bound on the excess functional $\mathcal{J}$ under the
extra non-physical monotonicity hypothesis $0 \le L_0 h'(t)$ throughout $[0, T_0]$: for any
trajectory $h$ on $[0, T_0]$ satisfying $h(t) \le h_{\max}$ and $L_0 h'(t) \ge 0$ everywhere on
$[0, T_0]$, $\mathcal{J}[h] \le \mathcal{J}[\mathrm{const}\,h_{\max}]$. This bound fails for
general smooth periodic trajectories when $L_0 h'(t) < 0$ is permitted. -/
theorem excessFunctional_le_const_max
    {ω L_a L₀ R_a R_m Q_Chu h_max T₀ : ℝ} {h : ℝ → ℝ}
    (hT₀ : 0 ≤ T₀) (hω : 0 ≤ ω) (hL₀ : 0 ≤ L₀) (hR : 0 < R_a + R_m)
    (hint : IntervalIntegrable (modulatedQFactor ω L_a L₀ R_a R_m h)
      MeasureTheory.volume 0 T₀)
    (hL : ∀ t ∈ Set.Icc 0 T₀, 0 ≤ L_a + L₀ * (1 + h t))
    (hh : ∀ t ∈ Set.Icc 0 T₀, h t ≤ h_max)
    (hRmod : ∀ t ∈ Set.Icc 0 T₀, 0 ≤ L₀ * deriv h t) :
    excessFunctional ω L_a L₀ R_a R_m Q_Chu h T₀ ≤
      excessFunctional ω L_a L₀ R_a R_m Q_Chu (fun _ ↦ h_max) T₀ := by
  rw [excessFunctional_def, excessFunctional_def]
  apply intervalIntegral.integral_mono_on hT₀
  · exact hint.sub intervalIntegrable_const
  · simp only [modulatedQFactor_const_max]
    exact intervalIntegrable_const
  · intro t ht
    rw [modulatedQFactor_const_max]
    exact sub_le_sub_right
      (modulatedQFactor_le_staticMaxQFactor hω hL₀ (hL t ht) (hh t ht) hR (hRmod t ht))
      Q_Chu

/-- Within the piecewise-constant modulation class $\Psi$, any trajectory $h \in \Psi$ on $[0, T_0]$
satisfying $0 \le L_a + L_0 (1 + h(t))$ and $h(t) \le h_{\max}$ achieves at most the static
maximum excess functional $\mathcal{J}[\mathrm{const}\,h_{\max}]$. -/
theorem IsPiecewiseConstantOn.excessFunctional_le_const_max
    {ω L_a L₀ R_a R_m Q_Chu h_max T₀ : ℝ} {h : ℝ → ℝ}
    (hh_pwc : IsPiecewiseConstantOn h 0 T₀)
    (hT₀ : 0 ≤ T₀) (hω : 0 ≤ ω) (hL₀ : 0 ≤ L₀) (hR : 0 < R_a + R_m)
    (hL : ∀ t ∈ Set.Icc 0 T₀, 0 ≤ L_a + L₀ * (1 + h t))
    (hh : ∀ t ∈ Set.Icc 0 T₀, h t ≤ h_max) :
    excessFunctional ω L_a L₀ R_a R_m Q_Chu h T₀ ≤
      excessFunctional ω L_a L₀ R_a R_m Q_Chu (fun _ ↦ h_max) T₀ := by
  obtain ⟨S, hS⟩ := hh_pwc.exists_finset_deriv_eq_zero
  have hint : IntervalIntegrable (modulatedQFactor ω L_a L₀ R_a R_m h)
      MeasureTheory.volume 0 T₀ :=
    hh_pwc.intervalIntegrable_modulatedQFactor hT₀ ω L_a L₀ R_a R_m
  have hnull : MeasureTheory.volume ((S : Set ℝ) ∪ ({0, T₀} : Set ℝ)) = 0 :=
    ((S.finite_toSet.union (Set.toFinite ({0, T₀} : Set ℝ))).countable).measure_zero
      MeasureTheory.volume
  have h_not_mem : ∀ᵐ s ∂MeasureTheory.volume, s ∉ ((S : Set ℝ) ∪ ({0, T₀} : Set ℝ)) := by
    rw [MeasureTheory.ae_iff]
    simp only [not_not]
    exact hnull
  rw [excessFunctional_def, excessFunctional_def]
  apply intervalIntegral.integral_mono_ae_restrict hT₀ (hint.sub intervalIntegrable_const)
  · simp only [modulatedQFactor_const_max]
    exact intervalIntegrable_const
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc,
      MeasureTheory.ae_restrict_of_ae h_not_mem] with s hs_Icc hs_not
    have hne_zero : s ≠ 0 := fun hs0 ↦ hs_not (Or.inr (by simp [hs0]))
    have hne_T₀ : s ≠ T₀ := fun hsT ↦ hs_not (Or.inr (by simp [hsT]))
    have hs_Ioo : s ∈ Set.Ioo 0 T₀ :=
      ⟨lt_of_le_of_ne hs_Icc.1 hne_zero.symm, lt_of_le_of_ne hs_Icc.2 hne_T₀⟩
    have hderiv : deriv h s = 0 := hS s hs_Ioo fun hsS ↦ hs_not (Or.inl hsS)
    rw [modulatedQFactor_const_max]
    exact sub_le_sub_right
      (modulatedQFactor_le_staticMaxQFactor hω hL₀ (hL s hs_Icc) (hh s hs_Icc) hR
        (by rw [hderiv, mul_zero]))
      Q_Chu

/-! ### Case-2 Counterexample to General Piecewise-Constant Optimality & Standing Non-Vacuity -/

private noncomputable def ceWave (t : ℝ) : ℝ :=
  (4 / 5 : ℝ) * Real.cos t

private lemma ceWave_hasDerivAt (t : ℝ) :
    HasDerivAt ceWave (-(4 / 5 : ℝ) * Real.sin t) t := by
  have h : HasDerivAt (fun s : ℝ ↦ (4 / 5 : ℝ) * Real.cos s)
      ((4 / 5 : ℝ) * (-Real.sin t)) t :=
    (Real.hasDerivAt_cos t).const_mul (4 / 5 : ℝ)
  exact h.congr_deriv (by ring)

private lemma ceWave_deriv (t : ℝ) : deriv ceWave t = -(4 / 5 : ℝ) * Real.sin t :=
  (ceWave_hasDerivAt t).deriv

private lemma ceWave_den_ge (t : ℝ) : (1 / 5 : ℝ) ≤ 1 - (4 / 5 : ℝ) * Real.sin t := by
  linarith [Real.sin_le_one t]

private lemma ceWave_den_pos (t : ℝ) : 0 < 1 - (4 / 5 : ℝ) * Real.sin t := by
  linarith [ceWave_den_ge t]

private lemma ceWave_den_ne_zero (t : ℝ) : 1 - (4 / 5 : ℝ) * Real.sin t ≠ 0 :=
  ne_of_gt (ceWave_den_pos t)

private lemma ceWave_modulatedQFactor (t : ℝ) :
    modulatedQFactor 1 10 1 (9 / 10) (1 / 10) ceWave t =
      11 / (1 - (4 / 5 : ℝ) * Real.sin t) +
        ((4 / 5 : ℝ) * Real.cos t) / (1 - (4 / 5 : ℝ) * Real.sin t) := by
  rw [modulatedQFactor_eq, ceWave_deriv]
  dsimp only [ceWave]
  ring

private lemma ceWave_contDiff : ContDiff ℝ ⊤ ceWave :=
  contDiff_const.mul Real.contDiff_cos

private lemma ceWave_lipschitzWith : LipschitzWith 1 ceWave := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, NNReal.coe_one, one_mul, Real.dist_eq]
  have hcos : |Real.cos x - Real.cos y| ≤ |x - y| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul x y
  dsimp only [ceWave]
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
  exact (mul_le_mul_of_nonneg_left hcos (by norm_num)).trans
    (mul_le_of_le_one_left (abs_nonneg (x - y)) (by norm_num))

private lemma ceWave_periodic : Function.Periodic ceWave (2 * Real.pi) := by
  intro t
  dsimp only [ceWave]
  rw [Real.cos_add_two_pi]

private lemma ceWave_mem_Icc (t : ℝ) : ceWave t ∈ Set.Icc (-1 : ℝ) 1 := by
  dsimp only [ceWave]
  exact ⟨by linarith [Real.neg_one_le_cos t], by linarith [Real.cos_le_one t]⟩

private lemma ceWave_inductance_pos (t : ℝ) : 0 < modulatedInductance 1 ceWave t := by
  rw [modulatedInductance_def, one_mul]
  dsimp only [ceWave]
  linarith [Real.neg_one_le_cos t]

private lemma ceWave_effectiveResistance_pos (t : ℝ) :
    0 < effectiveResistance (9 / 10) (1 / 10) 1 ceWave t := by
  rw [effectiveResistance_eq, ceWave_deriv]
  linarith [ceWave_den_ge t]

private lemma ceWave_totalPower_nonneg (I : ℝ → ℝ) (t : ℝ) :
    0 ≤ totalPower (9 / 10) (1 / 10) 1 I ceWave t := by
  have hdiff : DifferentiableAt ℝ ceWave t := (ceWave_hasDerivAt t).differentiableAt
  rw [totalPower_eq (9 / 10) (1 / 10) 1 I hdiff, ceWave_deriv]
  have hI2 : 0 ≤ (1 / 2 : ℝ) * (I t) ^ 2 := by positivity
  have hden : 0 ≤ 9 / 10 + 1 / 10 + 1 * (-(4 / 5 : ℝ) * Real.sin t) := by
    linarith [ceWave_den_ge t]
  exact mul_nonneg hI2 hden

private lemma ceWave_continuous_base :
    Continuous fun t : ℝ ↦ 11 / (1 - (4 / 5 : ℝ) * Real.sin t) :=
  continuous_const.div (continuous_const.sub (continuous_const.mul Real.continuous_sin))
    ceWave_den_ne_zero

private lemma ceWave_continuous_logTerm :
    Continuous fun t : ℝ ↦ ((4 / 5 : ℝ) * Real.cos t) / (1 - (4 / 5 : ℝ) * Real.sin t) :=
  (continuous_const.mul Real.continuous_cos).div
    (continuous_const.sub (continuous_const.mul Real.continuous_sin)) ceWave_den_ne_zero

private lemma ceWave_continuous_modulatedQFactor :
    Continuous (modulatedQFactor 1 10 1 (9 / 10) (1 / 10) ceWave) := by
  have hfun : modulatedQFactor 1 10 1 (9 / 10) (1 / 10) ceWave =
      fun t ↦ 11 / (1 - (4 / 5 : ℝ) * Real.sin t) +
        ((4 / 5 : ℝ) * Real.cos t) / (1 - (4 / 5 : ℝ) * Real.sin t) := by
    ext t
    exact ceWave_modulatedQFactor t
  rw [hfun]
  exact ceWave_continuous_base.add ceWave_continuous_logTerm

private lemma ceWave_log_integral_eq_zero :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      ((4 / 5 : ℝ) * Real.cos t) / (1 - (4 / 5 : ℝ) * Real.sin t) = 0 := by
  let F : ℝ → ℝ := fun t ↦ -Real.log (1 - (4 / 5 : ℝ) * Real.sin t)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt F (((4 / 5 : ℝ) * Real.cos t) / (1 - (4 / 5 : ℝ) * Real.sin t)) t := by
    intro t _
    have hinner : HasDerivAt (fun s : ℝ ↦ 1 - (4 / 5 : ℝ) * Real.sin s)
        (-(4 / 5 : ℝ) * Real.cos t) t := by
      have hsub := (hasDerivAt_const t (1 : ℝ)).sub
        ((Real.hasDerivAt_sin t).const_mul (4 / 5 : ℝ))
      exact hsub.congr_deriv (by ring)
    have hlog := ((Real.hasDerivAt_log (ceWave_den_ne_zero t)).comp t hinner).neg
    refine hlog.congr_deriv ?_
    field_simp [ceWave_den_ne_zero t]
  have hint := ceWave_continuous_logTerm.intervalIntegrable (μ := MeasureTheory.volume) 0
    (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  simp [Real.sin_two_pi, Real.sin_zero]

private lemma ceWave_kernel_lower (t : ℝ) :
    (22 : ℝ) ≤ 11 * (2 / (1 - (16 / 25 : ℝ) * (Real.sin t) ^ 2)) := by
  have hsq0 : 0 ≤ (Real.sin t) ^ 2 := sq_nonneg _
  have hsq1 : (Real.sin t) ^ 2 ≤ 1 := Real.sin_sq_le_one t
  have hden_pos : 0 < 1 - (16 / 25 : ℝ) * (Real.sin t) ^ 2 := by nlinarith
  have hden_le : 1 - (16 / 25 : ℝ) * (Real.sin t) ^ 2 ≤ 1 := by nlinarith
  have hdiv : (2 : ℝ) ≤ 2 / (1 - (16 / 25 : ℝ) * (Real.sin t) ^ 2) :=
    (le_div_iff₀ hden_pos).mpr (by nlinarith)
  linarith

private lemma ceWave_sin_ge_half {t : ℝ} (ht : t ∈ Set.Icc (Real.pi / 6) (5 * Real.pi / 6)) :
    (1 / 2 : ℝ) ≤ Real.sin t := by
  rcases le_total t (Real.pi / 2) with hle | hge
  · have h1 : Real.pi / 6 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have h2 : t ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [ht.1, Real.pi_pos], hle⟩
    have hmono := Real.monotoneOn_sin h1 h2 (by linarith [ht.1])
    simpa [Real.sin_pi_div_six] using hmono
  · have h1 : Real.pi / 6 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have h2 : Real.pi - t ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [ht.2, Real.pi_pos], by linarith [hge]⟩
    have hmono := Real.monotoneOn_sin h1 h2 (by linarith [ht.2])
    rw [Real.sin_pi_div_six, Real.sin_pi_sub] at hmono
    exact hmono

private lemma ceWave_kernel_middle_lower {t : ℝ}
    (ht : t ∈ Set.Icc (Real.pi / 6) (5 * Real.pi / 6)) :
    (550 / 21 : ℝ) ≤ 11 * (2 / (1 - (16 / 25 : ℝ) * (Real.sin t) ^ 2)) := by
  have hsin := ceWave_sin_ge_half ht
  have hsq : (1 / 4 : ℝ) ≤ (Real.sin t) ^ 2 := by nlinarith
  have hsq1 : (Real.sin t) ^ 2 ≤ 1 := Real.sin_sq_le_one t
  have hden_pos : 0 < 1 - (16 / 25 : ℝ) * (Real.sin t) ^ 2 := by nlinarith
  have hden_le : 1 - (16 / 25 : ℝ) * (Real.sin t) ^ 2 ≤ 21 / 25 := by nlinarith
  have hdiv : (50 / 21 : ℝ) ≤ 2 / (1 - (16 / 25 : ℝ) * (Real.sin t) ^ 2) :=
    (le_div_iff₀ hden_pos).mpr (by linarith)
  linarith

private lemma ceWave_integral_gt :
    24 * Real.pi < ∫ t in (0 : ℝ)..(2 * Real.pi),
      modulatedQFactor 1 10 1 (9 / 10) (1 / 10) ceWave t := by
  let f₁ : ℝ → ℝ := fun t ↦ 11 / (1 - (4 / 5 : ℝ) * Real.sin t)
  let f₂ : ℝ → ℝ := fun t ↦ 11 / (1 + (4 / 5 : ℝ) * Real.sin t)
  let g : ℝ → ℝ := fun t ↦ 11 * (2 / (1 - (16 / 25 : ℝ) * (Real.sin t) ^ 2))
  have hf₁_int : ∀ a b : ℝ, IntervalIntegrable f₁ MeasureTheory.volume a b := fun a b ↦
    ceWave_continuous_base.intervalIntegrable a b
  have hf₂_cont : Continuous f₂ := by
    refine continuous_const.div
      (continuous_const.add (continuous_const.mul Real.continuous_sin)) fun t ↦ ?_
    have hge : (1 / 5 : ℝ) ≤ 1 + (4 / 5 : ℝ) * Real.sin t := by linarith [Real.neg_one_le_sin t]
    linarith
  have hf₂_int : ∀ a b : ℝ, IntervalIntegrable f₂ MeasureTheory.volume a b := fun a b ↦
    hf₂_cont.intervalIntegrable a b
  have hg_cont : Continuous g := by
    refine continuous_const.mul (continuous_const.div
      (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))) fun t ↦ ?_)
    have hsq1 : (Real.sin t) ^ 2 ≤ 1 := Real.sin_sq_le_one t
    have hsq0 : 0 ≤ (Real.sin t) ^ 2 := sq_nonneg _
    nlinarith
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g MeasureTheory.volume a b := fun a b ↦
    hg_cont.intervalIntegrable a b
  have hsplit_main : ∫ t in (0 : ℝ)..(2 * Real.pi),
      modulatedQFactor 1 10 1 (9 / 10) (1 / 10) ceWave t =
      ∫ t in (0 : ℝ)..(2 * Real.pi), f₁ t := by
    have hcongr : ∫ t in (0 : ℝ)..(2 * Real.pi),
        modulatedQFactor 1 10 1 (9 / 10) (1 / 10) ceWave t =
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          (f₁ t + ((4 / 5 : ℝ) * Real.cos t) / (1 - (4 / 5 : ℝ) * Real.sin t)) :=
      intervalIntegral.integral_congr fun t _ ↦ ceWave_modulatedQFactor t
    rw [hcongr, intervalIntegral.integral_add (hf₁_int 0 (2 * Real.pi))
      (ceWave_continuous_logTerm.intervalIntegrable 0 (2 * Real.pi)),
      ceWave_log_integral_eq_zero, add_zero]
  have hshift : ∫ t in Real.pi..(2 * Real.pi), f₁ t = ∫ t in (0 : ℝ)..Real.pi, f₂ t := by
    have h1 := (intervalIntegral.integral_comp_add_right
      (a := (0 : ℝ)) (b := Real.pi) f₁ Real.pi).symm
    have h0pi : (0 : ℝ) + Real.pi = Real.pi := zero_add Real.pi
    have h2pi : Real.pi + Real.pi = 2 * Real.pi := (two_mul Real.pi).symm
    rw [h0pi, h2pi] at h1
    rw [h1]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [f₁, f₂]
    rw [Real.sin_add_pi]
    ring
  have hfold : ∫ t in (0 : ℝ)..(2 * Real.pi), f₁ t = ∫ t in (0 : ℝ)..Real.pi, g t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf₁_int 0 Real.pi) (hf₁_int Real.pi (2 * Real.pi)), hshift,
      ← intervalIntegral.integral_add (hf₁_int 0 Real.pi) (hf₂_int 0 Real.pi)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hm : 0 < 1 - (4 / 5 : ℝ) * Real.sin t := ceWave_den_pos t
    have hp : 0 < 1 + (4 / 5 : ℝ) * Real.sin t := by linarith [Real.neg_one_le_sin t]
    have hsq1 : (Real.sin t) ^ 2 ≤ 1 := Real.sin_sq_le_one t
    have hsq0 : 0 ≤ (Real.sin t) ^ 2 := sq_nonneg _
    have hprod : 0 < 1 - (16 / 25 : ℝ) * (Real.sin t) ^ 2 := by nlinarith
    dsimp only [f₁, f₂, g]
    rw [div_add_div _ _ hm.ne' hp.ne',
      show (11 : ℝ) * (2 / (1 - (16 / 25 : ℝ) * (Real.sin t) ^ 2)) =
        22 / (1 - (16 / 25 : ℝ) * (Real.sin t) ^ 2) by ring,
      div_eq_div_iff (mul_ne_zero hm.ne' hp.ne') hprod.ne']
    ring
  have h_pieces : ∫ t in (0 : ℝ)..Real.pi, g t =
      (∫ t in (0 : ℝ)..(Real.pi / 6), g t) +
        (∫ t in (Real.pi / 6)..(5 * Real.pi / 6), g t) +
        (∫ t in (5 * Real.pi / 6)..Real.pi, g t) := by
    have h12 := intervalIntegral.integral_add_adjacent_intervals
      (hg_int 0 (Real.pi / 6)) (hg_int (Real.pi / 6) (5 * Real.pi / 6))
    have h123 := intervalIntegral.integral_add_adjacent_intervals
      ((hg_int 0 (Real.pi / 6)).trans (hg_int (Real.pi / 6) (5 * Real.pi / 6)))
      (hg_int (5 * Real.pi / 6) Real.pi)
    linarith
  have h_left : (22 : ℝ) * (Real.pi / 6) ≤ ∫ t in (0 : ℝ)..(Real.pi / 6), g t := by
    have hmono := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      intervalIntegrable_const (hg_int 0 (Real.pi / 6))
      fun t _ ↦ ceWave_kernel_lower t
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have h_mid : (550 / 21 : ℝ) * (4 * Real.pi / 6) ≤
      ∫ t in (Real.pi / 6)..(5 * Real.pi / 6), g t := by
    have hmono := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      intervalIntegrable_const (hg_int (Real.pi / 6) (5 * Real.pi / 6))
      fun t ht ↦ ceWave_kernel_middle_lower ht
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have h_right : (22 : ℝ) * (Real.pi / 6) ≤ ∫ t in (5 * Real.pi / 6)..Real.pi, g t := by
    have hmono := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      intervalIntegrable_const (hg_int (5 * Real.pi / 6) Real.pi)
      fun t _ ↦ ceWave_kernel_lower t
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  rw [hsplit_main, hfold, h_pieces]
  nlinarith [Real.pi_pos]

/-- Case-2 refutation of unconstrained piecewise-constant optimality for $\mathcal{J}[h]$: there
exist physical circuit parameters and a smooth ($C^\infty$), $1$-Lipschitz, $T_0$-periodic
modulation trajectory $h$ satisfying every standing admissibility, positive-inductance,
positive-effective-resistance, and nonnegative-power hypothesis whose excess functional
$\mathcal{J}[h]$ strictly exceeds $\mathcal{J}[g]$ for every piecewise-constant profile
$g \in \Psi$ on $[0, T_0]$ taking values in $[h_{\min}, h_{\max}]$. -/
theorem not_piecewiseConstant_maximizes_excessFunctional :
    ∃ (ω L_a L₀ R_a R_m Q_Chu h_min h_max T₀ : ℝ) (h : ℝ → ℝ),
      0 < ω ∧ 0 < L_a ∧ 0 < L₀ ∧ 0 < R_a ∧ 0 < R_m ∧ 0 < T₀ ∧
      Q_Chu = chuReferenceQ ω L_a R_a ∧
      h_min < h_max ∧ -1 ≤ h_min ∧
      ContDiff ℝ ⊤ h ∧ LipschitzWith 1 h ∧ Function.Periodic h T₀ ∧
      (∀ t : ℝ, h t ∈ Set.Icc h_min h_max) ∧
      (∀ t : ℝ, 0 < modulatedInductance L₀ h t) ∧
      (∀ t : ℝ, 0 < effectiveResistance R_a R_m L₀ h t) ∧
      (∀ (I : ℝ → ℝ) (t : ℝ), 0 ≤ totalPower R_a R_m L₀ I h t) ∧
      IntervalIntegrable (modulatedQFactor ω L_a L₀ R_a R_m h) MeasureTheory.volume 0 T₀ ∧
      (∀ g : ℝ → ℝ, IsPiecewiseConstantOn g 0 T₀ →
        (∀ t ∈ Set.Icc 0 T₀, g t ∈ Set.Icc h_min h_max) →
        excessFunctional ω L_a L₀ R_a R_m Q_Chu g T₀ <
          excessFunctional ω L_a L₀ R_a R_m Q_Chu h T₀) := by
  refine ⟨1, 10, 1, 9 / 10, 1 / 10, 100 / 9, -1, 1, 2 * Real.pi, ceWave, ?_⟩
  have hQ : (100 / 9 : ℝ) = chuReferenceQ 1 10 (9 / 10) := by
    rw [chuReferenceQ_def]
    norm_num
  have hint : IntervalIntegrable (modulatedQFactor 1 10 1 (9 / 10) (1 / 10) ceWave)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ceWave_continuous_modulatedQFactor.intervalIntegrable 0 (2 * Real.pi)
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by positivity,
    hQ, by norm_num, by norm_num, ceWave_contDiff, ceWave_lipschitzWith, ceWave_periodic,
    ceWave_mem_Icc, ceWave_inductance_pos, ceWave_effectiveResistance_pos,
    ceWave_totalPower_nonneg, hint, ?_⟩
  intro g hg_pwc hg_bd
  have hg_le :
      excessFunctional 1 10 1 (9 / 10) (1 / 10) (100 / 9) g (2 * Real.pi) ≤
        excessFunctional 1 10 1 (9 / 10) (1 / 10) (100 / 9) (fun _ ↦ 1) (2 * Real.pi) :=
    hg_pwc.excessFunctional_le_const_max
      (by positivity) (by norm_num) (by norm_num) (by norm_num)
      (fun t ht ↦ by linarith [(hg_bd t ht).1]) (fun t ht ↦ (hg_bd t ht).2)
  have hconst_val :
      excessFunctional 1 10 1 (9 / 10) (1 / 10) (100 / 9) (fun _ ↦ 1) (2 * Real.pi) =
        24 * Real.pi - (2 * Real.pi) * (100 / 9) := by
    rw [excessFunctional_const_max, staticMaxExcessFunctional_def, staticMaxQFactor_def]
    ring
  have hh_val :
      excessFunctional 1 10 1 (9 / 10) (1 / 10) (100 / 9) ceWave (2 * Real.pi) =
        (∫ t in (0 : ℝ)..(2 * Real.pi),
          modulatedQFactor 1 10 1 (9 / 10) (1 / 10) ceWave t) - (2 * Real.pi) * (100 / 9) := by
    rw [excessFunctional_def, intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  linarith [ceWave_integral_gt]

/-- Non-existence of a piecewise-constant maximizer of $\mathcal{J}$ over smooth admissible
periodic modulation trajectories under the standing physical hypotheses. -/
theorem not_exists_piecewiseConstant_maximizer_on_admissible :
    ∃ (ω L_a L₀ R_a R_m Q_Chu h_min h_max T₀ : ℝ),
      0 < ω ∧ 0 < L_a ∧ 0 < L₀ ∧ 0 < R_a ∧ 0 < R_m ∧ 0 < T₀ ∧
      Q_Chu = chuReferenceQ ω L_a R_a ∧
      h_min < h_max ∧ -1 ≤ h_min ∧
      ¬ ∃ g : ℝ → ℝ,
        IsPiecewiseConstantOn g 0 T₀ ∧
        (∀ t ∈ Set.Icc 0 T₀, g t ∈ Set.Icc h_min h_max) ∧
        (∀ h : ℝ → ℝ,
          ContDiff ℝ ⊤ h → LipschitzWith 1 h → Function.Periodic h T₀ →
          (∀ t : ℝ, h t ∈ Set.Icc h_min h_max) →
          (∀ t : ℝ, 0 < modulatedInductance L₀ h t) →
          (∀ t : ℝ, 0 < effectiveResistance R_a R_m L₀ h t) →
          (∀ (I : ℝ → ℝ) (t : ℝ), 0 ≤ totalPower R_a R_m L₀ I h t) →
          IntervalIntegrable (modulatedQFactor ω L_a L₀ R_a R_m h) MeasureTheory.volume 0 T₀ →
          excessFunctional ω L_a L₀ R_a R_m Q_Chu h T₀ ≤
            excessFunctional ω L_a L₀ R_a R_m Q_Chu g T₀) := by
  obtain ⟨ω, L_a, L₀, R_a, R_m, Q_Chu, h_min, h_max, T₀, h,
    hω, hL_a, hL₀, hR_a, hR_m, hT₀, hQ, hh_ord, hh_min,
    hc, hlip, hper, hmem, hLpos, hReff, hP, hint, hstrict⟩ :=
    not_piecewiseConstant_maximizes_excessFunctional
  refine ⟨ω, L_a, L₀, R_a, R_m, Q_Chu, h_min, h_max, T₀,
    hω, hL_a, hL₀, hR_a, hR_m, hT₀, hQ, hh_ord, hh_min, ?_⟩
  rintro ⟨g, hg_pwc, hg_bd, hg_max⟩
  exact (hstrict g hg_pwc hg_bd).not_ge
    (hg_max h hc hlip hper hmem hLpos hReff hP hint)

/-- Joint non-vacuity of the Chu RLC antenna circuit and time-modulated matching inductance
standing hypotheses: there exist positive circuit, geometric, and modulation parameters together
with a smooth ($C^\infty$), $1$-Lipschitz, $T_0$-periodic modulation waveform $h(t) \in [-1, 1]$
satisfying the Chu capacitance, inductance, resonance, and reference-$Q$ relations, strictly
positive inductance and effective resistance, nonnegative total power, and strictly positive
excess functional $\mathcal{J}[h] > 0$ with $24\pi < \int_0^{T_0} Q(t, h)\,\mathrm{d}t$. -/
theorem chuModulatedSystem_nonvacuous :
    ∃ (ρ c R C ω L_a L₀ R_a R_m Q_Chu T₀ : ℝ) (h : ℝ → ℝ),
      0 < ρ ∧ 0 < c ∧ 0 < R ∧ 0 < ω ∧ 0 < L_a ∧ 0 < L₀ ∧ 0 < R_a ∧ 0 < R_m ∧ 0 < T₀ ∧
      C = chuCapacitance ρ c R ∧
      L_a = chuInductance ρ c R ∧
      R_a = R ∧
      Q_Chu = chuReferenceQ ω L_a R_a ∧
      (c / ρ) ^ 2 * (C * L_a) = 1 ∧
      ContDiff ℝ ⊤ h ∧ LipschitzWith 1 h ∧ Function.Periodic h T₀ ∧
      (∀ t : ℝ, h t ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ t : ℝ, 0 < modulatedInductance L₀ h t) ∧
      (∀ t : ℝ, 0 < effectiveResistance R_a R_m L₀ h t) ∧
      (∀ (I : ℝ → ℝ) (t : ℝ), 0 ≤ totalPower R_a R_m L₀ I h t) ∧
      IntervalIntegrable (modulatedQFactor ω L_a L₀ R_a R_m h) MeasureTheory.volume 0 T₀ ∧
      24 * Real.pi < ∫ t in (0 : ℝ)..T₀, modulatedQFactor ω L_a L₀ R_a R_m h t ∧
      0 < excessFunctional ω L_a L₀ R_a R_m Q_Chu h T₀ := by
  refine ⟨100 / 9, 1, 9 / 10, chuCapacitance (100 / 9) 1 (9 / 10), 1, 10, 1, 9 / 10, 1 / 10,
    100 / 9, 2 * Real.pi, ceWave, ?_⟩
  have hL_a : (10 : ℝ) = chuInductance (100 / 9) 1 (9 / 10) := by
    rw [chuInductance_def]
    norm_num
  have hQ : (100 / 9 : ℝ) = chuReferenceQ 1 10 (9 / 10) := by
    rw [chuReferenceQ_def]
    norm_num
  have hres : (1 / (100 / 9) : ℝ) ^ 2 *
      (chuCapacitance (100 / 9) 1 (9 / 10) * 10) = 1 := by
    have h0 := chuResonance_sq_mul (ρ := 100 / 9) (c := 1) (R := 9 / 10)
      (by norm_num) (by norm_num) (by norm_num)
    exact (congrArg (fun x ↦ (1 / (100 / 9) : ℝ) ^ 2 *
      (chuCapacitance (100 / 9) 1 (9 / 10) * x)) hL_a).trans h0
  have hint : IntervalIntegrable (modulatedQFactor 1 10 1 (9 / 10) (1 / 10) ceWave)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ceWave_continuous_modulatedQFactor.intervalIntegrable 0 (2 * Real.pi)
  have hJ_pos : 0 < excessFunctional 1 10 1 (9 / 10) (1 / 10) (100 / 9) ceWave (2 * Real.pi) := by
    rw [excessFunctional_def, intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    nlinarith [ceWave_integral_gt, Real.pi_pos]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by positivity, rfl, hL_a, rfl, hQ, hres,
    ceWave_contDiff, ceWave_lipschitzWith, ceWave_periodic, ceWave_mem_Icc,
    ceWave_inductance_pos, ceWave_effectiveResistance_pos, ceWave_totalPower_nonneg,
    hint, ceWave_integral_gt, hJ_pos⟩

/-! ### Zero-Crossing Transition State Synchronization -/

/-- Synchronizing a switching transition with a current zero-crossing $I(t_{\mathrm{sw}}) = 0$
nullifies the instantaneous terminal modulation power $V_L(t_{\mathrm{sw}}) I(t_{\mathrm{sw}})$. -/
theorem instantaneousModulationPower_eq_zero_of_current_zero
    {L I : ℝ → ℝ} {t_sw : ℝ} (hI : I t_sw = 0) :
    instantaneousModulationPower L I t_sw = 0 := by
  rw [instantaneousModulationPower_def, hI, mul_zero]

/-- Synchronizing a switching transition with a current zero-crossing $I(t_{\mathrm{sw}}) = 0$
nullifies the real modulation power $\frac{1}{2} L'(t_{\mathrm{sw}}) I(t_{\mathrm{sw}})^2$
regardless of the transition velocity $L'(t_{\mathrm{sw}})$. -/
theorem realModulationPower_eq_zero_of_current_zero
    {L I : ℝ → ℝ} {t_sw : ℝ} (hI : I t_sw = 0) :
    realModulationPower L I t_sw = 0 := by
  rw [realModulationPower_def, hI]
  ring

/-- At a current zero-crossing $I(t_{\mathrm{sw}}) = 0$, the total instantaneous power
$P_{\mathrm{total}}(t_{\mathrm{sw}})$ vanishes regardless of the modulation velocity. -/
theorem totalPower_eq_zero_of_current_zero
    (R_a R_m L₀ : ℝ) {I h : ℝ → ℝ} {t_sw : ℝ} (hI : I t_sw = 0) :
    totalPower R_a R_m L₀ I h t_sw = 0 := by
  rw [totalPower_def, radiatedPower_def, modulatorLossPower_def,
    realModulationPower_eq_zero_of_current_zero hI, hI]
  ring

/-- At a current zero-crossing $I(t_{\mathrm{sw}}) = 0$, the total stored magnetic energy
$W_{\mathrm{stored}}(t_{\mathrm{sw}})$ in the antenna and matching inductor is zero. -/
theorem storedEnergyTotal_eq_zero_of_current_zero
    (L_a L₀ : ℝ) {I h : ℝ → ℝ} {t_sw : ℝ} (hI : I t_sw = 0) :
    storedEnergyTotal L_a L₀ I h t_sw = 0 := by
  rw [storedEnergyTotal_eq, hI]
  ring

end Papers.arxiv_2607_23688
