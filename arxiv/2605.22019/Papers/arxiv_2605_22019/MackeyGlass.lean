module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Bhalekar, "Stability Analysis of
   Pantograph Delay Differential Equations", arXiv:2605.22019, https://arxiv.org/abs/2605.22019.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2605_22019.PantographEquation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2605_22019.LaplaceInstability
import Papers.arxiv_2605_22019.LyapunovKrasovskii

/-!
# Bifurcations and Stability in the Proportional-Delay Mackey--Glass System

Formalization of the nonlinear $q$-Mackey--Glass delay differential equation
$$\dot{x}(t) = -\beta x(t) + \frac{\alpha x(qt)}{1 + x(qt)^c}, \qquad t \ge 0,$$
for $\alpha > \beta > 0$, $c > 2$, and $0 < q < 1$: global existence of nonnegative solutions on
$[0, \infty)$ via Picard iteration, equilibrium structure and even-exponent extension on
$\mathbb{R}$, linear and nonlinear instability of the trivial equilibrium $x_1^* = 0$, linear and
nonlinear asymptotic stability of the positive equilibrium
$x_2^* = \left(\frac{\alpha - \beta}{\beta}\right)^{1/c}$ for $\beta < \alpha < \alpha_1^*$,
linearized instability for all $\alpha > \alpha_1^*$, and exact rational parameter benchmarks.

## Main declarations

- **Nonlinear $q$-Mackey--Glass equation and stability predicates**:
  `Pantograph.mackeyGlassGain`, `Pantograph.mackeyGlassGain_def`,
  `Pantograph.mackeyGlassGain_apply`, `Pantograph.mackeyGlassRHS`,
  `Pantograph.mackeyGlassRHS_def`, `Pantograph.mackeyGlassRHS_apply`,
  `Pantograph.IsMackeyGlassSol`, `Pantograph.isMackeyGlassSol_def`,
  `Pantograph.isMackeyGlassSol_iff`, `Pantograph.IsMackeyGlassSol.nonneg`,
  `Pantograph.IsMackeyGlassSol.hasDerivWithinAt`, `Pantograph.IsMackeyGlassSol.continuousOn_Ici`,
  `Pantograph.IsMackeyGlassEvenSol`, `Pantograph.isMackeyGlassEvenSol_def`,
  `Pantograph.isMackeyGlassEvenSol_iff`, `Pantograph.isMackeyGlassSol_even_iff_of_nonneg`,
  `Pantograph.IsMackeyGlassEvenSol.neg`, `Pantograph.IsMGEquilibrium`,
  `Pantograph.isMGEquilibrium_def`, `Pantograph.isMGEquilibrium_iff`,
  `Pantograph.isMackeyGlassSol_const_iff`, `Pantograph.IsMGLyapunovStable`,
  `Pantograph.isMGLyapunovStable_def`, `Pantograph.isMGLyapunovStable_iff`,
  `Pantograph.IsMGAsympStable`, `Pantograph.isMGAsympStable_def`,
  `Pantograph.isMGAsympStable_iff`, `Pantograph.IsMGUnstable`, `Pantograph.isMGUnstable_def`,
  `Pantograph.isMGUnstable_iff`.
- **Global Picard existence on $[0, \infty)$**: `Pantograph.exists_isMackeyGlassSol`.
- **Equilibria, linearizations, and bifurcation thresholds**:
  `Pantograph.mackeyGlassEqPos`, `Pantograph.mackeyGlassEqPos_def`,
  `Pantograph.mackeyGlassEqPos_pos`, `Pantograph.isMGEquilibrium_zero`,
  `Pantograph.isMGEquilibrium_eqPos`, `Pantograph.isMackeyGlassEvenSol_const_neg_eqPos`,
  `Pantograph.hasDerivAt_mackeyGlassGain_zero`, `Pantograph.mackeyGlass_linearized_zero_unstable`,
  `Pantograph.mackeyGlass_zero_unstable`, `Pantograph.mackeyGlassLinB`,
  `Pantograph.mackeyGlassLinB_def`, `Pantograph.hasDerivAt_mackeyGlassGain_eqPos`,
  `Pantograph.neg_beta_add_mackeyGlassLinB_neg`, `Pantograph.alpha1Star`,
  `Pantograph.alpha1Star_def`, `Pantograph.alpha2Star`, `Pantograph.alpha2Star_def`,
  `Pantograph.neg_beta_lt_mackeyGlassLinB_iff`, `Pantograph.mackeyGlassLinB_lt_neg_beta_iff`,
  `Pantograph.mackeyGlassLinB_eq_iff_of_guard`, `Pantograph.mackeyGlassLinB_lt_iff_of_guard`.
- **Stability classification of $x_2^*$ and numerical witnesses**:
  `Pantograph.mackeyGlass_linearized_eqPos_asympStable`,
  `Pantograph.mackeyGlass_eqPos_asympStable`,
  `Pantograph.mackeyGlass_linearized_eqPos_unstable`,
  `Pantograph.alpha1Star_one_ten`, `Pantograph.alpha2Star_one_ten`,
  `Pantograph.mackeyGlass_eqPos_asympStable_alpha_1_24`,
  `Pantograph.not_isLyapunovStable_mg_linearized_alpha_1_28_q_0_7`,
  `Pantograph.alpha2Star_lt_beta_at_c_2_2`.

## Source correspondence

- `main.tex` (`arXiv:2605.22019`):
  - Section 3, `\label{mg}` (lines 392--412): `Pantograph.mackeyGlassGain`,
    `Pantograph.mackeyGlassRHS`, `Pantograph.IsMackeyGlassSol`, `Pantograph.IsMackeyGlassEvenSol`,
    `Pantograph.exists_isMackeyGlassSol`, `Pantograph.mackeyGlassEqPos`,
    `Pantograph.isMGEquilibrium_zero`, `Pantograph.isMGEquilibrium_eqPos`,
    `Pantograph.hasDerivAt_mackeyGlassGain_zero`, `Pantograph.mackeyGlass_linearized_zero_unstable`,
    `Pantograph.mackeyGlass_zero_unstable`.
  - Section 3, `\label{mgstab}` (lines 414--455): `Pantograph.mackeyGlassLinB`,
    `Pantograph.hasDerivAt_mackeyGlassGain_eqPos`, `Pantograph.neg_beta_add_mackeyGlassLinB_neg`,
    `Pantograph.alpha1Star`, `Pantograph.alpha2Star`, `Pantograph.neg_beta_lt_mackeyGlassLinB_iff`,
    `Pantograph.mackeyGlassLinB_lt_neg_beta_iff`, `Pantograph.mackeyGlassLinB_eq_iff_of_guard`,
    `Pantograph.mackeyGlassLinB_lt_iff_of_guard`,
    `Pantograph.mackeyGlass_linearized_eqPos_asympStable`,
    `Pantograph.mackeyGlass_eqPos_asympStable`,
    `Pantograph.mackeyGlass_linearized_eqPos_unstable`.
  - Section 3.1, `\label{f15}` (lines 457--471):
    `Pantograph.alpha1Star_one_ten`, `Pantograph.alpha2Star_one_ten`,
    `Pantograph.mackeyGlass_eqPos_asympStable_alpha_1_24`,
    `Pantograph.isMackeyGlassEvenSol_const_neg_eqPos`.

## Formalization Notes

- In Section 3 (`\label{mgstab}`, lines 414--455) and Section 3.1 (`\label{f15}`, lines 458--468)
  of `arXiv:2605.22019`, $x_2^*$ is classified as delay-dependent stable for
  $\alpha_1^* < \alpha < \alpha_2^*$ via the empirical threshold $b_*$ of Table `\label{tab1}`.
  Whenever $\alpha > \alpha_1^*$, the linearized delayed coefficient satisfies
  $b = \frac{(\beta - \alpha)\beta c}{\alpha} + \beta < -\beta = a < 0$, so by the Region 2
  instability theorem (`Pantograph.pantograph_unstable_of_lt_neg`) the linearized equation at
  $x_2^*$ is unstable for every $q \in (0, 1)$ (`Pantograph.mackeyGlass_linearized_eqPos_unstable`);
  in particular, at the Section 3.1 / Figure `\label{f15}` parameters
  $\alpha = 32/25 = 1.28 \in (5/4, 25/19)$, $\beta = 1$, $c = 10$, $q = 7/10 = 0.7$, the linearized
  system is unstable (`Pantograph.not_isLyapunovStable_mg_linearized_alpha_1_28_q_0_7`).
- Solving $\frac{(\beta - \alpha)\beta c}{\alpha} + \beta < b_*$ yields $\alpha > \alpha_2^*$ only
  when $b_* + \beta(c - 1) > 0$ (`Pantograph.mackeyGlassLinB_lt_iff_of_guard`). For $c > 2$ close
  to $2$, $b_* + \beta(c - 1)$ can be negative, reversing the inequality: at $\beta = 1$,
  $c = 11/5 = 2.2 > 2$, and $b_* = -7/5 = -1.4$ (from Table `\label{tab1}` for $a = -1$), one has
  $\alpha_2^* = -11 < 1 = \beta$ (`Pantograph.alpha2Star_lt_beta_at_c_2_2`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Pantograph

/-! ### 1. Nonlinear $q$-Mackey--Glass System and Stability Predicates -/

section Definitions

/-- Hill-type delayed feedback gain $\frac{\alpha v}{1 + v^c}$ of the $q$-Mackey--Glass system. -/
noncomputable def mackeyGlassGain (α c v : ℝ) : ℝ := α * v / (1 + v ^ c)

lemma mackeyGlassGain_def (α c : ℝ) : mackeyGlassGain α c = fun v ↦ α * v / (1 + v ^ c) := rfl

@[simp, grind =]
lemma mackeyGlassGain_apply (α c v : ℝ) : mackeyGlassGain α c v = α * v / (1 + v ^ c) := rfl

/-- Right-hand side $-\beta u + \frac{\alpha v}{1 + v^c}$ of the $q$-Mackey--Glass delay
differential equation at instantaneous state $u$ and delayed state $v$. -/
noncomputable def mackeyGlassRHS (α β c u v : ℝ) : ℝ := -β * u + mackeyGlassGain α c v

lemma mackeyGlassRHS_def (α β c : ℝ) :
    mackeyGlassRHS α β c = fun u v ↦ -β * u + mackeyGlassGain α c v := rfl

@[simp, grind =]
lemma mackeyGlassRHS_apply (α β c u v : ℝ) :
    mackeyGlassRHS α β c u v = -β * u + mackeyGlassGain α c v := rfl

/-- A function `x : ℝ → ℝ` solves the nonlinear $q$-Mackey--Glass equation
$\dot{x}(t) = -\beta x(t) + \frac{\alpha x(qt)}{1 + x(qt)^c}$ on $[0, \infty)$ if it remains
nonnegative on $[0, \infty)$ and has the prescribed derivative within $[0, \infty)$ at every
$t \ge 0$. -/
def IsMackeyGlassSol (α β c q : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, 0 ≤ x t ∧
    HasDerivWithinAt x (mackeyGlassRHS α β c (x t) (x (q * t))) (Set.Ici 0) t

lemma isMackeyGlassSol_def (α β c q : ℝ) (x : ℝ → ℝ) :
    IsMackeyGlassSol α β c q x =
      ∀ t ≥ 0, 0 ≤ x t ∧
        HasDerivWithinAt x (mackeyGlassRHS α β c (x t) (x (q * t))) (Set.Ici 0) t := rfl

@[simp, grind =]
lemma isMackeyGlassSol_iff (α β c q : ℝ) (x : ℝ → ℝ) :
    IsMackeyGlassSol α β c q x ↔
      ∀ t ≥ 0, 0 ≤ x t ∧
        HasDerivWithinAt x (mackeyGlassRHS α β c (x t) (x (q * t))) (Set.Ici 0) t := Iff.rfl

/-- Nonnegativity of a $q$-Mackey--Glass solution at $t \ge 0$. -/
lemma IsMackeyGlassSol.nonneg {α β c q : ℝ} {x : ℝ → ℝ} (hx : IsMackeyGlassSol α β c q x)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ x t := (hx t ht).1

/-- Derivative within $[0, \infty)$ of a $q$-Mackey--Glass solution at $t \ge 0$. -/
lemma IsMackeyGlassSol.hasDerivWithinAt {α β c q : ℝ} {x : ℝ → ℝ}
    (hx : IsMackeyGlassSol α β c q x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt x (mackeyGlassRHS α β c (x t) (x (q * t))) (Set.Ici 0) t := (hx t ht).2

/-- Any solution of the $q$-Mackey--Glass equation is continuous on $[0, \infty)$. -/
lemma IsMackeyGlassSol.continuousOn_Ici {α β c q : ℝ} {x : ℝ → ℝ}
    (hx : IsMackeyGlassSol α β c q x) : ContinuousOn x (Set.Ici 0) :=
  fun t ht ↦ (hx t ht).2.continuousWithinAt

/-- Even-exponent $q$-Mackey--Glass solution predicate for $c = 2k$ ($k \in \mathbb{N}$), where
$1 + x(qt)^{2k} \ge 1$ is well-defined across all real state values. -/
def IsMackeyGlassEvenSol (α β : ℝ) (k : ℕ) (q : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0,
    HasDerivWithinAt x (-β * x t + α * x (q * t) / (1 + x (q * t) ^ (2 * k))) (Set.Ici 0) t

lemma isMackeyGlassEvenSol_def (α β : ℝ) (k : ℕ) (q : ℝ) (x : ℝ → ℝ) :
    IsMackeyGlassEvenSol α β k q x =
      ∀ t ≥ 0,
        HasDerivWithinAt x (-β * x t + α * x (q * t) / (1 + x (q * t) ^ (2 * k))) (Set.Ici 0) t :=
  rfl

@[simp, grind =]
lemma isMackeyGlassEvenSol_iff (α β : ℝ) (k : ℕ) (q : ℝ) (x : ℝ → ℝ) :
    IsMackeyGlassEvenSol α β k q x ↔
      ∀ t ≥ 0,
        HasDerivWithinAt x (-β * x t + α * x (q * t) / (1 + x (q * t) ^ (2 * k))) (Set.Ici 0) t :=
  Iff.rfl

/-- On trajectories that are nonnegative on $[0, \infty)$, `IsMackeyGlassSol` at exponent
$c = 2k$ agrees with `IsMackeyGlassEvenSol`. -/
theorem isMackeyGlassSol_even_iff_of_nonneg {α β : ℝ} {k : ℕ} {q : ℝ} {x : ℝ → ℝ}
    (hx : ∀ t ≥ 0, 0 ≤ x t) :
    IsMackeyGlassSol α β (2 * (k : ℝ)) q x ↔ IsMackeyGlassEvenSol α β k q x := by
  have hexp : ∀ v : ℝ, v ^ (2 * (k : ℝ)) = v ^ (2 * k) := fun v ↦ by
    rw [show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
  refine ⟨fun hsol t ht ↦ ?_, fun hsol t ht ↦ ⟨hx t ht, ?_⟩⟩
  · simpa only [mackeyGlassRHS_apply, mackeyGlassGain_apply, hexp] using hsol.hasDerivWithinAt ht
  · simpa only [mackeyGlassRHS_apply, mackeyGlassGain_apply, hexp] using hsol t ht

/-- Odd symmetry of the even-exponent $q$-Mackey--Glass equation: if $x$ solves
`IsMackeyGlassEvenSol`, then $-x$ also solves `IsMackeyGlassEvenSol`. -/
theorem IsMackeyGlassEvenSol.neg {α β : ℝ} {k : ℕ} {q : ℝ} {x : ℝ → ℝ}
    (hx : IsMackeyGlassEvenSol α β k q x) :
    IsMackeyGlassEvenSol α β k q (fun t ↦ -x t) := fun t ht ↦ by
  have heven : (-x (q * t)) ^ (2 * k) = x (q * t) ^ (2 * k) := by rw [pow_mul, pow_mul, neg_sq]
  refine (hx t ht).neg.congr_deriv ?_
  rw [heven]; ring

/-- Nonnegative equilibrium point of the $q$-Mackey--Glass equation: $x^* \ge 0$ with vanishing
vector field $-\beta x^* + \frac{\alpha x^*}{1 + (x^*)^c} = 0$. -/
def IsMGEquilibrium (α β c xStar : ℝ) : Prop :=
  0 ≤ xStar ∧ mackeyGlassRHS α β c xStar xStar = 0

lemma isMGEquilibrium_def (α β c xStar : ℝ) :
    IsMGEquilibrium α β c xStar = (0 ≤ xStar ∧ mackeyGlassRHS α β c xStar xStar = 0) := rfl

@[simp, grind =]
lemma isMGEquilibrium_iff (α β c xStar : ℝ) :
    IsMGEquilibrium α β c xStar ↔ 0 ≤ xStar ∧ mackeyGlassRHS α β c xStar xStar = 0 := Iff.rfl

/-- A constant function `fun _ ↦ xStar` solves the $q$-Mackey--Glass equation on $[0, \infty)$ if
and only if `xStar` is an equilibrium point. -/
theorem isMackeyGlassSol_const_iff (α β c q xStar : ℝ) :
    IsMackeyGlassSol α β c q (fun _ ↦ xStar) ↔ IsMGEquilibrium α β c xStar := by
  refine ⟨fun hsol ↦ ⟨(hsol 0 le_rfl).1, ?_⟩, fun ⟨hx0, hrhs⟩ t _ ↦ ⟨hx0, ?_⟩⟩
  · exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _
      (hsol 0 le_rfl).2 (hasDerivWithinAt_const 0 (Set.Ici 0) xStar)
  · simpa only [hrhs] using hasDerivWithinAt_const t (Set.Ici 0) xStar

/-- **Lyapunov stability** of an equilibrium $x^*$ of the $q$-Mackey--Glass equation on
$[0, \infty)$: for every $\varepsilon > 0$, there exists $\delta > 0$ such that every solution $x$
with $|x(0) - x^*| < \delta$ satisfies $|x(t) - x^*| < \varepsilon$ for all $t \ge 0$. -/
def IsMGLyapunovStable (α β c q xStar : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → ℝ,
    IsMackeyGlassSol α β c q x → |x 0 - xStar| < δ → ∀ t ≥ 0, |x t - xStar| < ε

lemma isMGLyapunovStable_def (α β c q xStar : ℝ) :
    IsMGLyapunovStable α β c q xStar =
      ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → ℝ,
        IsMackeyGlassSol α β c q x → |x 0 - xStar| < δ → ∀ t ≥ 0, |x t - xStar| < ε := rfl

@[simp, grind =]
lemma isMGLyapunovStable_iff (α β c q xStar : ℝ) :
    IsMGLyapunovStable α β c q xStar ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → ℝ,
        IsMackeyGlassSol α β c q x → |x 0 - xStar| < δ → ∀ t ≥ 0, |x t - xStar| < ε := Iff.rfl

/-- **Asymptotic stability** of an equilibrium $x^*$ of the $q$-Mackey--Glass equation on
$[0, \infty)$: $x^*$ is Lyapunov stable and attracts all solutions starting in some neighborhood
of $x^*$. -/
def IsMGAsympStable (α β c q xStar : ℝ) : Prop :=
  IsMGLyapunovStable α β c q xStar ∧
    ∃ δ > 0, ∀ x : ℝ → ℝ,
      IsMackeyGlassSol α β c q x → |x 0 - xStar| < δ → Tendsto x atTop (𝓝 xStar)

lemma isMGAsympStable_def (α β c q xStar : ℝ) :
    IsMGAsympStable α β c q xStar =
      (IsMGLyapunovStable α β c q xStar ∧
        ∃ δ > 0, ∀ x : ℝ → ℝ,
          IsMackeyGlassSol α β c q x → |x 0 - xStar| < δ → Tendsto x atTop (𝓝 xStar)) := rfl

@[simp, grind =]
lemma isMGAsympStable_iff (α β c q xStar : ℝ) :
    IsMGAsympStable α β c q xStar ↔
      IsMGLyapunovStable α β c q xStar ∧
        ∃ δ > 0, ∀ x : ℝ → ℝ,
          IsMackeyGlassSol α β c q x → |x 0 - xStar| < δ → Tendsto x atTop (𝓝 xStar) := Iff.rfl

/-- **Instability** of an equilibrium $x^*$ of the $q$-Mackey--Glass equation on $[0, \infty)$:
negation of Lyapunov stability. -/
def IsMGUnstable (α β c q xStar : ℝ) : Prop := ¬ IsMGLyapunovStable α β c q xStar

lemma isMGUnstable_def (α β c q xStar : ℝ) :
    IsMGUnstable α β c q xStar = ¬ IsMGLyapunovStable α β c q xStar := rfl

@[simp, grind =]
lemma isMGUnstable_iff (α β c q xStar : ℝ) :
    IsMGUnstable α β c q xStar ↔ ¬ IsMGLyapunovStable α β c q xStar := Iff.rfl

end Definitions

/-! ### 2. Global Picard Existence on `[0, ∞)` -/

section GlobalExistence

private lemma hasDerivAt_mackeyGlassGain_aux (α c : ℝ) {v : ℝ}
    (hv : 0 < v ∨ (0 ≤ v ∧ 1 < c)) :
    HasDerivAt (mackeyGlassGain α c) (α * (1 + (1 - c) * v ^ c) / (1 + v ^ c) ^ 2) v := by
  have hv0 : 0 ≤ v := hv.elim le_of_lt And.left
  have hden_ne : 1 + v ^ c ≠ 0 := by linarith [Real.rpow_nonneg hv0 c]
  have hnum : HasDerivAt (fun u : ℝ ↦ α * u) α v := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id v).const_mul α
  have hrpow_cond : v ≠ 0 ∨ 1 ≤ c := hv.elim (fun h ↦ Or.inl h.ne') (fun h ↦ Or.inr h.2.le)
  have hden : HasDerivAt (fun u : ℝ ↦ 1 + u ^ c) (c * v ^ (c - 1)) v :=
    (Real.hasDerivAt_rpow_const hrpow_cond).const_add 1
  have hmul : v * v ^ (c - 1) = v ^ c := by
    rcases hv0.eq_or_lt with rfl | hv_pos
    · rcases hv with hv_lt | ⟨_, hc1⟩
      · exact absurd rfl hv_lt.ne'
      · rw [zero_mul, Real.zero_rpow (by linarith : c ≠ 0)]
    · calc v * v ^ (c - 1) = v ^ (1 : ℝ) * v ^ (c - 1) := by rw [Real.rpow_one]
        _ = v ^ (1 + (c - 1)) := (Real.rpow_add hv_pos 1 (c - 1)).symm
        _ = v ^ c := by ring_nf
  refine (hnum.div hden hden_ne).congr_deriv ?_
  have hmul' : α * v * (c * v ^ (c - 1)) = α * c * v ^ c := by
    calc α * v * (c * v ^ (c - 1)) = α * c * (v * v ^ (c - 1)) := by ring
      _ = α * c * v ^ c := by rw [hmul]
  rw [hmul']; ring

private lemma abs_mackeyGlassGain_deriv_le {α c v : ℝ} (hα : 0 ≤ α) (hc : 2 < c) (hv : 0 ≤ v) :
    |α * (1 + (1 - c) * v ^ c) / (1 + v ^ c) ^ 2| ≤ α * c := by
  let w : ℝ := v ^ c
  have hw : 0 ≤ w := Real.rpow_nonneg hv c
  have hden_pos : 0 < (1 + w) ^ 2 := by positivity
  have hcw : 0 ≤ c * w := mul_nonneg (by linarith) hw
  have hcw2 : 0 ≤ c * w ^ 2 := mul_nonneg (by linarith) (sq_nonneg w)
  have hnum_abs : |1 + (1 - c) * w| ≤ c * (1 + w) ^ 2 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  rw [abs_div, abs_mul, abs_of_nonneg hα, abs_of_pos hden_pos]
  exact (div_le_iff₀ hden_pos).mpr (by nlinarith)

private noncomputable def gainPos (α c v : ℝ) : ℝ := mackeyGlassGain α c (max v 0)

private lemma gainPos_nonneg {α c : ℝ} (hα : 0 ≤ α) (v : ℝ) : 0 ≤ gainPos α c v := by
  dsimp only [gainPos, mackeyGlassGain]
  have hm : 0 ≤ max v 0 := le_max_right v 0
  exact div_nonneg (mul_nonneg hα hm) (by linarith [Real.rpow_nonneg hm c])

private lemma abs_gainPos_sub_le {α c : ℝ} (hα : 0 ≤ α) (hc : 2 < c) (u v : ℝ) :
    |gainPos α c u - gainPos α c v| ≤ α * c * |u - v| := by
  have hc1 : 1 < c := by linarith
  have hderiv : ∀ z ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (mackeyGlassGain α c)
        (α * (1 + (1 - c) * z ^ c) / (1 + z ^ c) ^ 2) (Set.Ici 0) z :=
    fun z hz ↦ (hasDerivAt_mackeyGlassGain_aux α c (Or.inr ⟨hz, hc1⟩)).hasDerivWithinAt
  have hbound : ∀ z ∈ Set.Ici (0 : ℝ),
      ‖α * (1 + (1 - c) * z ^ c) / (1 + z ^ c) ^ 2‖ ≤ α * c := fun z hz ↦ by
    rw [Real.norm_eq_abs]; exact abs_mackeyGlassGain_deriv_le hα hc hz
  have hmvt := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (le_max_right v 0) (le_max_right u 0)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  exact hmvt.trans (mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs u v 0) (by positivity))

private lemma continuous_gainPos {α c : ℝ} (hα : 0 ≤ α) (hc : 2 < c) :
    Continuous (gainPos α c) := by
  rw [Metric.continuous_iff]; intro v ε hε
  let L : ℝ := α * c + 1
  have hL_pos : 0 < L := by positivity
  refine ⟨ε / L, div_pos hε hL_pos, fun u huv ↦ ?_⟩
  rw [Real.dist_eq] at huv ⊢
  calc |gainPos α c u - gainPos α c v|
      ≤ α * c * |u - v| := abs_gainPos_sub_le hα hc u v
    _ ≤ L * |u - v| := mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) (abs_nonneg _)
    _ < L * (ε / L) := mul_lt_mul_of_pos_left huv hL_pos
    _ = ε := mul_div_cancel₀ ε hL_pos.ne'

private noncomputable def picardIter (α β c q x₀ : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ x₀
  | n + 1 => fun t ↦ Real.exp (-β * t) *
      (x₀ + ∫ s in (0 : ℝ)..t, Real.exp (β * s) * gainPos α c (picardIter α β c q x₀ n (q * s)))

private lemma continuous_picardIter {α : ℝ} (β : ℝ) {c : ℝ} (q x₀ : ℝ) (hα : 0 ≤ α) (hc : 2 < c)
    (n : ℕ) : Continuous (picardIter α β c q x₀ n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hH : Continuous fun s : ℝ ↦
        Real.exp (β * s) * gainPos α c (picardIter α β c q x₀ n (q * s)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        ((continuous_gainPos hα hc).comp (ih.comp (continuous_const.mul continuous_id)))
    have hprim : Continuous fun t : ℝ ↦
        ∫ s in (0 : ℝ)..t, Real.exp (β * s) * gainPos α c (picardIter α β c q x₀ n (q * s)) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (intervalIntegral.integral_hasDerivAt_right (hH.intervalIntegrable 0 t)
          (hH.stronglyMeasurableAtFilter volume (𝓝 t)) hH.continuousAt).continuousAt
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.add hprim)

private lemma picardIter_zero_apply (α β c q x₀ : ℝ) :
    ∀ n : ℕ, picardIter α β c q x₀ n 0 = x₀
  | 0 => rfl
  | _ + 1 => by simp [picardIter]

private lemma picardIter_nonneg {α β c q x₀ : ℝ} (hα : 0 ≤ α) (hx₀ : 0 ≤ x₀) :
    ∀ (n : ℕ) {t : ℝ}, 0 ≤ t → 0 ≤ picardIter α β c q x₀ n t
  | 0, _, _ => hx₀
  | n + 1, t, ht => by
    dsimp only [picardIter]
    have hint : 0 ≤ ∫ s in (0 : ℝ)..t,
        Real.exp (β * s) * gainPos α c (picardIter α β c q x₀ n (q * s)) :=
      intervalIntegral.integral_nonneg ht fun s _ ↦
        mul_nonneg (Real.exp_pos _).le (gainPos_nonneg hα _)
    exact mul_nonneg (Real.exp_pos _).le (add_nonneg hx₀ hint)

private lemma picardIter_diff_bound {α β c q x₀ : ℝ} (T : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hc : 2 < c) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∃ K ≥ 0, ∀ (n : ℕ), ∀ t ∈ Set.Icc (0 : ℝ) T,
      |picardIter α β c q x₀ (n + 1) t - picardIter α β c q x₀ n t| ≤
        K * (α * c * t) ^ n / (n.factorial : ℝ) := by
  let x := picardIter α β c q x₀
  have hx_cont : ∀ n, Continuous (x n) := continuous_picardIter β q x₀ hα.le hc
  have hcont01 : ContinuousOn (fun t ↦ |x 1 t - x 0 t|) (Set.Icc 0 T) :=
    ((hx_cont 1).sub (hx_cont 0)).abs.continuousOn
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.bddAbove_image hcont01
  let K : ℝ := max M₁ 0
  refine ⟨K, le_max_right M₁ 0, fun n ↦ ?_⟩
  induction n with
  | zero =>
    intro t ht
    simpa only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] using
      (hM₁ ⟨t, ht, rfl⟩).trans (le_max_left M₁ 0)
  | succ n ih =>
    intro t ht
    let L : ℝ := α * c
    have hL_pos : 0 < L := mul_pos hα (by linarith)
    let Hn : ℕ → ℝ → ℝ := fun k s ↦ Real.exp (β * s) * gainPos α c (x k (q * s))
    have hHn_cont : ∀ k, Continuous (Hn k) := fun k ↦
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        ((continuous_gainPos hα.le hc).comp ((hx_cont k).comp (continuous_const.mul continuous_id)))
    let Δf : ℝ → ℝ := fun s ↦
      Real.exp (-β * (t - s)) * (gainPos α c (x (n + 1) (q * s)) - gainPos α c (x n (q * s)))
    have hdiff_eq : x (n + 2) t - x (n + 1) t = ∫ s in (0 : ℝ)..t, Δf s := by
      change Real.exp (-β * t) * (x₀ + ∫ s in (0 : ℝ)..t, Hn (n + 1) s) -
          Real.exp (-β * t) * (x₀ + ∫ s in (0 : ℝ)..t, Hn n s) = ∫ s in (0 : ℝ)..t, Δf s
      rw [← mul_sub, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub ((hHn_cont (n + 1)).intervalIntegrable 0 t)
          ((hHn_cont n).intervalIntegrable 0 t),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [Hn, Δf]; rw [← mul_sub, ← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hdiff_eq]
    have hΔf_cont : Continuous Δf :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
        (((continuous_gainPos hα.le hc).comp
            ((hx_cont (n + 1)).comp (continuous_const.mul continuous_id))).sub
          ((continuous_gainPos hα.le hc).comp
            ((hx_cont n).comp (continuous_const.mul continuous_id))))
    have hnorm : |∫ s in (0 : ℝ)..t, Δf s| ≤ ∫ s in (0 : ℝ)..t, |Δf s| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := Δf) ht.1
    have hrhs_int : IntervalIntegrable
        (fun s : ℝ ↦ (K * L ^ (n + 1) / (n.factorial : ℝ)) * s ^ n) volume 0 t :=
      (continuous_const.mul (continuous_pow n)).intervalIntegrable 0 t
    have hmono := intervalIntegral.integral_mono_on ht.1
      (hΔf_cont.abs.intervalIntegrable 0 t) hrhs_int fun s hs ↦ by
      have hexp_le : Real.exp (-β * (t - s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hs.2))
      have hqs_mem : q * s ∈ Set.Icc (0 : ℝ) T :=
        ⟨mul_nonneg hq0 hs.1, ((mul_le_of_le_one_left hs.1 hq1).trans hs.2).trans ht.2⟩
      have hqs_le : q * s ≤ s := mul_le_of_le_one_left hs.1 hq1
      have hlip := abs_gainPos_sub_le hα.le hc (x (n + 1) (q * s)) (x n (q * s))
      have hih := ih (q * s) hqs_mem
      have hstep : K * (L * (q * s)) ^ n / (n.factorial : ℝ) ≤
          K * (L * s) ^ n / (n.factorial : ℝ) := by
        have h1 : 0 ≤ L * (q * s) := mul_nonneg hL_pos.le (mul_nonneg hq0 hs.1)
        have hK0 : 0 ≤ K := le_max_right M₁ 0
        gcongr
      dsimp only [Δf]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-β * (t - s)) *
            |gainPos α c (x (n + 1) (q * s)) - gainPos α c (x n (q * s))|
          ≤ 1 * (L * |x (n + 1) (q * s) - x n (q * s)|) :=
            mul_le_mul hexp_le hlip (abs_nonneg _) zero_le_one
        _ ≤ 1 * (L * (K * (L * s) ^ n / (n.factorial : ℝ))) := by gcongr; exact hih.trans hstep
        _ = (K * L ^ (n + 1) / (n.factorial : ℝ)) * s ^ n := by rw [mul_pow, pow_succ]; ring
    have hpow_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun z : ℝ ↦ z ^ (n + 1) / ((n : ℝ) + 1)) (s ^ n) s := fun s _ ↦ by
      refine ((hasDerivAt_pow (n + 1) s).div_const ((n : ℝ) + 1)).congr_deriv ?_
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]; field_simp [hn1]
    have hint_s : ∫ s in (0 : ℝ)..t, s ^ n = t ^ (n + 1) / ((n : ℝ) + 1) := by
      simpa only [zero_pow (Nat.succ_ne_zero n), zero_div, sub_zero] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt hpow_deriv
          ((continuous_pow n).intervalIntegrable 0 t)
    have hint_pow : (∫ s in (0 : ℝ)..t, (K * L ^ (n + 1) / (n.factorial : ℝ)) * s ^ n) =
        K * (L * t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      rw [intervalIntegral.integral_const_mul, hint_s, mul_pow, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_succ]
      have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hfac_ne, hn1_ne]; dsimp only [L]; ring
    exact (hnorm.trans hmono).trans_eq hint_pow

private lemma hasDerivWithinAt_integral_Ici {H : ℝ → ℝ} (hH : ContinuousOn H (Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun w ↦ ∫ s in (0 : ℝ)..w, H s) (H t) (Set.Ici 0) t := by
  have hInt : IntervalIntegrable H volume 0 t :=
    (hH.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  rcases ht.eq_or_lt with rfl | ht_pos
  · exact intervalIntegral.integral_hasDerivWithinAt_right hInt
      ((hH.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
        measurableSet_Ioi 0)
      ((hH 0 le_rfl).mono Set.Ioi_subset_Ici_self)
  · have hH_ioi : ContinuousOn H (Set.Ioi 0) := hH.mono Set.Ioi_subset_Ici_self
    exact (intervalIntegral.integral_hasDerivAt_right hInt
      (hH_ioi.stronglyMeasurableAtFilter isOpen_Ioi t ht_pos)
      (hH_ioi.continuousAt (Ioi_mem_nhds ht_pos))).hasDerivWithinAt

private noncomputable def picardLim (α β c q x₀ t : ℝ) : ℝ :=
  x₀ + ∑' n : ℕ, (picardIter α β c q x₀ (n + 1) t - picardIter α β c q x₀ n t)

private lemma picardLim_conv_Icc {α β c q : ℝ} (x₀ T : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hc : 2 < c) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ContinuousOn (picardLim α β c q x₀) (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T,
        Tendsto (fun N ↦ picardIter α β c q x₀ N t) atTop (𝓝 (picardLim α β c q x₀ t))) ∧
      ∃ u : ℕ → ℝ, Summable u ∧
        ∀ N : ℕ, ∀ t ∈ Set.Icc 0 T,
          |picardLim α β c q x₀ t - picardIter α β c q x₀ N t| ≤ ∑' k : ℕ, u (k + N) := by
  let xSeq := picardIter α β c q x₀
  obtain ⟨K, _, hK⟩ := picardIter_diff_bound (q := q) (x₀ := x₀) T hα hβ hc hq0 hq1
  let u : ℕ → ℝ := fun n ↦ K * ((α * c * T) ^ n / (n.factorial : ℝ))
  have hu_sum : Summable u := (Real.summable_pow_div_factorial (α * c * T)).mul_left K
  have hterm_le : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T, |xSeq (n + 1) t - xSeq n t| ≤ u n := by
    intro n t ht
    have hpow : (α * c * t) ^ n ≤ (α * c * T) ^ n :=
      pow_le_pow_left₀ (mul_nonneg (mul_pos hα (by linarith)).le ht.1)
        (mul_le_mul_of_nonneg_left ht.2 (mul_pos hα (by linarith)).le) n
    exact (hK n t ht).trans ((by gcongr :
      K * (α * c * t) ^ n / (n.factorial : ℝ) ≤ K * (α * c * T) ^ n / (n.factorial : ℝ)).trans_eq
      (mul_div_assoc K _ _))
  have hcont_tsum : ContinuousOn (fun t ↦ ∑' n : ℕ, (xSeq (n + 1) t - xSeq n t)) (Set.Icc 0 T) :=
    continuousOn_tsum
      (fun n ↦ ((continuous_picardIter β q x₀ hα.le hc (n + 1)).sub
        (continuous_picardIter β q x₀ hα.le hc n)).continuousOn)
      hu_sum (fun n t ht ↦ by simpa only [Real.norm_eq_abs] using hterm_le n t ht)
  have htend_pt : ∀ t ∈ Set.Icc 0 T, Tendsto (fun N ↦ xSeq N t) atTop
      (𝓝 (picardLim α β c q x₀ t)) := by
    intro t ht
    have hsum_t : Summable fun n : ℕ ↦ xSeq (n + 1) t - xSeq n t :=
      .of_norm_bounded hu_sum fun n ↦ by simpa only [Real.norm_eq_abs] using hterm_le n t ht
    have htele : ∀ N : ℕ, x₀ + (∑ n ∈ Finset.range N, (xSeq (n + 1) t - xSeq n t)) = xSeq N t :=
      fun N ↦ by
        rw [Finset.sum_range_sub (fun n ↦ xSeq n t) N]
        change x₀ + (xSeq N t - x₀) = xSeq N t; ring
    exact ((tendsto_const_nhds (x := x₀)).add hsum_t.hasSum.tendsto_sum_nat).congr htele
  refine ⟨continuousOn_const.add hcont_tsum, htend_pt, u, hu_sum, fun N t ht ↦ ?_⟩
  have hsum_t : Summable fun n : ℕ ↦ xSeq (n + 1) t - xSeq n t :=
    .of_norm_bounded hu_sum fun n ↦ by simpa only [Real.norm_eq_abs] using hterm_le n t ht
  have hshift_t : Summable fun k : ℕ ↦ xSeq (k + N + 1) t - xSeq (k + N) t :=
    (summable_nat_add_iff N).mpr hsum_t
  have hshift_u : Summable fun k : ℕ ↦ u (k + N) := (summable_nat_add_iff N).mpr hu_sum
  have hdiff_eq : picardLim α β c q x₀ t - xSeq N t =
      ∑' k : ℕ, (xSeq (k + N + 1) t - xSeq (k + N) t) := by
    have hsplit := hsum_t.sum_add_tsum_nat_add N
    have htele : ∑ i ∈ Finset.range N, (xSeq (i + 1) t - xSeq i t) = xSeq N t - x₀ := by
      simpa only [xSeq, picardIter] using Finset.sum_range_sub (fun n ↦ xSeq n t) N
    dsimp only [picardLim, xSeq]; linarith
  rw [hdiff_eq]
  calc |∑' k : ℕ, (xSeq (k + N + 1) t - xSeq (k + N) t)|
      ≤ ∑' k : ℕ, |xSeq (k + N + 1) t - xSeq (k + N) t| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hshift_t.norm
    _ ≤ ∑' k : ℕ, u (k + N) :=
        hshift_t.abs.tsum_le_tsum (fun k ↦ hterm_le (k + N) t ht) hshift_u

/-- **Global Picard existence on $[0, \infty)$**: for $\alpha > 0$, $\beta > 0$, $c > 2$,
$0 \le q \le 1$, and any nonnegative initial condition $x_0 \ge 0$, there exists a global
nonnegative solution $x : \mathbb{R} \to \mathbb{R}$ of the $q$-Mackey--Glass equation on
$[0, \infty)$ with $x(0) = x_0$. -/
theorem exists_isMackeyGlassSol {α β c q x₀ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : 2 < c)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hx₀ : 0 ≤ x₀) :
    ∃ x : ℝ → ℝ, x 0 = x₀ ∧ IsMackeyGlassSol α β c q x := by
  let xSeq := picardIter α β c q x₀
  let xLim := picardLim α β c q x₀
  have hxLim_zero : xLim 0 = x₀ := by simp [xLim, picardLim, picardIter_zero_apply]
  have hconv_Icc := fun T : ℝ ↦ picardLim_conv_Icc x₀ T hα hβ hc hq0 hq1
  have hxLim_nonneg : ∀ t ≥ 0, 0 ≤ xLim t := fun t ht ↦
    ge_of_tendsto ((hconv_Icc t).2.1 t ⟨ht, le_rfl⟩)
      (Eventually.of_forall fun N ↦ picardIter_nonneg hα.le hx₀ N ht)
  have hxLim_cont : ContinuousOn xLim (Set.Ici 0) := fun t ht ↦ by
    have hmem : Set.Icc 0 (t + 1) ∈ 𝓝[Set.Ici 0] t :=
      Filter.mem_of_superset
        (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one t))))
        fun s hs ↦ ⟨hs.1, hs.2.le⟩
    exact (((hconv_Icc (t + 1)).1) t ⟨ht, (lt_add_one t).le⟩).mono_of_mem_nhdsWithin hmem
  let H : ℝ → ℝ := fun s ↦ Real.exp (β * s) * mackeyGlassGain α c (xLim (q * s))
  have hH_eq_gainPos : ∀ s ≥ 0, H s = Real.exp (β * s) * gainPos α c (xLim (q * s)) := fun s hs ↦ by
    dsimp only [H, gainPos]; rw [max_eq_left (hxLim_nonneg (q * s) (mul_nonneg hq0 hs))]
  have hH_cont : ContinuousOn H (Set.Ici 0) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((continuous_gainPos hα.le hc).comp_continuousOn
        (hxLim_cont.comp (continuous_const.mul continuous_id).continuousOn
          fun s hs ↦ mul_nonneg hq0 hs))).congr fun s hs ↦ hH_eq_gainPos s hs
  have hint_eq : ∀ t ≥ 0, xLim t = Real.exp (-β * t) * (x₀ + ∫ s in (0 : ℝ)..t, H s) := by
    intro t ht
    obtain ⟨_, htend_pt, u, _, htail⟩ := hconv_Icc t
    have htend_lhs : Tendsto (fun N ↦ xSeq (N + 1) t) atTop (𝓝 (xLim t)) :=
      (htend_pt t ⟨ht, le_rfl⟩).comp (tendsto_add_atTop_nat 1)
    have htend_int : Tendsto (fun N : ℕ ↦
          ∫ s in (0 : ℝ)..t, Real.exp (β * s) * gainPos α c (xSeq N (q * s)))
        atTop (𝓝 (∫ s in (0 : ℝ)..t, H s)) := by
      rw [Metric.tendsto_atTop]
      have hzero := _root_.tendsto_sum_nat_add u
      let C : ℝ := t * (Real.exp (β * t) * (α * c)) + 1
      have hC_pos : 0 < C := by positivity
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hzero) (ε / C) (div_pos hε hC_pos)
      refine ⟨N₀, fun N hN ↦ ?_⟩
      let tailN : ℝ := ∑' k : ℕ, u (k + N)
      have htailN_nonneg : 0 ≤ tailN :=
        (abs_nonneg (xLim t - xSeq N t)).trans (htail N t ⟨ht, le_rfl⟩)
      have htailN_lt : tailN < ε / C := by
        have hd := hN₀ N hN
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg htailN_nonneg] at hd
      have hHN_cont : Continuous fun s : ℝ ↦ Real.exp (β * s) * gainPos α c (xSeq N (q * s)) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          ((continuous_gainPos hα.le hc).comp
            ((continuous_picardIter β q x₀ hα.le hc N).comp (continuous_const.mul continuous_id)))
      have hH_int : IntervalIntegrable H volume 0 t :=
        (hH_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
      have hHN_int : IntervalIntegrable
          (fun s : ℝ ↦ Real.exp (β * s) * gainPos α c (xSeq N (q * s))) volume 0 t :=
        hHN_cont.intervalIntegrable 0 t
      let δH : ℝ → ℝ := fun s ↦ Real.exp (β * s) * gainPos α c (xSeq N (q * s)) - H s
      rw [Real.dist_eq, ← intervalIntegral.integral_sub hHN_int hH_int]
      have hnorm : |∫ s in (0 : ℝ)..t, δH s| ≤ ∫ s in (0 : ℝ)..t, |δH s| := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (f := δH) ht
      have hdiff_cont : ContinuousOn (fun s ↦ |δH s|) (Set.Icc 0 t) :=
        (hHN_cont.continuousOn.sub (hH_cont.mono Set.Icc_subset_Ici_self)).abs
      have hmono := intervalIntegral.integral_mono_on ht
        (hdiff_cont.intervalIntegrable_of_Icc ht)
        (intervalIntegrable_const (μ := volume)
          (c := Real.exp (β * t) * (α * c) * tailN)) fun s hs ↦ by
        dsimp only [δH]
        rw [hH_eq_gainPos s hs.1, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), abs_sub_comm]
        have hexp_le : Real.exp (β * s) ≤ Real.exp (β * t) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hβ.le)
        have hqs_mem : q * s ∈ Set.Icc (0 : ℝ) t :=
          ⟨mul_nonneg hq0 hs.1, (mul_le_of_le_one_left hs.1 hq1).trans hs.2⟩
        have hlip := (abs_gainPos_sub_le hα.le hc (xLim (q * s)) (xSeq N (q * s))).trans
          (mul_le_mul_of_nonneg_left (htail N (q * s) hqs_mem) (by positivity))
        calc Real.exp (β * s) * |gainPos α c (xLim (q * s)) - gainPos α c (xSeq N (q * s))|
            ≤ Real.exp (β * t) * (α * c * tailN) :=
              mul_le_mul hexp_le hlip (abs_nonneg _) (Real.exp_pos _).le
          _ = Real.exp (β * t) * (α * c) * tailN := by ring
      have hconst_int : (∫ _ in (0 : ℝ)..t, Real.exp (β * t) * (α * c) * tailN) =
          t * (Real.exp (β * t) * (α * c)) * tailN := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      calc |∫ s in (0 : ℝ)..t, δH s|
          ≤ t * (Real.exp (β * t) * (α * c)) * tailN :=
            (hnorm.trans hmono).trans_eq hconst_int
        _ ≤ C * tailN :=
            mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) htailN_nonneg
        _ < C * (ε / C) := mul_lt_mul_of_pos_left htailN_lt hC_pos
        _ = ε := mul_div_cancel₀ ε hC_pos.ne'
    have htend_rhs : Tendsto (fun N ↦ xSeq (N + 1) t) atTop
        (𝓝 (Real.exp (-β * t) * (x₀ + ∫ s in (0 : ℝ)..t, H s))) :=
      ((tendsto_const_nhds (x := x₀)).add htend_int).const_mul (Real.exp (-β * t))
    exact tendsto_nhds_unique htend_lhs htend_rhs
  refine ⟨xLim, hxLim_zero, fun t ht ↦ ⟨hxLim_nonneg t ht, ?_⟩⟩
  let R : ℝ → ℝ := fun w ↦ Real.exp (-β * w) * (x₀ + ∫ s in (0 : ℝ)..w, H s)
  have hexp_d : HasDerivWithinAt (fun w ↦ Real.exp (-β * w)) (-β * Real.exp (-β * t))
      (Set.Ici 0) t := by
    simpa only [id_eq, mul_one, mul_comm (Real.exp (-β * t)) (-β)] using
      ((hasDerivAt_id t).const_mul (-β)).exp.hasDerivWithinAt (s := Set.Ici 0)
  have hint_d : HasDerivWithinAt (fun w ↦ x₀ + ∫ s in (0 : ℝ)..w, H s) (H t) (Set.Ici 0) t :=
    (hasDerivWithinAt_integral_Ici hH_cont ht).const_add x₀
  have hR_d : HasDerivWithinAt R (mackeyGlassRHS α β c (xLim t) (xLim (q * t)))
      (Set.Ici 0) t := by
    refine (hexp_d.mul hint_d).congr_deriv ?_
    have hexp_cancel : Real.exp (-β * t) * Real.exp (β * t) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    dsimp only [H, mackeyGlassRHS]
    calc -β * Real.exp (-β * t) * (x₀ + ∫ s in (0 : ℝ)..t, H s) +
          Real.exp (-β * t) * (Real.exp (β * t) * mackeyGlassGain α c (xLim (q * t)))
        = -β * (Real.exp (-β * t) * (x₀ + ∫ s in (0 : ℝ)..t, H s)) +
            (Real.exp (-β * t) * Real.exp (β * t)) * mackeyGlassGain α c (xLim (q * t)) := by
          ring
      _ = -β * xLim t + mackeyGlassGain α c (xLim (q * t)) := by
          rw [← hint_eq t ht, hexp_cancel, one_mul]
  exact hR_d.congr (fun s hs ↦ hint_eq s hs) (hint_eq t ht)

end GlobalExistence

/-! ### 3. Equilibria, Linearizations, and Bifurcation Thresholds -/

section EquilibriaAndLinearizations

/-- Positive equilibrium $x_2^* = \left(\frac{\alpha - \beta}{\beta}\right)^{1/c}$ of the
$q$-Mackey--Glass equation for $\alpha > \beta > 0$. -/
noncomputable def mackeyGlassEqPos (α β c : ℝ) : ℝ := ((α - β) / β) ^ (1 / c)

lemma mackeyGlassEqPos_def (α β c : ℝ) : mackeyGlassEqPos α β c = ((α - β) / β) ^ (1 / c) := rfl

/-- For $\alpha > \beta > 0$, the equilibrium `mackeyGlassEqPos α β c` is strictly positive. -/
theorem mackeyGlassEqPos_pos {α β : ℝ} (hβ : 0 < β) (hβα : β < α) (c : ℝ) :
    0 < mackeyGlassEqPos α β c :=
  Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hβα) hβ) (1 / c)

private lemma mackeyGlassEqPos_rpow {α β c : ℝ} (hβ : 0 < β) (hβα : β < α) (hc : c ≠ 0) :
    mackeyGlassEqPos α β c ^ c = (α - β) / β := by
  have hpos : 0 < (α - β) / β := div_pos (sub_pos.mpr hβα) hβ
  rw [mackeyGlassEqPos_def, ← Real.rpow_mul hpos.le, one_div_mul_cancel hc, Real.rpow_one]

/-- The origin $x_1^* = 0$ is an equilibrium point of the $q$-Mackey--Glass equation for all real
parameters $\alpha, \beta, c$. -/
theorem isMGEquilibrium_zero (α β c : ℝ) : IsMGEquilibrium α β c 0 := by simp [IsMGEquilibrium]

/-- For $\alpha > \beta > 0$ and $c \ne 0$, the point
$x_2^* = \left(\frac{\alpha - \beta}{\beta}\right)^{1/c}$ is a positive equilibrium of the
$q$-Mackey--Glass equation. -/
theorem isMGEquilibrium_eqPos {α β c : ℝ} (hβ : 0 < β) (hβα : β < α) (hc : c ≠ 0) :
    IsMGEquilibrium α β c (mackeyGlassEqPos α β c) := by
  have hx2 : 0 < mackeyGlassEqPos α β c := mackeyGlassEqPos_pos hβ hβα c
  have hα : 0 < α := hβ.trans hβα
  refine ⟨hx2.le, ?_⟩
  rw [mackeyGlassRHS_apply, mackeyGlassGain_apply, mackeyGlassEqPos_rpow hβ hβα hc]
  field_simp [hβ.ne', hα.ne']; ring

/-- For even integer exponents $c = 2k$ ($k \ne 0$) and $\alpha > \beta > 0$, the negative constant
$-x_2^*$ solves the even-exponent $q$-Mackey--Glass equation on $[0, \infty)$. -/
theorem isMackeyGlassEvenSol_const_neg_eqPos {α β : ℝ} (hβ : 0 < β) (hβα : β < α)
    {k : ℕ} (hk : k ≠ 0) (q : ℝ) :
    IsMackeyGlassEvenSol α β k q (fun _ ↦ -mackeyGlassEqPos α β (2 * (k : ℝ))) := by
  have hc_ne : (2 * (k : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hk)
  have heq := isMGEquilibrium_eqPos hβ hβα hc_ne
  have hsol_pos : IsMackeyGlassSol α β (2 * (k : ℝ)) q
      (fun _ ↦ mackeyGlassEqPos α β (2 * (k : ℝ))) :=
    (isMackeyGlassSol_const_iff α β (2 * (k : ℝ)) q _).mpr heq
  exact ((isMackeyGlassSol_even_iff_of_nonneg (fun _ _ ↦ heq.1)).mp hsol_pos).neg

/-- Derivative of `mackeyGlassGain α c` at $x_1^* = 0$ equals $\alpha$ whenever $c > 1$. -/
theorem hasDerivAt_mackeyGlassGain_zero (α : ℝ) {c : ℝ} (hc : 1 < c) :
    HasDerivAt (mackeyGlassGain α c) α 0 := by
  refine (hasDerivAt_mackeyGlassGain_aux α c (Or.inr ⟨le_rfl, hc⟩)).congr_deriv ?_
  rw [Real.zero_rpow (by linarith : c ≠ 0)]; ring

/-- **Linearized instability at $x_1^* = 0$**: for $\beta < \alpha$ and $0 < q < 1$, the
pantograph linearization $\dot{x}(t) = -\beta x(t) + \alpha x(qt)$ at $0$ is unstable. -/
theorem mackeyGlass_linearized_zero_unstable {α β q : ℝ} (hβα : β < α)
    (hq0 : 0 < q) (hq1 : q < 1) : IsUnstable (-β) α q :=
  pantograph_unstable_of_add_pos (by linarith) hq0 hq1

private lemma mackeyGlassGain_ge_linear_near_zero {α β c v : ℝ} (hβ : 0 < β) (hβα : β < α)
    (hc : 2 < c) (hv0 : 0 ≤ v) (hvu : v ≤ (α - β) / (2 * (α + β))) :
    ((α + β) / 2) * v ≤ mackeyGlassGain α c v := by
  rcases hv0.eq_or_lt with rfl | hv_pos
  · simp
  · have hα_pos : 0 < α := hβ.trans hβα
    have hv_lt_one : v < 1 := hvu.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))
    have hvc_le_v : v ^ c ≤ v := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hv_pos hv_lt_one.le (by linarith : (1 : ℝ) ≤ c)
    have hvc_le : v ^ c ≤ (α - β) / (α + β) := by
      refine hvc_le_v.trans (hvu.trans ?_)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hden_pos : 0 < 1 + v ^ c := by linarith [Real.rpow_pos_of_pos hv_pos c]
    rw [mackeyGlassGain_apply, le_div_iff₀ hden_pos]
    have h1 : ((α + β) / 2) * (1 + v ^ c) ≤ α := by
      calc ((α + β) / 2) * (1 + v ^ c)
          ≤ ((α + β) / 2) * (1 + (α - β) / (α + β)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = α := by field_simp [(by positivity : α + β ≠ 0)]; ring
    calc ((α + β) / 2) * v * (1 + v ^ c)
        = (((α + β) / 2) * (1 + v ^ c)) * v := by ring
      _ ≤ α * v := mul_le_mul_of_nonneg_right h1 hv_pos.le

private lemma ge_initial_of_superSol {α β c q η x₀ : ℝ} {x : ℝ → ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hη_pos : 0 < η) (hη : β < η) (hx₀_pos : 0 < x₀) (hx0_eq : x 0 = x₀)
    (hx_sol : IsMackeyGlassSol α β c q x)
    (hderiv_lb : ∀ t ≥ 0, -β * x t + η * x (q * t) ≤ mackeyGlassRHS α β c (x t) (x (q * t))) :
    ∀ t ≥ 0, x₀ ≤ x t := by
  have hx_cont : ContinuousOn x (Set.Ici 0) := hx_sol.continuousOn_Ici
  have hd0 : HasDerivWithinAt x (mackeyGlassRHS α β c x₀ x₀) (Set.Ioi 0) 0 := by
    simpa only [mul_zero, hx0_eq] using
      (hx_sol.hasDerivWithinAt le_rfl).mono Set.Ioi_subset_Ici_self
  have hd0_pos : 0 < mackeyGlassRHS α β c x₀ x₀ := by
    have hlb0 := hderiv_lb 0 le_rfl
    rw [mul_zero, hx0_eq] at hlb0; linarith [mul_pos (sub_pos.mpr hη) hx₀_pos]
  obtain ⟨δ₁, hδ₁, hδ₁_slope⟩ := Metric.mem_nhdsWithin_iff.mp
    (((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl 0)).mp hd0).eventually
      (lt_mem_nhds hd0_pos))
  have hδ₁_gt : ∀ s ∈ Set.Ioc (0 : ℝ) (δ₁ / 2), x₀ < x s := fun s hs ↦ by
    have hsl : 0 < slope x 0 s := hδ₁_slope ⟨by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hs.1]
      linarith [hs.2], hs.1⟩
    rw [slope_def_field, sub_zero, hx0_eq, div_pos_iff_of_pos_right hs.1] at hsl; linarith
  by_contra hnot; push Not at hnot; obtain ⟨t₀, ht₀_ge, ht₀_lt⟩ := hnot
  have ht₀_gt : δ₁ / 2 < t₀ := by
    by_contra hle; rcases eq_or_lt_of_le ht₀_ge with rfl | ht₀_pos
    · linarith [hx0_eq]
    · linarith [hδ₁_gt t₀ ⟨ht₀_pos, le_of_not_gt hle⟩]
  let S : Set ℝ := Set.Ici (δ₁ / 2) ∩ x ⁻¹' Set.Iic x₀
  have hS_closed : IsClosed S :=
    (hx_cont.mono (Set.Ici_subset_Ici.mpr (half_pos hδ₁).le)).preimage_isClosed_of_isClosed
      isClosed_Ici isClosed_Iic
  have hS_bdd : BddBelow S := ⟨δ₁ / 2, fun _ hs ↦ hs.1⟩
  let T : ℝ := sInf S
  have hT_mem : T ∈ S := hS_closed.csInf_mem ⟨t₀, ht₀_gt.le, ht₀_lt.le⟩ hS_bdd
  have hT_pos : 0 < T := (half_pos hδ₁).trans_le hT_mem.1
  have hge_before : ∀ s ∈ Set.Ico (0 : ℝ) T, x₀ ≤ x s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · exact hx0_eq.symm.le
    · by_cases hsδ : s ≤ δ₁ / 2
      · exact (hδ₁_gt s ⟨hs_pos, hsδ⟩).le
      · by_contra hslt
        linarith [hs.2, csInf_le hS_bdd ⟨(lt_of_not_ge hsδ).le, (lt_of_not_ge hslt).le⟩]
  have hT_ge : x₀ ≤ x T := ge_of_tendsto
    ((hx_cont.continuousAt (Ici_mem_nhds hT_pos)).continuousWithinAt (s := Set.Iio T))
    (by filter_upwards [Ico_mem_nhdsLT hT_pos] with s hs; exact hge_before s hs)
  have hxT : x T = x₀ := le_antisymm hT_mem.2 hT_ge
  have hderiv_le : mackeyGlassRHS α β c (x T) (x (q * T)) ≤ 0 := by
    have hdT := (hx_sol.hasDerivWithinAt hT_pos.le).hasDerivAt (Ici_mem_nhds hT_pos)
    refine le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (s := Set.Iio T)
      (lt_irrefl T)).mp (hdT.hasDerivWithinAt (s := Set.Iio T))) ?_
    filter_upwards [Ico_mem_nhdsLT hT_pos] with s hs; rw [slope_def_field, hxT]
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hge_before s hs)) (sub_neg.mpr hs.2).le
  have hqT_ge :=
    hge_before (q * T) ⟨mul_nonneg hq0.le hT_pos.le, mul_lt_of_lt_one_left hT_pos hq1⟩
  have hlbT := hderiv_lb T hT_pos.le
  rw [hxT] at hlbT hderiv_le; nlinarith [mul_pos (sub_pos.mpr hη) hx₀_pos]

/-- **Nonlinear instability of $x_1^* = 0$**: for $0 < \beta < \alpha$, $c > 2$, and $0 < q < 1$,
the trivial equilibrium $0$ of the nonlinear $q$-Mackey--Glass equation is Lyapunov unstable. -/
theorem mackeyGlass_zero_unstable {α β c q : ℝ} (hβ : 0 < β) (hβα : β < α) (hc : 2 < c)
    (hq0 : 0 < q) (hq1 : q < 1) : IsMGUnstable α β c q 0 := by
  intro hstab
  have hα : 0 < α := hβ.trans hβα
  let u₀ : ℝ := (α - β) / (2 * (α + β))
  have hu₀_pos : 0 < u₀ := div_pos (sub_pos.mpr hβα) (by positivity)
  let η : ℝ := (α + β) / 2
  have hη_gt_β : β < η := by dsimp only [η]; linarith
  have hη_pos : 0 < η := hβ.trans hη_gt_β
  obtain ⟨δ, hδ_pos, hδ⟩ := hstab u₀ hu₀_pos
  let x₀ : ℝ := min (δ / 2) (u₀ / 2)
  have hx₀_pos : 0 < x₀ := lt_min (half_pos hδ_pos) (half_pos hu₀_pos)
  obtain ⟨x, hx0_eq, hx_sol⟩ := exists_isMackeyGlassSol hα hβ hc hq0.le hq1.le hx₀_pos.le
  have hx0_lt_δ : |x 0 - 0| < δ := by
    rw [sub_zero, hx0_eq, abs_of_pos hx₀_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hx_lt_u₀ : ∀ t ≥ 0, x t < u₀ := fun t ht ↦ by
    have hlt := hδ x hx_sol hx0_lt_δ t ht
    rwa [sub_zero, abs_of_nonneg (hx_sol.nonneg ht)] at hlt
  have hderiv_lb : ∀ t ≥ 0, -β * x t + η * x (q * t) ≤
      mackeyGlassRHS α β c (x t) (x (q * t)) := fun t ht ↦ by
    have hqt : 0 ≤ q * t := mul_nonneg hq0.le ht
    have hgain := mackeyGlassGain_ge_linear_near_zero hβ hβα hc (hx_sol.nonneg hqt)
      (hx_lt_u₀ (q * t) hqt).le
    rw [mackeyGlassRHS_apply]; dsimp only [η]; linarith
  have hx_ge_x₀ : ∀ t ≥ 0, x₀ ≤ x t :=
    ge_initial_of_superSol hq0 hq1 hη_pos hη_gt_β hx₀_pos hx0_eq hx_sol hderiv_lb
  have htend_exp : Tendsto (fun t : ℝ ↦ Real.exp (-β * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hβ))
  obtain ⟨TΔ, hTΔ⟩ := eventually_atTop.mp
    (htend_exp.eventually (Iic_mem_nhds (by positivity : 0 < (η - β) / (2 * η))))
  let Δ : ℝ := max TΔ 1
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hΔ_exp : Real.exp (-β * Δ) ≤ (η - β) / (2 * η) := hTΔ Δ (le_max_left _ _)
  let r : ℝ := (1 + η / β) / 2
  have hr_gt : 1 < r := by
    have h1 : 1 < η / β := (one_lt_div hβ).mpr hη_gt_β
    dsimp only [r]; linarith
  have hstep : ∀ {m T : ℝ}, 0 ≤ T → 0 ≤ m → (∀ t ≥ T, m ≤ x t) →
      ∀ t ≥ T / q + Δ, r * m ≤ x t := by
    intro m T hT hm0 hm
    let T₁ : ℝ := T / q
    have hT₁_nonneg : 0 ≤ T₁ := div_nonneg hT hq0.le
    let f : ℝ → ℝ := fun s ↦ Real.exp (β * s) * (x s - η * m / β)
    have hf_deriv : ∀ s ≥ 0, HasDerivWithinAt f
        (Real.exp (β * s) * (β * x s + mackeyGlassRHS α β c (x s) (x (q * s)) - η * m))
        (Set.Ici 0) s := fun s hs ↦ by
      have hexp : HasDerivWithinAt (fun u ↦ Real.exp (β * u)) (β * Real.exp (β * s))
          (Set.Ici 0) s := by
        simpa only [id_eq, mul_one, mul_comm (Real.exp (β * s)) β] using
          ((hasDerivAt_id s).const_mul β).exp.hasDerivWithinAt (s := Set.Ici 0)
      refine (hexp.mul ((hx_sol.hasDerivWithinAt hs).sub_const _)).congr_deriv ?_
      field_simp [hβ.ne']; ring
    have hf_mono : MonotoneOn f (Set.Ici T₁) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T₁)
        (f' := fun s ↦
          Real.exp (β * s) * (β * x s + mackeyGlassRHS α β c (x s) (x (q * s)) - η * m))
        (fun s hs ↦ ((hf_deriv s (hT₁_nonneg.trans hs)).mono
          (Set.Ici_subset_Ici.mpr hT₁_nonneg)).continuousWithinAt)
        (fun s hs ↦ (hf_deriv s (hT₁_nonneg.trans (interior_subset hs))).mono
          (interior_subset.trans (Set.Ici_subset_Ici.mpr hT₁_nonneg)))
        fun s hs ↦ ?_
      have hs_ge : T₁ ≤ s := interior_subset hs
      have hqs_ge : T ≤ q * s := by
        calc T = q * T₁ := by dsimp only [T₁]; field_simp [hq0.ne']
          _ ≤ q * s := mul_le_mul_of_nonneg_left hs_ge hq0.le
      have hxqs := hm (q * s) hqs_ge
      have hlb := hderiv_lb s (hT₁_nonneg.trans hs_ge)
      exact mul_nonneg (Real.exp_pos _).le (by nlinarith)
    intro t ht
    have ht_ge_T₁ : T₁ ≤ t := by dsimp only [T₁]; linarith
    have hmul := mul_le_mul_of_nonneg_left (hf_mono self_mem_Ici ht_ge_T₁ ht_ge_T₁)
      (Real.exp_pos (-β * t)).le
    have hleft : Real.exp (-β * t) * f T₁ =
        Real.exp (-β * (t - T₁)) * (x T₁ - η * m / β) := by
      dsimp only [f]; rw [← mul_assoc, ← Real.exp_add]; congr 1; ring_nf
    have hright : Real.exp (-β * t) * f t = x t - η * m / β := by
      dsimp only [f]
      rw [← mul_assoc, ← Real.exp_add, show -β * t + β * t = 0 by ring, Real.exp_zero, one_mul]
    rw [hleft, hright] at hmul
    have hxT₁_nonneg : 0 ≤ x T₁ := hx_sol.nonneg hT₁_nonneg
    have hstep1 : -(η * m / β) * Real.exp (-β * (t - T₁)) ≤ x t - η * m / β := by
      linarith [mul_le_mul_of_nonneg_left (by linarith : -(η * m / β) ≤ x T₁ - η * m / β)
        (Real.exp_pos (-β * (t - T₁))).le]
    have hexp_le : Real.exp (-β * (t - T₁)) ≤ (η - β) / (2 * η) :=
      (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (by linarith : Δ ≤ t - T₁) (by linarith))).trans hΔ_exp
    have hstep2 : (η * m / β) * (1 - (η - β) / (2 * η)) ≤ x t := by
      linarith [mul_le_mul_of_nonneg_left hexp_le (div_nonneg (mul_nonneg hη_pos.le hm0) hβ.le)]
    have hid : (η * m / β) * (1 - (η - β) / (2 * η)) = r * m := by
      dsimp only [r]; field_simp [hβ.ne', hη_pos.ne']; ring
    exact hid ▸ hstep2
  let Tseq : ℕ → ℝ := Nat.rec 0 (fun _ T ↦ T / q + Δ)
  have hTseq_nonneg : ∀ k : ℕ, 0 ≤ Tseq k := fun k ↦ by
    induction k with | zero => exact le_rfl | succ _ ih => positivity
  have hratchet : ∀ k : ℕ, ∀ t ≥ Tseq k, r ^ k * x₀ ≤ x t := fun k ↦ by
    induction k with
    | zero => intro t ht; simpa only [pow_zero, one_mul] using hx_ge_x₀ t ht
    | succ k ih =>
      intro t ht
      have h1 := hstep (hTseq_nonneg k) (mul_nonneg (pow_nonneg (by linarith) k) hx₀_pos.le) ih t ht
      rwa [pow_succ', mul_assoc]
  have htend_pow : Tendsto (fun k : ℕ ↦ r ^ k * x₀) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hr_gt).atTop_mul_const hx₀_pos
  obtain ⟨k, hk⟩ := eventually_atTop.mp (htend_pow.eventually (eventually_ge_atTop u₀))
  exact not_lt_of_ge ((hk k le_rfl).trans (hratchet k (Tseq k) le_rfl))
    (hx_lt_u₀ (Tseq k) (hTseq_nonneg k))

/-- Delayed feedback coefficient $b = \frac{(\beta - \alpha)\beta c}{\alpha} + \beta$ of the
pantograph linearization of the $q$-Mackey--Glass equation around $x_2^*$. -/
noncomputable def mackeyGlassLinB (α β c : ℝ) : ℝ := (β - α) * β * c / α + β

lemma mackeyGlassLinB_def (α β c : ℝ) : mackeyGlassLinB α β c = (β - α) * β * c / α + β := rfl

/-- Derivative of `mackeyGlassGain α c` at the positive equilibrium $x_2^*$ equals
`mackeyGlassLinB α β c`. -/
theorem hasDerivAt_mackeyGlassGain_eqPos {α β c : ℝ} (hβ : 0 < β) (hβα : β < α) (hc : c ≠ 0) :
    HasDerivAt (mackeyGlassGain α c) (mackeyGlassLinB α β c) (mackeyGlassEqPos α β c) := by
  have hx2 : 0 < mackeyGlassEqPos α β c := mackeyGlassEqPos_pos hβ hβα c
  have hα : 0 < α := hβ.trans hβα
  refine (hasDerivAt_mackeyGlassGain_aux α c (Or.inl hx2)).congr_deriv ?_
  rw [mackeyGlassEqPos_rpow hβ hβα hc, mackeyGlassLinB_def]
  field_simp [hβ.ne', hα.ne']; ring

/-- For $0 < \beta < \alpha$ and $c > 0$, the linearized coefficients $a = -\beta$ and
$b = \frac{(\beta - \alpha)\beta c}{\alpha} + \beta$ at $x_2^*$ satisfy $a + b < 0$. -/
theorem neg_beta_add_mackeyGlassLinB_neg {α β c : ℝ} (hβ : 0 < β) (hβα : β < α) (hc : 0 < c) :
    -β + mackeyGlassLinB α β c < 0 := by
  have hα : 0 < α := hβ.trans hβα
  rw [mackeyGlassLinB_def, show -β + ((β - α) * β * c / α + β) = (β - α) * β * c / α by ring]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hβ) hc) hα

/-- First bifurcation parameter $\alpha_1^* = \frac{\beta c}{c - 2}$ separating Region 1
asymptotic stability ($a < b < -a$) from Region 2 ($b < a$) in the linearization at $x_2^*$. -/
noncomputable def alpha1Star (β c : ℝ) : ℝ := β * c / (c - 2)

lemma alpha1Star_def (β c : ℝ) : alpha1Star β c = β * c / (c - 2) := rfl

/-- Second parameter formula $\alpha_2^* = \frac{\beta^2 c}{b_* + \beta(c - 1)}$ obtained by
equating `mackeyGlassLinB α β c` to a scalar value $b_*$. -/
noncomputable def alpha2Star (β c bStar : ℝ) : ℝ := β ^ 2 * c / (bStar + β * (c - 1))

lemma alpha2Star_def (β c bStar : ℝ) : alpha2Star β c bStar = β ^ 2 * c / (bStar + β * (c - 1)) :=
  rfl

/-- For $\alpha > 0$, $\beta > 0$, and $c > 2$, the linearized coefficient satisfies
$-\beta < \mathrm{mackeyGlassLinB}(\alpha, \beta, c)$ if and only if
$\alpha < \alpha_1^*(\beta, c)$. -/
theorem neg_beta_lt_mackeyGlassLinB_iff {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : 2 < c) :
    -β < mackeyGlassLinB α β c ↔ α < alpha1Star β c := by
  have hc2 : 0 < c - 2 := sub_pos.mpr hc
  rw [mackeyGlassLinB_def, alpha1Star_def, lt_div_iff₀ hc2]
  have hid : -β < (β - α) * β * c / α + β ↔ 0 < ((β * c - α * (c - 2)) * β) / α := by
    have hdiff : ((β - α) * β * c / α + β) - (-β) = ((β * c - α * (c - 2)) * β) / α := by
      field_simp [hα.ne']; ring
    constructor <;> intro h <;> linarith
  rw [hid, div_pos_iff_of_pos_right hα, mul_pos_iff_of_pos_right hβ, sub_pos]

/-- For $\alpha > 0$, $\beta > 0$, and $c > 2$, the linearized coefficient satisfies
$\mathrm{mackeyGlassLinB}(\alpha, \beta, c) < -\beta$ if and only if
$\alpha_1^*(\beta, c) < \alpha$. -/
theorem mackeyGlassLinB_lt_neg_beta_iff {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : 2 < c) :
    mackeyGlassLinB α β c < -β ↔ alpha1Star β c < α := by
  have hc2 : 0 < c - 2 := sub_pos.mpr hc
  rw [mackeyGlassLinB_def, alpha1Star_def, div_lt_iff₀ hc2]
  have hid : (β - α) * β * c / α + β < -β ↔ ((α * (c - 2) - β * c) * β) / α > 0 := by
    have hdiff : -β - ((β - α) * β * c / α + β) = ((α * (c - 2) - β * c) * β) / α := by
      field_simp [hα.ne']; ring
    constructor <;> intro h <;> linarith
  rw [hid, gt_iff_lt, div_pos_iff_of_pos_right hα, mul_pos_iff_of_pos_right hβ, sub_pos]

/-- Under the denominator guard $b_* + \beta(c - 1) > 0$ and $\alpha > 0$, the equation
$\mathrm{mackeyGlassLinB}(\alpha, \beta, c) = b_*$ holds if and only if
$\alpha = \alpha_2^*(\beta, c, b_*)$. -/
theorem mackeyGlassLinB_eq_iff_of_guard {α β c bStar : ℝ} (hα : 0 < α)
    (hden : 0 < bStar + β * (c - 1)) :
    mackeyGlassLinB α β c = bStar ↔ α = alpha2Star β c bStar := by
  rw [mackeyGlassLinB_def, alpha2Star_def]
  have hdiff : ((β - α) * β * c / α + β) - bStar =
      (β ^ 2 * c - α * (bStar + β * (c - 1))) / α := by field_simp [hα.ne']; ring
  constructor
  · intro heq
    have hsub : ((β - α) * β * c / α + β) - bStar = 0 := sub_eq_zero.mpr heq
    rw [hdiff, div_eq_zero_iff] at hsub
    exact hsub.elim (fun hnum ↦ (eq_div_iff hden.ne').mpr (by linarith))
      (fun hα0 ↦ absurd hα0 hα.ne')
  · intro hα_eq
    have hmul : α * (bStar + β * (c - 1)) = β ^ 2 * c := (eq_div_iff hden.ne').mp hα_eq
    exact sub_eq_zero.mp (by rw [hdiff, hmul, sub_self, zero_div])

/-- Under the denominator guard $b_* + \beta(c - 1) > 0$ and $\alpha > 0$, the inequality
$\mathrm{mackeyGlassLinB}(\alpha, \beta, c) < b_*$ holds if and only if
$\alpha_2^*(\beta, c, b_*) < \alpha$. -/
theorem mackeyGlassLinB_lt_iff_of_guard {α β c bStar : ℝ} (hα : 0 < α)
    (hden : 0 < bStar + β * (c - 1)) :
    mackeyGlassLinB α β c < bStar ↔ alpha2Star β c bStar < α := by
  rw [mackeyGlassLinB_def, alpha2Star_def, div_lt_iff₀ hden]
  have hid : (β - α) * β * c / α + β < bStar ↔
      0 < (α * (bStar + β * (c - 1)) - β ^ 2 * c) / α := by
    have hdiff : bStar - ((β - α) * β * c / α + β) =
        (α * (bStar + β * (c - 1)) - β ^ 2 * c) / α := by field_simp [hα.ne']; ring
    constructor <;> intro h <;> linarith
  rw [hid, div_pos_iff_of_pos_right hα, sub_pos]

end EquilibriaAndLinearizations

/-! ### 4. Stability Classification of `x₂*`, Numerical Witnesses, and Counterexamples -/

section StabilityClassification

/-- **Linearized asymptotic stability at $x_2^*$**: for $0 < \beta < \alpha < \alpha_1^*(\beta, c)$,
$c > 2$, and $0 < q < 1$, the pantograph linearization at $x_2^*$ is asymptotically stable. -/
theorem mackeyGlass_linearized_eqPos_asympStable {α β c q : ℝ} (hβ : 0 < β) (hβα : β < α)
    (hc : 2 < c) (hα1 : α < alpha1Star β c) (hq0 : 0 < q) (hq1 : q < 1) :
    IsAsympStable (-β) (mackeyGlassLinB α β c) q := by
  have hα : 0 < α := hβ.trans hβα
  have hab_lo : -β < mackeyGlassLinB α β c := (neg_beta_lt_mackeyGlassLinB_iff hα hβ hc).mpr hα1
  have hsum := neg_beta_add_mackeyGlassLinB_neg hβ hβα (by linarith : 0 < c)
  exact pantograph_asympStable_of_abs_lt_neg (neg_lt_zero.mpr hβ) hab_lo (by linarith) hq0 hq1

private lemma exists_local_contraction_mackeyGlassGain {α β c : ℝ} (hβ : 0 < β) (hβα : β < α)
    (hc : 2 < c) (hα1 : α < alpha1Star β c) :
    ∃ r₀ > 0, ∃ γ > 0, γ < β ∧ r₀ < mackeyGlassEqPos α β c ∧
      ∀ v : ℝ, |v - mackeyGlassEqPos α β c| ≤ r₀ →
        |mackeyGlassGain α c v - mackeyGlassGain α c (mackeyGlassEqPos α β c)| ≤
          γ * |v - mackeyGlassEqPos α β c| := by
  let x₂ := mackeyGlassEqPos α β c
  have hx₂_pos : 0 < x₂ := mackeyGlassEqPos_pos hβ hβα c
  have hα : 0 < α := hβ.trans hβα
  have hc_pos : 0 < c := by linarith
  let b := mackeyGlassLinB α β c
  have hb_lo : -β < b := (neg_beta_lt_mackeyGlassLinB_iff hα hβ hc).mpr hα1
  have hb_hi : b < β := by linarith [neg_beta_add_mackeyGlassLinB_neg hβ hβα hc_pos]
  let γ : ℝ := (|b| + β) / 2
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith [abs_nonneg b]
  have hγ_lt_β : γ < β := by dsimp only [γ]; linarith [abs_lt.mpr ⟨hb_lo, hb_hi⟩]
  have hb_lt_γ : |b| < γ := by dsimp only [γ]; linarith [abs_lt.mpr ⟨hb_lo, hb_hi⟩]
  let g' : ℝ → ℝ := fun v ↦ α * (1 + (1 - c) * v ^ c) / (1 + v ^ c) ^ 2
  have hg'_eq_b : g' x₂ = b :=
    (hasDerivAt_mackeyGlassGain_aux α c (Or.inl hx₂_pos)).unique
      (hasDerivAt_mackeyGlassGain_eqPos hβ hβα hc_pos.ne')
  have hg'_contAt : ContinuousAt (fun v : ℝ ↦ |g' v|) x₂ := by
    have hrpow : Continuous fun v : ℝ ↦ v ^ c := Real.continuous_rpow_const hc_pos.le
    have hnum : ContinuousAt (fun v : ℝ ↦ α * (1 + (1 - c) * v ^ c)) x₂ :=
      (continuous_const.mul (continuous_const.add (continuous_const.mul hrpow))).continuousAt
    have hden : ContinuousAt (fun v : ℝ ↦ (1 + v ^ c) ^ 2) x₂ :=
      ((continuous_const.add hrpow).pow 2).continuousAt
    have hden_ne : (1 + x₂ ^ c) ^ 2 ≠ 0 := by
      have hw : 0 < x₂ ^ c := Real.rpow_pos_of_pos hx₂_pos c
      positivity
    exact (hnum.div hden hden_ne).abs
  have hev : ∀ᶠ v in 𝓝 x₂, |g' v| < γ :=
    hg'_contAt.eventually (Iio_mem_nhds (show |g' x₂| < γ by rwa [hg'_eq_b]))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp hev
  let r₀ : ℝ := min (δ₁ / 2) (x₂ / 2)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hδ₁_pos) (half_pos hx₂_pos)
  have hr₀_lt_x₂ : r₀ < x₂ := (min_le_right _ _).trans_lt (half_lt_self hx₂_pos)
  refine ⟨r₀, hr₀_pos, γ, hγ_pos, hγ_lt_β, hr₀_lt_x₂, fun v hv ↦ ?_⟩
  let I : Set ℝ := Set.Icc (x₂ - r₀) (x₂ + r₀)
  have hx₂_mem : x₂ ∈ I := ⟨by linarith, by linarith⟩
  have hv_mem : v ∈ I := by rw [abs_le] at hv; exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hderiv_I : ∀ z ∈ I, HasDerivWithinAt (mackeyGlassGain α c) (g' z) I z := fun z hz ↦
    (hasDerivAt_mackeyGlassGain_aux α c (Or.inl (by linarith [hz.1, hr₀_lt_x₂]))).hasDerivWithinAt
  have hbound_I : ∀ z ∈ I, ‖g' z‖ ≤ γ := fun z hz ↦ by
    have hz_ball : z ∈ Metric.ball x₂ δ₁ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hr₀_lt_δ₁ : r₀ < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    rw [Real.norm_eq_abs]; exact (hδ₁ hz_ball).le
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (x₂ - r₀) (x₂ + r₀)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv_I hbound_I hx₂_mem hv_mem

private lemma hasDerivWithinAt_sub_eqPos {α β c q : ℝ} (hβ : 0 < β) (hβα : β < α) (hc : c ≠ 0)
    {x : ℝ → ℝ} (hx : IsMackeyGlassSol α β c q x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ x s - mackeyGlassEqPos α β c)
      (-β * (x t - mackeyGlassEqPos α β c) +
        (mackeyGlassGain α c (x (q * t)) - mackeyGlassGain α c (mackeyGlassEqPos α β c)))
      (Set.Ici 0) t := by
  let x₂ := mackeyGlassEqPos α β c
  have heq_x₂ : mackeyGlassRHS α β c x₂ x₂ = 0 := (isMGEquilibrium_eqPos hβ hβα hc).2
  have hg_x₂ : mackeyGlassGain α c x₂ = β * x₂ := by rw [mackeyGlassRHS_apply] at heq_x₂; linarith
  refine ((hx.hasDerivWithinAt ht).sub_const x₂).congr_deriv ?_
  rw [mackeyGlassRHS_apply, hg_x₂]; ring

private lemma abs_sub_eqPos_lt_of_initial_lt {α β c q r₀ γ δ : ℝ} (hβ : 0 < β) (hβα : β < α)
    (hc : 2 < c) (hq0 : 0 < q) (hq1 : q < 1) (hγ_pos : 0 < γ) (hγ_lt_β : γ < β)
    (hlip_g : ∀ v : ℝ, |v - mackeyGlassEqPos α β c| ≤ r₀ →
      |mackeyGlassGain α c v - mackeyGlassGain α c (mackeyGlassEqPos α β c)| ≤
        γ * |v - mackeyGlassEqPos α β c|)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ r₀) {x : ℝ → ℝ} (hx : IsMackeyGlassSol α β c q x)
    (hx0_lt : |x 0 - mackeyGlassEqPos α β c| < δ) :
    ∀ t ≥ 0, |x t - mackeyGlassEqPos α β c| < δ := by
  let x₂ := mackeyGlassEqPos α β c
  let y : ℝ → ℝ := fun s ↦ x s - x₂
  have hy_cont : ContinuousOn y (Set.Ici 0) := hx.continuousOn_Ici.sub continuousOn_const
  by_contra hnot; push Not at hnot; obtain ⟨T₀, hT₀_ge, hT₀_escape⟩ := hnot
  let S : Set ℝ := Set.Ici 0 ∩ (fun s ↦ |y s|) ⁻¹' Set.Ici δ
  have hS_closed : IsClosed S :=
    hy_cont.abs.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1⟩
  let t₁ : ℝ := sInf S
  have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem ⟨T₀, hT₀_ge, hT₀_escape⟩ hS_bdd
  have ht₁_pos : 0 < t₁ := by
    rcases ht₁_mem.1.eq_or_lt with h0 | hpos
    · linarith [show δ ≤ |y 0| from h0 ▸ ht₁_mem.2, hx0_lt]
    · exact hpos
  have hlt_before : ∀ s ∈ Set.Ico (0 : ℝ) t₁, |y s| < δ := fun s hs ↦ by
    by_contra hge
    linarith [hs.2, csInf_le hS_bdd ⟨hs.1, le_of_not_gt hge⟩]
  have ht₁_le_δ : |y t₁| ≤ δ := le_of_tendsto
    ((hy_cont.abs.continuousAt (Ici_mem_nhds ht₁_pos)).continuousWithinAt (s := Set.Iio t₁))
    (by filter_upwards [Ico_mem_nhdsLT ht₁_pos] with s hs; exact (hlt_before s hs).le)
  have hyt₁_abs : |y t₁| = δ := le_antisymm ht₁_le_δ ht₁_mem.2
  have hyt₁_sq : y t₁ ^ 2 = δ ^ 2 := by rw [← sq_abs, hyt₁_abs]
  have hd_y : HasDerivAt y
      (-β * y t₁ + (mackeyGlassGain α c (x (q * t₁)) - mackeyGlassGain α c x₂)) t₁ :=
    (hasDerivWithinAt_sub_eqPos hβ hβα (by linarith) hx ht₁_pos.le).hasDerivAt
      (Ici_mem_nhds ht₁_pos)
  have hd_sq : HasDerivAt (fun s ↦ y s ^ 2)
      (2 * y t₁ * (-β * y t₁ + (mackeyGlassGain α c (x (q * t₁)) - mackeyGlassGain α c x₂)))
      t₁ := by convert hd_y.pow 2 using 1; ring
  have hslope_ge : 0 ≤
      2 * y t₁ * (-β * y t₁ + (mackeyGlassGain α c (x (q * t₁)) - mackeyGlassGain α c x₂)) := by
    refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (s := Set.Iio t₁)
      (lt_irrefl t₁)).mp (hd_sq.hasDerivWithinAt (s := Set.Iio t₁))) ?_
    filter_upwards [Ico_mem_nhdsLT ht₁_pos] with s hs
    have hsq_lt : y s ^ 2 < y t₁ ^ 2 := by
      rw [hyt₁_sq, ← sq_abs]
      exact sq_lt_sq.mpr (by rw [abs_abs, abs_of_pos hδ_pos]; exact hlt_before s hs)
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr hsq_lt.le) (sub_neg.mpr hs.2).le
  have hqt₁_lt : |y (q * t₁)| < δ :=
    hlt_before (q * t₁) ⟨mul_nonneg hq0.le ht₁_pos.le, mul_lt_of_lt_one_left ht₁_pos hq1⟩
  have hg_diff_le : |mackeyGlassGain α c (x (q * t₁)) - mackeyGlassGain α c x₂| ≤ γ * δ :=
    (hlip_g (x (q * t₁)) (hqt₁_lt.le.trans hδ_le)).trans
      (mul_le_mul_of_nonneg_left hqt₁_lt.le hγ_pos.le)
  have hprod_le : 2 * y t₁ * (mackeyGlassGain α c (x (q * t₁)) - mackeyGlassGain α c x₂) ≤
      2 * γ * δ ^ 2 := by
    calc 2 * y t₁ * (mackeyGlassGain α c (x (q * t₁)) - mackeyGlassGain α c x₂)
        ≤ |2 * y t₁ * (mackeyGlassGain α c (x (q * t₁)) - mackeyGlassGain α c x₂)| :=
          le_abs_self _
      _ = 2 * |y t₁| * |mackeyGlassGain α c (x (q * t₁)) - mackeyGlassGain α c x₂| := by
          rw [abs_mul, abs_mul, abs_two]
      _ ≤ 2 * δ * (γ * δ) := by
          rw [hyt₁_abs]; exact mul_le_mul_of_nonneg_left hg_diff_le (by positivity)
      _ = 2 * γ * δ ^ 2 := by ring
  have hderiv_lt :
      2 * y t₁ * (-β * y t₁ + (mackeyGlassGain α c (x (q * t₁)) - mackeyGlassGain α c x₂)) <
        0 := by
    calc 2 * y t₁ * (-β * y t₁ + (mackeyGlassGain α c (x (q * t₁)) - mackeyGlassGain α c x₂))
        = -2 * β * y t₁ ^ 2 +
            2 * y t₁ * (mackeyGlassGain α c (x (q * t₁)) - mackeyGlassGain α c x₂) := by ring
      _ ≤ -2 * β * δ ^ 2 + 2 * γ * δ ^ 2 := by rw [hyt₁_sq]; linarith
      _ = 2 * (γ - β) * δ ^ 2 := by ring
      _ < 0 := mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hδ_pos)
  linarith

private lemma contraction_step_around_eqPos {α β c q r₀ γ M T₀ : ℝ} (hβ : 0 < β) (hβα : β < α)
    (hc : 2 < c) (hq0 : 0 < q) (hγ_pos : 0 < γ) (hγ_lt_β : γ < β)
    (hlip_g : ∀ v : ℝ, |v - mackeyGlassEqPos α β c| ≤ r₀ →
      |mackeyGlassGain α c v - mackeyGlassGain α c (mackeyGlassEqPos α β c)| ≤
        γ * |v - mackeyGlassEqPos α β c|)
    {x : ℝ → ℝ} (hx : IsMackeyGlassSol α β c q x)
    (hy_lt_r₀ : ∀ t ≥ 0, |x t - mackeyGlassEqPos α β c| < r₀)
    (hM : 0 < M) (hT₀ : 0 ≤ T₀) (hbound : ∀ s ≥ T₀, |x s - mackeyGlassEqPos α β c| ≤ M) :
    ∃ T' ≥ 0, ∀ t ≥ T', |x t - mackeyGlassEqPos α β c| ≤ ((γ / β + 1) / 2) * M := by
  let x₂ := mackeyGlassEqPos α β c
  let y : ℝ → ℝ := fun s ↦ x s - x₂
  have hy_cont : ContinuousOn y (Set.Ici 0) := hx.continuousOn_Ici.sub continuousOn_const
  let κ : ℝ := γ / β
  have hκ_lt : κ < 1 := (div_lt_one hβ).mpr hγ_lt_β
  let r : ℝ := (κ + 1) / 2
  have hκ_lt_r : κ < r := by dsimp only [r]; linarith
  let T₁ : ℝ := T₀ / q
  have hT₁_nonneg : 0 ≤ T₁ := div_nonneg hT₀ hq0.le
  have h_int_bound : ∀ t ≥ T₁, |y t| ≤ Real.exp (-β * (t - T₁)) * |y T₁| + κ * M := by
    intro t ht
    let F : ℝ → ℝ := fun s ↦ Real.exp (β * s) * y s
    let Δg : ℝ → ℝ := fun s ↦ mackeyGlassGain α c (x (q * s)) - mackeyGlassGain α c x₂
    have hF_deriv : ∀ s ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt F (Real.exp (β * s) * Δg s) (Set.Ici 0) s := fun s hs ↦ by
      have hexp : HasDerivWithinAt (fun u ↦ Real.exp (β * u)) (β * Real.exp (β * s))
          (Set.Ici 0) s := by
        simpa only [id_eq, mul_one, mul_comm (Real.exp (β * s)) β] using
          ((hasDerivAt_id s).const_mul β).exp.hasDerivWithinAt (s := Set.Ici 0)
      refine (hexp.mul (hasDerivWithinAt_sub_eqPos hβ hβα (by linarith) hx hs)).congr_deriv ?_
      dsimp only [y, x₂, Δg]; ring
    have hsub : Set.Icc T₁ t ⊆ Set.Ici 0 := fun s hs ↦ hT₁_nonneg.trans hs.1
    have hexp_cont : Continuous fun s : ℝ ↦ Real.exp (β * s) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hF_cont : ContinuousOn F (Set.Icc T₁ t) :=
      hexp_cont.continuousOn.mul (hy_cont.mono hsub)
    have hΔg_cont : ContinuousOn (fun s ↦ Real.exp (β * s) * Δg s) (Set.Icc T₁ t) := by
      have hxq_cont : ContinuousOn (fun s ↦ x (q * s)) (Set.Icc T₁ t) :=
        hx.continuousOn_Ici.comp (continuous_const.mul continuous_id).continuousOn
          fun s hs ↦ mul_nonneg hq0.le (hT₁_nonneg.trans hs.1)
      have hrpow_cont : ContinuousOn (fun s ↦ x (q * s) ^ c) (Set.Icc T₁ t) :=
        (Real.continuous_rpow_const (by linarith : 0 ≤ c)).comp_continuousOn hxq_cont
      have hgain_cont : ContinuousOn (fun s ↦ mackeyGlassGain α c (x (q * s))) (Set.Icc T₁ t) :=
        (continuousOn_const.mul hxq_cont).div (continuousOn_const.add hrpow_cont) fun s hs ↦ by
          have hnn : 0 ≤ x (q * s) := hx.nonneg (mul_nonneg hq0.le (hT₁_nonneg.trans hs.1))
          linarith [Real.rpow_nonneg hnn c]
      exact hexp_cont.continuousOn.mul (hgain_cont.sub continuousOn_const)
    have hftc : ∫ s in T₁..t, Real.exp (β * s) * Δg s = F t - F T₁ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hF_cont ?_
        (hΔg_cont.intervalIntegrable_of_Icc ht)
      intro s hs
      exact (hF_deriv s (hT₁_nonneg.trans hs.1.le)).hasDerivAt
        (Ici_mem_nhds (lt_of_le_of_lt hT₁_nonneg hs.1))
    have hy_eq : y t = Real.exp (-β * (t - T₁)) * y T₁ +
        Real.exp (-β * t) * ∫ s in T₁..t, Real.exp (β * s) * Δg s := by
      rw [hftc]; dsimp only [F]
      have h1 : Real.exp (-β * t) * Real.exp (β * t) = 1 := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
      have h2 : Real.exp (-β * t) * Real.exp (β * T₁) = Real.exp (-β * (t - T₁)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc y t = (Real.exp (-β * t) * Real.exp (β * t)) * y t := by rw [h1, one_mul]
        _ = Real.exp (-β * (t - T₁)) * y T₁ +
              Real.exp (-β * t) * (Real.exp (β * t) * y t - Real.exp (β * T₁) * y T₁) := by
            rw [← h2]; ring
    have hint_abs : |∫ s in T₁..t, Real.exp (β * s) * Δg s| ≤
        (γ * M) * ∫ s in T₁..t, Real.exp (β * s) := by
      have hnorm : |∫ s in T₁..t, Real.exp (β * s) * Δg s| ≤
          ∫ s in T₁..t, |Real.exp (β * s) * Δg s| := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm
            (f := fun s ↦ Real.exp (β * s) * Δg s) ht
      have hrhs_int : IntervalIntegrable (fun s ↦ (γ * M) * Real.exp (β * s)) volume T₁ t :=
        (continuousOn_const.mul hexp_cont.continuousOn).intervalIntegrable_of_Icc ht
      have hmono := intervalIntegral.integral_mono_on ht
        (hΔg_cont.abs.intervalIntegrable_of_Icc ht) hrhs_int fun s hs ↦ by
        have hqs_ge0 : 0 ≤ q * s := mul_nonneg hq0.le (hT₁_nonneg.trans hs.1)
        have hqs_ge_T₀ : T₀ ≤ q * s := by
          calc T₀ = q * T₁ := by dsimp only [T₁]; field_simp [hq0.ne']
            _ ≤ q * s := mul_le_mul_of_nonneg_left hs.1 hq0.le
        have hΔg_le : |Δg s| ≤ γ * M :=
          (hlip_g (x (q * s)) (hy_lt_r₀ (q * s) hqs_ge0).le).trans
            (mul_le_mul_of_nonneg_left (hbound (q * s) hqs_ge_T₀) hγ_pos.le)
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (β * s) * |Δg s|
            ≤ Real.exp (β * s) * (γ * M) := mul_le_mul_of_nonneg_left hΔg_le (Real.exp_pos _).le
          _ = (γ * M) * Real.exp (β * s) := by ring
      rw [intervalIntegral.integral_const_mul] at hmono
      exact hnorm.trans hmono
    have hint_exp : ∫ s in T₁..t, Real.exp (β * s) =
        (Real.exp (β * t) - Real.exp (β * T₁)) / β := by
      have hder : ∀ s ∈ Set.uIcc T₁ t,
          HasDerivAt (fun u ↦ Real.exp (β * u) / β) (Real.exp (β * s)) s := fun s _ ↦ by
        refine (((hasDerivAt_id' s).const_mul β).exp.div_const β).congr_deriv ?_
        rw [mul_one, mul_div_cancel_right₀ _ hβ.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hexp_cont.intervalIntegrable T₁ t),
        sub_div]
    have hexp_bound : Real.exp (-β * t) * ((γ * M) * ∫ s in T₁..t, Real.exp (β * s)) ≤
        κ * M := by
      rw [hint_exp]
      have h1 : Real.exp (-β * t) * ((Real.exp (β * t) - Real.exp (β * T₁)) / β) =
          (1 - Real.exp (-β * (t - T₁))) / β := by
        have hs1 : Real.exp (-β * t) * Real.exp (β * t) = 1 := by
          rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
        have hs2 : Real.exp (-β * t) * Real.exp (β * T₁) = Real.exp (-β * (t - T₁)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [mul_div_assoc', mul_sub, hs1, hs2]
      have h2 : (1 - Real.exp (-β * (t - T₁))) / β ≤ 1 / β :=
        div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-β * (t - T₁))]) hβ.le
      calc Real.exp (-β * t) * ((γ * M) * ((Real.exp (β * t) - Real.exp (β * T₁)) / β))
          = (γ * M) * (Real.exp (-β * t) * ((Real.exp (β * t) - Real.exp (β * T₁)) / β)) := by ring
        _ = (γ * M) * ((1 - Real.exp (-β * (t - T₁))) / β) := by rw [h1]
        _ ≤ (γ * M) * (1 / β) := mul_le_mul_of_nonneg_left h2 (mul_nonneg hγ_pos.le hM.le)
        _ = κ * M := by dsimp only [κ]; ring
    calc |y t|
        = |Real.exp (-β * (t - T₁)) * y T₁ +
            Real.exp (-β * t) * ∫ s in T₁..t, Real.exp (β * s) * Δg s| := by rw [hy_eq]
      _ ≤ |Real.exp (-β * (t - T₁)) * y T₁| +
            |Real.exp (-β * t) * ∫ s in T₁..t, Real.exp (β * s) * Δg s| := abs_add_le _ _
      _ = Real.exp (-β * (t - T₁)) * |y T₁| +
            Real.exp (-β * t) * |∫ s in T₁..t, Real.exp (β * s) * Δg s| := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.exp (-β * (t - T₁)) * |y T₁| +
            Real.exp (-β * t) * ((γ * M) * ∫ s in T₁..t, Real.exp (β * s)) := by gcongr
      _ ≤ Real.exp (-β * (t - T₁)) * |y T₁| + κ * M := by linarith
  have htend_exp : Tendsto (fun t ↦ Real.exp (-β * (t - T₁)) * |y T₁|) atTop (𝓝 0) := by
    have hsub : Tendsto (fun t ↦ t - T₁) atTop atTop := by
      simpa only [id_eq, sub_eq_add_neg] using
        tendsto_atTop_add_const_right atTop (-T₁) tendsto_id
    have harg : Tendsto (fun t ↦ -β * (t - T₁)) atTop atBot :=
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hβ)).comp hsub
    simpa only [Function.comp_apply, zero_mul] using
      (Real.tendsto_exp_atBot.comp harg).mul_const |y T₁|
  have hgap : 0 < (r - κ) * M := mul_pos (sub_pos.mpr hκ_lt_r) hM
  obtain ⟨T₂, hT₂⟩ := (Metric.tendsto_atTop.mp htend_exp) ((r - κ) * M) hgap
  refine ⟨max T₁ T₂, hT₁_nonneg.trans (le_max_left _ _), fun t ht ↦ ?_⟩
  have hexp_lt : Real.exp (-β * (t - T₁)) * |y T₁| < (r - κ) * M := by
    have hd := hT₂ t ((le_max_right T₁ T₂).trans ht)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
      at hd
  have hyt := h_int_bound t ((le_max_left T₁ T₂).trans ht)
  dsimp only [y, x₂, r, κ] at hyt hexp_lt ⊢
  linarith

/-- **Nonlinear asymptotic stability of $x_2^*$**: for $0 < \beta < \alpha < \alpha_1^*(\beta, c)$,
$c > 2$, and $0 < q < 1$, the positive equilibrium $x_2^*$ of the nonlinear $q$-Mackey--Glass
equation is asymptotically stable on $[0, \infty)$. -/
theorem mackeyGlass_eqPos_asympStable {α β c q : ℝ} (hβ : 0 < β) (hβα : β < α) (hc : 2 < c)
    (hα1 : α < alpha1Star β c) (hq0 : 0 < q) (hq1 : q < 1) :
    IsMGAsympStable α β c q (mackeyGlassEqPos α β c) := by
  let x₂ := mackeyGlassEqPos α β c
  obtain ⟨r₀, hr₀_pos, γ, hγ_pos, hγ_lt_β, _, hlip_g⟩ :=
    exists_local_contraction_mackeyGlassGain hβ hβα hc hα1
  have htrap : ∀ {δ : ℝ}, 0 < δ → δ ≤ r₀ → ∀ {x : ℝ → ℝ},
      IsMackeyGlassSol α β c q x → |x 0 - x₂| < δ → ∀ t ≥ 0, |x t - x₂| < δ := by
    intro δ hδ_pos hδ_le x hx hx0
    exact abs_sub_eqPos_lt_of_initial_lt hβ hβα hc hq0 hq1 hγ_pos hγ_lt_β hlip_g hδ_pos hδ_le hx hx0
  have hlyap : IsMGLyapunovStable α β c q x₂ := by
    rw [isMGLyapunovStable_iff]; intro ε hε
    refine ⟨min ε r₀, lt_min hε hr₀_pos, fun x hx hx0 t ht ↦ ?_⟩
    exact (htrap (lt_min hε hr₀_pos) (min_le_right ε r₀) hx hx0 t ht).trans_le (min_le_left ε r₀)
  rw [isMGAsympStable_iff]
  refine ⟨hlyap, r₀, hr₀_pos, fun x hx hx0 ↦ ?_⟩
  have hy_lt_r₀ : ∀ t ≥ 0, |x t - x₂| < r₀ := htrap hr₀_pos le_rfl hx hx0
  let y : ℝ → ℝ := fun s ↦ x s - x₂
  let r : ℝ := (γ / β + 1) / 2
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_lt : r < 1 := by dsimp only [r]; linarith [(div_lt_one hβ).mpr hγ_lt_β]
  have hiter : ∀ n : ℕ, ∃ T ≥ 0, ∀ t ≥ T, |y t| ≤ r ^ n * r₀ := fun n ↦ by
    induction n with
    | zero =>
      refine ⟨0, le_rfl, fun t ht ↦ ?_⟩
      simpa only [pow_zero, one_mul] using (hy_lt_r₀ t ht).le
    | succ n ih =>
      obtain ⟨T, hT0, hT⟩ := ih
      obtain ⟨T', hT'0, hT'⟩ := contraction_step_around_eqPos hβ hβα hc hq0 hγ_pos hγ_lt_β hlip_g
        hx hy_lt_r₀ (mul_pos (pow_pos hr_pos n) hr₀_pos) hT0 hT
      refine ⟨T', hT'0, fun t ht ↦ ?_⟩
      simpa only [pow_succ', mul_assoc] using hT' t ht
  rw [Metric.tendsto_atTop]; intro ε hε
  have hr_tend : Tendsto (fun n : ℕ ↦ r ^ n * r₀) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt).mul_const r₀
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hr_tend) ε hε
  have hN_lt : r ^ N * r₀ < ε := by
    have hd := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hr_pos.le N) hr₀_pos.le)]
      at hd
  obtain ⟨T, _, hT⟩ := hiter N
  refine ⟨T, fun t ht ↦ ?_⟩
  rw [Real.dist_eq]; exact (hT t ht).trans_lt hN_lt

/-- **Linearized instability at $x_2^*$ for $\alpha > \alpha_1^*$**: for $\beta > 0$, $c > 2$,
$\alpha_1^*(\beta, c) < \alpha$, and $0 < q < 1$, the pantograph linearization at $x_2^*$ has
$b < -\beta < 0$ and is unstable for every $q \in (0, 1)$. -/
theorem mackeyGlass_linearized_eqPos_unstable {α β c q : ℝ} (hβ : 0 < β) (hc : 2 < c)
    (hα1 : alpha1Star β c < α) (hq0 : 0 < q) (hq1 : q < 1) :
    IsUnstable (-β) (mackeyGlassLinB α β c) q := by
  have hα1_pos : 0 < alpha1Star β c :=
    by rw [alpha1Star_def]; exact div_pos (mul_pos hβ (by linarith)) (sub_pos.mpr hc)
  have hb_lt : mackeyGlassLinB α β c < -β :=
    (mackeyGlassLinB_lt_neg_beta_iff (hα1_pos.trans hα1) hβ hc).mpr hα1
  exact pantograph_unstable_of_lt_neg (neg_lt_zero.mpr hβ) hb_lt hq0 hq1

/-- Exact rational value $\alpha_1^*(1, 10) = 5/4 = 1.25$ at $\beta = 1$ and $c = 10$. -/
theorem alpha1Star_one_ten : alpha1Star 1 10 = 5 / 4 := by rw [alpha1Star_def]; norm_num

/-- Exact rational value $\alpha_2^*(1, 10, -7/5) = 25/19 \approx 1.31579$ at $\beta = 1$,
$c = 10$, and $b_* = -7/5 = -1.4$. -/
theorem alpha2Star_one_ten : alpha2Star 1 10 (-7 / 5) = 25 / 19 := by rw [alpha2Star_def]; norm_num

/-- Concrete nonlinear asymptotic stability witness at $\alpha = 31/25 = 1.24$, $\beta = 1$, and
$c = 10$ for all $q \in (0, 1)$. -/
theorem mackeyGlass_eqPos_asympStable_alpha_1_24 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    IsMGAsympStable (31 / 25) 1 10 q (mackeyGlassEqPos (31 / 25) 1 10) := by
  refine mackeyGlass_eqPos_asympStable (by norm_num) (by norm_num) (by norm_num) ?_ hq0 hq1
  rw [alpha1Star_one_ten]; norm_num

/-- Counterexample in the putative delay-dependent window $\alpha_1^* < \alpha < \alpha_2^*$:
at $\alpha = 32/25 = 1.28 \in (5/4, 25/19)$, $\beta = 1$, $c = 10$, and $q = 7/10 = 0.7$, the
linearized pantograph equation around $x_2^*$ is unstable. -/
theorem not_isLyapunovStable_mg_linearized_alpha_1_28_q_0_7 :
    IsUnstable (-1) (mackeyGlassLinB (32 / 25) 1 10) (7 / 10) := by
  refine mackeyGlass_linearized_eqPos_unstable (by norm_num) (by norm_num) ?_ (by norm_num)
    (by norm_num)
  rw [alpha1Star_one_ten]; norm_num

/-- Counterexample when $b_* + \beta(c - 1) < 0$: at $\beta = 1$, $c = 11/5 = 2.2 > 2$, and
$b_* = -7/5 = -1.4$, the denominator $b_* + \beta(c - 1) = -1/5$ is negative and
$\alpha_2^*(1, 11/5, -7/5) = -11 < 1 = \beta$. -/
theorem alpha2Star_lt_beta_at_c_2_2 : alpha2Star 1 (11 / 5) (-7 / 5) < 1 := by
  rw [alpha2Star_def]; norm_num

end StabilityClassification

end Pantograph
