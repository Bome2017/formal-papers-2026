module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pansheng Li, Dongling Wang, "Pointwise
   Monotonicity of the Allen--Cahn Flow and Dynamical Limitations of Energy-Stable Schemes",
   arXiv:2609.19023 (v1), https://arxiv.org/abs/2609.19023. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19023.Defs
public import Papers.arxiv_2609_19023.HomogeneousODE
public import Papers.arxiv_2609_19023.MaximumPrinciples

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Pointwise Monotonicity and Large-Step Delay of First-Order Allen--Cahn Schemes

Formalization of Section 3 and Sections 4.1.1--4.1.3, 4.2.1--4.2.3 in Pansheng Li and Dongling
Wang, *Pointwise Monotonicity of the Allen--Cahn Flow and Dynamical Limitations of Energy-Stable
Schemes* (`arXiv:2609.19023`).

## Main declarations

* `IsFIEStep`, `fie_monotone_step`, `fie_monotone_seq`, `fie_admissiblePos_seq`: fully implicit
  Euler scheme and preservation of residual nonnegativity and pointwise monotone growth for
  $0 < \tau < \varepsilon^2$ (Theorem 3.1 and Remark 3.2).
* `IsCSS1Step`, `css1EffectiveStep`, `css1SlopeCompression`, `css1EffectiveTime`,
  `css1_effective_tau_mem_Ioo`, `css1_effective_step_iff`, `css1_monotone_step`,
  `css1_monotone_seq`, `css1_hom_existsUnique`, `css1_large_step_limit`: first-order convex
  splitting scheme CSS1, equivalence to fully implicit Euler at effective time step
  $\tau_e = \varepsilon^2 \tau / (\varepsilon^2 + \tau) \in (0, \varepsilon^2)$, unconditional
  pointwise monotonicity, and large-step delay $\lim_{\tau \to \infty} u^1 = u_0^{1/3} < 1$
  (Lemma 4.1, Theorem 4.2, Theorem 4.3, and Remark 4.4).
* `IsStab1Step`, `stab1EffectiveStep`, `stab1DampingFactor`, `stab1_monotone_step`,
  `stab1_monotone_seq`, `stab1HomNext`, `stab1_large_step_limit`: first-order stabilized
  semi-implicit scheme, invariant-range and pointwise monotonicity preservation for
  $S \ge 2 / \varepsilon^2$, and artificial large-step damping
  $\lim_{\tau \to \infty} u^1 = u_0 + (S \varepsilon^2)^{-1} u_0 (1 - u_0^2) < 1$
  (Theorem 4.5 and Theorem 4.6).
-/

namespace Papers.arxiv_2609_19023

open scoped InnerProductSpace
open Filter InnerProductSpace Laplacian TauCeti Topology

/-! ### Private algebraic identities for the cubic nonlinearity -/

private lemma cubic_reaction_sub_identity (a b : ℝ) :
    (a - a ^ 3) - (b - b ^ 3) = (1 - (a ^ 2 + a * b + b ^ 2)) * (a - b) := by
  ring

private lemma quad_form_nonneg (a b : ℝ) : 0 ≤ a ^ 2 + a * b + b ^ 2 := by
  have h : a ^ 2 + a * b + b ^ 2 = (a + b / 2) ^ 2 + (3 / 4 : ℝ) * b ^ 2 := by ring
  rw [h]; positivity

/-! ### Section 3: Fully Implicit Euler Scheme and Pointwise Monotonicity -/

public section

/-- Fully implicit Euler step (Equation (3.1)):
$\frac{u^{n+1} - u^n}{\tau} = \mathcal{R}_\varepsilon(u^{n+1})$ on $\overline{\Omega}$
with $u^{n+1} \in C^2(\overline{\Omega})$ satisfying the boundary conditions. -/
def IsFIEStep {d : ℕ} (ε τ : ℝ) (B : DomainSetting d)
    (u_curr u_next : EuclidSpace d → ℝ) : Prop :=
  IsBoundaryCompatible B u_next ∧
    ∀ x ∈ B.closedDomain, (u_next x - u_curr x) / τ = allenCahnResidual ε u_next x

@[simp]
theorem isFIEStep_iff {d : ℕ} (ε τ : ℝ) (B : DomainSetting d)
    (u_curr u_next : EuclidSpace d → ℝ) :
    IsFIEStep ε τ B u_curr u_next ↔
      IsBoundaryCompatible B u_next ∧
        ∀ x ∈ B.closedDomain, (u_next x - u_curr x) / τ = allenCahnResidual ε u_next x := by
  unfold IsFIEStep; rfl

theorem isFIEStep_def {d : ℕ} (ε τ : ℝ) (B : DomainSetting d) :
    IsFIEStep ε τ B = fun u_curr u_next ↦
      IsBoundaryCompatible B u_next ∧
        ∀ x ∈ B.closedDomain, (u_next x - u_curr x) / τ = allenCahnResidual ε u_next x := by
  unfold IsFIEStep; rfl

/-- **Theorem 3.1 (`thm:FIE-monotone`, one-step implication)**: for $0 < \tau < \varepsilon^2$
under periodic or homogeneous Neumann boundary conditions, if $\mathcal{R}_\varepsilon(u^n) \ge 0$
on $\overline{\Omega}$, then $u^{n+1} \ge u^n$ and $\mathcal{R}_\varepsilon(u^{n+1}) \ge 0$ on
$\overline{\Omega}$. -/
theorem fie_monotone_step {d : ℕ} {ε τ : ℝ} {B : DomainSetting d}
    {u_curr u_next : EuclidSpace d → ℝ}
    (hε : 0 < ε) (hτ : 0 < τ) (hτ_lt : τ < ε ^ 2)
    (hcurr_compat : IsBoundaryCompatible B u_curr)
    (hstep : IsFIEStep ε τ B u_curr u_next)
    (hcurr_res : ∀ x ∈ B.closedDomain, 0 ≤ allenCahnResidual ε u_curr x) :
    (∀ x ∈ B.closedDomain, u_curr x ≤ u_next x) ∧
      (∀ x ∈ B.closedDomain, 0 ≤ allenCahnResidual ε u_next x) := by
  obtain ⟨hnext_compat, heq⟩ := (isFIEStep_iff ε τ B u_curr u_next).mp hstep
  let w : EuclidSpace d → ℝ := u_next - u_curr
  let q : EuclidSpace d → ℝ := fun x ↦ (u_next x) ^ 2 + u_next x * u_curr x + (u_curr x) ^ 2
  let a : EuclidSpace d → ℝ := fun x ↦ 1 / τ - (1 / ε ^ 2) * (1 - q x)
  let lam : ℝ := 1 / τ - 1 / ε ^ 2
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hlam : 0 < lam := sub_pos.mpr (one_div_lt_one_div_of_lt hτ hτ_lt)
  have ha_ge : ∀ x ∈ B.closedDomain, lam ≤ a x := by
    intro x _
    have hterm : 0 ≤ (1 / ε ^ 2) * q x := mul_nonneg (by positivity) (quad_form_nonneg _ _)
    dsimp [a, lam]; linarith
  have hpde : ∀ x ∈ B.closedDomain, 0 ≤ a x * w x - laplacianE w x := by
    intro x hx
    have hlap_w : laplacianE w x = laplacianE u_next x - laplacianE u_curr x :=
      laplacianE_sub hnext_compat.contDiff.contDiffAt hcurr_compat.contDiff.contDiffAt
    have hstep_x := heq x hx; rw [allenCahnResidual_apply] at hstep_x
    have hres_curr := hcurr_res x hx; rw [allenCahnResidual_apply] at hres_curr
    have hid : a x * w x - laplacianE w x =
        (laplacianE u_curr x + (1 / ε ^ 2) * (u_curr x - (u_curr x) ^ 3)) +
          ((u_next x - u_curr x) / τ -
            (laplacianE u_next x + (1 / ε ^ 2) * (u_next x - (u_next x) ^ 3))) +
          (1 / ε ^ 2) * (((u_next x - (u_next x) ^ 3) - (u_curr x - (u_curr x) ^ 3)) -
            (1 - q x) * (u_next x - u_curr x)) := by
      rw [hlap_w]; dsimp [a, w, q]; ring
    rw [hid, hstep_x, cubic_reaction_sub_identity (u_next x) (u_curr x)]
    linarith
  have hw_nonneg := variable_coeff_elliptic_min_principle
    (isBoundaryCompatible_sub hnext_compat hcurr_compat) hlam ha_ge hpde
  have hmono : ∀ x ∈ B.closedDomain, u_curr x ≤ u_next x := fun x hx ↦ by
    have := hw_nonneg x hx; dsimp [w] at this; linarith
  refine ⟨hmono, fun x hx ↦ ?_⟩
  rw [← heq x hx]
  exact div_nonneg (sub_nonneg.mpr (hmono x hx)) hτ.le

/-- **Theorem 3.1 (`thm:FIE-monotone`, inductive sequence form)** and **Remark 3.2**: if
$0 < \tau < \varepsilon^2$, $u^0 \in C^2(\overline{\Omega})$ satisfies the boundary conditions and
$\mathcal{R}_\varepsilon(u^0) \ge 0$, then $\mathcal{R}_\varepsilon(u^n) \ge 0$ for all $n \ge 0$
and $u^0(x) \le u^1(x) \le u^2(x) \le \cdots$ on $\overline{\Omega}$. -/
theorem fie_monotone_seq {d : ℕ} {ε τ : ℝ} {B : DomainSetting d}
    {u : ℕ → EuclidSpace d → ℝ}
    (hε : 0 < ε) (hτ : 0 < τ) (hτ_lt : τ < ε ^ 2)
    (hu0_compat : IsBoundaryCompatible B (u 0))
    (hu0_res : ∀ x ∈ B.closedDomain, 0 ≤ allenCahnResidual ε (u 0) x)
    (hsteps : ∀ n : ℕ, IsFIEStep ε τ B (u n) (u (n + 1))) :
    (∀ n : ℕ, ∀ x ∈ B.closedDomain, 0 ≤ allenCahnResidual ε (u n) x) ∧
      (∀ m n : ℕ, m ≤ n → ∀ x ∈ B.closedDomain, u m x ≤ u n x) := by
  have hcompat_all : ∀ n : ℕ, IsBoundaryCompatible B (u n) := fun n ↦ match n with
    | 0 => hu0_compat
    | k + 1 => ((isFIEStep_iff ε τ B (u k) (u (k + 1))).mp (hsteps k)).1
  have hinv : ∀ n : ℕ,
      (∀ x ∈ B.closedDomain, 0 ≤ allenCahnResidual ε (u n) x) ∧
        (∀ x ∈ B.closedDomain, u n x ≤ u (n + 1) x) := by
    intro n; induction n with
    | zero =>
      exact ⟨hu0_res, (fie_monotone_step hε hτ hτ_lt hu0_compat (hsteps 0) hu0_res).1⟩
    | succ k ih =>
      have hres_k1 := (fie_monotone_step hε hτ hτ_lt (hcompat_all k) (hsteps k) ih.1).2
      exact ⟨hres_k1,
        (fie_monotone_step hε hτ hτ_lt (hcompat_all (k + 1)) (hsteps (k + 1)) hres_k1).1⟩
  refine ⟨fun n ↦ (hinv n).1, fun m n hmn x hx ↦ ?_⟩
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans ((hinv k).2 x hx)

/-- **Remark 3.2**: compatibility of `fie_monotone_seq` with the continuous admissible class
$\mathcal{A}_\varepsilon^+$. -/
theorem fie_admissiblePos_seq {d : ℕ} {ε τ : ℝ} {B : DomainSetting d}
    {u : ℕ → EuclidSpace d → ℝ}
    (hε : 0 < ε) (hτ : 0 < τ) (hτ_lt : τ < ε ^ 2)
    (hadm : AdmissiblePos ε B (u 0))
    (hsteps : ∀ n : ℕ, IsFIEStep ε τ B (u n) (u (n + 1))) :
    (∀ n : ℕ, ∀ x ∈ B.closedDomain, 0 ≤ allenCahnResidual ε (u n) x) ∧
      (∀ m n : ℕ, m ≤ n → ∀ x ∈ B.closedDomain, u m x ≤ u n x) :=
  fie_monotone_seq hε hτ hτ_lt hadm.1 hadm.2.2 hsteps

/-! ### Section 4.1: First-Order Convex Splitting Scheme (CSS1) -/

/-- First-order convex splitting step CSS1 (Equation (4.1)):
$\frac{u^{n+1} - u^n}{\tau} = \Delta u^{n+1} + \frac{1}{\varepsilon^2}(u^n - (u^{n+1})^3)$
on $\overline{\Omega}$ with $u^{n+1} \in C^2(\overline{\Omega})$ boundary compatible. -/
def IsCSS1Step {d : ℕ} (ε τ : ℝ) (B : DomainSetting d)
    (u_curr u_next : EuclidSpace d → ℝ) : Prop :=
  IsBoundaryCompatible B u_next ∧
    ∀ x ∈ B.closedDomain,
      (u_next x - u_curr x) / τ =
        laplacianE u_next x + (1 / ε ^ 2) * (u_curr x - (u_next x) ^ 3)

@[simp]
theorem isCSS1Step_iff {d : ℕ} (ε τ : ℝ) (B : DomainSetting d)
    (u_curr u_next : EuclidSpace d → ℝ) :
    IsCSS1Step ε τ B u_curr u_next ↔
      IsBoundaryCompatible B u_next ∧
        ∀ x ∈ B.closedDomain,
          (u_next x - u_curr x) / τ =
            laplacianE u_next x + (1 / ε ^ 2) * (u_curr x - (u_next x) ^ 3) := by
  unfold IsCSS1Step; rfl

theorem isCSS1Step_def {d : ℕ} (ε τ : ℝ) (B : DomainSetting d) :
    IsCSS1Step ε τ B = fun u_curr u_next ↦
      IsBoundaryCompatible B u_next ∧
        ∀ x ∈ B.closedDomain,
          (u_next x - u_curr x) / τ =
            laplacianE u_next x + (1 / ε ^ 2) * (u_curr x - (u_next x) ^ 3) := by
  unfold IsCSS1Step; rfl

/-- Effective implicit-Euler time step $\tau_e := \frac{\varepsilon^2 \tau}{\varepsilon^2 + \tau}$
for CSS1 (Equation (4.3)). -/
noncomputable def css1EffectiveStep (ε τ : ℝ) : ℝ := ε ^ 2 * τ / (ε ^ 2 + τ)

@[simp]
theorem css1EffectiveStep_apply (ε τ : ℝ) :
    css1EffectiveStep ε τ = ε ^ 2 * τ / (ε ^ 2 + τ) := by
  unfold css1EffectiveStep; rfl

theorem css1EffectiveStep_def :
    css1EffectiveStep = fun ε τ ↦ ε ^ 2 * τ / (ε ^ 2 + τ) := by
  unfold css1EffectiveStep; rfl

/-- Physical-time slope compression factor $\alpha_{\mathrm{css}}(\tau) := \frac{\varepsilon^2}
{\varepsilon^2 + \tau}$ for CSS1 (Equation (4.7)). -/
noncomputable def css1SlopeCompression (ε τ : ℝ) : ℝ := ε ^ 2 / (ε ^ 2 + τ)

@[simp]
theorem css1SlopeCompression_apply (ε τ : ℝ) :
    css1SlopeCompression ε τ = ε ^ 2 / (ε ^ 2 + τ) := by
  unfold css1SlopeCompression; rfl

/-- Effective elapsed implicit-Euler time $t_n^{\mathrm{eff}} := n \tau_e$ after $n$ steps of
CSS1 (Equation (4.8)). -/
noncomputable def css1EffectiveTime (ε τ : ℝ) (n : ℕ) : ℝ := (n : ℝ) * css1EffectiveStep ε τ

@[simp]
theorem css1EffectiveTime_apply (ε τ : ℝ) (n : ℕ) :
    css1EffectiveTime ε τ n = (n : ℝ) * css1EffectiveStep ε τ := by
  unfold css1EffectiveTime; rfl

/-- **Lemma 4.1 (`lem:CSS1-effective-step`, effective step bound)**: for every $\varepsilon > 0$
and $\tau > 0$, the effective CSS1 step satisfies $0 < \tau_e < \varepsilon^2$. -/
theorem css1_effective_tau_mem_Ioo {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) :
    0 < css1EffectiveStep ε τ ∧ css1EffectiveStep ε τ < ε ^ 2 := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hden : 0 < ε ^ 2 + τ := by linarith
  rw [css1EffectiveStep_apply]
  refine ⟨div_pos (mul_pos hε2 hτ) hden, ?_⟩
  rw [div_lt_iff₀ hden]; nlinarith

/-- **Lemma 4.1 (`lem:CSS1-effective-step`, scheme equivalence)**: for $\varepsilon > 0$ and
$\tau > 0$, one CSS1 step with nominal step $\tau$ is equivalent to one fully implicit Euler step
with effective step $\tau_e = \varepsilon^2 \tau / (\varepsilon^2 + \tau)$. -/
theorem css1_effective_step_iff {d : ℕ} {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (B : DomainSetting d) (u_curr u_next : EuclidSpace d → ℝ) :
    IsCSS1Step ε τ B u_curr u_next ↔
      IsFIEStep ε (css1EffectiveStep ε τ) B u_curr u_next := by
  have hε2 : (ε ^ 2) ≠ 0 := (sq_pos_of_pos hε).ne'
  have hden : ε ^ 2 + τ ≠ 0 := by linarith [sq_pos_of_pos hε]
  rw [isCSS1Step_iff, isFIEStep_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  rw [allenCahnResidual_apply, css1EffectiveStep_apply]
  have hdiv : (u_next x - u_curr x) / (ε ^ 2 * τ / (ε ^ 2 + τ)) =
      (u_next x - u_curr x) / τ + (1 / ε ^ 2) * (u_next x - u_curr x) := by
    field_simp [hε2, hτ.ne', hden]
  have hrel : (1 / ε ^ 2) * (u_next x - (u_next x) ^ 3) =
      (1 / ε ^ 2) * (u_curr x - (u_next x) ^ 3) + (1 / ε ^ 2) * (u_next x - u_curr x) := by ring
  rw [hdiv]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Theorem 4.2 (`thm:CSS1-monotonicity`, one-step implication)**: for every nominal time step
$\tau > 0$, if $\mathcal{R}_\varepsilon(u^n) \ge 0$ on $\overline{\Omega}$, then the CSS1 update
satisfies $u^{n+1} \ge u^n$ and $\mathcal{R}_\varepsilon(u^{n+1}) \ge 0$ on
$\overline{\Omega}$. -/
theorem css1_monotone_step {d : ℕ} {ε τ : ℝ} {B : DomainSetting d}
    {u_curr u_next : EuclidSpace d → ℝ}
    (hε : 0 < ε) (hτ : 0 < τ)
    (hcurr_compat : IsBoundaryCompatible B u_curr)
    (hstep : IsCSS1Step ε τ B u_curr u_next)
    (hcurr_res : ∀ x ∈ B.closedDomain, 0 ≤ allenCahnResidual ε u_curr x) :
    (∀ x ∈ B.closedDomain, u_curr x ≤ u_next x) ∧
      (∀ x ∈ B.closedDomain, 0 ≤ allenCahnResidual ε u_next x) := by
  obtain ⟨hτe_pos, hτe_lt⟩ := css1_effective_tau_mem_Ioo hε hτ
  exact fie_monotone_step hε hτe_pos hτe_lt hcurr_compat
    ((css1_effective_step_iff hε hτ B u_curr u_next).mp hstep) hcurr_res

/-- **Theorem 4.2 (`thm:CSS1-monotonicity`, inductive sequence form)**: for every $\tau > 0$,
if $\mathcal{R}_\varepsilon(u^0) \ge 0$, then $u^0(x) \le u^1(x) \le u^2(x) \le \cdots$ on
$\overline{\Omega}$. -/
theorem css1_monotone_seq {d : ℕ} {ε τ : ℝ} {B : DomainSetting d}
    {u : ℕ → EuclidSpace d → ℝ}
    (hε : 0 < ε) (hτ : 0 < τ)
    (hu0_compat : IsBoundaryCompatible B (u 0))
    (hu0_res : ∀ x ∈ B.closedDomain, 0 ≤ allenCahnResidual ε (u 0) x)
    (hsteps : ∀ n : ℕ, IsCSS1Step ε τ B (u n) (u (n + 1))) :
    (∀ n : ℕ, ∀ x ∈ B.closedDomain, 0 ≤ allenCahnResidual ε (u n) x) ∧
      (∀ m n : ℕ, m ≤ n → ∀ x ∈ B.closedDomain, u m x ≤ u n x) := by
  obtain ⟨hτe_pos, hτe_lt⟩ := css1_effective_tau_mem_Ioo hε hτ
  exact fie_monotone_seq hε hτe_pos hτe_lt hu0_compat hu0_res
    fun n ↦ (css1_effective_step_iff hε hτ B (u n) (u (n + 1))).mp (hsteps n)

/-- Slope-compression and effective-time asymptotics for CSS1 (Equations (4.7)--(4.8) and
Remark 4.4). -/
theorem css1_effectiveTime_asymptotics {ε : ℝ} (hε : 0 < ε) :
    (∀ τ > 0, css1EffectiveStep ε τ / τ = css1SlopeCompression ε τ) ∧
      Tendsto (css1SlopeCompression ε) atTop (𝓝 0) ∧
      (∀ n : ℕ, Tendsto (fun τ ↦ css1EffectiveTime ε τ n) atTop (𝓝 ((n : ℝ) * ε ^ 2))) ∧
      (∀ τ > 0, Tendsto (fun n : ℕ ↦ css1EffectiveTime ε τ n) atTop atTop) := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hden_atTop : Tendsto (fun τ : ℝ ↦ ε ^ 2 + τ) atTop atTop :=
    tendsto_atTop_add_const_left atTop (ε ^ 2) tendsto_id
  have hslope_lim : Tendsto (css1SlopeCompression ε) atTop (𝓝 0) := by
    unfold css1SlopeCompression
    exact tendsto_const_nhds.div_atTop hden_atTop
  have hτe_lim : Tendsto (css1EffectiveStep ε) atTop (𝓝 (ε ^ 2)) := by
    have heq : css1EffectiveStep ε =ᶠ[atTop]
        fun τ ↦ ε ^ 2 - ε ^ 2 * css1SlopeCompression ε τ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
      have hden : ε ^ 2 + τ ≠ 0 := by linarith
      rw [css1EffectiveStep_apply, css1SlopeCompression_apply]; field_simp [hden]; ring
    exact Tendsto.congr' heq.symm
      (by simpa using tendsto_const_nhds.sub (hslope_lim.const_mul (ε ^ 2)))
  refine ⟨fun τ hτ ↦ ?_, hslope_lim,
    fun n ↦ by simpa [css1EffectiveTime_apply] using hτe_lim.const_mul (n : ℝ),
    fun τ hτ ↦ by
      simpa [css1EffectiveTime_apply] using
        tendsto_natCast_atTop_atTop.atTop_mul_const (css1_effective_tau_mem_Ioo hε hτ).1⟩
  have hden : ε ^ 2 + τ ≠ 0 := by linarith
  rw [css1EffectiveStep_apply, css1SlopeCompression_apply]; field_simp [hτ.ne', hden]

/-- Characterization of spatially constant CSS1 steps (Equation (4.11)). -/
theorem css1_const_step_iff {d : ℕ} {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (B : DomainSetting d) (u₀ U : ℝ) :
    IsCSS1Step ε τ B (fun _ : EuclidSpace d ↦ u₀) (fun _ : EuclidSpace d ↦ U) ↔
      u₀ = (1 - css1EffectiveStep ε τ / ε ^ 2) * U + (css1EffectiveStep ε τ / ε ^ 2) * U ^ 3 := by
  have hε2 : (ε ^ 2) ≠ 0 := (sq_pos_of_pos hε).ne'
  have hden : ε ^ 2 + τ ≠ 0 := by linarith [sq_pos_of_pos hε]
  rw [css1_effective_step_iff hε hτ, isFIEStep_iff]
  have hne : B.closedDomain.Nonempty := by
    cases B with
    | periodic P => exact ⟨0, zero_mem_closedBox P⟩
    | neumann D => exact D.nonempty.mono subset_closure
  constructor
  · rintro ⟨_, hpde⟩
    obtain ⟨x₀, hx₀⟩ := hne
    have h0 := hpde x₀ hx₀
    rw [allenCahnResidual_apply, laplacianE_const, zero_add, css1EffectiveStep_apply] at h0
    rw [css1EffectiveStep_apply]
    field_simp [hε2, hτ.ne', hden] at h0 ⊢; linarith
  · intro heq
    refine ⟨isBoundaryCompatible_const B U, fun x _ ↦ ?_⟩
    rw [allenCahnResidual_apply, laplacianE_const, zero_add, css1EffectiveStep_apply]
    rw [css1EffectiveStep_apply] at heq
    field_simp [hε2, hτ.ne', hden] at heq ⊢; linarith

/-- Existence and uniqueness of the scalar CSS1 iterate $u^1 \in (0, 1)$ solving Equation (4.11)
for homogeneous initial data $u_0 \in (0, 1)$. -/
theorem css1_hom_existsUnique {ε τ u₀ : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (hu₀_pos : 0 < u₀) (hu₀_lt : u₀ < 1) :
    ∃! U : ℝ, U ∈ Set.Icc (0 : ℝ) 1 ∧
      u₀ = (1 - css1EffectiveStep ε τ / ε ^ 2) * U +
        (css1EffectiveStep ε τ / ε ^ 2) * U ^ 3 := by
  obtain ⟨hτe_pos, hτe_lt⟩ := css1_effective_tau_mem_Ioo hε hτ
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  set θ : ℝ := css1EffectiveStep ε τ / ε ^ 2
  have hθ_pos : 0 < θ := div_pos hτe_pos hε2
  have hθ_lt : θ < 1 := (div_lt_one hε2).mpr hτe_lt
  let g : ℝ → ℝ := fun s ↦ (1 - θ) * s + θ * s ^ 3
  have hg_mono : StrictMonoOn g (Set.Icc 0 1) := by
    intro a ha b hb hab
    have hcub : a ^ 3 < b ^ 3 := pow_lt_pow_left₀ hab ha.1 (by norm_num)
    dsimp [g]; nlinarith
  have hu₀_mem : u₀ ∈ Set.Ioo (g 0) (g 1) := by
    simpa [g] using And.intro hu₀_pos hu₀_lt
  obtain ⟨U, hU_Ioo, hU_eq⟩ := intermediate_value_Ioo (zero_le_one : (0 : ℝ) ≤ 1)
    (by fun_prop : Continuous g).continuousOn hu₀_mem
  refine ⟨U, ⟨Set.Ioo_subset_Icc_self hU_Ioo, hU_eq.symm⟩, ?_⟩
  rintro V ⟨hV_Icc, hV_eq⟩
  exact hg_mono.injOn hV_Icc (Set.Ioo_subset_Icc_self hU_Ioo) (hV_eq.symm.trans hU_eq.symm)

/-- **Theorem 4.3 (`thm:CSS1-large-step-limit`)**: for homogeneous initial data $u^0(x) \equiv u_0$
with $0 < u_0 < 1$, the one-step CSS1 iterate satisfies
$\lim_{\tau \to \infty} u^1 = u_0^{1/3} < 1 = \lim_{\tau \to \infty} u(t_1(\tau))$, where
$u(t)$ is the exact homogeneous Allen--Cahn solution and $t_1(\tau) = \tau$. -/
theorem css1_large_step_limit {ε u₀ : ℝ} (hε : 0 < ε) (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1)
    {u₁ : ℝ → ℝ}
    (hu₁ : ∀ τ > 0, u₁ τ ∈ Set.Icc (0 : ℝ) 1 ∧
      u₀ = (1 - css1EffectiveStep ε τ / ε ^ 2) * u₁ τ +
        (css1EffectiveStep ε τ / ε ^ 2) * (u₁ τ) ^ 3) :
    Tendsto u₁ atTop (𝓝 (u₀ ^ ((1 : ℝ) / 3))) ∧
      u₀ ^ ((1 : ℝ) / 3) < 1 ∧
      Tendsto (fun τ ↦ exactHomogeneousSol ε u₀ τ) atTop (𝓝 1) := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hden_atTop : Tendsto (fun τ : ℝ ↦ ε ^ 2 + τ) atTop atTop :=
    tendsto_atTop_add_const_left atTop (ε ^ 2) tendsto_id
  have hrem_lim : Tendsto (fun τ : ℝ ↦ 1 - css1EffectiveStep ε τ / ε ^ 2) atTop (𝓝 0) := by
    have heq : (fun τ : ℝ ↦ 1 - css1EffectiveStep ε τ / ε ^ 2) =ᶠ[atTop]
        fun τ ↦ ε ^ 2 / (ε ^ 2 + τ) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
      have hden : ε ^ 2 + τ ≠ 0 := by linarith
      rw [css1EffectiveStep_apply]; field_simp [hε2.ne', hden]; ring
    exact Tendsto.congr' heq.symm (tendsto_const_nhds.div_atTop hden_atTop)
  have hcub_lim : Tendsto (fun τ : ℝ ↦ (u₁ τ) ^ 3) atTop (𝓝 u₀) := by
    have hneg_lim : Tendsto (fun τ : ℝ ↦ -(1 - css1EffectiveStep ε τ / ε ^ 2)) atTop (𝓝 0) := by
      simpa only [neg_zero] using hrem_lim.neg
    have hdiff_lim : Tendsto (fun τ : ℝ ↦ (u₁ τ) ^ 3 - u₀) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg_lim tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
        obtain ⟨⟨h0, h1⟩, heq⟩ := hu₁ τ hτ
        have hrem_nn : 0 ≤ 1 - css1EffectiveStep ε τ / ε ^ 2 :=
          sub_nonneg.mpr ((div_le_one hε2).mpr (css1_effective_tau_mem_Ioo hε hτ).2.le)
        have hcub_ge : -1 ≤ (u₁ τ) ^ 3 - u₁ τ := by
          have : 0 ≤ (u₁ τ) ^ 3 := by positivity
          linarith
        have hid : (u₁ τ) ^ 3 - u₀ =
            (1 - css1EffectiveStep ε τ / ε ^ 2) * ((u₁ τ) ^ 3 - u₁ τ) := by linarith
        rw [hid]; nlinarith
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
        obtain ⟨⟨h0, h1⟩, heq⟩ := hu₁ τ hτ
        have hrem_nn : 0 ≤ 1 - css1EffectiveStep ε τ / ε ^ 2 :=
          sub_nonneg.mpr ((div_le_one hε2).mpr (css1_effective_tau_mem_Ioo hε hτ).2.le)
        have hcub_le : (u₁ τ) ^ 3 - u₁ τ ≤ 0 := by
          have hsq : (u₁ τ) ^ 2 ≤ 1 := by nlinarith
          have : (u₁ τ) ^ 3 ≤ u₁ τ := by nlinarith
          linarith
        have hid : (u₁ τ) ^ 3 - u₀ =
            (1 - css1EffectiveStep ε τ / ε ^ 2) * ((u₁ τ) ^ 3 - u₁ τ) := by linarith
        rw [hid]; exact mul_nonpos_of_nonneg_of_nonpos hrem_nn hcub_le
    simpa using hdiff_lim.add_const u₀
  have hu₁_lim : Tendsto u₁ atTop (𝓝 (u₀ ^ ((1 : ℝ) / 3))) := by
    have hcomp := ((Real.continuous_rpow_const (q := (1 : ℝ) / 3)).tendsto u₀).comp hcub_lim
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    obtain ⟨⟨h0, _⟩, _⟩ := hu₁ τ hτ
    dsimp only [Function.comp_apply]
    have h3 : ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 := by norm_num
    rw [← Real.rpow_natCast (u₁ τ) 3, ← Real.rpow_mul h0, h3, Real.rpow_one]
  exact ⟨hu₁_lim, Real.rpow_lt_one hu₀.1.le hu₀.2 (by norm_num),
    exactHomogeneousSol_tendsto_one hε hu₀.1 hu₀.2⟩

/-! ### Section 4.2: First-Order Stabilized Semi-Implicit Scheme -/

/-- First-order stabilized semi-implicit step (Equation (4.20)):
$\frac{u^{n+1} - u^n}{\tau} = \Delta u^{n+1} - \frac{1}{\varepsilon^2} f(u^n) - S(u^{n+1} - u^n)$
on $\overline{\Omega}$ with $u^{n+1} \in C^2(\overline{\Omega})$ boundary compatible. -/
def IsStab1Step {d : ℕ} (ε τ S : ℝ) (B : DomainSetting d)
    (u_curr u_next : EuclidSpace d → ℝ) : Prop :=
  IsBoundaryCompatible B u_next ∧
    ∀ x ∈ B.closedDomain,
      (u_next x - u_curr x) / τ =
        laplacianE u_next x - (1 / ε ^ 2) * allenCahnReaction (u_curr x) -
          S * (u_next x - u_curr x)

@[simp]
theorem isStab1Step_iff {d : ℕ} (ε τ S : ℝ) (B : DomainSetting d)
    (u_curr u_next : EuclidSpace d → ℝ) :
    IsStab1Step ε τ S B u_curr u_next ↔
      IsBoundaryCompatible B u_next ∧
        ∀ x ∈ B.closedDomain,
          (u_next x - u_curr x) / τ =
            laplacianE u_next x - (1 / ε ^ 2) * allenCahnReaction (u_curr x) -
              S * (u_next x - u_curr x) := by
  unfold IsStab1Step; rfl

theorem isStab1Step_def {d : ℕ} (ε τ S : ℝ) (B : DomainSetting d) :
    IsStab1Step ε τ S B = fun u_curr u_next ↦
      IsBoundaryCompatible B u_next ∧
        ∀ x ∈ B.closedDomain,
          (u_next x - u_curr x) / τ =
            laplacianE u_next x - (1 / ε ^ 2) * allenCahnReaction (u_curr x) -
              S * (u_next x - u_curr x) := by
  unfold IsStab1Step; rfl

/-- Effective semi-implicit step $\tau_S := \frac{\tau}{1 + S \tau}$ (Equation (4.22)). -/
noncomputable def stab1EffectiveStep (τ S : ℝ) : ℝ := τ / (1 + S * τ)

@[simp]
theorem stab1EffectiveStep_apply (τ S : ℝ) :
    stab1EffectiveStep τ S = τ / (1 + S * τ) := by
  unfold stab1EffectiveStep; rfl

/-- Damping factor $\alpha_S(\tau) := \frac{1}{1 + S \tau}$ (Equation (4.23)). -/
noncomputable def stab1DampingFactor (τ S : ℝ) : ℝ := 1 / (1 + S * τ)

@[simp]
theorem stab1DampingFactor_apply (τ S : ℝ) :
    stab1DampingFactor τ S = 1 / (1 + S * τ) := by
  unfold stab1DampingFactor; rfl

/-- Resolvent increment identity $(\lambda - \Delta)(u^{n+1} - u^n) = \mathcal{R}_\varepsilon(u^n)$
with $\lambda = \frac{1}{\tau} + S$ (Equation (4.21)). -/
theorem stab1_increment_eq {d : ℕ} {ε τ S : ℝ} {B : DomainSetting d}
    {u_curr u_next : EuclidSpace d → ℝ}
    (hcurr_compat : IsBoundaryCompatible B u_curr)
    (hstep : IsStab1Step ε τ S B u_curr u_next)
    {x : EuclidSpace d} (hx : x ∈ B.closedDomain) :
    (1 / τ + S) * (u_next - u_curr) x - laplacianE (u_next - u_curr) x =
      allenCahnResidual ε u_curr x := by
  obtain ⟨hnext_compat, hpde⟩ := (isStab1Step_iff ε τ S B u_curr u_next).mp hstep
  have hlap :=
    laplacianE_sub hnext_compat.contDiff.contDiffAt hcurr_compat.contDiff.contDiffAt (x := x)
  have h0 := hpde x hx
  rw [allenCahnResidual_eq_sub_reaction, hlap, Pi.sub_apply]
  linarith [show (1 / τ + S) * (u_next x - u_curr x) =
    (u_next x - u_curr x) / τ + S * (u_next x - u_curr x) by ring]

/-- Upper-barrier resolvent identity
$(\lambda - \Delta)(1 - u^{n+1}) = \lambda(1 - u^n) - \frac{1}{\varepsilon^2} u^n(1 - (u^n)^2)$
(Equation (4.21a)). -/
theorem stab1_one_sub_eq {d : ℕ} {ε τ S : ℝ} {B : DomainSetting d}
    {u_curr u_next : EuclidSpace d → ℝ}
    (hstep : IsStab1Step ε τ S B u_curr u_next)
    {x : EuclidSpace d} (hx : x ∈ B.closedDomain) :
    (1 / τ + S) * (1 - u_next x) - laplacianE (fun y ↦ 1 - u_next y) x =
      (1 / τ + S) * (1 - u_curr x) - (1 / ε ^ 2) * (u_curr x * (1 - (u_curr x) ^ 2)) := by
  obtain ⟨hnext_compat, hpde⟩ := (isStab1Step_iff ε τ S B u_curr u_next).mp hstep
  have hlap : laplacianE (fun y ↦ 1 - u_next y) x = -laplacianE u_next x := by
    have heq : (fun y : EuclidSpace d ↦ 1 - u_next y) = (fun _ ↦ 1) - u_next := rfl
    rw [heq, laplacianE_sub contDiff_const.contDiffAt hnext_compat.contDiff.contDiffAt,
      laplacianE_const, zero_sub]
  have h0 := hpde x hx; rw [allenCahnReaction_apply] at h0; rw [hlap]
  linarith [show (1 / τ + S) * (u_next x - u_curr x) =
    (u_next x - u_curr x) / τ + S * (u_next x - u_curr x) by ring,
    show u_curr x * (1 - (u_curr x) ^ 2) = -(u_curr x ^ 3 - u_curr x) by ring]

/-- **Theorem 4.5 (`thm:stab1-monotone`, one-step implication)**: for $S \ge 2 / \varepsilon^2$
and any $\tau > 0$, if $0 \le u^n \le 1$ and $\mathcal{R}_\varepsilon(u^n) \ge 0$ on
$\overline{\Omega}$, then $0 \le u^{n+1} \le 1$, $u^{n+1} \ge u^n$, and
$\mathcal{R}_\varepsilon(u^{n+1}) \ge 0$ on $\overline{\Omega}$. -/
theorem stab1_monotone_step {d : ℕ} {ε τ S : ℝ} {B : DomainSetting d}
    {u_curr u_next : EuclidSpace d → ℝ}
    (hε : 0 < ε) (hτ : 0 < τ) (hS : 2 / ε ^ 2 ≤ S)
    (hcurr_compat : IsBoundaryCompatible B u_curr)
    (hcurr_bounds : ∀ x ∈ B.closedDomain, 0 ≤ u_curr x ∧ u_curr x ≤ 1)
    (hcurr_res : ∀ x ∈ B.closedDomain, 0 ≤ allenCahnResidual ε u_curr x)
    (hstep : IsStab1Step ε τ S B u_curr u_next) :
    (∀ x ∈ B.closedDomain, 0 ≤ u_next x ∧ u_next x ≤ 1) ∧
      (∀ x ∈ B.closedDomain, u_curr x ≤ u_next x) ∧
      (∀ x ∈ B.closedDomain, 0 ≤ allenCahnResidual ε u_next x) := by
  obtain ⟨hnext_compat, hpde⟩ := (isStab1Step_iff ε τ S B u_curr u_next).mp hstep
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hS_pos : 0 < S := lt_of_lt_of_le (by positivity) hS
  let lam : ℝ := 1 / τ + S
  have hlam : 0 < lam := by positivity
  have hlam_ge : 2 / ε ^ 2 ≤ lam := by dsimp [lam]; linarith [one_div_pos.mpr hτ]
  have hw_nonneg := variable_coeff_elliptic_min_principle
    (isBoundaryCompatible_sub hnext_compat hcurr_compat) hlam (fun _ _ ↦ le_rfl)
    fun x hx ↦ by rw [stab1_increment_eq hcurr_compat hstep hx]; exact hcurr_res x hx
  have hmono : ∀ x ∈ B.closedDomain, u_curr x ≤ u_next x := fun x hx ↦ by
    have := hw_nonneg x hx; rw [Pi.sub_apply] at this; linarith
  let oneSub : EuclidSpace d → ℝ := fun y ↦ 1 - u_next y
  have h1_sub := variable_coeff_elliptic_min_principle (w := oneSub)
    (isBoundaryCompatible_sub (isBoundaryCompatible_const B 1) hnext_compat)
    hlam (fun _ _ ↦ le_rfl) fun x hx ↦ by
      change 0 ≤ lam * (1 - u_next x) - laplacianE (fun y ↦ 1 - u_next y) x
      rw [stab1_one_sub_eq hstep hx]
      obtain ⟨h0, h1⟩ := hcurr_bounds x hx
      have hfac : u_curr x * (1 - (u_curr x) ^ 2) ≤ 2 * (1 - u_curr x) := by
        have hprod : u_curr x * (1 + u_curr x) ≤ 2 := by nlinarith
        nlinarith
      have hterm : (1 / ε ^ 2) * (u_curr x * (1 - (u_curr x) ^ 2)) ≤ lam * (1 - u_curr x) := by
        calc (1 / ε ^ 2) * (u_curr x * (1 - (u_curr x) ^ 2))
            ≤ (1 / ε ^ 2) * (2 * (1 - u_curr x)) := mul_le_mul_of_nonneg_left hfac (by positivity)
          _ = (2 / ε ^ 2) * (1 - u_curr x) := by ring
          _ ≤ lam * (1 - u_curr x) := mul_le_mul_of_nonneg_right hlam_ge (sub_nonneg.mpr h1)
      linarith
  have hnext_bounds : ∀ x ∈ B.closedDomain, 0 ≤ u_next x ∧ u_next x ≤ 1 := fun x hx ↦
    ⟨(hcurr_bounds x hx).1.trans (hmono x hx),
      by have := h1_sub x hx; dsimp [oneSub] at this; linarith⟩
  refine ⟨hnext_bounds, hmono, fun x hx ↦ ?_⟩
  obtain ⟨h0_c, h1_c⟩ := hcurr_bounds x hx
  obtain ⟨h0_n, h1_n⟩ := hnext_bounds x hx
  have h0 := hpde x hx; rw [allenCahnReaction_apply] at h0; rw [allenCahnResidual_apply]
  set q : ℝ := (u_next x) ^ 2 + u_next x * u_curr x + (u_curr x) ^ 2
  have hq_nn : 0 ≤ q := quad_form_nonneg (u_next x) (u_curr x)
  have hid : laplacianE u_next x + (1 / ε ^ 2) * (u_next x - (u_next x) ^ 3) =
      (lam + (1 / ε ^ 2) * (1 - q)) * (u_next x - u_curr x) -
        ((u_next x - u_curr x) / τ -
          (laplacianE u_next x - (1 / ε ^ 2) * ((u_curr x) ^ 3 - u_curr x) -
            S * (u_next x - u_curr x))) +
        (1 / ε ^ 2) * (((u_next x - (u_next x) ^ 3) - (u_curr x - (u_curr x) ^ 3)) -
          (1 - q) * (u_next x - u_curr x)) := by
    dsimp only [lam]; ring
  rw [hid, h0, cubic_reaction_sub_identity (u_next x) (u_curr x)]
  have hq_le : q ≤ 3 := by dsimp only [q]; nlinarith
  have hcoeff : 0 ≤ lam + (1 / ε ^ 2) * (1 - q) := by
    have h1 : -(2 / ε ^ 2) ≤ (1 / ε ^ 2) * (1 - q) := by
      calc -(2 / ε ^ 2) = (1 / ε ^ 2) * (-2) := by ring
        _ ≤ (1 / ε ^ 2) * (1 - q) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hdiff_nn : 0 ≤ u_next x - u_curr x := sub_nonneg.mpr (hmono x hx)
  nlinarith

/-- **Theorem 4.5 (`thm:stab1-monotone`, inductive sequence form)**: for $S \ge 2 / \varepsilon^2$,
$\tau > 0$, and $u^0 \in \mathcal{A}_\varepsilon^+$, the stabilized iterates stay in $[0, 1]$ and
satisfy $u^0(x) \le u^1(x) \le u^2(x) \le \cdots$ on $\overline{\Omega}$. -/
theorem stab1_monotone_seq {d : ℕ} {ε τ S : ℝ} {B : DomainSetting d}
    {u : ℕ → EuclidSpace d → ℝ}
    (hε : 0 < ε) (hτ : 0 < τ) (hS : 2 / ε ^ 2 ≤ S)
    (hadm : AdmissiblePos ε B (u 0))
    (hsteps : ∀ n : ℕ, IsStab1Step ε τ S B (u n) (u (n + 1))) :
    (∀ n : ℕ, ∀ x ∈ B.closedDomain, 0 ≤ u n x ∧ u n x ≤ 1) ∧
      (∀ n : ℕ, ∀ x ∈ B.closedDomain, 0 ≤ allenCahnResidual ε (u n) x) ∧
      (∀ m n : ℕ, m ≤ n → ∀ x ∈ B.closedDomain, u m x ≤ u n x) := by
  have hcompat_all : ∀ n : ℕ, IsBoundaryCompatible B (u n) := fun n ↦ match n with
    | 0 => hadm.1
    | k + 1 => ((isStab1Step_iff ε τ S B (u k) (u (k + 1))).mp (hsteps k)).1
  have hu0_bounds : ∀ x ∈ B.closedDomain, 0 ≤ u 0 x ∧ u 0 x ≤ 1 :=
    fun x hx ↦ ⟨(hadm.2.1 x hx).1.le, (hadm.2.1 x hx).2⟩
  have hinv : ∀ n : ℕ,
      (∀ x ∈ B.closedDomain, 0 ≤ u n x ∧ u n x ≤ 1) ∧
        (∀ x ∈ B.closedDomain, 0 ≤ allenCahnResidual ε (u n) x) ∧
        (∀ x ∈ B.closedDomain, u n x ≤ u (n + 1) x) := by
    intro n; induction n with
    | zero =>
      exact ⟨hu0_bounds, hadm.2.2,
        (stab1_monotone_step hε hτ hS hadm.1 hu0_bounds hadm.2.2 (hsteps 0)).2.1⟩
    | succ k ih =>
      obtain ⟨hb_k1, _, hres_k1⟩ :=
        stab1_monotone_step hε hτ hS (hcompat_all k) ih.1 ih.2.1 (hsteps k)
      exact ⟨hb_k1, hres_k1,
        (stab1_monotone_step hε hτ hS (hcompat_all (k + 1)) hb_k1 hres_k1 (hsteps (k + 1))).2.1⟩
  refine ⟨fun n ↦ (hinv n).1, fun n ↦ (hinv n).2.1, fun m n hmn x hx ↦ ?_⟩
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans ((hinv k).2.2 x hx)

/-- One-step homogeneous update $u^1 = u_0 + \frac{\tau}{\varepsilon^2(1 + S\tau)} u_0(1 - u_0^2)$
for the first-order stabilized scheme (Equation (4.24)). -/
noncomputable def stab1HomNext (ε S τ u₀ : ℝ) : ℝ :=
  u₀ + (τ / (ε ^ 2 * (1 + S * τ))) * u₀ * (1 - u₀ ^ 2)

@[simp]
theorem stab1HomNext_apply (ε S τ u₀ : ℝ) :
    stab1HomNext ε S τ u₀ = u₀ + (τ / (ε ^ 2 * (1 + S * τ))) * u₀ * (1 - u₀ ^ 2) := by
  unfold stab1HomNext; rfl

theorem stab1HomNext_def :
    stab1HomNext = fun ε S τ u₀ ↦ u₀ + (τ / (ε ^ 2 * (1 + S * τ))) * u₀ * (1 - u₀ ^ 2) := by
  unfold stab1HomNext; rfl

/-- Characterization of spatially constant steps of the first-order stabilized scheme
(Equation (4.24)). -/
theorem stab1_const_step_iff {d : ℕ} {ε τ S : ℝ} (hε : 0 < ε) (hτ : 0 < τ) (hS : 0 ≤ S)
    (B : DomainSetting d) (u₀ U : ℝ) :
    IsStab1Step ε τ S B (fun _ : EuclidSpace d ↦ u₀) (fun _ : EuclidSpace d ↦ U) ↔
      U = stab1HomNext ε S τ u₀ := by
  have hε2 : (ε ^ 2) ≠ 0 := (sq_pos_of_pos hε).ne'
  have hden : 1 + S * τ ≠ 0 := by nlinarith
  rw [isStab1Step_iff, stab1HomNext_apply]
  have hne : B.closedDomain.Nonempty := by
    cases B with
    | periodic P => exact ⟨0, zero_mem_closedBox P⟩
    | neumann D => exact D.nonempty.mono subset_closure
  constructor
  · rintro ⟨_, hpde⟩
    obtain ⟨x₀, hx₀⟩ := hne
    have h0 := hpde x₀ hx₀
    rw [laplacianE_const, allenCahnReaction_apply] at h0
    field_simp [hε2, hτ.ne', hden] at h0 ⊢; linarith
  · intro heq
    refine ⟨isBoundaryCompatible_const B U, fun x _ ↦ ?_⟩
    rw [laplacianE_const, allenCahnReaction_apply, heq]
    field_simp [hε2, hτ.ne', hden]; linarith

/-- **Theorem 4.6 (`thm:stabilized-strong-delay`)**: for homogeneous initial data
$u^0(x) \equiv u_0$ with $0 < u_0 < 1$ and $S \ge 2 / \varepsilon^2$, the one-step stabilized
iterate satisfies
$\lim_{\tau \to \infty} u^1 = u_0 + \frac{1}{S \varepsilon^2} u_0(1 - u_0^2) < 1 =
\lim_{\tau \to \infty} u(t_1(\tau))$, where $u(t)$ is the exact homogeneous Allen--Cahn
solution and $t_1(\tau) = \tau$. -/
theorem stab1_large_step_limit {ε S u₀ : ℝ} (hε : 0 < ε) (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hS : 2 / ε ^ 2 ≤ S) :
    Tendsto (fun τ ↦ stab1HomNext ε S τ u₀) atTop
        (𝓝 (u₀ + (1 / (S * ε ^ 2)) * u₀ * (1 - u₀ ^ 2))) ∧
      u₀ + (1 / (S * ε ^ 2)) * u₀ * (1 - u₀ ^ 2) < 1 ∧
      Tendsto (fun τ ↦ exactHomogeneousSol ε u₀ τ) atTop (𝓝 1) := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hS_pos : 0 < S := lt_of_lt_of_le (by positivity) hS
  have hSε2_ge : 2 ≤ S * ε ^ 2 := (div_le_iff₀ hε2).mp hS
  have hinv_lim : Tendsto (fun τ : ℝ ↦ 1 / (1 + S * τ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_left atTop 1 (tendsto_id.const_mul_atTop hS_pos))
  have hcoeff_lim :
      Tendsto (fun τ : ℝ ↦ τ / (ε ^ 2 * (1 + S * τ))) atTop (𝓝 (1 / (S * ε ^ 2))) := by
    have heq : (fun τ : ℝ ↦ τ / (ε ^ 2 * (1 + S * τ))) =ᶠ[atTop]
        fun τ ↦ (1 / (S * ε ^ 2)) * (1 - 1 / (1 + S * τ)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
      have hden : 1 + S * τ ≠ 0 := by nlinarith
      field_simp [hε2.ne', hS_pos.ne', hden]; ring
    refine Tendsto.congr' heq.symm ?_
    convert (tendsto_const_nhds.sub hinv_lim).const_mul (1 / (S * ε ^ 2)) using 2
    simp [div_eq_mul_inv, mul_comm]
  have hlim1 :
      Tendsto (fun τ ↦ stab1HomNext ε S τ u₀) atTop
        (𝓝 (u₀ + (1 / (S * ε ^ 2)) * u₀ * (1 - u₀ ^ 2))) := by
    convert tendsto_const_nhds.add ((hcoeff_lim.mul_const u₀).mul_const (1 - u₀ ^ 2)) using 2
    simp [stab1HomNext_apply, mul_assoc]
  obtain ⟨hu₀_pos, hu₀_lt⟩ := hu₀
  have hprod_pos : 0 < u₀ * (1 - u₀ ^ 2) := by nlinarith
  have hcoeff_le : 1 / (S * ε ^ 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hSε2_ge
  have hlt1 : u₀ + (1 / (S * ε ^ 2)) * u₀ * (1 - u₀ ^ 2) < 1 := by
    have h1 : u₀ + (1 / (S * ε ^ 2)) * u₀ * (1 - u₀ ^ 2) ≤
        u₀ + (1 / 2 : ℝ) * u₀ * (1 - u₀ ^ 2) := by nlinarith
    have h2 : 1 - (u₀ + (1 / 2 : ℝ) * u₀ * (1 - u₀ ^ 2)) =
        (1 / 2 : ℝ) * (1 - u₀) * (2 - u₀ * (1 + u₀)) := by ring
    have h2u : u₀ * (1 + u₀) < 2 := by nlinarith
    have h3 : 0 < (1 / 2 : ℝ) * (1 - u₀) * (2 - u₀ * (1 + u₀)) := by nlinarith
    linarith
  exact ⟨hlim1, hlt1, exactHomogeneousSol_tendsto_one hε hu₀_pos hu₀_lt⟩

end

end Papers.arxiv_2609_19023
