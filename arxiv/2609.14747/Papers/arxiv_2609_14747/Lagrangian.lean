module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dima Watkins, Gene Chen, "A Canonical
   Lagrangian Formulation of the Two-Dimensional Lotka-Volterra System", arXiv:2609.14747 (v1),
   https://arxiv.org/abs/2609.14747. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.NullLagrangian
public import Papers.arxiv_2609_14747.Hamiltonian
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Canonical One-Degree-of-Freedom Lagrangian, Mechanics, and Noether Charge

Formalizes Sections 4.2–4.4 of Dima Watkins and Gene Chen, *"A Canonical Lagrangian Formulation
of the Two-Dimensional Lotka-Volterra System"* (`arXiv:2609.14747v1`):
1. Derivation of the canonical one-degree-of-freedom Lotka-Volterra Lagrangian
   $L_{\mathrm{LV}}(q, \dot{q}) = (\dot{q} + \gamma)\ln\bigl((\dot{q} + \gamma)/(\delta e)\bigr)
   - (\beta e^q - \alpha q)$ via the Legendre transform of $H_{\mathrm{LV}}$, together with its
   conjugate momentum $p(\dot{q}) = \ln((\dot{q} + \gamma)/\delta)$ and non-singular velocity
   Hessian $(\dot{q} + \gamma)^{-1}$ (Section 4.2).
2. Derivation of the second-order Euler-Lagrange equation
   $\ddot{q} = (\alpha - \beta e^q)\dot{q} + \gamma(\alpha - \beta e^q)$, equivalence with the
   canonical Hamiltonian system, analysis of the Newtonian potential well
   $U(q) = \gamma(\beta e^q - \alpha q)$, global minimum $q_{\min} = \ln(\alpha/\beta)$,
   harmonic approximation $\tilde{U}(q)$, small-oscillation frequency
   $\omega = \sqrt{\alpha\gamma}$, and sign turnover between damping and revving (Section 4.3).
3. Time-translation Noether charge $Q_{\mathrm{LV}} = H_{\mathrm{LV}}$ and its on-shell
   conservation (Section 4.4).

## Main declarations

- `Papers.«arxiv-2609.14747».legendreTransform1D`: one-dimensional Legendre transform.
- `Papers.«arxiv-2609.14747».lvMomentumOfVel`: canonical momentum
  $p(\dot{q}) = \ln((\dot{q} + \gamma)/\delta)$.
- `Papers.«arxiv-2609.14747».lvLagrangian`: canonical one-degree-of-freedom Lagrangian
  $L_{\mathrm{LV}}$.
- `Papers.«arxiv-2609.14747».eulerLagrange1D_lvLagrangian_eq_zero_iff`: equivalence with the
  second-order Lotka-Volterra equation of motion.
- `Papers.«arxiv-2609.14747».lvNewtonianPotential`, `Papers.«arxiv-2609.14747».lvEquilibriumCoord`,
  `Papers.«arxiv-2609.14747».lvHarmonicPotential`, and
  `Papers.«arxiv-2609.14747».lvSmallOscFreq`: potential-well and harmonic-oscillation quantities.
- `Papers.«arxiv-2609.14747».noetherTimeCharge` and `Papers.«arxiv-2609.14747».lvNoetherCharge`:
  Noether energy/conserved charge and its equality with `lvHamiltonian`.

## Source correspondence

- `main.tex`, Section 4.2 (`\label{sec:our-lagrangian}`),
  Eqs. (19)–(24) (`\label{eq:hamiltonian-from-lagrangian}`,
  `\label{eq:lagrangian-from-hamiltonian}`, `\label{eq:lv_conjugate_momentum}`,
  `\label{eq:hessian-definition}`, `\label{eq:lv_lagrangian_simplified_form}`).
- `main.tex`, Section 4.3 (`\label{sec:mechanics-of-lv}`),
  Eq. (25) (`\label{eq:lv-lagrangian-eoms}`).
- `main.tex`, Section 4.4 (`Noether's Analysis`), Eqs. (26)–(28)
  (`\label{eq:noether-charge-time-translation-1-dimension}`,
  `\label{eq:noether-charge-lv-lagrangian}`).
-/

public section

namespace Papers.arxiv_2609_14747

noncomputable section

/-! ### Section 4.2: Proposed One-Degree-of-Freedom Lagrangian via Legendre Transform -/

/-- One-dimensional Legendre transform `L(q, \dot{q}) = p(q, \dot{q})\dot{q} - H(p(q, \dot{q}), q)`
with respect to a momentum-velocity map `p(q, \dot{q})`. -/
@[expose] def legendreTransform1D (H : ℝ → ℝ → ℝ) (pOfV : ℝ → ℝ → ℝ) (q v : ℝ) : ℝ :=
  pOfV q v * v - H (pOfV q v) q

theorem legendreTransform1D_def (H : ℝ → ℝ → ℝ) (pOfV : ℝ → ℝ → ℝ) (q v : ℝ) :
    legendreTransform1D H pOfV q v = pOfV q v * v - H (pOfV q v) q :=
  rfl

/-- Canonical momentum `p(\dot{q}) = \ln((\dot{q} + \gamma)/\delta)` obtained by inverting
`\dot{q} = \delta e^p - \gamma` for `\dot{q} + \gamma > 0` and `\delta > 0`. -/
@[expose] def lvMomentumOfVel (γ δ v : ℝ) : ℝ :=
  Real.log ((v + γ) / δ)

theorem lvMomentumOfVel_def (γ δ v : ℝ) :
    lvMomentumOfVel γ δ v = Real.log ((v + γ) / δ) :=
  rfl

/-- Inverting `\dot{q} = \delta e^p - \gamma` recovers `p` when `\delta > 0`. -/
theorem lvMomentumOfVel_leftInverse {γ δ : ℝ} (hδ : 0 < δ) (p : ℝ) :
    lvMomentumOfVel γ δ (δ * Real.exp p - γ) = p := by
  rw [lvMomentumOfVel_def]
  have harg : (δ * Real.exp p - γ + γ) / δ = Real.exp p := by
    have hδ0 : δ ≠ 0 := hδ.ne'
    field_simp
    ring
  rw [harg, Real.log_exp]

/-- Evaluating `\delta e^{p(\dot{q})} - \gamma` recovers `\dot{q}` for `\dot{q} + \gamma > 0`
and `\delta > 0`. -/
theorem lvMomentumOfVel_rightInverse {γ δ v : ℝ} (hδ : 0 < δ) (hv : 0 < v + γ) :
    δ * Real.exp (lvMomentumOfVel γ δ v) - γ = v := by
  rw [lvMomentumOfVel_def, Real.exp_log (div_pos hv hδ)]
  have hδ0 : δ ≠ 0 := hδ.ne'
  field_simp
  ring

/-- Canonical one-degree-of-freedom Lotka-Volterra Lagrangian
`L_{\mathrm{LV}}(q, \dot{q}) = (\dot{q} + \gamma)\ln((\dot{q} + \gamma)/(\delta e)) -
(\beta e^q - \alpha q)`. -/
@[expose] def lvLagrangian (α β γ δ : ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  (z.1 + γ) * Real.log ((z.1 + γ) / (δ * Real.exp 1)) - (β * Real.exp z.2.1 - α * z.2.1)

theorem lvLagrangian_apply (α β γ δ v q t : ℝ) :
    lvLagrangian α β γ δ (v, q, t) =
      (v + γ) * Real.log ((v + γ) / (δ * Real.exp 1)) - (β * Real.exp q - α * q) :=
  rfl

/-- `L_{\mathrm{LV}}` coincides with the one-dimensional Legendre transform of `H_{\mathrm{LV}}`
on the physical velocity domain `v + \gamma > 0` (`\delta > 0`). -/
theorem lvLagrangian_eq_legendreTransform {α β γ δ q v t : ℝ} (hδ : 0 < δ) (hv : 0 < v + γ) :
    lvLagrangian α β γ δ (v, q, t) =
      legendreTransform1D (lvHamiltonian α β γ δ) (fun _ w ↦ lvMomentumOfVel γ δ w) q v := by
  rw [lvLagrangian_apply, legendreTransform1D_def, lvHamiltonian_def]
  have hδ0 : δ ≠ 0 := hδ.ne'
  have hexp0 : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  have hvδ : (v + γ) / δ ≠ 0 := (div_pos hv hδ).ne'
  have hexp_p : δ * Real.exp (lvMomentumOfVel γ δ v) = v + γ := by
    have h1 := lvMomentumOfVel_rightInverse hδ hv
    linarith
  have hlog : Real.log ((v + γ) / (δ * Real.exp 1)) = lvMomentumOfVel γ δ v - 1 := by
    have hdiv : (v + γ) / (δ * Real.exp 1) = ((v + γ) / δ) / Real.exp 1 := by
      field_simp
    rw [hdiv, Real.log_div hvδ hexp0, Real.log_exp, lvMomentumOfVel_def]
  rw [hlog, hexp_p]
  ring

/-- Velocity derivative `\partial L_{\mathrm{LV}} / \partial \dot{q} = p(\dot{q})`
for `\dot{q} + \gamma > 0` and `\delta > 0`. -/
theorem lagrangianVelDeriv_lvLagrangian {α β γ δ v q t : ℝ} (hδ : 0 < δ) (hv : 0 < v + γ) :
    TauCeti.lagrangianVelDeriv (lvLagrangian α β γ δ) v q t = lvMomentumOfVel γ δ v := by
  rw [TauCeti.lagrangianVelDeriv_def]
  have hpos : 0 < (v + γ) / (δ * Real.exp 1) := div_pos hv (mul_pos hδ (Real.exp_pos 1))
  have h0 : (v + γ) / (δ * Real.exp 1) ≠ 0 := hpos.ne'
  have hd : HasDerivAt
      (fun w : ℝ ↦ (w + γ) * Real.log ((w + γ) / (δ * Real.exp 1)) -
        (β * Real.exp q - α * q))
      (lvMomentumOfVel γ δ v) v := by
    have hinner : HasDerivAt (fun w : ℝ ↦ (w + γ) / (δ * Real.exp 1))
        ((1 + 0) / (δ * Real.exp 1)) v :=
      ((hasDerivAt_id v).fun_add (hasDerivAt_const v γ)).div_const (δ * Real.exp 1)
    have hlog : HasDerivAt (fun w : ℝ ↦ Real.log ((w + γ) / (δ * Real.exp 1)))
        (((1 + 0) / (δ * Real.exp 1)) / ((v + γ) / (δ * Real.exp 1))) v :=
      hinner.log h0
    have hmul : HasDerivAt
        (fun w : ℝ ↦ (w + γ) * Real.log ((w + γ) / (δ * Real.exp 1)))
        ((1 + 0) * Real.log ((v + γ) / (δ * Real.exp 1)) +
          (v + γ) * (((1 + 0) / (δ * Real.exp 1)) / ((v + γ) / (δ * Real.exp 1)))) v :=
      ((hasDerivAt_id v).fun_add (hasDerivAt_const v γ)).mul hlog
    have hsub := hmul.fun_sub (hasDerivAt_const v (β * Real.exp q - α * q))
    convert hsub using 1
    have hdiv : (v + γ) / (δ * Real.exp 1) = ((v + γ) / δ) / Real.exp 1 := by field_simp
    have hvδ : (v + γ) / δ ≠ 0 := (div_pos hv hδ).ne'
    have hvg : v + γ ≠ 0 := hv.ne'
    have hδe : δ * Real.exp 1 ≠ 0 := mul_ne_zero hδ.ne' (Real.exp_ne_zero 1)
    rw [lvMomentumOfVel_def, hdiv, Real.log_div hvδ (Real.exp_ne_zero 1), Real.log_exp]
    field_simp
    ring
  change deriv
    (fun w : ℝ ↦ (w + γ) * Real.log ((w + γ) / (δ * Real.exp 1)) - (β * Real.exp q - α * q))
    v = _
  exact hd.deriv

/-- The `1 \times 1` velocity Hessian `\partial^2 L_{\mathrm{LV}} / \partial \dot{q}^2 =
(\dot{q} + \gamma)^{-1}` is strictly positive on `\dot{q} + \gamma > 0`. -/
theorem lvLagrangian_velocityHessian {α β γ δ v q t : ℝ} (hδ : 0 < δ) (hv : 0 < v + γ) :
    deriv (fun w ↦ TauCeti.lagrangianVelDeriv (lvLagrangian α β γ δ) w q t) v = (v + γ)⁻¹ := by
  have hev : (fun w ↦ TauCeti.lagrangianVelDeriv (lvLagrangian α β γ δ) w q t) =ᶠ[nhds v]
      (fun w ↦ lvMomentumOfVel γ δ w) := by
    have hopen : IsOpen {w : ℝ | 0 < w + γ} :=
      isOpen_lt continuous_const (continuous_id.add continuous_const)
    filter_upwards [hopen.mem_nhds hv] with w hw
    exact lagrangianVelDeriv_lvLagrangian hδ hw
  rw [hev.deriv_eq]
  have hd : HasDerivAt (lvMomentumOfVel γ δ) (v + γ)⁻¹ v := by
    have hinner : HasDerivAt (fun w : ℝ ↦ (w + γ) / δ) ((1 + 0) / δ) v :=
      ((hasDerivAt_id v).fun_add (hasDerivAt_const v γ)).div_const δ
    have hlog := hinner.log (div_pos hv hδ).ne'
    change HasDerivAt (fun w : ℝ ↦ Real.log ((w + γ) / δ)) (v + γ)⁻¹ v
    convert hlog using 1
    have hδ0 : δ ≠ 0 := hδ.ne'
    have hvg : v + γ ≠ 0 := hv.ne'
    field_simp
    ring
  exact hd.deriv

/-! ### Section 4.3: Euler-Lagrange Equation and Mechanical Potential Well -/

/-- Position derivative `\partial L_{\mathrm{LV}} / \partial q = \alpha - \beta e^q`. -/
theorem lagrangianPosDeriv_lvLagrangian (α β γ δ v q t : ℝ) :
    TauCeti.lagrangianPosDeriv (lvLagrangian α β γ δ) v q t = α - β * Real.exp q := by
  rw [TauCeti.lagrangianPosDeriv_def]
  have hd : HasDerivAt
      (fun x : ℝ ↦ (v + γ) * Real.log ((v + γ) / (δ * Real.exp 1)) -
        (β * Real.exp x - α * x))
      (0 - (β * Real.exp q - α * 1)) q :=
    (hasDerivAt_const q ((v + γ) * Real.log ((v + γ) / (δ * Real.exp 1)))).fun_sub
      (((Real.hasDerivAt_exp q).const_mul β).fun_sub ((hasDerivAt_id q).const_mul α))
  change deriv
    (fun x : ℝ ↦ (v + γ) * Real.log ((v + γ) / (δ * Real.exp 1)) - (β * Real.exp x - α * x))
    q = _
  rw [hd.deriv]
  ring

/-- Explicit Euler-Lagrange expression for `L_{\mathrm{LV}}` along a twice-differentiable curve
`q` with `\dot{q}(t) + \gamma > 0`:
`\mathcal{E}(L_{\mathrm{LV}})[q](t) =
\ddot{q}(t)/(\dot{q}(t) + \gamma) - (\alpha - \beta e^{q(t)})`. -/
theorem eulerLagrange1D_lvLagrangian {α β γ δ : ℝ} {q : ℝ → ℝ} {t : ℝ}
    (hδ : 0 < δ) (hv : 0 < deriv q t + γ)
    (hcd : ContinuousAt (deriv q) t) (hdd : DifferentiableAt ℝ (deriv q) t) :
    TauCeti.eulerLagrange1D (lvLagrangian α β γ δ) q t =
      deriv (deriv q) t / (deriv q t + γ) - (α - β * Real.exp (q t)) := by
  rw [TauCeti.eulerLagrange1D_def, lagrangianPosDeriv_lvLagrangian]
  have hmom_fun : TauCeti.lagrangianMomentum (lvLagrangian α β γ δ) q =
      fun s ↦ TauCeti.lagrangianVelDeriv (lvLagrangian α β γ δ) (deriv q s) (q s) s := by
    ext s
    exact TauCeti.lagrangianMomentum_def (lvLagrangian α β γ δ) q s
  rw [hmom_fun]
  have hev : (fun s ↦ TauCeti.lagrangianVelDeriv (lvLagrangian α β γ δ) (deriv q s) (q s) s)
      =ᶠ[nhds t] (fun s ↦ lvMomentumOfVel γ δ (deriv q s)) := by
    have hopen : IsOpen {w : ℝ | 0 < w + γ} :=
      isOpen_lt continuous_const (continuous_id.add continuous_const)
    filter_upwards [hcd.eventually (hopen.mem_nhds hv)] with s hs
    exact lagrangianVelDeriv_lvLagrangian hδ hs
  rw [hev.deriv_eq]
  have hinner : HasDerivAt (fun s ↦ (deriv q s + γ) / δ) (deriv (deriv q) t / δ) t := by
    simpa using (hdd.hasDerivAt.fun_add (hasDerivAt_const t γ)).div_const δ
  have hlog : HasDerivAt (fun s ↦ lvMomentumOfVel γ δ (deriv q s))
      ((deriv (deriv q) t / δ) / ((deriv q t + γ) / δ)) t :=
    hinner.log (div_pos hv hδ).ne'
  rw [hlog.deriv]
  have hδ0 : δ ≠ 0 := hδ.ne'
  have hvg : deriv q t + γ ≠ 0 := hv.ne'
  field_simp

/-- The Euler-Lagrange equation for `L_{\mathrm{LV}}` holds if and only if
`\ddot{q} = (\alpha - \beta e^q)\dot{q} + \gamma(\alpha - \beta e^q)`. -/
theorem eulerLagrange1D_lvLagrangian_eq_zero_iff {α β γ δ : ℝ} {q : ℝ → ℝ} {t : ℝ}
    (hδ : 0 < δ) (hv : 0 < deriv q t + γ)
    (hcd : ContinuousAt (deriv q) t) (hdd : DifferentiableAt ℝ (deriv q) t) :
    TauCeti.eulerLagrange1D (lvLagrangian α β γ δ) q t = 0 ↔
      deriv (deriv q) t =
        (α - β * Real.exp (q t)) * deriv q t + γ * (α - β * Real.exp (q t)) := by
  rw [eulerLagrange1D_lvLagrangian hδ hv hcd hdd, sub_eq_zero, div_eq_iff hv.ne']
  constructor <;> intro h <;> linarith

/-- Equivalence between canonical Hamiltonian trajectories `(p, q)` of `H_{\mathrm{LV}}` and
solutions `q` of the one-degree-of-freedom Euler-Lagrange equation for `L_{\mathrm{LV}}` with
momentum `p(s) = \ln((\dot{q}(s) + \gamma)/\delta)`. -/
theorem isLVHamiltonianSolution_iff_eulerLagrange {α β γ δ : ℝ} {q : ℝ → ℝ} {t : ℝ}
    (hδ : 0 < δ) (hv : 0 < deriv q t + γ)
    (hdq : DifferentiableAt ℝ q t) (hcd : ContinuousAt (deriv q) t)
    (hdd : DifferentiableAt ℝ (deriv q) t) :
    IsLVHamiltonianSolution α β γ δ (fun s ↦ lvMomentumOfVel γ δ (deriv q s)) q t ↔
      TauCeti.eulerLagrange1D (lvLagrangian α β γ δ) q t = 0 := by
  rw [isLVHamiltonianSolution_iff,
    eulerLagrange1D_lvLagrangian_eq_zero_iff hδ hv hcd hdd]
  have hvel : δ * Real.exp (lvMomentumOfVel γ δ (deriv q t)) - γ = deriv q t :=
    lvMomentumOfVel_rightInverse hδ hv
  have hinner : HasDerivAt (fun s ↦ (deriv q s + γ) / δ) (deriv (deriv q) t / δ) t := by
    simpa using (hdd.hasDerivAt.fun_add (hasDerivAt_const t γ)).div_const δ
  have hlog : HasDerivAt (fun s ↦ lvMomentumOfVel γ δ (deriv q s))
      (deriv (deriv q) t / (deriv q t + γ)) t := by
    have h1 := hinner.log (div_pos hv hδ).ne'
    change HasDerivAt (fun s ↦ Real.log ((deriv q s + γ) / δ)) _ t
    convert h1 using 1
    have hδ0 : δ ≠ 0 := hδ.ne'
    have hvg : deriv q t + γ ≠ 0 := hv.ne'
    field_simp
  constructor
  · rintro ⟨_, hdp⟩
    have heq : deriv (deriv q) t / (deriv q t + γ) = -(β * Real.exp (q t) - α) :=
      hlog.unique hdp
    rw [div_eq_iff hv.ne'] at heq
    linarith
  · intro heom
    refine ⟨?_, ?_⟩
    · rw [hvel]
      exact hdq.hasDerivAt
    · convert hlog using 1
      rw [heom]
      have hvg : deriv q t + γ ≠ 0 := hv.ne'
      field_simp
      ring

/-- Newtonian potential well `U(q) = \gamma(\beta e^q - \alpha q)` governing the force term
`-U'(q) = \gamma(\alpha - \beta e^q)` in the second-order equation of motion. -/
@[expose] def lvNewtonianPotential (α β γ q : ℝ) : ℝ :=
  γ * (β * Real.exp q - α * q)

theorem lvNewtonianPotential_def (α β γ q : ℝ) :
    lvNewtonianPotential α β γ q = γ * (β * Real.exp q - α * q) :=
  rfl

/-- Equilibrium position `q_{\min} = \ln(\alpha / \beta)` corresponding to the logarithm of the
predator equilibrium density `y^* = \alpha / \beta`. -/
@[expose] def lvEquilibriumCoord (α β : ℝ) : ℝ :=
  Real.log (α / β)

theorem lvEquilibriumCoord_def (α β : ℝ) :
    lvEquilibriumCoord α β = Real.log (α / β) :=
  rfl

/-- First derivative `U'(q) = \gamma(\beta e^q - \alpha)`. -/
theorem deriv_lvNewtonianPotential (α β γ q : ℝ) :
    deriv (lvNewtonianPotential α β γ) q = γ * (β * Real.exp q - α) := by
  have hd : HasDerivAt (lvNewtonianPotential α β γ) (γ * (β * Real.exp q - α * 1)) q :=
    (((Real.hasDerivAt_exp q).const_mul β).fun_sub ((hasDerivAt_id q).const_mul α)).const_mul γ
  convert hd.deriv using 1
  ring

/-- `q_{\min} = \ln(\alpha / \beta)` is a critical point of `U(q)` for `\alpha, \beta > 0`. -/
theorem deriv_lvNewtonianPotential_at_min {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (γ : ℝ) :
    deriv (lvNewtonianPotential α β γ) (lvEquilibriumCoord α β) = 0 := by
  rw [deriv_lvNewtonianPotential, lvEquilibriumCoord_def, Real.exp_log (div_pos hα hβ)]
  have hβ0 : β ≠ 0 := hβ.ne'
  field_simp
  ring

/-- Global minimum inequality `U(q_{\min}) \le U(q)` for all `q \in \mathbb{R}` when
`\alpha, \beta, \gamma > 0`. -/
theorem lvNewtonianPotential_ge_min {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (q : ℝ) :
    lvNewtonianPotential α β γ (lvEquilibriumCoord α β) ≤ lvNewtonianPotential α β γ q := by
  rw [lvNewtonianPotential_def, lvNewtonianPotential_def, lvEquilibriumCoord_def,
    Real.exp_log (div_pos hα hβ)]
  have hβ0 : β ≠ 0 := hβ.ne'
  have hexp : Real.exp (q - Real.log (α / β)) ≥ (q - Real.log (α / β)) + 1 :=
    Real.add_one_le_exp (q - Real.log (α / β))
  have hrewrite : Real.exp (q - Real.log (α / β)) = (β / α) * Real.exp q := by
    rw [Real.exp_sub, Real.exp_log (div_pos hα hβ)]
    field_simp
  rw [hrewrite] at hexp
  have hα0 : α ≠ 0 := hα.ne'
  have hmul : α * ((β / α) * Real.exp q) ≥ α * (q - Real.log (α / β) + 1) :=
    mul_le_mul_of_nonneg_left hexp hα.le
  have h1 : α * ((β / α) * Real.exp q) = β * Real.exp q := by field_simp
  have h2 : β * (α / β) = α := by field_simp
  rw [h1] at hmul
  rw [h2]
  exact mul_le_mul_of_nonneg_left (by linarith) hγ.le

/-- Second derivative `U''(q) = \gamma \beta e^q`. -/
theorem deriv2_lvNewtonianPotential (α β γ q : ℝ) :
    deriv (deriv (lvNewtonianPotential α β γ)) q = γ * β * Real.exp q := by
  have heq : deriv (lvNewtonianPotential α β γ) = fun x ↦ γ * (β * Real.exp x - α) := by
    ext x
    exact deriv_lvNewtonianPotential α β γ x
  rw [heq]
  have hd : HasDerivAt (fun x : ℝ ↦ γ * (β * Real.exp x - α))
      (γ * (β * Real.exp q - 0)) q :=
    (((Real.hasDerivAt_exp q).const_mul β).fun_sub (hasDerivAt_const q α)).const_mul γ
  convert hd.deriv using 1
  ring

/-- Curvature at the minimum: `U''(q_{\min}) = \alpha \gamma` for `\alpha, \beta > 0`. -/
theorem deriv2_lvNewtonianPotential_at_min {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (γ : ℝ) :
    deriv (deriv (lvNewtonianPotential α β γ)) (lvEquilibriumCoord α β) = α * γ := by
  rw [deriv2_lvNewtonianPotential, lvEquilibriumCoord_def, Real.exp_log (div_pos hα hβ)]
  have hβ0 : β ≠ 0 := hβ.ne'
  field_simp

/-- Quadratic harmonic approximation
`\tilde{U}(q) = \frac{1}{2}\alpha \gamma (q - \ln(\alpha/\beta))^2`. -/
@[expose] def lvHarmonicPotential (α β γ q : ℝ) : ℝ :=
  α * γ * (q - Real.log (α / β)) ^ 2 / 2

theorem lvHarmonicPotential_def (α β γ q : ℝ) :
    lvHarmonicPotential α β γ q = α * γ * (q - Real.log (α / β)) ^ 2 / 2 :=
  rfl

/-- `\tilde{U}(q)` equals `U''(q_{\min})(q - q_{\min})^2 / 2`. -/
theorem lvHarmonicPotential_eq_taylor {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (γ q : ℝ) :
    lvHarmonicPotential α β γ q =
      deriv (deriv (lvNewtonianPotential α β γ)) (lvEquilibriumCoord α β) *
        (q - lvEquilibriumCoord α β) ^ 2 / 2 := by
  rw [lvHarmonicPotential_def, deriv2_lvNewtonianPotential_at_min hα hβ γ, lvEquilibriumCoord_def]

/-- Small-oscillation angular frequency `\omega = \sqrt{\alpha \gamma}` around `q_{\min}`. -/
@[expose] def lvSmallOscFreq (α γ : ℝ) : ℝ :=
  Real.sqrt (α * γ)

theorem lvSmallOscFreq_sq {α γ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ) :
    lvSmallOscFreq α γ ^ 2 = α * γ :=
  Real.sq_sqrt (mul_nonneg hα hγ)

/-- Position-dependent damping/revving coefficient `\alpha - \beta e^q` is strictly positive
(revving when `\dot{q} > 0`) if and only if `q < q_{\min} = \ln(\alpha/\beta)`. -/
theorem dragCoeff_pos_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (q : ℝ) :
    0 < α - β * Real.exp q ↔ q < lvEquilibriumCoord α β := by
  rw [lvEquilibriumCoord_def, sub_pos, mul_comm β, ← lt_div_iff₀ hβ,
    Real.lt_log_iff_exp_lt (div_pos hα hβ)]

/-- Position-dependent damping/revving coefficient `\alpha - \beta e^q` is strictly negative
(damping when `\dot{q} > 0`) if and only if `q > q_{\min} = \ln(\alpha/\beta)`. -/
theorem dragCoeff_neg_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (q : ℝ) :
    α - β * Real.exp q < 0 ↔ lvEquilibriumCoord α β < q := by
  rw [lvEquilibriumCoord_def, sub_neg, mul_comm β, ← div_lt_iff₀ hβ,
    Real.log_lt_iff_lt_exp (div_pos hα hβ)]

/-! ### Section 4.4: Noether's Time-Translation Conserved Charge -/

/-- Noether conserved energy/charge `Q = (\partial L / \partial \dot{q})\dot{q} - L` associated
with infinitesimal time translation `t \mapsto t + \delta t` for an autonomous Lagrangian `L`. -/
@[expose] def noetherTimeCharge (L : ℝ × ℝ × ℝ → ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  TauCeti.lagrangianMomentum L q t * deriv q t - L (deriv q t, q t, t)

theorem noetherTimeCharge_def (L : ℝ × ℝ × ℝ → ℝ) (q : ℝ → ℝ) (t : ℝ) :
    noetherTimeCharge L q t =
      TauCeti.lagrangianMomentum L q t * deriv q t - L (deriv q t, q t, t) :=
  rfl

/-- Explicit Noether charge for `L_{\mathrm{LV}}`:
`Q_{\mathrm{LV}}(q, \dot{q}) = \dot{q} - \gamma \ln((\dot{q} + \gamma)/\delta) +
\beta e^q - \alpha q + \gamma`. -/
@[expose] def lvNoetherCharge (α β γ δ q v : ℝ) : ℝ :=
  v - γ * Real.log ((v + γ) / δ) + β * Real.exp q - α * q + γ

theorem lvNoetherCharge_def (α β γ δ q v : ℝ) :
    lvNoetherCharge α β γ δ q v =
      v - γ * Real.log ((v + γ) / δ) + β * Real.exp q - α * q + γ :=
  rfl

/-- Applying `noetherTimeCharge` to `L_{\mathrm{LV}}` yields `Q_{\mathrm{LV}}(q(t), \dot{q}(t))`
whenever `\delta > 0` and `\dot{q}(t) + \gamma > 0`. -/
theorem noetherTimeCharge_lvLagrangian {α β γ δ : ℝ} (hδ : 0 < δ) {q : ℝ → ℝ} {t : ℝ}
    (hv : 0 < deriv q t + γ) :
    noetherTimeCharge (lvLagrangian α β γ δ) q t =
      lvNoetherCharge α β γ δ (q t) (deriv q t) := by
  rw [noetherTimeCharge_def, TauCeti.lagrangianMomentum_def,
    lagrangianVelDeriv_lvLagrangian hδ hv, lvLagrangian_apply, lvNoetherCharge_def,
    lvMomentumOfVel_def]
  have hvδ : (deriv q t + γ) / δ ≠ 0 := (div_pos hv hδ).ne'
  have hdiv : (deriv q t + γ) / (δ * Real.exp 1) = ((deriv q t + γ) / δ) / Real.exp 1 := by
    field_simp
  rw [hdiv, Real.log_div hvδ (Real.exp_ne_zero 1), Real.log_exp]
  ring

/-- Time derivative of `Q_{\mathrm{LV}}(q(t), \dot{q}(t))` along a twice-differentiable curve:
`\dot{Q}_{\mathrm{LV}} = \dot{q}\bigl[\ddot{q}/(\dot{q} + \gamma) + (\beta e^q - \alpha)\bigr]`. -/
theorem hasDerivAt_lvNoetherCharge {α β γ δ : ℝ} (hδ : 0 < δ) {q : ℝ → ℝ} {t : ℝ}
    (hv : 0 < deriv q t + γ) (hq : HasDerivAt q (deriv q t) t)
    (hdd : HasDerivAt (deriv q) (deriv (deriv q) t) t) :
    HasDerivAt (fun s ↦ lvNoetherCharge α β γ δ (q s) (deriv q s))
      (deriv q t * (deriv (deriv q) t / (deriv q t + γ) + (β * Real.exp (q t) - α))) t := by
  have hinner : HasDerivAt (fun s ↦ (deriv q s + γ) / δ) (deriv (deriv q) t / δ) t := by
    simpa using (hdd.fun_add (hasDerivAt_const t γ)).div_const δ
  have hlog : HasDerivAt (fun s ↦ Real.log ((deriv q s + γ) / δ))
      ((deriv (deriv q) t / δ) / ((deriv q t + γ) / δ)) t :=
    hinner.log (div_pos hv hδ).ne'
  have hexp : HasDerivAt (fun s ↦ Real.exp (q s)) (Real.exp (q t) * deriv q t) t :=
    hq.exp
  have hcomb : HasDerivAt
      (fun s ↦ deriv q s - γ * Real.log ((deriv q s + γ) / δ) +
        β * Real.exp (q s) - α * q s + γ)
      (deriv (deriv q) t - γ * ((deriv (deriv q) t / δ) / ((deriv q t + γ) / δ)) +
        β * (Real.exp (q t) * deriv q t) - α * deriv q t + 0) t :=
    ((((hdd.fun_sub (hlog.const_mul γ)).fun_add (hexp.const_mul β)).fun_sub
      (hq.const_mul α)).fun_add (hasDerivAt_const t γ))
  change HasDerivAt
      (fun s ↦ deriv q s - γ * Real.log ((deriv q s + γ) / δ) +
        β * Real.exp (q s) - α * q s + γ) _ t
  convert hcomb using 1
  have hδ0 : δ ≠ 0 := hδ.ne'
  have hvg : deriv q t + γ ≠ 0 := hv.ne'
  field_simp
  ring

/-- `Q_{\mathrm{LV}}` is conserved on-shell whenever `q` satisfies the Euler-Lagrange equation
`\ddot{q} = (\alpha - \beta e^q)\dot{q} + \gamma(\alpha - \beta e^q)`. -/
theorem hasDerivAt_lvNoetherCharge_eq_zero {α β γ δ : ℝ} (hδ : 0 < δ) {q : ℝ → ℝ} {t : ℝ}
    (hv : 0 < deriv q t + γ) (hq : HasDerivAt q (deriv q t) t)
    (hdd : HasDerivAt (deriv q) (deriv (deriv q) t) t)
    (heom : deriv (deriv q) t =
      (α - β * Real.exp (q t)) * deriv q t + γ * (α - β * Real.exp (q t))) :
    HasDerivAt (fun s ↦ lvNoetherCharge α β γ δ (q s) (deriv q s)) 0 t := by
  have hd := hasDerivAt_lvNoetherCharge (α := α) (β := β) (γ := γ) (δ := δ) hδ hv hq hdd
  convert hd using 1
  rw [heom]
  have hvg : deriv q t + γ ≠ 0 := hv.ne'
  field_simp
  ring

/-- Identifying `p = \ln((\dot{q} + \gamma)/\delta)`, the Noether conserved charge
`Q_{\mathrm{LV}}(q, \dot{q})` equals the canonical Hamiltonian `H_{\mathrm{LV}}(p(\dot{q}), q)`. -/
theorem lvNoetherCharge_eq_lvHamiltonian {α β γ δ q v : ℝ} (hδ : 0 < δ) (hv : 0 < v + γ) :
    lvNoetherCharge α β γ δ q v = lvHamiltonian α β γ δ (lvMomentumOfVel γ δ v) q := by
  rw [lvNoetherCharge_def, lvHamiltonian_def, lvMomentumOfVel_def,
    Real.exp_log (div_pos hv hδ)]
  have hδ0 : δ ≠ 0 := hδ.ne'
  field_simp
  ring

end

end Papers.arxiv_2609_14747
