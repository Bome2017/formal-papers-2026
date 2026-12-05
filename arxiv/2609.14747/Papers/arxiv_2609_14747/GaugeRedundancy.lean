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

public import Papers.arxiv_2609_14747.Lagrangian
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Apparent Potential and Gauge Redundancy of `\delta`

Formalizes Sections 5.1 and 5.2 of Dima Watkins and Gene Chen, *"A Canonical Lagrangian
Formulation of the Two-Dimensional Lotka-Volterra System"* (`arXiv:2609.14747v1`):
1. Comparison between the Newtonian potential $U(q) = \gamma(\beta e^q - \alpha q)$ and the
   apparent Lagrangian potential $V(q) = \beta e^q - \alpha q$ (Section 5.1).
2. Gauge / total-time-derivative shift of canonical momentum on a free particle with $q\dot{q}$
   and removal of $\delta$ from $L_{\mathrm{LV}}$ via $f(q, t) = (q + \gamma t)\ln(e\delta)$,
   yielding the $\delta$-free Lagrangian $L_{\mathrm{LV}}'$, shifted momentum
   $P = p + \ln(e\delta)$, and reduced Hamiltonian $H_{\mathrm{LV}}'$ corresponding to
   $\delta \mapsto e^{-1}$ (Section 5.2).

## Main declarations

- `Papers.«arxiv-2609.14747».lvLagrangianPotential`: apparent Lagrangian potential $V(q)$.
- `Papers.«arxiv-2609.14747».deltaGaugeFn` and `Papers.«arxiv-2609.14747».lvLagrangianReduced`:
  gauge function $f(q, t) = (q + \gamma t)\ln(e\delta)$ and $\delta$-free Lagrangian
  $L_{\mathrm{LV}}'$.
- `Papers.«arxiv-2609.14747».lvMomentumReduced` and
  `Papers.«arxiv-2609.14747».lvHamiltonianReduced`: shifted canonical momentum $P$ and reduced
  Hamiltonian $H_{\mathrm{LV}}'$.
- `Papers.«arxiv-2609.14747».lvHamiltonianReduced_eq_lvHamiltonian_inv_exp`: identification of
  $H_{\mathrm{LV}}'$ with $H_{\mathrm{LV}}$ at $\delta = e^{-1}$.

## Source correspondence

- `main.tex`, Section 5.1 (`\label{sec:discussion:energies}`).
- `main.tex`, Section 5.2 (`The \delta Redundancy`),
  Eqs. (29)–(32) (`\label{eq:canonical-momentum-reduced}`,
  `\label{eq:lv-reduced-hamiltonian}`, `\label{eq:lv-reduced-equations}`).
-/

public section

namespace Papers.arxiv_2609_14747

noncomputable section

/-! ### Section 5.1: Apparent Lagrangian Potential vs. Newtonian Potential -/

/-- Apparent potential `V(q) = \beta e^q - \alpha q` appearing in `L_{\mathrm{LV}}`. -/
@[expose] def lvLagrangianPotential (α β q : ℝ) : ℝ :=
  β * Real.exp q - α * q

theorem lvLagrangianPotential_def (α β q : ℝ) :
    lvLagrangianPotential α β q = β * Real.exp q - α * q :=
  rfl

/-- The Newtonian force potential `U(q)` equals `\gamma V(q)`. -/
theorem lvNewtonianPotential_eq_mul_lvLagrangianPotential (α β γ q : ℝ) :
    lvNewtonianPotential α β γ q = γ * lvLagrangianPotential α β q :=
  rfl

/-! ### Section 5.2: Gauge Redundancy of `\delta` -/

/-- Free-particle illustrative example from Section 5.2: adding `q \dot{q} = \frac{d}{dt}(q^2/2)`
to `L_0 = \frac{1}{2} m \dot{q}^2` shifts the canonical momentum by `q` without changing the
Euler-Lagrange expression `m \ddot{q}`. -/
theorem freeParticle_gauge_shift_example (m : ℝ) (q : ℝ → ℝ) (t : ℝ)
    (hq : DifferentiableAt ℝ q t) (hdd : DifferentiableAt ℝ (deriv q) t) :
    let L₀ : ℝ × ℝ × ℝ → ℝ := fun (v, _, _) ↦ 1 / 2 * m * v ^ 2
    let L₁ : ℝ × ℝ × ℝ → ℝ := fun (v, x, _) ↦ 1 / 2 * m * v ^ 2 + x * v
    TauCeti.lagrangianVelDeriv L₁ (deriv q t) (q t) t =
        TauCeti.lagrangianVelDeriv L₀ (deriv q t) (q t) t + q t ∧
      TauCeti.eulerLagrange1D L₁ q t = TauCeti.eulerLagrange1D L₀ q t := by
  intro L₀ L₁
  have hvel0 : ∀ s, TauCeti.lagrangianVelDeriv L₀ (deriv q s) (q s) s = m * deriv q s := by
    intro s
    rw [TauCeti.lagrangianVelDeriv_def]
    have hd : HasDerivAt (fun w : ℝ ↦ 1 / 2 * m * w ^ 2)
        (1 / 2 * m * (2 * deriv q s ^ 1 * 1)) (deriv q s) :=
      ((hasDerivAt_id (deriv q s)).pow 2).const_mul (1 / 2 * m)
    change deriv (fun w : ℝ ↦ 1 / 2 * m * w ^ 2) (deriv q s) = _
    rw [hd.deriv]
    ring
  have hvel1 : ∀ s, TauCeti.lagrangianVelDeriv L₁ (deriv q s) (q s) s =
      m * deriv q s + q s := by
    intro s
    rw [TauCeti.lagrangianVelDeriv_def]
    have hd : HasDerivAt (fun w : ℝ ↦ 1 / 2 * m * w ^ 2 + q s * w)
        (1 / 2 * m * (2 * deriv q s ^ 1 * 1) + q s * 1) (deriv q s) :=
      (((hasDerivAt_id (deriv q s)).pow 2).const_mul (1 / 2 * m)).fun_add
        ((hasDerivAt_id (deriv q s)).const_mul (q s))
    change deriv (fun w : ℝ ↦ 1 / 2 * m * w ^ 2 + q s * w) (deriv q s) = _
    rw [hd.deriv]
    ring
  refine ⟨?_, ?_⟩
  · rw [hvel1, hvel0]
  · rw [TauCeti.eulerLagrange1D_def, TauCeti.eulerLagrange1D_def,
      TauCeti.lagrangianPosDeriv_def, TauCeti.lagrangianPosDeriv_def]
    have hm1 : TauCeti.lagrangianMomentum L₁ q = fun s ↦ m * deriv q s + q s := by
      ext s
      rw [TauCeti.lagrangianMomentum_def, hvel1]
    have hm0 : TauCeti.lagrangianMomentum L₀ q = fun s ↦ m * deriv q s := by
      ext s
      rw [TauCeti.lagrangianMomentum_def, hvel0]
    have hq1 : HasDerivAt (fun x : ℝ ↦ 1 / 2 * m * deriv q t ^ 2 + x * deriv q t)
        (0 + 1 * deriv q t) (q t) :=
      (hasDerivAt_const (q t) (1 / 2 * m * deriv q t ^ 2)).fun_add
        ((hasDerivAt_id (q t)).mul_const (deriv q t))
    have hq0 : HasDerivAt (fun _ : ℝ ↦ 1 / 2 * m * deriv q t ^ 2) 0 (q t) :=
      hasDerivAt_const (q t) _
    have hdt1 : HasDerivAt (fun s ↦ m * deriv q s + q s) (m * deriv (deriv q) t + deriv q t) t :=
      (hdd.hasDerivAt.const_mul m).fun_add hq.hasDerivAt
    have hdt0 : HasDerivAt (fun s ↦ m * deriv q s) (m * deriv (deriv q) t) t :=
      hdd.hasDerivAt.const_mul m
    rw [hm1, hm0, hdt1.deriv, hdt0.deriv]
    change m * deriv (deriv q) t + deriv q t -
        deriv (fun x : ℝ ↦ 1 / 2 * m * deriv q t ^ 2 + x * deriv q t) (q t) =
      m * deriv (deriv q) t - deriv (fun _ : ℝ ↦ 1 / 2 * m * deriv q t ^ 2) (q t)
    rw [hq1.deriv, hq0.deriv]
    ring

/-- Gauge function `f(q, t) = (q + \gamma t)\ln(e\delta)` whose total time derivative removes
`\delta` from `L_{\mathrm{LV}}`. -/
@[expose] def deltaGaugeFn (γ δ : ℝ) (z : ℝ × ℝ) : ℝ :=
  (z.1 + γ * z.2) * Real.log (Real.exp 1 * δ)

theorem deltaGaugeFn_apply (γ δ q t : ℝ) :
    deltaGaugeFn γ δ (q, t) = (q + γ * t) * Real.log (Real.exp 1 * δ) :=
  rfl

/-- Total time derivative `\frac{d}{dt} f(q, t) = (\dot{q} + \gamma)\ln(e\delta)`. -/
theorem totalTimeDeriv_deltaGaugeFn (γ δ v q t : ℝ) :
    TauCeti.totalTimeDeriv (deltaGaugeFn γ δ) v q t =
      (v + γ) * Real.log (Real.exp 1 * δ) := by
  rw [TauCeti.totalTimeDeriv_def, partialFst_def, partialSnd_def]
  have h1 : HasDerivAt (fun x : ℝ ↦ (x + γ * t) * Real.log (Real.exp 1 * δ))
      ((1 + 0) * Real.log (Real.exp 1 * δ)) q :=
    ((hasDerivAt_id q).fun_add (hasDerivAt_const q (γ * t))).mul_const _
  have h2 : HasDerivAt (fun s : ℝ ↦ (q + γ * s) * Real.log (Real.exp 1 * δ))
      ((0 + γ * 1) * Real.log (Real.exp 1 * δ)) t :=
    ((hasDerivAt_const t q).fun_add ((hasDerivAt_id t).const_mul γ)).mul_const _
  change deriv (fun x : ℝ ↦ (x + γ * t) * Real.log (Real.exp 1 * δ)) q * v +
    deriv (fun s : ℝ ↦ (q + γ * s) * Real.log (Real.exp 1 * δ)) t = _
  rw [h1.deriv, h2.deriv]
  ring

/-- Reduced `\delta`-independent Lagrangian
`L_{\mathrm{LV}}'(q, \dot{q}) = (\dot{q} + \gamma)\ln(\dot{q} + \gamma) -
(\beta e^q - \alpha q)`. -/
@[expose] def lvLagrangianReduced (α β γ : ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  (z.1 + γ) * Real.log (z.1 + γ) - (β * Real.exp z.2.1 - α * z.2.1)

theorem lvLagrangianReduced_apply (α β γ v q t : ℝ) :
    lvLagrangianReduced α β γ (v, q, t) =
      (v + γ) * Real.log (v + γ) - (β * Real.exp q - α * q) :=
  rfl

/-- On `v + \gamma > 0` (`\delta > 0`), adding the total time derivative of `f(q, t)` to
`L_{\mathrm{LV}}` removes `\delta` and produces `L_{\mathrm{LV}}'`. -/
theorem lvLagrangian_add_totalTimeDeriv_eq_reduced {α β γ δ v q t : ℝ}
    (hδ : 0 < δ) (hv : 0 < v + γ) :
    lvLagrangian α β γ δ (v, q, t) + TauCeti.totalTimeDeriv (deltaGaugeFn γ δ) v q t =
      lvLagrangianReduced α β γ (v, q, t) := by
  rw [lvLagrangian_apply, totalTimeDeriv_deltaGaugeFn, lvLagrangianReduced_apply]
  have hδe : δ * Real.exp 1 ≠ 0 := mul_ne_zero hδ.ne' (Real.exp_ne_zero 1)
  have hlog : Real.log ((v + γ) / (δ * Real.exp 1)) =
      Real.log (v + γ) - Real.log (Real.exp 1 * δ) := by
    rw [Real.log_div hv.ne' hδe, mul_comm δ (Real.exp 1)]
  rw [hlog]
  ring

/-- `L_{\mathrm{LV}}'` and `L_{\mathrm{LV}}` have identical Euler-Lagrange expressions on
`\dot{q}(t) + \gamma > 0` (`\delta > 0`). -/
theorem eulerLagrange1D_lvLagrangianReduced_eq {α β γ δ : ℝ} {q : ℝ → ℝ} {t : ℝ}
    (hδ : 0 < δ) (hv : 0 < deriv q t + γ) (hx : ContDiffAt ℝ 2 q t) :
    TauCeti.eulerLagrange1D (lvLagrangianReduced α β γ) q t =
      TauCeti.eulerLagrange1D (lvLagrangian α β γ δ) q t := by
  let U : Set (ℝ × ℝ × ℝ) := {z | 0 < z.1 + γ}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_fst.add continuous_const)
  have htU : (deriv q t, q t, t) ∈ U := hv
  have hcongr : TauCeti.eulerLagrange1D (lvLagrangianReduced α β γ) q t =
      TauCeti.eulerLagrange1D
        (fun z ↦ lvLagrangian α β γ δ z + TauCeti.totalTimeDeriv (deltaGaugeFn γ δ) z.1 z.2.1 z.2.2)
        q t := by
    refine TauCeti.eulerLagrange1D_congrOn_open hU ?_ (hx.of_le (by norm_num)) htU
    intro z hz
    exact (lvLagrangian_add_totalTimeDeriv_eq_reduced hδ hz).symm
  rw [hcongr]
  have hL1 : ContDiffOn ℝ 2 (lvLagrangian α β γ δ) U := by
    have hpos : ∀ z ∈ U, (z.1 + γ) / (δ * Real.exp 1) ≠ 0 :=
      fun z hz ↦ (div_pos hz (mul_pos hδ (Real.exp_pos 1))).ne'
    have hvel : ContDiff ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ z.1 + γ) :=
      contDiff_fst.add contDiff_const
    have hq_proj : ContDiff ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ z.2.1) :=
      (contDiff_fst : ContDiff ℝ 2 (fun w : ℝ × ℝ ↦ w.1)).comp
        (contDiff_snd : ContDiff ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ z.2))
    have hq_term : ContDiff ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ β * Real.exp z.2.1 - α * z.2.1) :=
      (contDiff_const.mul hq_proj.exp).sub (contDiff_const.mul hq_proj)
    exact (hvel.contDiffOn.mul ((hvel.div_const _).contDiffOn.log hpos)).sub hq_term.contDiffOn
  have hPhi : ContDiffOn ℝ 2 (deltaGaugeFn γ δ) Set.univ :=
    ((contDiff_fst.add (contDiff_const.mul contDiff_snd)).mul contDiff_const).contDiffOn
  have hL2 : ContDiffOn ℝ 2
      (fun z : ℝ × ℝ × ℝ ↦ TauCeti.totalTimeDeriv (deltaGaugeFn γ δ) z.1 z.2.1 z.2.2)
      Set.univ := by
    have heq : (fun z : ℝ × ℝ × ℝ ↦ TauCeti.totalTimeDeriv (deltaGaugeFn γ δ) z.1 z.2.1 z.2.2) =
        fun z ↦ (z.1 + γ) * Real.log (Real.exp 1 * δ) := by
      ext z
      exact totalTimeDeriv_deltaGaugeFn γ δ z.1 z.2.1 z.2.2
    rw [heq]
    exact ((contDiff_fst.add contDiff_const).mul contDiff_const).contDiffOn
  rw [TauCeti.eulerLagrange1D_add (hL1.contDiffAt (hU.mem_nhds htU))
    (hL2.contDiffAt Filter.univ_mem) hx,
    TauCeti.eulerLagrange1D_totalTimeDeriv_eq_zero isOpen_univ hPhi hx (Set.mem_univ _), add_zero]

/-- Reduced canonical momentum `P(\dot{q}) = \ln(\dot{q} + \gamma) + 1`. -/
@[expose] def lvMomentumReduced (γ v : ℝ) : ℝ :=
  Real.log (v + γ) + 1

theorem lvMomentumReduced_def (γ v : ℝ) :
    lvMomentumReduced γ v = Real.log (v + γ) + 1 :=
  rfl

/-- `P(\dot{q}) = p(\dot{q}) + \partial f / \partial q = p(\dot{q}) + \ln(e\delta)`
for `\delta > 0` and `\dot{q} + \gamma > 0`. -/
theorem lvMomentumReduced_eq_add_gauge {γ δ v q t : ℝ} (hδ : 0 < δ) (hv : 0 < v + γ) :
    lvMomentumReduced γ v =
      lvMomentumOfVel γ δ v + partialFst (deltaGaugeFn γ δ) (q, t) := by
  rw [lvMomentumReduced_def, lvMomentumOfVel_def, partialFst_def]
  have h1 : HasDerivAt (fun x : ℝ ↦ (x + γ * t) * Real.log (Real.exp 1 * δ))
      ((1 + 0) * Real.log (Real.exp 1 * δ)) q :=
    ((hasDerivAt_id q).fun_add (hasDerivAt_const q (γ * t))).mul_const _
  change Real.log (v + γ) + 1 =
    Real.log ((v + γ) / δ) + deriv (fun x : ℝ ↦ (x + γ * t) * Real.log (Real.exp 1 * δ)) q
  rw [h1.deriv, Real.log_div hv.ne' hδ.ne',
    Real.log_mul (Real.exp_ne_zero 1) hδ.ne', Real.log_exp]
  ring

/-- Reduced Hamiltonian
`H_{\mathrm{LV}}'(P, q) = e^P / e - \gamma P + \beta e^q - \alpha q`. -/
@[expose] def lvHamiltonianReduced (α β γ P q : ℝ) : ℝ :=
  Real.exp P / Real.exp 1 - γ * P + β * Real.exp q - α * q

theorem lvHamiltonianReduced_def (α β γ P q : ℝ) :
    lvHamiltonianReduced α β γ P q = Real.exp P / Real.exp 1 - γ * P + β * Real.exp q - α * q :=
  rfl

/-- `H_{\mathrm{LV}}'` is the Legendre transform of `L_{\mathrm{LV}}'` and coincides with
`H_{\mathrm{LV}}` at `\delta = e^{-1}`. -/
theorem lvHamiltonianReduced_eq_legendreTransform {α β γ v q t : ℝ} (hv : 0 < v + γ) :
    lvHamiltonianReduced α β γ (lvMomentumReduced γ v) q =
      lvMomentumReduced γ v * v - lvLagrangianReduced α β γ (v, q, t) := by
  rw [lvHamiltonianReduced_def, lvMomentumReduced_def, lvLagrangianReduced_apply,
    Real.exp_add, Real.exp_log hv]
  have hexp0 : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  field_simp
  ring

theorem lvHamiltonianReduced_eq_lvHamiltonian_inv_exp (α β γ P q : ℝ) :
    lvHamiltonianReduced α β γ P q = lvHamiltonian α β γ (Real.exp 1)⁻¹ P q := by
  rw [lvHamiltonianReduced_def, lvHamiltonian_def]
  ring

/-- Exponentiating any Hamiltonian solution `(P, q)` of `H_{\mathrm{LV}}'` yields a solution of the
Lotka-Volterra equations with `\delta = e^{-1}` (Eq. 32). -/
theorem isLVSolution_exp_of_isLVHamiltonianReducedSolution {α β γ : ℝ} {P q : ℝ → ℝ} {t : ℝ}
    (hsol : IsLVHamiltonianSolution α β γ (Real.exp 1)⁻¹ P q t) :
    IsLVSolution α β γ (Real.exp 1)⁻¹ (fun s ↦ Real.exp (P s)) (fun s ↦ Real.exp (q s)) t :=
  isLVSolution_exp_of_isLVHamiltonianSolution hsol

end

end Papers.arxiv_2609_14747
