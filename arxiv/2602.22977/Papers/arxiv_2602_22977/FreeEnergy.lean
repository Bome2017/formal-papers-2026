module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanchun Wang, Ronojoy Adhikari, Michael E.
   Cates, "Coupling between Phase Separation and Geometry on a Closed Elastic Curve: Free Energy
   Minimization and Dynamics", arXiv:2602.22977 (v2), https://arxiv.org/abs/2602.22977, DOI:
   https://doi.org/10.1063/5.0331589. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22977.Frenet

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Coupled Elastic-Cahn-Hilliard Free Energy and Nondimensionalization

This module formalizes the bulk double-well potential, Bogomol'nyi interfacial tension,
dimensional and nondimensional Helfrich-bending, metric-stretching, and Cahn-Hilliard
composition-field free energy functionals, uniform $N = 0$ circular branch energetics, and
characteristic rescaling theory from H. Wang, R. Adhikari, and M. E. Cates, *Coupling between
Phase Separation and Geometry on a Closed Elastic Curve: Free Energy Minimization and Dynamics*
(`arXiv:2602.22977v2`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2602.22977».doubleWell`, `Papers.«arxiv-2602.22977».doubleWellDeriv`,
  `Papers.«arxiv-2602.22977».cahnHilliardTension`: the bulk double-well potential
  $W(c) = \frac{1}{4}c^2(1 - c)^2$, its derivative $W'(c) = \frac{1}{2}c(1 - c)(1 - 2c)$,
  binodal zeros at $\{0, 1\}$, phase-exchange symmetry, spinodal stationary points at
  $\{0, 1, 1/2\}$, quadratic growth bound $c^2 \le 4 + 4W(c)$, and the Cahn-Hilliard interfacial
  tension $\gamma = \alpha\varepsilon / (6\sqrt{2})$ with Bogomol'nyi transition lower bound and
  optimal-profile equipartition.
* `Papers.«arxiv-2602.22977».dimBendingEnergy`, `Papers.«arxiv-2602.22977».dimMetricEnergy`,
  `Papers.«arxiv-2602.22977».dimFieldEnergy`, `Papers.«arxiv-2602.22977».dimTotalEnergy`,
  `Papers.«arxiv-2602.22977».ndBendingEnergy`, `Papers.«arxiv-2602.22977».ndMetricEnergy`,
  `Papers.«arxiv-2602.22977».ndWellEnergy`, `Papers.«arxiv-2602.22977».ndInterfaceEnergy`,
  `Papers.«arxiv-2602.22977».ndFieldEnergy`, `Papers.«arxiv-2602.22977».ndTotalEnergy`:
  dimensional and nondimensional bending, metric, double-well, interfacial, field, and total free
  energy functionals, four-term decomposition, nonnegativity, and exact evaluation on the uniform
  $N = 0$ circular state.
* `Papers.«arxiv-2602.22977».refLengthScale`, `Papers.«arxiv-2602.22977».bendingEnergyScale`,
  `Papers.«arxiv-2602.22977».relaxationTimeScale`, `Papers.«arxiv-2602.22977».ndAlpha`,
  `Papers.«arxiv-2602.22977».ndBeta`, `Papers.«arxiv-2602.22977».ndEpsilon`,
  `Papers.«arxiv-2602.22977».ndKappaZero`, `Papers.«arxiv-2602.22977».ndMobility`:
  characteristic length, energy, and overdamped relaxation time scales, dimensionless parameter
  groups, near-inextensible stiffness scaling $\tilde{\beta} / \tilde{\alpha} = (\beta / \alpha)
  L_0$, and exact rescaling identities for energies, constraints, forces, and fluxes.

## Source correspondence

* Section II.D (`sec: fieldenergy`, lines 310–366; `eq: bend`, `eq: E_metric`, `eq: cahn`,
  `eq: dim_energy_main`, `eq:overdamped_dim_main`, `eq:flux_dim_main`): double-well potential and
  dimensional bending, metric, field, and total free energies.
* Section II.E (`sec: nondim`, lines 367–456; `eq:scales_main`, `eq:nodimgroups`,
  `eq:energy_full_nd`): characteristic scales, dimensionless control parameters, nondimensional
  free energy, and $L_0^3$ near-inextensible scaling.
* Section III.A–B (`sec: analysis`, lines 471, 526–527, 534–548; `table:metastables`):
  Cahn-Hilliard interfacial tension $\gamma$, decomposition into $E_{\mathrm{well}}$ and
  $E_{\mathrm{interface}}$, and uniform $N = 0$ circular branch energetics.
* Appendix B (`secapp: nondimension`, lines 1001–1187; `eq:dim_energy`, `eq:nd_scaling`,
  `eq:nd_energy_full`, `eq:nd_energy`, `eq:nd_params`, `eq:mass_nd`, `eq:dyn_scalings`,
  `eq:force_scaling`, `eq:overdamped_nd`, `eq:flux_dim_app`, `eq:mobility_nd`, `eq:flux_nd_app`):
  nondimensionalization of energy, global constraints, force densities, and diffusive flux.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_22977

open Real MeasureTheory intervalIntegral

/-! ### Section 1: Double-Well Potential and Bogomol'nyi Interfacial Tension -/

/-- The dimensionless double-well potential $W(c) = \frac{1}{4}c^2(1 - c)^2$ modeling bulk phase
separation between dilute ($c = 0$) and dense ($c = 1$) particle coverage phases. -/
noncomputable def doubleWell (c : ℝ) : ℝ :=
  (1 / 4 : ℝ) * c ^ 2 * (1 - c) ^ 2

/-- The derivative $W'(c) = \frac{1}{2}c(1 - c)(1 - 2c)$ of the double-well potential. -/
noncomputable def doubleWellDeriv (c : ℝ) : ℝ :=
  (1 / 2 : ℝ) * c * (1 - c) * (1 - 2 * c)

/-- Smoothness ($C^n$ for any $n \in \mathbb{N}\cup\{\infty,\omega\}$) of `doubleWell`. -/
@[fun_prop]
theorem contDiff_doubleWell {n : WithTop ℕ∞} : ContDiff ℝ n doubleWell := by
  unfold doubleWell
  have hId : ContDiff ℝ n (fun x : ℝ ↦ x) := contDiff_id
  have hc (r : ℝ) : ContDiff ℝ n (fun _ : ℝ ↦ r) := contDiff_const
  exact ((hc (1 / 4)).mul (hId.pow 2)).mul (((hc 1).sub hId).pow 2)

/-- Continuity of `doubleWell`. -/
@[fun_prop]
theorem continuous_doubleWell : Continuous doubleWell :=
  (contDiff_doubleWell (n := 0)).continuous

/-- Smoothness ($C^n$ for any $n \in \mathbb{N}\cup\{\infty,\omega\}$) of `doubleWellDeriv`. -/
@[fun_prop]
theorem contDiff_doubleWellDeriv {n : WithTop ℕ∞} : ContDiff ℝ n doubleWellDeriv := by
  unfold doubleWellDeriv
  have hId : ContDiff ℝ n (fun x : ℝ ↦ x) := contDiff_id
  have hc (r : ℝ) : ContDiff ℝ n (fun _ : ℝ ↦ r) := contDiff_const
  exact (((hc (1 / 2)).mul hId).mul ((hc 1).sub hId)).mul ((hc 1).sub ((hc 2).mul hId))

/-- Continuity of `doubleWellDeriv`. -/
@[fun_prop]
theorem continuous_doubleWellDeriv : Continuous doubleWellDeriv :=
  (contDiff_doubleWellDeriv (n := 0)).continuous

/-- The double-well potential $W(c) = \frac{1}{4}c^2(1 - c)^2$ is everywhere nonnegative. -/
theorem doubleWell_nonneg (c : ℝ) : 0 ≤ doubleWell c := by
  unfold doubleWell; positivity

/-- The double-well potential vanishes at the dilute binodal phase $c = 0$. -/
@[simp]
theorem doubleWell_zero : doubleWell 0 = 0 := by
  unfold doubleWell; ring

/-- The double-well potential vanishes at the dense binodal phase $c = 1$. -/
@[simp]
theorem doubleWell_one : doubleWell 1 = 0 := by
  unfold doubleWell; ring

/-- Value of the double-well potential at the spinodal midpoint $c = 1 / 2$. -/
theorem doubleWell_half : doubleWell (1 / 2 : ℝ) = 1 / 64 := by
  unfold doubleWell; norm_num

/-- The double-well potential vanishes if and only if $c = 0$ or $c = 1$. -/
theorem doubleWell_eq_zero_iff (c : ℝ) :
    doubleWell c = 0 ↔ c = 0 ∨ c = 1 := by
  unfold doubleWell
  constructor
  · intro h
    have hmul : c ^ 2 * (1 - c) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hc | h1c
    · exact Or.inl (sq_eq_zero_iff.mp hc)
    · have hsub : 1 - c = 0 := sq_eq_zero_iff.mp h1c
      exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> ring

/-- Symmetry of the double-well potential under phase exchange $c \mapsto 1 - c$. -/
@[simp]
theorem doubleWell_one_sub (c : ℝ) :
    doubleWell (1 - c) = doubleWell c := by
  unfold doubleWell; ring

/-- Antisymmetry of the double-well derivative under phase exchange $c \mapsto 1 - c$. -/
@[simp]
theorem doubleWellDeriv_one_sub (c : ℝ) :
    doubleWellDeriv (1 - c) = -doubleWellDeriv c := by
  unfold doubleWellDeriv; ring

/-- Global quadratic growth bound $c^2 \le 4 + 4W(c)$ for all $c \in \mathbb{R}$. -/
theorem sq_le_four_add_four_mul_doubleWell (c : ℝ) :
    c ^ 2 ≤ 4 + 4 * doubleWell c := by
  unfold doubleWell
  have h1 : 0 ≤ (c ^ 2 - c - 1) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (c - 1) ^ 2 := sq_nonneg _
  nlinarith

/-- The derivative of `doubleWell` at $c$ is `doubleWellDeriv c`. -/
theorem hasDerivAt_doubleWell (c : ℝ) :
    HasDerivAt doubleWell (doubleWellDeriv c) c := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * c ^ (2 - 1) * 1) c := (hasDerivAt_id c).pow 2
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (2 * (1 - c) ^ (2 - 1) * (0 - 1)) c :=
    ((hasDerivAt_const c (1 : ℝ)).sub (hasDerivAt_id c)).pow 2
  have hprod : HasDerivAt doubleWell
      ((1 / 4 : ℝ) * (2 * c ^ (2 - 1) * 1) * (1 - c) ^ 2 +
        (1 / 4 : ℝ) * c ^ 2 * (2 * (1 - c) ^ (2 - 1) * (0 - 1))) c :=
    ((h1.const_mul (1 / 4 : ℝ)).mul h2)
  have hval : (1 / 4 : ℝ) * (2 * c ^ (2 - 1) * 1) * (1 - c) ^ 2 +
      (1 / 4 : ℝ) * c ^ 2 * (2 * (1 - c) ^ (2 - 1) * (0 - 1)) = doubleWellDeriv c := by
    unfold doubleWellDeriv; ring
  exact hval ▸ hprod

/-- Pointwise identity equating `deriv doubleWell c` with `doubleWellDeriv c`. -/
@[simp]
theorem deriv_doubleWell_apply (c : ℝ) :
    deriv doubleWell c = doubleWellDeriv c :=
  (hasDerivAt_doubleWell c).deriv

/-- Functional identity equating `deriv doubleWell` with `doubleWellDeriv`. -/
theorem deriv_doubleWell :
    deriv doubleWell = doubleWellDeriv := by
  ext c; exact deriv_doubleWell_apply c

/-- The double-well derivative vanishes at the dilute binodal phase $c = 0$. -/
@[simp]
theorem doubleWellDeriv_zero : doubleWellDeriv 0 = 0 := by
  unfold doubleWellDeriv; ring

/-- The double-well derivative vanishes at the dense binodal phase $c = 1$. -/
@[simp]
theorem doubleWellDeriv_one : doubleWellDeriv 1 = 0 := by
  unfold doubleWellDeriv; ring

/-- The double-well derivative vanishes at the spinodal midpoint $c = 2^{-1}$. -/
@[simp]
theorem doubleWellDeriv_inv_two : doubleWellDeriv (2⁻¹ : ℝ) = 0 := by
  unfold doubleWellDeriv; ring

/-- The double-well derivative vanishes at the spinodal midpoint $c = 1 / 2$. -/
theorem doubleWellDeriv_half : doubleWellDeriv (1 / 2 : ℝ) = 0 := by
  unfold doubleWellDeriv; ring

/-- The double-well potential is stationary ($W'(c) = 0$) if and only if $c \in \{0, 1, 1/2\}$. -/
theorem doubleWellDeriv_eq_zero_iff (c : ℝ) :
    doubleWellDeriv c = 0 ↔ c = 0 ∨ c = 1 ∨ c = 1 / 2 := by
  unfold doubleWellDeriv
  constructor
  · intro h
    have hmul : c * (1 - c) * (1 - 2 * c) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h12 | h3
    · rcases mul_eq_zero.mp h12 with hc | h1c
      · exact Or.inl hc
      · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · rintro (rfl | rfl | rfl) <;> ring

/-- The Cahn-Hilliard interfacial tension $\gamma = \alpha\varepsilon / (6\sqrt{2})$ associated
with the double-well potential $W(c) = \frac{1}{4}c^2(1 - c)^2$ and gradient scale $\varepsilon$.
-/
noncomputable def cahnHilliardTension (α ε : ℝ) : ℝ :=
  α * ε / (6 * Real.sqrt 2)

/-- Pointwise Bogomol'nyi completion of squares for the Cahn-Hilliard density:
$W(c) + \frac{\varepsilon^2}{2}(c')^2 = (\frac{1}{2}c(1 - c) - \frac{\varepsilon}{\sqrt{2}}c')^2
+ \frac{\varepsilon}{\sqrt{2}} c(1 - c)c'$. -/
theorem bogomolnyi_completion_sq (ε c c' : ℝ) :
    doubleWell c + (ε ^ 2 / 2) * c' ^ 2 =
      ((1 / 2 : ℝ) * c * (1 - c) - (ε / Real.sqrt 2) * c') ^ 2 +
        (ε / Real.sqrt 2) * (c * (1 - c) * c') := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  unfold doubleWell
  field_simp [hne2]
  ring_nf
  rw [hsq2]
  ring

/-- Bogomol'nyi interfacial energy lower bound: any smooth transition $c : \mathbb{R} \to
\mathbb{R}$ on $[a, b]$ ($a \le b$) connecting the pure binodal phases $c(a) = 0$ and $c(b) = 1$
costs at least `cahnHilliardTension α ε` for $\alpha \ge 0$. -/
theorem cahnHilliardTension_le_transition {α ε a b : ℝ} {c : ℝ → ℝ}
    (hα : 0 ≤ α) (hab : a ≤ b)
    (hc_diff : ∀ s ∈ Set.uIcc a b, DifferentiableAt ℝ c s)
    (hdc_cont : ContinuousOn (deriv c) (Set.Icc a b))
    (ha : c a = 0) (hb : c b = 1) :
    cahnHilliardTension α ε ≤
      α * ∫ s in a..b, (doubleWell (c s) + (ε ^ 2 / 2) * (deriv c s) ^ 2) := by
  have hc_cont : ContinuousOn c (Set.Icc a b) := fun s hs ↦ by
    have hmem : s ∈ Set.uIcc a b := by rwa [Set.uIcc_of_le hab]
    exact (hc_diff s hmem).continuousAt.continuousWithinAt
  let G : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2 - (1 / 3 : ℝ) * x ^ 3
  have hG_deriv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun t ↦ G (c t)) (c s * (1 - c s) * deriv c s) s := by
    intro s hs
    have h1 : HasDerivAt G ((1 / 2 : ℝ) * (2 * (c s) ^ (2 - 1) * 1) -
        (1 / 3 : ℝ) * (3 * (c s) ^ (3 - 1) * 1)) (c s) :=
      (((hasDerivAt_id (c s)).pow 2).const_mul (1 / 2 : ℝ)).sub
        (((hasDerivAt_id (c s)).pow 3).const_mul (1 / 3 : ℝ))
    have hval : ((1 / 2 : ℝ) * (2 * (c s) ^ (2 - 1) * 1) -
        (1 / 3 : ℝ) * (3 * (c s) ^ (3 - 1) * 1)) * deriv c s =
        c s * (1 - c s) * deriv c s := by ring
    exact hval ▸ h1.comp s (hc_diff s hs).hasDerivAt
  have h_flux_cont : ContinuousOn (fun s ↦ c s * (1 - c s) * deriv c s) (Set.Icc a b) :=
    (hc_cont.mul (continuousOn_const.sub hc_cont)).mul hdc_cont
  have h_flux_int : IntervalIntegrable (fun s ↦ c s * (1 - c s) * deriv c s) volume a b :=
    h_flux_cont.intervalIntegrable_of_Icc hab
  have h_ftc : (∫ s in a..b, c s * (1 - c s) * deriv c s) = 1 / 6 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv h_flux_int]
    dsimp [G]
    rw [ha, hb]
    ring
  have h_rhs_cont : ContinuousOn
      (fun s ↦ doubleWell (c s) + (ε ^ 2 / 2) * (deriv c s) ^ 2) (Set.Icc a b) := by
    have hW : ContinuousOn (fun s ↦ doubleWell (c s)) (Set.Icc a b) :=
      continuous_doubleWell.comp_continuousOn' hc_cont
    exact hW.add (continuousOn_const.mul (hdc_cont.pow 2))
  have h_rhs_int : IntervalIntegrable
      (fun s ↦ doubleWell (c s) + (ε ^ 2 / 2) * (deriv c s) ^ 2) volume a b :=
    h_rhs_cont.intervalIntegrable_of_Icc hab
  have h_lhs_int : IntervalIntegrable
      (fun s ↦ (ε / Real.sqrt 2) * (c s * (1 - c s) * deriv c s)) volume a b :=
    h_flux_int.const_mul (ε / Real.sqrt 2)
  have h_mono : (∫ s in a..b, (ε / Real.sqrt 2) * (c s * (1 - c s) * deriv c s)) ≤
      ∫ s in a..b, (doubleWell (c s) + (ε ^ 2 / 2) * (deriv c s) ^ 2) := by
    refine intervalIntegral.integral_mono_on hab h_lhs_int h_rhs_int (fun s _ ↦ ?_)
    rw [bogomolnyi_completion_sq]
    linarith [sq_nonneg ((1 / 2 : ℝ) * c s * (1 - c s) - (ε / Real.sqrt 2) * deriv c s)]
  rw [intervalIntegral.integral_const_mul, h_ftc] at h_mono
  have hmul := mul_le_mul_of_nonneg_left h_mono hα
  have h_eq : α * (ε / Real.sqrt 2 * (1 / 6)) = cahnHilliardTension α ε := by
    unfold cahnHilliardTension; ring
  linarith

/-- Equipartition of bulk double-well and gradient densities along an optimal Bogomol'nyi
interface profile satisfying $\frac{\varepsilon}{\sqrt{2}} c'(s) = \frac{1}{2}c(s)(1 - c(s))$. -/
theorem doubleWell_eq_grad_sq_of_bogomolnyi {ε c c' : ℝ}
    (h_ode : (ε / Real.sqrt 2) * c' = (1 / 2 : ℝ) * c * (1 - c)) :
    doubleWell c = (ε ^ 2 / 2) * c' ^ 2 := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq := congr_arg (fun x : ℝ ↦ x ^ 2) h_ode
  unfold doubleWell
  field_simp [hne2] at hsq ⊢
  rw [hsq2] at hsq
  linarith

/-! ### Section 2: Dimensional and Nondimensional Free Energy Functionals -/

/-- Dimensional Helfrich bending energy
$E_{\mathrm{bending}} = \frac{\beta_\kappa}{2}\int_0^{2\pi} (\kappa(\sigma) - \kappa_0 c(\sigma))^2
h(\sigma)\,d\sigma$ with spontaneous curvature $\kappa_0 c$. -/
noncomputable def dimBendingEnergy (βκ κ₀ : ℝ) (h κ c : ℝ → ℝ) : ℝ :=
  (βκ / 2) * ∫ σ in (0 : ℝ)..(2 * Real.pi), (κ σ - κ₀ * c σ) ^ 2 * h σ

/-- Dimensional local linear-elasticity stretching energy
$E_{\mathrm{metric}} = \frac{\beta}{2}\int_0^{2\pi} (h(\sigma) - h_0(\sigma))^2\,d\sigma$. -/
noncomputable def dimMetricEnergy (β : ℝ) (h₀ h : ℝ → ℝ) : ℝ :=
  (β / 2) * ∫ σ in (0 : ℝ)..(2 * Real.pi), (h σ - h₀ σ) ^ 2

/-- Dimensional Cahn-Hilliard composition-field free energy
$E_{\mathrm{field}} = \alpha\int_0^{2\pi} (W(c(\sigma)) +
\frac{\varepsilon^2}{2}(\partial_s c(\sigma))^2)h(\sigma)\,d\sigma$. -/
noncomputable def dimFieldEnergy (α ε : ℝ) (h c : ℝ → ℝ) : ℝ :=
  α * ∫ σ in (0 : ℝ)..(2 * Real.pi), (doubleWell (c σ) + (ε ^ 2 / 2) * (arcDeriv h c σ) ^ 2) * h σ

/-- Dimensional total coupled free energy
$E = E_{\mathrm{bending}} + E_{\mathrm{metric}} + E_{\mathrm{field}}$. -/
noncomputable def dimTotalEnergy (βκ β α ε κ₀ : ℝ) (h₀ h κ c : ℝ → ℝ) : ℝ :=
  dimBendingEnergy βκ κ₀ h κ c + dimMetricEnergy β h₀ h + dimFieldEnergy α ε h c

/-- Nondimensional Helfrich bending energy
$E_{\mathrm{bending}} = \frac{1}{2}\int_0^{2\pi} (\kappa(\sigma) - \kappa_0 c(\sigma))^2
h(\sigma)\,d\sigma$. -/
noncomputable def ndBendingEnergy (κ₀ : ℝ) (h κ c : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ σ in (0 : ℝ)..(2 * Real.pi), (κ σ - κ₀ * c σ) ^ 2 * h σ

/-- Nondimensional stretching energy
$E_{\mathrm{metric}} = \frac{\beta}{2}\int_0^{2\pi} (h(\sigma) - h_0(\sigma))^2\,d\sigma$. -/
noncomputable def ndMetricEnergy (β : ℝ) (h₀ h : ℝ → ℝ) : ℝ :=
  (β / 2) * ∫ σ in (0 : ℝ)..(2 * Real.pi), (h σ - h₀ σ) ^ 2

/-- Nondimensional bulk double-well free energy
$E_{\mathrm{well}} = \alpha\int_0^{2\pi} W(c(\sigma))h(\sigma)\,d\sigma$. -/
noncomputable def ndWellEnergy (α : ℝ) (h c : ℝ → ℝ) : ℝ :=
  α * ∫ σ in (0 : ℝ)..(2 * Real.pi), doubleWell (c σ) * h σ

/-- Nondimensional square-gradient interfacial energy
$E_{\mathrm{interface}} = \alpha\int_0^{2\pi}
\frac{\varepsilon^2}{2}(\partial_s c(\sigma))^2 h(\sigma)\,d\sigma$. -/
noncomputable def ndInterfaceEnergy (α ε : ℝ) (h c : ℝ → ℝ) : ℝ :=
  α * ∫ σ in (0 : ℝ)..(2 * Real.pi), ((ε ^ 2 / 2) * (arcDeriv h c σ) ^ 2) * h σ

/-- Nondimensional Cahn-Hilliard composition-field free energy
$E_{\mathrm{field}} = \alpha\int_0^{2\pi} (W(c(\sigma)) +
\frac{\varepsilon^2}{2}(\partial_s c(\sigma))^2)h(\sigma)\,d\sigma$. -/
noncomputable def ndFieldEnergy (α ε : ℝ) (h c : ℝ → ℝ) : ℝ :=
  α * ∫ σ in (0 : ℝ)..(2 * Real.pi), (doubleWell (c σ) + (ε ^ 2 / 2) * (arcDeriv h c σ) ^ 2) * h σ

/-- Nondimensional total coupled free energy
$\mathcal{E} = E_{\mathrm{bending}} + E_{\mathrm{metric}} + E_{\mathrm{field}}$. -/
noncomputable def ndTotalEnergy (α β ε κ₀ : ℝ) (h₀ h κ c : ℝ → ℝ) : ℝ :=
  ndBendingEnergy κ₀ h κ c + ndMetricEnergy β h₀ h + ndFieldEnergy α ε h c

/-- Three-term decomposition of `ndTotalEnergy` into bending, metric, and field energy parts. -/
theorem ndTotalEnergy_eq_add_add (α β ε κ₀ : ℝ) (h₀ h κ c : ℝ → ℝ) :
    ndTotalEnergy α β ε κ₀ h₀ h κ c =
      ndBendingEnergy κ₀ h κ c + ndMetricEnergy β h₀ h + ndFieldEnergy α ε h c := by
  rfl

/-- Transfer `HasDerivAt` of the metric-energy interval integral directly to
`ndMetricEnergy β h₀ (h t)`. -/
theorem hasDerivAt_ndMetricEnergy_of_integrand {β : ℝ} {h₀ : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    {v t₀ : ℝ}
    (hd : HasDerivAt
      (fun t ↦ (β / 2) * ∫ σ in (0 : ℝ)..(2 * Real.pi), (h t σ - h₀ σ) ^ 2) v t₀) :
    HasDerivAt (fun t ↦ ndMetricEnergy β h₀ (h t)) v t₀ :=
  hd

/-- Transfer `HasDerivAt` of the bending-energy interval integral directly to
`ndBendingEnergy κ₀ (h t) (κ t) (c t)`. -/
theorem hasDerivAt_ndBendingEnergy_of_integrand {κ₀ : ℝ} {h κ c : ℝ → ℝ → ℝ} {v t₀ : ℝ}
    (hd : HasDerivAt
      (fun t ↦ (1 / 2 : ℝ) * ∫ σ in (0 : ℝ)..(2 * Real.pi), (κ t σ - κ₀ * c t σ) ^ 2 * h t σ)
      v t₀) :
    HasDerivAt (fun t ↦ ndBendingEnergy κ₀ (h t) (κ t) (c t)) v t₀ :=
  hd

/-- Transfer `HasDerivAt` of the field-energy interval integral directly to
`ndFieldEnergy α ε (h t) (c t)`. -/
theorem hasDerivAt_ndFieldEnergy_of_integrand {α ε : ℝ} {h c : ℝ → ℝ → ℝ} {v t₀ : ℝ}
    (hd : HasDerivAt
      (fun t ↦ α * ∫ σ in (0 : ℝ)..(2 * Real.pi),
        (doubleWell (c t σ) + (ε ^ 2 / 2) * (arcDeriv (h t) (c t) σ) ^ 2) * h t σ)
      v t₀) :
    HasDerivAt (fun t ↦ ndFieldEnergy α ε (h t) (c t)) v t₀ :=
  hd

/-- Combine `HasDerivAt` of the bending, metric, and field energies into `HasDerivAt` of
`ndTotalEnergy`. -/
theorem hasDerivAt_ndTotalEnergy_of_parts {α β ε κ₀ : ℝ} {h₀ : ℝ → ℝ}
    {h κ c : ℝ → ℝ → ℝ} {vb vm vf t₀ : ℝ}
    (hb : HasDerivAt (fun t ↦ ndBendingEnergy κ₀ (h t) (κ t) (c t)) vb t₀)
    (hm : HasDerivAt (fun t ↦ ndMetricEnergy β h₀ (h t)) vm t₀)
    (hf : HasDerivAt (fun t ↦ ndFieldEnergy α ε (h t) (c t)) vf t₀) :
    HasDerivAt (fun t ↦ ndTotalEnergy α β ε κ₀ h₀ (h t) (κ t) (c t)) (vb + vm + vf) t₀ :=
  (hb.add hm).add hf

/-- Decomposition of the nondimensional field energy into bulk double-well and interfacial
gradient contributions $E_{\mathrm{field}} = E_{\mathrm{well}} + E_{\mathrm{interface}}$. -/
theorem ndFieldEnergy_eq_ndWellEnergy_add_ndInterfaceEnergy (α ε : ℝ) {h c : ℝ → ℝ}
    (hwell : IntervalIntegrable (fun σ ↦ doubleWell (c σ) * h σ) volume 0 (2 * Real.pi))
    (hintf : IntervalIntegrable (fun σ ↦ ((ε ^ 2 / 2) * (arcDeriv h c σ) ^ 2) * h σ)
      volume 0 (2 * Real.pi)) :
    ndFieldEnergy α ε h c = ndWellEnergy α h c + ndInterfaceEnergy α ε h c := by
  unfold ndFieldEnergy ndWellEnergy ndInterfaceEnergy
  have hadd : (fun σ ↦ (doubleWell (c σ) + (ε ^ 2 / 2) * (arcDeriv h c σ) ^ 2) * h σ) =
      fun σ ↦ doubleWell (c σ) * h σ + ((ε ^ 2 / 2) * (arcDeriv h c σ) ^ 2) * h σ := by
    ext σ; ring
  rw [hadd, intervalIntegral.integral_add hwell hintf, mul_add]

/-- Four-term decomposition of the nondimensional total energy into bending, metric, bulk
double-well, and interfacial gradient energies. -/
theorem ndTotalEnergy_eq_four_term_decomp (α β ε κ₀ : ℝ) (h₀ : ℝ → ℝ) {h κ c : ℝ → ℝ}
    (hwell : IntervalIntegrable (fun σ ↦ doubleWell (c σ) * h σ) volume 0 (2 * Real.pi))
    (hintf : IntervalIntegrable (fun σ ↦ ((ε ^ 2 / 2) * (arcDeriv h c σ) ^ 2) * h σ)
      volume 0 (2 * Real.pi)) :
    ndTotalEnergy α β ε κ₀ h₀ h κ c =
      ndBendingEnergy κ₀ h κ c + ndMetricEnergy β h₀ h +
        ndWellEnergy α h c + ndInterfaceEnergy α ε h c := by
  rw [ndTotalEnergy_eq_add_add, ndFieldEnergy_eq_ndWellEnergy_add_ndInterfaceEnergy α ε hwell hintf]
  ring

/-- Nonnegativity of `ndBendingEnergy` when $h \ge 0$ on $[0, 2\pi]$. -/
theorem ndBendingEnergy_nonneg (κ₀ : ℝ) {h : ℝ → ℝ} (κ c : ℝ → ℝ)
    (hh : ∀ σ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 ≤ h σ) :
    0 ≤ ndBendingEnergy κ₀ h κ c := by
  unfold ndBendingEnergy
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) ?_)
  intro σ hσ; exact mul_nonneg (sq_nonneg _) (hh σ hσ)

/-- Nonnegativity of `ndMetricEnergy` for $\beta \ge 0$. -/
theorem ndMetricEnergy_nonneg {β : ℝ} (h₀ h : ℝ → ℝ) (hβ : 0 ≤ β) :
    0 ≤ ndMetricEnergy β h₀ h := by
  unfold ndMetricEnergy
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) ?_)
  intro σ _; exact sq_nonneg _

/-- Nonnegativity of `ndWellEnergy` for $\alpha \ge 0$ and nonnegative stretch $h$. -/
theorem ndWellEnergy_nonneg {α : ℝ} {h : ℝ → ℝ} (c : ℝ → ℝ) (hα : 0 ≤ α)
    (hh : ∀ σ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 ≤ h σ) :
    0 ≤ ndWellEnergy α h c := by
  unfold ndWellEnergy
  refine mul_nonneg hα (intervalIntegral.integral_nonneg (by positivity) ?_)
  intro σ hσ; exact mul_nonneg (doubleWell_nonneg (c σ)) (hh σ hσ)

/-- Nonnegativity of `ndInterfaceEnergy` for $\alpha \ge 0$ and nonnegative stretch $h$. -/
theorem ndInterfaceEnergy_nonneg {α : ℝ} (ε : ℝ) {h : ℝ → ℝ} (c : ℝ → ℝ) (hα : 0 ≤ α)
    (hh : ∀ σ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 ≤ h σ) :
    0 ≤ ndInterfaceEnergy α ε h c := by
  unfold ndInterfaceEnergy
  refine mul_nonneg hα (intervalIntegral.integral_nonneg (by positivity) ?_)
  intro σ hσ
  have h1 : 0 ≤ (ε ^ 2 / 2) * (arcDeriv h c σ) ^ 2 := by positivity
  exact mul_nonneg h1 (hh σ hσ)

/-- Nonnegativity of `ndFieldEnergy` for $\alpha \ge 0$ and nonnegative stretch $h$. -/
theorem ndFieldEnergy_nonneg {α : ℝ} (ε : ℝ) {h : ℝ → ℝ} (c : ℝ → ℝ) (hα : 0 ≤ α)
    (hh : ∀ σ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 ≤ h σ) :
    0 ≤ ndFieldEnergy α ε h c := by
  unfold ndFieldEnergy
  refine mul_nonneg hα (intervalIntegral.integral_nonneg (by positivity) ?_)
  intro σ hσ
  have h1 : 0 ≤ doubleWell (c σ) + (ε ^ 2 / 2) * (arcDeriv h c σ) ^ 2 :=
    add_nonneg (doubleWell_nonneg (c σ)) (by positivity)
  exact mul_nonneg h1 (hh σ hσ)

/-- Nonnegativity of `ndTotalEnergy` for $\alpha \ge 0$, $\beta \ge 0$, and nonnegative stretch
$h$. -/
theorem ndTotalEnergy_nonneg {α β : ℝ} (ε κ₀ : ℝ) (h₀ : ℝ → ℝ) {h : ℝ → ℝ} (κ c : ℝ → ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hh : ∀ σ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 ≤ h σ) :
    0 ≤ ndTotalEnergy α β ε κ₀ h₀ h κ c := by
  rw [ndTotalEnergy_eq_add_add]
  exact add_nonneg (add_nonneg (ndBendingEnergy_nonneg κ₀ κ c hh) (ndMetricEnergy_nonneg h₀ h hβ))
    (ndFieldEnergy_nonneg ε c hα hh)

/-- Nonnegativity of `dimTotalEnergy` for $\beta_\kappa \ge 0$, $\beta \ge 0$, $\alpha \ge 0$, and
nonnegative stretch $h$. -/
theorem dimTotalEnergy_nonneg {βκ β α : ℝ} (ε κ₀ : ℝ) (h₀ : ℝ → ℝ) {h : ℝ → ℝ} (κ c : ℝ → ℝ)
    (hβκ : 0 ≤ βκ) (hβ : 0 ≤ β) (hα : 0 ≤ α)
    (hh : ∀ σ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 ≤ h σ) :
    0 ≤ dimTotalEnergy βκ β α ε κ₀ h₀ h κ c := by
  have hbend : 0 ≤ dimBendingEnergy βκ κ₀ h κ c := by
    unfold dimBendingEnergy
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) ?_)
    intro σ hσ; exact mul_nonneg (sq_nonneg _) (hh σ hσ)
  have hmet : 0 ≤ dimMetricEnergy β h₀ h := by
    unfold dimMetricEnergy
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) ?_)
    intro σ _; exact sq_nonneg _
  have hfld : 0 ≤ dimFieldEnergy α ε h c := by
    unfold dimFieldEnergy
    refine mul_nonneg hα (intervalIntegral.integral_nonneg (by positivity) ?_)
    intro σ hσ
    exact mul_nonneg (add_nonneg (doubleWell_nonneg _) (by positivity)) (hh σ hσ)
  unfold dimTotalEnergy
  exact add_nonneg (add_nonneg hbend hmet) hfld

/-- Vanishing of `ndMetricEnergy` when stretching stiffness $\beta = 0$. -/
@[simp]
theorem ndMetricEnergy_zero (h₀ h : ℝ → ℝ) : ndMetricEnergy 0 h₀ h = 0 := by
  unfold ndMetricEnergy
  rw [zero_div, zero_mul]

/-- Vanishing of `ndWellEnergy` when mixing strength $\alpha = 0$. -/
@[simp]
theorem ndWellEnergy_zero (h c : ℝ → ℝ) : ndWellEnergy 0 h c = 0 := by
  unfold ndWellEnergy
  exact zero_mul _

/-- Vanishing of `ndInterfaceEnergy` when mixing strength $\alpha = 0$. -/
@[simp]
theorem ndInterfaceEnergy_zero (ε : ℝ) (h c : ℝ → ℝ) : ndInterfaceEnergy 0 ε h c = 0 := by
  unfold ndInterfaceEnergy
  exact zero_mul _

/-- Vanishing of `ndFieldEnergy` when mixing strength $\alpha = 0$. -/
@[simp]
theorem ndFieldEnergy_zero (ε : ℝ) (h c : ℝ → ℝ) : ndFieldEnergy 0 ε h c = 0 := by
  unfold ndFieldEnergy
  exact zero_mul _

/-- Reduction of `ndBendingEnergy` under identically zero concentration $c \equiv 0$. -/
theorem ndBendingEnergy_zero_conc (κ₀ : ℝ) (h κ : ℝ → ℝ) :
    ndBendingEnergy κ₀ h κ (fun _ ↦ 0) =
      (1 / 2 : ℝ) * ∫ σ in (0 : ℝ)..(2 * Real.pi), κ σ ^ 2 * h σ := by
  unfold ndBendingEnergy
  simp only [mul_zero, sub_zero]

/-- Reduction of `ndTotalEnergy` to pure Willmore bending energy when $\alpha = 0$, $\beta = 0$,
and $c \equiv 0$. -/
theorem ndTotalEnergy_zero_alpha_beta (ε κ₀ : ℝ) (h₀ h κ : ℝ → ℝ) :
    ndTotalEnergy 0 0 ε κ₀ h₀ h κ (fun _ ↦ 0) =
      (1 / 2 : ℝ) * ∫ σ in (0 : ℝ)..(2 * Real.pi), κ σ ^ 2 * h σ := by
  rw [ndTotalEnergy_eq_add_add, ndBendingEnergy_zero_conc, ndMetricEnergy_zero,
    ndFieldEnergy_zero, add_zero, add_zero]

/-- Vanishing of the nondimensional square-gradient interfacial energy on any spatially uniform
concentration field $c \equiv c_0$. -/
@[simp]
theorem ndInterfaceEnergy_uniform (α ε : ℝ) (h : ℝ → ℝ) (c₀ : ℝ) :
    ndInterfaceEnergy α ε h (fun _ ↦ c₀) = 0 := by
  simp [ndInterfaceEnergy, arcDeriv_const]

/-- On a uniform $N = 0$ circular configuration with constant stretch $h_c \neq 0$, curvature
$\kappa = m / h_c$, and composition $c = C / h_c$, the nondimensional bending energy equals
$\pi (m - \kappa_0 C)^2 / h_c$. -/
theorem ndBendingEnergy_uniform {κ₀ m C h_c : ℝ} (hh : h_c ≠ 0) :
    ndBendingEnergy κ₀ (fun _ ↦ h_c) (fun _ ↦ m / h_c) (fun _ ↦ C / h_c) =
      Real.pi * (m - κ₀ * C) ^ 2 / h_c := by
  simp only [ndBendingEnergy, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [hh]

/-- On a uniform configuration with constant stretch $h_c$ and unit reference stretch
$h_0 \equiv 1$, the nondimensional metric energy equals $\pi \beta (h_c - 1)^2$. -/
theorem ndMetricEnergy_uniform (β h_c : ℝ) :
    ndMetricEnergy β (fun _ ↦ 1) (fun _ ↦ h_c) = Real.pi * β * (h_c - 1) ^ 2 := by
  simp only [ndMetricEnergy, intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

/-- On a uniform configuration with constant stretch $h_c$ and composition $c = C / h_c$, the
nondimensional bulk double-well energy equals $2\pi \alpha h_c W(C / h_c)$. -/
theorem ndWellEnergy_uniform (α h_c C : ℝ) :
    ndWellEnergy α (fun _ ↦ h_c) (fun _ ↦ C / h_c) =
      2 * Real.pi * α * h_c * doubleWell (C / h_c) := by
  simp only [ndWellEnergy, intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

/-- On a uniform configuration with constant stretch $h_c$ and composition $c = C / h_c$, the
nondimensional Cahn-Hilliard field energy equals $2\pi \alpha h_c W(C / h_c)$. -/
theorem ndFieldEnergy_uniform (α ε h_c C : ℝ) :
    ndFieldEnergy α ε (fun _ ↦ h_c) (fun _ ↦ C / h_c) =
      2 * Real.pi * α * h_c * doubleWell (C / h_c) := by
  simp only [ndFieldEnergy, arcDeriv_const, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- Exact evaluation of the nondimensional total free energy on the uniform $N = 0$ circular state
with constant stretch $h_c \neq 0$, curvature $\kappa = m / h_c$, and composition $c = C / h_c$. -/
theorem ndTotalEnergy_uniform {α β ε κ₀ m C h_c : ℝ} (hh : h_c ≠ 0) :
    ndTotalEnergy α β ε κ₀ (fun _ ↦ 1) (fun _ ↦ h_c) (fun _ ↦ m / h_c) (fun _ ↦ C / h_c) =
      Real.pi * (m - κ₀ * C) ^ 2 / h_c + Real.pi * β * (h_c - 1) ^ 2 +
        2 * Real.pi * α * h_c * doubleWell (C / h_c) := by
  rw [ndTotalEnergy_eq_add_add, ndBendingEnergy_uniform hh, ndMetricEnergy_uniform,
    ndFieldEnergy_uniform]

/-! ### Section 3: Characteristic Scales and Nondimensionalization Theory -/

/-- Characteristic reference length scale $L_0 = (2\pi)^{-1} \int_0^{2\pi} h_0(\sigma)\,d\sigma$.
-/
noncomputable def refLengthScale (h₀ : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * loopLength h₀

/-- For unit reference stretch $h_0 \equiv 1$, the characteristic reference length scale is $1$. -/
@[simp]
theorem refLengthScale_const_one : refLengthScale (fun _ ↦ 1) = 1 := by
  unfold refLengthScale
  rw [loopLength_const_one, one_div, inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]

/-- Characteristic bending energy scale $E_0 = \beta_\kappa / L_0$. -/
noncomputable def bendingEnergyScale (βκ L₀ : ℝ) : ℝ :=
  βκ / L₀

/-- Characteristic overdamped relaxation time scale $T_0 = \zeta L_0^4 / \beta_\kappa$. -/
noncomputable def relaxationTimeScale (ζ βκ L₀ : ℝ) : ℝ :=
  ζ * L₀ ^ 4 / βκ

/-- Dimensionless mixing-strength parameter $\tilde{\alpha} = \alpha L_0^2 / \beta_\kappa$. -/
noncomputable def ndAlpha (α βκ L₀ : ℝ) : ℝ :=
  α * L₀ ^ 2 / βκ

/-- Dimensionless stretching-stiffness parameter $\tilde{\beta} = \beta L_0^3 / \beta_\kappa$. -/
noncomputable def ndBeta (β βκ L₀ : ℝ) : ℝ :=
  β * L₀ ^ 3 / βκ

/-- Dimensionless interfacial-width parameter $\tilde{\varepsilon} = \varepsilon / L_0$. -/
noncomputable def ndEpsilon (ε L₀ : ℝ) : ℝ :=
  ε / L₀

/-- Dimensionless spontaneous-curvature coupling parameter $\tilde{\kappa}_0 = \kappa_0 L_0$. -/
noncomputable def ndKappaZero (κ₀ L₀ : ℝ) : ℝ :=
  κ₀ * L₀

/-- Dimensionless Cahn-Hilliard mobility $\tilde{M} = \zeta M$. -/
noncomputable def ndMobility (ζ M : ℝ) : ℝ :=
  ζ * M

/-- Near-inextensible scaling ratio: the dimensionless stretching stiffness $\tilde{\beta} \sim
L_0^3$ grows faster than $\tilde{\alpha} \sim L_0^2$ by a linear factor of $L_0$. -/
theorem ndBeta_div_ndAlpha_eq {α β βκ L₀ : ℝ} (hα : α ≠ 0) (hβκ : βκ ≠ 0) (hL₀ : L₀ ≠ 0) :
    ndBeta β βκ L₀ / ndAlpha α βκ L₀ = (β / α) * L₀ := by
  unfold ndBeta ndAlpha
  field_simp [hα, hβκ, hL₀]

/-- Rescaling identity $(\beta_\kappa / L_0^2)\tilde{\alpha} = \alpha$ for the dimensionless mixing
parameter $\tilde{\alpha} = \alpha L_0^2 / \beta_\kappa$. -/
theorem ndAlpha_scale_mul_div {α βκ L₀ : ℝ} (hβκ : βκ ≠ 0) (hL₀ : L₀ ≠ 0) :
    (βκ / L₀ ^ 2) * ndAlpha α βκ L₀ = α := by
  unfold ndAlpha
  calc (βκ / L₀ ^ 2) * (α * L₀ ^ 2 / βκ)
      = α * (βκ * βκ⁻¹) * (L₀ ^ 2 * (L₀ ^ 2)⁻¹) := by ring
    _ = α := by rw [mul_inv_cancel₀ hβκ, mul_inv_cancel₀ (pow_ne_zero 2 hL₀), mul_one, mul_one]

/-- Rescaling identity
$(\beta_\kappa / L_0^2)(\tilde{\alpha}\tilde{\varepsilon}^2) = \alpha \varepsilon^2 L_0^{-2}$
for the dimensionless gradient coefficient. -/
theorem ndAlpha_mul_ndEpsilon_sq_scale {α ε βκ L₀ : ℝ} (hβκ : βκ ≠ 0) (hL₀ : L₀ ≠ 0) :
    (βκ / L₀ ^ 2) * (ndAlpha α βκ L₀ * (ndEpsilon ε L₀) ^ 2) = α * ε ^ 2 * L₀⁻¹ ^ 2 := by
  unfold ndAlpha ndEpsilon
  calc (βκ / L₀ ^ 2) * ((α * L₀ ^ 2 / βκ) * (ε / L₀) ^ 2)
      = α * ε ^ 2 * L₀⁻¹ ^ 2 * (βκ * βκ⁻¹) * (L₀ ^ 2 * (L₀ ^ 2)⁻¹) := by
        rw [div_eq_mul_inv ε L₀]; ring
    _ = α * ε ^ 2 * L₀⁻¹ ^ 2 := by
        rw [mul_inv_cancel₀ hβκ, mul_inv_cancel₀ (pow_ne_zero 2 hL₀), mul_one, mul_one]

/-- Rescaling identity for the spontaneous-curvature chemical-potential coupling term
$(\beta_\kappa / L_0^2)\tilde{\kappa}_0 (x - \tilde{\kappa}_0 y) =
\beta_\kappa \kappa_0 (x / L_0 - \kappa_0 y)$. -/
theorem ndKappaZero_coupling_scale {βκ κ₀ L₀ : ℝ} (x y : ℝ) (hL₀ : L₀ ≠ 0) :
    (βκ / L₀ ^ 2) * (ndKappaZero κ₀ L₀ * (x - ndKappaZero κ₀ L₀ * y)) =
      βκ * κ₀ * (x / L₀ - κ₀ * y) := by
  unfold ndKappaZero
  calc (βκ / L₀ ^ 2) * (κ₀ * L₀ * (x - κ₀ * L₀ * y))
      = βκ * κ₀ * (x / L₀ - κ₀ * y * (L₀ * L₀⁻¹)) * (L₀ * L₀⁻¹) := by
        rw [div_eq_mul_inv βκ (L₀ ^ 2), sq, mul_inv_rev]; ring
    _ = βκ * κ₀ * (x / L₀ - κ₀ * y) := by
        rw [mul_inv_cancel₀ hL₀, mul_one, mul_one]

/-- Under the stretch rescaling $h(\sigma) = L_0 \tilde{h}(\sigma)$, the physical arclength
derivative scales as $\partial_s = L_0^{-1} \partial_{\tilde{s}}$. -/
theorem arcDeriv_rescaled (L₀ : ℝ) (hTilde c : ℝ → ℝ) (σ : ℝ) :
    arcDeriv (fun s ↦ L₀ * hTilde s) c σ = L₀⁻¹ * arcDeriv hTilde c σ :=
  arcDeriv_scale L₀ hTilde c σ

/-- Nondimensionalization of the Helfrich bending energy
$E_{\mathrm{bending}} = E_0 \tilde{E}_{\mathrm{bending}}$. -/
theorem dimBendingEnergy_eq_scale_mul {βκ κ₀ L₀ : ℝ} (hTilde κTilde c : ℝ → ℝ)
    (hL₀ : L₀ ≠ 0) :
    dimBendingEnergy βκ (ndKappaZero κ₀ L₀ / L₀) (fun σ ↦ L₀ * hTilde σ)
        (fun σ ↦ κTilde σ / L₀) c =
      bendingEnergyScale βκ L₀ *
        ndBendingEnergy (ndKappaZero κ₀ L₀) hTilde κTilde c := by
  unfold dimBendingEnergy bendingEnergyScale ndBendingEnergy ndKappaZero
  have hint : (fun σ ↦ (κTilde σ / L₀ - κ₀ * L₀ / L₀ * c σ) ^ 2 * (L₀ * hTilde σ)) =
      fun σ ↦ L₀⁻¹ * ((κTilde σ - κ₀ * L₀ * c σ) ^ 2 * hTilde σ) := by
    ext σ; field_simp [hL₀]
  rw [hint, intervalIntegral.integral_const_mul]; ring

/-- Nondimensionalization of the metric stretching energy
$E_{\mathrm{metric}} = E_0 \tilde{E}_{\mathrm{metric}}$. -/
theorem dimMetricEnergy_eq_scale_mul {β βκ L₀ : ℝ} (h₀Tilde hTilde : ℝ → ℝ)
    (hL₀ : L₀ ≠ 0) (hβκ : βκ ≠ 0) :
    dimMetricEnergy β (fun σ ↦ L₀ * h₀Tilde σ) (fun σ ↦ L₀ * hTilde σ) =
      bendingEnergyScale βκ L₀ * ndMetricEnergy (ndBeta β βκ L₀) h₀Tilde hTilde := by
  unfold dimMetricEnergy bendingEnergyScale ndMetricEnergy ndBeta
  have hint : (fun σ ↦ (L₀ * hTilde σ - L₀ * h₀Tilde σ) ^ 2) =
      fun σ ↦ L₀ ^ 2 * (hTilde σ - h₀Tilde σ) ^ 2 := by
    ext σ; ring
  rw [hint, intervalIntegral.integral_const_mul]; field_simp [hL₀, hβκ]

/-- Nondimensionalization of the Cahn-Hilliard field energy
$E_{\mathrm{field}} = E_0 \tilde{E}_{\mathrm{field}}$. -/
theorem dimFieldEnergy_eq_scale_mul {α ε βκ L₀ : ℝ} (hTilde c : ℝ → ℝ)
    (hL₀ : L₀ ≠ 0) (hβκ : βκ ≠ 0) :
    dimFieldEnergy α ε (fun σ ↦ L₀ * hTilde σ) c =
      bendingEnergyScale βκ L₀ *
        ndFieldEnergy (ndAlpha α βκ L₀) (ndEpsilon ε L₀) hTilde c := by
  unfold dimFieldEnergy bendingEnergyScale ndFieldEnergy ndAlpha ndEpsilon
  have hint : (fun σ ↦ (doubleWell (c σ) +
        (ε ^ 2 / 2) * (arcDeriv (fun s ↦ L₀ * hTilde s) c σ) ^ 2) * (L₀ * hTilde σ)) =
      fun σ ↦ L₀ * ((doubleWell (c σ) +
        ((ε / L₀) ^ 2 / 2) * (arcDeriv hTilde c σ) ^ 2) * hTilde σ) := by
    ext σ; rw [arcDeriv_scale]; field_simp [hL₀]
  rw [hint, intervalIntegral.integral_const_mul]
  field_simp [hL₀, hβκ]
  congr 2; ext σ; ring

/-- Nondimensionalization of the total coupled free energy $E = E_0 \tilde{\mathcal{E}}$ under the
characteristic length and energy scales $L_0$ and $E_0 = \beta_\kappa / L_0$. -/
theorem dimTotalEnergy_eq_scale_mul {βκ β α ε κ₀ L₀ : ℝ} (h₀Tilde hTilde κTilde c : ℝ → ℝ)
    (hL₀ : L₀ ≠ 0) (hβκ : βκ ≠ 0) :
    dimTotalEnergy βκ β α ε (ndKappaZero κ₀ L₀ / L₀) (fun σ ↦ L₀ * h₀Tilde σ)
        (fun σ ↦ L₀ * hTilde σ) (fun σ ↦ κTilde σ / L₀) c =
      bendingEnergyScale βκ L₀ *
        ndTotalEnergy (ndAlpha α βκ L₀) (ndBeta β βκ L₀) (ndEpsilon ε L₀)
          (ndKappaZero κ₀ L₀) h₀Tilde hTilde κTilde c := by
  unfold dimTotalEnergy
  rw [ndTotalEnergy_eq_add_add,
    dimBendingEnergy_eq_scale_mul hTilde κTilde c hL₀,
    dimMetricEnergy_eq_scale_mul h₀Tilde hTilde hL₀ hβκ,
    dimFieldEnergy_eq_scale_mul hTilde c hL₀ hβκ]
  ring

/-- Scale invariance of the topological turning integral
$\int_0^{2\pi} \kappa(\sigma)h(\sigma)\,d\sigma =
\int_0^{2\pi} \tilde{\kappa}(\sigma)\tilde{h}(\sigma)\,d\sigma$. -/
theorem totalTurning_rescaled {L₀ : ℝ} (hTilde κTilde : ℝ → ℝ) (hL₀ : L₀ ≠ 0) :
    totalTurning (fun σ ↦ L₀ * hTilde σ) (fun σ ↦ κTilde σ / L₀) =
      totalTurning hTilde κTilde :=
  totalTurning_const_mul_scale hTilde κTilde hL₀

/-- Scale invariance of the dimensionless total coverage
$C = (2\pi)^{-1}\int_0^{2\pi} c(\sigma)\tilde{h}(\sigma)\,d\sigma$ when
$\int_0^{2\pi} h_0(\sigma)\,d\sigma = 2\pi L_0$. -/
theorem dimensionlessCoverage_rescaled {L₀ : ℝ} {h₀ : ℝ → ℝ} (hTilde c : ℝ → ℝ)
    (hL₀ : L₀ ≠ 0) (hlen : loopLength h₀ = 2 * Real.pi * L₀) :
    dimensionlessCoverage h₀ (fun σ ↦ L₀ * hTilde σ) c =
      (1 / (2 * Real.pi)) * totalConcentration hTilde c := by
  rw [dimensionlessCoverage_mul_const, hlen]
  calc L₀ * totalConcentration hTilde c / (2 * Real.pi * L₀)
      = (1 / (2 * Real.pi)) * totalConcentration hTilde c * (L₀ * L₀⁻¹) := by
        rw [div_eq_mul_inv (L₀ * totalConcentration hTilde c) (2 * Real.pi * L₀),
          mul_inv_rev]; ring
    _ = (1 / (2 * Real.pi)) * totalConcentration hTilde c := by
        rw [mul_inv_cancel₀ hL₀, mul_one]

/-- Under unit reference stretch $h_0 \equiv 1$, rescaling $h(\sigma) = L_0 \tilde{h}(\sigma)$
scales `dimensionlessCoverage` by $L_0 / (2\pi)$. -/
theorem dimensionlessCoverage_rescaled_const_one (L₀ : ℝ) (hTilde c : ℝ → ℝ) :
    dimensionlessCoverage (fun _ ↦ 1) (fun σ ↦ L₀ * hTilde σ) c =
      (L₀ / (2 * Real.pi)) * totalConcentration hTilde c := by
  rw [dimensionlessCoverage_mul_const, loopLength_const_one]
  ring

/-- Nondimensionalization of the overdamped force-velocity law $\zeta v = -F \iff
\tilde{v} = -\tilde{F}$ under $v = (L_0 / T_0)\tilde{v}$ and
$F = (\beta_\kappa / L_0^3)\tilde{F}$. -/
theorem overdamped_rescaled_iff {ζ βκ L₀ vTilde FTilde : ℝ}
    (hζ : ζ ≠ 0) (hβκ : βκ ≠ 0) (hL₀ : L₀ ≠ 0) :
    ζ * ((L₀ / relaxationTimeScale ζ βκ L₀) * vTilde) = -((βκ / L₀ ^ 3) * FTilde) ↔
      vTilde = -FTilde := by
  unfold relaxationTimeScale
  have hscale : ζ * ((L₀ / (ζ * L₀ ^ 4 / βκ)) * vTilde) = (βκ / L₀ ^ 3) * vTilde := by
    field_simp [hζ, hβκ, hL₀]
  rw [hscale]
  have hfac : βκ / L₀ ^ 3 ≠ 0 := div_ne_zero hβκ (pow_ne_zero 3 hL₀)
  constructor
  · intro h; apply mul_left_cancel₀ hfac; linarith
  · intro h; rw [h]; ring

/-- Nondimensionalization of the Cahn-Hilliard flux relation $J = -M\partial_s \mu \iff
\tilde{J} = -\tilde{M}\partial_{\tilde{s}}\tilde{\mu}$ with $\tilde{M} = \zeta M$. -/
theorem cahnHilliardFlux_rescaled_iff {ζ βκ L₀ M : ℝ} {hTilde μTilde JTilde : ℝ → ℝ} {σ : ℝ}
    (hζ : ζ ≠ 0) (hβκ : βκ ≠ 0) (hL₀ : L₀ ≠ 0) :
    (L₀ / relaxationTimeScale ζ βκ L₀) * JTilde σ =
        -M * arcDeriv (fun s ↦ L₀ * hTilde s) (fun s ↦ (βκ / L₀ ^ 2) * μTilde s) σ ↔
      JTilde σ = -ndMobility ζ M * arcDeriv hTilde μTilde σ := by
  unfold relaxationTimeScale ndMobility
  rw [arcDeriv_scale, arcDeriv_const_mul]
  have hfac : βκ / (ζ * L₀ ^ 3) ≠ 0 := div_ne_zero hβκ (mul_ne_zero hζ (pow_ne_zero 3 hL₀))
  have hL : (L₀ / (ζ * L₀ ^ 4 / βκ)) * JTilde σ = (βκ / (ζ * L₀ ^ 3)) * JTilde σ := by
    field_simp [hζ, hβκ, hL₀]
  have hR : -M * (L₀⁻¹ * (βκ / L₀ ^ 2 * arcDeriv hTilde μTilde σ)) =
      (βκ / (ζ * L₀ ^ 3)) * (-(ζ * M) * arcDeriv hTilde μTilde σ) := by
    field_simp [hζ, hβκ, hL₀]
  rw [hL, hR]
  exact mul_right_inj' hfac

end Papers.arxiv_2602_22977
