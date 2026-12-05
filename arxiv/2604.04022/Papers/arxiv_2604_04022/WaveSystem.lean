module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashkan Javaherian, "A
   Reciprocity-Law-Compliant Photoacoustic Forward-Adjoint Operator", arXiv:2604.04022,
   https://arxiv.org/abs/2604.04022. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04022.SourceAdjoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Reception Operator, First-Order Wave System, and PAT Reciprocity (`arXiv:2604.04022`)

Formalizes the boundary reception operator $\mathcal{R}_{\mathcal{G},r}^D$, the equivalence
between the three-coupled first-order linear acoustic wave system and the second-order scalar
wave equation for both forward and adjoint PAT configurations, a non-trivial traveling-wave
inhabitation witness, and the composite PAT forward–adjoint inner-product identity.

## Main declarations

- `Papers.arxiv_2604_04022.dirichletBoundaryData`: aperture-restricted Dirichlet boundary
  field $y_r^D(\bx_s, t)$ extended by zero off $\partial\nu_r \cap \partial\Omega$.
- `Papers.arxiv_2604_04022.receptionOperator`, `receptionOperatorScaled`,
  `receptionOperatorScaled_eq_div`: unscaled and Jacobian-scaled reception operators and exact
  cancellation of $a_R(\bx_s)$.
- `Papers.arxiv_2604_04022.FirstOrderWaveSystem`: three-coupled first-order linear acoustic
  wave system for particle velocity $\bu$, acoustic density $\rho$, and pressure $p$.
- `Papers.arxiv_2604_04022.firstOrderWaveSystem_travelingWave`: concrete 1D traveling-wave
  solution inhabiting `FirstOrderWaveSystem`.
- `Papers.arxiv_2604_04022.firstOrderWaveSystem_secondOrderWave`: elimination of $(\bu, \rho)$
  yielding the inhomogeneous second-order scalar wave equation.
- `Papers.arxiv_2604_04022.firstOrderWaveSystem_forward_pat`,
  `firstOrderWaveSystem_forward_initial_dt`, `firstOrderWaveSystem_adjoint_pat`: forward mass-source
  and adjoint force-source specializations and initial Cauchy derivative vanishing.
- `Papers.arxiv_2604_04022.compositePAT_inner_product_identity`: full composite PAT
  forward–adjoint inner-product identity coupling acoustic reciprocity with Lemma 1.

## Source correspondence

- `main.tex`, Section 3 (`\label{eq:dirichlet-data}`, lines 201–209, 248–267):
  `dirichletBoundaryData`,
  `receptionOperator`, `receptionOperatorScaled`.
- `main.tex`, Section 3.3 (`\label{eq:inner-product-test}`,
  lines 415–419): `compositePAT_inner_product_identity`.
- `main.tex`, Section 3.4 (`\label{eq:wave-system}`, lines 421–463): `FirstOrderWaveSystem`,
  `firstOrderWaveSystem_secondOrderWave`, `firstOrderWaveSystem_forward_pat`,
  `firstOrderWaveSystem_adjoint_pat`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_04022

/-! ### Dirichlet Boundary Restriction and Reception Operator -/

/-- Dirichlet-type measured boundary data $y_r^D(\bx_s, t)$ associated with receiver $r$,
supported on $\partial\nu_r \cap \partial\Omega$ and extended by zero to $\partial\Omega$:
$$y_r^D(\bx_s, t) = \begin{cases} p(\bx_s, t), & \bx_s \in \partial\nu_r \cap \partial\Omega, \\
0, & \text{otherwise.} \end{cases}$$ -/
def dirichletBoundaryData {d : ℕ} (inAperture : EuclideanSpace ℝ (Fin d) → Prop)
    [DecidablePred inAperture] (p : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x_s : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  if inAperture x_s then p x_s t else 0

/-- Unfolding lemma for `dirichletBoundaryData`. -/
theorem dirichletBoundaryData_def {d : ℕ} (inAperture : EuclideanSpace ℝ (Fin d) → Prop)
    [DecidablePred inAperture] (p : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x_s : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    dirichletBoundaryData inAperture p x_s t = if inAperture x_s then p x_s t else 0 :=
  rfl

/-- Evaluation of `dirichletBoundaryData` inside the receiver aperture. -/
theorem dirichletBoundaryData_of_mem {d : ℕ} {inAperture : EuclideanSpace ℝ (Fin d) → Prop}
    [DecidablePred inAperture] (p : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    {x_s : EuclideanSpace ℝ (Fin d)} (hx : inAperture x_s) (t : ℝ) :
    dirichletBoundaryData inAperture p x_s t = p x_s t := by
  rw [dirichletBoundaryData_def, ite_eq_left_iff]
  intro hnot
  exact False.elim (hnot hx)

/-- Evaluation of `dirichletBoundaryData` outside the receiver aperture. -/
theorem dirichletBoundaryData_of_not_mem {d : ℕ} {inAperture : EuclideanSpace ℝ (Fin d) → Prop}
    [DecidablePred inAperture] (p : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    {x_s : EuclideanSpace ℝ (Fin d)} (hx : ¬inAperture x_s) (t : ℝ) :
    dirichletBoundaryData inAperture p x_s t = 0 := by
  rw [dirichletBoundaryData_def, ite_eq_right_iff]
  intro hmem
  exact False.elim (hx hmem)

/-- Regularized reception operator $\mathcal{R}_{\mathcal{G},r}^D$ mapping the outward normal
derivative $\partial p / \partial \bn_{r,+}$ in free space onto the receiver surface:
$$\mathcal{R}_{\mathcal{G},r}^D[p](\bx_s, t) = \frac{a_R(\bx_s)}{2} \int_{\mathbb{R}^d}
\delta_b(\bx_s - \bx)\,\frac{\partial p}{\partial \bn_{r,+}}(\bx, t)\,d\bx.$$ -/
noncomputable def receptionOperator {d : ℕ} (a_R : EuclideanSpace ℝ (Fin d) → ℝ)
    (b : ℝ) (normalDeriv : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x_s : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  (a_R x_s / 2) * ∫ x : EuclideanSpace ℝ (Fin d), regDiracSpace b x_s x * normalDeriv x t

/-- Jacobian-scaled reception operator $\frac{1}{a_R}\mathcal{R}_{\mathcal{G},r}^D$ removing
the geometric volume-to-surface factor $a_R(\bx_s)$:
$$\frac{1}{a_R(\bx_s)}\mathcal{R}_{\mathcal{G},r}^D[p](\bx_s, t) = \frac{1}{2} \int_{\mathbb{R}^d}
\delta_b(\bx_s - \bx)\,\frac{\partial p}{\partial \bn_{r,+}}(\bx, t)\,d\bx.$$ -/
noncomputable def receptionOperatorScaled {d : ℕ} (b : ℝ)
    (normalDeriv : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x_s : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  (1 / 2) * ∫ x : EuclideanSpace ℝ (Fin d), regDiracSpace b x_s x * normalDeriv x t

/-- Exact cancellation of the geometric Jacobian factor $a_R(\bx_s) \neq 0$ in the scaled
reception operator (Section 3.2, line 303). -/
theorem receptionOperatorScaled_eq_div {d : ℕ} {a_R : EuclideanSpace ℝ (Fin d) → ℝ}
    {x_s : EuclideanSpace ℝ (Fin d)} (ha : a_R x_s ≠ 0)
    (b : ℝ) (normalDeriv : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (t : ℝ) :
    (1 / a_R x_s) * receptionOperator a_R b normalDeriv x_s t =
      receptionOperatorScaled b normalDeriv x_s t := by
  unfold receptionOperator receptionOperatorScaled
  field_simp [ha]

/-! ### Three-Coupled First-Order Linear Wave System (Section 3.4) -/

/-- Three-coupled first-order linear acoustic wave system in terms of particle velocity
$\bu = (u_1, \dots, u_d)$, acoustic density $\rho$, and pressure $p$ (Section 3.4, Eq. 20):
1. $\partial_t u_\zeta(\bx, t) = -\rho_0(\bx)^{-1}\partial_{x_\zeta} p(\bx, t)
   + \mathcal{S}_{f,\zeta}(\bx, t)$,
2. $\partial_t \rho(\bx, t) = -\rho_0(\bx)\sum_{\zeta=1}^d \partial_{x_\zeta} u_\zeta(\bx, t)
   + s_m(\bx, t)$,
3. $p(\bx, t) = c(\bx)^2 \rho(\bx, t)$. -/
structure FirstOrderWaveSystem {d : ℕ}
    (c ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (du_dt du_dx : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (dρ_dt : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (dp_dx : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Sf : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (sm : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop where
  /-- Momentum conservation:
  $\partial_t u_\zeta = -\rho_0^{-1}\partial_{x_\zeta} p + \mathcal{S}_{f,\zeta}$. -/
  momentum_eq : ∀ ζ x t, du_dt ζ x t = -(1 / ρ₀ x) * dp_dx ζ x t + Sf ζ x t
  /-- Mass conservation: $\partial_t \rho = -\rho_0 \nabla \cdot \bu + s_m$. -/
  mass_eq : ∀ x t, dρ_dt x t = -ρ₀ x * ∑ ζ : Fin d, du_dx ζ x t + sm x t
  /-- Linear equation of state: $p = c^2 \rho$. -/
  state_eq : ∀ x t, p x t = c x ^ 2 * ρ x t

/-- Non-trivial 1D traveling-wave solution $p(x, t) = u(x, t) = \rho(x, t) = \sin(x_0 - t)$ with
$c \equiv 1$, $\rho_0 \equiv 1$, and zero sources, witnessing joint consistency of
`FirstOrderWaveSystem`. -/
theorem firstOrderWaveSystem_travelingWave :
    FirstOrderWaveSystem (d := 1)
      (fun _ ↦ 1) (fun _ ↦ 1)
      (fun _ x t ↦ -Real.cos (x 0 - t))
      (fun _ x t ↦ Real.cos (x 0 - t))
      (fun x t ↦ -Real.cos (x 0 - t))
      (fun x t ↦ Real.sin (x 0 - t))
      (fun _ x t ↦ Real.cos (x 0 - t))
      (fun x t ↦ Real.sin (x 0 - t))
      (fun _ _ _ ↦ 0)
      (fun _ _ ↦ 0) where
  momentum_eq _ x t := by simp
  mass_eq x t := by simp
  state_eq x t := by simp

/-- Elimination of $(\bu, \rho)$ from the three-coupled first-order wave system by differentiating
the state, mass, and momentum equations in time and space yields the inhomogeneous second-order
scalar wave equation (Section 3.4, Eq. `\label{eq:wave-system}`):
$$\frac{1}{c(\bx)^2}\,\partial_t^2 p(\bx, t) -
\rho_0(\bx)\sum_{\zeta=1}^d \partial_{x_\zeta}\!\left(
\frac{1}{\rho_0(\bx)}\,\partial_{x_\zeta} p(\bx, t)\right) =
\partial_t s_m(\bx, t) -
\rho_0(\bx)\sum_{\zeta=1}^d \partial_{x_\zeta} \mathcal{S}_{f,\zeta}(\bx, t).$$ -/
theorem firstOrderWaveSystem_secondOrderWave {d : ℕ}
    {c ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {du_dt du_dx d2u_dxdt d2u_dtdx : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {dρ_dt d2ρ_dt2 p dp_dt d2p_dt2 : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {dp_dx divInvRhoDp : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {Sf dSf_dx : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {sm dsm_dt : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hsys : FirstOrderWaveSystem c ρ₀ du_dt du_dx dρ_dt p dp_dx ρ Sf sm)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (hc : c x ≠ 0)
    (hp_t : ∀ t', HasDerivAt (p x) (dp_dt x t') t')
    (hp_tt : HasDerivAt (dp_dt x) (d2p_dt2 x t) t)
    (hρ_t : ∀ t', HasDerivAt (ρ x) (dρ_dt x t') t')
    (hρ_tt : HasDerivAt (dρ_dt x) (d2ρ_dt2 x t) t)
    (hdu_dx_t : ∀ ζ : Fin d, HasDerivAt (du_dx ζ x) (d2u_dxdt ζ x t) t)
    (hsm_t : HasDerivAt (sm x) (dsm_dt x t) t)
    (hmixed : ∀ ζ : Fin d, d2u_dxdt ζ x t = d2u_dtdx ζ x t)
    (hdu_dt_x : ∀ ζ : Fin d,
      HasDerivAt (fun r : ℝ ↦ du_dt ζ (x + r • EuclideanSpace.single ζ 1) t)
        (d2u_dtdx ζ x t) 0)
    (hdiv_x : ∀ ζ : Fin d,
      HasDerivAt (fun r : ℝ ↦
        (1 / ρ₀ (x + r • EuclideanSpace.single ζ 1)) *
          dp_dx ζ (x + r • EuclideanSpace.single ζ 1) t)
        (divInvRhoDp ζ x t) 0)
    (hSf_x : ∀ ζ : Fin d,
      HasDerivAt (fun r : ℝ ↦ Sf ζ (x + r • EuclideanSpace.single ζ 1) t)
        (dSf_dx ζ x t) 0) :
    (1 / c x ^ 2) * d2p_dt2 x t - ρ₀ x * ∑ ζ : Fin d, divInvRhoDp ζ x t =
      dsm_dt x t - ρ₀ x * ∑ ζ : Fin d, dSf_dx ζ x t := by
  have hstate_t_all : ∀ t', dp_dt x t' = c x ^ 2 * dρ_dt x t' := by
    intro t'
    have h1 : HasDerivAt (p x) (c x ^ 2 * dρ_dt x t') t' := by
      have hmul := (hρ_t t').const_mul (c x ^ 2)
      have heq : (fun s ↦ c x ^ 2 * ρ x s) = p x := by
        ext s
        exact (hsys.state_eq x s).symm
      rwa [heq] at hmul
    exact (hp_t t').unique h1
  have hstate_tt : d2p_dt2 x t = c x ^ 2 * d2ρ_dt2 x t := by
    have h1 : HasDerivAt (dp_dt x) (c x ^ 2 * d2ρ_dt2 x t) t := by
      have hmul := hρ_tt.const_mul (c x ^ 2)
      have heq : (fun s ↦ c x ^ 2 * dρ_dt x s) = dp_dt x := by
        ext s
        exact (hstate_t_all s).symm
      rwa [heq] at hmul
    exact hp_tt.unique h1
  have hmass_t : d2ρ_dt2 x t = -ρ₀ x * ∑ ζ : Fin d, d2u_dxdt ζ x t + dsm_dt x t := by
    have hsum_deriv :
        HasDerivAt (fun s ↦ ∑ ζ : Fin d, du_dx ζ x s) (∑ ζ : Fin d, d2u_dxdt ζ x t) t :=
      HasDerivAt.fun_sum fun ζ _ ↦ hdu_dx_t ζ
    have hrhs_deriv :
        HasDerivAt (fun s ↦ -ρ₀ x * ∑ ζ : Fin d, du_dx ζ x s + sm x s)
          (-ρ₀ x * ∑ ζ : Fin d, d2u_dxdt ζ x t + dsm_dt x t) t :=
      (hsum_deriv.const_mul (-ρ₀ x)).add hsm_t
    have heq : (fun s ↦ -ρ₀ x * ∑ ζ : Fin d, du_dx ζ x s + sm x s) = dρ_dt x := by
      ext s
      exact (hsys.mass_eq x s).symm
    rw [heq] at hrhs_deriv
    exact hρ_tt.unique hrhs_deriv
  have hmom_x : ∀ ζ : Fin d, d2u_dtdx ζ x t = -divInvRhoDp ζ x t + dSf_dx ζ x t := by
    intro ζ
    have hrhs_deriv :
        HasDerivAt (fun r : ℝ ↦
          -((1 / ρ₀ (x + r • EuclideanSpace.single ζ 1)) *
            dp_dx ζ (x + r • EuclideanSpace.single ζ 1) t) +
          Sf ζ (x + r • EuclideanSpace.single ζ 1) t)
          (-divInvRhoDp ζ x t + dSf_dx ζ x t) 0 :=
      (hdiv_x ζ).neg.add (hSf_x ζ)
    have heq : (fun r : ℝ ↦
          -((1 / ρ₀ (x + r • EuclideanSpace.single ζ 1)) *
            dp_dx ζ (x + r • EuclideanSpace.single ζ 1) t) +
          Sf ζ (x + r • EuclideanSpace.single ζ 1) t) =
        (fun r : ℝ ↦ du_dt ζ (x + r • EuclideanSpace.single ζ 1) t) := by
      ext r
      simpa [neg_mul] using (hsys.momentum_eq ζ (x + r • EuclideanSpace.single ζ 1) t).symm
    rw [heq] at hrhs_deriv
    exact (hdu_dt_x ζ).unique hrhs_deriv
  have h1 : (1 / c x ^ 2) * d2p_dt2 x t = d2ρ_dt2 x t := by
    rw [hstate_tt]
    field_simp [hc]
  have hsum : ∑ ζ : Fin d, d2u_dxdt ζ x t =
      -(∑ ζ : Fin d, divInvRhoDp ζ x t) + ∑ ζ : Fin d, dSf_dx ζ x t := by
    calc
      ∑ ζ : Fin d, d2u_dxdt ζ x t
        = ∑ ζ : Fin d, (-divInvRhoDp ζ x t + dSf_dx ζ x t) := by
          refine Finset.sum_congr rfl fun ζ _ ↦ ?_
          rw [hmixed ζ, hmom_x ζ]
      _ = -(∑ ζ : Fin d, divInvRhoDp ζ x t) + ∑ ζ : Fin d, dSf_dx ζ x t := by
          rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [h1, hmass_t, hsum]
  ring

/-- Forward PAT specialization of the first-order wave system (Section 3.4.1, Eq. 21):
setting $\boldsymbol{\mathcal{S}}_f = 0$ and $s_m(\bx, t) = c(\bx)^{-2} p_0(\bx) \delta(t)$
recovers the second-order forward wave equation driven by
$\mathcal{Q}[p_0](\bx, t) = c(\bx)^{-2} p_0(\bx) \delta'(t)$. -/
theorem firstOrderWaveSystem_forward_pat {d : ℕ}
    {c ρ₀ p₀ : EuclideanSpace ℝ (Fin d) → ℝ} {δ δ' : ℝ → ℝ}
    {du_dt du_dx d2u_dxdt d2u_dtdx : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {dρ_dt d2ρ_dt2 p dp_dt d2p_dt2 : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {dp_dx divInvRhoDp : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hsys : FirstOrderWaveSystem c ρ₀ du_dt du_dx dρ_dt p dp_dx ρ
      (fun _ _ _ ↦ 0) (fun y s ↦ (1 / c y ^ 2) * p₀ y * δ s))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (hc : c x ≠ 0)
    (hp_t : ∀ t', HasDerivAt (p x) (dp_dt x t') t')
    (hp_tt : HasDerivAt (dp_dt x) (d2p_dt2 x t) t)
    (hρ_t : ∀ t', HasDerivAt (ρ x) (dρ_dt x t') t')
    (hρ_tt : HasDerivAt (dρ_dt x) (d2ρ_dt2 x t) t)
    (hdu_dx_t : ∀ ζ : Fin d, HasDerivAt (du_dx ζ x) (d2u_dxdt ζ x t) t)
    (hδ_t : HasDerivAt δ (δ' t) t)
    (hmixed : ∀ ζ : Fin d, d2u_dxdt ζ x t = d2u_dtdx ζ x t)
    (hdu_dt_x : ∀ ζ : Fin d,
      HasDerivAt (fun r : ℝ ↦ du_dt ζ (x + r • EuclideanSpace.single ζ 1) t)
        (d2u_dtdx ζ x t) 0)
    (hdiv_x : ∀ ζ : Fin d,
      HasDerivAt (fun r : ℝ ↦
        (1 / ρ₀ (x + r • EuclideanSpace.single ζ 1)) *
          dp_dx ζ (x + r • EuclideanSpace.single ζ 1) t)
        (divInvRhoDp ζ x t) 0) :
    (1 / c x ^ 2) * d2p_dt2 x t - ρ₀ x * ∑ ζ : Fin d, divInvRhoDp ζ x t =
      patSourceSmooth c δ' p₀ x t := by
  have hsm_t : HasDerivAt (fun s ↦ (1 / c x ^ 2) * p₀ x * δ s)
      (patSourceSmooth c δ' p₀ x t) t := by
    rw [patSourceSmooth_def]
    exact hδ_t.const_mul ((1 / c x ^ 2) * p₀ x)
  have h := firstOrderWaveSystem_secondOrderWave (dSf_dx := fun _ _ _ ↦ 0)
    (dsm_dt := patSourceSmooth c δ' p₀) hsys x t hc hp_t hp_tt hρ_t hρ_tt hdu_dx_t
    hsm_t hmixed hdu_dt_x hdiv_x (fun _ ↦ hasDerivAt_const 0 0)
  simpa using h

/-- Homogeneous initial pressure time-derivative condition (Eq. `\label{eq:cauchy1}`, line 245):
if $\partial_{x_\zeta} u_\zeta(\bx, 0) = 0$ and $s_m(\bx, 0) = 0$, then
$\partial_t p(\bx, 0) = c(\bx)^2 \partial_t \rho(\bx, 0) = 0$. -/
theorem firstOrderWaveSystem_forward_initial_dt {d : ℕ}
    {c ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {du_dt du_dx : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {dρ_dt dp_dt p : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {dp_dx : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {Sf : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {sm : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hsys : FirstOrderWaveSystem c ρ₀ du_dt du_dx dρ_dt p dp_dx ρ Sf sm)
    (x : EuclideanSpace ℝ (Fin d))
    (hp_t : HasDerivAt (p x) (dp_dt x 0) 0)
    (hρ_t : HasDerivAt (ρ x) (dρ_dt x 0) 0)
    (hu_zero : ∀ ζ : Fin d, du_dx ζ x 0 = 0)
    (hsm_zero : sm x 0 = 0) :
    dp_dt x 0 = 0 := by
  have hstate_t : dp_dt x 0 = c x ^ 2 * dρ_dt x 0 := by
    have hmul := hρ_t.const_mul (c x ^ 2)
    have heq : (fun s ↦ c x ^ 2 * ρ x s) = p x := by
      ext s
      exact (hsys.state_eq x s).symm
    rw [heq] at hmul
    exact hp_t.unique hmul
  rw [hstate_t, hsys.mass_eq x 0]
  simp [hu_zero, hsm_zero]

/-- Adjoint PAT specialization of the first-order wave system (Section 3.4.2, Eq. 22):
setting $s_m = 0$ recovers the second-order adjoint wave equation driven by
$-\rho_0(\bx)\nabla \cdot \boldsymbol{\mathcal{S}}_f(\bx, t)$. -/
theorem firstOrderWaveSystem_adjoint_pat {d : ℕ}
    {c ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {du_dt du_dx d2u_dxdt d2u_dtdx : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {dρ_dt d2ρ_dt2 pStar dpStar_dt d2pStar_dt2 : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {dpStar_dx divInvRhoDpStar : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {ρStar : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {Sf dSf_dx : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hsys : FirstOrderWaveSystem c ρ₀ du_dt du_dx dρ_dt pStar dpStar_dx ρStar Sf (fun _ _ ↦ 0))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (hc : c x ≠ 0)
    (hp_t : ∀ t', HasDerivAt (pStar x) (dpStar_dt x t') t')
    (hp_tt : HasDerivAt (dpStar_dt x) (d2pStar_dt2 x t) t)
    (hρ_t : ∀ t', HasDerivAt (ρStar x) (dρ_dt x t') t')
    (hρ_tt : HasDerivAt (dρ_dt x) (d2ρ_dt2 x t) t)
    (hdu_dx_t : ∀ ζ : Fin d, HasDerivAt (du_dx ζ x) (d2u_dxdt ζ x t) t)
    (hmixed : ∀ ζ : Fin d, d2u_dxdt ζ x t = d2u_dtdx ζ x t)
    (hdu_dt_x : ∀ ζ : Fin d,
      HasDerivAt (fun r : ℝ ↦ du_dt ζ (x + r • EuclideanSpace.single ζ 1) t)
        (d2u_dtdx ζ x t) 0)
    (hdiv_x : ∀ ζ : Fin d,
      HasDerivAt (fun r : ℝ ↦
        (1 / ρ₀ (x + r • EuclideanSpace.single ζ 1)) *
          dpStar_dx ζ (x + r • EuclideanSpace.single ζ 1) t)
        (divInvRhoDpStar ζ x t) 0)
    (hSf_x : ∀ ζ : Fin d,
      HasDerivAt (fun r : ℝ ↦ Sf ζ (x + r • EuclideanSpace.single ζ 1) t)
        (dSf_dx ζ x t) 0) :
    (1 / c x ^ 2) * d2pStar_dt2 x t - ρ₀ x * ∑ ζ : Fin d, divInvRhoDpStar ζ x t =
      -ρ₀ x * ∑ ζ : Fin d, dSf_dx ζ x t := by
  have h := firstOrderWaveSystem_secondOrderWave (dsm_dt := fun _ _ ↦ 0)
    hsys x t hc hp_t hp_tt hρ_t hρ_tt hdu_dx_t (hasDerivAt_const t 0)
    hmixed hdu_dt_x hdiv_x hSf_x
  simpa using h

/-! ### Composite PAT Forward–Adjoint Inner-Product Identity (Eq. 19) -/

/-- Full composite PAT forward–adjoint inner-product identity
(Section 3.3, Eq. `\label{eq:inner-product-test}`):
coupling acoustic forward–adjoint reciprocity between $\frac{1}{a_R}\mathcal{A}^D$ and
$(\frac{1}{a_R}\mathcal{A}^D)^*$ with Lemma 1 (`patSourceAdjointSmooth_inner_eq`) yields
$$\left\langle \tilde{y}^D, \left(\frac{1}{a_R}\mathcal{A}^D \circ \mathcal{Q}\right)[p_0]
\right\rangle = \left\langle \left(\mathcal{Q}^* \circ \left(\frac{1}{a_R}\mathcal{A}^D\right)^*
\right)[\tilde{y}^D], p_0 \right\rangle.$$ -/
theorem compositePAT_inner_product_identity {d : ℕ}
    {Bdry : Type*} [MeasureTheory.MeasureSpace Bdry]
    (c : EuclideanSpace ℝ (Fin d) → ℝ)
    {δ δ' : ℝ → ℝ} {q T : ℝ}
    (hδ_deriv : ∀ t ∈ Set.uIcc (-q) q, HasDerivAt δ (δ' t) t)
    (hδ'_int : IntervalIntegrable δ' MeasureTheory.volume (-q) q)
    (hδ_neg : δ (-q) = 0) (hδ_pos : δ q = 0)
    (acousticFwd : (EuclideanSpace ℝ (Fin d) → ℝ → ℝ) → Bdry → ℝ → ℝ)
    (acousticAdj : (Bdry → ℝ → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (acousticAdj_dt : (Bdry → ℝ → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (hacoustic_adj : ∀ (s : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (y : Bdry → ℝ → ℝ),
      (∫ x_s : Bdry, ∫ t in (0 : ℝ)..T, y x_s t * acousticFwd s x_s t) =
        ∫ x : EuclideanSpace ℝ (Fin d), ∫ t in (-q)..q, acousticAdj y x t * s x t)
    (hadj_deriv : ∀ (y : Bdry → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)),
      ∀ t ∈ Set.uIcc (-q) q, HasDerivAt (acousticAdj y x) (acousticAdj_dt y x t) t)
    (hadj_int : ∀ (y : Bdry → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)),
      IntervalIntegrable (acousticAdj_dt y x) MeasureTheory.volume (-q) q)
    (p₀ : EuclideanSpace ℝ (Fin d) → ℝ) (y : Bdry → ℝ → ℝ) :
    (∫ x_s : Bdry, ∫ t in (0 : ℝ)..T,
      y x_s t * acousticFwd (patSourceSmooth c δ' p₀) x_s t) =
    ∫ x : EuclideanSpace ℝ (Fin d),
      patSourceAdjointSmooth c δ q (acousticAdj_dt y) x * p₀ x := by
  rw [hacoustic_adj (patSourceSmooth c δ' p₀) y]
  exact patSourceAdjointSmooth_inner_eq c hδ_deriv hδ'_int hδ_neg hδ_pos p₀
    (hadj_deriv y) (hadj_int y)

end Papers.arxiv_2604_04022
