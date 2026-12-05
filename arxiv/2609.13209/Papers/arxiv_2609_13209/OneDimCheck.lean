module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Garofalo, "Calculations for a
   general maximum principle: 1993 notes on the normalized parabolic $p$-Laplacian",
   arXiv:2609.13209, https://arxiv.org/abs/2609.13209. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13209.Operators

/-!
# One-Dimensional Maximum Principle Check

This module formalizes Part I of Garofalo's 1993 handwritten notes (`garofalo-1993-notes-scan.pdf`,
PDF p. 5, reading p. 1, *"Let's check the 1-d case"*), verifying the $P$-functional cancellation
for the one-dimensional quasilinear parabolic equation $\Lambda(u_x^2) u_{xx} = f(u) +
\Phi'(u_x^2) u_t$ with $P = \psi(u_x^2) - 2F(u)$, $\psi' = \Lambda$, and $F' = f$.

## Main declarations

* `Papers.arxiv_2609_13209.auxiliaryFunctional1D`: the one-dimensional $P$-functional
  $P(t, x) = \psi(u_x(t, x)^2) - 2F(u(t, x))$.
* `Papers.arxiv_2609_13209.deriv_auxiliaryFunctional1D_space`: the spatial derivative
  $P_x = 2\Lambda(u_x^2) u_x u_{xx} - 2f(u) u_x$.
* `Papers.arxiv_2609_13209.deriv_auxiliaryFunctional1D_space_mul`: the identity
  $P_x u_x = 2\Lambda(u_x^2) u_{xx} u_x^2 - 2f(u) u_x^2$.
* `Papers.arxiv_2609_13209.structureFn_mul_secondDeriv_eq_of_deriv_auxiliaryFunctional1D_eq_zero`:
  deduction $\Lambda(u_x^2) u_{xx} = f(u)$ at a spatial critical point $P_x = 0$ with $u_x \ne 0$.
* `Papers.arxiv_2609_13209.timeDeriv_eq_zero_of_oneDimPDE`: deduction $\Phi'(u_x^2) u_t = 0$ and
  $u_t = 0$ from the 1D PDE at a spatial critical point $P_x = 0$ with $u_x \ne 0$ and
  $\Phi'(u_x^2) \ne 0$.
* `Papers.arxiv_2609_13209.timeDeriv_eq_zero_of_oneDimPLaplacian`: specialization to the
  one-dimensional parabolic $p$-Laplacian.

## Source correspondence

* `garofalo-1993-notes-scan.pdf`, PDF p. 5 (reading order p. 1,
  *"Let's check the 1-d case"*): `auxiliaryFunctional1D`,
  `deriv_auxiliaryFunctional1D_space`, `deriv_auxiliaryFunctional1D_space_mul`,
  `structureFn_mul_secondDeriv_eq_of_deriv_auxiliaryFunctional1D_eq_zero`,
  `timeDeriv_eq_zero_of_oneDimPDE`, `timeDeriv_eq_zero_of_oneDimPLaplacian`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_13209

/-- The one-dimensional **auxiliary $P$-functional**
$P(t, x) = \psi(u_x(t, x)^2) - 2F(u(t, x))$ from Part I of Garofalo's 1993 notes. -/
@[expose] def auxiliaryFunctional1D (ψ F : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ψ (deriv (u t) x ^ 2) - 2 * F (u t x)

/-- Definitional unfolding of `auxiliaryFunctional1D`. -/
theorem auxiliaryFunctional1D_def (ψ F : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    auxiliaryFunctional1D ψ F u t x = ψ (deriv (u t) x ^ 2) - 2 * F (u t x) :=
  rfl

/-- Spatial derivative $P_x = 2\Lambda(u_x^2) u_x u_{xx} - 2f(u) u_x$ when $\psi' = \Lambda$
and $F' = f$. -/
theorem deriv_auxiliaryFunctional1D_space {Φ f ψ F : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hu : DifferentiableAt ℝ (u t) x)
    (hux : DifferentiableAt ℝ (deriv (u t)) x)
    (hψ : HasDerivAt ψ (structureFn Φ (deriv (u t) x ^ 2)) (deriv (u t) x ^ 2))
    (hF : HasDerivAt F (f (u t x)) (u t x)) :
    deriv (auxiliaryFunctional1D ψ F u t) x =
      2 * structureFn Φ (deriv (u t) x ^ 2) * deriv (u t) x * deriv (deriv (u t)) x -
        2 * f (u t x) * deriv (u t) x := by
  have hsq : HasDerivAt (fun y ↦ deriv (u t) y ^ 2)
      (2 * deriv (u t) x * deriv (deriv (u t)) x) x := by
    simpa [pow_one] using hux.hasDerivAt.fun_pow 2
  have h1 : HasDerivAt (fun y ↦ ψ (deriv (u t) y ^ 2))
      (structureFn Φ (deriv (u t) x ^ 2) * (2 * deriv (u t) x * deriv (deriv (u t)) x)) x :=
    HasDerivAt.comp x hψ hsq
  have h2 : HasDerivAt (fun y ↦ 2 * F (u t y)) (2 * (f (u t x) * deriv (u t) x)) x :=
    (HasDerivAt.comp x hF hu.hasDerivAt).const_mul 2
  have hsub : HasDerivAt (auxiliaryFunctional1D ψ F u t)
      (structureFn Φ (deriv (u t) x ^ 2) * (2 * deriv (u t) x * deriv (deriv (u t)) x) -
        2 * (f (u t x) * deriv (u t) x)) x :=
    h1.sub h2
  rw [hsub.deriv]
  ring

/-- Multiplying $P_x$ by $u_x$ gives $P_x u_x = 2\Lambda(u_x^2) u_{xx} u_x^2 - 2f(u) u_x^2$. -/
theorem deriv_auxiliaryFunctional1D_space_mul {Φ f ψ F : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hu : DifferentiableAt ℝ (u t) x)
    (hux : DifferentiableAt ℝ (deriv (u t)) x)
    (hψ : HasDerivAt ψ (structureFn Φ (deriv (u t) x ^ 2)) (deriv (u t) x ^ 2))
    (hF : HasDerivAt F (f (u t x)) (u t x)) :
    deriv (auxiliaryFunctional1D ψ F u t) x * deriv (u t) x =
      2 * structureFn Φ (deriv (u t) x ^ 2) * deriv (deriv (u t)) x * deriv (u t) x ^ 2 -
        2 * f (u t x) * deriv (u t) x ^ 2 := by
  rw [deriv_auxiliaryFunctional1D_space hu hux hψ hF]
  ring

/-- At any spatial critical point $P_x(t, x) = 0$ with $u_x(t, x) \ne 0$, the elliptic balance
$\Lambda(u_x^2) u_{xx} = f(u)$ holds. -/
theorem structureFn_mul_secondDeriv_eq_of_deriv_auxiliaryFunctional1D_eq_zero
    {Φ f ψ F : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hu : DifferentiableAt ℝ (u t) x)
    (hux : DifferentiableAt ℝ (deriv (u t)) x)
    (hψ : HasDerivAt ψ (structureFn Φ (deriv (u t) x ^ 2)) (deriv (u t) x ^ 2))
    (hF : HasDerivAt F (f (u t x)) (u t x))
    (hPx : deriv (auxiliaryFunctional1D ψ F u t) x = 0)
    (hux_ne : deriv (u t) x ≠ 0) :
    structureFn Φ (deriv (u t) x ^ 2) * deriv (deriv (u t)) x = f (u t x) := by
  have hmul := deriv_auxiliaryFunctional1D_space_mul hu hux hψ hF
  rw [hPx, zero_mul] at hmul
  have hfac : 2 * deriv (u t) x ^ 2 *
      (structureFn Φ (deriv (u t) x ^ 2) * deriv (deriv (u t)) x - f (u t x)) = 0 := by
    linarith
  have h2ux : 2 * deriv (u t) x ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hux_ne)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left h2ux)

/-- If $u$ satisfies the one-dimensional quasilinear parabolic equation
$\Lambda(u_x^2) u_{xx} = f(u) + \Phi'(u_x^2) u_t$, then at any spatial critical point
$P_x(t, x) = 0$ with $u_x(t, x) \ne 0$ and $\Phi'(u_x^2) \ne 0$, we have $\Phi'(u_x^2) u_t = 0$
and $u_t = 0$. -/
theorem timeDeriv_eq_zero_of_oneDimPDE
    {Φ f ψ F : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hu : DifferentiableAt ℝ (u t) x)
    (hux : DifferentiableAt ℝ (deriv (u t)) x)
    (hψ : HasDerivAt ψ (structureFn Φ (deriv (u t) x ^ 2)) (deriv (u t) x ^ 2))
    (hF : HasDerivAt F (f (u t x)) (u t x))
    (hpde : structureFn Φ (deriv (u t) x ^ 2) * deriv (deriv (u t)) x =
      f (u t x) + deriv Φ (deriv (u t) x ^ 2) * deriv (fun τ ↦ u τ x) t)
    (hPx : deriv (auxiliaryFunctional1D ψ F u t) x = 0)
    (hux_ne : deriv (u t) x ≠ 0)
    (hΦ'_ne : deriv Φ (deriv (u t) x ^ 2) ≠ 0) :
    deriv Φ (deriv (u t) x ^ 2) * deriv (fun τ ↦ u τ x) t = 0 ∧
      deriv (fun τ ↦ u τ x) t = 0 := by
  have hell :=
    structureFn_mul_secondDeriv_eq_of_deriv_auxiliaryFunctional1D_eq_zero hu hux hψ hF hPx hux_ne
  have h1 : deriv Φ (deriv (u t) x ^ 2) * deriv (fun τ ↦ u τ x) t = 0 := by linarith
  exact ⟨h1, (mul_eq_zero.mp h1).resolve_left hΦ'_ne⟩

/-- Specialization of the one-dimensional maximum principle check to the parabolic $p$-Laplacian
potential $\Phi_p(s) = \frac{2}{p} s^{p/2}$ ($p \ne 0$, $u_x(t, x) \ne 0$). -/
theorem timeDeriv_eq_zero_of_oneDimPLaplacian
    {p : ℝ} (hp : p ≠ 0) {f ψ F : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hu : DifferentiableAt ℝ (u t) x)
    (hux : DifferentiableAt ℝ (deriv (u t)) x)
    (hψ : HasDerivAt ψ (structureFn (pLaplacianPotential p) (deriv (u t) x ^ 2))
      (deriv (u t) x ^ 2))
    (hF : HasDerivAt F (f (u t x)) (u t x))
    (hpde : structureFn (pLaplacianPotential p) (deriv (u t) x ^ 2) * deriv (deriv (u t)) x =
      f (u t x) + deriv (pLaplacianPotential p) (deriv (u t) x ^ 2) * deriv (fun τ ↦ u τ x) t)
    (hPx : deriv (auxiliaryFunctional1D ψ F u t) x = 0)
    (hux_ne : deriv (u t) x ≠ 0) :
    deriv (fun τ ↦ u τ x) t = 0 := by
  have hs : 0 < deriv (u t) x ^ 2 := sq_pos_of_ne_zero hux_ne
  have hΦ'_ne : deriv (pLaplacianPotential p) (deriv (u t) x ^ 2) ≠ 0 := by
    rw [deriv_pLaplacianPotential hp hs]
    exact (Real.rpow_pos_of_pos hs _).ne'
  exact (timeDeriv_eq_zero_of_oneDimPDE hu hux hψ hF hpde hPx hux_ne hΦ'_ne).2

end Papers.arxiv_2609_13209
