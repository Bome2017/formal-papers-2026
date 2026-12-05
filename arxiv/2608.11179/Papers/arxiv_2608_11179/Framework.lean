module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Aydogmus, Mustafa Mullahasanoglu,
   "Arithmetic selection rules in dispersionless Hamiltonian systems", arXiv:2608.11179 (v1),
   https://arxiv.org/abs/2608.11179v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hamiltonian Framework and Liouville Integrability in 1+1 Dimensions

Formalizes Section 2 (`\label{sec:framework}`, equations `\eqref{functionalPB}`–
`\eqref{LiouvilleConditions2}`) of Fatma Aydogmus and Mustafa Mullahasanoglu,
*Arithmetic selection rules in dispersionless Hamiltonian systems* (`arXiv:2608.11179v1`).

## Main declarations

- `Papers.arxiv_2608_11179.dx`: Spatial derivative $\partial_x f$ of a real-valued function.
- `Papers.arxiv_2608_11179.dx2`, `Papers.arxiv_2608_11179.dt`: Spatial and temporal partial
  derivatives of space-time fields $f(x, t)$.
- `Papers.arxiv_2608_11179.eulerLagrangeDeriv`: Euler–Lagrange variational derivative
  $\delta F[q]/\delta q = \partial f/\partial q - \frac{d}{dx}(\partial f/\partial q')$
  (`\eqref{EulerDerivative}`).
- `Papers.arxiv_2608_11179.varDerivPi`, `Papers.arxiv_2608_11179.varDerivPhi`: Variational
  derivatives $\delta F/\delta \pi$ and $\delta F/\delta \phi$ for functionals of $(\pi, \phi')$.
- `Papers.arxiv_2608_11179.functionalPoissonBracket`: Functional Poisson bracket $\{F, G\}$ on
  periodic fields over $[0, L]$ (`\eqref{functionalPB}`).
- `Papers.arxiv_2608_11179.IsHamiltonianEvolution`: Hamilton's canonical evolution equations
  $\dot{\phi} = \delta H/\delta \pi$, $\dot{\pi} = -\delta H/\delta \phi$ (`\eqref{Heom}`).
- `Papers.arxiv_2608_11179.IsLiouvilleIntegrable`: Mutual involution $\{I_n, I_m\} = 0$ and
  conservation $dI_n/dt = 0$ (`\eqref{LiouvilleConditions1}`–`\eqref{LiouvilleConditions2}`).
- `Papers.arxiv_2608_11179.integral_dx_eq_zero_of_periodic`: Vanishing of periodic total
  derivatives under spatial integration.
- `Papers.arxiv_2608_11179.functionalPoissonBracket_eq_zero_of_flux`: Sufficient exact-flux
  criterion for $\{F, G\} = 0$.
- `Papers.arxiv_2608_11179.deriv_chargeFunctional_eq_poissonBracket`: Time evolution identity
  $dI/dt = \{I, H\}$ along Hamilton's flow.

## Source correspondence

- `\eqref{functionalPB}`: `functionalPoissonBracket`
- `\eqref{EulerDerivative}`: `eulerLagrangeDeriv`
- `\eqref{Heom}`: `IsHamiltonianEvolution`
- `\eqref{LiouvilleConditions1}`, `\eqref{LiouvilleConditions2}`: `IsLiouvilleIntegrable`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_11179

open MeasureTheory intervalIntegral

/-! ### 1. Differential Operators and Periodic Boundary Integration -/

/-- Spatial derivative $\partial_x f(x)$ of a function $f : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def dx (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv f x

/-- Spatial partial derivative $\partial_x f(x, t)$ of a space-time field $f$. -/
noncomputable def dx2 (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun y ↦ f y t) x

/-- Temporal partial derivative $\partial_t f(x, t)$ of a space-time field $f$. -/
noncomputable def dt (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ f x s) t

/-- Definitional unfolding of `dx`. -/
theorem dx_def (f : ℝ → ℝ) (x : ℝ) : dx f x = deriv f x := rfl

/-- Definitional unfolding of `dx2`. -/
theorem dx2_def (f : ℝ → ℝ → ℝ) (x t : ℝ) : dx2 f x t = deriv (fun y ↦ f y t) x := rfl

/-- Definitional unfolding of `dt`. -/
theorem dt_def (f : ℝ → ℝ → ℝ) (x t : ℝ) : dt f x t = deriv (fun s ↦ f x s) t := rfl

/-- Spatial derivative of a $C^1$ $L$-periodic function integrates to zero over $[0, L]$. -/
theorem integral_dx_eq_zero_of_periodic {L : ℝ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hper : Function.Periodic g L) :
    ∫ x in (0 : ℝ)..L, dx g x = 0 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) L, DifferentiableAt ℝ g x := fun x _ ↦
    hg.differentiable one_ne_zero x
  have hint : IntervalIntegrable (deriv g) volume 0 L :=
    (hg.continuous_deriv le_rfl).intervalIntegrable 0 L
  simp_rw [dx_def]
  rw [integral_deriv_eq_sub hderiv hint]
  have hL : g L = g 0 := by simpa using hper 0
  linarith

/-- Total spatial derivative $\frac{d}{dx}\Phi(u(x), v(x))$ of a $C^1$ flux $\Phi$ evaluated on
$C^1$ $L$-periodic fields $u, v$ integrates to zero over $[0, L]$. -/
theorem integral_comp_dx_eq_zero_of_periodic {L : ℝ} {Φ : ℝ × ℝ → ℝ} {u v : ℝ → ℝ}
    (hΦ : ContDiff ℝ 1 Φ) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hu_per : Function.Periodic u L) (hv_per : Function.Periodic v L) :
    ∫ x in (0 : ℝ)..L, dx (fun y ↦ Φ (u y, v y)) x = 0 := by
  have hcomp : ContDiff ℝ 1 (fun y ↦ Φ (u y, v y)) := hΦ.comp (hu.prodMk hv)
  have hper : Function.Periodic (fun y ↦ Φ (u y, v y)) L := fun y ↦ by
    dsimp only
    rw [hu_per y, hv_per y]
  exact integral_dx_eq_zero_of_periodic hcomp hper

/-- Chain rule for `dx (fun y ↦ Φ (u y, v y))` in terms of first partial derivatives of `Φ`. -/
theorem dx_comp_pair {Φ : ℝ × ℝ → ℝ} {u v : ℝ → ℝ}
    (hΦ : ContDiff ℝ 1 Φ) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (x : ℝ) :
    dx (fun y ↦ Φ (u y, v y)) x =
      deriv (fun a ↦ Φ (a, v x)) (u x) * dx u x +
        deriv (fun b ↦ Φ (u x, b)) (v x) * dx v x := by
  have hΦd : Differentiable ℝ Φ := hΦ.differentiable one_ne_zero
  have hud : HasDerivAt u (dx u x) x := (hu.differentiable one_ne_zero x).hasDerivAt
  have hvd : HasDerivAt v (dx v x) x := (hv.differentiable one_ne_zero x).hasDerivAt
  have h1 : HasDerivAt (fun a ↦ Φ (a, v x)) (deriv (fun a ↦ Φ (a, v x)) (u x)) (u x) :=
    (hΦd.comp (differentiable_id.prodMk (differentiable_const (v x))) (u x)).hasDerivAt
  have h2 : HasDerivAt (fun b ↦ Φ (u x, b)) (deriv (fun b ↦ Φ (u x, b)) (v x)) (v x) :=
    (hΦd.comp ((differentiable_const (u x)).prodMk differentiable_id) (v x)).hasDerivAt
  have hf : HasFDerivAt Φ (fderiv ℝ Φ (u x, v x)) (u x, v x) := (hΦd (u x, v x)).hasFDerivAt
  have hcomp : HasDerivAt (fun y ↦ Φ (u y, v y))
      ((fderiv ℝ Φ (u x, v x)) (dx u x, dx v x)) x :=
    hf.comp_hasDerivAt x (hud.prodMk hvd)
  have h1' : HasDerivAt (fun a ↦ Φ (a, v x)) ((fderiv ℝ Φ (u x, v x)) (1, 0)) (u x) :=
    hf.comp_hasDerivAt (u x) ((hasDerivAt_id' (u x)).prodMk (hasDerivAt_const _ (v x)))
  have h2' : HasDerivAt (fun b ↦ Φ (u x, b)) ((fderiv ℝ Φ (u x, v x)) (0, 1)) (v x) :=
    hf.comp_hasDerivAt (v x) ((hasDerivAt_const _ (u x)).prodMk (hasDerivAt_id' (v x)))
  rw [dx_def, hcomp.deriv, h1.unique h1', h2.unique h2']
  have hvec : (dx u x, dx v x) = dx u x • ((1 : ℝ), (0 : ℝ)) + dx v x • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-! ### 2. Variational Derivatives and Functional Poisson Bracket -/

/-- Euler–Lagrange functional derivative `\eqref{EulerDerivative}`:
$\delta F[q]/\delta q(x) = \frac{\partial f}{\partial q}(q(x), q'(x)) -
\frac{d}{dx}\left(\frac{\partial f}{\partial q'}(q(x), q'(x))\right)$. -/
noncomputable def eulerLagrangeDeriv (f : ℝ × ℝ → ℝ) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (fun a ↦ f (a, dx q x)) (q x) -
    dx (fun y ↦ deriv (fun b ↦ f (q y, b)) (dx q y)) x

/-- Definitional unfolding of `eulerLagrangeDeriv`. -/
theorem eulerLagrangeDeriv_def (f : ℝ × ℝ → ℝ) (q : ℝ → ℝ) (x : ℝ) :
    eulerLagrangeDeriv f q x =
      deriv (fun a ↦ f (a, dx q x)) (q x) -
        dx (fun y ↦ deriv (fun b ↦ f (q y, b)) (dx q y)) x := rfl

/-- Variational derivative $\delta F/\delta \pi(x) = \partial \mathcal{F}/\partial \pi$
for a functional $F[\phi, \pi] = \int \mathcal{F}(\pi(x), \phi'(x))\,dx$. -/
noncomputable def varDerivPi (F : ℝ × ℝ → ℝ) (φ π : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (fun u ↦ F (u, dx φ x)) (π x)

/-- Variational derivative $\delta F/\delta \phi(x) = -\frac{d}{dx}(\partial \mathcal{F}/
\partial \phi')$ for a functional $F[\phi, \pi] = \int \mathcal{F}(\pi(x), \phi'(x))\,dx$. -/
noncomputable def varDerivPhi (F : ℝ × ℝ → ℝ) (φ π : ℝ → ℝ) (x : ℝ) : ℝ :=
  -dx (fun y ↦ deriv (fun v ↦ F (π y, v)) (dx φ y)) x

/-- Definitional unfolding of `varDerivPi`. -/
theorem varDerivPi_def (F : ℝ × ℝ → ℝ) (φ π : ℝ → ℝ) (x : ℝ) :
    varDerivPi F φ π x = deriv (fun u ↦ F (u, dx φ x)) (π x) := rfl

/-- Definitional unfolding of `varDerivPhi`. -/
theorem varDerivPhi_def (F : ℝ × ℝ → ℝ) (φ π : ℝ → ℝ) (x : ℝ) :
    varDerivPhi F φ π x = -dx (fun y ↦ deriv (fun v ↦ F (π y, v)) (dx φ y)) x := rfl

/-- `varDerivPi` coincides with `eulerLagrangeDeriv` for $u \mapsto F(u, \phi'(x))$ with no
$u'$-dependence. -/
theorem varDerivPi_eq_eulerLagrangeDeriv (F : ℝ × ℝ → ℝ) (φ π : ℝ → ℝ) (x : ℝ) :
    varDerivPi F φ π x = eulerLagrangeDeriv (fun p ↦ F (p.1, dx φ x)) π x := by
  simp [varDerivPi_def, eulerLagrangeDeriv_def, dx_def]

/-- `varDerivPhi` coincides with `eulerLagrangeDeriv` when $F(\pi, \phi') = G(\phi')$ depends
only on $\phi'$. -/
theorem varDerivPhi_eq_eulerLagrangeDeriv_of_snd (G : ℝ → ℝ) (φ π : ℝ → ℝ) (x : ℝ) :
    varDerivPhi (fun p ↦ G p.2) φ π x = eulerLagrangeDeriv (fun p ↦ G p.2) φ x := by
  simp [varDerivPhi_def, eulerLagrangeDeriv_def, dx_def]

/-- Local charge functional $I_F[\phi, \pi] = \int_0^L \mathcal{F}(\pi(x), \phi'(x))\,dx$. -/
noncomputable def chargeFunctional (L : ℝ) (F : ℝ × ℝ → ℝ) (φ π : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, F (π x, dx φ x)

/-- Definitional unfolding of `chargeFunctional`. -/
theorem chargeFunctional_def (L : ℝ) (F : ℝ × ℝ → ℝ) (φ π : ℝ → ℝ) :
    chargeFunctional L F φ π = ∫ x in (0 : ℝ)..L, F (π x, dx φ x) := rfl

/-- Functional Poisson bracket `\eqref{functionalPB}` on $[0, L]$:
$\{F, G\} = \int_0^L \left(\frac{\delta F}{\delta \phi}\frac{\delta G}{\delta \pi} -
\frac{\delta F}{\delta \pi}\frac{\delta G}{\delta \phi}\right) dx$. -/
noncomputable def functionalPoissonBracket (L : ℝ) (F G : ℝ × ℝ → ℝ) (φ π : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L,
    (varDerivPhi F φ π x * varDerivPi G φ π x - varDerivPi F φ π x * varDerivPhi G φ π x)

/-- Definitional unfolding of `functionalPoissonBracket`. -/
theorem functionalPoissonBracket_def (L : ℝ) (F G : ℝ × ℝ → ℝ) (φ π : ℝ → ℝ) :
    functionalPoissonBracket L F G φ π =
      ∫ x in (0 : ℝ)..L,
        (varDerivPhi F φ π x * varDerivPi G φ π x -
          varDerivPi F φ π x * varDerivPhi G φ π x) := rfl

/-- Skew-symmetry of the functional Poisson bracket: $\{F, G\} = -\{G, F\}$. -/
theorem functionalPoissonBracket_skew (L : ℝ) (F G : ℝ × ℝ → ℝ) (φ π : ℝ → ℝ) :
    functionalPoissonBracket L F G φ π = -functionalPoissonBracket L G F φ π := by
  rw [functionalPoissonBracket_def, functionalPoissonBracket_def, ← intervalIntegral.integral_neg]
  congr 1 with x
  ring

/-- Self-commutation of any functional under the Poisson bracket: $\{F, F\} = 0$. -/
theorem functionalPoissonBracket_self (L : ℝ) (F : ℝ × ℝ → ℝ) (φ π : ℝ → ℝ) :
    functionalPoissonBracket L F F φ π = 0 := by
  rw [functionalPoissonBracket_def]
  have h0 : (fun x ↦ varDerivPhi F φ π x * varDerivPi F φ π x -
      varDerivPi F φ π x * varDerivPhi F φ π x) = fun _ ↦ 0 := by
    ext x; ring
  rw [h0, intervalIntegral.integral_zero]

/-- **Exact-flux involution theorem**: if the Poisson bracket integrand for densities $F, G$
equals $\frac{d}{dx}\Phi(u(x), v(x))$ for a $C^1$ flux $\Phi$ on $C^1$ $L$-periodic fields
$u = \pi, v = \phi'$, then $\{F, G\} = 0$. -/
theorem functionalPoissonBracket_eq_zero_of_flux {L : ℝ} {F G Φ : ℝ × ℝ → ℝ} {φ π : ℝ → ℝ}
    (hΦ : ContDiff ℝ 1 Φ) (hπ : ContDiff ℝ 1 π) (hv : ContDiff ℝ 1 (dx φ))
    (hπ_per : Function.Periodic π L) (hv_per : Function.Periodic (dx φ) L)
    (hflux : ∀ x : ℝ,
      varDerivPhi F φ π x * varDerivPi G φ π x - varDerivPi F φ π x * varDerivPhi G φ π x =
        dx (fun y ↦ Φ (π y, dx φ y)) x) :
    functionalPoissonBracket L F G φ π = 0 := by
  rw [functionalPoissonBracket_def]
  simp_rw [hflux]
  exact integral_comp_dx_eq_zero_of_periodic hΦ hπ hv hπ_per hv_per

/-! ### 3. Hamilton's Equations and Liouville Integrability -/

/-- Canonical Hamilton equations `\eqref{Heom}` for Hamiltonian density $\mathcal{H}(\pi, \phi')$:
$\dot{\phi} = \delta H/\delta \pi$ and $\dot{\pi} = -\delta H/\delta \phi$. -/
def IsHamiltonianEvolution (H : ℝ × ℝ → ℝ) (φ π : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    dt φ x t = varDerivPi H (fun y ↦ φ y t) (fun y ↦ π y t) x ∧
    dt π x t = -varDerivPhi H (fun y ↦ φ y t) (fun y ↦ π y t) x

/-- Definitional unfolding of `IsHamiltonianEvolution`. -/
theorem isHamiltonianEvolution_iff (H : ℝ × ℝ → ℝ) (φ π : ℝ → ℝ → ℝ) :
    IsHamiltonianEvolution H φ π ↔
      ∀ x t : ℝ,
        dt φ x t = varDerivPi H (fun y ↦ φ y t) (fun y ↦ π y t) x ∧
        dt π x t = -varDerivPhi H (fun y ↦ φ y t) (fun y ↦ π y t) x := Iff.rfl

/-- Hydrodynamic evolution system for $u(x,t) = \pi(x,t)$ and $v(x,t) = \partial_x \phi(x,t)$
induced by Hamiltonian density $\mathcal{H}(u, v)$:
$u_t = \partial_x(\mathcal{H}_v(u, v))$ and $v_t = \partial_x(\mathcal{H}_u(u, v))$. -/
def IsHydrodynamicSystem (H : ℝ × ℝ → ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    dt u x t = dx (fun y ↦ deriv (fun b ↦ H (u y t, b)) (v y t)) x ∧
    dt v x t = dx (fun y ↦ deriv (fun a ↦ H (a, v y t)) (u y t)) x

/-- Definitional unfolding of `IsHydrodynamicSystem`. -/
theorem isHydrodynamicSystem_iff (H : ℝ × ℝ → ℝ) (u v : ℝ → ℝ → ℝ) :
    IsHydrodynamicSystem H u v ↔
      ∀ x t : ℝ,
        dt u x t = dx (fun y ↦ deriv (fun b ↦ H (u y t, b)) (v y t)) x ∧
        dt v x t = dx (fun y ↦ deriv (fun a ↦ H (a, v y t)) (u y t)) x := Iff.rfl

/-- Mixed partial symmetry $\partial_t (\partial_x \phi) = \partial_x (\partial_t \phi)$ for a
$C^2$ space-time field $\phi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
theorem dt_dx2_eq_dx_dt {φ : ℝ → ℝ → ℝ} (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (x t : ℝ) :
    dt (dx2 φ) x t = dx (fun y ↦ dt φ y t) x := by
  let g : ℝ × ℝ → ℝ := Function.uncurry φ
  have hg : ContDiff ℝ 2 g := hφ
  have h1 : ∀ y s, dx2 φ y s = fderiv ℝ g (y, s) (1, 0) := by
    intro y s
    have hfg := (hg.differentiable two_ne_zero (y, s)).hasFDerivAt
    have hd : HasDerivAt (g ∘ fun z ↦ (z, s)) (fderiv ℝ g (y, s) (1, 0)) y :=
      hfg.comp_hasDerivAt y ((hasDerivAt_id' y).prodMk (hasDerivAt_const y s))
    rw [dx2_def]
    exact hd.deriv
  have h2 : ∀ y s, dt φ y s = fderiv ℝ g (y, s) (0, 1) := by
    intro y s
    have hfg := (hg.differentiable two_ne_zero (y, s)).hasFDerivAt
    have hd : HasDerivAt (g ∘ fun r ↦ (y, r)) (fderiv ℝ g (y, s) (0, 1)) s :=
      hfg.comp_hasDerivAt s ((hasDerivAt_const s y).prodMk (hasDerivAt_id' s))
    rw [dt_def]
    exact hd.deriv
  have hfd1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (m := 1) (by decide)
  have hd_t : HasDerivAt (fun s ↦ fderiv ℝ g (x, s) (1, 0))
      (fderiv ℝ (fderiv ℝ g) (x, t) (0, 1) (1, 0)) t := by
    have hff := (hfd1.differentiable one_ne_zero (x, t)).hasFDerivAt
    have hcomp := hff.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))
    simpa using hcomp.clm_apply (hasDerivAt_const t ((1 : ℝ), (0 : ℝ)))
  have hd_x : HasDerivAt (fun y ↦ fderiv ℝ g (y, t) (0, 1))
      (fderiv ℝ (fderiv ℝ g) (x, t) (1, 0) (0, 1)) x := by
    have hff := (hfd1.differentiable one_ne_zero (x, t)).hasFDerivAt
    have hcomp := hff.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x t))
    simpa using hcomp.clm_apply (hasDerivAt_const x ((0 : ℝ), (1 : ℝ)))
  rw [dt_def, dx_def]
  simp_rw [h1, h2]
  rw [hd_t.deriv, hd_x.deriv]
  exact (hg.contDiffAt.isSymmSndFDerivAt minSmoothness_of_isRCLikeNormedField.le).eq (0, 1) (1, 0)

/-- Any $C^2$ canonical solution $(\phi, \pi)$ of Hamilton's equations `\eqref{Heom}` yields
the hydrodynamic system $u_t = (\mathcal{H}_v)_x$, $v_t = (\mathcal{H}_u)_x$ for $u = \pi$ and
$v = \partial_x \phi$. -/
theorem isHydrodynamicSystem_of_isHamiltonianEvolution {H : ℝ × ℝ → ℝ} {φ π : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (heom : IsHamiltonianEvolution H φ π) :
    IsHydrodynamicSystem H π (dx2 φ) := by
  intro x t
  refine ⟨?_, ?_⟩
  · have hpi := (heom x t).2
    rw [varDerivPhi_def, neg_neg] at hpi
    exact hpi
  · rw [dt_dx2_eq_dx_dt hφ x t]
    congr 1 with y
    exact (heom y t).1

/-- **Liouville integrability condition** (`\eqref{LiouvilleConditions1}` and
`\eqref{LiouvilleConditions2}`): a family of charge densities $(I_n)_{n \in \mathbb{N}}$ is
Liouville integrable on $L$-periodic fields if every charge is conserved along the evolution
and any two charges are mutually in involution $\{I_n, I_m\} = 0$. -/
def IsLiouvilleIntegrable (L : ℝ) (I : ℕ → ℝ × ℝ → ℝ) (φ π : ℝ → ℝ → ℝ) : Prop :=
  (∀ n : ℕ, ∀ t : ℝ,
    deriv (fun s ↦ chargeFunctional L (I n) (fun y ↦ φ y s) (fun y ↦ π y s)) t = 0) ∧
  (∀ n m : ℕ, ∀ t : ℝ,
    functionalPoissonBracket L (I n) (I m) (fun y ↦ φ y t) (fun y ↦ π y t) = 0)

/-- Definitional unfolding of `IsLiouvilleIntegrable`. -/
theorem isLiouvilleIntegrable_iff (L : ℝ) (I : ℕ → ℝ × ℝ → ℝ) (φ π : ℝ → ℝ → ℝ) :
    IsLiouvilleIntegrable L I φ π ↔
      (∀ n : ℕ, ∀ t : ℝ,
        deriv (fun s ↦ chargeFunctional L (I n) (fun y ↦ φ y s) (fun y ↦ π y s)) t = 0) ∧
      (∀ n m : ℕ, ∀ t : ℝ,
        functionalPoissonBracket L (I n) (I m) (fun y ↦ φ y t) (fun y ↦ π y t) = 0) := Iff.rfl

private lemma contDiff_dx2_uncurry {φ : ℝ → ℝ → ℝ} (hφ : ContDiff ℝ 2 (Function.uncurry φ)) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ dx2 φ p.1 p.2) := by
  have h1 : (fun p : ℝ × ℝ ↦ dx2 φ p.1 p.2) =
      fun p ↦ fderiv ℝ (Function.uncurry φ) p (1, 0) := by
    ext ⟨x, t⟩
    have hfg := (hφ.differentiable two_ne_zero (x, t)).hasFDerivAt
    have hd : HasDerivAt (Function.uncurry φ ∘ fun z ↦ (z, t))
        (fderiv ℝ (Function.uncurry φ) (x, t) (1, 0)) x :=
      hfg.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x t))
    rw [dx2_def]
    exact hd.deriv
  rw [h1]
  exact (hφ.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const

private lemma contDiff_dt_uncurry {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ dt f p.1 p.2) := by
  have h1 : (fun p : ℝ × ℝ ↦ dt f p.1 p.2) =
      fun p ↦ fderiv ℝ (Function.uncurry f) p (0, 1) := by
    ext ⟨x, t⟩
    have hfg := (hf.differentiable two_ne_zero (x, t)).hasFDerivAt
    have hd : HasDerivAt (Function.uncurry f ∘ fun s ↦ (x, s))
        (fderiv ℝ (Function.uncurry f) (x, t) (0, 1)) t :=
      hfg.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))
    rw [dt_def]
    exact hd.deriv
  rw [h1]
  exact (hf.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const

/-- Differentiation of a spatial charge functional
$t \mapsto \int_0^L \mathcal{I}(u(x,t), v(x,t))\,dx$
under the integral sign when $\mathcal{I}$ is $C^1$ and $\phi, \pi$ are $C^2$ space-time fields. -/
theorem hasDerivAt_chargeFunctional {L : ℝ} {I : ℝ × ℝ → ℝ} {φ π : ℝ → ℝ → ℝ}
    (hI : ContDiff ℝ 1 I) (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hπ : ContDiff ℝ 2 (Function.uncurry π)) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ chargeFunctional L I (fun x ↦ φ x t) (fun x ↦ π x t))
      (∫ x in (0 : ℝ)..L,
        (deriv (fun u ↦ I (u, dx2 φ x t₀)) (π x t₀) * dt π x t₀ +
         deriv (fun v ↦ I (π x t₀, v)) (dx2 φ x t₀) * dt (dx2 φ) x t₀)) t₀ := by
  have hdx2_cd := contDiff_dx2_uncurry hφ
  have hdtπ_cd := contDiff_dt_uncurry hπ
  let gdx2 : ℝ × ℝ → ℝ := fun p ↦ dx2 φ p.1 p.2
  have hdtv_cont : Continuous (fun p : ℝ × ℝ ↦ dt (dx2 φ) p.1 p.2) := by
    have h1 : (fun p : ℝ × ℝ ↦ dt (dx2 φ) p.1 p.2) = fun p ↦ fderiv ℝ gdx2 p (0, 1) := by
      ext ⟨x, t⟩
      have hfg := (hdx2_cd.differentiable one_ne_zero (x, t)).hasFDerivAt
      have hd : HasDerivAt (fun s ↦ gdx2 (x, s)) (fderiv ℝ gdx2 (x, t) (0, 1)) t :=
        hfg.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))
      rw [dt_def]
      exact hd.deriv
    rw [h1]
    exact (hdx2_cd.fderiv_right (m := 0) (by decide)).continuous.clm_apply continuous_const
  let F : ℝ → ℝ → ℝ := fun t x ↦ I (π x t, dx2 φ x t)
  let F' : ℝ → ℝ → ℝ := fun t x ↦
    deriv (fun u ↦ I (u, dx2 φ x t)) (π x t) * dt π x t +
    deriv (fun v ↦ I (π x t, v)) (dx2 φ x t) * dt (dx2 φ) x t
  have hF_cd : ContDiff ℝ 1 (Function.uncurry F) := by
    have h1 : Function.uncurry F =
        fun p : ℝ × ℝ ↦ I (Function.uncurry π (p.2, p.1), dx2 φ p.2 p.1) := by
      ext ⟨t, x⟩; rfl
    rw [h1]
    exact hI.comp (((hπ.of_le one_le_two).comp (contDiff_snd.prodMk contDiff_fst)).prodMk
      (hdx2_cd.comp (contDiff_snd.prodMk contDiff_fst)))
  have hF'_cont : Continuous (Function.uncurry F') := by
    have hdI : Continuous (fderiv ℝ I) := (hI.fderiv_right (m := 0) (by decide)).continuous
    have hpair : Continuous (fun p : ℝ × ℝ ↦ (π p.2 p.1, dx2 φ p.2 p.1)) :=
      (hπ.continuous.comp (continuous_snd.prodMk continuous_fst)).prodMk
        (hdx2_cd.continuous.comp (continuous_snd.prodMk continuous_fst))
    have heq : Function.uncurry F' = fun p : ℝ × ℝ ↦
        fderiv ℝ I (π p.2 p.1, dx2 φ p.2 p.1) (1, 0) * dt π p.2 p.1 +
        fderiv ℝ I (π p.2 p.1, dx2 φ p.2 p.1) (0, 1) * dt (dx2 φ) p.2 p.1 := by
      ext ⟨t, x⟩
      have hf := (hI.differentiable one_ne_zero (π x t, dx2 φ x t)).hasFDerivAt
      have hd1 : HasDerivAt (fun u ↦ I (u, dx2 φ x t))
          (fderiv ℝ I (π x t, dx2 φ x t) (1, 0)) (π x t) :=
        hf.comp_hasDerivAt (π x t)
          ((hasDerivAt_id' (π x t)).prodMk (hasDerivAt_const _ (dx2 φ x t)))
      have hd2 : HasDerivAt (fun v ↦ I (π x t, v))
          (fderiv ℝ I (π x t, dx2 φ x t) (0, 1)) (dx2 φ x t) :=
        hf.comp_hasDerivAt (dx2 φ x t)
          ((hasDerivAt_const _ (π x t)).prodMk (hasDerivAt_id' (dx2 φ x t)))
      change deriv (fun u ↦ I (u, dx2 φ x t)) (π x t) * dt π x t +
        deriv (fun v ↦ I (π x t, v)) (dx2 φ x t) * dt (dx2 φ) x t = _
      rw [hd1.deriv, hd2.deriv]
    rw [heq]
    exact (((hdI.comp hpair).clm_apply continuous_const).mul
        (hdtπ_cd.continuous.comp (continuous_snd.prodMk continuous_fst))).add
      (((hdI.comp hpair).clm_apply continuous_const).mul
        (hdtv_cont.comp (continuous_snd.prodMk continuous_fst)))
  have hderiv_pt : ∀ t x, HasDerivAt (fun s ↦ F s x) (F' t x) t := by
    intro t x
    have hf := (hI.differentiable one_ne_zero (π x t, dx2 φ x t)).hasFDerivAt
    have hfgπ := (hπ.differentiable two_ne_zero (x, t)).hasFDerivAt
    have hdπ0 : HasDerivAt (fun s ↦ Function.uncurry π (x, s))
        (fderiv ℝ (Function.uncurry π) (x, t) (0, 1)) t :=
      hfgπ.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))
    have hdπ : HasDerivAt (fun s ↦ π x s) (dt π x t) t := by
      have hdt_eq : dt π x t = fderiv ℝ (Function.uncurry π) (x, t) (0, 1) := by
        rw [dt_def]
        exact hdπ0.deriv
      rw [hdt_eq]
      exact hdπ0
    have hfgv := (hdx2_cd.differentiable one_ne_zero (x, t)).hasFDerivAt
    have hdv0 : HasDerivAt (fun s ↦ gdx2 (x, s)) (fderiv ℝ gdx2 (x, t) (0, 1)) t :=
      hfgv.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))
    have hdv : HasDerivAt (fun s ↦ dx2 φ x s) (dt (dx2 φ) x t) t := by
      have hdt_eq : dt (dx2 φ) x t = fderiv ℝ gdx2 (x, t) (0, 1) := by
        rw [dt_def]
        exact hdv0.deriv
      rw [hdt_eq]
      exact hdv0
    have h1 : HasDerivAt (fun u ↦ I (u, dx2 φ x t))
        (deriv (fun u ↦ I (u, dx2 φ x t)) (π x t)) (π x t) :=
      ((hI.differentiable one_ne_zero).comp
        (differentiable_id.prodMk (differentiable_const (dx2 φ x t))) (π x t)).hasDerivAt
    have h1' : HasDerivAt (fun u ↦ I (u, dx2 φ x t))
        (fderiv ℝ I (π x t, dx2 φ x t) (1, 0)) (π x t) :=
      hf.comp_hasDerivAt (π x t)
        ((hasDerivAt_id' (π x t)).prodMk (hasDerivAt_const _ (dx2 φ x t)))
    have h2 : HasDerivAt (fun v ↦ I (π x t, v))
        (deriv (fun v ↦ I (π x t, v)) (dx2 φ x t)) (dx2 φ x t) :=
      ((hI.differentiable one_ne_zero).comp
        ((differentiable_const (π x t)).prodMk differentiable_id) (dx2 φ x t)).hasDerivAt
    have h2' : HasDerivAt (fun v ↦ I (π x t, v))
        (fderiv ℝ I (π x t, dx2 φ x t) (0, 1)) (dx2 φ x t) :=
      hf.comp_hasDerivAt (dx2 φ x t)
        ((hasDerivAt_const _ (π x t)).prodMk (hasDerivAt_id' (dx2 φ x t)))
    have hcomp : HasDerivAt (fun s ↦ F s x)
        (fderiv ℝ I (π x t, dx2 φ x t) (dt π x t, dt (dx2 φ) x t)) t :=
      hf.comp_hasDerivAt t (hdπ.prodMk hdv)
    have hvec : (dt π x t, dt (dx2 φ) x t) =
        dt π x t • ((1 : ℝ), (0 : ℝ)) + dt (dx2 φ) x t • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← h1.unique h1', ← h2.unique h2', mul_comm (dt π x t), mul_comm (dt (dx2 φ) x t)] at hcomp
    exact hcomp
  have hK : IsCompact (Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.uIcc (0 : ℝ) L) :=
    isCompact_Icc.prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF'_cont.continuousOn
  have hdom : HasDerivAt (fun t ↦ ∫ x in Set.uIoc (0 : ℝ) L, F t x)
      (∫ x in Set.uIoc (0 : ℝ) L, F' t₀ x) t₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (x₀ := t₀) (μ := volume.restrict (Set.uIoc (0 : ℝ) L))
      (bound := fun _ ↦ max C 0)
      (Metric.ball_mem_nhds t₀ zero_lt_one)
      (Filter.Eventually.of_forall fun t ↦
        (hF_cd.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hF_cd.continuous.comp (continuous_const.prodMk continuous_id)).integrableOn_uIoc)
      (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioc) fun x hx t ht ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
        have hx' : x ∈ Set.uIcc (0 : ℝ) L := Set.uIoc_subset_uIcc hx
        have hmem : (t, x) ∈ Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.uIcc (0 : ℝ) L :=
          ⟨⟨by linarith, by linarith⟩, hx'⟩
        exact (hC (t, x) hmem).trans (le_max_left C 0))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (Filter.Eventually.of_forall fun x t _ ↦ hderiv_pt t x)).2
  by_cases hL : 0 ≤ L
  · have hrew1 : (fun t ↦ chargeFunctional L I (fun x ↦ φ x t) (fun x ↦ π x t)) =
        fun t ↦ ∫ x in Set.uIoc (0 : ℝ) L, F t x := by
      ext t
      rw [chargeFunctional_def, integral_of_le hL, Set.uIoc_of_le hL]
      rfl
    have hrew2 : (∫ x in (0 : ℝ)..L, F' t₀ x) = ∫ x in Set.uIoc (0 : ℝ) L, F' t₀ x := by
      rw [integral_of_le hL, Set.uIoc_of_le hL]
    rw [hrew1, hrew2]
    exact hdom
  · push Not at hL
    have hrew1 : (fun t ↦ chargeFunctional L I (fun x ↦ φ x t) (fun x ↦ π x t)) =
        fun t ↦ -(∫ x in Set.uIoc (0 : ℝ) L, F t x) := by
      ext t
      rw [chargeFunctional_def, integral_of_ge hL.le, Set.uIoc_of_ge hL.le]
      rfl
    have hrew2 : (∫ x in (0 : ℝ)..L, F' t₀ x) = -(∫ x in Set.uIoc (0 : ℝ) L, F' t₀ x) := by
      rw [integral_of_ge hL.le, Set.uIoc_of_ge hL.le]
    rw [hrew1, hrew2]
    exact hdom.neg

/-- **Time evolution identity** $dI/dt = \{I, H\}$ along Hamilton's equations `\eqref{Heom}` for
$L$-periodic fields: if $\{I, H\} = 0$ at time $t_0$, then $\frac{d}{dt} I[\phi, \pi](t_0) = 0$. -/
theorem deriv_chargeFunctional_eq_poissonBracket {L : ℝ} {I H : ℝ × ℝ → ℝ} {φ π : ℝ → ℝ → ℝ}
    (hI : ContDiff ℝ 2 I) (hH : ContDiff ℝ 2 H)
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (hπ : ContDiff ℝ 2 (Function.uncurry π))
    (hφ_per : ∀ t : ℝ, Function.Periodic (fun x ↦ φ x t) L)
    (hπ_per : ∀ t : ℝ, Function.Periodic (fun x ↦ π x t) L)
    (heom : IsHamiltonianEvolution H φ π) (t₀ : ℝ) :
    deriv (fun t ↦ chargeFunctional L I (fun x ↦ φ x t) (fun x ↦ π x t)) t₀ =
      functionalPoissonBracket L I H (fun x ↦ φ x t₀) (fun x ↦ π x t₀) := by
  rw [(hasDerivAt_chargeFunctional (hI.of_le one_le_two) hφ hπ t₀).deriv]
  have hhydro := isHydrodynamicSystem_of_isHamiltonianEvolution hφ heom
  let u : ℝ → ℝ := fun x ↦ π x t₀
  let v : ℝ → ℝ := fun x ↦ dx2 φ x t₀
  have hu_cd : ContDiff ℝ 1 u :=
    (hπ.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const)
  have hv_cd : ContDiff ℝ 1 v :=
    (contDiff_dx2_uncurry hφ).comp (contDiff_id.prodMk contDiff_const)
  have hv_per : Function.Periodic v L := by
    intro x
    change dx2 φ (x + L) t₀ = dx2 φ x t₀
    rw [dx2_def, dx2_def]
    have hshift : (fun y ↦ φ y t₀) = fun y ↦ φ (y + L) t₀ := funext fun y ↦ (hφ_per t₀ y).symm
    conv_rhs => rw [hshift]
    have hd : HasDerivAt (fun y ↦ φ (y + L) t₀) (deriv (fun y ↦ φ y t₀) (x + L)) x := by
      have hd0 : HasDerivAt (fun y ↦ φ y t₀) (deriv (fun y ↦ φ y t₀) (x + L)) (x + L) :=
        ((hφ.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const) |>.differentiable
          one_ne_zero (x + L)).hasDerivAt
      exact (hd0.comp x ((hasDerivAt_id' x).add_const L)).congr_deriv (mul_one _)
    exact hd.deriv.symm
  let Iu : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ I p (1, 0)
  let Iv : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ I p (0, 1)
  let Hu : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ H p (1, 0)
  have hIu_cd : ContDiff ℝ 1 Iu := (hI.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const
  have hIv_cd : ContDiff ℝ 1 Iv := (hI.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const
  have hHu_cd : ContDiff ℝ 1 Hu := (hH.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const
  let Φ : ℝ × ℝ → ℝ := fun p ↦ Iv p * Hu p
  have hΦ_cd : ContDiff ℝ 1 Φ := hIv_cd.mul hHu_cd
  have hIbyp : ∫ x in (0 : ℝ)..L, dx (fun y ↦ Φ (u y, v y)) x = 0 :=
    integral_comp_dx_eq_zero_of_periodic hΦ_cd hu_cd hv_cd (hπ_per t₀) hv_per
  have hIu_eq : ∀ y, deriv (fun a ↦ I (a, v y)) (u y) = Iu (u y, v y) := by
    intro y
    have hf := (hI.differentiable two_ne_zero (u y, v y)).hasFDerivAt
    have hd : HasDerivAt (fun a ↦ I (a, v y)) (Iu (u y, v y)) (u y) :=
      hf.comp_hasDerivAt (u y)
        ((hasDerivAt_id' (u y)).prodMk (hasDerivAt_const _ (v y)))
    exact hd.deriv
  have hIv_eq : ∀ y, deriv (fun b ↦ I (u y, b)) (v y) = Iv (u y, v y) := by
    intro y
    have hf := (hI.differentiable two_ne_zero (u y, v y)).hasFDerivAt
    have hd : HasDerivAt (fun b ↦ I (u y, b)) (Iv (u y, v y)) (v y) :=
      hf.comp_hasDerivAt (v y)
        ((hasDerivAt_const _ (u y)).prodMk (hasDerivAt_id' (v y)))
    exact hd.deriv
  have hHu_eq : ∀ y, deriv (fun a ↦ H (a, v y)) (u y) = Hu (u y, v y) := by
    intro y
    have hf := (hH.differentiable two_ne_zero (u y, v y)).hasFDerivAt
    have hd : HasDerivAt (fun a ↦ H (a, v y)) (Hu (u y, v y)) (u y) :=
      hf.comp_hasDerivAt (u y)
        ((hasDerivAt_id' (u y)).prodMk (hasDerivAt_const _ (v y)))
    exact hd.deriv
  rw [functionalPoissonBracket_def, ← sub_eq_zero, ← intervalIntegral.integral_sub]
  · have hsub_eq : ∫ x in (0 : ℝ)..L,
        ((deriv (fun a ↦ I (a, dx2 φ x t₀)) (π x t₀) * dt π x t₀ +
          deriv (fun b ↦ I (π x t₀, b)) (dx2 φ x t₀) * dt (dx2 φ) x t₀) -
         (varDerivPhi I (fun y ↦ φ y t₀) (fun y ↦ π y t₀) x *
          varDerivPi H (fun y ↦ φ y t₀) (fun y ↦ π y t₀) x -
          varDerivPi I (fun y ↦ φ y t₀) (fun y ↦ π y t₀) x *
          varDerivPhi H (fun y ↦ φ y t₀) (fun y ↦ π y t₀) x)) =
        ∫ x in (0 : ℝ)..L, dx (fun y ↦ Φ (u y, v y)) x := by
      congr 1 with x
      have h2 := (hhydro x t₀).2
      have hprod : dx (fun y ↦ Φ (u y, v y)) x =
          dx (fun y ↦ Iv (u y, v y)) x * Hu (u x, v x) +
          Iv (u x, v x) * dx (fun y ↦ Hu (u y, v y)) x := by
        have hd1 : HasDerivAt (fun y ↦ Iv (u y, v y))
            (dx (fun y ↦ Iv (u y, v y)) x) x :=
          ((hIv_cd.comp (hu_cd.prodMk hv_cd)).differentiable one_ne_zero x).hasDerivAt
        have hd2 : HasDerivAt (fun y ↦ Hu (u y, v y))
            (dx (fun y ↦ Hu (u y, v y)) x) x :=
          ((hHu_cd.comp (hu_cd.prodMk hv_cd)).differentiable one_ne_zero x).hasDerivAt
        rw [dx_def]
        exact (hd1.mul hd2).deriv
      have hvarPhiH : varDerivPhi H (fun y ↦ φ y t₀) (fun y ↦ π y t₀) x = -dt π x t₀ := by
        have := (heom x t₀).2
        linarith
      have hvarPiH : varDerivPi H (fun y ↦ φ y t₀) (fun y ↦ π y t₀) x = Hu (u x, v x) := by
        rw [varDerivPi_def]
        exact hHu_eq x
      have hdtv : dt (dx2 φ) x t₀ = dx (fun y ↦ Hu (u y, v y)) x := by
        rw [h2]
        congr 1 with y
        exact hHu_eq y
      have hvarPhiI : varDerivPhi I (fun y ↦ φ y t₀) (fun y ↦ π y t₀) x =
          -dx (fun y ↦ Iv (u y, v y)) x := by
        rw [varDerivPhi_def]
        congr 2 with y
        exact hIv_eq y
      have hvarPiI : varDerivPi I (fun y ↦ φ y t₀) (fun y ↦ π y t₀) x = Iu (u x, v x) := by
        rw [varDerivPi_def]
        exact hIu_eq x
      have hIu_x : deriv (fun a ↦ I (a, dx2 φ x t₀)) (π x t₀) = Iu (u x, v x) := hIu_eq x
      have hIv_x : deriv (fun b ↦ I (π x t₀, b)) (dx2 φ x t₀) = Iv (u x, v x) := hIv_eq x
      rw [hvarPhiH, hvarPiH, hdtv, hvarPhiI, hvarPiI, hIu_x, hIv_x, hprod]
      ring
    rw [hsub_eq, hIbyp]
  · have hcI1 : Continuous (fun x ↦ deriv (fun a ↦ I (a, dx2 φ x t₀)) (π x t₀)) := by
      have heq : (fun x ↦ deriv (fun a ↦ I (a, dx2 φ x t₀)) (π x t₀)) = fun x ↦ Iu (u x, v x) :=
        funext hIu_eq
      rw [heq]
      exact hIu_cd.continuous.comp (hu_cd.continuous.prodMk hv_cd.continuous)
    have hcI2 : Continuous (fun x ↦ deriv (fun b ↦ I (π x t₀, b)) (dx2 φ x t₀)) := by
      have heq : (fun x ↦ deriv (fun b ↦ I (π x t₀, b)) (dx2 φ x t₀)) = fun x ↦ Iv (u x, v x) :=
        funext hIv_eq
      rw [heq]
      exact hIv_cd.continuous.comp (hu_cd.continuous.prodMk hv_cd.continuous)
    have hcdtπ : Continuous (fun x ↦ dt π x t₀) :=
      (contDiff_dt_uncurry hπ).continuous.comp (continuous_id.prodMk continuous_const)
    have hcdtv : Continuous (fun x ↦ dt (dx2 φ) x t₀) := by
      have heq : (fun x ↦ dt (dx2 φ) x t₀) = fun x ↦ dx (fun y ↦ Hu (u y, v y)) x := by
        ext x
        rw [(hhydro x t₀).2]
        congr 1 with y
        exact hHu_eq y
      rw [heq]
      exact (hHu_cd.comp (hu_cd.prodMk hv_cd)).continuous_deriv le_rfl
    exact ((hcI1.mul hcdtπ).add (hcI2.mul hcdtv)).intervalIntegrable 0 L
  · have hc1 : Continuous (varDerivPhi I (fun y ↦ φ y t₀) (fun y ↦ π y t₀)) := by
      have heq : varDerivPhi I (fun y ↦ φ y t₀) (fun y ↦ π y t₀) =
          fun x ↦ -dx (fun y ↦ Iv (u y, v y)) x := by
        ext x
        rw [varDerivPhi_def]
        congr 2 with y
        exact hIv_eq y
      rw [heq]
      exact ((hIv_cd.comp (hu_cd.prodMk hv_cd)).continuous_deriv le_rfl).neg
    have hc2 : Continuous (varDerivPi H (fun y ↦ φ y t₀) (fun y ↦ π y t₀)) := by
      have heq : varDerivPi H (fun y ↦ φ y t₀) (fun y ↦ π y t₀) = fun x ↦ Hu (u x, v x) :=
        funext fun x ↦ by rw [varDerivPi_def]; exact hHu_eq x
      rw [heq]
      exact hHu_cd.continuous.comp (hu_cd.continuous.prodMk hv_cd.continuous)
    have hc3 : Continuous (varDerivPi I (fun y ↦ φ y t₀) (fun y ↦ π y t₀)) := by
      have heq : varDerivPi I (fun y ↦ φ y t₀) (fun y ↦ π y t₀) = fun x ↦ Iu (u x, v x) :=
        funext fun x ↦ by rw [varDerivPi_def]; exact hIu_eq x
      rw [heq]
      exact hIu_cd.continuous.comp (hu_cd.continuous.prodMk hv_cd.continuous)
    have hc4 : Continuous (varDerivPhi H (fun y ↦ φ y t₀) (fun y ↦ π y t₀)) := by
      have heq : varDerivPhi H (fun y ↦ φ y t₀) (fun y ↦ π y t₀) = fun x ↦ -dt π x t₀ := by
        ext x
        have := (heom x t₀).2
        linarith
      rw [heq]
      exact ((contDiff_dt_uncurry hπ).continuous.comp (continuous_id.prodMk continuous_const)).neg
    exact ((hc1.mul hc2).sub (hc3.mul hc4)).intervalIntegrable 0 L

/-- **Conservation from involution**: if $\{I, H\} = 0$ on periodic fields, then
$dI[\phi, \pi]/dt = 0$ along Hamilton's flow (`\eqref{LiouvilleConditions1}`). -/
theorem deriv_chargeFunctional_eq_zero_of_involution {L : ℝ} {I H : ℝ × ℝ → ℝ} {φ π : ℝ → ℝ → ℝ}
    (hI : ContDiff ℝ 2 I) (hH : ContDiff ℝ 2 H)
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (hπ : ContDiff ℝ 2 (Function.uncurry π))
    (hφ_per : ∀ t : ℝ, Function.Periodic (fun x ↦ φ x t) L)
    (hπ_per : ∀ t : ℝ, Function.Periodic (fun x ↦ π x t) L)
    (heom : IsHamiltonianEvolution H φ π)
    (hinv : ∀ t : ℝ, functionalPoissonBracket L I H (fun x ↦ φ x t) (fun x ↦ π x t) = 0)
    (t₀ : ℝ) :
    deriv (fun t ↦ chargeFunctional L I (fun x ↦ φ x t) (fun x ↦ π x t)) t₀ = 0 := by
  rw [deriv_chargeFunctional_eq_poissonBracket hI hH hφ hπ hφ_per hπ_per heom t₀, hinv t₀]

end Papers.arxiv_2608_11179
