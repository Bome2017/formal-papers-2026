module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Sun, "Gaussian Normalized Coordinates
   and Risk-Neutral CDF Deformations", arXiv:2609.14212 (v1), https://arxiv.org/abs/2609.14212.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14212.GaussianDeformation
public import Papers.arxiv_2609_14212.BreedenLitzenberger
public import Papers.arxiv_2609_14212.Bachelier
public import Papers.arxiv_2609_14212.Black
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Surface Extension, Dupire Local Volatility, and the Black–Bachelier Dictionary

This module formalizes the implied-volatility surface and Dupire local-variance formulas from
Jian Sun, *Gaussian Normalized Coordinates and Risk-Neutral CDF Deformations* (`arXiv:2609.14212v1`,
Sections 6–7).

In the Bachelier surface convention, let $q(y, t) = 1 / s(y, t)$ be reciprocal normal implied scale
so that strike and normalized coordinate are related by $K = F + y / q(y, t)$ and call price is
$C(K, t) = q(y, t)^{-1} c(y)$. Applying the 2D Inverse Function Theorem to $(y, t) \mapsto
(F + y / q(y, t), t)$ yields the fixed-strike maturity evolutions
$$\partial_t y = \frac{y\,q_t}{q - y\,q_y}, \qquad
  \partial_t C = -\frac{\phi(y)\,q_t}{q\,(q - y\,q_y)},$$
so calendar monotonicity $\partial_t C \ge 0$ is equivalent to $q_t \le 0$, and the Bachelier Dupire
local variance $a_{\mathrm{loc}}^2 = 2\,\partial_t C / \partial_{KK} C$ satisfies
$$a_{\mathrm{loc}}^2 = 2\,\frac{q_t}{\mathcal{L}q}\,\frac{(q - y\,q_y)^2}{q^4},
  \qquad \mathcal{L}q = q_{yy} + y\,q_y - q.$$

In the Black surface convention, for total Black implied volatility $v(k, t) > 0$, Black vega
with respect to total standard deviation is $\partial_w \tilde{c}(k, w) = \phi(a)$, giving
$c_t = \phi(a)\,v_t$ (so calendar monotonicity $c_t \ge 0$ is equivalent to $v_t \ge 0$) and the
log-strike identity $c_{kk} - c_k = \phi(a)\,(v_{kk} + v\,a_k b_k)$. Thus the Black Dupire local
variance $\sigma_{\mathrm{loc}}^2 = 2\,c_t / (c_{kk} - c_k)$ equals
$$\sigma_{\mathrm{loc}}^2 = \frac{2\,v_t}{v_{kk} + v\,a_k b_k}
  = \frac{2\,v_t}{b_k\,m_b} = \frac{2\,v_t}{a_k\,m_a}.$$
Finally, Section 7 unites the Bachelier and Black coordinates, CDF deformations, density
deformations, second-order factors, and butterfly conditions in a single dictionary, illustrated on
an explicit non-Gaussian skewed surface.

## Main declarations

- `bachelierSurfaceMap`, `bachelierSurfaceEquiv`, `bachelierSurfaceLocalInv`,
  `bachelierCoordSurface`, `bachelierCallSurface`, `bachelier_surface_implicit`: 2D Inverse
  Function Theorem construction of the Bachelier coordinate surface $y(K, t)$ and call price
  surface $C(K, t)$, proving $\partial_t y = y\,q_t / (q - y\,q_y)$,
  $\partial_t C = -\phi(y)\,q_t / (q\,(q - y\,q_y))$, and the fixed-maturity second strike
  derivative $\partial_{KK} C$.
- `bachelier_local_variance`, `bachelier_calendar_monotonicity`: Proposition 6.1 (Bachelier
  local-variance formula) and Corollary 6.2 (Bachelier calendar monotonicity).
- `blackCallOfVol`, `hasDerivAt_blackCallOfVol`, `blackCallSurface`,
  `hasDerivAt_blackCallSurface_time`, `deriv_blackCallSurface_time`,
  `deriv_deriv_blackCallPrice_sub`: Black vega identity $\partial_w \tilde{c}(k, w) = \phi(a)$,
  surface time derivative $c_t = \phi(a)\,v_t$, and log-strike convexity identity
  $c_{kk} - c_k = \phi(a)\,(v_{kk} + v\,a_k b_k)$.
- `black_local_variance`, `black_calendar_monotonicity`: Proposition 6.3 (Black local-variance
  formula) and Corollary 6.4 (Black calendar monotonicity).
- `black_bachelier_dictionary`, `skewed_surface_witness`: Section 7 Black–Bachelier deformation
  dictionary uniting all six correspondences and an explicit non-Gaussian skewed surface witness.

## Source correspondence

`Gaussian_Normalized_Coordinates.tex`:
- Section 6.1 (`\label{prop:bachelier-local}`, `\label{eq:bachelier-local}`, Corollary 6.2):
  `bachelierSurfaceMap`, `bachelierSurfaceLocalInv`, `bachelierCoordSurface`,
  `bachelierCallSurface`, `bachelier_surface_implicit`, `bachelier_local_variance`,
  `bachelier_calendar_monotonicity`.
- Section 6.2 (`\label{prop:black-local}`, `\label{eq:black-local}`, Corollary 6.4):
  `blackCallOfVol`, `hasDerivAt_blackCallOfVol`, `blackCallSurface`,
  `hasDerivAt_blackCallSurface_time`, `deriv_blackCallSurface_time`,
  `deriv_deriv_blackCallPrice_sub`, `black_local_variance`, `black_calendar_monotonicity`.
- Section 7 (`\label{sec:dictionary}`): `black_bachelier_dictionary`, `skewed_surface_witness`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2609_14212

/-! ### Bachelier surface extension and Dupire local variance -/

/-- Two-dimensional Bachelier surface coordinate map $(y, t) \mapsto (F + y / q(y, t), t)$. -/
def bachelierSurfaceMap (F : ℝ) (q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (F + p.1 / q p, p.2)

/-- Defining formula for `bachelierSurfaceMap`. -/
theorem bachelierSurfaceMap_def (F : ℝ) (q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    bachelierSurfaceMap F q p = (F + p.1 / q p, p.2) :=
  rfl

/-- Explicit Jacobian linear equivalence $D\Psi(y_0, t_0) : \mathbb{R} \times \mathbb{R}
\simeq_L \mathbb{R} \times \mathbb{R}$ for `bachelierSurfaceMap` when $q_0 \ne 0$ and
$q_0 - y_0 q_y \ne 0$. -/
def bachelierSurfaceEquiv {y₀ q₀ q_y q_t : ℝ} (hq₀ : q₀ ≠ 0) (horient : q₀ - y₀ * q_y ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun p := ((q₀ - y₀ * q_y) / q₀ ^ 2 * p.1 - (y₀ * q_t) / q₀ ^ 2 * p.2, p.2)
  invFun r := (q₀ ^ 2 / (q₀ - y₀ * q_y) * r.1 + (y₀ * q_t) / (q₀ - y₀ * q_y) * r.2, r.2)
  map_add' p₁ p₂ := by ext <;> simp ; ring
  map_smul' c p := by ext <;> simp ; ring
  left_inv p := by
    ext <;> dsimp ; field_simp [hq₀, horient] ; ring
  right_inv r := by
    ext <;> dsimp ; field_simp [hq₀, horient] ; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Strict Fréchet differentiability of `bachelierSurfaceMap F q` at `(y₀, t₀)` when `q` is $C^2$ at
`(y₀, t₀)` with `q(y₀, t₀) ≠ 0` and `q(y₀, t₀) - y₀ * q_y(y₀, t₀) ≠ 0`. -/
theorem bachelierSurfaceMap_hasStrictFDerivAt {F : ℝ} {q : ℝ × ℝ → ℝ} {y₀ t₀ : ℝ}
    (hq : ContDiffAt ℝ 2 q (y₀, t₀)) (hq₀ : q (y₀, t₀) ≠ 0)
    (horient : q (y₀, t₀) - y₀ * deriv (fun u ↦ q (u, t₀)) y₀ ≠ 0) :
    let q_t := deriv (fun τ ↦ q (y₀, τ)) t₀
    HasStrictFDerivAt (bachelierSurfaceMap F q)
      ((bachelierSurfaceEquiv (y₀ := y₀) (q_t := q_t) hq₀ horient : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) :
        (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
      (y₀, t₀) := by
  intro q_t
  let q₀ := q (y₀, t₀)
  let q_y := deriv (fun u ↦ q (u, t₀)) y₀
  set L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := bachelierSurfaceEquiv (y₀ := y₀) (q_t := q_t) hq₀ horient
  have hΨ_c2 : ContDiffAt ℝ 2 (bachelierSurfaceMap F q) (y₀, t₀) := by
    rw [funext (bachelierSurfaceMap_def F q)]
    exact (contDiffAt_const.add (contDiffAt_fst.div hq hq₀)).prodMk contDiffAt_snd
  have hq_diff : DifferentiableAt ℝ q (y₀, t₀) := hq.differentiableAt (by decide)
  have hq_fd : HasFDerivAt q (fderiv ℝ q (y₀, t₀)) (y₀, t₀) := hq_diff.hasFDerivAt
  have hqy_eq : fderiv ℝ q (y₀, t₀) (1, 0) = q_y := by
    have hline : HasDerivAt (fun u : ℝ ↦ (u, t₀)) (1, 0) y₀ :=
      (hasDerivAt_id y₀).prodMk (hasDerivAt_const y₀ t₀)
    have hcomp : HasDerivAt (fun u ↦ q (u, t₀)) (fderiv ℝ q (y₀, t₀) (1, 0)) y₀ :=
      hq_fd.comp_hasDerivAt y₀ hline
    exact hcomp.deriv.symm
  have hqt_eq : fderiv ℝ q (y₀, t₀) (0, 1) = q_t := by
    have hline : HasDerivAt (fun τ : ℝ ↦ (y₀, τ)) (0, 1) t₀ :=
      (hasDerivAt_const t₀ y₀).prodMk (hasDerivAt_id t₀)
    have hcomp : HasDerivAt (fun τ ↦ q (y₀, τ)) (fderiv ℝ q (y₀, t₀) (0, 1)) t₀ :=
      hq_fd.comp_hasDerivAt t₀ hline
    exact hcomp.deriv.symm
  have hq_eval : ∀ p : ℝ × ℝ, fderiv ℝ q (y₀, t₀) p = q_y * p.1 + q_t * p.2 := by
    intro p
    have hp_decomp : p = p.1 • (1, 0) + p.2 • (0, 1) := by
      ext <;> simp
    conv_lhs => rw [hp_decomp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hqy_eq, hqt_eq]
    ring
  have hfst_fd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) (y₀, t₀) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hsnd_fd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) (y₀, t₀) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hinv_fd := (hasFDerivAt_inv hq₀).comp (y₀, t₀) hq_fd
  have hmul_fd := hfst_fd.fun_mul hinv_fd
  have hadd_fd := hmul_fd.const_add F
  have hprod_fd := hadd_fd.prodMk hsnd_fd
  have hΨ_fun : bachelierSurfaceMap F q = fun p ↦ (F + p.1 * (q p)⁻¹, p.2) := by
    ext p <;> simp [bachelierSurfaceMap, div_eq_mul_inv]
  have hΨ_fd : HasFDerivAt (bachelierSurfaceMap F q) (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (y₀, t₀) := by
    rw [hΨ_fun]
    refine hprod_fd.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun p ↦ Prod.ext ?_ rfl
    simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      Function.comp_apply, smul_eq_mul]
    dsimp [L, bachelierSurfaceEquiv]
    rw [hq_eval p]
    field_simp [hq₀]
    ring
  exact hΨ_c2.hasStrictFDerivAt hΨ_fd (by decide)

/-- Local inverse `(K, t) ↦ (y(K, t), t)` of `bachelierSurfaceMap F q` around `(y₀, t₀)` via the
2D Inverse Function Theorem. -/
def bachelierSurfaceLocalInv {F : ℝ} {q : ℝ × ℝ → ℝ} {y₀ t₀ : ℝ}
    (hq : ContDiffAt ℝ 2 q (y₀, t₀)) (hq₀ : q (y₀, t₀) ≠ 0)
    (horient : q (y₀, t₀) - y₀ * deriv (fun u ↦ q (u, t₀)) y₀ ≠ 0) :
    ℝ × ℝ → ℝ × ℝ :=
  let q_t := deriv (fun τ ↦ q (y₀, τ)) t₀
  let L := bachelierSurfaceEquiv (y₀ := y₀) (q_t := q_t) hq₀ horient
  (bachelierSurfaceMap_hasStrictFDerivAt (F := F) hq hq₀ horient).localInverse
    (bachelierSurfaceMap F q) L (y₀, t₀)

/-- Defining formula for `bachelierSurfaceLocalInv`. -/
theorem bachelierSurfaceLocalInv_def {F : ℝ} {q : ℝ × ℝ → ℝ} {y₀ t₀ : ℝ}
    (hq : ContDiffAt ℝ 2 q (y₀, t₀)) (hq₀ : q (y₀, t₀) ≠ 0)
    (horient : q (y₀, t₀) - y₀ * deriv (fun u ↦ q (u, t₀)) y₀ ≠ 0) :
    bachelierSurfaceLocalInv (F := F) hq hq₀ horient =
      (bachelierSurfaceMap_hasStrictFDerivAt (F := F) hq hq₀ horient).localInverse
        (bachelierSurfaceMap F q)
        (bachelierSurfaceEquiv (y₀ := y₀) (q_t := deriv (fun τ ↦ q (y₀, τ)) t₀) hq₀ horient)
        (y₀, t₀) :=
  rfl

/-- Local Bachelier normalized coordinate surface `y(K, t)` near `(y₀, t₀)`. -/
def bachelierCoordSurface {F : ℝ} {q : ℝ × ℝ → ℝ} {y₀ t₀ : ℝ}
    (hq : ContDiffAt ℝ 2 q (y₀, t₀)) (hq₀ : q (y₀, t₀) ≠ 0)
    (horient : q (y₀, t₀) - y₀ * deriv (fun u ↦ q (u, t₀)) y₀ ≠ 0)
    (K t : ℝ) : ℝ :=
  (bachelierSurfaceLocalInv (F := F) hq hq₀ horient (K, t)).1

/-- Defining formula for `bachelierCoordSurface`. -/
theorem bachelierCoordSurface_def {F : ℝ} {q : ℝ × ℝ → ℝ} {y₀ t₀ : ℝ}
    (hq : ContDiffAt ℝ 2 q (y₀, t₀)) (hq₀ : q (y₀, t₀) ≠ 0)
    (horient : q (y₀, t₀) - y₀ * deriv (fun u ↦ q (u, t₀)) y₀ ≠ 0)
    (K t : ℝ) :
    bachelierCoordSurface (F := F) hq hq₀ horient K t =
      (bachelierSurfaceLocalInv (F := F) hq hq₀ horient (K, t)).1 :=
  rfl

/-- Local Bachelier undiscounted call price surface `C(K, t) = c(y(K, t)) / q(y(K, t), t)`
near `(y₀, t₀)`. -/
def bachelierCallSurface {F : ℝ} {q : ℝ × ℝ → ℝ} {y₀ t₀ : ℝ}
    (hq : ContDiffAt ℝ 2 q (y₀, t₀)) (hq₀ : q (y₀, t₀) ≠ 0)
    (horient : q (y₀, t₀) - y₀ * deriv (fun u ↦ q (u, t₀)) y₀ ≠ 0)
    (K t : ℝ) : ℝ :=
  bachelierCallKernel (bachelierCoordSurface (F := F) hq hq₀ horient K t) /
    q (bachelierCoordSurface (F := F) hq hq₀ horient K t, t)

/-- Defining formula for `bachelierCallSurface`. -/
theorem bachelierCallSurface_def {F : ℝ} {q : ℝ × ℝ → ℝ} {y₀ t₀ : ℝ}
    (hq : ContDiffAt ℝ 2 q (y₀, t₀)) (hq₀ : q (y₀, t₀) ≠ 0)
    (horient : q (y₀, t₀) - y₀ * deriv (fun u ↦ q (u, t₀)) y₀ ≠ 0)
    (K t : ℝ) :
    bachelierCallSurface (F := F) hq hq₀ horient K t =
      bachelierCallKernel (bachelierCoordSurface (F := F) hq hq₀ horient K t) /
        q (bachelierCoordSurface (F := F) hq hq₀ horient K t, t) :=
  rfl

/-- Two-dimensional Implicit Function Theorem construction for a $C^2$ Bachelier reciprocal-scale
surface $q(y, t)$ near $(y_0, t_0)$ with $q_0 > 0$ and $q_0 - y_0 q_y > 0$: constructs the local
inverse coordinate map $y_{\mathrm{surf}}(K, t)$ solving $F + y_{\mathrm{surf}}(K, t) /
q(y_{\mathrm{surf}}(K, t), t) = K$ and proves the fixed-strike time derivatives
$$\partial_t y_{\mathrm{surf}}(K_0, t_0) = \frac{y_0\,q_t}{q_0 - y_0\,q_y}, \qquad
  \partial_t C_{\mathrm{surf}}(K_0, t_0) = -\frac{\phi(y_0)\,q_t}{q_0\,(q_0 - y_0\,q_y)},$$
as well as the fixed-maturity second strike derivative
$\partial_{KK} C_{\mathrm{surf}}(K_0, t_0)$. -/
theorem bachelier_surface_implicit {F : ℝ} {q : ℝ × ℝ → ℝ} {y₀ t₀ : ℝ}
    (hq : ContDiffAt ℝ 2 q (y₀, t₀)) (hq_pos : 0 < q (y₀, t₀))
    (horient : 0 < q (y₀, t₀) - y₀ * deriv (fun u ↦ q (u, t₀)) y₀) :
    let q₀ := q (y₀, t₀)
    let q_y := deriv (fun u ↦ q (u, t₀)) y₀
    let q_t := deriv (fun τ ↦ q (y₀, τ)) t₀
    let K₀ := F + y₀ / q₀
    let y_surf := bachelierCoordSurface (F := F) hq hq_pos.ne' horient.ne'
    let C_surf := bachelierCallSurface (F := F) hq hq_pos.ne' horient.ne'
    y_surf K₀ t₀ = y₀ ∧
      HasDerivAt (fun t ↦ y_surf K₀ t) (y₀ * q_t / (q₀ - y₀ * q_y)) t₀ ∧
      HasDerivAt (fun t ↦ C_surf K₀ t) (-stdNormPDF y₀ * q_t / (q₀ * (q₀ - y₀ * q_y))) t₀ ∧
      deriv (deriv (fun K ↦ C_surf K t₀)) K₀ =
        -stdNormPDF y₀ * q₀ ^ 3 / (q₀ - y₀ * q_y) ^ 3 *
          bachelierLinearOp (fun u ↦ q (u, t₀)) y₀ := by
  intro q₀ q_y q_t K₀ y_surf C_surf
  set L := bachelierSurfaceEquiv (y₀ := y₀) (q_t := q_t) hq_pos.ne' horient.ne'
  set hΨ_strict := bachelierSurfaceMap_hasStrictFDerivAt (F := F) hq hq_pos.ne' horient.ne'
  set Φ_inv := bachelierSurfaceLocalInv (F := F) hq hq_pos.ne' horient.ne'
  have hΨ_c2 : ContDiffAt ℝ 2 (bachelierSurfaceMap F q) (y₀, t₀) := by
    rw [funext (bachelierSurfaceMap_def F q)]
    exact (contDiffAt_const.add (contDiffAt_fst.div hq hq_pos.ne')).prodMk contDiffAt_snd
  have hΨ_fd : HasFDerivAt (bachelierSurfaceMap F q) (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (y₀, t₀) :=
    hΨ_strict.hasFDerivAt
  have hΦ_strict : HasStrictFDerivAt Φ_inv (L.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (K₀, t₀) :=
    hΨ_strict.to_localInverse
  have hΦ_fd : HasFDerivAt Φ_inv (L.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (K₀, t₀) :=
    hΦ_strict.hasFDerivAt
  have hΦ_c2 : ContDiffAt ℝ 2 Φ_inv (K₀, t₀) :=
    hΨ_c2.to_localInverse hΨ_fd (by decide)
  have hΦ_pt : Φ_inv (K₀, t₀) = (y₀, t₀) := by
    have h := hΨ_strict.eventually_left_inverse.self_of_nhds
    simpa [Φ_inv, bachelierSurfaceLocalInv, bachelierSurfaceMap, K₀, q₀] using h
  have hy_pt : y_surf K₀ t₀ = y₀ := by
    dsimp only [y_surf]
    rw [bachelierCoordSurface_def]
    change (Φ_inv (K₀, t₀)).1 = y₀
    rw [hΦ_pt]
  have hy_t_deriv : HasDerivAt (fun t ↦ y_surf K₀ t) (y₀ * q_t / (q₀ - y₀ * q_y)) t₀ := by
    have hline : HasDerivAt (fun t : ℝ ↦ (K₀, t)) (0, 1) t₀ :=
      (hasDerivAt_const t₀ K₀).prodMk (hasDerivAt_id t₀)
    have hcomp : HasDerivAt (fun t : ℝ ↦ Φ_inv (K₀, t)) (L.symm (0, 1)) t₀ :=
      hΦ_fd.comp_hasDerivAt t₀ hline
    have hfst : HasDerivAt (fun t : ℝ ↦ (Φ_inv (K₀, t)).1) (L.symm (0, 1)).1 t₀ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t₀ hcomp
    have hval : (L.symm (0, 1)).1 = y₀ * q_t / (q₀ - y₀ * q_y) := by
      change q₀ ^ 2 / (q₀ - y₀ * q_y) * 0 + (y₀ * q_t) / (q₀ - y₀ * q_y) * 1 =
        y₀ * q_t / (q₀ - y₀ * q_y)
      ring
    rw [hval] at hfst
    exact hfst
  have hq_diff : DifferentiableAt ℝ q (y₀, t₀) := hq.differentiableAt (by decide)
  have hq_fd : HasFDerivAt q (fderiv ℝ q (y₀, t₀)) (y₀, t₀) := hq_diff.hasFDerivAt
  have hqy_eq : fderiv ℝ q (y₀, t₀) (1, 0) = q_y := by
    have hline : HasDerivAt (fun u : ℝ ↦ (u, t₀)) (1, 0) y₀ :=
      (hasDerivAt_id y₀).prodMk (hasDerivAt_const y₀ t₀)
    exact (hq_fd.comp_hasDerivAt y₀ hline).deriv.symm
  have hqt_eq : fderiv ℝ q (y₀, t₀) (0, 1) = q_t := by
    have hline : HasDerivAt (fun τ : ℝ ↦ (y₀, τ)) (0, 1) t₀ :=
      (hasDerivAt_const t₀ y₀).prodMk (hasDerivAt_id t₀)
    exact (hq_fd.comp_hasDerivAt t₀ hline).deriv.symm
  have hq_t_comp : HasDerivAt (fun t ↦ q (y_surf K₀ t, t))
      (q_y * (y₀ * q_t / (q₀ - y₀ * q_y)) + q_t) t₀ := by
    have hpair : HasDerivAt (fun t ↦ (y_surf K₀ t, t))
        (y₀ * q_t / (q₀ - y₀ * q_y), 1) t₀ :=
      hy_t_deriv.prodMk (hasDerivAt_id t₀)
    have hq_at : HasFDerivAt q (fderiv ℝ q (y₀, t₀)) (y_surf K₀ t₀, t₀) := by
      rw [hy_pt]
      exact hq_fd
    have hcomp := HasFDerivAt.comp_hasDerivAt (f := fun t ↦ (y_surf K₀ t, t)) t₀ hq_at hpair
    have hdecomp : (y₀ * q_t / (q₀ - y₀ * q_y), (1 : ℝ)) =
        (y₀ * q_t / (q₀ - y₀ * q_y)) • (1, 0) + (1 : ℝ) • (0, 1) := by
      ext <;> simp
    have hval : fderiv ℝ q (y₀, t₀) (y₀ * q_t / (q₀ - y₀ * q_y), 1) =
        q_y * (y₀ * q_t / (q₀ - y₀ * q_y)) + q_t := by
      conv_lhs => rw [hdecomp]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hqy_eq, hqt_eq]
      ring
    rwa [hval] at hcomp
  have hc_t_comp : HasDerivAt (fun t ↦ bachelierCallKernel (y_surf K₀ t))
      (-stdNormCDF (-y₀) * (y₀ * q_t / (q₀ - y₀ * q_y))) t₀ := by
    have hc_at : HasDerivAt bachelierCallKernel (-stdNormCDF (-y₀)) (y_surf K₀ t₀) := by
      rw [hy_pt]
      exact hasDerivAt_bachelierCallKernel y₀
    exact hc_at.comp t₀ hy_t_deriv
  have hq_at_t0 : q (y_surf K₀ t₀, t₀) ≠ 0 := by
    rw [hy_pt]
    exact hq_pos.ne'
  have hC_t_deriv : HasDerivAt (fun t ↦ C_surf K₀ t)
      (-stdNormPDF y₀ * q_t / (q₀ * (q₀ - y₀ * q_y))) t₀ := by
    have hdiv := hc_t_comp.div hq_t_comp hq_at_t0
    have hderiv_eq :
        ((-stdNormCDF (-y₀) * (y₀ * q_t / (q₀ - y₀ * q_y))) * q (y_surf K₀ t₀, t₀) -
          bachelierCallKernel (y_surf K₀ t₀) * (q_y * (y₀ * q_t / (q₀ - y₀ * q_y)) + q_t)) /
          q (y_surf K₀ t₀, t₀) ^ 2 =
        -stdNormPDF y₀ * q_t / (q₀ * (q₀ - y₀ * q_y)) := by
      rw [hy_pt, bachelierCallKernel_def]
      change ((-stdNormCDF (-y₀) * (y₀ * q_t / (q₀ - y₀ * q_y))) * q₀ -
        (stdNormPDF y₀ - y₀ * stdNormCDF (-y₀)) *
          (q_y * (y₀ * q_t / (q₀ - y₀ * q_y)) + q_t)) / q₀ ^ 2 =
        -stdNormPDF y₀ * q_t / (q₀ * (q₀ - y₀ * q_y))
      have hq₀_ne : q₀ ≠ 0 := hq_pos.ne'
      have hor_ne : q₀ - y₀ * q_y ≠ 0 := horient.ne'
      field_simp [hq₀_ne, hor_ne]
      ring
    exact hdiv.congr_deriv hderiv_eq
  have hC_K2_deriv : deriv (deriv (fun K ↦ C_surf K t₀)) K₀ =
      -stdNormPDF y₀ * q₀ ^ 3 / (q₀ - y₀ * q_y) ^ 3 *
        bachelierLinearOp (fun u ↦ q (u, t₀)) y₀ := by
    let q_slice : ℝ → ℝ := fun u ↦ q (u, t₀)
    let y_of_K : ℝ → ℝ := fun K ↦ y_surf K t₀
    have hq_slice_c2 : ContDiffAt ℝ 2 q_slice y₀ := by
      have hline : ContDiffAt ℝ 2 (fun u : ℝ ↦ (u, t₀)) y₀ :=
        contDiffAt_id.prodMk contDiffAt_const
      exact hq.comp y₀ hline
    have hy_of_K_c2 : ContDiffAt ℝ 2 y_of_K K₀ := by
      have hline : ContDiffAt ℝ 2 (fun K : ℝ ↦ (K, t₀)) K₀ :=
        contDiffAt_id.prodMk contDiffAt_const
      have hcomp_eq : (Prod.fst ∘ Φ_inv ∘ fun K : ℝ ↦ (K, t₀)) = y_of_K := rfl
      rw [← hcomp_eq]
      exact contDiffAt_fst.comp K₀ (hΦ_c2.comp K₀ hline)
    have hy_left : ∀ᶠ u in nhds y₀, y_of_K (bachelierStrikeFromQ F q_slice u) = u := by
      have hline_tend : Tendsto (fun u : ℝ ↦ (u, t₀)) (nhds y₀) (nhds (y₀, t₀)) :=
        continuousAt_id.prodMk continuousAt_const
      filter_upwards [hline_tend.eventually hΨ_strict.eventually_left_inverse] with u hu
      change Φ_inv (F + u / q (u, t₀), t₀) = (u, t₀) at hu
      dsimp only [y_of_K, y_surf, q_slice]
      rw [bachelierStrikeFromQ_def, bachelierCoordSurface_def]
      change (Φ_inv (F + u / q (u, t₀), t₀)).1 = u
      rw [hu]
    have hy_right : ∀ᶠ K in nhds K₀, bachelierStrikeFromQ F q_slice (y_of_K K) = K := by
      have hline_tend : Tendsto (fun K : ℝ ↦ (K, t₀)) (nhds K₀) (nhds (K₀, t₀)) :=
        continuousAt_id.prodMk continuousAt_const
      filter_upwards [hline_tend.eventually hΨ_strict.eventually_right_inverse] with K hK
      change (F + (Φ_inv (K, t₀)).1 / q (Φ_inv (K, t₀)), (Φ_inv (K, t₀)).2) = (K, t₀) at hK
      have h1 : F + (Φ_inv (K, t₀)).1 / q (Φ_inv (K, t₀)) = K := congrArg Prod.fst hK
      have h2 : (Φ_inv (K, t₀)).2 = t₀ := congrArg Prod.snd hK
      have hpair_eq : Φ_inv (K, t₀) = ((Φ_inv (K, t₀)).1, t₀) := Prod.ext rfl h2
      dsimp only [y_of_K, y_surf, q_slice]
      rw [bachelierStrikeFromQ_def, bachelierCoordSurface_def]
      change F + (Φ_inv (K, t₀)).1 / q ((Φ_inv (K, t₀)).1, t₀) = K
      rw [← hpair_eq]
      exact h1
    have hC_slice_ev : (fun K ↦ C_surf K t₀) =ᶠ[nhds K₀]
        bachelierCallPrice F (fun K ↦ 1 / q_slice (y_of_K K)) := by
      filter_upwards [hy_right] with K hK
      by_cases hqK : q_slice (y_of_K K) = 0
      · dsimp only [C_surf, y_of_K, q_slice] at hqK ⊢
        rw [bachelierCallSurface_def, bachelierCallPrice_def, hqK, div_zero, one_div, inv_zero,
          zero_mul]
      · have hcoord : bachelierCoord F (fun u ↦ 1 / q_slice (y_of_K u)) K = y_of_K K := by
          rw [bachelierCoord_def]
          have hK_sub : K - F = y_of_K K / q_slice (y_of_K K) := by
            have h := hK
            rw [bachelierStrikeFromQ_def] at h
            linarith
          rw [hK_sub]
          field_simp [hqK]
        dsimp only [C_surf, y_of_K, q_slice]
        rw [bachelierCallSurface_def, bachelierCallPrice_def, hcoord]
        ring
    have hderiv_ev : deriv (fun K ↦ C_surf K t₀) =ᶠ[nhds K₀]
        deriv (bachelierCallPrice F (fun K ↦ 1 / q_slice (y_of_K K))) :=
      Filter.EventuallyEq.deriv hC_slice_ev
    have hderiv2_eq : deriv (deriv (fun K ↦ C_surf K t₀)) K₀ =
        deriv (deriv (bachelierCallPrice F (fun K ↦ 1 / q_slice (y_of_K K)))) K₀ :=
      hderiv_ev.deriv_eq
    have hrec := bachelier_reciprocal_scale_of_inverse (F := F) (q := q_slice)
      (y_of_K := y_of_K) (y₀ := y₀) hq_slice_c2 hq_pos horient hy_of_K_c2 hy_left hy_right
    dsimp only at hrec
    rw [hderiv2_eq]
    exact hrec.2.2
  exact ⟨hy_pt, hy_t_deriv, hC_t_deriv, hC_K2_deriv⟩

/-- **Bachelier local-variance formula**: under $q(y_0, t_0) > 0$,
$q(y_0, t_0) - y_0 q_y(y_0, t_0) > 0$, and $\mathcal{L}q(y_0, t_0) < 0$, the Bachelier Dupire
local variance $a_{\mathrm{loc}}^2 = 2\,\partial_t C / \partial_{KK} C$ equals
$$a_{\mathrm{loc}}^2 = 2\,\frac{q_t}{\mathcal{L}q}\,\frac{(q - y_0\,q_y)^2}{q^4}.$$ -/
theorem bachelier_local_variance {F : ℝ} {q : ℝ × ℝ → ℝ} {y₀ t₀ : ℝ}
    (hq : ContDiffAt ℝ 2 q (y₀, t₀)) (hq_pos : 0 < q (y₀, t₀))
    (horient : 0 < q (y₀, t₀) - y₀ * deriv (fun u ↦ q (u, t₀)) y₀)
    (hLq_neg : bachelierLinearOp (fun u ↦ q (u, t₀)) y₀ < 0) :
    let q₀ := q (y₀, t₀)
    let q_y := deriv (fun u ↦ q (u, t₀)) y₀
    let q_t := deriv (fun τ ↦ q (y₀, τ)) t₀
    let K₀ := F + y₀ / q₀
    let C_surf := bachelierCallSurface (F := F) hq hq_pos.ne' horient.ne'
    2 * deriv (fun t ↦ C_surf K₀ t) t₀ / deriv (deriv (fun K ↦ C_surf K t₀)) K₀ =
      2 * (q_t / bachelierLinearOp (fun u ↦ q (u, t₀)) y₀) *
        (q₀ - y₀ * q_y) ^ 2 / q₀ ^ 4 := by
  intro q₀ q_y q_t K₀ C_surf
  obtain ⟨_, _, hC_t, hC_K2⟩ := bachelier_surface_implicit (F := F) hq hq_pos horient
  have hCt_val : deriv (fun t ↦ C_surf K₀ t) t₀ =
      -stdNormPDF y₀ * q_t / (q₀ * (q₀ - y₀ * q_y)) :=
    hC_t.deriv
  have hCK2_val : deriv (deriv (fun K ↦ C_surf K t₀)) K₀ =
      -stdNormPDF y₀ * q₀ ^ 3 / (q₀ - y₀ * q_y) ^ 3 *
        bachelierLinearOp (fun u ↦ q (u, t₀)) y₀ :=
    hC_K2
  rw [hCt_val, hCK2_val]
  have hq₀_ne : q₀ ≠ 0 := hq_pos.ne'
  have hor_ne : q₀ - y₀ * q_y ≠ 0 := horient.ne'
  have hφ_ne : stdNormPDF y₀ ≠ 0 := stdNormPDF_ne_zero y₀
  have hLq_ne : bachelierLinearOp (fun u ↦ q (u, t₀)) y₀ ≠ 0 := hLq_neg.ne
  field_simp [hq₀_ne, hor_ne, hφ_ne, hLq_ne]

/-- **Bachelier calendar monotonicity**: under $q(y_0, t_0) > 0$ and
$q(y_0, t_0) - y_0 q_y(y_0, t_0) > 0$, calendar monotonicity $\partial_t C \ge 0$ at fixed strike
$K_0$ is equivalent to $q_t(y_0, t_0) \le 0$. -/
theorem bachelier_calendar_monotonicity {F : ℝ} {q : ℝ × ℝ → ℝ} {y₀ t₀ : ℝ}
    (hq : ContDiffAt ℝ 2 q (y₀, t₀)) (hq_pos : 0 < q (y₀, t₀))
    (horient : 0 < q (y₀, t₀) - y₀ * deriv (fun u ↦ q (u, t₀)) y₀) :
    let q₀ := q (y₀, t₀)
    let q_t := deriv (fun τ ↦ q (y₀, τ)) t₀
    let K₀ := F + y₀ / q₀
    let C_surf := bachelierCallSurface (F := F) hq hq_pos.ne' horient.ne'
    0 ≤ deriv (fun t ↦ C_surf K₀ t) t₀ ↔ q_t ≤ 0 := by
  intro q₀ q_t K₀ C_surf
  obtain ⟨_, _, hC_t, _⟩ := bachelier_surface_implicit (F := F) hq hq_pos horient
  have hCt_val : deriv (fun t ↦ C_surf K₀ t) t₀ =
      -(stdNormPDF y₀ / (q₀ * (q₀ - y₀ * deriv (fun u ↦ q (u, t₀)) y₀))) * q_t := by
    rw [hC_t.deriv]
    ring
  have hfac_pos : 0 < stdNormPDF y₀ / (q₀ * (q₀ - y₀ * deriv (fun u ↦ q (u, t₀)) y₀)) := by
    have hφ := stdNormPDF_pos y₀
    positivity
  rw [hCt_val]
  constructor <;> intro h <;> nlinarith

/-! ### Black surface extension, vega, and Dupire local variance -/

/-- Forward-normalized Black call price as a function of log-moneyness $k$ and total implied
standard deviation $w > 0$:
$$\tilde{c}(k, w) = \Phi\!\left(-\left(\frac{k}{w} - \frac{w}{2}\right)\right) -
  e^k \Phi\!\left(-\left(\frac{k}{w} + \frac{w}{2}\right)\right).$$ -/
def blackCallOfVol (k w : ℝ) : ℝ :=
  stdNormCDF (-(k / w - w / 2)) - Real.exp k * stdNormCDF (-(k / w + w / 2))

/-- Defining formula for `blackCallOfVol`. -/
theorem blackCallOfVol_def (k w : ℝ) :
    blackCallOfVol k w =
      stdNormCDF (-(k / w - w / 2)) - Real.exp k * stdNormCDF (-(k / w + w / 2)) :=
  rfl

/-- Agreement between `blackCallOfVol k (v k)` and `blackCallPrice v k`. -/
@[simp]
theorem blackCallOfVol_eq_blackCallPrice (v : ℝ → ℝ) (k : ℝ) :
    blackCallOfVol k (v k) = blackCallPrice v k :=
  rfl

/-- **Black vega identity**: at fixed log-moneyness $k$ and $w \ne 0$, the derivative of
$w \mapsto \tilde{c}(k, w)$ with respect to total implied standard deviation $w$ is
$\partial_w \tilde{c}(k, w) = \phi(k / w - w / 2) = \phi(a)$. -/
theorem hasDerivAt_blackCallOfVol (k : ℝ) {w : ℝ} (hw : w ≠ 0) :
    HasDerivAt (blackCallOfVol k) (stdNormPDF (k / w - w / 2)) w := by
  have hinv : HasDerivAt (fun u : ℝ ↦ k / u) (-k / w ^ 2) w := by
    have h0 := ((hasDerivAt_inv hw).const_mul k).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ (div_eq_mul_inv k u).symm)
    exact h0.congr_deriv (by ring)
  have hhalf : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2) w :=
    (hasDerivAt_id w).div_const 2
  have ha : HasDerivAt (fun u : ℝ ↦ k / u - u / 2) (-k / w ^ 2 - 1 / 2) w :=
    hinv.sub hhalf
  have hb : HasDerivAt (fun u : ℝ ↦ k / u + u / 2) (-k / w ^ 2 + 1 / 2) w :=
    hinv.add hhalf
  have hcdfA : HasDerivAt (fun u : ℝ ↦ stdNormCDF (-(k / u - u / 2)))
      (stdNormPDF (-(k / w - w / 2)) * -(-k / w ^ 2 - 1 / 2)) w :=
    (hasDerivAt_stdNormCDF (-(k / w - w / 2))).comp w ha.neg
  have hcdfB : HasDerivAt (fun u : ℝ ↦ Real.exp k * stdNormCDF (-(k / u + u / 2)))
      (Real.exp k * (stdNormPDF (-(k / w + w / 2)) * -(-k / w ^ 2 + 1 / 2))) w :=
    ((hasDerivAt_stdNormCDF (-(k / w + w / 2))).comp w hb.neg).const_mul (Real.exp k)
  have hsub := hcdfA.sub hcdfB
  have hpdf_rel : stdNormPDF (k / w - w / 2) = Real.exp k * stdNormPDF (k / w + w / 2) :=
    stdNormPDF_fukasawaA (v := fun _ ↦ w) (k := k) hw
  have hderiv_eq :
      stdNormPDF (-(k / w - w / 2)) * -(-k / w ^ 2 - 1 / 2) -
        Real.exp k * (stdNormPDF (-(k / w + w / 2)) * -(-k / w ^ 2 + 1 / 2)) =
      stdNormPDF (k / w - w / 2) := by
    rw [stdNormPDF_neg, stdNormPDF_neg, hpdf_rel]
    ring
  rw [funext (blackCallOfVol_def k)]
  exact hsub.congr_deriv hderiv_eq

/-- Forward-normalized Black call price surface $c(k, t) = \tilde{c}(k, v(k, t))$ for a total
implied-volatility surface $v : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$. -/
def blackCallSurface (v : ℝ × ℝ → ℝ) (k t : ℝ) : ℝ :=
  blackCallOfVol k (v (k, t))

/-- Defining formula for `blackCallSurface`. -/
theorem blackCallSurface_def (v : ℝ × ℝ → ℝ) (k t : ℝ) :
    blackCallSurface v k t = blackCallOfVol k (v (k, t)) :=
  rfl

/-- Maturity derivative of the Black call price surface at fixed log-moneyness $k$:
$c_t(k, t) = \phi(a(k, t))\,v_t(k, t)$ whenever $t \mapsto v(k, t)$ has derivative $v_t$ at $t$
and $v(k, t) \ne 0$. -/
theorem hasDerivAt_blackCallSurface_time {v : ℝ × ℝ → ℝ} {k t v_t : ℝ}
    (hv_t : HasDerivAt (fun τ ↦ v (k, τ)) v_t t) (hv_ne : v (k, t) ≠ 0) :
    HasDerivAt (fun τ ↦ blackCallSurface v k τ)
      (stdNormPDF (fukasawaA (fun u ↦ v (u, t)) k) * v_t) t := by
  have hcomp := (hasDerivAt_blackCallOfVol k hv_ne).comp t hv_t
  rw [← fukasawaA_def (fun u ↦ v (u, t)) k] at hcomp
  exact hcomp

/-- Pointwise maturity `deriv` formula for `blackCallSurface`:
$c_t(k, t) = \phi(a(k, t))\,v_t(k, t)$. -/
theorem deriv_blackCallSurface_time {v : ℝ × ℝ → ℝ} {k t : ℝ}
    (hv_t : DifferentiableAt ℝ (fun τ ↦ v (k, τ)) t) (hv_ne : v (k, t) ≠ 0) :
    deriv (fun τ ↦ blackCallSurface v k τ) t =
      stdNormPDF (fukasawaA (fun u ↦ v (u, t)) k) * deriv (fun τ ↦ v (k, τ)) t :=
  (hasDerivAt_blackCallSurface_time hv_t.hasDerivAt hv_ne).deriv

/-- Log-strike convexity identity for the Black call price: for $C^2$ total implied volatility
$v$ at $k$ with $v(k) \ne 0$,
$$c''(k) - c'(k) = \phi(a(k))\,\bigl(v''(k) + v(k)\,a'(k)\,b'(k)\bigr)
  = \phi(a(k))\,\mathrm{blackButterflyFactor}(v, k).$$ -/
theorem deriv_deriv_blackCallPrice_sub {v : ℝ → ℝ} {k : ℝ}
    (hv : ContDiffAt ℝ 2 v k) (hv_ne : v k ≠ 0) :
    deriv (deriv (blackCallPrice v)) k - deriv (blackCallPrice v) k =
      stdNormPDF (fukasawaA v k) * blackButterflyFactor v k := by
  have hv_cont : ContinuousAt v k := hv.continuousAt
  have hv_ev_ne : ∀ᶠ u in nhds k, v u ≠ 0 := hv_cont.eventually_ne hv_ne
  have hv_ev_diff : ∀ᶠ u in nhds k, DifferentiableAt ℝ v u :=
    (hv.eventually (by decide)).mono fun u hu ↦ hu.differentiableAt (by decide)
  have hc_deriv_ev : deriv (blackCallPrice v) =ᶠ[nhds k]
      fun u ↦ Real.exp u * (stdNormPDF (fukasawaB v u) * deriv v u -
        stdNormCDF (-fukasawaB v u)) := by
    filter_upwards [hv_ev_diff, hv_ev_ne] with u hu_diff hu_ne
    exact deriv_blackCallPrice hu_diff hu_ne
  have hv1 : DifferentiableAt ℝ v k := hv.differentiableAt (by decide)
  have hv2 : DifferentiableAt ℝ (deriv v) k :=
    (hv.derivWithin (m := 1) (by decide)).differentiableAt (by decide)
  have hb_deriv : HasDerivAt (fukasawaB v) (deriv (fukasawaB v) k) k := by
    rw [deriv_fukasawaB hv1 hv_ne]
    exact hasDerivAt_fukasawaB hv1.hasDerivAt hv_ne
  have hpdf_b : HasDerivAt (fun u ↦ stdNormPDF (fukasawaB v u))
      ((-fukasawaB v k * stdNormPDF (fukasawaB v k)) * deriv (fukasawaB v) k) k :=
    (hasDerivAt_stdNormPDF (fukasawaB v k)).comp k hb_deriv
  have hprod_b : HasDerivAt (fun u ↦ stdNormPDF (fukasawaB v u) * deriv v u)
      (((-fukasawaB v k * stdNormPDF (fukasawaB v k)) * deriv (fukasawaB v) k) * deriv v k +
        stdNormPDF (fukasawaB v k) * deriv (deriv v) k) k :=
    hpdf_b.fun_mul hv2.hasDerivAt
  have hcdf_b : HasDerivAt (fun u ↦ stdNormCDF (-fukasawaB v u))
      (stdNormPDF (-fukasawaB v k) * -deriv (fukasawaB v) k) k :=
    (hasDerivAt_stdNormCDF (-fukasawaB v k)).comp k hb_deriv.neg
  have hdiff_b := hprod_b.fun_sub hcdf_b
  have hmul_exp := (Real.hasDerivAt_exp k).fun_mul hdiff_b
  have hderiv2_eq : deriv (deriv (blackCallPrice v)) k =
      deriv (blackCallPrice v) k + stdNormPDF (fukasawaA v k) * blackButterflyFactor v k := by
    rw [hc_deriv_ev.deriv_eq, hmul_exp.deriv, deriv_blackCallPrice hv1 hv_ne,
      stdNormPDF_neg (fukasawaB v k), stdNormPDF_fukasawaA hv_ne, blackButterflyFactor_def]
    have hmulA : v k * deriv (fukasawaA v) k = 1 - fukasawaB v k * deriv v k :=
      mul_deriv_fukasawaA hv1 hv_ne
    calc
      Real.exp k * (stdNormPDF (fukasawaB v k) * deriv v k - stdNormCDF (-fukasawaB v k)) +
          Real.exp k *
            ((-fukasawaB v k * stdNormPDF (fukasawaB v k) * deriv (fukasawaB v) k * deriv v k +
              stdNormPDF (fukasawaB v k) * deriv (deriv v) k) -
              stdNormPDF (fukasawaB v k) * -deriv (fukasawaB v) k)
          = Real.exp k * (stdNormPDF (fukasawaB v k) * deriv v k - stdNormCDF (-fukasawaB v k)) +
              Real.exp k * stdNormPDF (fukasawaB v k) *
                (deriv (deriv v) k +
                  deriv (fukasawaB v) k * (1 - fukasawaB v k * deriv v k)) := by ring
      _ = Real.exp k * (stdNormPDF (fukasawaB v k) * deriv v k - stdNormCDF (-fukasawaB v k)) +
            Real.exp k * stdNormPDF (fukasawaB v k) *
              (deriv (deriv v) k +
                deriv (fukasawaB v) k * (v k * deriv (fukasawaA v) k)) := by
            rw [hmulA]
      _ = Real.exp k * (stdNormPDF (fukasawaB v k) * deriv v k - stdNormCDF (-fukasawaB v k)) +
            Real.exp k * stdNormPDF (fukasawaB v k) *
              (deriv (deriv v) k + v k * deriv (fukasawaA v) k * deriv (fukasawaB v) k) := by
            ring
  linarith

/-- **Black local-variance formula**: for a total implied-volatility surface $v(k, t)$ that is $C^2$
in $k$ and differentiable in $t$ at $(k_0, t_0)$ with $v(k_0, t_0) > 0$, $a_k(k_0, t_0) > 0$,
$b_k(k_0, t_0) > 0$, and positive Black butterfly factor $v_{kk} + v\,a_k b_k > 0$, the Black
Dupire local variance $\sigma_{\mathrm{loc}}^2 = 2\,c_t / (c_{kk} - c_k)$ satisfies
$$\sigma_{\mathrm{loc}}^2 = \frac{2\,v_t}{v_{kk} + v\,a_k b_k}
  = \frac{2\,v_t}{b_k\,m_b} = \frac{2\,v_t}{a_k\,m_a}.$$ -/
theorem black_local_variance {v : ℝ × ℝ → ℝ} {k₀ t₀ : ℝ}
    (hv_k : ContDiffAt ℝ 2 (fun u ↦ v (u, t₀)) k₀)
    (hv_t : DifferentiableAt ℝ (fun τ ↦ v (k₀, τ)) t₀)
    (hv_pos : 0 < v (k₀, t₀))
    (ha_pos : 0 < deriv (fukasawaA (fun u ↦ v (u, t₀))) k₀)
    (hb_pos : 0 < deriv (fukasawaB (fun u ↦ v (u, t₀))) k₀)
    (hbf_pos : 0 < blackButterflyFactor (fun u ↦ v (u, t₀)) k₀) :
    let v₀ : ℝ → ℝ := fun u ↦ v (u, t₀)
    let c_k := fun u ↦ blackCallSurface v u t₀
    let c_t := deriv (fun τ ↦ blackCallSurface v k₀ τ) t₀
    let v_t := deriv (fun τ ↦ v (k₀, τ)) t₀
    let ha_c2 : ContDiffAt ℝ 2 (fukasawaA v₀) k₀ := by
      rw [funext (fukasawaA_def v₀)]
      exact (contDiffAt_id.div hv_k hv_pos.ne').sub (hv_k.div_const 2)
    let hb_c2 : ContDiffAt ℝ 2 (fukasawaB v₀) k₀ := by
      rw [funext (fukasawaB_def v₀)]
      exact (contDiffAt_id.div hv_k hv_pos.ne').add (hv_k.div_const 2)
    let ha_strict : HasStrictDerivAt (fukasawaA v₀) (deriv (fukasawaA v₀) k₀) k₀ :=
      ha_c2.hasStrictDerivAt
        (by
          rw [deriv_fukasawaA (hv_k.differentiableAt (by decide)) hv_pos.ne']
          exact hasDerivAt_fukasawaA (hv_k.differentiableAt (by decide)).hasDerivAt hv_pos.ne')
        (by decide)
    let hb_strict : HasStrictDerivAt (fukasawaB v₀) (deriv (fukasawaB v₀) k₀) k₀ :=
      hb_c2.hasStrictDerivAt
        (by
          rw [deriv_fukasawaB (hv_k.differentiableAt (by decide)) hv_pos.ne']
          exact hasDerivAt_fukasawaB (hv_k.differentiableAt (by decide)).hasDerivAt hv_pos.ne')
        (by decide)
    let k_of_a := ha_strict.localInverse (fukasawaA v₀) (deriv (fukasawaA v₀) k₀) k₀ ha_pos.ne'
    let k_of_b := hb_strict.localInverse (fukasawaB v₀) (deriv (fukasawaB v₀) k₀) k₀ hb_pos.ne'
    let η := deriv v₀
    let m_b := gaussianDensityDeformation (fun b ↦ η (k_of_b b)) (fukasawaB v₀ k₀)
    let m_a := gaussianDensityDeformation (fun a ↦ η (k_of_a a)) (fukasawaA v₀ k₀)
    let σ_loc_sq := 2 * c_t / (deriv (deriv c_k) k₀ - deriv c_k k₀)
    σ_loc_sq = 2 * v_t / blackButterflyFactor v₀ k₀ ∧
      σ_loc_sq = 2 * v_t / (deriv (fukasawaB v₀) k₀ * m_b) ∧
      σ_loc_sq = 2 * v_t / (deriv (fukasawaA v₀) k₀ * m_a) := by
  intro v₀ c_k c_t v_t ha_c2 hb_c2 ha_strict hb_strict k_of_a k_of_b η m_b m_a σ_loc_sq
  have hck_eq : c_k = blackCallPrice v₀ := rfl
  have hct_eq : c_t = stdNormPDF (fukasawaA v₀ k₀) * v_t :=
    deriv_blackCallSurface_time hv_t hv_pos.ne'
  have hckk_eq : deriv (deriv c_k) k₀ - deriv c_k k₀ =
      stdNormPDF (fukasawaA v₀ k₀) * blackButterflyFactor v₀ k₀ := by
    rw [hck_eq]
    exact deriv_deriv_blackCallPrice_sub hv_k hv_pos.ne'
  have hφ_ne : stdNormPDF (fukasawaA v₀ k₀) ≠ 0 := stdNormPDF_ne_zero _
  have hbf_ne : blackButterflyFactor v₀ k₀ ≠ 0 := hbf_pos.ne'
  have h1 : σ_loc_sq = 2 * v_t / blackButterflyFactor v₀ k₀ := by
    dsimp only [σ_loc_sq]
    rw [hct_eq, hckk_eq]
    field_simp [hφ_ne, hbf_ne]
  obtain ⟨hmb, hma, _⟩ := black_density_deformation hv_k hv_pos ha_pos hb_pos
  have h2 : σ_loc_sq = 2 * v_t / (deriv (fukasawaB v₀) k₀ * m_b) := by
    rw [h1]
    congr 1
    exact hmb.symm
  have h3 : σ_loc_sq = 2 * v_t / (deriv (fukasawaA v₀) k₀ * m_a) := by
    rw [h1]
    congr 1
    exact hma.symm
  exact ⟨h1, h2, h3⟩

/-- **Black calendar monotonicity**: in the zero-carry forward normalization with
$v(k_0, t_0) \ne 0$ and differentiable maturity slice $t \mapsto v(k_0, t)$, calendar monotonicity
$\partial_t c(k_0, t_0) \ge 0$ is equivalent to $\partial_t v(k_0, t_0) \ge 0$. -/
theorem black_calendar_monotonicity {v : ℝ × ℝ → ℝ} {k₀ t₀ : ℝ}
    (hv_t : DifferentiableAt ℝ (fun τ ↦ v (k₀, τ)) t₀) (hv_ne : v (k₀, t₀) ≠ 0) :
    0 ≤ deriv (fun τ ↦ blackCallSurface v k₀ τ) t₀ ↔
      0 ≤ deriv (fun τ ↦ v (k₀, τ)) t₀ := by
  rw [deriv_blackCallSurface_time hv_t hv_ne]
  have hφ_pos : 0 < stdNormPDF (fukasawaA (fun u ↦ v (u, t₀)) k₀) := stdNormPDF_pos _
  exact ⟨fun h ↦ nonneg_of_mul_nonneg_right h hφ_pos, fun h ↦ mul_nonneg hφ_pos.le h⟩

/-! ### Section 7: Black–Bachelier deformation dictionary and non-Gaussian surface witness -/

/-- **Black–Bachelier deformation dictionary** (Section 7): unites the six structural
correspondences between the Bachelier reciprocal-scale parameterization $q(y) = 1 / s(K(y))$ and
the Black Fukasawa parameterization $(a(k), b(k))$ for total implied volatility $v(k)$:
1. Normalized coordinates $y(K) = (K - F) / s(K)$ vs. $a(k) = k / v(k) - v(k) / 2$ and
   $b(k) = k / v(k) + v(k) / 2$;
2. CDF deformations $\eta_{\mathrm{Bach}}(y) = s'(K(y)) = -q'(y) / (q(y) - y\,q'(y))$ vs.
   $\eta_{\mathrm{Black}}(k) = v'(k)$;
3. Gaussian CDF representations $h_{\mathrm{Bach}}(y) = \Phi(y) + \phi(y)\,\eta_{\mathrm{Bach}}(y)$
   vs. $h_Q(k) = \Phi(b(k)) + \phi(b(k))\,\eta_{\mathrm{Black}}(k)$ and
   $h_S(k) = \Phi(a(k)) + \phi(a(k))\,\eta_{\mathrm{Black}}(k)$;
4. Gaussian density deformations $m_{\mathrm{Bach}}(y) = \mathcal{M}_y(\eta_{\mathrm{Bach}})$ vs.
   $m_b(b(k)) = \mathcal{M}_b(\eta_{\mathrm{Black}})$ and
   $m_a(a(k)) = \mathcal{M}_a(\eta_{\mathrm{Black}})$;
5. Second-order factors $m_{\mathrm{Bach}}(y) = -q(y)\,\mathcal{L}q(y) / (q(y) - y\,q'(y))^2$ vs.
   $m_b(b(k)) = (v''(k) + v(k)\,a'(k)\,b'(k)) / b'(k)$;
6. Butterfly convexity equivalences $C_{\mathrm{Bach}}''(K_0) \ge 0 \iff \mathcal{L}q(y_0) \le 0$
   vs. $v''(k_0) + v(k_0)\,a'(k_0)\,b'(k_0) \ge 0 \iff m_b(b(k_0)) \ge 0$. -/
theorem black_bachelier_dictionary
    {F : ℝ} {q : ℝ → ℝ} {y₀ : ℝ}
    (hq : ContDiffAt ℝ 2 q y₀) (hq_pos : 0 < q y₀)
    (horient : 0 < q y₀ - y₀ * deriv q y₀)
    {v : ℝ → ℝ} {k₀ : ℝ}
    (hv : ContDiffAt ℝ 2 v k₀) (hv_pos : 0 < v k₀)
    (ha_pos : 0 < deriv (fukasawaA v) k₀) (hb_pos : 0 < deriv (fukasawaB v) k₀) :
    let g := bachelierStrikeFromQ F q
    let g' := (q y₀ - y₀ * deriv q y₀) / q y₀ ^ 2
    let hg_strict := hasStrictDerivAt_bachelierStrikeFromQ (F := F) hq hq_pos.ne'
    let hg'_ne : g' ≠ 0 := (div_pos horient (sq_pos_of_pos hq_pos)).ne'
    let y_of_K := hg_strict.localInverse g g' y₀ hg'_ne
    let K₀ := g y₀
    let s : ℝ → ℝ := fun K ↦ 1 / q (y_of_K K)
    let η_Bach : ℝ → ℝ := fun y ↦ deriv s (g y)
    let C_Bach : ℝ → ℝ := bachelierCallPrice F s
    let h_Bach := 1 + deriv C_Bach K₀
    let m_Bach := gaussianDensityDeformation η_Bach y₀
    let hb_c2 : ContDiffAt ℝ 2 (fukasawaB v) k₀ := by
      rw [funext (fukasawaB_def v)]
      exact (contDiffAt_id.div hv hv_pos.ne').add (hv.div_const 2)
    let hb_strict : HasStrictDerivAt (fukasawaB v) (deriv (fukasawaB v) k₀) k₀ :=
      hb_c2.hasStrictDerivAt
        (by
          rw [deriv_fukasawaB (hv.differentiableAt (by decide)) hv_pos.ne']
          exact hasDerivAt_fukasawaB (hv.differentiableAt (by decide)).hasDerivAt hv_pos.ne')
        (by decide)
    let k_of_b := hb_strict.localInverse (fukasawaB v) (deriv (fukasawaB v) k₀) k₀ hb_pos.ne'
    let η_Black := deriv v
    let hQ_Black := 1 + Real.exp (-k₀) * deriv (blackCallPrice v) k₀
    let hS_Black := Real.exp k₀ * hQ_Black - blackPutPrice v k₀
    let m_b := gaussianDensityDeformation (fun b ↦ η_Black (k_of_b b)) (fukasawaB v k₀)
    (bachelierCoord F s K₀ = y₀ ∧
      fukasawaB v k₀ - fukasawaA v k₀ = v k₀) ∧
    (η_Bach y₀ = -deriv q y₀ / (q y₀ - y₀ * deriv q y₀) ∧
      h_Bach = cdfFromGaussianDeformation η_Bach y₀) ∧
    (hQ_Black = stdNormCDF (fukasawaB v k₀) + stdNormPDF (fukasawaB v k₀) * η_Black k₀ ∧
      hS_Black = stdNormCDF (fukasawaA v k₀) + stdNormPDF (fukasawaA v k₀) * η_Black k₀) ∧
    (m_Bach = -q y₀ * bachelierLinearOp q y₀ / (q y₀ - y₀ * deriv q y₀) ^ 2 ∧
      m_b = blackButterflyFactor v k₀ / deriv (fukasawaB v) k₀) ∧
    ((0 ≤ deriv (deriv C_Bach) K₀ ↔ bachelierLinearOp q y₀ ≤ 0) ∧
      (0 ≤ blackButterflyFactor v k₀ ↔ 0 ≤ m_b)) := by
  intro g g' hg_strict hg'_ne y_of_K K₀ s η_Bach C_Bach h_Bach m_Bach
    hb_c2 hb_strict k_of_b η_Black hQ_Black hS_Black m_b
  obtain ⟨hη_Bach, hm_Bach, _⟩ := bachelier_reciprocal_scale (F := F) hq hq_pos horient
  have hbut_Bach := (bachelier_linear_butterfly_criterion (F := F) hq hq_pos horient).1
  have hv1 : DifferentiableAt ℝ v k₀ := hv.differentiableAt (by decide)
  obtain ⟨hhQ, hhS, _, _⟩ := black_analytic_cdf_deformations hv1 hv_pos.ne'
  obtain ⟨hmb, _, ⟨_, hiff_mb⟩⟩ := black_density_deformation hv hv_pos ha_pos hb_pos
  have hy_left0 : y_of_K K₀ = y₀ :=
    (hg_strict.eventually_left_inverse hg'_ne).self_of_nhds
  have hs0_ne : s K₀ ≠ 0 := by
    dsimp only [s]
    rw [hy_left0]
    exact one_div_ne_zero hq_pos.ne'
  have hs0_diff : DifferentiableAt ℝ s K₀ := by
    have hy_c2 : ContDiffAt ℝ 2 y_of_K K₀ := by
      have hg_c2 : ContDiffAt ℝ 2 (bachelierStrikeFromQ F q) y₀ := by
        rw [funext (bachelierStrikeFromQ_def F q)]
        exact contDiffAt_const.add (contDiffAt_id.div hq hq_pos.ne')
      exact hg_c2.to_localInverse (hg_strict.hasStrictFDerivAt_equiv hg'_ne).hasFDerivAt
        (by decide)
    have hq_diff0 : DifferentiableAt ℝ q (y_of_K K₀) := by
      rw [hy_left0]
      exact hq.differentiableAt (by decide)
    have hq_ne0 : q (y_of_K K₀) ≠ 0 := by
      rw [hy_left0]
      exact hq_pos.ne'
    have hcomp : DifferentiableAt ℝ (fun K ↦ (q (y_of_K K))⁻¹) K₀ :=
      DifferentiableAt.inv (hq_diff0.comp K₀ (hy_c2.differentiableAt (by decide))) hq_ne0
    simpa only [s, one_div] using hcomp
  have hcoord0 : bachelierCoord F s K₀ = y₀ := by
    rw [bachelierCoord_def]
    dsimp only [s]
    rw [hy_left0]
    have hK0_eq : K₀ - F = y₀ / q y₀ := by
      have h : K₀ = F + y₀ / q y₀ := rfl
      linarith
    rw [hK0_eq]
    field_simp [hq_pos.ne']
  have hh_Bach_eq : h_Bach = cdfFromGaussianDeformation η_Bach y₀ :=
    (bachelier_cdf_deformation (F := F) (K_of_y := g) (y := y₀) hs0_diff hs0_ne hcoord0).1
  have hmb_div : m_b = blackButterflyFactor v k₀ / deriv (fukasawaB v) k₀ := by
    dsimp only [m_b]
    rw [eq_div_iff hb_pos.ne', mul_comm]
    exact hmb
  refine ⟨⟨hcoord0, fukasawaB_sub_fukasawaA v k₀⟩, ⟨hη_Bach, hh_Bach_eq⟩, ⟨hhQ, hhS⟩,
    ⟨hm_Bach, hmb_div⟩, ⟨hbut_Bach, hiff_mb.symm⟩⟩

/-- Concrete non-Gaussian skewed surface witness
$q(y, t) = (1 + \frac{1}{8}\arctan y)(1 + t^2)^{-1}$ at $t = 1$ and
$v(k, t) = (\frac{1}{2} + \frac{1}{16}\arctan k)(1 + t^2)$ at $t = 0$, showing that all
hypotheses of `bachelier_local_variance` (with $q_t < 0$, hence strictly positive local variance
and calendar derivative) and `black_local_variance` are jointly satisfied with nonzero
implied-volatility skews. -/
theorem skewed_surface_witness (y k : ℝ) :
    let q : ℝ × ℝ → ℝ := fun p ↦ (1 + (1 / 8 : ℝ) * Real.arctan p.1) * (1 + p.2 ^ 2)⁻¹
    let v : ℝ × ℝ → ℝ := fun p ↦ ((1 / 2 : ℝ) + (1 / 16 : ℝ) * Real.arctan p.1) * (1 + p.2 ^ 2)
    ContDiffAt ℝ 2 q (y, 1) ∧
      0 < q (y, 1) ∧
      0 < q (y, 1) - y * deriv (fun u ↦ q (u, 1)) y ∧
      bachelierLinearOp (fun u ↦ q (u, 1)) y < 0 ∧
      deriv (fun τ ↦ q (y, τ)) 1 < 0 ∧
      ContDiffAt ℝ 2 (fun u ↦ v (u, 0)) k ∧
      DifferentiableAt ℝ (fun τ ↦ v (k, τ)) 0 ∧
      0 < v (k, 0) ∧
      0 < deriv (fukasawaA (fun u ↦ v (u, 0))) k ∧
      0 < deriv (fukasawaB (fun u ↦ v (u, 0))) k ∧
      0 < blackButterflyFactor (fun u ↦ v (u, 0)) k := by
  intro q v
  have hden_contDiff : ContDiff ℝ 2 (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) :=
    (contDiff_const.add (contDiff_id.pow 2)).inv fun t ↦ by positivity
  have hq_c2 : ContDiffAt ℝ 2 q (y, 1) := by
    have h1 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ 1 + (1 / 8 : ℝ) * Real.arctan p.1) :=
      contDiff_const.add (contDiff_const.mul (Real.contDiff_arctan.comp contDiff_fst))
    have h2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (1 + p.2 ^ 2)⁻¹) :=
      hden_contDiff.comp contDiff_snd
    exact (h1.mul h2).contDiffAt
  obtain ⟨_, hq1_pos, hq1_or, hq1_L, _⟩ := bachelier_skewed_witness y
  set q1 : ℝ → ℝ := fun u ↦ 1 + (1 / 8 : ℝ) * Real.arctan u
  have hq_slice : (fun u ↦ q (u, 1)) = fun u ↦ (1 / 2 : ℝ) * q1 u := by
    ext u
    dsimp [q, q1]
    ring
  have hq_pos : 0 < q (y, 1) := by
    change 0 < (fun u ↦ q (u, 1)) y
    rw [hq_slice]
    positivity
  have hderiv_slice : deriv (fun u ↦ q (u, 1)) y = (1 / 2 : ℝ) * deriv q1 y := by
    rw [hq_slice]
    exact deriv_const_mul_field (1 / 2 : ℝ)
  have horient : 0 < q (y, 1) - y * deriv (fun u ↦ q (u, 1)) y := by
    have hq_val : q (y, 1) = (1 / 2 : ℝ) * q1 y := congrFun hq_slice y
    have hval : q (y, 1) - y * deriv (fun u ↦ q (u, 1)) y =
        (1 / 2 : ℝ) * (q1 y - y * deriv q1 y) := by
      rw [hq_val, hderiv_slice]
      ring
    rw [hval]
    positivity
  have hLq_neg : bachelierLinearOp (fun u ↦ q (u, 1)) y < 0 := by
    rw [hq_slice, bachelierLinearOp_smul (1 / 2 : ℝ) q1 y]
    linarith
  have hqt_neg : deriv (fun τ ↦ q (y, τ)) 1 < 0 := by
    have hpow : HasDerivAt (fun τ : ℝ ↦ 1 + τ ^ 2) (2 * (1 : ℝ)) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).const_add 1
    have hinv : HasDerivAt (fun τ : ℝ ↦ (1 + τ ^ 2)⁻¹)
        (-(2 * (1 : ℝ)) / (1 + (1 : ℝ) ^ 2) ^ 2) 1 :=
      hpow.inv (by norm_num)
    have hmul : HasDerivAt (fun τ : ℝ ↦ q1 y * (1 + τ ^ 2)⁻¹)
        (q1 y * (-(2 * (1 : ℝ)) / (1 + (1 : ℝ) ^ 2) ^ 2)) 1 :=
      hinv.const_mul (q1 y)
    have hfun : (fun τ ↦ q (y, τ)) = fun τ ↦ q1 y * (1 + τ ^ 2)⁻¹ := rfl
    rw [hfun, hmul.deriv]
    have hneg_val : -(2 * (1 : ℝ)) / (1 + (1 : ℝ) ^ 2) ^ 2 = -(1 / 2 : ℝ) := by norm_num
    rw [hneg_val]
    linarith
  obtain ⟨hv_c2, hv_pos, ha_pos, hb_pos, hbf_pos, _⟩ := black_skewed_witness k
  have hv_t_diff : DifferentiableAt ℝ (fun τ ↦ v (k, τ)) 0 := by
    have hpoly : ContDiff ℝ 1 (fun τ : ℝ ↦
        ((1 / 2 : ℝ) + (1 / 16 : ℝ) * Real.arctan k) * (1 + τ ^ 2)) :=
      contDiff_const.mul (contDiff_const.add (contDiff_id.pow 2))
    exact hpoly.differentiable (by decide) 0
  have hv_slice : (fun u ↦ v (u, 0)) = fun u ↦ (1 / 2 : ℝ) + (1 / 16 : ℝ) * Real.arctan u := by
    ext u
    dsimp [v]
    ring
  have hv_pos0 : 0 < v (k, 0) := by
    change 0 < (fun u ↦ v (u, 0)) k
    rw [hv_slice]
    exact hv_pos
  rw [hv_slice]
  exact ⟨hq_c2, hq_pos, horient, hLq_neg, hqt_neg, hv_c2, hv_t_diff, hv_pos0,
    ha_pos, hb_pos, hbf_pos⟩

end Papers.arxiv_2609_14212

end
