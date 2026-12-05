module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shane Farnsworth, Felix Finster, Claudio F.
   Paganini, Tejinder P. Singh, "Causal Fermion Systems, Non-Commutative Geometry and
   Generalized Trace Dynamics", arXiv:2603.05018, https://arxiv.org/abs/2603.05018, DOI:
   https://doi.org/10.22323/1.509.0253. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Classical Bateman Oscillator and Normal-Mode Ghost Signature

* The time-independent Bateman Lagrangian
  `L_Bateman(x, y, ẋ, ẏ) = ẋ ẏ + (γ/2)(x ẏ - ẋ y) - k x y`.
* Exact equivalence between stationarity of the action (`TauCeti.IsActionStationary`) and the
  damped/amplified pair of Euler–Lagrange equations `ẍ + γ ẋ + k x = 0` and
  `ÿ - γ ẏ + k y = 0`, together with the free limit `γ = 0 = k`.
* Exact evaluation and conservation of the total Bateman Hamiltonian `E = ẋ ẏ + k x y`
  (independent of `γ`), witnessed by an explicit damped/amplified trajectory (`γ = 1, k = 0`).
* Normal-mode transformation `q_± = (x ± y) / √2` for `γ = 0`, reproducing the indefinite
  kinetic/potential form `(1/2)(q̇_+² - q̇_-²) - (k/2)(q_+² - q_-²)`, decoupled harmonic equations
  `q̈_± + k q_± = 0`, and ghost-mode indefiniteness.

All declarations are verified under standard Lean axioms.

## Source correspondence

* `tracedynamics.tex:814-831`: `classicalBatemanL`,
  `contDiff_classicalBatemanL`, `classicalBateman_isActionStationary_iff`,
  `classicalBatemanL_free`, `classicalBateman_free_isActionStationary_iff`,
  `classicalBateman_energy_eq`, `classicalBateman_energy_conserved`,
  `classicalBateman_damped_amplified_witness`
* `tracedynamics.tex:832-839`: `batemanNormalPlus`, `batemanNormalMinus`,
  `classicalBatemanL_normalModes`, `classicalBateman_normalModes_eom`,
  `classicalBateman_kinetic_indefinite`

## Formalization Notes

None in this module (the Section 2.3.5 self-quadratic potential Case-1 erratum is formalized in
`MatrixBatemanOscillator.lean`).
-/

public section

open scoped ContDiff Interval Topology
open ContinuousLinearMap Filter Set

namespace Papers.arxiv_2603_05018

section ClassicalBatemanOscillator

/-- The **classical Bateman oscillator Lagrangian**
`L_Bateman(x, y, vx, vy) = vx * vy + (γ / 2) * (x * vy - vx * y) - k * x * y`
(`tracedynamics.tex:818-824`). -/
noncomputable def classicalBatemanL (γ k : ℝ) (_ : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  p.2.1 * p.2.2 + (γ / 2) * (p.1.1 * p.2.2 - p.2.1 * p.1.2) - k * p.1.1 * p.1.2

/-- Definitional formula for `classicalBatemanL`. -/
theorem classicalBatemanL_def (γ k t : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    classicalBatemanL γ k t p =
      p.2.1 * p.2.2 + (γ / 2) * (p.1.1 * p.2.2 - p.2.1 * p.1.2) - k * p.1.1 * p.1.2 := by
  rfl

/-- Coordinate evaluation formula for `classicalBatemanL`. -/
@[simp, grind =]
theorem classicalBatemanL_apply (γ k t x y vx vy : ℝ) :
    classicalBatemanL γ k t ((x, y), (vx, vy)) =
      vx * vy + (γ / 2) * (x * vy - vx * y) - k * x * y := by
  rfl

/-- `Function.uncurry (classicalBatemanL γ k)` is smooth (`ContDiff ℝ ∞`). -/
theorem contDiff_classicalBatemanL (γ k : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (classicalBatemanL γ k)) := by
  unfold Function.uncurry classicalBatemanL
  have h1 : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) × (ℝ × ℝ) ↦ z.2.1.1 :=
    contDiff_fst.comp (contDiff_fst.comp contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) × (ℝ × ℝ) ↦ z.2.1.2 :=
    contDiff_snd.comp (contDiff_fst.comp contDiff_snd)
  have h3 : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) × (ℝ × ℝ) ↦ z.2.2.1 :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have h4 : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) × (ℝ × ℝ) ↦ z.2.2.2 :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  exact ((h3.mul h4).add (contDiff_const.mul ((h1.mul h4).sub (h3.mul h2)))).sub
    ((contDiff_const.mul h1).mul h2)

/-- Explicit velocity Fréchet derivative of `classicalBatemanL γ k`. -/
theorem hasFDerivAt_classicalBatemanL_vel (γ k t : ℝ) (q v : ℝ × ℝ) :
    HasFDerivAt (fun u : ℝ × ℝ ↦ classicalBatemanL γ k t (q, u))
      ((v.2 - (γ / 2) * q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (v.1 + (γ / 2) * q.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) v := by
  have h1 : HasFDerivAt (fun u : ℝ × ℝ ↦ u.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) v :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun u : ℝ × ℝ ↦ u.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) v :=
    hasFDerivAt_snd
  have hraw := ((h1.mul h2).add
    (((hasFDerivAt_const q.1 v).mul h2).sub (h1.mul (hasFDerivAt_const q.2 v)) |>.const_mul
      (γ / 2))).sub (hasFDerivAt_const (k * q.1 * q.2) v)
  refine hraw.congr_fderiv ?_
  ext <;> simp [sub_eq_add_neg]

/-- Value of `fderiv ℝ (fun u ↦ classicalBatemanL γ k t (q, u)) v`. -/
theorem fderiv_classicalBatemanL_vel (γ k t : ℝ) (q v : ℝ × ℝ) :
    fderiv ℝ (fun u ↦ classicalBatemanL γ k t (q, u)) v =
      (v.2 - (γ / 2) * q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (v.1 + (γ / 2) * q.1) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
  (hasFDerivAt_classicalBatemanL_vel γ k t q v).fderiv

/-- Explicit position Fréchet derivative of `classicalBatemanL γ k`. -/
theorem hasFDerivAt_classicalBatemanL_pos (γ k t : ℝ) (q v : ℝ × ℝ) :
    HasFDerivAt (fun y : ℝ × ℝ ↦ classicalBatemanL γ k t (y, v))
      (((γ / 2) * v.2 - k * q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-((γ / 2) * v.1) - k * q.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  have h1 : HasFDerivAt (fun y : ℝ × ℝ ↦ y.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : ℝ × ℝ ↦ y.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    hasFDerivAt_snd
  have hraw := ((hasFDerivAt_const (v.1 * v.2) q).add
    (((h1.mul (hasFDerivAt_const v.2 q)).sub ((hasFDerivAt_const v.1 q).mul h2)).const_mul
      (γ / 2))).sub ((h1.const_mul k).mul h2)
  refine hraw.congr_fderiv ?_
  ext <;> simp [mul_comm]

/-- Value of `fderiv ℝ (fun y ↦ classicalBatemanL γ k t (y, v)) q`. -/
theorem fderiv_classicalBatemanL_pos (γ k t : ℝ) (q v : ℝ × ℝ) :
    fderiv ℝ (fun y : ℝ × ℝ ↦ classicalBatemanL γ k t (y, v)) q =
      ((γ / 2) * v.2 - k * q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-((γ / 2) * v.1) - k * q.1) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
  (hasFDerivAt_classicalBatemanL_pos γ k t q v).fderiv

private theorem hasDerivAt_pairCLM {a b : ℝ → ℝ} {a' b' t : ℝ} :
    HasDerivAt (fun s ↦ a s • ContinuousLinearMap.fst ℝ ℝ ℝ +
        b s • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (a' • ContinuousLinearMap.fst ℝ ℝ ℝ + b' • ContinuousLinearMap.snd ℝ ℝ ℝ) t ↔
      HasDerivAt a a' t ∧ HasDerivAt b b' t := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa using h.clm_apply (hasDerivAt_const t ((1 : ℝ), (0 : ℝ)))
    · simpa using h.clm_apply (hasDerivAt_const t ((0 : ℝ), (1 : ℝ)))
  · rintro ⟨ha, hb⟩
    exact (ha.smul_const _).add (hb.smul_const _)

private theorem hasDerivAt_pair {x y : ℝ → ℝ} {x' y' t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s ↦ (x s, y s)) (x', y') t := by
  rw [hasDerivAt_iff_hasFDerivAt] at hx hy ⊢
  refine (hx.prodMk hy).congr_fderiv ?_
  ext <;> simp

private theorem deriv_prod_fst {x y : ℝ → ℝ} {t : ℝ}
    (hx : DifferentiableAt ℝ x t) (hy : DifferentiableAt ℝ y t) :
    deriv (fun s ↦ (x s, y s)) t = (deriv x t, deriv y t) :=
  (hasDerivAt_pair hx.hasDerivAt hy.hasDerivAt).deriv

/-- **Hamilton's principle for the classical Bateman oscillator**
(`tracedynamics.tex:825-829`): for `2 ≤ n ≤ ∞`, a `C^n` pair
`(x, y)` is a stationary point of the Bateman action on `[a, b]` if and only if
`ẍ + γ ẋ + k x = 0` and `ÿ - γ ẏ + k y = 0` everywhere on `uIoo a b`. -/
theorem classicalBateman_isActionStationary_iff {γ k : ℝ} {n : WithTop ℕ∞} (hn : 2 ≤ n)
    (hn' : n ≤ ∞) {x y : ℝ → ℝ} {a b : ℝ}
    (hx : ∀ t ∈ [[a, b]], ContDiffAt ℝ n x t) (hy : ∀ t ∈ [[a, b]], ContDiffAt ℝ n y t) :
    TauCeti.IsActionStationary n (classicalBatemanL γ k) (fun t ↦ (x t, y t)) a b ↔
      ∀ t ∈ uIoo a b,
        deriv (deriv x) t + γ * deriv x t + k * x t = 0 ∧
          deriv (deriv y) t - γ * deriv y t + k * y t = 0 := by
  let q : ℝ → ℝ × ℝ := fun t ↦ (x t, y t)
  have hq : ∀ t ∈ [[a, b]], ContDiffAt ℝ n q t := fun t ht ↦ (hx t ht).prodMk (hy t ht)
  have hL : ∀ t ∈ [[a, b]],
      ContDiffAt ℝ 2 (Function.uncurry (classicalBatemanL γ k)) (t, (q t, deriv q t)) :=
    fun t _ ↦ ((contDiff_classicalBatemanL γ k).of_le (by simp)).contDiffAt
  rw [TauCeti.isActionStationary_iff_eulerLagrange hn hn' hq hL]
  refine forall₂_congr fun t ht ↦ ?_
  have htI : t ∈ [[a, b]] := uIoo_subset_uIcc_self ht
  have hx2 : ContDiffAt ℝ 2 x t := (hx t htI).of_le hn
  have hy2 : ContDiffAt ℝ 2 y t := (hy t htI).of_le hn
  have hx1 : DifferentiableAt ℝ x t := hx2.differentiableAt (by norm_num)
  have hy1 : DifferentiableAt ℝ y t := hy2.differentiableAt (by norm_num)
  have hdx1 : DifferentiableAt ℝ (deriv x) t :=
    (hx2.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hdy1 : DifferentiableAt ℝ (deriv y) t :=
    (hy2.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hfun : (fun s ↦ fderiv ℝ (fun u ↦ classicalBatemanL γ k s (q s, u)) (deriv q s)) =
      fun s ↦ ((deriv q s).2 - (γ / 2) * y s) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((deriv q s).1 + (γ / 2) * x s) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    funext s
    rw [fderiv_classicalBatemanL_vel]
  have hrhs : fderiv ℝ (fun w ↦ classicalBatemanL γ k t (w, deriv q t)) (q t) =
      ((γ / 2) * deriv y t - k * y t) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-((γ / 2) * deriv x t) - k * x t) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    rw [fderiv_classicalBatemanL_pos, deriv_prod_fst hx1 hy1]
  rw [hfun, hrhs, hasDerivAt_pairCLM]
  have hfst_eq : (fun s ↦ (deriv q s).1) =ᶠ[𝓝 t] deriv x := by
    filter_upwards [(hx2.eventually (by norm_num)).and (hy2.eventually (by norm_num))] with s hs
    have hxs : DifferentiableAt ℝ x s := hs.1.differentiableAt (by norm_num)
    have hys : DifferentiableAt ℝ y s := hs.2.differentiableAt (by norm_num)
    exact congrArg Prod.fst (deriv_prod_fst hxs hys)
  have hsnd_eq : (fun s ↦ (deriv q s).2) =ᶠ[𝓝 t] deriv y := by
    filter_upwards [(hx2.eventually (by norm_num)).and (hy2.eventually (by norm_num))] with s hs
    have hxs : DifferentiableAt ℝ x s := hs.1.differentiableAt (by norm_num)
    have hys : DifferentiableAt ℝ y s := hs.2.differentiableAt (by norm_num)
    exact congrArg Prod.snd (deriv_prod_fst hxs hys)
  have heq1 : (fun s ↦ (deriv q s).2 - (γ / 2) * y s) =ᶠ[𝓝 t]
      (fun s ↦ deriv y s - (γ / 2) * y s) :=
    hsnd_eq.mono fun s hs ↦ by simp [hs]
  have heq2 : (fun s ↦ (deriv q s).1 + (γ / 2) * x s) =ᶠ[𝓝 t]
      (fun s ↦ deriv x s + (γ / 2) * x s) :=
    hfst_eq.mono fun s hs ↦ by simp [hs]
  rw [heq1.hasDerivAt_iff, heq2.hasDerivAt_iff]
  have hdy_sub : HasDerivAt (fun s ↦ deriv y s - (γ / 2) * y s)
      (deriv (deriv y) t - (γ / 2) * deriv y t) t :=
    hdy1.hasDerivAt.sub (hy1.hasDerivAt.const_mul (γ / 2))
  have hdx_add : HasDerivAt (fun s ↦ deriv x s + (γ / 2) * x s)
      (deriv (deriv x) t + (γ / 2) * deriv x t) t :=
    hdx1.hasDerivAt.add (hx1.hasDerivAt.const_mul (γ / 2))
  constructor
  · rintro ⟨hy_d, hx_d⟩
    have h1 := hdx_add.unique hx_d
    have h2 := hdy_sub.unique hy_d
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx_ode, hy_ode⟩
    refine ⟨?_, ?_⟩
    · convert hdy_sub using 1
      linarith
    · convert hdx_add using 1
      linarith

/-- Free Bateman limit (`γ = 0, k = 0`, `tracedynamics.tex:830`): `L = ẋ ẏ`. -/
theorem classicalBatemanL_free (t x y vx vy : ℝ) :
    classicalBatemanL 0 0 t ((x, y), (vx, vy)) = vx * vy := by
  simp [classicalBatemanL_apply]

/-- In the free limit `γ = 0, k = 0`, stationary trajectories satisfy `ẍ = 0` and `ÿ = 0`
(`tracedynamics.tex:830`). -/
theorem classicalBateman_free_isActionStationary_iff {n : WithTop ℕ∞} (hn : 2 ≤ n) (hn' : n ≤ ∞)
    {x y : ℝ → ℝ} {a b : ℝ}
    (hx : ∀ t ∈ [[a, b]], ContDiffAt ℝ n x t) (hy : ∀ t ∈ [[a, b]], ContDiffAt ℝ n y t) :
    TauCeti.IsActionStationary n (classicalBatemanL 0 0) (fun t ↦ (x t, y t)) a b ↔
      ∀ t ∈ uIoo a b, deriv (deriv x) t = 0 ∧ deriv (deriv y) t = 0 := by
  rw [classicalBateman_isActionStationary_iff hn hn' hx hy]
  simp

/-- The Legendre energy of `classicalBatemanL γ k` equals `vx * vy + k * x * y` (the damping
parameter `γ` cancels identically). -/
theorem classicalBateman_energy_eq (γ k t : ℝ) (x y vx vy : ℝ) :
    fderiv ℝ (fun u ↦ classicalBatemanL γ k t ((x, y), u)) (vx, vy) (vx, vy) -
        classicalBatemanL γ k t ((x, y), (vx, vy)) =
      vx * vy + k * x * y := by
  rw [fderiv_classicalBatemanL_vel]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, classicalBatemanL_apply]
  ring

/-- **Conservation of the classical Bateman Hamiltonian** (`E = ẋ ẏ + k x y`): along any `C²`
solution of the Bateman Euler–Lagrange equations, `ẋ(t) ẏ(t) + k x(t) y(t)` is constant in time.
-/
theorem classicalBateman_energy_conserved {γ k : ℝ} {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (hx_ode : ∀ t : ℝ, deriv (deriv x) t + γ * deriv x t + k * x t = 0)
    (hy_ode : ∀ t : ℝ, deriv (deriv y) t - γ * deriv y t + k * y t = 0)
    (s t : ℝ) :
    deriv x s * deriv y s + k * x s * y s = deriv x t * deriv y t + k * x t * y t := by
  let q : ℝ → ℝ × ℝ := fun r ↦ (x r, y r)
  let v : ℝ → ℝ × ℝ := fun r ↦ (deriv x r, deriv y r)
  have hq : ∀ r, HasDerivAt q (v r) r := fun r ↦
    hasDerivAt_pair
      ((hx.differentiable (by norm_num)).differentiableAt.hasDerivAt)
      ((hy.differentiable (by norm_num)).differentiableAt.hasDerivAt)
  have hdx : ∀ r, DifferentiableAt ℝ (deriv x) r := fun r ↦
    ((hx.contDiffAt.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero)
  have hdy : ∀ r, DifferentiableAt ℝ (deriv y) r := fun r ↦
    ((hy.contDiffAt.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero)
  have hv : ∀ r, DifferentiableAt ℝ v r := fun r ↦ (hdx r).prodMk (hdy r)
  have hL : ∀ r, DifferentiableAt ℝ (classicalBatemanL γ k 0) (q r, v r) := fun r ↦
    ((contDiff_classicalBatemanL γ k).comp
      ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)).differentiable
      (by simp) |>.differentiableAt
  have hEL : ∀ r,
      HasDerivAt (fun r' ↦ fderiv ℝ (fun u ↦ classicalBatemanL γ k 0 (q r', u)) (v r'))
        (fderiv ℝ (fun w ↦ classicalBatemanL γ k 0 (w, v r)) (q r)) r := by
    intro r
    have hfun : (fun r' ↦ fderiv ℝ (fun u ↦ classicalBatemanL γ k 0 (q r', u)) (v r')) =
        fun r' ↦ (deriv y r' - (γ / 2) * y r') • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (deriv x r' + (γ / 2) * x r') • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      funext r'
      rw [fderiv_classicalBatemanL_vel]
    rw [hfun, fderiv_classicalBatemanL_pos, hasDerivAt_pairCLM]
    refine ⟨?_, ?_⟩
    · convert (hdy r).hasDerivAt.sub
        (((hy.differentiable (by norm_num)).differentiableAt.hasDerivAt).const_mul (γ / 2))
        using 1
      dsimp only [q, v]
      linarith [hy_ode r]
    · convert (hdx r).hasDerivAt.add
        (((hx.differentiable (by norm_num)).differentiableAt.hasDerivAt).const_mul (γ / 2))
        using 1
      dsimp only [q, v]
      linarith [hx_ode r]
  have hcons := TauCeti.energy_eq_of_eulerLagrange hq hEL hL hv s t
  simpa only [q, v, classicalBateman_energy_eq] using hcons

/-- Explicit damped/amplified non-vacuity witness for `classicalBateman_isActionStationary_iff`
(`γ = 1, k = 0`): `(x(t), y(t)) = (e^{-t}, e^t)` is stationary on `[0, 1]`, satisfies
`ẍ + ẋ = 0`, `ÿ - ẏ = 0`, and has conserved nonzero energy `ẋ ẏ = -1`. -/
theorem classicalBateman_damped_amplified_witness :
    let x : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let y : ℝ → ℝ := fun t ↦ Real.exp t
    TauCeti.IsActionStationary ∞ (classicalBatemanL 1 0) (fun t ↦ (x t, y t)) 0 1 ∧
      (∀ t : ℝ, deriv (deriv x) t + 1 * deriv x t + 0 * x t = 0) ∧
      (∀ t : ℝ, deriv (deriv y) t - 1 * deriv y t + 0 * y t = 0) ∧
      (∀ t : ℝ, deriv x t * deriv y t + 0 * x t * y t = -1) := by
  let x : ℝ → ℝ := fun t ↦ Real.exp (-t)
  let y : ℝ → ℝ := fun t ↦ Real.exp t
  have hx_smooth : ContDiff ℝ ∞ x := Real.contDiff_exp.comp contDiff_neg
  have hy_smooth : ContDiff ℝ ∞ y := Real.contDiff_exp
  have hdx : ∀ t : ℝ, deriv x t = -Real.exp (-t) := fun t ↦ by
    have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    rw [mul_neg, mul_one] at h
    exact h.deriv
  have hdy : ∀ t : ℝ, deriv y t = Real.exp t := fun t ↦ (Real.hasDerivAt_exp t).deriv
  have hddx : ∀ t : ℝ, deriv (deriv x) t = Real.exp (-t) := fun t ↦ by
    rw [show deriv x = fun s ↦ -Real.exp (-s) from funext hdx]
    have h := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).neg
    rw [mul_neg, mul_one, neg_neg] at h
    exact h.deriv
  have hddy : ∀ t : ℝ, deriv (deriv y) t = Real.exp t := fun t ↦ by
    rw [show deriv y = fun s ↦ Real.exp s from funext hdy]
    exact (Real.hasDerivAt_exp t).deriv
  refine ⟨(classicalBateman_isActionStationary_iff (n := ∞) (by simp) le_rfl
    (fun t _ ↦ hx_smooth.contDiffAt) (fun t _ ↦ hy_smooth.contDiffAt)).mpr fun t _ ↦ ?_,
    fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · constructor
    · rw [hddx t, hdx t]; ring
    · rw [hddy t, hdy t]; ring
  · rw [hddx t, hdx t]; ring
  · rw [hddy t, hdy t]; ring
  · rw [hdx t, hdy t, zero_mul, zero_mul, add_zero, neg_mul, ← Real.exp_add]
    simp

end ClassicalBatemanOscillator

section ClassicalNormalModes

/-- Symmetric normal mode `q₊ = (x + y) / √2` (`tracedynamics.tex:833`). -/
noncomputable def batemanNormalPlus (x y : ℝ) : ℝ :=
  (x + y) / Real.sqrt 2

/-- Antisymmetric (ghost) normal mode `q₋ = (x - y) / √2` (`tracedynamics.tex:833`). -/
noncomputable def batemanNormalMinus (x y : ℝ) : ℝ :=
  (x - y) / Real.sqrt 2

/-- Definitional formula for `batemanNormalPlus`. -/
theorem batemanNormalPlus_def (x y : ℝ) :
    batemanNormalPlus x y = (x + y) / Real.sqrt 2 := by rfl

/-- Definitional formula for `batemanNormalMinus`. -/
theorem batemanNormalMinus_def (x y : ℝ) :
    batemanNormalMinus x y = (x - y) / Real.sqrt 2 := by rfl

/-- For `γ = 0`, the classical Bateman Lagrangian takes the diagonal indefinite normal-mode form
`L = (1 / 2) * (v₊² - v₋²) - (k / 2) * (q₊² - q₋²)` (`tracedynamics.tex:834-836`). -/
theorem classicalBatemanL_normalModes (k t x y vx vy : ℝ) :
    classicalBatemanL 0 k t ((x, y), (vx, vy)) =
      (1 / 2) * (batemanNormalPlus vx vy ^ 2 - batemanNormalMinus vx vy ^ 2) -
        (k / 2) * (batemanNormalPlus x y ^ 2 - batemanNormalMinus x y ^ 2) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [classicalBatemanL_apply, batemanNormalPlus_def, batemanNormalMinus_def]
  field_simp
  rw [hs2]
  ring

/-- When `γ = 0`, any stationary trajectory `(x, y)` yields decoupled harmonic normal-mode
equations `q̈₊ + k q₊ = 0` and `q̈₋ + k q₋ = 0` (`tracedynamics.tex:837`). -/
theorem classicalBateman_normalModes_eom {k : ℝ} {x y : ℝ → ℝ} {a b : ℝ}
    (hx : ∀ t ∈ [[a, b]], ContDiffAt ℝ 2 x t) (hy : ∀ t ∈ [[a, b]], ContDiffAt ℝ 2 y t)
    (hstat : TauCeti.IsActionStationary 2 (classicalBatemanL 0 k) (fun t ↦ (x t, y t)) a b)
    {t : ℝ} (ht : t ∈ uIoo a b) :
    deriv (deriv (fun s ↦ batemanNormalPlus (x s) (y s))) t +
        k * batemanNormalPlus (x t) (y t) = 0 ∧
      deriv (deriv (fun s ↦ batemanNormalMinus (x s) (y s))) t +
        k * batemanNormalMinus (x t) (y t) = 0 := by
  have heom := (classicalBateman_isActionStationary_iff le_rfl (by simp) hx hy).mp hstat t ht
  simp only [zero_mul, add_zero, sub_zero] at heom
  have hsub : ∀ s ∈ uIoo a b, ContDiffAt ℝ 2 x s ∧ ContDiffAt ℝ 2 y s := fun s hs ↦
    ⟨hx s (uIoo_subset_uIcc_self hs), hy s (uIoo_subset_uIcc_self hs)⟩
  have hx1 : ∀ s ∈ uIoo a b, DifferentiableAt ℝ x s := fun s hs ↦
    (hsub s hs).1.differentiableAt (by norm_num)
  have hy1 : ∀ s ∈ uIoo a b, DifferentiableAt ℝ y s := fun s hs ↦
    (hsub s hs).2.differentiableAt (by norm_num)
  have hdx1 : DifferentiableAt ℝ (deriv x) t :=
    ((hsub t ht).1.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hdy1 : DifferentiableAt ℝ (deriv y) t :=
    ((hsub t ht).2.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hnhds : uIoo a b ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have hd_plus : deriv (fun s ↦ batemanNormalPlus (x s) (y s)) =ᶠ[𝓝 t]
      fun s ↦ (deriv x s + deriv y s) / Real.sqrt 2 := by
    filter_upwards [hnhds] with s hs
    have hd := ((hx1 s hs).hasDerivAt.add (hy1 s hs).hasDerivAt).div_const (Real.sqrt 2)
    exact hd.deriv
  have hd_minus : deriv (fun s ↦ batemanNormalMinus (x s) (y s)) =ᶠ[𝓝 t]
      fun s ↦ (deriv x s - deriv y s) / Real.sqrt 2 := by
    filter_upwards [hnhds] with s hs
    have hd := ((hx1 s hs).hasDerivAt.sub (hy1 s hs).hasDerivAt).div_const (Real.sqrt 2)
    exact hd.deriv
  have hdd_plus : deriv (deriv (fun s ↦ batemanNormalPlus (x s) (y s))) t =
      (deriv (deriv x) t + deriv (deriv y) t) / Real.sqrt 2 := by
    rw [hd_plus.deriv_eq]
    exact ((hdx1.hasDerivAt.add hdy1.hasDerivAt).div_const (Real.sqrt 2)).deriv
  have hdd_minus : deriv (deriv (fun s ↦ batemanNormalMinus (x s) (y s))) t =
      (deriv (deriv x) t - deriv (deriv y) t) / Real.sqrt 2 := by
    rw [hd_minus.deriv_eq]
    exact ((hdx1.hasDerivAt.sub hdy1.hasDerivAt).div_const (Real.sqrt 2)).deriv
  rw [hdd_plus, hdd_minus, batemanNormalPlus_def, batemanNormalMinus_def]
  constructor
  · linear_combination (heom.1 + heom.2) / Real.sqrt 2
  · linear_combination (heom.1 - heom.2) / Real.sqrt 2

/-- The classical Bateman kinetic form `(1/2)(v₊² - v₋²)` is indefinite (`+1/2` on the symmetric
direction and `-1/2` on the ghost direction, `tracedynamics.tex:838-839`). -/
theorem classicalBateman_kinetic_indefinite :
    let K : ℝ × ℝ → ℝ := fun v ↦ (1 / 2) * (v.1 ^ 2 - v.2 ^ 2)
    0 < K (1, 0) ∧ K (0, 1) < 0 := by
  norm_num

end ClassicalNormalModes

end Papers.arxiv_2603_05018

end
