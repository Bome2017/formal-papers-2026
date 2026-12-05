module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Rivas, "Physical properties of
   elementary particles: Inertia and Interaction", arXiv:2603.08456 (v1),
   https://arxiv.org/abs/2603.08456. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Free Spinning Particle Kinematics and Constants of Motion

Formalizes Section 1 (Poincaré non-homogeneity of two-point boundary variables) and the first half
of Section 2 (conjugate momenta, fourth-order Euler-Lagrange momentum conservation, Hamiltonian,
total angular momentum, spin with respect to the center of charge, and kinematical momentum) of
Martín Rivas, *Physical properties of elementary particles: Inertia and Interaction*
(`arXiv:2603.08456v1`).

## Main declarations
- `Papers.«arxiv-2603.08456».lorentzFactor`: relativistic Lorentz factor
  $\gamma(v) = (1 - v^2 / c^2)^{-1/2}$.
- `Papers.«arxiv-2603.08456».twoPoint_not_translation_transitive`: two-point spatial
  configurations $(t, \mathbf{r}_1, \mathbf{r}_2)$ do not form a homogeneous space under
  space-time translations.
- `Papers.«arxiv-2603.08456».canonicalMomentum`: canonical linear momentum
  $\mathbf{p} = \partial L_0 / \partial \mathbf{u} - d(\partial L_0 / \partial \mathbf{a})/dt$.
- `Papers.«arxiv-2603.08456».hamiltonian`: free Hamiltonian
  $H = \mathbf{p}\cdot\mathbf{u} + \mathbf{U}\cdot\mathbf{a} +
  \mathbf{W}\cdot\boldsymbol{\omega} - L_0$.
- `Papers.«arxiv-2603.08456».ccSpin` & `Papers.«arxiv-2603.08456».totalAngularMomentum`:
  center-of-charge spin $\mathbf{S} = \mathbf{u} \times \mathbf{U} + \mathbf{W}$ and total angular
  momentum $\mathbf{J} = \mathbf{r} \times \mathbf{p} + \mathbf{S}$.
- `Papers.«arxiv-2603.08456».kinematicalMomentum`: Poincaré boost generator
  $\mathbf{K} = (H / c^2)\mathbf{r} - t\mathbf{p} - (1 / c^2)(\mathbf{S} \times \mathbf{u})$.
- `Papers.«arxiv-2603.08456».linearMomentum_deriv_eq_zero`,
  `Papers.«arxiv-2603.08456».hamiltonian_deriv_eq_zero`, and
  `Papers.«arxiv-2603.08456».totalAngularMomentum_deriv_eq_zero`: conservation of linear
  momentum, energy, and total angular momentum along free Euler-Lagrange trajectories.

## Source correspondence
- `inertia2.tex:54-63`: Poincaré homogeneous-space boundary manifold and two-point exclusion.
- `inertia2.tex:70-81` (`\label{p}`): fourth-order Euler-Lagrange equation and conserved momentum.
- `inertia2.tex:82-100` (`\label{H}`): orientation Euler-Lagrange equation and conserved
  Hamiltonian.
- `inertia2.tex:101-117` (`\label{spin}`, `\label{K}`): total angular momentum, CC spin, and
  kinematical momentum.
-/

public section

namespace Papers.arxiv_2603_08456

open Matrix

/-- Shorthand for three-dimensional Euclidean coordinate vectors `Fin 3 → ℝ`. -/
abbrev Vec3 := Fin 3 → ℝ

/-- Relativistic Lorentz factor $\gamma(v) = (1 - v^2 / c^2)^{-1/2}$ parametrized by speed squared
`vSq` and light speed `c`. -/
noncomputable def lorentzFactor (c vSq : ℝ) : ℝ :=
  (1 - vSq / c ^ 2) ^ (-(1 : ℝ) / 2)

theorem lorentzFactor_def (c vSq : ℝ) :
    lorentzFactor c vSq = (1 - vSq / c ^ 2) ^ (-(1 : ℝ) / 2) := by
  unfold lorentzFactor; rfl

/-- Positivity of `lorentzFactor c vSq` in the subluminal regime `vSq < c ^ 2` for `c ≠ 0`. -/
theorem lorentzFactor_pos {c vSq : ℝ} (hc : c ≠ 0) (hv : vSq < c ^ 2) :
    0 < lorentzFactor c vSq := by
  rw [lorentzFactor_def]
  apply Real.rpow_pos_of_pos
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hlt : vSq / c ^ 2 < 1 := (div_lt_one hc2).2 hv
  linarith

/-- Square of the Lorentz factor: $\gamma(v)^2 = (1 - v^2 / c^2)^{-1}$ for `vSq < c ^ 2`. -/
theorem lorentzFactor_sq {c vSq : ℝ} (hc : c ≠ 0) (hv : vSq < c ^ 2) :
    lorentzFactor c vSq ^ 2 = (1 - vSq / c ^ 2)⁻¹ := by
  rw [lorentzFactor_def]
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hpos : 0 < 1 - vSq / c ^ 2 := by
    have hlt : vSq / c ^ 2 < 1 := (div_lt_one hc2).2 hv
    linarith
  rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hpos)]
  norm_num [Real.rpow_neg_one]

/-- Key algebraic identity $1 + \gamma(v)^2 (v^2 / c^2) = \gamma(v)^2$ for subluminal speeds. -/
theorem one_add_lorentzFactor_sq_mul_div {c vSq : ℝ} (hc : c ≠ 0) (hv : vSq < c ^ 2) :
    1 + lorentzFactor c vSq ^ 2 * (vSq / c ^ 2) = lorentzFactor c vSq ^ 2 := by
  rw [lorentzFactor_sq hc hv]
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hne : 1 - vSq / c ^ 2 ≠ 0 := by
    have hlt : vSq / c ^ 2 < 1 := (div_lt_one hc2).2 hv
    linarith
  field_simp [hne]
  ring

/-- Two-point space-time configurations $(t, \mathbf{r}_1, \mathbf{r}_2)$ cannot be mapped
transitively onto one another by space-time translations $(t_0, \mathbf{d}) \in \mathbb{R} \times
\mathbb{R}^3$, because translations preserve the relative displacement
$\mathbf{r}_2 - \mathbf{r}_1$. This formalizes the boundary-manifold obstruction in
`inertia2.tex:62`. -/
theorem twoPoint_not_translation_transitive :
    ¬ ∀ (x y : ℝ × Vec3 × Vec3),
      ∃ (t₀ : ℝ) (d : Vec3),
        (x.1 + t₀, x.2.1 + d, x.2.2 + d) = y := by
  intro h
  obtain ⟨_, d, hd⟩ := h ⟨0, 0, 0⟩ ⟨0, 0, ![1, 0, 0]⟩
  have h1 : (0 : Vec3) + d = 0 := (Prod.mk.inj (Prod.mk.inj hd).2).1
  have h2 : (0 : Vec3) + d = ![1, 0, 0] := (Prod.mk.inj (Prod.mk.inj hd).2).2
  rw [zero_add] at h1 h2
  have h0 : (0 : ℝ) = 1 := by
    have := congr_fun (h1.symm.trans h2) 0
    simp at this
  norm_num at h0

/-- Canonical linear momentum $\mathbf{p} = \partial L_0 / \partial \mathbf{u} -
d(\partial L_0 / \partial \mathbf{a})/dt$ conjugate to the center-of-charge position $\mathbf{r}$
(`inertia2.tex:79`, equation `\label{p}`). -/
def canonicalMomentum (dLdu dUdt : Vec3) : Vec3 :=
  dLdu - dUdt

@[simp]
theorem canonicalMomentum_apply (dLdu dUdt : Vec3) (i : Fin 3) :
    canonicalMomentum dLdu dUdt i = dLdu i - dUdt i := by
  unfold canonicalMomentum; rfl

/-- Free Hamiltonian $H = \mathbf{p}\cdot\mathbf{u} + \mathbf{U}\cdot\mathbf{a} +
\mathbf{W}\cdot\boldsymbol{\omega} - L_0$ (`inertia2.tex:96`, equation `\label{H}`). -/
def hamiltonian (p u U a W omega : Vec3) (L₀ : ℝ) : ℝ :=
  p ⬝ᵥ u + U ⬝ᵥ a + W ⬝ᵥ omega - L₀

theorem hamiltonian_def (p u U a W omega : Vec3) (L₀ : ℝ) :
    hamiltonian p u U a W omega L₀ = p ⬝ᵥ u + U ⬝ᵥ a + W ⬝ᵥ omega - L₀ := by
  unfold hamiltonian; rfl

/-- Orbital angular momentum $\mathbf{L} = \mathbf{r} \times \mathbf{p}$ with respect to the
observer origin (`inertia2.tex:105`). -/
def orbitalAngularMomentum (r p : Vec3) : Vec3 :=
  r ⨯₃ p

@[simp]
theorem orbitalAngularMomentum_def (r p : Vec3) :
    orbitalAngularMomentum r p = r ⨯₃ p := by
  unfold orbitalAngularMomentum; rfl

/-- Spin $\mathbf{S} = \mathbf{u} \times \mathbf{U} + \mathbf{W}$ of the particle with respect to
the center of charge $\mathbf{r}$ (`inertia2.tex:107`, equation `\label{spin}`). -/
def ccSpin (u U W : Vec3) : Vec3 :=
  u ⨯₃ U + W

@[simp]
theorem ccSpin_def (u U W : Vec3) :
    ccSpin u U W = u ⨯₃ U + W := by
  unfold ccSpin; rfl

/-- Total angular momentum $\mathbf{J} = \mathbf{r} \times \mathbf{p} + \mathbf{u} \times
\mathbf{U} + \mathbf{W} = \mathbf{L} + \mathbf{S}$ (`inertia2.tex:103`). -/
def totalAngularMomentum (r p u U W : Vec3) : Vec3 :=
  orbitalAngularMomentum r p + ccSpin u U W

theorem totalAngularMomentum_def (r p u U W : Vec3) :
    totalAngularMomentum r p u U W = r ⨯₃ p + (u ⨯₃ U + W) := by
  unfold totalAngularMomentum orbitalAngularMomentum ccSpin; rfl

/-- Kinematical momentum $\mathbf{K} = (H / c^2)\mathbf{r} - t\mathbf{p} -
(1 / c^2)(\mathbf{S} \times \mathbf{u})$ associated with pure Lorentz boost invariance
(`inertia2.tex:115`, equation `\label{K}`). -/
noncomputable def kinematicalMomentum (c H t : ℝ) (r p S u : Vec3) : Vec3 :=
  (H / c ^ 2) • r - t • p - (1 / c ^ 2) • (S ⨯₃ u)

theorem kinematicalMomentum_def (c H t : ℝ) (r p S u : Vec3) :
    kinematicalMomentum c H t r p S u =
      (H / c ^ 2) • r - t • p - (1 / c ^ 2) • (S ⨯₃ u) := by
  unfold kinematicalMomentum; rfl

/-- Fourth-order Euler-Lagrange equation for the center of charge (`inertia2.tex:71-79`): when
the free Lagrangian has zero spatial gradient ($\partial L_0 / \partial \mathbf{r} = 0$), the
Euler-Lagrange condition $\partial L_0 / \partial \mathbf{r} -
d(\partial L_0 / \partial \mathbf{u})/dt + d^2(\partial L_0 / \partial \mathbf{a})/dt^2 = 0$ is
equivalent to conservation of the canonical linear momentum $d\mathbf{p}/dt = 0$. -/
theorem linearMomentum_deriv_eq_zero {dLdu dUdt : ℝ → Vec3} {t : ℝ}
    {ddLdu d2Udt : Vec3}
    (hdLdu : HasDerivAt dLdu ddLdu t)
    (hdUdt : HasDerivAt dUdt d2Udt t)
    (hEL : (0 : Vec3) - ddLdu + d2Udt = 0) :
    HasDerivAt (fun s ↦ canonicalMomentum (dLdu s) (dUdt s)) 0 t := by
  have hsub : HasDerivAt (fun s ↦ dLdu s - dUdt s) (ddLdu - d2Udt) t := hdLdu.sub hdUdt
  have hzero : ddLdu - d2Udt = 0 := by
    ext i
    have hi := congr_fun hEL i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hi ⊢
    linarith
  simpa [canonicalMomentum, hzero] using hsub

private lemma hasDerivAt_coord {f : ℝ → Vec3} {f' : Vec3} {t : ℝ}
    (hf : HasDerivAt f f' t) (i : Fin 3) :
    HasDerivAt (fun s ↦ f s i) (f' i) t :=
  hasDerivAt_pi.1 hf i

private lemma hasDerivAt_fin3 {f : ℝ → Vec3} {f' : Vec3} {t : ℝ}
    (h : ∀ i : Fin 3, HasDerivAt (fun s ↦ f s i) (f' i) t) :
    HasDerivAt f f' t :=
  hasDerivAt_pi.2 h

private lemma hasDerivAt_dotProduct {f g : ℝ → Vec3} {f' g' : Vec3} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s ⬝ᵥ g s) (f' ⬝ᵥ g t + f t ⬝ᵥ g') t := by
  have h0 : HasDerivAt (fun s ↦ f s 0 * g s 0) (f' 0 * g t 0 + f t 0 * g' 0) t :=
    (hasDerivAt_coord hf 0).mul (hasDerivAt_coord hg 0)
  have h1 : HasDerivAt (fun s ↦ f s 1 * g s 1) (f' 1 * g t 1 + f t 1 * g' 1) t :=
    (hasDerivAt_coord hf 1).mul (hasDerivAt_coord hg 1)
  have h2 : HasDerivAt (fun s ↦ f s 2 * g s 2) (f' 2 * g t 2 + f t 2 * g' 2) t :=
    (hasDerivAt_coord hf 2).mul (hasDerivAt_coord hg 2)
  have hsum := (h0.add h1).add h2
  have heq1 : (fun s ↦ f s ⬝ᵥ g s) =
      fun s ↦ f s 0 * g s 0 + f s 1 * g s 1 + f s 2 * g s 2 := by
    ext s; simp [dotProduct, Fin.sum_univ_three, add_assoc]
  have heq2 : f' ⬝ᵥ g t + f t ⬝ᵥ g' =
      (f' 0 * g t 0 + f t 0 * g' 0) + (f' 1 * g t 1 + f t 1 * g' 1) +
        (f' 2 * g t 2 + f t 2 * g' 2) := by
    simp [dotProduct, Fin.sum_univ_three]; ring
  rw [heq1, heq2]
  exact hsum

private lemma hasDerivAt_crossProduct {f g : ℝ → Vec3} {f' g' : Vec3} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s ⨯₃ g s) (f' ⨯₃ g t + f t ⨯₃ g') t := by
  refine hasDerivAt_fin3 fun i ↦ ?_
  fin_cases i
  · have h := ((hasDerivAt_coord hf 1).mul (hasDerivAt_coord hg 2)).sub
      ((hasDerivAt_coord hf 2).mul (hasDerivAt_coord hg 1))
    have heq1 : (fun s ↦ (f s ⨯₃ g s) (0 : Fin 3)) =
        fun s ↦ f s 1 * g s 2 - f s 2 * g s 1 := by
      ext s; simp [cross_apply]
    have heq2 : (f' ⨯₃ g t + f t ⨯₃ g') (0 : Fin 3) =
        f' 1 * g t 2 + f t 1 * g' 2 - (f' 2 * g t 1 + f t 2 * g' 1) := by
      simp [cross_apply]; ring
    change HasDerivAt (fun s ↦ (f s ⨯₃ g s) (0 : Fin 3))
      ((f' ⨯₃ g t + f t ⨯₃ g') (0 : Fin 3)) t
    rw [heq1, heq2]; exact h
  · have h := ((hasDerivAt_coord hf 2).mul (hasDerivAt_coord hg 0)).sub
      ((hasDerivAt_coord hf 0).mul (hasDerivAt_coord hg 2))
    have heq1 : (fun s ↦ (f s ⨯₃ g s) (1 : Fin 3)) =
        fun s ↦ f s 2 * g s 0 - f s 0 * g s 2 := by
      ext s; simp [cross_apply]
    have heq2 : (f' ⨯₃ g t + f t ⨯₃ g') (1 : Fin 3) =
        f' 2 * g t 0 + f t 2 * g' 0 - (f' 0 * g t 2 + f t 0 * g' 2) := by
      simp [cross_apply]; ring
    change HasDerivAt (fun s ↦ (f s ⨯₃ g s) (1 : Fin 3))
      ((f' ⨯₃ g t + f t ⨯₃ g') (1 : Fin 3)) t
    rw [heq1, heq2]; exact h
  · have h := ((hasDerivAt_coord hf 0).mul (hasDerivAt_coord hg 1)).sub
      ((hasDerivAt_coord hf 1).mul (hasDerivAt_coord hg 0))
    have heq1 : (fun s ↦ (f s ⨯₃ g s) (2 : Fin 3)) =
        fun s ↦ f s 0 * g s 1 - f s 1 * g s 0 := by
      ext s; simp [cross_apply]
    have heq2 : (f' ⨯₃ g t + f t ⨯₃ g') (2 : Fin 3) =
        f' 0 * g t 1 + f t 0 * g' 1 - (f' 1 * g t 0 + f t 1 * g' 0) := by
      simp [cross_apply]; ring
    change HasDerivAt (fun s ↦ (f s ⨯₃ g s) (2 : Fin 3))
      ((f' ⨯₃ g t + f t ⨯₃ g') (2 : Fin 3)) t
    rw [heq1, heq2]; exact h

/-- Conservation of the free Hamiltonian $dH/dt = 0$ along solutions of the Euler-Lagrange
equations (`inertia2.tex:88-99`): using $d\mathbf{p}/dt = 0$ for
$\mathbf{p} = \partial L_0/\partial\mathbf{u} - d\mathbf{U}/dt$,
$\mathbf{U} = \partial L_0/\partial\mathbf{a}$,
$\mathbf{W} = \partial L_0/\partial\boldsymbol{\omega}$, and
$d\mathbf{W}/dt = \boldsymbol{\omega} \times \mathbf{W}$. -/
theorem hamiltonian_deriv_eq_zero
    {u a omega U dUdt W dLdu : ℝ → Vec3} {L₀ : ℝ → ℝ}
    {a' omega' W' dLda dLdw : Vec3} {t : ℝ}
    (hp : HasDerivAt (fun s ↦ canonicalMomentum (dLdu s) (dUdt s)) 0 t)
    (hu : HasDerivAt u (a t) t)
    (ha : HasDerivAt a a' t)
    (homega : HasDerivAt omega omega' t)
    (hU : HasDerivAt U (dUdt t) t)
    (hW : HasDerivAt W W' t)
    (hL₀ : HasDerivAt L₀ (dLdu t ⬝ᵥ a t + dLda ⬝ᵥ a' + dLdw ⬝ᵥ omega') t)
    (hU_eq : U t = dLda)
    (hW_eq : W t = dLdw)
    (hW_EL : W' = omega t ⨯₃ W t) :
    HasDerivAt
      (fun s ↦ hamiltonian (canonicalMomentum (dLdu s) (dUdt s))
        (u s) (U s) (a s) (W s) (omega s) (L₀ s))
      0 t := by
  have h1 := hasDerivAt_dotProduct hp hu
  have h2 := hasDerivAt_dotProduct hU ha
  have h3 := hasDerivAt_dotProduct hW homega
  have htot := ((h1.add h2).add h3).sub hL₀
  have horth : (omega t ⨯₃ W t) ⬝ᵥ omega t = 0 := by
    rw [dotProduct_comm]
    exact dot_self_cross (omega t) (W t)
  have hval :
      ((0 : Vec3) ⬝ᵥ u t + canonicalMomentum (dLdu t) (dUdt t) ⬝ᵥ a t) +
        (dUdt t ⬝ᵥ a t + U t ⬝ᵥ a') +
        (W' ⬝ᵥ omega t + W t ⬝ᵥ omega') -
        (dLdu t ⬝ᵥ a t + dLda ⬝ᵥ a' + dLdw ⬝ᵥ omega') = 0 := by
    rw [hW_EL, horth, hU_eq, hW_eq]
    simp [canonicalMomentum, dotProduct, Fin.sum_univ_three]
    ring
  rw [← hval]
  exact htot

/-- Rotational invariance condition for the free Lagrangian $L_0(\mathbf{u}, \mathbf{a},
\boldsymbol{\omega})$: under infinitesimal rotation,
$(\partial L_0/\partial\mathbf{u})\times\mathbf{u} +
(\partial L_0/\partial\mathbf{a})\times\mathbf{a} +
(\partial L_0/\partial\boldsymbol{\omega})\times\boldsymbol{\omega} = 0$, which implies conservation
of total angular momentum $d\mathbf{J}/dt = 0$ (`inertia2.tex:101-109`). -/
theorem totalAngularMomentum_deriv_eq_zero
    {r u a omega U dUdt W dLdu : ℝ → Vec3} {W' : Vec3} {t : ℝ}
    (hp : HasDerivAt (fun s ↦ canonicalMomentum (dLdu s) (dUdt s)) 0 t)
    (hr : HasDerivAt r (u t) t)
    (hu : HasDerivAt u (a t) t)
    (hU : HasDerivAt U (dUdt t) t)
    (hW : HasDerivAt W W' t)
    (hW_EL : W' = omega t ⨯₃ W t)
    (hrot : dLdu t ⨯₃ u t + U t ⨯₃ a t + W t ⨯₃ omega t = 0) :
    HasDerivAt
      (fun s ↦ totalAngularMomentum (r s) (canonicalMomentum (dLdu s) (dUdt s))
        (u s) (U s) (W s))
      0 t := by
  have hL : HasDerivAt (fun s ↦ orbitalAngularMomentum (r s) (canonicalMomentum (dLdu s) (dUdt s)))
      (u t ⨯₃ canonicalMomentum (dLdu t) (dUdt t) + r t ⨯₃ 0) t :=
    hasDerivAt_crossProduct hr hp
  have hS : HasDerivAt (fun s ↦ ccSpin (u s) (U s) (W s))
      (a t ⨯₃ U t + u t ⨯₃ dUdt t + W') t :=
    (hasDerivAt_crossProduct hu hU).add hW
  have hJ := hL.add hS
  have hval :
      (u t ⨯₃ canonicalMomentum (dLdu t) (dUdt t) + r t ⨯₃ 0) +
        (a t ⨯₃ U t + u t ⨯₃ dUdt t + W') = 0 := by
    rw [hW_EL]
    ext i
    have hri := congr_fun hrot i
    fin_cases i <;>
      simp [canonicalMomentum, cross_apply] at hri ⊢ <;>
      linarith
  rw [← hval]
  exact hJ

end Papers.arxiv_2603_08456
