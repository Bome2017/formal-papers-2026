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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2603_08456.Kinematics
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Center of Mass, Spin Dynamics, Casimirs, and Dirac Hamiltonian

Formalizes Section 2.1–2.2 and the center-of-mass, spin-evolution, Poincaré Casimir invariant,
and classical Dirac Hamiltonian derivations (`inertia2.tex:118-203`) of Martín Rivas,
*Physical properties of elementary particles: Inertia and Interaction* (`arXiv:2603.08456v1`),
under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2603.08456».ccSeparation` & `Papers.«arxiv-2603.08456».cmPosition`:
  separation vector $\mathbf{k} = (\mathbf{S} \times \mathbf{u}) / H$ and center-of-mass
  position $\mathbf{q} = \mathbf{r} - \mathbf{k}$.
- `Papers.«arxiv-2603.08456».kinematicalMomentum_eq_cmPosition` &
  `Papers.«arxiv-2603.08456».momentum_eq_energy_smul_cmVel`: rewriting $\mathbf{K}$ in terms of
  $\mathbf{q}$ and deducing $\mathbf{p} = (H / c^2)\mathbf{v}$.
- `Papers.«arxiv-2603.08456».rel_energy_momentum_eq`: relativistic dispersion relations
  $v^2 < c^2$, $H = \gamma(v) m c^2$, and $\mathbf{p} = \gamma(v) m \mathbf{v}$.
- `Papers.«arxiv-2603.08456».ccSpin_eq_neg_gamma_mass_cross` &
  `Papers.«arxiv-2603.08456».cmSpin`: expressions for $\mathbf{S}$ and $\mathbf{S}_{CM}$ in
  terms of $\mathbf{r} - \mathbf{q}$.
- `Papers.«arxiv-2603.08456».ccSpin_deriv_eq` &
  `Papers.«arxiv-2603.08456».cmSpin_deriv_eq_zero`: spin evolution equations
  $d\mathbf{S}/dt = \mathbf{p} \times \mathbf{u}$ and $d\mathbf{S}_{CM}/dt = 0$.
- `Papers.«arxiv-2603.08456».cmFrame_ccSpin_and_radius`: circular center-of-charge motion of
  radius $R_0 = \|\mathbf{S}\|/(mc)$ orthogonal to $\mathbf{S}$ in the center-of-mass frame.
- `Papers.«arxiv-2603.08456».kinematicalMomentum_deriv_eq_zero_iff` &
  `Papers.«arxiv-2603.08456».cmPosition_eq_add_accel`: boost-conservation differential equation
  and central acceleration formula $\mathbf{q} = \mathbf{r} + ((c^2 - \mathbf{v}\cdot\mathbf{u})
  / a^2)\mathbf{a}$.
- `Papers.«arxiv-2603.08456».fourMomentum_minkowskiNormSq` &
  `Papers.«arxiv-2603.08456».pauliLubanski_minkowskiNormSq`: Poincaré Casimir invariants
  $p^\mu p_\mu = m^2 c^2$ and $w^\mu w_\mu = -m^2 c^2 S(0)^2$.
- `Papers.«arxiv-2603.08456».diracHamiltonian_eq` &
  `Papers.«arxiv-2603.08456».diracHamiltonian_rotational_energy_pos`: classical Dirac Hamiltonian
  $H = \mathbf{p}\cdot\mathbf{u} + (\mathbf{S}\cdot(\mathbf{a}\times\mathbf{u}))/c^2$ and
  positivity of the rotational energy term.

## Source correspondence
- `inertia2.tex:118-134` (`\label{k}`, `\label{q}`, `\label{Hpg}`): CC–CM separation,
  kinematical momentum, and relativistic energy-momentum relations.
- `inertia2.tex:135-169` (`\label{S}`, `\label{SCC}`, `\label{SCM}`, `\label{espindyn}`,
  `\label{espinCM}`, `\label{fig1}`): CC and CM spins, spin dynamics, and CM-frame circular
  motion.
- `inertia2.tex:171-181` (`\label{KHDir}`, `\label{CMpos}`): time derivative of $\mathbf{K}$ and
  acceleration form of $\mathbf{q} - \mathbf{r}$.
- `inertia2.tex:184-203` (`\label{wmu}`, `\label{Hdir}`): Poincaré Casimir invariants and
  classical Dirac Hamiltonian.
-/

public section

namespace Papers.arxiv_2603_08456

open Matrix

/-- Separation vector $\mathbf{k} = (\mathbf{S} \times \mathbf{u}) / H$ between the center of
charge and the center of mass (`inertia2.tex:120`, equation `\label{k}`). -/
noncomputable def ccSeparation (H : ℝ) (S u : Vec3) : Vec3 :=
  (1 / H) • (S ⨯₃ u)

theorem ccSeparation_def (H : ℝ) (S u : Vec3) :
    ccSeparation H S u = (1 / H) • (S ⨯₃ u) := by
  unfold ccSeparation; rfl

@[simp]
theorem ccSeparation_apply (H : ℝ) (S u : Vec3) (i : Fin 3) :
    ccSeparation H S u i = H⁻¹ * (S ⨯₃ u) i := by
  unfold ccSeparation; simp

/-- Center-of-mass position $\mathbf{q} = \mathbf{r} - \mathbf{k} =
\mathbf{r} - (\mathbf{S} \times \mathbf{u}) / H$ (`inertia2.tex:125`, equation `\label{q}`). -/
noncomputable def cmPosition (H : ℝ) (r S u : Vec3) : Vec3 :=
  r - ccSeparation H S u

theorem cmPosition_def (H : ℝ) (r S u : Vec3) :
    cmPosition H r S u = r - ccSeparation H S u := by
  unfold cmPosition; rfl

@[simp]
theorem cmPosition_apply (H : ℝ) (r S u : Vec3) (i : Fin 3) :
    cmPosition H r S u i = r i - H⁻¹ * (S ⨯₃ u) i := by
  unfold cmPosition; simp

/-- Spin with respect to the center of mass,
$\mathbf{S}_{CM} = \mathbf{S} + (\mathbf{r} - \mathbf{q}) \times \mathbf{p}$
(`inertia2.tex:149`, equation `\label{SCM}`). -/
def cmSpin (S r q p : Vec3) : Vec3 :=
  S + (r - q) ⨯₃ p

theorem cmSpin_def (S r q p : Vec3) :
    cmSpin S r q p = S + (r - q) ⨯₃ p := by
  unfold cmSpin; rfl

@[simp]
theorem cmSpin_apply (S r q p : Vec3) (i : Fin 3) :
    cmSpin S r q p i = S i + ((r - q) ⨯₃ p) i := by
  unfold cmSpin; rfl

private lemma hasDerivAt_coord {f : ℝ → Vec3} {f' : Vec3} {t : ℝ}
    (hf : HasDerivAt f f' t) (i : Fin 3) :
    HasDerivAt (fun s ↦ f s i) (f' i) t :=
  hasDerivAt_pi.1 hf i

private lemma hasDerivAt_dotProduct {f g : ℝ → Vec3} {f' g' : Vec3} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s ⬝ᵥ g s) (f' ⬝ᵥ g t + f t ⬝ᵥ g') t := by
  have h := ((hasDerivAt_coord hf 0).mul (hasDerivAt_coord hg 0)).add
    ((hasDerivAt_coord hf 1).mul (hasDerivAt_coord hg 1)) |>.add
    ((hasDerivAt_coord hf 2).mul (hasDerivAt_coord hg 2))
  have h1 : (fun s ↦ f s ⬝ᵥ g s) =
      fun s ↦ f s 0 * g s 0 + f s 1 * g s 1 + f s 2 * g s 2 := by
    ext s; simp [dotProduct, Fin.sum_univ_three, add_assoc]
  have h2 : f' ⬝ᵥ g t + f t ⬝ᵥ g' =
      (f' 0 * g t 0 + f t 0 * g' 0) + (f' 1 * g t 1 + f t 1 * g' 1) +
        (f' 2 * g t 2 + f t 2 * g' 2) := by
    simp [dotProduct, Fin.sum_univ_three]; ring
  rwa [h1, h2]

private lemma hasDerivAt_crossProduct {f g : ℝ → Vec3} {f' g' : Vec3} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s ⨯₃ g s) (f' ⨯₃ g t + f t ⨯₃ g') t := by
  refine hasDerivAt_pi.2 fun i ↦ ?_
  fin_cases i
  · have h := ((hasDerivAt_coord hf 1).mul (hasDerivAt_coord hg 2)).sub
      ((hasDerivAt_coord hf 2).mul (hasDerivAt_coord hg 1))
    convert h using 1
    · ext s; simp [cross_apply]
    · simp [cross_apply]; ring
  · have h := ((hasDerivAt_coord hf 2).mul (hasDerivAt_coord hg 0)).sub
      ((hasDerivAt_coord hf 0).mul (hasDerivAt_coord hg 2))
    convert h using 1
    · ext s; simp [cross_apply]
    · simp [cross_apply]; ring
  · have h := ((hasDerivAt_coord hf 0).mul (hasDerivAt_coord hg 1)).sub
      ((hasDerivAt_coord hf 1).mul (hasDerivAt_coord hg 0))
    convert h using 1
    · ext s; simp [cross_apply]
    · simp [cross_apply]; ring

private lemma cross_cross_eq (a b d : Vec3) :
    (a ⨯₃ b) ⨯₃ d = (a ⬝ᵥ d) • b - (b ⬝ᵥ d) • a := by
  ext i; fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

private lemma cross_dot_eq (a b d : Vec3) :
    (a ⨯₃ b) ⬝ᵥ d = a ⬝ᵥ (b ⨯₃ d) := by
  simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring

private lemma cross_dot_self_sq (a b : Vec3) :
    (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b) = (a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2 := by
  simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring

private lemma dot_sq_le_mul_dot (a b : Vec3) :
    (a ⬝ᵥ b) ^ 2 ≤ (a ⬝ᵥ a) * (b ⬝ᵥ b) := by
  have h : (a ⬝ᵥ b) ^ 2 + (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b) = (a ⬝ᵥ a) * (b ⬝ᵥ b) := by
    rw [cross_dot_self_sq]; ring
  have hnn : 0 ≤ (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b) := by
    simp only [dotProduct, Fin.sum_univ_three, ← sq]; positivity
  linarith

/-- Rewriting the kinematical momentum in terms of the center-of-mass position:
$\mathbf{K} = (H / c^2)\mathbf{q} - t\mathbf{p}$ (`inertia2.tex:125`, equation `\label{q}`). -/
theorem kinematicalMomentum_eq_cmPosition {c H t : ℝ} {r p S u : Vec3} (hH : H ≠ 0) :
    kinematicalMomentum c H t r p S u = (H / c ^ 2) • cmPosition H r S u - t • p := by
  rw [kinematicalMomentum_def]
  ext i
  simp only [cmPosition_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hH]; ring

/-- Along a free trajectory with constant energy $H \neq 0$ and constant momentum $\mathbf{p}$
(`HasDerivAt _ 0 t`), vanishing of $d\mathbf{K}/dt$ implies $\mathbf{p} = (H / c^2)\mathbf{v}$
where $\mathbf{v} = d\mathbf{q}/dt$ is the center-of-mass velocity (`inertia2.tex:128-129`). -/
theorem momentum_eq_energy_smul_cmVel {c t : ℝ} {H : ℝ → ℝ} {r S u q p : ℝ → Vec3} {v : Vec3}
    (_hc : c ≠ 0) (hH_ne : H t ≠ 0) (hH : HasDerivAt H 0 t) (hp : HasDerivAt p 0 t)
    (hq_def : ∀ s, q s = cmPosition (H s) (r s) (S s) (u s))
    (hq : HasDerivAt q v t)
    (hK : HasDerivAt (fun s ↦ kinematicalMomentum c (H s) s (r s) (p s) (S s) (u s)) 0 t) :
    p t = (H t / c ^ 2) • v := by
  have hev : ∀ᶠ s in nhds t,
      kinematicalMomentum c (H s) s (r s) (p s) (S s) (u s) =
        (H s / c ^ 2) • q s - s • p s :=
    (hH.continuousAt.eventually_ne hH_ne).mono fun s hs ↦ by
      rw [kinematicalMomentum_eq_cmPosition hs, hq_def s]
  have hK' := hK.congr_of_eventuallyEq (Filter.EventuallyEq.symm hev)
  have hderiv := ((hH.div_const (c ^ 2)).smul hq).sub ((hasDerivAt_id t).smul hp)
  have hzero := hK'.unique hderiv
  ext i
  have hi := congr_fun hzero i
  simp only [Pi.zero_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    id_eq, zero_div, zero_mul, zero_add, one_mul, mul_zero, add_zero] at hi ⊢
  linarith

/-- Relativistic energy-momentum relations (`inertia2.tex:130-134`, equation `\label{Hpg}`):
from $\mathbf{p} = (H / c^2)\mathbf{v}$ and $H^2 - \mathbf{p}^2 c^2 = m^2 c^4$ with $c, m, H > 0$,
the center-of-mass speed is strictly subluminal ($v^2 < c^2$), $H = \gamma(v) m c^2$, and
$\mathbf{p} = \gamma(v) m \mathbf{v}$. -/
theorem rel_energy_momentum_eq {c m H : ℝ} {p v : Vec3}
    (hc : 0 < c) (hm : 0 < m) (hH : 0 < H)
    (hp : p = (H / c ^ 2) • v)
    (hmass : H ^ 2 - (p ⬝ᵥ p) * c ^ 2 = m ^ 2 * c ^ 4) :
    v ⬝ᵥ v < c ^ 2 ∧
      H = lorentzFactor c (v ⬝ᵥ v) * m * c ^ 2 ∧
      p = (lorentzFactor c (v ⬝ᵥ v) * m) • v := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc_ne
  have hp_dot : p ⬝ᵥ p = (H / c ^ 2) ^ 2 * (v ⬝ᵥ v) := by
    rw [hp]; simp [dotProduct, Fin.sum_univ_three]; ring
  have hdisp : H ^ 2 * (1 - (v ⬝ᵥ v) / c ^ 2) = m ^ 2 * c ^ 4 := by
    calc H ^ 2 * (1 - (v ⬝ᵥ v) / c ^ 2)
        = H ^ 2 - ((H / c ^ 2) ^ 2 * (v ⬝ᵥ v)) * c ^ 2 := by field_simp [hc_ne]
      _ = m ^ 2 * c ^ 4 := by rw [← hp_dot, hmass]
  have hH2_pos : 0 < H ^ 2 := sq_pos_of_ne_zero (ne_of_gt hH)
  have hfactor_pos : 0 < 1 - (v ⬝ᵥ v) / c ^ 2 := by
    by_contra hle; push Not at hle
    have hle0 : H ^ 2 * (1 - (v ⬝ᵥ v) / c ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hH2_pos.le hle
    have hm2c4 : 0 < m ^ 2 * c ^ 4 := by positivity
    linarith
  have hv : v ⬝ᵥ v < c ^ 2 := (div_lt_one hc2).1 (by linarith)
  have hγ_pos : 0 < lorentzFactor c (v ⬝ᵥ v) := lorentzFactor_pos hc_ne hv
  have hγ_sq := lorentzFactor_sq hc_ne hv
  have hH_sq : H ^ 2 = (lorentzFactor c (v ⬝ᵥ v) * m * c ^ 2) ^ 2 := by
    calc H ^ 2 = (H ^ 2 * (1 - (v ⬝ᵥ v) / c ^ 2)) * (1 - (v ⬝ᵥ v) / c ^ 2)⁻¹ := by
          field_simp [ne_of_gt hfactor_pos]
      _ = (lorentzFactor c (v ⬝ᵥ v) * m * c ^ 2) ^ 2 := by
          rw [hdisp, ← hγ_sq]; ring
  have hH_eq : H = lorentzFactor c (v ⬝ᵥ v) * m * c ^ 2 := by
    have hpos : 0 < lorentzFactor c (v ⬝ᵥ v) * m * c ^ 2 := by positivity
    nlinarith
  refine ⟨hv, hH_eq, ?_⟩
  rw [hp, hH_eq]
  ext i; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hc_ne]

/-- Center-of-charge spin identity (`inertia2.tex:137-143`, equations `\label{S}` and
`\label{SCC}`): $-c^2 \mathbf{S} = H (\mathbf{r} - \mathbf{q}) \times \mathbf{u}$ and
$\mathbf{S} = -\gamma(v) m (\mathbf{r} - \mathbf{q}) \times \mathbf{u}$. -/
theorem ccSpin_eq_neg_gamma_mass_cross {c H vSq m : ℝ} {r q S u : Vec3}
    (hc : c ≠ 0) (hH : H ≠ 0)
    (hSu : S ⬝ᵥ u = 0) (hu : u ⬝ᵥ u = c ^ 2)
    (hq : q = cmPosition H r S u)
    (hH_eq : H = lorentzFactor c vSq * m * c ^ 2) :
    -(c ^ 2) • S = H • ((r - q) ⨯₃ u) ∧
      S = -(lorentzFactor c vSq * m) • ((r - q) ⨯₃ u) := by
  have hrq : H • (r - q) = S ⨯₃ u := by
    rw [hq]; ext i
    simp only [cmPosition_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp [hH]; ring
  have h1 : -(c ^ 2) • S = H • ((r - q) ⨯₃ u) := by
    have hcross : H • ((r - q) ⨯₃ u) = (S ⨯₃ u) ⨯₃ u := by
      rw [← hrq]; ext i; simp [cross_apply]
    rw [hcross, cross_cross_eq, hSu, hu]
    ext i; simp
  refine ⟨h1, ?_⟩
  have hc2_ne : -(c ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hc)
  ext i
  have hi := congr_fun h1 i
  rw [hH_eq] at hi
  simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
  exact mul_left_cancel₀ hc2_ne (by linarith)

/-- Center-of-mass spin in terms of relative position and relative velocity
(`inertia2.tex:149`, equation `\label{SCM}`):
$\mathbf{S}_{CM} = -\gamma(v) m (\mathbf{r} - \mathbf{q}) \times (\mathbf{u} - \mathbf{v})$. -/
theorem cmSpin_eq_neg_gamma_mass_cross {c vSq m : ℝ} {S r q u v p : Vec3}
    (hS : S = -(lorentzFactor c vSq * m) • ((r - q) ⨯₃ u))
    (hp : p = (lorentzFactor c vSq * m) • v) :
    cmSpin S r q p = -(lorentzFactor c vSq * m) • ((r - q) ⨯₃ (u - v)) := by
  rw [cmSpin_def, hS, hp]
  ext i; fin_cases i <;> simp [cross_apply] <;> ring

/-- Time derivative of the center-of-charge spin expression along a free trajectory
(`inertia2.tex:156`, equation `\label{espindyn}`):
$d/dt(-\gamma m (\mathbf{r} - \mathbf{q}) \times \mathbf{u}) = \mathbf{p} \times \mathbf{u}$. -/
theorem ccSpin_deriv_eq {γ m t : ℝ} {r q : ℝ → Vec3} {u v p : Vec3}
    (hr : HasDerivAt r u t) (hq : HasDerivAt q v t) (hp : p = (γ * m) • v) :
    HasDerivAt (fun s ↦ -(γ * m) • ((r s - q s) ⨯₃ u)) (p ⨯₃ u) t := by
  convert (hasDerivAt_crossProduct (hr.sub hq) (hasDerivAt_const t u)).const_smul (-(γ * m))
    using 1
  rw [hp]; ext i; fin_cases i <;> simp [cross_apply] <;> ring

/-- Time derivative of the center-of-charge spin with time-varying $\mathbf{u}(t)$ when the
relative displacement $\mathbf{r} - \mathbf{q}$ is parallel to the acceleration
$\mathbf{a} = d\mathbf{u}/dt$ (`inertia2.tex:156,178`). -/
theorem ccSpin_deriv_eq_of_parallel_accel {γ m t : ℝ} {r q u : ℝ → Vec3} {v a p : Vec3}
    (hr : HasDerivAt r (u t) t) (hq : HasDerivAt q v t) (hu : HasDerivAt u a t)
    (hpar : (r t - q t) ⨯₃ a = 0) (hp : p = (γ * m) • v) :
    HasDerivAt (fun s ↦ -(γ * m) • ((r s - q s) ⨯₃ u s)) (p ⨯₃ u t) t := by
  have hpar' : (r - q) t ⨯₃ a = 0 := hpar
  convert (hasDerivAt_crossProduct (hr.sub hq) hu).const_smul (-(γ * m)) using 1
  rw [hpar', add_zero, hp]
  ext i; fin_cases i <;> simp [cross_apply] <;> ring

/-- Direct derivation of $d\mathbf{S}/dt = \mathbf{p} \times \mathbf{u}$ from conservation of
total angular momentum $\mathbf{J} = \mathbf{r} \times \mathbf{p} + \mathbf{S}$ and constant
momentum $\mathbf{p}$ (`inertia2.tex:103,156`). -/
theorem ccSpin_deriv_eq_of_totalAngularMomentum {t : ℝ} {r S : ℝ → Vec3} {u p : Vec3}
    (hr : HasDerivAt r u t)
    (hJ : HasDerivAt (fun s ↦ r s ⨯₃ p + S s) 0 t) :
    HasDerivAt S (p ⨯₃ u) t := by
  have hL := hasDerivAt_crossProduct hr (hasDerivAt_const t p)
  have hS : HasDerivAt (fun s ↦ (r s ⨯₃ p + S s) - r s ⨯₃ p)
      (0 - (u ⨯₃ p + r t ⨯₃ 0)) t := hJ.sub hL
  have hfun : (fun s ↦ (r s ⨯₃ p + S s) - r s ⨯₃ p) = S := by
    ext s i; simp
  have hval : (0 : Vec3) - (u ⨯₃ p + r t ⨯₃ 0) = p ⨯₃ u := by
    ext i; fin_cases i <;> simp [cross_apply] <;> ring
  rwa [hfun, hval] at hS

/-- Conservation of the center-of-mass spin along a free trajectory:
$d\mathbf{S}_{CM}/dt = 0$ (`inertia2.tex:156`, equation `\label{espindyn}`). -/
theorem cmSpin_deriv_eq_zero {γ m t : ℝ} {S r q : ℝ → Vec3} {u v p : Vec3}
    (hS : HasDerivAt S (p ⨯₃ u) t) (hr : HasDerivAt r u t) (hq : HasDerivAt q v t)
    (hp : p = (γ * m) • v) :
    HasDerivAt (fun s ↦ cmSpin (S s) (r s) (q s) p) 0 t := by
  have htot := hS.add (hasDerivAt_crossProduct (hr.sub hq) (hasDerivAt_const t p))
  have hval : (p ⨯₃ u) + ((u - v) ⨯₃ p + (r t - q t) ⨯₃ 0) = 0 := by
    rw [hp]; ext i; fin_cases i <;> simp [cross_apply] <;> ring
  have hfun : (fun s ↦ cmSpin (S s) (r s) (q s) p) = fun s ↦ S s + (r s - q s) ⨯₃ p := by
    ext s i; simp
  rwa [hfun, ← hval]

/-- Orthogonality $\mathbf{S} \cdot \mathbf{a} = 0$ follows from differentiating
$\mathbf{S} \cdot \mathbf{u} = 0$ along $d\mathbf{S}/dt = \mathbf{p} \times \mathbf{u}$. -/
theorem ccSpin_dot_accel_eq_zero {t : ℝ} {S u : ℝ → Vec3} {p a : Vec3}
    (hS : HasDerivAt S (p ⨯₃ u t) t) (hu : HasDerivAt u a t)
    (hSu : ∀ s, S s ⬝ᵥ u s = 0) :
    S t ⬝ᵥ a = 0 := by
  have hdot := hasDerivAt_dotProduct hS hu
  have hconst : (fun s ↦ S s ⬝ᵥ u s) = fun _ ↦ (0 : ℝ) := funext hSu
  rw [hconst] at hdot
  have hzero := (hasDerivAt_const t (0 : ℝ)).unique hdot
  have horth : (p ⨯₃ u t) ⬝ᵥ u t = 0 := by
    simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
  linarith

/-- Center-of-mass frame properties (`inertia2.tex:159-169`, equation `\label{espinCM}` and
`fig1`): when $\mathbf{q} = 0$, $\mathbf{v} = 0$, and $H = m c^2$, we have
$\mathbf{S}_{CM} = \mathbf{S}$, $\mathbf{S} = -m (\mathbf{r} \times \mathbf{u})$,
$\mathbf{r} \cdot \mathbf{u} = 0$, $\mathbf{r} \cdot \mathbf{S} = 0$, and
$r^2 (mc)^2 = S^2$. -/
theorem cmFrame_ccSpin_and_radius {m c H : ℝ} {r S u : Vec3}
    (hm : 0 < m) (hc : 0 < c)
    (hSu : S ⬝ᵥ u = 0) (hu : u ⬝ᵥ u = c ^ 2)
    (hH : H = m * c ^ 2) (hq : (0 : Vec3) = cmPosition H r S u) :
    cmSpin S r 0 0 = S ∧
      S = -m • (r ⨯₃ u) ∧
      r ⬝ᵥ u = 0 ∧
      r ⬝ᵥ S = 0 ∧
      (r ⬝ᵥ r) * (m * c) ^ 2 = S ⬝ᵥ S := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hH_ne : H ≠ 0 := by rw [hH]; positivity
  have hr_eq : r = (1 / H) • (S ⨯₃ u) := by
    ext i
    have hi := congr_fun hq i
    simp only [cmPosition_apply, Pi.zero_apply] at hi
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [one_div]; linarith
  have hru : r ⬝ᵥ u = 0 := by
    rw [hr_eq]; simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
  have hrS : r ⬝ᵥ S = 0 := by
    rw [hr_eq]; simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
  have hγ0 : lorentzFactor c 0 = 1 := by rw [lorentzFactor_def]; simp
  have hS_cross : S = -m • (r ⨯₃ u) := by
    have h := (ccSpin_eq_neg_gamma_mass_cross hc_ne hH_ne hSu hu hq
      (by rw [hγ0, one_mul, hH])).2
    simpa [hγ0] using h
  have hcm : cmSpin S r 0 0 = S := by
    ext i; fin_cases i <;> simp [cmSpin_apply, cross_apply]
  have hrad : (r ⬝ᵥ r) * (m * c) ^ 2 = S ⬝ᵥ S := by
    have hS_sq : S ⬝ᵥ S = m ^ 2 * ((r ⨯₃ u) ⬝ᵥ (r ⨯₃ u)) := by
      rw [hS_cross]; simp [dotProduct, Fin.sum_univ_three]; ring
    rw [hS_sq, cross_dot_self_sq, hu, hru]; ring
  exact ⟨hcm, hS_cross, hru, hrS, hrad⟩

/-- Time derivative of the kinematical momentum (`inertia2.tex:173`, equation `\label{KHDir}`):
for constant $H, \mathbf{p}$ (`HasDerivAt _ 0 t`) and $c \neq 0$, $d\mathbf{K}/dt = 0$ is
equivalent to $H\mathbf{u} - c^2\mathbf{p} - (d\mathbf{S}/dt)\times\mathbf{u} -
\mathbf{S}\times\mathbf{a} = 0$. -/
theorem kinematicalMomentum_deriv_eq_zero_iff {c t : ℝ} {H : ℝ → ℝ} {r S u p : ℝ → Vec3}
    {dSdt a : Vec3}
    (hc : c ≠ 0) (hH : HasDerivAt H 0 t) (hp : HasDerivAt p 0 t)
    (hr : HasDerivAt r (u t) t) (hS : HasDerivAt S dSdt t) (hu : HasDerivAt u a t) :
    HasDerivAt (fun s ↦ kinematicalMomentum c (H s) s (r s) (p s) (S s) (u s)) 0 t ↔
      H t • u t - c ^ 2 • p t - dSdt ⨯₃ u t - S t ⨯₃ a = 0 := by
  have hK_eq :
      (fun s ↦ kinematicalMomentum c (H s) s (r s) (p s) (S s) (u s)) =
        fun s ↦ (H s / c ^ 2) • r s - s • p s - (1 / c ^ 2) • (S s ⨯₃ u s) := by
    ext s; rw [kinematicalMomentum_def]
  rw [hK_eq]
  have hderiv :=
    (((hH.div_const (c ^ 2)).smul hr).sub ((hasDerivAt_id t).smul hp)).sub
      ((hasDerivAt_crossProduct hS hu).const_smul (1 / c ^ 2))
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  constructor
  · intro h0
    have heq := h0.unique hderiv
    ext i
    have hi := congr_fun heq i
    simp only [Pi.zero_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      id_eq, zero_div, zero_mul, zero_add, one_mul, mul_zero, add_zero] at hi ⊢
    have hmul : c ^ 2 * ((H t / c ^ 2) * u t i - p t i -
        1 / c ^ 2 * ((dSdt ⨯₃ u t) i + (S t ⨯₃ a) i)) = 0 := by
      rw [← hi]; ring
    field_simp [hc2] at hmul
    linarith
  · intro hKH
    convert hderiv using 1
    · ext s i; simp
    · ext i
      have hi := congr_fun hKH i
      simp only [Pi.zero_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        id_eq, zero_div, zero_mul, zero_add, one_mul, mul_zero, add_zero] at hi ⊢
      field_simp [hc2]
      linarith

/-- Center-of-mass position in terms of center-of-charge acceleration (`inertia2.tex:178`,
equation `\label{CMpos}`):
$\mathbf{q} = \mathbf{r} + ((c^2 - \mathbf{v} \cdot \mathbf{u}) / a^2)\mathbf{a}$, with
$(\mathbf{q} - \mathbf{r}) \cdot \mathbf{u} = 0$. -/
theorem cmPosition_eq_add_accel {c H : ℝ} {r q S u v p dSdt a : Vec3}
    (hKH : H • u - c ^ 2 • p - dSdt ⨯₃ u - S ⨯₃ a = 0)
    (hdS : dSdt = p ⨯₃ u)
    (hu : u ⬝ᵥ u = c ^ 2) (hua : u ⬝ᵥ a = 0)
    (hSa : S ⬝ᵥ a = 0)
    (hp : p = (H / c ^ 2) • v) (hq : q = cmPosition H r S u)
    (hH : H ≠ 0) (hc : c ≠ 0) (ha : a ⬝ᵥ a ≠ 0) :
    q = r + ((c ^ 2 - v ⬝ᵥ u) / (a ⬝ᵥ a)) • a ∧ (q - r) ⬝ᵥ u = 0 := by
  have hSa_eq : S ⨯₃ a = (H - p ⬝ᵥ u) • u := by
    have h1 := hKH
    rw [hdS, cross_cross_eq, hu] at h1
    ext i
    have hi := congr_fun h1 i
    simp only [Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  have htriple : ((S ⨯₃ u) ⨯₃ a) ⨯₃ a = 0 := by
    have h1 : (S ⨯₃ u) ⨯₃ a = 0 := by rw [cross_cross_eq, hSa, hua]; ext i; simp
    rw [h1]; ext i; simp
  have hSu_dot_a : (S ⨯₃ u) ⬝ᵥ a = -H * (c ^ 2 - v ⬝ᵥ u) := by
    have hskew : (S ⨯₃ u) ⬝ᵥ a = -((S ⨯₃ a) ⬝ᵥ u) := by
      simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
    rw [hskew, hSa_eq]
    have hdot : ((H - p ⬝ᵥ u) • u) ⬝ᵥ u = (H - p ⬝ᵥ u) * (u ⬝ᵥ u) := by
      simp [dotProduct, Fin.sum_univ_three]; ring
    rw [hdot, hu, hp]
    have hpdot : ((H / c ^ 2) • v) ⬝ᵥ u = (H / c ^ 2) * (v ⬝ᵥ u) := by
      simp [dotProduct, Fin.sum_univ_three]; ring
    rw [hpdot]; field_simp [hc]
  have hSu_eq : (a ⬝ᵥ a) • (S ⨯₃ u) = (-H * (c ^ 2 - v ⬝ᵥ u)) • a := by
    rw [cross_cross_eq, hSu_dot_a] at htriple
    ext i
    have hi := congr_fun htriple i
    simp only [Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  have hq_eq : q = r + ((c ^ 2 - v ⬝ᵥ u) / (a ⬝ᵥ a)) • a := by
    rw [hq]; ext i
    have hi := congr_fun hSu_eq i
    simp only [cmPosition_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    field_simp [hH, ha]; linarith
  refine ⟨hq_eq, ?_⟩
  rw [hq_eq, add_sub_cancel_left]
  have hdot : (((c ^ 2 - v ⬝ᵥ u) / (a ⬝ᵥ a)) • a) ⬝ᵥ u =
      ((c ^ 2 - v ⬝ᵥ u) / (a ⬝ᵥ a)) * (a ⬝ᵥ u) := by
    simp [dotProduct, Fin.sum_univ_three]; ring
  rw [hdot, dotProduct_comm a u, hua, mul_zero]

private lemma minkowskiNormSq_vec3 (t : ℝ) (x : Vec3) :
    TauCeti.minkowskiNormSq (t, (WithLp.equiv 2 Vec3).symm x) = t ^ 2 - x ⬝ᵥ x := by
  rw [TauCeti.minkowskiNormSq_def, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, dotProduct, sq]

/-- First Poincaré Casimir invariant (`inertia2.tex:186`):
$p^\mu p_\mu = (H / c)^2 - \mathbf{p}^2 = m^2 c^2$. -/
theorem fourMomentum_minkowskiNormSq {c H m : ℝ} {p : Vec3}
    (hc : c ≠ 0) (hmass : H ^ 2 - (p ⬝ᵥ p) * c ^ 2 = m ^ 2 * c ^ 4) :
    TauCeti.minkowskiNormSq (H / c, (WithLp.equiv 2 Vec3).symm p) = m ^ 2 * c ^ 2 := by
  rw [minkowskiNormSq_vec3]; field_simp [hc]; linarith

/-- Second Poincaré Casimir invariant via the Pauli-Lubanski four-vector (`inertia2.tex:188`,
equation `\label{wmu}`): for $w^\mu = (\mathbf{p} \cdot \mathbf{S}_{CM}, (H / c)\mathbf{S}_{CM})$
and Wigner-boosted spin $\mathbf{S}_{CM} = \gamma^{-1}\mathbf{S}_0 +
\frac{\gamma}{(\gamma + 1)c^2}(\mathbf{v}\cdot\mathbf{S}_0)\mathbf{v}$, we have
$w^\mu w_\mu = -m^2 c^2 S_0^2$. -/
theorem pauliLubanski_minkowskiNormSq {c m γ H : ℝ} {v p S_CM S₀ : Vec3}
    (hc : c ≠ 0) (hv : v ⬝ᵥ v < c ^ 2)
    (hγ : γ = lorentzFactor c (v ⬝ᵥ v))
    (hp : p = (γ * m) • v) (hH : H = γ * m * c ^ 2)
    (hS : S_CM = γ⁻¹ • S₀ + (γ / ((γ + 1) * c ^ 2) * (v ⬝ᵥ S₀)) • v) :
    TauCeti.minkowskiNormSq (p ⬝ᵥ S_CM, (WithLp.equiv 2 Vec3).symm ((H / c) • S_CM)) =
      -(m ^ 2 * c ^ 2 * (S₀ ⬝ᵥ S₀)) := by
  rw [minkowskiNormSq_vec3]
  have hγ_pos : 0 < γ := by rw [hγ]; exact lorentzFactor_pos hc hv
  have hγ_ne : γ ≠ 0 := ne_of_gt hγ_pos
  have hγ1_ne : γ + 1 ≠ 0 := by linarith
  have hγ_rel : 1 + γ ^ 2 * ((v ⬝ᵥ v) / c ^ 2) = γ ^ 2 := by
    rw [hγ]; exact one_add_lorentzFactor_sq_mul_div hc hv
  have hvv : v ⬝ᵥ v = (γ ^ 2 - 1) * c ^ 2 / γ ^ 2 := by
    have hmul : c ^ 2 * (1 + γ ^ 2 * ((v ⬝ᵥ v) / c ^ 2)) = c ^ 2 * γ ^ 2 :=
      congrArg (c ^ 2 * ·) hγ_rel
    field_simp [hc, hγ_ne] at hmul ⊢
    linarith
  have hpS_CM : p ⬝ᵥ S_CM = γ * m * (v ⬝ᵥ S₀) := by
    rw [hp, hS]
    have hdot : ((γ * m) • v) ⬝ᵥ (γ⁻¹ • S₀ + (γ / ((γ + 1) * c ^ 2) * (v ⬝ᵥ S₀)) • v) =
        (γ * m) * ((γ⁻¹ + γ / ((γ + 1) * c ^ 2) * (v ⬝ᵥ v)) * (v ⬝ᵥ S₀)) := by
      simp [dotProduct, Fin.sum_univ_three]; ring
    rw [hdot, hvv]
    field_simp [hγ_ne, hγ1_ne, hc]; ring
  have hS_sq : S_CM ⬝ᵥ S_CM = γ⁻¹ ^ 2 * (S₀ ⬝ᵥ S₀) + (v ⬝ᵥ S₀) ^ 2 / c ^ 2 := by
    rw [hS]
    set α : ℝ := γ / ((γ + 1) * c ^ 2) * (v ⬝ᵥ S₀)
    have hexp : (γ⁻¹ • S₀ + α • v) ⬝ᵥ (γ⁻¹ • S₀ + α • v) =
        γ⁻¹ ^ 2 * (S₀ ⬝ᵥ S₀) + 2 * γ⁻¹ * α * (v ⬝ᵥ S₀) + α ^ 2 * (v ⬝ᵥ v) := by
      simp [dotProduct, Fin.sum_univ_three]; ring
    rw [hexp]
    dsimp [α]
    rw [hvv]
    field_simp [hγ_ne, hγ1_ne, hc]; ring
  have hHS_sq : ((H / c) • S_CM) ⬝ᵥ ((H / c) • S_CM) =
      (H / c) ^ 2 * (S_CM ⬝ᵥ S_CM) := by
    simp [dotProduct, Fin.sum_univ_three]; ring
  rw [hpS_CM, hHS_sq, hS_sq, hH]
  field_simp [hγ_ne, hc]; ring

/-- Classical Dirac Hamiltonian identity (`inertia2.tex:199`, equation `\label{Hdir}`):
$H = \mathbf{p} \cdot \mathbf{u} + (\mathbf{S} \cdot (\mathbf{a} \times \mathbf{u})) / c^2$. -/
theorem diracHamiltonian_eq {c H : ℝ} {u p dSdt S a : Vec3}
    (hc : c ≠ 0)
    (hKH : H • u - c ^ 2 • p - dSdt ⨯₃ u - S ⨯₃ a = 0)
    (hu : u ⬝ᵥ u = c ^ 2) :
    H = p ⬝ᵥ u + (1 / c ^ 2) * (S ⬝ᵥ (a ⨯₃ u)) := by
  have hdot : (H • u - c ^ 2 • p - dSdt ⨯₃ u - S ⨯₃ a) ⬝ᵥ u = 0 := by
    rw [hKH]; simp [dotProduct]
  have horth : (dSdt ⨯₃ u) ⬝ᵥ u = 0 := by
    simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
  have hexp : H * (u ⬝ᵥ u) - c ^ 2 * (p ⬝ᵥ u) - (dSdt ⨯₃ u) ⬝ᵥ u - (S ⨯₃ a) ⬝ᵥ u = 0 := by
    calc H * (u ⬝ᵥ u) - c ^ 2 * (p ⬝ᵥ u) - (dSdt ⨯₃ u) ⬝ᵥ u - (S ⨯₃ a) ⬝ᵥ u
        = (H • u - c ^ 2 • p - dSdt ⨯₃ u - S ⨯₃ a) ⬝ᵥ u := by
            simp [dotProduct, Fin.sum_univ_three]; ring
      _ = 0 := hdot
  rw [hu, horth, cross_dot_eq S a u] at hexp
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  field_simp [hc2]; linarith

/-- Positivity of the rotational energy term in the classical Dirac Hamiltonian
(`inertia2.tex:202`):
$(\mathbf{S} \cdot (\mathbf{a} \times \mathbf{u})) / c^2 = \gamma(v) m (c^2 - \mathbf{v} \cdot
\mathbf{u}) > 0$. -/
theorem diracHamiltonian_rotational_energy_pos {c m : ℝ} {r q S u v a : Vec3}
    (hc : 0 < c) (hm : 0 < m) (hv : v ⬝ᵥ v < c ^ 2)
    (hu : u ⬝ᵥ u = c ^ 2) (hua : u ⬝ᵥ a = 0) (ha : a ≠ 0)
    (hS : S = -(lorentzFactor c (v ⬝ᵥ v) * m) • ((r - q) ⨯₃ u))
    (hq : q = r + ((c ^ 2 - v ⬝ᵥ u) / (a ⬝ᵥ a)) • a) :
    (1 / c ^ 2) * (S ⬝ᵥ (a ⨯₃ u)) = lorentzFactor c (v ⬝ᵥ v) * m * (c ^ 2 - v ⬝ᵥ u) ∧
      0 < lorentzFactor c (v ⬝ᵥ v) * m * (c ^ 2 - v ⬝ᵥ u) := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc_ne
  have ha2_pos : 0 < a ⬝ᵥ a := by
    have hnn : 0 ≤ a ⬝ᵥ a := by simp only [dotProduct, Fin.sum_univ_three, ← sq]; positivity
    have hne : a ⬝ᵥ a ≠ 0 := fun hz ↦ ha <| by
      simp only [dotProduct, Fin.sum_univ_three, ← sq] at hz
      ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)]
    exact lt_of_le_of_ne hnn hne.symm
  have hrq : r - q = -((c ^ 2 - v ⬝ᵥ u) / (a ⬝ᵥ a)) • a := by
    rw [hq]; ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hS_dot : S ⬝ᵥ (a ⨯₃ u) =
      lorentzFactor c (v ⬝ᵥ v) * m * ((c ^ 2 - v ⬝ᵥ u) / (a ⬝ᵥ a)) *
        ((a ⨯₃ u) ⬝ᵥ (a ⨯₃ u)) := by
    rw [hS, hrq]; simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
  have hau_sq : (a ⨯₃ u) ⬝ᵥ (a ⨯₃ u) = (a ⬝ᵥ a) * c ^ 2 := by
    rw [cross_dot_self_sq, hu, dotProduct_comm a u, hua]; ring
  have heq : (1 / c ^ 2) * (S ⬝ᵥ (a ⨯₃ u)) =
      lorentzFactor c (v ⬝ᵥ v) * m * (c ^ 2 - v ⬝ᵥ u) := by
    rw [hS_dot, hau_sq]; field_simp [hc2.ne', ha2_pos.ne']
  refine ⟨heq, ?_⟩
  have hγ_pos : 0 < lorentzFactor c (v ⬝ᵥ v) := lorentzFactor_pos hc_ne hv
  have hcs : (v ⬝ᵥ u) ^ 2 ≤ (v ⬝ᵥ v) * (u ⬝ᵥ u) := dot_sq_le_mul_dot v u
  rw [hu] at hcs
  have hvu_lt : v ⬝ᵥ u < c ^ 2 := by nlinarith
  have hdiff_pos : 0 < c ^ 2 - v ⬝ᵥ u := sub_pos.mpr hvu_lt
  positivity

end Papers.arxiv_2603_08456
