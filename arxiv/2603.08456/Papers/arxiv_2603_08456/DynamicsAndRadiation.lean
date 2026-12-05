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

public import Papers.arxiv_2603_08456.Kinematics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coupled CM-CC Dynamical Equations, Radiation Reaction, and Superluminal Spin Bound

Formalizes Sections 4 and 5 (`inertia2.tex:276-309`) of Martín Rivas, *Physical properties of
elementary particles: Inertia and Interaction* (`arXiv:2603.08456v1`).

## Main declarations
- `Papers.«arxiv-2603.08456».lorentzForce`: external Lorentz force $\mathbf{F} = e\mathbf{E} +
  e(\mathbf{u} \times \mathbf{B})$ at the center of charge.
- `Papers.«arxiv-2603.08456».cmVelDeriv_eq_of_momentumDeriv`: center-of-mass acceleration law
  $d\mathbf{v}/dt = (m\gamma(v))^{-1}[\mathbf{F} - (\mathbf{F}\cdot\mathbf{v})\mathbf{v}/c^2]$.
- `Papers.«arxiv-2603.08456».ccAccel_eq_of_cmPosition`: center-of-charge acceleration law
  $d\mathbf{u}/dt = [(c^2 - \mathbf{v}\cdot\mathbf{u})/(\mathbf{q} - \mathbf{r})^2]
  (\mathbf{q} - \mathbf{r})$.
- `Papers.«arxiv-2603.08456».ccSpeed_sq_invariant_of_ode`: invariance of $\|\mathbf{u}\|^2$ under
  the center-of-charge acceleration equation when $(\mathbf{q} - \mathbf{r}) \perp \mathbf{u}$.
- `Papers.«arxiv-2603.08456».radiationReactionMomentumRate` and
  `Papers.«arxiv-2603.08456».naturalRadiationReactionMomentumRate`: radiation-reaction momentum
  rate in general and natural ($c = 1$) units.
- `Papers.«arxiv-2603.08456».mechanicalEnergyRate_eq_cmVel_dot_momentumDeriv` and
  `Papers.«arxiv-2603.08456».radiatedPower_balance`: $dH/dt = \mathbf{v}\cdot d\mathbf{p}/dt$
  and radiated power balance $\mathbf{u}\cdot\mathbf{F} - dH/dt = \gamma(v)^2(\mathbf{u} -
  \mathbf{v})\cdot\mathbf{F}$.
- `Papers.«arxiv-2603.08456».superluminalCC_spin_gt_lightSpeed_bound`: strict exceedance
  $\|\mathbf{S}\|^2 > (mc\|\mathbf{r}\|)^2$ in the CM frame when $\|\mathbf{u}\| > c$.

## Source correspondence
- `inertia2.tex:280-284` (`\label{eq:d2qdt2}`, `\label{eq:d2rdt2}`): `lorentzForce`,
  `momentumDeriv_eq_of_cmVelDeriv`, `cmVelDeriv_eq_of_momentumDeriv`,
  `ccAccel_eq_of_cmPosition`, `ccSpeed_sq_invariant_of_ode`.
- `inertia2.tex:294-301`: `radiationReactionMomentumRate`,
  `naturalRadiationReactionMomentumRate`, `radiationReactionMomentumRate_one_eq`,
  `mechanicalEnergyRate_eq_cmVel_dot_momentumDeriv`, `radiatedPower_balance`.
- `inertia2.tex:308`: `lightSpeedCC_spin_eq_bound`, `superluminalCC_spin_gt_lightSpeed_bound`.
-/

public section

namespace Papers.arxiv_2603_08456

open Matrix

/-! ### 1. Lorentz Force and Coupled CM-CC Dynamical System -/

/-- External electromagnetic Lorentz force $\mathbf{F} = e\mathbf{E} + e(\mathbf{u} \times
\mathbf{B})$ evaluated at the center of charge (`inertia2.tex:284`). -/
def lorentzForce (e : ℝ) (E B u : Vec3) : Vec3 :=
  e • E + e • (u ⨯₃ B)

theorem lorentzForce_def (e : ℝ) (E B u : Vec3) :
    lorentzForce e E B u = e • E + e • (u ⨯₃ B) := by
  unfold lorentzForce; rfl

@[simp]
theorem lorentzForce_apply (e : ℝ) (E B u : Vec3) (i : Fin 3) :
    lorentzForce e E B u i = e * E i + e * (u ⨯₃ B) i := by
  unfold lorentzForce; rfl

/-- Work rate of the Lorentz force along $\mathbf{u}$: magnetic term $e(\mathbf{u} \times
\mathbf{B})$ does zero work (`inertia2.tex:284`, `294`). -/
theorem lorentzForce_dot_vel (e : ℝ) (E B u : Vec3) :
    lorentzForce e E B u ⬝ᵥ u = e * (E ⬝ᵥ u) := by
  rw [lorentzForce_def, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have horth : (u ⨯₃ B) ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact dot_self_cross u B
  rw [horth, mul_zero, add_zero]

private lemma hasDerivAt_coord {f : ℝ → Vec3} {f' : Vec3} {t : ℝ}
    (hf : HasDerivAt f f' t) (i : Fin 3) : HasDerivAt (fun s ↦ f s i) (f' i) t :=
  hasDerivAt_pi.1 hf i

private lemma hasDerivAt_dotProduct {f g : ℝ → Vec3} {f' g' : Vec3} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s ⬝ᵥ g s) (f' ⬝ᵥ g t + f t ⬝ᵥ g') t := by
  have h0 := (hasDerivAt_coord hf 0).mul (hasDerivAt_coord hg 0)
  have h1 := (hasDerivAt_coord hf 1).mul (hasDerivAt_coord hg 1)
  have h2 := (hasDerivAt_coord hf 2).mul (hasDerivAt_coord hg 2)
  have heq1 : (fun s ↦ f s ⬝ᵥ g s) =
      fun s ↦ f s 0 * g s 0 + f s 1 * g s 1 + f s 2 * g s 2 := by
    ext s; simp [dotProduct, Fin.sum_univ_three, add_assoc]
  have heq2 : f' ⬝ᵥ g t + f t ⬝ᵥ g' =
      (f' 0 * g t 0 + f t 0 * g' 0) + (f' 1 * g t 1 + f t 1 * g' 1) +
        (f' 2 * g t 2 + f t 2 * g' 2) := by
    simp [dotProduct, Fin.sum_univ_three]; ring
  rw [heq1, heq2]; exact (h0.add h1).add h2

private lemma hasDerivAt_smul_vec3 {φ : ℝ → ℝ} {v : ℝ → Vec3} {φ' : ℝ} {v' : Vec3} {t : ℝ}
    (hφ : HasDerivAt φ φ' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ φ s • v s) (φ' • v t + φ t • v') t :=
  hasDerivAt_pi.2 fun i ↦ by
    have h := hφ.mul (hasDerivAt_coord hv i)
    have hfun : (fun s ↦ (φ s • v s) i) = fun s ↦ φ s * v s i := rfl
    have hval : (φ' • v t + φ t • v') i = φ' * v t i + φ t * v' i := rfl
    rw [hfun, hval]; exact h

private lemma dotProduct_self_pos_of_ne_zero {w : Vec3} (hw : w ≠ 0) : 0 < w ⬝ᵥ w := by
  have hnonneg : 0 ≤ w ⬝ᵥ w := by
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  refine lt_of_le_of_ne hnonneg (fun hzero ↦ hw ?_)
  ext i
  have hsum : w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three, add_assoc] using hzero.symm
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]

private lemma cauchySchwarz_vec3 (v u : Vec3) :
    (v ⬝ᵥ u) ^ 2 ≤ (v ⬝ᵥ v) * (u ⬝ᵥ u) := by
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (v 0 * u 1 - v 1 * u 0),
    sq_nonneg (v 0 * u 2 - v 2 * u 0), sq_nonneg (v 1 * u 2 - v 2 * u 1)]

/-- Time derivative of the Lorentz factor $\gamma(v(s)) = (1 - v(s)^2 / c^2)^{-1/2}$ along a
subluminal trajectory with velocity derivative $d\mathbf{v}/dt = \mathbf{a}_{CM}$:
$d\gamma / dt = \gamma(v)^3 (\mathbf{v} \cdot \mathbf{a}_{CM}) / c^2$. -/
theorem hasDerivAt_lorentzFactor_velSq {c : ℝ} {v : ℝ → Vec3} {a_cm : Vec3} {t : ℝ}
    (hc : c ≠ 0) (hv : HasDerivAt v a_cm t) (hsub : v t ⬝ᵥ v t < c ^ 2) :
    HasDerivAt (fun s ↦ lorentzFactor c (v s ⬝ᵥ v s))
      (lorentzFactor c (v t ⬝ᵥ v t) ^ 3 * ((v t ⬝ᵥ a_cm) / c ^ 2)) t := by
  have hvSq : HasDerivAt (fun s ↦ v s ⬝ᵥ v s) (2 * (v t ⬝ᵥ a_cm)) t := by
    have h := hasDerivAt_dotProduct hv hv
    have heq : a_cm ⬝ᵥ v t + v t ⬝ᵥ a_cm = 2 * (v t ⬝ᵥ a_cm) := by
      rw [dotProduct_comm a_cm (v t)]; ring
    rwa [heq] at h
  have hf : HasDerivAt (fun s ↦ 1 - (v s ⬝ᵥ v s) / c ^ 2)
      (-(2 * (v t ⬝ᵥ a_cm)) / c ^ 2) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).sub (hvSq.div_const (c ^ 2))
    have hfun : (fun s ↦ 1 - (v s ⬝ᵥ v s) / c ^ 2) =
        ((fun _ ↦ (1 : ℝ)) - fun s ↦ (v s ⬝ᵥ v s) / c ^ 2) := rfl
    have hval : -(2 * (v t ⬝ᵥ a_cm)) / c ^ 2 = 0 - 2 * (v t ⬝ᵥ a_cm) / c ^ 2 := by ring
    rw [hfun, hval]; exact h
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hf_pos : 0 < 1 - (v t ⬝ᵥ v t) / c ^ 2 := by
    have hlt : (v t ⬝ᵥ v t) / c ^ 2 < 1 := (div_lt_one hc2).2 hsub
    linarith
  have hrpow := hf.rpow_const (p := -(1 : ℝ) / 2) (Or.inl (ne_of_gt hf_pos))
  have hfun : (fun s ↦ lorentzFactor c (v s ⬝ᵥ v s)) =
      fun s ↦ (1 - (v s ⬝ᵥ v s) / c ^ 2) ^ (-(1 : ℝ) / 2) := by
    ext s; exact lorentzFactor_def c (v s ⬝ᵥ v s)
  have hcube : (1 - (v t ⬝ᵥ v t) / c ^ 2) ^ (-(1 : ℝ) / 2 - 1) =
      lorentzFactor c (v t ⬝ᵥ v t) ^ 3 := by
    rw [lorentzFactor_def]
    have hexp : -(1 : ℝ) / 2 - 1 = (-(1 : ℝ) / 2) * (3 : ℕ) := by norm_num
    rw [hexp, Real.rpow_mul (le_of_lt hf_pos), Real.rpow_natCast]
  have hval : -(2 * (v t ⬝ᵥ a_cm)) / c ^ 2 * (-(1 : ℝ) / 2) *
      (1 - (v t ⬝ᵥ v t) / c ^ 2) ^ (-(1 : ℝ) / 2 - 1) =
      lorentzFactor c (v t ⬝ᵥ v t) ^ 3 * ((v t ⬝ᵥ a_cm) / c ^ 2) := by
    rw [hcube]; ring
  rw [hfun, ← hval]; exact hrpow

/-- Decomposition of the force $\mathbf{F} = d\mathbf{p}/dt$ for relativistic momentum
$\mathbf{p} = \gamma(v) m \mathbf{v}$:
$\mathbf{F} = \gamma(v) m \mathbf{a}_{CM} + ((\mathbf{F}\cdot\mathbf{v})/c^2)\mathbf{v}$
(`inertia2.tex:280-284`). -/
theorem momentumDeriv_eq_of_cmVelDeriv {p v : ℝ → Vec3} {F a_cm : Vec3} {c m t : ℝ}
    (hc : c ≠ 0) (hv : HasDerivAt v a_cm t) (hsub : v t ⬝ᵥ v t < c ^ 2)
    (hp_eq : ∀ s, p s = (lorentzFactor c (v s ⬝ᵥ v s) * m) • v s)
    (hp : HasDerivAt p F t) :
    F = (lorentzFactor c (v t ⬝ᵥ v t) * m) • a_cm + ((F ⬝ᵥ v t) / c ^ 2) • v t := by
  set γ : ℝ := lorentzFactor c (v t ⬝ᵥ v t)
  have hγ : HasDerivAt (fun s ↦ lorentzFactor c (v s ⬝ᵥ v s) * m)
      (γ ^ 3 * ((v t ⬝ᵥ a_cm) / c ^ 2) * m) t :=
    (hasDerivAt_lorentzFactor_velSq hc hv hsub).mul_const m
  have hp' : HasDerivAt p
      ((γ ^ 3 * ((v t ⬝ᵥ a_cm) / c ^ 2) * m) • v t + (γ * m) • a_cm) t := by
    have hsmul := hasDerivAt_smul_vec3 hγ hv
    have hfun : (fun s ↦ (lorentzFactor c (v s ⬝ᵥ v s) * m) • v s) = p := by
      ext s i; exact congr_fun (hp_eq s).symm i
    rwa [hfun] at hsmul
  have hF : F = (γ ^ 3 * ((v t ⬝ᵥ a_cm) / c ^ 2) * m) • v t + (γ * m) • a_cm := hp.unique hp'
  have hFv : F ⬝ᵥ v t = γ ^ 3 * m * (v t ⬝ᵥ a_cm) := by
    rw [hF, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      dotProduct_comm a_cm (v t)]
    have hid := one_add_lorentzFactor_sq_mul_div hc hsub
    change 1 + γ ^ 2 * ((v t ⬝ᵥ v t) / c ^ 2) = γ ^ 2 at hid
    calc
      γ ^ 3 * ((v t ⬝ᵥ a_cm) / c ^ 2) * m * (v t ⬝ᵥ v t) + γ * m * (v t ⬝ᵥ a_cm)
          = γ * m * (v t ⬝ᵥ a_cm) * (1 + γ ^ 2 * ((v t ⬝ᵥ v t) / c ^ 2)) := by ring
      _ = γ * m * (v t ⬝ᵥ a_cm) * γ ^ 2 := by rw [hid]
      _ = γ ^ 3 * m * (v t ⬝ᵥ a_cm) := by ring
  have hcoeff : γ ^ 3 * ((v t ⬝ᵥ a_cm) / c ^ 2) * m = (F ⬝ᵥ v t) / c ^ 2 := by
    rw [hFv]; ring
  calc
    F = (γ ^ 3 * ((v t ⬝ᵥ a_cm) / c ^ 2) * m) • v t + (γ * m) • a_cm := hF
    _ = ((F ⬝ᵥ v t) / c ^ 2) • v t + (γ * m) • a_cm := by rw [hcoeff]
    _ = (γ * m) • a_cm + ((F ⬝ᵥ v t) / c ^ 2) • v t := add_comm _ _

/-- Center-of-mass acceleration equation (`inertia2.tex:280`, equation `\label{eq:d2qdt2}`):
$d\mathbf{v}/dt = (m\gamma(v))^{-1}[\mathbf{F} - (\mathbf{v}/c^2)(\mathbf{F}\cdot\mathbf{v})]$. -/
theorem cmVelDeriv_eq_of_momentumDeriv {p v : ℝ → Vec3} {F a_cm : Vec3} {c m t : ℝ}
    (hc : c ≠ 0) (hm : m ≠ 0) (hv : HasDerivAt v a_cm t) (hsub : v t ⬝ᵥ v t < c ^ 2)
    (hp_eq : ∀ s, p s = (lorentzFactor c (v s ⬝ᵥ v s) * m) • v s)
    (hp : HasDerivAt p F t) :
    a_cm = (1 / (m * lorentzFactor c (v t ⬝ᵥ v t))) • (F - ((F ⬝ᵥ v t) / c ^ 2) • v t) := by
  have hF := momentumDeriv_eq_of_cmVelDeriv hc hv hsub hp_eq hp
  have hmγ : m * lorentzFactor c (v t ⬝ᵥ v t) ≠ 0 :=
    mul_ne_zero hm (ne_of_gt (lorentzFactor_pos hc hsub))
  have hdiff : F - ((F ⬝ᵥ v t) / c ^ 2) • v t = (m * lorentzFactor c (v t ⬝ᵥ v t)) • a_cm := by
    calc
      F - ((F ⬝ᵥ v t) / c ^ 2) • v t
          = ((lorentzFactor c (v t ⬝ᵥ v t) * m) • a_cm + ((F ⬝ᵥ v t) / c ^ 2) • v t) -
              ((F ⬝ᵥ v t) / c ^ 2) • v t := by rw [← hF]
      _ = (lorentzFactor c (v t ⬝ᵥ v t) * m) • a_cm := add_sub_cancel_right _ _
      _ = (m * lorentzFactor c (v t ⬝ᵥ v t)) • a_cm := by rw [mul_comm]
  rw [hdiff, smul_smul, one_div_mul_cancel hmγ, one_smul]

/-- Positivity of $c^2 - \mathbf{v}\cdot\mathbf{u}$ when $\|\mathbf{v}\|^2 < c^2$ and
$\|\mathbf{u}\|^2 = c^2$, proved via Cauchy-Schwarz. -/
theorem sub_dotProduct_pos_of_subluminal_lightSpeed {v u : Vec3} {c : ℝ}
    (hc : 0 < c) (hv : v ⬝ᵥ v < c ^ 2) (hu : u ⬝ᵥ u = c ^ 2) :
    0 < c ^ 2 - v ⬝ᵥ u := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hlt : (v ⬝ᵥ u) ^ 2 < (c ^ 2) ^ 2 := by
    calc
      (v ⬝ᵥ u) ^ 2 ≤ (v ⬝ᵥ v) * (u ⬝ᵥ u) := cauchySchwarz_vec3 v u
      _ = (v ⬝ᵥ v) * c ^ 2 := by rw [hu]
      _ < c ^ 2 * c ^ 2 := mul_lt_mul_of_pos_right hv hc2
      _ = (c ^ 2) ^ 2 := by ring
  have hvu : v ⬝ᵥ u < c ^ 2 := by nlinarith [sq_nonneg (v ⬝ᵥ u + c ^ 2)]
  linarith

/-- Center-of-charge acceleration equation (`inertia2.tex:282`, equation `\label{eq:d2rdt2}`):
inverting $\mathbf{q} = \mathbf{r} + [(c^2 - \mathbf{v}\cdot\mathbf{u})/a^2]\mathbf{a}$ gives
$c^2 - \mathbf{v}\cdot\mathbf{u} > 0$, $(\mathbf{q} - \mathbf{r})^2 \neq 0$, and $\mathbf{a} =
[(c^2 - \mathbf{v}\cdot\mathbf{u})/(\mathbf{q} - \mathbf{r})^2](\mathbf{q} - \mathbf{r})$. -/
theorem ccAccel_eq_of_cmPosition {q r v u a : Vec3} {c : ℝ}
    (hc : 0 < c) (hv : v ⬝ᵥ v < c ^ 2) (hu : u ⬝ᵥ u = c ^ 2) (ha : a ≠ 0)
    (hq : q = r + ((c ^ 2 - v ⬝ᵥ u) / (a ⬝ᵥ a)) • a) :
    0 < c ^ 2 - v ⬝ᵥ u ∧ (q - r) ⬝ᵥ (q - r) ≠ 0 ∧
      a = ((c ^ 2 - v ⬝ᵥ u) / ((q - r) ⬝ᵥ (q - r))) • (q - r) := by
  have hnum_pos : 0 < c ^ 2 - v ⬝ᵥ u := sub_dotProduct_pos_of_subluminal_lightSpeed hc hv hu
  have haSq_pos : 0 < a ⬝ᵥ a := dotProduct_self_pos_of_ne_zero ha
  set k : ℝ := (c ^ 2 - v ⬝ᵥ u) / (a ⬝ᵥ a)
  have hk_ne : k ≠ 0 := div_ne_zero (ne_of_gt hnum_pos) (ne_of_gt haSq_pos)
  have hqr : q - r = k • a := by rw [hq, add_sub_cancel_left]
  have hqrSq : (q - r) ⬝ᵥ (q - r) = k ^ 2 * (a ⬝ᵥ a) := by
    rw [hqr, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  have hqrSq_ne : (q - r) ⬝ᵥ (q - r) ≠ 0 := by
    rw [hqrSq]; exact mul_ne_zero (pow_ne_zero 2 hk_ne) (ne_of_gt haSq_pos)
  refine ⟨hnum_pos, hqrSq_ne, ?_⟩
  rw [hqrSq, hqr, smul_smul]
  have haSq_ne : a ⬝ᵥ a ≠ 0 := ne_of_gt haSq_pos
  have hcoeff : (c ^ 2 - v ⬝ᵥ u) / (k ^ 2 * (a ⬝ᵥ a)) * k = 1 := by
    dsimp [k]; field_simp [ne_of_gt hnum_pos, haSq_ne]
  rw [hcoeff, one_smul]

/-- Preservation of $\|\mathbf{u}\|^2$ under the first-order center-of-charge ODE
(`inertia2.tex:282-284`): whenever $d\mathbf{u}/dt$ is proportional to $\mathbf{q} - \mathbf{r}$
and $(\mathbf{q} - \mathbf{r})\cdot\mathbf{u} = 0$, $d(\mathbf{u}\cdot\mathbf{u})/dt = 0$. -/
theorem ccSpeed_sq_invariant_of_ode {u : ℝ → Vec3} {a v q r : Vec3} {c dSq t : ℝ}
    (hu : HasDerivAt u a t)
    (ha : a = ((c ^ 2 - v ⬝ᵥ u t) / dSq) • (q - r))
    (horth : (q - r) ⬝ᵥ u t = 0) :
    HasDerivAt (fun s ↦ u s ⬝ᵥ u s) 0 t := by
  have h := hasDerivAt_dotProduct hu hu
  have hau : a ⬝ᵥ u t = 0 := by rw [ha, smul_dotProduct, smul_eq_mul, horth, mul_zero]
  have hua : u t ⬝ᵥ a = 0 := by rw [dotProduct_comm, hau]
  have hzero : a ⬝ᵥ u t + u t ⬝ᵥ a = 0 := by rw [hau, hua, add_zero]
  rwa [hzero] at h

/-! ### 2. Radiation Reaction and Energy-Momentum Balance -/

/-- Radiation-reaction modified momentum rate in general units (`inertia2.tex:298`):
$d\mathbf{p}/dt = \mathbf{F} - (\gamma(v)^2 / c^2)[(\mathbf{u} - \mathbf{v})\cdot\mathbf{F}]
\mathbf{v}$. -/
noncomputable def radiationReactionMomentumRate (c : ℝ) (v u F : Vec3) : Vec3 :=
  F - (lorentzFactor c (v ⬝ᵥ v) ^ 2 / c ^ 2) • (((u - v) ⬝ᵥ F) • v)

theorem radiationReactionMomentumRate_def (c : ℝ) (v u F : Vec3) :
    radiationReactionMomentumRate c v u F =
      F - (lorentzFactor c (v ⬝ᵥ v) ^ 2 / c ^ 2) • (((u - v) ⬝ᵥ F) • v) := by
  unfold radiationReactionMomentumRate; rfl

@[simp]
theorem radiationReactionMomentumRate_apply (c : ℝ) (v u F : Vec3) (i : Fin 3) :
    radiationReactionMomentumRate c v u F i =
      F i - (lorentzFactor c (v ⬝ᵥ v) ^ 2 / c ^ 2) * (((u - v) ⬝ᵥ F) * v i) := by
  unfold radiationReactionMomentumRate; rfl

/-- Radiation-reaction modified momentum rate in natural units $c = 1$ (`inertia2.tex:298`):
$d\mathbf{p}/dt = \mathbf{F} - \gamma(v)^2[(\mathbf{u} - \mathbf{v})\cdot\mathbf{F}]\mathbf{v}$. -/
noncomputable def naturalRadiationReactionMomentumRate (v u F : Vec3) : Vec3 :=
  F - (lorentzFactor 1 (v ⬝ᵥ v) ^ 2) • (((u - v) ⬝ᵥ F) • v)

theorem naturalRadiationReactionMomentumRate_def (v u F : Vec3) :
    naturalRadiationReactionMomentumRate v u F =
      F - (lorentzFactor 1 (v ⬝ᵥ v) ^ 2) • (((u - v) ⬝ᵥ F) • v) := by
  unfold naturalRadiationReactionMomentumRate; rfl

@[simp]
theorem naturalRadiationReactionMomentumRate_apply (v u F : Vec3) (i : Fin 3) :
    naturalRadiationReactionMomentumRate v u F i =
      F i - lorentzFactor 1 (v ⬝ᵥ v) ^ 2 * (((u - v) ⬝ᵥ F) * v i) := by
  unfold naturalRadiationReactionMomentumRate; rfl

/-- Specialization of `radiationReactionMomentumRate` to natural units $c = 1$ matches the
displayed equation in `inertia2.tex:298` verbatim. -/
theorem radiationReactionMomentumRate_one_eq (v u F : Vec3) :
    radiationReactionMomentumRate 1 v u F = naturalRadiationReactionMomentumRate v u F := by
  rw [radiationReactionMomentumRate_def, naturalRadiationReactionMomentumRate_def]; simp

/-- Mechanical energy rate $dH/dt = \mathbf{v} \cdot d\mathbf{p}/dt$ (`inertia2.tex:294`, `300`)
from differentiating $H^2 - \mathbf{p}^2 c^2 = m^2 c^4$ and substituting
$\mathbf{p} = (H / c^2)\mathbf{v}$. -/
theorem mechanicalEnergyRate_eq_cmVel_dot_momentumDeriv {H : ℝ → ℝ} {p : ℝ → Vec3}
    {v dPdt : Vec3} {c m dHdt t : ℝ}
    (hc : c ≠ 0) (hH_ne : H t ≠ 0)
    (hH : HasDerivAt H dHdt t) (hp : HasDerivAt p dPdt t)
    (hmass : ∀ s, H s ^ 2 - (p s ⬝ᵥ p s) * c ^ 2 = m ^ 2 * c ^ 4)
    (hp_eq : p t = (H t / c ^ 2) • v) :
    dHdt = v ⬝ᵥ dPdt := by
  have hH2 : HasDerivAt (fun s ↦ H s ^ 2) (2 * H t * dHdt) t := by
    have h := hH.mul hH
    have hfun : (fun s ↦ H s ^ 2) = fun s ↦ H s * H s := by ext s; ring
    have hval : 2 * H t * dHdt = dHdt * H t + H t * dHdt := by ring
    rw [hfun, hval]; exact h
  have hp2 : HasDerivAt (fun s ↦ (p s ⬝ᵥ p s) * c ^ 2) (2 * (p t ⬝ᵥ dPdt) * c ^ 2) t := by
    have h := (hasDerivAt_dotProduct hp hp).mul_const (c ^ 2)
    have hval : (dPdt ⬝ᵥ p t + p t ⬝ᵥ dPdt) * c ^ 2 = 2 * (p t ⬝ᵥ dPdt) * c ^ 2 := by
      rw [dotProduct_comm dPdt (p t)]; ring
    rwa [hval] at h
  have hconst : HasDerivAt (fun s ↦ H s ^ 2 - (p s ⬝ᵥ p s) * c ^ 2) 0 t := by
    have hfun : (fun s ↦ H s ^ 2 - (p s ⬝ᵥ p s) * c ^ 2) = fun _ ↦ m ^ 2 * c ^ 4 := by
      ext s; exact hmass s
    rw [hfun]; exact hasDerivAt_const t (m ^ 2 * c ^ 4)
  have hzero : 2 * H t * dHdt - 2 * (p t ⬝ᵥ dPdt) * c ^ 2 = 0 :=
    (hH2.sub hp2).unique hconst
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hmul : H t * dHdt = H t * (v ⬝ᵥ dPdt) := by
    rw [hp_eq, smul_dotProduct, smul_eq_mul] at hzero
    have hcancel : ((H t / c ^ 2) * (v ⬝ᵥ dPdt)) * c ^ 2 = H t * (v ⬝ᵥ dPdt) := by
      field_simp [hc2]
    linarith
  exact mul_left_cancel₀ hH_ne hmul

/-- Inner product of $\mathbf{v}$ with the radiation-reaction momentum rate
(`inertia2.tex:298-300`):
$\mathbf{v} \cdot d\mathbf{p}/dt = \mathbf{u}\cdot\mathbf{F} - \gamma(v)^2 (\mathbf{u} -
\mathbf{v})\cdot\mathbf{F}$. -/
theorem cmVel_dot_radiationReactionMomentumRate {c : ℝ} (hc : c ≠ 0)
    {v u F : Vec3} (hv : v ⬝ᵥ v < c ^ 2) :
    v ⬝ᵥ radiationReactionMomentumRate c v u F =
      u ⬝ᵥ F - lorentzFactor c (v ⬝ᵥ v) ^ 2 * ((u - v) ⬝ᵥ F) := by
  rw [radiationReactionMomentumRate_def, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  have hid := one_add_lorentzFactor_sq_mul_div hc hv
  have huv : u ⬝ᵥ F = v ⬝ᵥ F + (u - v) ⬝ᵥ F := by rw [sub_dotProduct]; ring
  calc
    v ⬝ᵥ F - lorentzFactor c (v ⬝ᵥ v) ^ 2 / c ^ 2 * (((u - v) ⬝ᵥ F) * (v ⬝ᵥ v))
        = v ⬝ᵥ F - ((u - v) ⬝ᵥ F) * (lorentzFactor c (v ⬝ᵥ v) ^ 2 * ((v ⬝ᵥ v) / c ^ 2)) := by
          ring
    _ = v ⬝ᵥ F - ((u - v) ⬝ᵥ F) * (lorentzFactor c (v ⬝ᵥ v) ^ 2 - 1) := by
          have hsub : lorentzFactor c (v ⬝ᵥ v) ^ 2 * ((v ⬝ᵥ v) / c ^ 2) =
              lorentzFactor c (v ⬝ᵥ v) ^ 2 - 1 := by linarith
          rw [hsub]
    _ = (v ⬝ᵥ F + (u - v) ⬝ᵥ F) - lorentzFactor c (v ⬝ᵥ v) ^ 2 * ((u - v) ⬝ᵥ F) := by ring
    _ = u ⬝ᵥ F - lorentzFactor c (v ⬝ᵥ v) ^ 2 * ((u - v) ⬝ᵥ F) := by rw [← huv]

/-- Energy-radiation power balance (`inertia2.tex:294-301`): when $d\mathbf{p}/dt$ includes the
radiation-reaction term, $dH/dt = \mathbf{u}\cdot\mathbf{F} - \gamma(v)^2 (\mathbf{u} -
\mathbf{v})\cdot\mathbf{F}$ and the radiated power $\mathbf{u}\cdot\mathbf{F} - dH/dt$ equals
$\gamma(v)^2 (\mathbf{u} - \mathbf{v})\cdot\mathbf{F}$. -/
theorem radiatedPower_balance {H : ℝ → ℝ} {p : ℝ → Vec3}
    {v u F : Vec3} {c m dHdt t : ℝ}
    (hc : c ≠ 0) (hv : v ⬝ᵥ v < c ^ 2) (hH_ne : H t ≠ 0)
    (hH : HasDerivAt H dHdt t)
    (hp : HasDerivAt p (radiationReactionMomentumRate c v u F) t)
    (hmass : ∀ s, H s ^ 2 - (p s ⬝ᵥ p s) * c ^ 2 = m ^ 2 * c ^ 4)
    (hp_eq : p t = (H t / c ^ 2) • v) :
    dHdt = u ⬝ᵥ F - lorentzFactor c (v ⬝ᵥ v) ^ 2 * ((u - v) ⬝ᵥ F) ∧
      u ⬝ᵥ F - dHdt = lorentzFactor c (v ⬝ᵥ v) ^ 2 * ((u - v) ⬝ᵥ F) := by
  have hdH := mechanicalEnergyRate_eq_cmVel_dot_momentumDeriv hc hH_ne hH hp hmass hp_eq
  rw [cmVel_dot_radiationReactionMomentumRate hc hv] at hdH
  refine ⟨hdH, ?_⟩; linarith

/-- Natural-units ($c = 1$) specialization of `radiatedPower_balance` (`inertia2.tex:298-300`):
the radiated power $\mathbf{u}\cdot\mathbf{F} - dH/dt$ equals $\gamma(v)^2 (\mathbf{u} -
\mathbf{v})\cdot\mathbf{F}$. -/
theorem naturalRadiatedPower_balance {H : ℝ → ℝ} {p : ℝ → Vec3}
    {v u F : Vec3} {m dHdt t : ℝ}
    (hv : v ⬝ᵥ v < 1) (hH_ne : H t ≠ 0) (hH : HasDerivAt H dHdt t)
    (hp : HasDerivAt p (naturalRadiationReactionMomentumRate v u F) t)
    (hmass : ∀ s, H s ^ 2 - (p s ⬝ᵥ p s) * 1 ^ 2 = m ^ 2 * 1 ^ 4)
    (hp_eq : p t = (H t / 1 ^ 2) • v) :
    u ⬝ᵥ F - dHdt = lorentzFactor 1 (v ⬝ᵥ v) ^ 2 * ((u - v) ⬝ᵥ F) := by
  have hp' : HasDerivAt p (radiationReactionMomentumRate 1 v u F) t := by
    rwa [radiationReactionMomentumRate_one_eq]
  have hv' : v ⬝ᵥ v < 1 ^ 2 := by simpa using hv
  exact (radiatedPower_balance one_ne_zero hv' hH_ne hH hp' hmass hp_eq).2

/-! ### 3. Superluminal Center-of-Charge Spin Bound in the CM Frame -/

private lemma cross_dot_self_eq (r u : Vec3) :
    (r ⨯₃ u) ⬝ᵥ (r ⨯₃ u) = (r ⬝ᵥ r) * (u ⬝ᵥ u) - (r ⬝ᵥ u) ^ 2 := by
  have hc0 : (r ⨯₃ u) 0 = r 1 * u 2 - r 2 * u 1 := by simp [cross_apply]
  have hc1 : (r ⨯₃ u) 1 = r 2 * u 0 - r 0 * u 2 := by simp [cross_apply]
  have hc2 : (r ⨯₃ u) 2 = r 0 * u 1 - r 1 * u 0 := by simp [cross_apply]
  simp only [dotProduct, Fin.sum_univ_three, hc0, hc1, hc2]; ring

/-- Light-speed benchmark for CM-frame spin $\mathbf{S} = -m(\mathbf{r} \times \mathbf{u})$
(`inertia2.tex:161-164`): when $\mathbf{r} \perp \mathbf{u}$ and $\|\mathbf{u}\|^2 = c^2$,
$\|\mathbf{S}\|^2 = (mc)^2 \|\mathbf{r}\|^2$. -/
theorem lightSpeedCC_spin_eq_bound {S r u : Vec3} {m c : ℝ}
    (hS : S = -m • (r ⨯₃ u)) (horth : r ⬝ᵥ u = 0) (hu : u ⬝ᵥ u = c ^ 2) :
    S ⬝ᵥ S = (m * c) ^ 2 * (r ⬝ᵥ r) := by
  rw [hS, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, cross_dot_self_eq, horth, hu]
  ring

/-- Superluminal center-of-charge spin bound in the center-of-mass frame (`inertia2.tex:308`):
when $\mathbf{S} = -m(\mathbf{r} \times \mathbf{u})$ with $m > 0$, $c > 0$, $\mathbf{r} \perp
\mathbf{u}$, and $\mathbf{r} \neq \mathbf{0}$, superluminal motion $\|\mathbf{u}\|^2 > c^2$ of
the center of charge implies $\|\mathbf{S}\|^2 > (mc)^2 \|\mathbf{r}\|^2$. -/
theorem superluminalCC_spin_gt_lightSpeed_bound {S r u : Vec3} {m c : ℝ}
    (hm : 0 < m) (_hc : 0 < c) (hS : S = -m • (r ⨯₃ u))
    (horth : r ⬝ᵥ u = 0) (hr : r ≠ 0) (hu : c ^ 2 < u ⬝ᵥ u) :
    (m * c) ^ 2 * (r ⬝ᵥ r) < S ⬝ᵥ S := by
  have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
  have hr2 : 0 < r ⬝ᵥ r := dotProduct_self_pos_of_ne_zero hr
  have hS_sq : S ⬝ᵥ S = m ^ 2 * (r ⬝ᵥ r) * (u ⬝ᵥ u) := by
    rw [hS, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, cross_dot_self_eq, horth]
    ring
  have hbound_sq : (m * c) ^ 2 * (r ⬝ᵥ r) = m ^ 2 * (r ⬝ᵥ r) * c ^ 2 := by ring
  rw [hS_sq, hbound_sq]; exact mul_lt_mul_of_pos_left hu (mul_pos hm2 hr2)

end Papers.arxiv_2603_08456
