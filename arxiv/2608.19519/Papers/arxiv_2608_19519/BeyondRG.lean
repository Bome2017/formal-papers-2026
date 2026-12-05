module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, "Beyond
   Integrability Preserving Renormalization-Group Protocol in Non-Hermitian Hamiltonians with
   Time-Dependent Interaction Strengths", arXiv:2608.19519 (v1),
   https://arxiv.org/abs/2608.19519v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19519.StaticRG
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Beyond the RG Protocol: Integrable Trajectories and Shifted Limit Cycles

Formalization of the time-dependent integrability trajectories, strict inclusion of the
renormalization-group (RG) protocol, shifted limit cycles, dynamical invariants, and geometric
structure from Parameshwar R. Pasnoori, *Beyond Integrability Preserving Renormalization-Group
Protocol in Non-Hermitian Hamiltonians with Time-Dependent Interaction Strengths*,
`arXiv:2608.19519v1` (`main.tex:133, 187, 200-204, 242-267`, `fig2.pdf`), under standard Lean
axioms.

## Main declarations

- `invLinearCoupling`, `forall_linear_ne_zero_iff`, `invLinearCoupling_ne_zero`: inverse-linear
  coupling strength $J(t) = (a t + b)^{-1}$ and its exact nonvanishing criterion
  (`main.tex:249`).
- `hasDerivAt_inv_invLinearCoupling`, `hasDerivAt_invLinearCoupling`,
  `invLinearCoupling_eq_of_hasDerivAt_inv`, `im_inv_invLinearCoupling_const_iff`: ODE
  characterization $\frac{d}{dt}(1/J) = a$, uniqueness, and constancy of $\mathrm{Im}(1/J(t))$
  if and only if $\mathrm{Im}(a) = 0$ (`main.tex:249, 257`).
- `universalCoupling`, `universalCoupling_invLinearCoupling_shift`, `inv_invLinearCoupling_shift`,
  `exists_affine_of_continuous_shift_const`, `tendsto_bareCouplingParam_invLinearCoupling`:
  shifted-argument consistency $g(z \pm L) = g(z) \pm \kappa$, Cauchy functional equation
  characterization of affine functions, and universal small-coupling asymptotics
  (`main.tex:133, 187, 244-249`).
- `invLinearCoupling_eq_rgTrajectory`, `invLinearCoupling_real_eq_rgTrajectory`,
  `not_exists_reparam_rgTrajectory_of_im_ne_zero`, `integrableTrajectories`,
  `rgProtocolTrajectories`, `strictRGFlowTrajectories`,
  `strictRGFlowTrajectories_ssubset_rgProtocolTrajectories`,
  `rgProtocolTrajectories_ssubset_integrableTrajectories`: strict hierarchy
  $\mathrm{strictRG} \subsetneq \mathrm{RG\text{-}protocol} \subsetneq \mathrm{integrable}$
  (`main.tex:255-264`).
- `integrableCenter`, `integrableRadius`, `invLinearCoupling_mem_sphere`,
  `invLinearCoupling_bijOn`, `integrableCenter_slope_eq`,
  `integrableCenter_slope_strictAntiOn`, `angularVelocity_invLinearCoupling`,
  `fig2_quadrant_orientation_witness`, `exists_all_static_phases_of_im_ne_zero`: shifted
  limit-cycle circle geometry, center-line slope monotonicity, signed angular velocity, and
  crossing of all three static phase regions (`main.tex:200-204, 264`,
  `fig2.pdf`).

## Source correspondence

Corresponds to `main.tex:133, 187, 200-204, 242-267` (`\label{intstrength}`,
`fig2.pdf`) of `arXiv:2608.19519v1`.
-/

public section

namespace Papers.arxiv_2608_19519

open Filter
open scoped Topology

/-! ### Inverse-linear coupling trajectories and nonvanishing -/

/-- Inverse-linear time-dependent coupling strength $J(t) = (a t + b)^{-1}$. -/
noncomputable def invLinearCoupling (a b : ℂ) (t : ℝ) : ℂ :=
  (a * t + b)⁻¹

theorem invLinearCoupling_def :
    invLinearCoupling = fun (a b : ℂ) (t : ℝ) ↦ (a * t + b)⁻¹ := by
  rfl

@[simp]
theorem invLinearCoupling_apply (a b : ℂ) (t : ℝ) :
    invLinearCoupling a b t = (a * t + b)⁻¹ := by
  rfl

/-- Inverse of `invLinearCoupling`, holding unconditionally via `inv_inv`. -/
theorem inv_invLinearCoupling (a b : ℂ) (t : ℝ) :
    (invLinearCoupling a b t)⁻¹ = a * t + b := by
  rw [invLinearCoupling_apply, inv_inv]

private theorem im_mul_star (a b : ℂ) :
    (a * star b).im = a.im * b.re - a.re * b.im := by
  simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem mul_star_sub_star_mul (a b : ℂ) :
    a * star b - star a * b = 2 * Complex.I * ((a * star b).im : ℂ) := by
  apply Complex.ext
  · simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  · simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring

/-- Exact characterization of when $a t + b \neq 0$ for all real times $t \in \mathbb{R}$. -/
theorem forall_linear_ne_zero_iff (a b : ℂ) :
    (∀ t : ℝ, a * t + b ≠ 0) ↔ (a * star b).im ≠ 0 ∨ (a = 0 ∧ b ≠ 0) := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inr ⟨ha, by simpa [ha] using h 0⟩
    · refine Or.inl fun him ↦ ?_
      let t : ℝ := (-b / a).re
      have htim : (-b / a).im = 0 := by
        rw [Complex.div_im, Complex.neg_re, Complex.neg_im]
        have him' : a.im * b.re - a.re * b.im = 0 := by rw [← im_mul_star, him]
        field_simp [(Complex.normSq_pos.mpr ha).ne']
        linarith
      have ht : (t : ℂ) = -b / a := Complex.ext rfl (by simpa using htim.symm)
      have h0 : a * (t : ℂ) + b = 0 := by
        rw [ht]
        field_simp [ha]
        ring
      exact h t h0
  · intro h t ht
    rcases h with him | ⟨ha, hb⟩
    · have hb : b = -a * (t : ℂ) := by linear_combination ht
      apply him
      rw [hb]
      simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    · exact hb (by simpa [ha] using ht)

/-- Everywhere nonvanishing of `invLinearCoupling a b` under the exact linear nonvanishing
condition. -/
theorem invLinearCoupling_ne_zero {a b : ℂ}
    (h : (a * star b).im ≠ 0 ∨ (a = 0 ∧ b ≠ 0)) (t : ℝ) :
    invLinearCoupling a b t ≠ 0 :=
  inv_ne_zero ((forall_linear_ne_zero_iff a b).mpr h t)

/-- Equivalence of everywhere nonvanishing for `invLinearCoupling a b` with the algebraic
condition $\mathrm{Im}(a \bar{b}) \neq 0 \lor (a = 0 \land b \neq 0)$. -/
theorem forall_invLinearCoupling_ne_zero_iff (a b : ℂ) :
    (∀ t : ℝ, invLinearCoupling a b t ≠ 0) ↔ (a * star b).im ≠ 0 ∨ (a = 0 ∧ b ≠ 0) := by
  simp only [invLinearCoupling_apply, ne_eq, inv_eq_zero]
  exact forall_linear_ne_zero_iff a b

/-! ### ODE characterization and uniqueness -/

/-- Inverse of `invLinearCoupling a b` satisfies $\frac{d}{dt}(1/J) = a$. -/
theorem hasDerivAt_inv_invLinearCoupling (a b : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (invLinearCoupling a b s)⁻¹) a t := by
  have heq : (fun s : ℝ ↦ (invLinearCoupling a b s)⁻¹) = fun s : ℝ ↦ a * (s : ℂ) + b := by
    ext s
    exact inv_invLinearCoupling a b s
  rw [heq]
  have hofReal : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  simpa using (hofReal.const_mul a).add_const b

/-- At any time $t$ with $a t + b \neq 0$, `invLinearCoupling a b` satisfies
$\frac{dJ}{dt} = -a J(t)^2$. -/
theorem hasDerivAt_invLinearCoupling {a b : ℂ} {t : ℝ} (ht : a * t + b ≠ 0) :
    HasDerivAt (invLinearCoupling a b) (-a * (invLinearCoupling a b t) ^ 2) t := by
  let w : ℝ → ℂ := fun s ↦ a * (s : ℂ) + b
  have hofReal : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have hw : HasDerivAt w a t := by simpa [w] using (hofReal.const_mul a).add_const b
  have hinv : HasDerivAt (fun s ↦ (w s)⁻¹) (-a / w t ^ 2) t := hw.inv ht
  have heq : (fun s ↦ (w s)⁻¹) = invLinearCoupling a b := rfl
  rw [heq] at hinv
  exact hinv.congr_deriv <| by
    rw [invLinearCoupling_apply]
    change -a / w t ^ 2 = -a * (w t)⁻¹ ^ 2
    rw [div_eq_mul_inv, inv_pow]

/-- Exact value of `deriv (invLinearCoupling a b) t` when $a t + b \neq 0$. -/
theorem deriv_invLinearCoupling {a b : ℂ} {t : ℝ} (ht : a * t + b ≠ 0) :
    deriv (invLinearCoupling a b) t = -a * (invLinearCoupling a b t) ^ 2 :=
  (hasDerivAt_invLinearCoupling ht).deriv

/-- Uniqueness of solutions to $\frac{d}{dt}(1/J) = a$. -/
theorem invLinearCoupling_eq_of_hasDerivAt_inv {J : ℝ → ℂ} {a : ℂ}
    (hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ (J s)⁻¹) a t) (t : ℝ) :
    (J t)⁻¹ = a * t + (J 0)⁻¹ ∧ J t = invLinearCoupling a (J 0)⁻¹ t := by
  let g : ℝ → ℂ := fun s ↦ (J s)⁻¹ - a * (s : ℂ)
  have hg_hasDeriv : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have hofReal : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) (1 : ℂ) s := by
      simpa using (hasDerivAt_id s).ofReal_comp
    have hlin : HasDerivAt (fun u : ℝ ↦ a * (u : ℂ)) a s := by
      simpa using hofReal.const_mul a
    have hsub := (hderiv s).sub hlin
    rw [sub_self] at hsub
    exact hsub
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg_hasDeriv s).differentiableAt)
      (fun s ↦ (hg_hasDeriv s).deriv) t 0
  have hinv : (J t)⁻¹ = a * t + (J 0)⁻¹ := by
    dsimp [g] at hconst
    simp only [mul_zero, sub_zero] at hconst
    linear_combination hconst
  exact ⟨hinv, by rw [invLinearCoupling_apply, ← hinv, inv_inv]⟩

/-- Real part of $(J(t))^{-1}$ along `invLinearCoupling a b`. -/
theorem re_inv_invLinearCoupling (a b : ℂ) (t : ℝ) :
    ((invLinearCoupling a b t)⁻¹).re = a.re * t + b.re := by
  rw [inv_invLinearCoupling]
  simp

/-- Imaginary part of $(J(t))^{-1}$ along `invLinearCoupling a b`. -/
theorem im_inv_invLinearCoupling (a b : ℂ) (t : ℝ) :
    ((invLinearCoupling a b t)⁻¹).im = a.im * t + b.im := by
  rw [inv_invLinearCoupling]
  simp

/-- $\mathrm{Im}(J(t)^{-1})$ is constant in time if and only if $\mathrm{Im}(a) = 0$. -/
theorem im_inv_invLinearCoupling_const_iff (a b : ℂ) :
    (∃ c : ℝ, ∀ t : ℝ, ((invLinearCoupling a b t)⁻¹).im = c) ↔ a.im = 0 := by
  constructor
  · rintro ⟨c, hc⟩
    have h0 := hc 0
    have h1 := hc 1
    rw [im_inv_invLinearCoupling, mul_zero, zero_add] at h0
    rw [im_inv_invLinearCoupling, mul_one] at h1
    linarith
  · intro ha
    exact ⟨b.im, fun t ↦ by rw [im_inv_invLinearCoupling, ha, zero_mul, zero_add]⟩

/-! ### Consistency conditions, Cauchy functional equation, and universal regime -/

/-- Universal coupling function $g(z) = (2 J(-z))^{-1}$ matching $z = x - t = -(t - x)$. -/
noncomputable def universalCoupling (J : ℝ → ℂ) (z : ℝ) : ℂ :=
  (2 * J (-z))⁻¹

theorem universalCoupling_def :
    universalCoupling = fun (J : ℝ → ℂ) (z : ℝ) ↦ (2 * J (-z))⁻¹ := by
  rfl

@[simp]
theorem universalCoupling_apply (J : ℝ → ℂ) (z : ℝ) :
    universalCoupling J z = (2 * J (-z))⁻¹ := by
  rfl

/-- Shift identity $g(z \pm L) = g(z) \pm \kappa$ for `universalCoupling (invLinearCoupling a b)`
with $\kappa = -a L / 2$. -/
theorem universalCoupling_invLinearCoupling_shift (a b : ℂ) (z L : ℝ) :
    let g := universalCoupling (invLinearCoupling a b)
    let κ := -a * (L : ℂ) / 2
    g (z + L) = g z + κ ∧ g (z - L) = g z - κ := by
  intro g κ
  have hval : ∀ u : ℝ, g u = (a * (-u : ℂ) + b) / 2 := fun u ↦ by
    dsimp [g]
    rw [universalCoupling_apply, invLinearCoupling_apply, mul_inv_rev, inv_inv]
    push_cast
    ring
  constructor <;> · rw [hval _, hval z]; dsimp [κ]; push_cast; ring

/-- Shift identity $(J(t \pm L))^{-1} = (J(t))^{-1} \pm a L$ for `invLinearCoupling a b`. -/
theorem inv_invLinearCoupling_shift (a b : ℂ) (t L : ℝ) :
    (invLinearCoupling a b (t + L))⁻¹ = (invLinearCoupling a b t)⁻¹ + a * L ∧
      (invLinearCoupling a b (t - L))⁻¹ = (invLinearCoupling a b t)⁻¹ - a * L := by
  simp only [inv_invLinearCoupling]
  push_cast
  constructor <;> ring

/-- Cauchy functional equation characterization: any continuous function $h : \mathbb{R} \to
\mathbb{C}$ whose finite differences $h(z + L) - h(z)$ depend only on $L$ is affine. -/
theorem exists_affine_of_continuous_shift_const {h : ℝ → ℂ} (hcont : Continuous h)
    (hshift : ∀ L : ℝ, ∃ κ : ℂ, ∀ z : ℝ, h (z + L) - h z = κ) :
    ∃ a b : ℂ, ∀ t : ℝ, h t = a * t + b := by
  let φ : ℝ →+ ℂ :=
    { toFun := fun x ↦ h x - h 0
      map_zero' := sub_self (h 0)
      map_add' := by
        intro x y
        obtain ⟨κ, hκ⟩ := hshift y
        have hy : h y - h 0 = κ := by simpa using hκ 0
        have hxy : h (x + y) - h x = κ := hκ x
        linear_combination hxy - hy }
  refine ⟨h 1 - h 0, h 0, fun t ↦ ?_⟩
  have hsmul := map_real_smul φ (hcont.sub continuous_const) t (1 : ℝ)
  have hphi_t : h t - h 0 = (t : ℂ) * (h 1 - h 0) := by
    simpa [φ, smul_eq_mul, mul_one, Complex.real_smul] using hsmul
  linear_combination hphi_t

private theorem tendsto_norm_linear_atTop {a b : ℂ} (ha : a ≠ 0) :
    Tendsto (fun t : ℝ ↦ ‖a * (t : ℂ) + b‖) atTop atTop := by
  have han : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have h1 : Tendsto (fun t : ℝ ↦ ‖a‖ * |t| - ‖b‖) atTop atTop := by
    simpa [sub_eq_add_neg] using
      (tendsto_abs_atTop_atTop.const_mul_atTop han).atTop_add (tendsto_const_nhds (x := -‖b‖))
  refine tendsto_atTop_mono (fun t ↦ ?_) h1
  have hnorm_at : ‖a * (t : ℂ)‖ = ‖a‖ * |t| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  simpa [sub_neg_eq_add, norm_neg, hnorm_at] using norm_sub_norm_le (a * (t : ℂ)) (-b)

private theorem tendsto_norm_linear_atBot {a b : ℂ} (ha : a ≠ 0) :
    Tendsto (fun t : ℝ ↦ ‖a * (t : ℂ) + b‖) atBot atTop := by
  have han : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have h1 : Tendsto (fun t : ℝ ↦ ‖a‖ * |t| - ‖b‖) atBot atTop := by
    simpa [sub_eq_add_neg] using
      (tendsto_abs_atBot_atTop.const_mul_atTop han).atTop_add (tendsto_const_nhds (x := -‖b‖))
  refine tendsto_atTop_mono (fun t ↦ ?_) h1
  have hnorm_at : ‖a * (t : ℂ)‖ = ‖a‖ * |t| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  simpa [sub_neg_eq_add, norm_neg, hnorm_at] using norm_sub_norm_le (a * (t : ℂ)) (-b)

/-- Small-coupling convergence $J(t) \to 0$ as $t \to +\infty$ for $a \neq 0$. -/
theorem tendsto_invLinearCoupling_atTop {a b : ℂ} (ha : a ≠ 0) :
    Tendsto (invLinearCoupling a b) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have heq : (fun t : ℝ ↦ ‖invLinearCoupling a b t‖) = fun t : ℝ ↦ ‖a * (t : ℂ) + b‖⁻¹ := by
    ext t
    rw [invLinearCoupling_apply, norm_inv]
  rw [heq]
  exact tendsto_inv_atTop_zero.comp (tendsto_norm_linear_atTop (b := b) ha)

/-- Small-coupling convergence $J(t) \to 0$ as $t \to -\infty$ for $a \neq 0$. -/
theorem tendsto_invLinearCoupling_atBot {a b : ℂ} (ha : a ≠ 0) :
    Tendsto (invLinearCoupling a b) atBot (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have heq : (fun t : ℝ ↦ ‖invLinearCoupling a b t‖) = fun t : ℝ ↦ ‖a * (t : ℂ) + b‖⁻¹ := by
    ext t
    rw [invLinearCoupling_apply, norm_inv]
  rw [heq]
  exact tendsto_inv_atTop_zero.comp (tendsto_norm_linear_atBot (b := b) ha)

/-- Universal small-coupling asymptotic $2 J(t) f(J(t)) \to 1$ as $t \to \pm\infty$ for
$a \neq 0$. -/
theorem tendsto_bareCouplingParam_invLinearCoupling {a b : ℂ} (ha : a ≠ 0) :
    Tendsto
        (fun t : ℝ ↦ 2 * invLinearCoupling a b t * bareCouplingParam (invLinearCoupling a b t))
        atTop (𝓝 1) ∧
      Tendsto
        (fun t : ℝ ↦ 2 * invLinearCoupling a b t * bareCouplingParam (invLinearCoupling a b t))
        atBot (𝓝 1) := by
  have hne_top : ∀ᶠ t in atTop, invLinearCoupling a b t ≠ 0 := by
    have hgt := (tendsto_norm_linear_atTop (b := b) ha).eventually (eventually_ge_atTop (1 : ℝ))
    filter_upwards [hgt] with t ht
    exact inv_ne_zero (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one ht))
  have hne_bot : ∀ᶠ t in atBot, invLinearCoupling a b t ≠ 0 := by
    have hgt := (tendsto_norm_linear_atBot (b := b) ha).eventually (eventually_ge_atTop (1 : ℝ))
    filter_upwards [hgt] with t ht
    exact inv_ne_zero (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one ht))
  exact ⟨tendsto_two_mul_id_mul_bareCouplingParam.comp
      (tendsto_nhdsWithin_iff.mpr ⟨tendsto_invLinearCoupling_atTop ha, hne_top⟩),
    tendsto_two_mul_id_mul_bareCouplingParam.comp
      (tendsto_nhdsWithin_iff.mpr ⟨tendsto_invLinearCoupling_atBot ha, hne_bot⟩)⟩

/-! ### RG protocol versus general integrability -/

/-- Exact match of `invLinearCoupling (1 / Real.pi : ℂ) b` with `rgTrajectory b.re (-b.im)`. -/
theorem invLinearCoupling_eq_rgTrajectory (b : ℂ) :
    invLinearCoupling (1 / Real.pi : ℂ) b = rgTrajectory b.re (-b.im) := by
  ext t
  rw [invLinearCoupling_apply, rgTrajectory_apply]
  congr 1
  apply Complex.ext
  · simp; ring
  · simp

/-- For any real rate $a \in \mathbb{R}$, `invLinearCoupling (a : ℂ) b` follows the RG
trajectory under the linear time rescaling $\ell = \pi a t$. -/
theorem invLinearCoupling_real_eq_rgTrajectory (a : ℝ) (b : ℂ) (t : ℝ) :
    invLinearCoupling (a : ℂ) b t = rgTrajectory b.re (-b.im) (Real.pi * a * t) := by
  rw [invLinearCoupling_apply, rgTrajectory_apply]
  congr 1
  apply Complex.ext
  · simp
    field_simp [Real.pi_ne_zero]
  · simp

/-- When $\mathrm{Im}(a) \neq 0$, no real reparametrization $t \mapsto \mathrm{rgTrajectory}\;
f_{r0}\; f_i\; (\tau(t))$ can equal `invLinearCoupling a b`. -/
theorem not_exists_reparam_rgTrajectory_of_im_ne_zero {a b : ℂ} (ha : a.im ≠ 0) :
    ¬ ∃ (f_r0 f_i : ℝ) (τ : ℝ → ℝ),
        ∀ t : ℝ, invLinearCoupling a b t = rgTrajectory f_r0 f_i (τ t) := by
  rintro ⟨f_r0, f_i, τ, hτ⟩
  have him : ∀ t : ℝ, ((invLinearCoupling a b t)⁻¹).im = -f_i := fun t ↦ by
    rw [hτ t, inv_rgTrajectory]
    simp
  have h0 := him 0
  have h1 := him 1
  rw [im_inv_invLinearCoupling, mul_zero, zero_add] at h0
  rw [im_inv_invLinearCoupling, mul_one] at h1
  exact ha (by linarith)

/-- Set of everywhere-nonvanishing integrability-preserving trajectories $J(t) = (a t + b)^{-1}$
with $(a, b) \in \mathbb{C}^2$. -/
def integrableTrajectories : Set (ℝ → ℂ) :=
  {J | ∃ a b : ℂ, (∀ t : ℝ, a * t + b ≠ 0) ∧ J = invLinearCoupling a b}

theorem integrableTrajectories_def :
    integrableTrajectories =
      {J | ∃ a b : ℂ, (∀ t : ℝ, a * t + b ≠ 0) ∧ J = invLinearCoupling a b} := by
  rfl

@[simp]
theorem mem_integrableTrajectories_iff (J : ℝ → ℂ) :
    J ∈ integrableTrajectories ↔
      ∃ a b : ℂ, (∀ t : ℝ, a * t + b ≠ 0) ∧ J = invLinearCoupling a b := by
  rfl

/-- Set of everywhere-nonvanishing RG-protocol trajectories $J(t) = (a t + b)^{-1}$ with real
$a \in \mathbb{R}$. -/
def rgProtocolTrajectories : Set (ℝ → ℂ) :=
  {J | ∃ (a : ℝ) (b : ℂ), (∀ t : ℝ, (a : ℂ) * t + b ≠ 0) ∧ J = invLinearCoupling (a : ℂ) b}

theorem rgProtocolTrajectories_def :
    rgProtocolTrajectories =
      {J | ∃ (a : ℝ) (b : ℂ),
        (∀ t : ℝ, (a : ℂ) * t + b ≠ 0) ∧ J = invLinearCoupling (a : ℂ) b} := by
  rfl

@[simp]
theorem mem_rgProtocolTrajectories_iff (J : ℝ → ℂ) :
    J ∈ rgProtocolTrajectories ↔
      ∃ (a : ℝ) (b : ℂ), (∀ t : ℝ, (a : ℂ) * t + b ≠ 0) ∧ J = invLinearCoupling (a : ℂ) b := by
  rfl

/-- Set of strict one-loop RG trajectories $J(\ell) = (\ell / \pi + f_{r0} - i f_i)^{-1}$ with
$f_i \neq 0$. -/
def strictRGFlowTrajectories : Set (ℝ → ℂ) :=
  {J | ∃ f_r0 f_i : ℝ, f_i ≠ 0 ∧ J = rgTrajectory f_r0 f_i}

theorem strictRGFlowTrajectories_def :
    strictRGFlowTrajectories = {J | ∃ f_r0 f_i : ℝ, f_i ≠ 0 ∧ J = rgTrajectory f_r0 f_i} := by
  rfl

@[simp]
theorem mem_strictRGFlowTrajectories_iff (J : ℝ → ℂ) :
    J ∈ strictRGFlowTrajectories ↔ ∃ f_r0 f_i : ℝ, f_i ≠ 0 ∧ J = rgTrajectory f_r0 f_i := by
  rfl

/-- Strict inclusion `strictRGFlowTrajectories ⊂ rgProtocolTrajectories`. -/
theorem strictRGFlowTrajectories_ssubset_rgProtocolTrajectories :
    strictRGFlowTrajectories ⊂ rgProtocolTrajectories := by
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · rintro J ⟨f_r0, f_i, hf, rfl⟩
    let b : ℂ := (f_r0 : ℂ) - Complex.I * f_i
    refine ⟨1 / Real.pi, b, fun t ht ↦ ?_, ?_⟩
    · suffices -f_i = 0 from hf (neg_eq_zero.mp this)
      simpa [b] using congrArg Complex.im ht
    · have hre_b : b.re = f_r0 := by simp [b]
      have him_b : -b.im = f_i := by simp [b]
      rw [← hre_b, ← him_b]
      simpa using (invLinearCoupling_eq_rgTrajectory b).symm
  · intro heq
    let J0 : ℝ → ℂ := invLinearCoupling (1 : ℂ) (-Complex.I)
    have hmem_rgp : J0 ∈ rgProtocolTrajectories :=
      ⟨1, -Complex.I, fun t ht ↦ by have him := congrArg Complex.im ht; simp at him, rfl⟩
    rcases heq.symm.subset hmem_rgp with ⟨f_r0, f_i, hf, hJ⟩
    have hd1 : HasDerivAt (fun s ↦ (J0 s)⁻¹) (1 : ℂ) 0 :=
      hasDerivAt_inv_invLinearCoupling 1 (-Complex.I) 0
    have hd2 : HasDerivAt (fun s ↦ (J0 s)⁻¹) (1 / Real.pi : ℂ) 0 := by
      rw [hJ]
      exact (hasDerivAt_inv_rgTrajectory hf 0).2
    have h1eq : (1 : ℝ) = 1 / Real.pi := by
      simpa using congrArg Complex.re (hd1.unique hd2)
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hpi1 : Real.pi = 1 := by field_simp [Real.pi_ne_zero] at h1eq; linarith
    linarith

/-- Strict inclusion `rgProtocolTrajectories ⊂ integrableTrajectories`. -/
theorem rgProtocolTrajectories_ssubset_integrableTrajectories :
    rgProtocolTrajectories ⊂ integrableTrajectories := by
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · rintro J ⟨a, b, hne, rfl⟩
    exact ⟨(a : ℂ), b, hne, rfl⟩
  · intro heq
    let a0 : ℂ := -1 - Complex.I
    let b0 : ℂ := -Complex.I
    let J0 : ℝ → ℂ := invLinearCoupling a0 b0
    have hne0 : ∀ t : ℝ, a0 * t + b0 ≠ 0 :=
      (forall_linear_ne_zero_iff a0 b0).mpr (Or.inl (by simp [a0, b0]))
    have hmem_int : J0 ∈ integrableTrajectories := ⟨a0, b0, hne0, rfl⟩
    rcases heq.symm.subset hmem_int with ⟨r, b', _, hJ⟩
    have h0 : a0 * (0 : ℝ) + b0 = (r : ℂ) * (0 : ℝ) + b' := by
      simpa [J0, inv_invLinearCoupling] using congrArg (fun z ↦ z⁻¹) (congrFun hJ 0)
    have h1 : a0 * (1 : ℝ) + b0 = (r : ℂ) * (1 : ℝ) + b' := by
      simpa [J0, inv_invLinearCoupling] using congrArg (fun z ↦ z⁻¹) (congrFun hJ 1)
    simp only [Complex.ofReal_zero, Complex.ofReal_one, mul_zero, mul_one, zero_add] at h0 h1
    have har : a0 = (r : ℂ) := by linear_combination h1 - h0
    have him := congrArg Complex.im har
    simp [a0] at him

/-! ### Shifted limit cycles, dynamical invariants, and `fig2.pdf` geometry -/

/-- Center $c = -a^* / (a b^* - a^* b)$ of the shifted limit-cycle circle (`main.tex:264`). -/
noncomputable def integrableCenter (a b : ℂ) : ℂ :=
  -star a / (a * star b - star a * b)

theorem integrableCenter_def :
    integrableCenter = fun a b : ℂ ↦ -star a / (a * star b - star a * b) := by
  rfl

@[simp]
theorem integrableCenter_apply (a b : ℂ) :
    integrableCenter a b = -star a / (a * star b - star a * b) := by
  rfl

/-- Radius $R = \|c\|$ of the shifted limit-cycle circle (`main.tex:202, 264`). -/
noncomputable def integrableRadius (a b : ℂ) : ℝ :=
  ‖integrableCenter a b‖

theorem integrableRadius_def :
    integrableRadius = fun a b : ℂ ↦ ‖integrableCenter a b‖ := by
  rfl

@[simp]
theorem integrableRadius_apply (a b : ℂ) :
    integrableRadius a b = ‖integrableCenter a b‖ := by
  rfl

/-- Real and imaginary coordinates of `integrableCenter a b`. -/
theorem integrableCenter_eq_re_im (a b : ℂ) :
    (integrableCenter a b).re = a.im / (2 * (a.im * b.re - a.re * b.im)) ∧
      (integrableCenter a b).im = a.re / (2 * (a.im * b.re - a.re * b.im)) := by
  let Δ : ℝ := a.im * b.re - a.re * b.im
  have hden : a * star b - star a * b = 2 * Complex.I * (Δ : ℂ) := by
    rw [mul_star_sub_star_mul, im_mul_star]
  by_cases hΔ : Δ = 0
  · rw [integrableCenter_apply, hden, hΔ]
    simp [Δ, hΔ]
  · have hden_ne : (2 : ℂ) * Complex.I * (Δ : ℂ) ≠ 0 := by simp [hΔ]
    have hval : integrableCenter a b = ⟨a.im / (2 * Δ), a.re / (2 * Δ)⟩ := by
      rw [integrableCenter_apply, hden, div_eq_iff hden_ne]
      apply Complex.ext
      · simp [Complex.mul_re, Complex.conj_re]; field_simp [hΔ]
      · simp [Complex.mul_im, Complex.conj_im]; field_simp [hΔ]
    rw [hval]
    exact ⟨rfl, rfl⟩

/-- Exact formula $R = \|a\| / (2 |\mathrm{Im}(a \bar{b})|)$ for `integrableRadius a b`. -/
theorem integrableRadius_eq (a b : ℂ) :
    integrableRadius a b = ‖a‖ / (2 * |(a * star b).im|) := by
  rw [integrableRadius_apply, integrableCenter_apply, mul_star_sub_star_mul, norm_div, norm_neg,
    norm_star, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

private theorem invLinearCoupling_sub_integrableCenter {a b : ℂ} (h : (a * star b).im ≠ 0)
    (t : ℝ) :
    let w : ℂ := a * t + b
    let d : ℂ := a * star b - star a * b
    invLinearCoupling a b t - integrableCenter a b = (a * star w) / (d * w) := by
  intro w d
  have hne : w ≠ 0 := (forall_linear_ne_zero_iff a b).mpr (Or.inl h) t
  have hd_ne : d ≠ 0 := by
    have him_ne : ((a * star b).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
    rw [show d = 2 * Complex.I * ((a * star b).im : ℂ) from mul_star_sub_star_mul a b]
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) him_ne
  rw [invLinearCoupling_apply, integrableCenter_apply]
  change w⁻¹ - -star a / d = (a * star w) / (d * w)
  have hstarw : star w = star a * (t : ℂ) + star b := by simp [w, Complex.conj_ofReal]
  field_simp [hne, hd_ne]
  rw [hstarw]
  dsimp [d, w]
  ring

/-- Every point of `invLinearCoupling a b` lies on the circle centered at `integrableCenter a b`
of radius `integrableRadius a b`. -/
theorem invLinearCoupling_mem_sphere {a b : ℂ} (h : (a * star b).im ≠ 0) (t : ℝ) :
    invLinearCoupling a b t ∈ Metric.sphere (integrableCenter a b) (integrableRadius a b) := by
  rw [Metric.mem_sphere, Complex.dist_eq, invLinearCoupling_sub_integrableCenter h t]
  have hwn : ‖a * (t : ℂ) + b‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((forall_linear_ne_zero_iff a b).mpr (Or.inl h) t)
  rw [norm_div, norm_mul, norm_mul, norm_star, mul_div_mul_right _ _ hwn,
    integrableRadius_apply, integrableCenter_apply, norm_div, norm_neg, norm_star]

/-- The origin $0 \in \mathbb{C}$ always lies on the limit-cycle circle
`Metric.sphere (integrableCenter a b) (integrableRadius a b)`. -/
theorem zero_mem_sphere_integrableCenter (a b : ℂ) :
    (0 : ℂ) ∈ Metric.sphere (integrableCenter a b) (integrableRadius a b) := by
  rw [Metric.mem_sphere, dist_zero_left, integrableRadius_apply]

/-- Injectivity of `invLinearCoupling a b` whenever $a \neq 0$. -/
theorem invLinearCoupling_injective {a b : ℂ} (ha : a ≠ 0) :
    Function.Injective (invLinearCoupling a b) := by
  intro t₁ t₂ h
  have hinv : (invLinearCoupling a b t₁)⁻¹ = (invLinearCoupling a b t₂)⁻¹ := by rw [h]
  rw [inv_invLinearCoupling, inv_invLinearCoupling] at hinv
  have hsub : a * ((t₁ : ℂ) - t₂) = 0 := by linear_combination hinv
  exact Complex.ofReal_injective (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left ha))

/-- Bijectivity of `invLinearCoupling a b` onto the punctured shifted limit-cycle circle
`Metric.sphere (integrableCenter a b) (integrableRadius a b) \ {0}`. -/
theorem invLinearCoupling_bijOn {a b : ℂ} (h : (a * star b).im ≠ 0) :
    Set.BijOn (invLinearCoupling a b) Set.univ
      (Metric.sphere (integrableCenter a b) (integrableRadius a b) \ {0}) := by
  have ha : a ≠ 0 := fun ha0 ↦ h (by simp [ha0])
  refine ⟨fun t _ ↦ ⟨invLinearCoupling_mem_sphere h t, invLinearCoupling_ne_zero (Or.inl h) t⟩,
    fun _ _ _ _ ht ↦ invLinearCoupling_injective ha ht, ?_⟩
  rintro z ⟨hz_sphere, hz_ne⟩
  let c := integrableCenter a b
  let w := z⁻¹
  have hz_ne' : z ≠ 0 := hz_ne
  have hw_ne : w ≠ 0 := inv_ne_zero hz_ne'
  have hdist : ‖z - c‖ = ‖c‖ := by
    simpa [Metric.mem_sphere, Complex.dist_eq, c, integrableRadius_apply] using hz_sphere
  have hzc : z - c = w⁻¹ * (1 - c * w) := by
    dsimp [w]; rw [inv_inv]; field_simp [hz_ne']
  have hnorm_eq : ‖1 - c * w‖ = ‖c * w‖ := by
    have h1 : ‖w‖⁻¹ * ‖1 - c * w‖ = ‖c‖ := by simpa [hzc, norm_mul, norm_inv] using hdist
    have h2 : ‖1 - c * w‖ = ‖w‖ * ‖c‖ :=
      (inv_mul_eq_iff_eq_mul₀ (norm_ne_zero_iff.mpr hw_ne)).mp h1
    simpa [norm_mul, mul_comm] using h2
  have hnsq : Complex.normSq (1 - c * w) = Complex.normSq (c * w) := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hnorm_eq]
  have hcw_re : (c * w).re = 1 / 2 := by
    rw [Complex.normSq_apply, Complex.normSq_apply] at hnsq
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub] at hnsq
    linarith
  let u : ℂ := (w - b) / a
  have hw_eq : w = a * u + b := by dsimp [u]; field_simp [ha]; ring
  have hcre_im := integrableCenter_eq_re_im a b
  let Δ : ℝ := a.im * b.re - a.re * b.im
  have hΔ : Δ ≠ 0 := by dsimp [Δ]; rw [← im_mul_star]; exact h
  have hcb_re : (c * b).re = 1 / 2 := by
    rw [Complex.mul_re, hcre_im.1, hcre_im.2]
    change (a.im / (2 * Δ)) * b.re - (a.re / (2 * Δ)) * b.im = 1 / 2
    field_simp [hΔ]; rfl
  have hca_re : (c * a).re = 0 := by
    rw [Complex.mul_re, hcre_im.1, hcre_im.2]
    change (a.im / (2 * Δ)) * a.re - (a.re / (2 * Δ)) * a.im = 0
    ring
  have hca_im : (c * a).im = Complex.normSq a / (2 * Δ) := by
    rw [Complex.mul_im, hcre_im.1, hcre_im.2, Complex.normSq_apply]
    change (a.im / (2 * Δ)) * a.im + (a.re / (2 * Δ)) * a.re =
      (a.re * a.re + a.im * a.im) / (2 * Δ)
    ring
  have hcw_split : (c * w).re = -(Complex.normSq a / (2 * Δ)) * u.im + (c * b).re := by
    rw [hw_eq, show c * (a * u + b) = (c * a) * u + c * b by ring, Complex.add_re,
      Complex.mul_re, hca_re, hca_im, zero_mul, zero_sub]
    ring
  have hu_im : u.im = 0 := by
    have hprod : (Complex.normSq a / (2 * Δ)) * u.im = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_left
      (div_ne_zero (Complex.normSq_pos.mpr ha).ne' (mul_ne_zero two_ne_zero hΔ))
  refine ⟨u.re, trivial, ?_⟩
  have hu_real : ((u.re : ℝ) : ℂ) = u := Complex.ext rfl (by simpa using hu_im.symm)
  rw [invLinearCoupling_apply, hu_real, ← hw_eq]
  exact inv_inv z

/-- When $\mathrm{Im}(a) = 0$ (RG protocol), all limit-cycle centers lie on the imaginary axis. -/
theorem integrableCenter_re_eq_zero_of_im_eq_zero {a b : ℂ} (ha : a.im = 0) :
    (integrableCenter a b).re = 0 := by
  rw [(integrableCenter_eq_re_im a b).1, ha, zero_div]

/-- When $\mathrm{Re}(a) = 0$, all limit-cycle centers lie on the real axis. -/
theorem integrableCenter_im_eq_zero_of_re_eq_zero {a b : ℂ} (ha : a.re = 0) :
    (integrableCenter a b).im = 0 := by
  rw [(integrableCenter_eq_re_im a b).2, ha, zero_div]

/-- Slope $c_{\mathrm{im}} / c_{\mathrm{re}} = a_{\mathrm{re}} / a_{\mathrm{im}}$ of the line of
limit-cycle centers (`fig2.pdf`, `main.tex:202`). -/
theorem integrableCenter_slope_eq {a b : ℂ} (h : (a * star b).im ≠ 0) (ha : a.im ≠ 0) :
    (integrableCenter a b).im / (integrableCenter a b).re = a.re / a.im := by
  have hre_im := integrableCenter_eq_re_im a b
  have hΔ : a.im * b.re - a.re * b.im ≠ 0 := by rw [← im_mul_star]; exact h
  rw [hre_im.1, hre_im.2]
  field_simp [hΔ, ha]

/-- As the ratio $r = a_{\mathrm{im}} / a_{\mathrm{re}} > 0$ increases, the slope
$c_{\mathrm{im}} / c_{\mathrm{re}}$ of the center line strictly decreases (`fig2.pdf`,
`main.tex:202`). -/
theorem integrableCenter_slope_strictAntiOn (b : ℂ) :
    StrictAntiOn
      (fun r : ℝ ↦
        (integrableCenter (1 + Complex.I * r) b).im /
          (integrableCenter (1 + Complex.I * r) b).re)
      {r : ℝ | 0 < r ∧ (((1 : ℂ) + Complex.I * r) * star b).im ≠ 0} := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have ha₁ : ((1 : ℂ) + Complex.I * r₁).im ≠ 0 := by simpa using hr₁.1.ne'
  have ha₂ : ((1 : ℂ) + Complex.I * r₂).im ≠ 0 := by simpa using hr₂.1.ne'
  dsimp only
  rw [integrableCenter_slope_eq hr₁.2 ha₁, integrableCenter_slope_eq hr₂.2 ha₂]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
    zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im,
    Complex.one_im, Complex.mul_im, one_mul, zero_add]
  exact one_div_lt_one_div_of_lt hr₁.1 hlt

/-- For fixed $b$ on the imaginary axis ($b_{\mathrm{re}} = 0, b_{\mathrm{im}} \neq 0$), the center
line slope is strictly decreasing on $(0, \infty)$. -/
theorem integrableCenter_slope_strictAntiOn_Ioi {b : ℂ} (hbre : b.re = 0) (hbim : b.im ≠ 0) :
    StrictAntiOn
      (fun r : ℝ ↦
        (integrableCenter (1 + Complex.I * r) b).im /
          (integrableCenter (1 + Complex.I * r) b).re)
      (Set.Ioi 0) := by
  refine (integrableCenter_slope_strictAntiOn b).mono fun r hr ↦ ⟨hr, ?_⟩
  rw [im_mul_star]
  simp [hbre, hbim]

/-- General monotonicity: for any two integrable trajectories with positive rate ratios
$0 < a_{1,\mathrm{im}}/a_{1,\mathrm{re}} < a_{2,\mathrm{im}}/a_{2,\mathrm{re}}$, the center
line slope strictly decreases. -/
theorem integrableCenter_slope_lt_of_ratio_lt {a₁ b₁ a₂ b₂ : ℂ}
    (h₁ : (a₁ * star b₁).im ≠ 0) (h₂ : (a₂ * star b₂).im ≠ 0)
    (hr₁ : 0 < a₁.im / a₁.re) (hlt : a₁.im / a₁.re < a₂.im / a₂.re) :
    (integrableCenter a₂ b₂).im / (integrableCenter a₂ b₂).re <
      (integrableCenter a₁ b₁).im / (integrableCenter a₁ b₁).re := by
  have hr₂ : 0 < a₂.im / a₂.re := lt_trans hr₁ hlt
  have ha₁_im : a₁.im ≠ 0 := fun h0 ↦ by rw [h0, zero_div] at hr₁; exact lt_irrefl 0 hr₁
  have ha₁_re : a₁.re ≠ 0 := fun h0 ↦ by rw [h0, div_zero] at hr₁; exact lt_irrefl 0 hr₁
  have ha₂_im : a₂.im ≠ 0 := fun h0 ↦ by rw [h0, zero_div] at hr₂; exact lt_irrefl 0 hr₂
  have ha₂_re : a₂.re ≠ 0 := fun h0 ↦ by rw [h0, div_zero] at hr₂; exact lt_irrefl 0 hr₂
  rw [integrableCenter_slope_eq h₁ ha₁_im, integrableCenter_slope_eq h₂ ha₂_im,
    show a₁.re / a₁.im = (a₁.im / a₁.re)⁻¹ by field_simp [ha₁_im, ha₁_re],
    show a₂.re / a₂.im = (a₂.im / a₂.re)⁻¹ by field_simp [ha₂_im, ha₂_re]]
  exact inv_strictAnti₀ hr₁ hlt

/-- Exact signed angular velocity along the shifted limit-cycle circle:
$\mathrm{Im}\bigl(\overline{J(t) - c}\, J'(t)\bigr) =
-\frac{\|a\|^2}{2\,\mathrm{Im}(a\bar{b})\,\|a t + b\|^2}$. -/
theorem angularVelocity_invLinearCoupling {a b : ℂ} (h : (a * star b).im ≠ 0) (t : ℝ) :
    (star (invLinearCoupling a b t - integrableCenter a b) *
        deriv (invLinearCoupling a b) t).im =
      -(‖a‖ ^ 2 / (2 * (a * star b).im * ‖a * t + b‖ ^ 2)) := by
  set w : ℂ := a * t + b
  set d : ℂ := a * star b - star a * b
  have hw_ne : w ≠ 0 := (forall_linear_ne_zero_iff a b).mpr (Or.inl h) t
  have hw_conj_ne : star w ≠ 0 := star_ne_zero.mpr hw_ne
  have hd_ne : d ≠ 0 := by
    have him_ne : ((a * star b).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
    rw [show d = 2 * Complex.I * ((a * star b).im : ℂ) from mul_star_sub_star_mul a b]
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) him_ne
  have hderiv : deriv (invLinearCoupling a b) t = -a / w ^ 2 := by
    rw [deriv_invLinearCoupling hw_ne, invLinearCoupling_apply]
    change -a * (w⁻¹) ^ 2 = -a / w ^ 2
    rw [div_eq_mul_inv, inv_pow]
  have hstar_diff : star (invLinearCoupling a b t - integrableCenter a b) =
      (star a * w) / (-d * star w) := by
    rw [invLinearCoupling_sub_integrableCenter h t]
    have hstar_d : star d = -d := by dsimp [d]; simp
    rw [star_div₀, star_mul, star_mul, star_involutive, hstar_d]
    ring
  have haa : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hww : w * star w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hprod : star (invLinearCoupling a b t - integrableCenter a b) *
      deriv (invLinearCoupling a b) t =
      -Complex.I * ((‖a‖ ^ 2 / (2 * (a * star b).im * ‖w‖ ^ 2) : ℝ) : ℂ) := by
    rw [hstar_diff, hderiv]
    have h1 : ((star a * w) / (-d * star w)) * (-a / w ^ 2) =
        (a * star a) / (d * (w * star w)) := by field_simp [hw_ne, hw_conj_ne, hd_ne]
    rw [h1, haa, hww, show d = 2 * Complex.I * ((a * star b).im : ℂ) from mul_star_sub_star_mul a b]
    have him : ((a * star b).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
    have hwn : ((‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne))
    push_cast
    field_simp [him, hwn, Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring
  rw [hprod]
  simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, mul_zero, neg_one_mul, zero_add]

/-- Explicit `fig2.pdf` witness $a = -1 - i$, $b = -i$: first-quadrant center
$c = \frac{1}{2} + \frac{i}{2}$, everywhere counter-clockwise angular velocity, past infinity on
the right ($\mathrm{Re}(J(t)) > 0$ for $t < 0$), and future infinity on the left
($\mathrm{Re}(J(t)) < 0$ for $t > 0$). -/
theorem fig2_quadrant_orientation_witness :
    let a : ℂ := -1 - Complex.I
    let b : ℂ := -Complex.I
    let J := invLinearCoupling a b
    let c := integrableCenter a b
    let R := integrableRadius a b
    0 < c.re ∧ 0 < c.im ∧
      c = 1 / 2 + Complex.I / 2 ∧
      (∀ t : ℝ, J t ≠ 0) ∧
      (∀ t : ℝ, J t ∈ Metric.sphere c R) ∧
      (∀ t : ℝ, 0 < (star (J t - c) * deriv J t).im) ∧
      (∀ t : ℝ, t < 0 → 0 < (J t).re) ∧
      (∀ t : ℝ, 0 < t → (J t).re < 0) ∧
      Tendsto J atTop (𝓝 0) ∧
      Tendsto J atBot (𝓝 0) := by
  intro a b J c R
  have him_ab : (a * star b).im = -1 := by simp [a, b]
  have him_ne : (a * star b).im ≠ 0 := by rw [him_ab]; norm_num
  have ha_ne : a ≠ 0 := fun h0 ↦ by have him0 := congrArg Complex.im h0; simp [a] at him0
  have hc_re_im := integrableCenter_eq_re_im a b
  have hc_re : c.re = 1 / 2 := by
    change (integrableCenter a b).re = 1 / 2
    rw [hc_re_im.1]
    simp [a, b]
  have hc_im : c.im = 1 / 2 := by
    change (integrableCenter a b).im = 1 / 2
    rw [hc_re_im.2]
    simp [a, b]
  have hc_eq : c = 1 / 2 + Complex.I / 2 :=
    Complex.ext (by simpa using hc_re) (by simpa using hc_im)
  have hre_J : ∀ t : ℝ, (J t).re = (-t) / ‖a * t + b‖ ^ 2 := fun t ↦ by
    dsimp [J]
    rw [invLinearCoupling_apply, Complex.inv_re, Complex.normSq_eq_norm_sq]
    simp [a, b]
  have hnw_sq : ∀ t : ℝ, 0 < ‖a * (t : ℂ) + b‖ ^ 2 := fun t ↦
    sq_pos_of_pos (norm_pos_iff.mpr ((forall_linear_ne_zero_iff a b).mpr (Or.inl him_ne) t))
  refine ⟨by linarith, by linarith, hc_eq,
    fun t ↦ invLinearCoupling_ne_zero (Or.inl him_ne) t,
    fun t ↦ invLinearCoupling_mem_sphere him_ne t,
    fun t ↦ ?_,
    fun t ht ↦ by rw [hre_J t]; exact div_pos (neg_pos.mpr ht) (hnw_sq t),
    fun t ht ↦ by rw [hre_J t]; exact div_neg_of_neg_of_pos (neg_neg_of_pos ht) (hnw_sq t),
    tendsto_invLinearCoupling_atTop ha_ne,
    tendsto_invLinearCoupling_atBot ha_ne⟩
  have hω := angularVelocity_invLinearCoupling him_ne t
  rw [him_ab] at hω
  have hdiv : ‖a‖ ^ 2 / (2 * (-1 : ℝ) * ‖a * (t : ℂ) + b‖ ^ 2) < 0 :=
    div_neg_of_pos_of_neg (sq_pos_of_pos (norm_pos_iff.mpr ha_ne)) (by linarith [hnw_sq t])
  have hpos : 0 < (star (invLinearCoupling a b t - integrableCenter a b) *
      deriv (invLinearCoupling a b) t).im := by linarith
  simpa [J, c] using hpos

private theorem exists_time_neg_im_inv_eq {a b : ℂ} (ha : a.im ≠ 0) (y : ℝ) :
    ∃ t : ℝ, -(invLinearCoupling a b t)⁻¹.im = y := by
  refine ⟨(-y - b.im) / a.im, ?_⟩
  rw [im_inv_invLinearCoupling]
  field_simp [ha]
  ring

/-- When $\mathrm{Im}(a) \neq 0$, the effective parameter $-\mathrm{Im}(J(t)^{-1})$ visits all
three static phase intervals $(-\infty, 1/2)$, $(1/2, 3/2)$, and $(3/2, +\infty)$ (`main.tex:264`,
`fig2.pdf`). -/
theorem exists_all_static_phases_of_im_ne_zero {a b : ℂ} (ha : a.im ≠ 0) :
    (∃ t₁ : ℝ, -(invLinearCoupling a b t₁)⁻¹.im ∈ Set.Iio (1 / 2 : ℝ)) ∧
      (∃ t₂ : ℝ, -(invLinearCoupling a b t₂)⁻¹.im ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2)) ∧
      (∃ t₃ : ℝ, -(invLinearCoupling a b t₃)⁻¹.im ∈ Set.Ioi (3 / 2 : ℝ)) := by
  obtain ⟨t₁, ht₁⟩ := exists_time_neg_im_inv_eq (b := b) ha 0
  obtain ⟨t₂, ht₂⟩ := exists_time_neg_im_inv_eq (b := b) ha 1
  obtain ⟨t₃, ht₃⟩ := exists_time_neg_im_inv_eq (b := b) ha 2
  exact ⟨⟨t₁, by rw [ht₁]; norm_num⟩, ⟨t₂, by rw [ht₂]; norm_num⟩, ⟨t₃, by rw [ht₃]; norm_num⟩⟩

/-- Geometric phase-boundary crossing theorem: when $\mathrm{Im}(a) \neq 0$ and
$\mathrm{Im}(a \bar{b}) \neq 0$, `invLinearCoupling a b` visits the exterior of the
$f_i = 1/2$ circle (Kondo phase), the annular region between the $f_i = 1/2$ and $f_i = 3/2$
circles ($\widetilde{\mathrm{YSR}}$ phase), and the interior disk of the $f_i = 3/2$ circle
(local moment phase). -/
theorem exists_phase_boundary_crossings_of_im_ne_zero {a b : ℂ}
    (ha : a.im ≠ 0) (h : (a * star b).im ≠ 0) :
    (∃ t₁ : ℝ, invLinearCoupling a b t₁ ≠ 0 ∧ 1 < dist (invLinearCoupling a b t₁) Complex.I) ∧
      (∃ t₂ : ℝ, invLinearCoupling a b t₂ ≠ 0 ∧
        invLinearCoupling a b t₂ ∈ Metric.ball Complex.I 1 ∧
        1 / 3 < dist (invLinearCoupling a b t₂) (Complex.I / 3)) ∧
      (∃ t₃ : ℝ, invLinearCoupling a b t₃ ∈ Metric.ball (Complex.I / 3) (1 / 3)) := by
  obtain ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩, ⟨t₃, ht₃⟩⟩ := exists_all_static_phases_of_im_ne_zero (b := b) ha
  have hne : ∀ t : ℝ, invLinearCoupling a b t ≠ 0 := fun t ↦ invLinearCoupling_ne_zero (Or.inl h) t
  have hc1 : Complex.I / (2 * (1 / 2 : ℂ)) = Complex.I := by ring
  have hr1 : (1 : ℝ) / (2 * (1 / 2 : ℝ)) = 1 := by norm_num
  have hc3 : Complex.I / (2 * (3 / 2 : ℂ)) = Complex.I / 3 := by ring
  have hr3 : (1 : ℝ) / (2 * (3 / 2 : ℝ)) = 1 / 3 := by norm_num
  refine ⟨⟨t₁, hne t₁, ?_⟩, ⟨t₂, hne t₂, ?_, ?_⟩, ⟨t₃, ?_⟩⟩
  · have hlt := (rgInvariant_lt_iff_dist_gt (hne t₁) (by norm_num : (0 : ℝ) < 1 / 2)).mp ht₁
    simpa [hc1, hr1] using hlt
  · have hball := (lt_rgInvariant_iff_mem_ball (by norm_num : (0 : ℝ) < 1 / 2)).mp ht₂.1
    simpa [hc1, hr1] using hball
  · have hlt := (rgInvariant_lt_iff_dist_gt (hne t₂) (by norm_num : (0 : ℝ) < 3 / 2)).mp ht₂.2
    simpa [hc3, hr3] using hlt
  · have hball := (lt_rgInvariant_iff_mem_ball (by norm_num : (0 : ℝ) < 3 / 2)).mp ht₃
    simpa [hc3, hr3] using hball

end Papers.arxiv_2608_19519
