module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pansheng Li, Dongling Wang, "Pointwise
   Monotonicity of the Allen--Cahn Flow and Dynamical Limitations of Energy-Stable Schemes",
   arXiv:2609.19023 (v1), https://arxiv.org/abs/2609.19023. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19023.Defs
public import PaperLib.Analysis.Semigroups.Duhamel
public import PaperLib.Analysis.PDE.NeumannSemigroup.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Spatially Homogeneous Allen--Cahn ODE and Duhamel Invariance Reduction

Exact analytical solution, monotonicity, asymptotic convergence, uniqueness, classical PDE
solution embedding, and semigroup Duhamel reduction for spatially homogeneous solutions of the
Allen--Cahn equation (Section 1.1, Equations (1.4)–(1.5), Equation (4.30), and Appendix A,
Theorem A.1 and Remark A.3 of Pansheng Li and Dongling Wang, `arXiv:2609.19023v1`).

## Main declarations

* `exactHomogeneousSol`: the closed-form trajectory
  $u(t) = u_0 / \sqrt{e^{-2t/\varepsilon^2} + u_0^2(1 - e^{-2t/\varepsilon^2})}$.
* `exactHomogeneousSol_hasDerivAt`, `exactHomogeneousSol_mem_Ioo`,
  `exactHomogeneousSol_alt_form`, `exactHomogeneousSol_strictMono`,
  `exactHomogeneousSol_tendsto_one`, `exactHomogeneousSol_tendsto_neg_one`,
  `exactHomogeneousSol_integral_eq`: differential, range, monotonicity, asymptotic, and
  integrated forms of the homogeneous ODE solution.
* `exactHomogeneousSol_isExactAllenCahnSol`: embedding of spatially constant profiles
  $u(x, t) = \overline{u}(t)$ into the classical solution predicate `IsExactAllenCahnSol`.
* `homogeneous_ode_unique`: uniqueness of bounded trajectories solving
  $v'(t) + \varepsilon^{-2} f(v(t)) = 0$, $v(0) = u_0$.
* `exactHomogeneousSol_smul_duhamel`, `homogeneous_duhamel_reduction`,
  `neumann_homogeneous_duhamel_reduction`: Theorem A.1 establishing invariance of spatially
  homogeneous states under the Allen--Cahn Duhamel semiflow and its instantiation on the
  $L^2(\Omega)$ Neumann heat semigroup.
* `dirichlet_noninvariance_of_constants`: Remark A.3 showing that $0$ is the unique constant
  function satisfying homogeneous Dirichlet boundary conditions on $(0, \pi)$.
-/

namespace Papers.arxiv_2609_19023

open Filter MeasureTheory Set
open scoped Topology

public section

/-! ### Section 1: Exact Homogeneous Allen--Cahn ODE Solution -/

/-- Exact analytical solution of the spatially homogeneous Allen--Cahn ODE
$u_t + \varepsilon^{-2}(u^3 - u) = 0$, $u(0) = u_0$ (Equation (1.5)). -/
@[expose] noncomputable def exactHomogeneousSol (ε u₀ t : ℝ) : ℝ :=
  u₀ / Real.sqrt (Real.exp (-2 * t / ε ^ 2) + u₀ ^ 2 * (1 - Real.exp (-2 * t / ε ^ 2)))

/-- Pointwise evaluation of `exactHomogeneousSol`. -/
@[simp]
theorem exactHomogeneousSol_apply (ε u₀ t : ℝ) :
    exactHomogeneousSol ε u₀ t =
      u₀ / Real.sqrt (Real.exp (-2 * t / ε ^ 2) + u₀ ^ 2 * (1 - Real.exp (-2 * t / ε ^ 2))) :=
  rfl

/-- Function-level unfolding of `exactHomogeneousSol`. -/
theorem exactHomogeneousSol_def (ε u₀ : ℝ) :
    exactHomogeneousSol ε u₀ = fun t ↦
      u₀ / Real.sqrt (Real.exp (-2 * t / ε ^ 2) + u₀ ^ 2 * (1 - Real.exp (-2 * t / ε ^ 2))) :=
  rfl

/-- Initial condition $u(0) = u_0$ for `exactHomogeneousSol`. -/
theorem exactHomogeneousSol_zero (ε u₀ : ℝ) :
    exactHomogeneousSol ε u₀ 0 = u₀ := by
  simp [exactHomogeneousSol_apply]

/-- Odd symmetry $u(t; -u_0) = -u(t; u_0)$ of the homogeneous ODE solution. -/
theorem exactHomogeneousSol_neg (ε u₀ t : ℝ) :
    exactHomogeneousSol ε (-u₀) t = -exactHomogeneousSol ε u₀ t := by
  simp only [exactHomogeneousSol_apply, neg_sq, neg_div]

private lemma denom_eq_convex_comb (u₀ E : ℝ) :
    E + u₀ ^ 2 * (1 - E) = u₀ ^ 2 + (1 - u₀ ^ 2) * E := by
  ring

/-- Positivity of the denominator $e^{-2t/\varepsilon^2} + u_0^2(1 - e^{-2t/\varepsilon^2})$ for
all $t \in \mathbb{R}$ whenever $u_0^2 < 1$. -/
theorem exactHomogeneousSol_denom_pos_of_sq_lt_one {u₀ : ℝ} (hu₀ : u₀ ^ 2 < 1) (ε t : ℝ) :
    0 < Real.exp (-2 * t / ε ^ 2) + u₀ ^ 2 * (1 - Real.exp (-2 * t / ε ^ 2)) := by
  rw [denom_eq_convex_comb]
  have h1 : 0 < 1 - u₀ ^ 2 := sub_pos.mpr hu₀
  have h2 : 0 < Real.exp (-2 * t / ε ^ 2) := Real.exp_pos _
  have h3 : 0 ≤ u₀ ^ 2 := sq_nonneg u₀
  positivity

/-- Positivity of the denominator $e^{-2t/\varepsilon^2} + u_0^2(1 - e^{-2t/\varepsilon^2})$ for
all $t \ge 0$ and arbitrary $u_0 \in \mathbb{R}$. -/
theorem exactHomogeneousSol_denom_pos (ε u₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 < Real.exp (-2 * t / ε ^ 2) + u₀ ^ 2 * (1 - Real.exp (-2 * t / ε ^ 2)) := by
  have hexp_le : Real.exp (-2 * t / ε ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg ε))
  have h1 : 0 ≤ 1 - Real.exp (-2 * t / ε ^ 2) := sub_nonneg.mpr hexp_le
  have h2 : 0 < Real.exp (-2 * t / ε ^ 2) := Real.exp_pos _
  have h3 : 0 ≤ u₀ ^ 2 := sq_nonneg u₀
  positivity

/-- Alternative reciprocal square-root representation of the homogeneous ODE solution for
$u_0 > 0$: $u(t) = \bigl(1 + (u_0^{-2} - 1) e^{-2t/\varepsilon^2}\bigr)^{-1/2}$
(Equation (4.30)). -/
theorem exactHomogeneousSol_alt_form {u₀ : ℝ} (hu₀ : 0 < u₀) (ε t : ℝ) :
    exactHomogeneousSol ε u₀ t =
      1 / Real.sqrt (1 + (u₀ ^ (-2 : ℤ) - 1) * Real.exp (-2 * t / ε ^ 2)) := by
  rw [exactHomogeneousSol_apply]
  have hfac : Real.exp (-2 * t / ε ^ 2) + u₀ ^ 2 * (1 - Real.exp (-2 * t / ε ^ 2)) =
      u₀ ^ 2 * (1 + (u₀ ^ (-2 : ℤ) - 1) * Real.exp (-2 * t / ε ^ 2)) := by
    have hz : u₀ ^ (-2 : ℤ) = (u₀ ^ 2)⁻¹ := by norm_num
    rw [hz]
    field_simp [hu₀.ne']
    ring
  rw [hfac, Real.sqrt_mul (sq_nonneg u₀), Real.sqrt_sq hu₀.le]
  simpa using mul_div_mul_left 1 _ hu₀.ne'

private lemma exactHomogeneousSol_hasDerivAt_of_sq_lt_one {ε u₀ : ℝ} (hε : ε ≠ 0)
    (hu₀ : u₀ ^ 2 < 1) (t : ℝ) :
    HasDerivAt (exactHomogeneousSol ε u₀)
      (-(1 / ε ^ 2) * allenCahnReaction (exactHomogeneousSol ε u₀ t)) t := by
  let D : ℝ → ℝ := fun s ↦
    Real.exp (-2 * s / ε ^ 2) + u₀ ^ 2 * (1 - Real.exp (-2 * s / ε ^ 2))
  have hD_pos : ∀ s : ℝ, 0 < D s := fun s ↦ exactHomogeneousSol_denom_pos_of_sq_lt_one hu₀ ε s
  have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s / ε ^ 2) (-2 / ε ^ 2) t := by
    convert ((hasDerivAt_id t).const_mul (-2 / ε ^ 2)) using 1
    · ext s; simp only [id_eq]; ring
    · ring
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s / ε ^ 2))
      (Real.exp (-2 * t / ε ^ 2) * (-2 / ε ^ 2)) t :=
    (Real.hasDerivAt_exp _).comp t hlin
  have hD : HasDerivAt D (-(2 / ε ^ 2) * (D t - u₀ ^ 2)) t := by
    convert hexp.add ((hexp.const_sub 1).const_mul (u₀ ^ 2)) using 1
    dsimp only [D]
    ring
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (D s))
      ((-(2 / ε ^ 2) * (D t - u₀ ^ 2)) / (2 * Real.sqrt (D t))) t :=
    ((Real.hasDerivAt_sqrt (hD_pos t).ne').comp t hD).congr_deriv (by ring)
  have hsqrt_ne : Real.sqrt (D t) ≠ 0 := (Real.sqrt_pos.mpr (hD_pos t)).ne'
  have hinv : HasDerivAt (fun s : ℝ ↦ u₀ / Real.sqrt (D s))
      (u₀ * (-((-(2 / ε ^ 2) * (D t - u₀ ^ 2)) / (2 * Real.sqrt (D t))) /
        (Real.sqrt (D t)) ^ 2)) t :=
    (hsqrt.inv hsqrt_ne).const_mul u₀
  change HasDerivAt (fun s : ℝ ↦ u₀ / Real.sqrt (D s)) _ t
  convert hinv using 1
  rw [exactHomogeneousSol_apply, allenCahnReaction_apply]
  set R := Real.sqrt (D t)
  have hsq : R ^ 2 = D t := Real.sq_sqrt (hD_pos t).le
  have hD_ne : D t ≠ 0 := (hD_pos t).ne'
  have hcube : (u₀ / R) ^ 3 = u₀ ^ 3 / (D t * R) := by
    calc (u₀ / R) ^ 3
        = u₀ ^ 3 / (R ^ 2 * R) := by ring
      _ = u₀ ^ 3 / (D t * R) := by rw [hsq]
  rw [hsq, hcube]
  field_simp [hε, hD_ne, hsqrt_ne]
  ring

/-- Differentiability of `exactHomogeneousSol`: $v'(t) = -\varepsilon^{-2} f(v(t))$ for all
$t \in \mathbb{R}$ (Equation (1.4) and Equation (A.1)). -/
theorem exactHomogeneousSol_hasDerivAt {ε u₀ : ℝ} (hε : 0 < ε) (hu₀_pos : 0 < u₀)
    (hu₀_lt : u₀ < 1) (t : ℝ) :
    HasDerivAt (exactHomogeneousSol ε u₀)
      (-(1 / ε ^ 2) * allenCahnReaction (exactHomogeneousSol ε u₀ t)) t :=
  exactHomogeneousSol_hasDerivAt_of_sq_lt_one hε.ne' (by nlinarith) t

private lemma exactHomogeneousSol_mem_Ioo_all_time {ε u₀ : ℝ} (hu₀_pos : 0 < u₀)
    (hu₀_lt : u₀ < 1) (t : ℝ) :
    0 < exactHomogeneousSol ε u₀ t ∧ exactHomogeneousSol ε u₀ t < 1 := by
  rw [exactHomogeneousSol_apply]
  set D := Real.exp (-2 * t / ε ^ 2) + u₀ ^ 2 * (1 - Real.exp (-2 * t / ε ^ 2))
  have hD_pos : 0 < D := exactHomogeneousSol_denom_pos_of_sq_lt_one (by nlinarith) ε t
  have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
  refine ⟨div_pos hu₀_pos hsqrt_pos, (div_lt_one hsqrt_pos).mpr ?_⟩
  rw [← Real.sqrt_sq hu₀_pos.le]
  refine Real.sqrt_lt_sqrt (sq_nonneg u₀) ?_
  dsimp only [D]
  rw [denom_eq_convex_comb]
  have h1 : 0 < 1 - u₀ ^ 2 := by nlinarith
  have h2 : 0 < Real.exp (-2 * t / ε ^ 2) := Real.exp_pos _
  linarith [mul_pos h1 h2]

/-- Strict range preservation $u_0 < u(t) < 1$ for $0 < u_0 < 1$ and $t > 0$. -/
theorem exactHomogeneousSol_mem_Ioo {ε u₀ t : ℝ} (hε : 0 < ε) (hu₀_pos : 0 < u₀)
    (hu₀_lt : u₀ < 1) (ht : 0 < t) :
    u₀ < exactHomogeneousSol ε u₀ t ∧ exactHomogeneousSol ε u₀ t < 1 := by
  refine ⟨?_, (exactHomogeneousSol_mem_Ioo_all_time hu₀_pos hu₀_lt t).2⟩
  rw [exactHomogeneousSol_apply]
  set D := Real.exp (-2 * t / ε ^ 2) + u₀ ^ 2 * (1 - Real.exp (-2 * t / ε ^ 2))
  have hD_pos : 0 < D := exactHomogeneousSol_denom_pos ε u₀ ht.le
  have hexp_lt : Real.exp (-2 * t / ε ^ 2) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hε))
  have hD_lt : D < 1 := by
    dsimp only [D]
    rw [denom_eq_convex_comb]
    have h1 : 0 < 1 - u₀ ^ 2 := by nlinarith
    nlinarith
  have hsqrt_lt : Real.sqrt D < 1 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt hD_pos.le hD_lt
  exact (lt_div_iff₀ (Real.sqrt_pos.mpr hD_pos)).mpr (by nlinarith)

/-- Strict monotonicity of $t \mapsto u(t)$ on $\mathbb{R}$ when $0 < u_0 < 1$. -/
theorem exactHomogeneousSol_strictMono {ε u₀ : ℝ} (hε : 0 < ε) (hu₀_pos : 0 < u₀)
    (hu₀_lt : u₀ < 1) :
    StrictMono (exactHomogeneousSol ε u₀) := by
  refine strictMono_of_deriv_pos fun t ↦ ?_
  rw [(exactHomogeneousSol_hasDerivAt hε hu₀_pos hu₀_lt t).deriv]
  obtain ⟨hv0, hv1⟩ := exactHomogeneousSol_mem_Ioo_all_time (ε := ε) hu₀_pos hu₀_lt t
  have hsq_lt : exactHomogeneousSol ε u₀ t ^ 2 < 1 := by nlinarith
  have hf_neg : allenCahnReaction (exactHomogeneousSol ε u₀ t) < 0 := by
    rw [allenCahnReaction_apply]
    nlinarith
  have hε2 : 0 < 1 / ε ^ 2 := one_div_pos.mpr (sq_pos_of_pos hε)
  nlinarith

/-- Asymptotic convergence $\lim_{t \to +\infty} u(t) = 1$ for $0 < u_0 < 1$. -/
theorem exactHomogeneousSol_tendsto_one {ε u₀ : ℝ} (hε : 0 < ε) (hu₀_pos : 0 < u₀)
    (_hu₀_lt : u₀ < 1) :
    Tendsto (exactHomogeneousSol ε u₀) atTop (𝓝 1) := by
  have hlin : Tendsto (fun t : ℝ ↦ (-2 / ε ^ 2) * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hε))
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t / ε ^ 2)) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp hlin).congr fun t ↦ by dsimp only [Function.comp_apply]; ring_nf
  have hD : Tendsto (fun t : ℝ ↦
      Real.exp (-2 * t / ε ^ 2) + u₀ ^ 2 * (1 - Real.exp (-2 * t / ε ^ 2)))
      atTop (𝓝 (u₀ ^ 2)) := by
    convert hexp.add ((tendsto_const_nhds.sub hexp).const_mul (u₀ ^ 2)) using 2
    ring
  have hsqrt : Tendsto (fun t : ℝ ↦
      Real.sqrt (Real.exp (-2 * t / ε ^ 2) + u₀ ^ 2 * (1 - Real.exp (-2 * t / ε ^ 2))))
      atTop (𝓝 u₀) := by
    have h1 := (Real.continuous_sqrt.tendsto (u₀ ^ 2)).comp hD
    rw [Real.sqrt_sq hu₀_pos.le] at h1
    exact h1
  have hquot : Tendsto (exactHomogeneousSol ε u₀) atTop (𝓝 (u₀ / u₀)) :=
    tendsto_const_nhds.div hsqrt hu₀_pos.ne'
  rwa [div_self hu₀_pos.ne'] at hquot

/-- Asymptotic convergence $\lim_{t \to +\infty} u(t) = -1$ for $-1 < u_0 < 0$. -/
theorem exactHomogeneousSol_tendsto_neg_one {ε u₀ : ℝ} (hε : 0 < ε) (hu₀_gt : -1 < u₀)
    (hu₀_neg : u₀ < 0) :
    Tendsto (exactHomogeneousSol ε u₀) atTop (𝓝 (-1)) := by
  have hpos := exactHomogeneousSol_tendsto_one hε (by linarith : 0 < -u₀) (by linarith : -u₀ < 1)
  refine hpos.neg.congr fun t ↦ ?_
  rw [exactHomogeneousSol_neg, neg_neg]

/-- Integrated ODE identity $v(t) = u_0 - \varepsilon^{-2} \int_0^t f(v(s))\,ds$ for $t \ge 0$
(Equation (A.4)). -/
theorem exactHomogeneousSol_integral_eq {ε u₀ t : ℝ} (hε : 0 < ε) (hu₀_pos : 0 < u₀)
    (hu₀_lt : u₀ < 1) (_ht : 0 ≤ t) :
    exactHomogeneousSol ε u₀ t =
      u₀ - (1 / ε ^ 2) * ∫ s in (0 : ℝ)..t, allenCahnReaction (exactHomogeneousSol ε u₀ s) := by
  have hcont : Continuous (exactHomogeneousSol ε u₀) :=
    continuous_iff_continuousAt.mpr fun s ↦
      (exactHomogeneousSol_hasDerivAt hε hu₀_pos hu₀_lt s).continuousAt
  have hint_cont : Continuous (fun s : ℝ ↦
      -(1 / ε ^ 2) * allenCahnReaction (exactHomogeneousSol ε u₀ s)) :=
    continuous_const.mul ((hcont.pow 3).sub hcont)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ exactHomogeneousSol_hasDerivAt hε hu₀_pos hu₀_lt s)
    (hint_cont.intervalIntegrable (μ := volume) 0 t)
  rw [exactHomogeneousSol_zero, intervalIntegral.integral_const_mul] at hftc
  linarith

/-- Embedding of the spatially homogeneous trajectory $u(x, t) = \overline{u}(t)$ into the
classical $C^{1,2}$ solution predicate `IsExactAllenCahnSol` on $[0, T] \times \overline{\Omega}$.
-/
theorem exactHomogeneousSol_isExactAllenCahnSol {d : ℕ} {ε u₀ T : ℝ}
    (hε : 0 < ε) (hu₀_pos : 0 < u₀) (hu₀_lt : u₀ < 1) (hT : 0 < T)
    (B : DomainSetting d) :
    IsExactAllenCahnSol ε B (fun _ : EuclidSpace d ↦ u₀)
      (fun t _ ↦ exactHomogeneousSol ε u₀ t) T := by
  have _ := hT
  let v : ℝ → ℝ := exactHomogeneousSol ε u₀
  let dv : ℝ → ℝ := fun t ↦ -(1 / ε ^ 2) * allenCahnReaction (v t)
  let ddv : ℝ → ℝ := fun t ↦ (1 / ε ^ 2) * (1 - 3 * (v t) ^ 2) * dv t
  have hv_deriv : ∀ t : ℝ, HasDerivAt v (dv t) t :=
    exactHomogeneousSol_hasDerivAt hε hu₀_pos hu₀_lt
  have hv_cont : Continuous v :=
    continuous_iff_continuousAt.mpr fun s ↦ (hv_deriv s).continuousAt
  have hderiv_v : deriv v = dv := by
    ext t
    exact (hv_deriv t).deriv
  have hdv_cont : Continuous dv :=
    continuous_const.mul ((hv_cont.pow 3).sub hv_cont)
  have hdv_deriv : ∀ t : ℝ, HasDerivAt dv (ddv t) t := by
    intro t
    have h1 := ((hasDerivAt_allenCahnReaction (v t)).comp t (hv_deriv t)).const_mul (-(1 / ε ^ 2))
    exact h1.congr_deriv (by dsimp only [ddv]; ring)
  have hderiv_dv : deriv dv = ddv := by
    ext t
    exact (hdv_deriv t).deriv
  have hddv_cont : Continuous ddv :=
    (continuous_const.mul
      (continuous_const.sub (continuous_const.mul (hv_cont.pow 2)))).mul hdv_cont
  have hres_eq : ∀ (c : ℝ) (x : EuclidSpace d),
      allenCahnResidual ε (fun _ : EuclidSpace d ↦ c) x =
        -(1 / ε ^ 2) * allenCahnReaction c := by
    intro c x
    rw [allenCahnResidual_apply, allenCahnReaction_apply, laplacianE_apply,
      congrFun InnerProductSpace.laplacian_const x, Pi.zero_apply]
    ring
  refine
    { cont := (hv_cont.comp continuous_fst).continuousOn
      init := fun _ _ ↦ exactHomogeneousSol_zero ε u₀
      compat := fun t _ ↦ isBoundaryCompatible_const B (v t)
      pde := fun t _ x _ ↦ by
        rw [hres_eq (v t) x]
        exact hv_deriv t
      vel_cont := by
        have heq : (fun p : ℝ × EuclidSpace d ↦ deriv v p.1) = dv ∘ Prod.fst := by
          ext p
          rw [hderiv_v]
          rfl
        rw [heq]
        exact (hdv_cont.comp continuous_fst).continuousOn
      init_vel := fun x _ ↦ by
        rw [hderiv_v, hres_eq u₀ x]
        simp [dv, v]
      vel_compat := fun t _ ↦ isBoundaryCompatible_const B (deriv v t)
      vel_dt_cont := by
        have heq : (fun p : ℝ × EuclidSpace d ↦ deriv (fun r ↦ deriv v r) p.1) =
            ddv ∘ Prod.fst := by
          ext p
          rw [hderiv_v, hderiv_dv]
          rfl
        rw [heq]
        exact (hddv_cont.comp continuous_fst).continuousOn
      vel_diff := fun t _ _ _ ↦ by
        rw [hderiv_v]
        exact (hdv_deriv t).differentiableAt
      vel_pde := fun t _ x _ ↦ by
        rw [hderiv_v, hderiv_dv, laplacianE_apply, congrFun InnerProductSpace.laplacian_const x,
          Pi.zero_apply, zero_add] }

/-! ### Section 2: Uniqueness of Bounded Homogeneous ODE Solutions -/

private lemma allenCahnReaction_sub_factor (v w : ℝ) :
    allenCahnReaction v - allenCahnReaction w = (v - w) * (v ^ 2 + v * w + w ^ 2 - 1) := by
  simp only [allenCahnReaction_apply]
  ring

/-- Uniqueness for the homogeneous Allen--Cahn initial-value problem (Equation (A.1)): any
trajectory $v : [0, \infty) \to [0, 1]$ solving $v'(t) + \varepsilon^{-2} f(v(t)) = 0$ with
$v(0) = u_0 \in (0, 1)$ coincides with `exactHomogeneousSol ε u₀` for all $t \ge 0$. -/
theorem homogeneous_ode_unique {ε u₀ : ℝ} (hε : 0 < ε) (hu₀_pos : 0 < u₀) (hu₀_lt : u₀ < 1)
    {v : ℝ → ℝ} (hv_cont : ContinuousOn v (Set.Ici 0)) (hv_zero : v 0 = u₀)
    (hv_bounds : ∀ t ≥ 0, 0 ≤ v t ∧ v t ≤ 1)
    (hv_deriv : ∀ t > 0, HasDerivAt v (-(1 / ε ^ 2) * allenCahnReaction (v t)) t) :
    ∀ t ≥ 0, v t = exactHomogeneousSol ε u₀ t := by
  let w : ℝ → ℝ := exactHomogeneousSol ε u₀
  have hw_cont : Continuous w :=
    continuous_iff_continuousAt.mpr fun s ↦
      (exactHomogeneousSol_hasDerivAt hε hu₀_pos hu₀_lt s).continuousAt
  let k : ℝ := 2 / ε ^ 2
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (-k * t) * (v t - w t) ^ 2
  have hψ_cont : ContinuousOn ψ (Set.Ici 0) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      ((hv_cont.sub hw_cont.continuousOn).pow 2)
  have hψ_deriv : ∀ t > 0, HasDerivAt ψ
      (Real.exp (-k * t) *
        (2 * (v t - w t) * (-(1 / ε ^ 2) * allenCahnReaction (v t) -
          (-(1 / ε ^ 2) * allenCahnReaction (w t))) - k * (v t - w t) ^ 2)) t := by
    intro t ht
    have hdiff : HasDerivAt (fun s ↦ v s - w s)
        (-(1 / ε ^ 2) * allenCahnReaction (v t) - (-(1 / ε ^ 2) * allenCahnReaction (w t))) t :=
      (hv_deriv t ht).sub (exactHomogeneousSol_hasDerivAt hε hu₀_pos hu₀_lt t)
    have hexp : HasDerivAt (fun s ↦ Real.exp (-k * s)) (Real.exp (-k * t) * (-k)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -k * s) (-k) t := by
        simpa using (hasDerivAt_id t).const_mul (-k)
      exact (Real.hasDerivAt_exp (-k * t)).comp t h1
    convert hexp.mul (hdiff.pow 2) using 1
    simp only [Nat.cast_ofNat, Pi.pow_apply]
    ring
  have hψ_nonpos : ∀ t ∈ interior (Set.Ici (0 : ℝ)), deriv ψ t ≤ 0 := by
    intro t ht
    rw [interior_Ici] at ht
    rw [(hψ_deriv t ht).deriv]
    obtain ⟨hv0, _⟩ := hv_bounds t ht.le
    obtain ⟨hw0, _⟩ := exactHomogeneousSol_mem_Ioo hε hu₀_pos hu₀_lt ht
    have hfac := allenCahnReaction_sub_factor (v t) (w t)
    have hbr : 2 * (v t - w t) * (-(1 / ε ^ 2) * allenCahnReaction (v t) -
        (-(1 / ε ^ 2) * allenCahnReaction (w t))) - k * (v t - w t) ^ 2 ≤ 0 := by
      have hid : 2 * (v t - w t) * (-(1 / ε ^ 2) * allenCahnReaction (v t) -
          (-(1 / ε ^ 2) * allenCahnReaction (w t))) - k * (v t - w t) ^ 2 =
          -(2 / ε ^ 2) * (v t - w t) ^ 2 * ((v t) ^ 2 + v t * w t + (w t) ^ 2) := by
        dsimp only [k]
        calc 2 * (v t - w t) * (-(1 / ε ^ 2) * allenCahnReaction (v t) -
              (-(1 / ε ^ 2) * allenCahnReaction (w t))) - (2 / ε ^ 2) * (v t - w t) ^ 2
            = -(2 / ε ^ 2) * ((v t - w t) * (allenCahnReaction (v t) - allenCahnReaction (w t)) +
                (v t - w t) ^ 2) := by ring
          _ = -(2 / ε ^ 2) * ((v t - w t) *
                ((v t - w t) * ((v t) ^ 2 + v t * w t + (w t) ^ 2 - 1)) +
                (v t - w t) ^ 2) := by rw [hfac]
          _ = -(2 / ε ^ 2) * (v t - w t) ^ 2 * ((v t) ^ 2 + v t * w t + (w t) ^ 2) := by ring
      rw [hid]
      have hw_nn : 0 ≤ w t := hu₀_pos.le.trans hw0.le
      have hsum_nn : 0 ≤ (v t) ^ 2 + v t * w t + (w t) ^ 2 := by
        nlinarith [sq_nonneg (v t), sq_nonneg (w t), mul_nonneg hv0 hw_nn]
      have hp : 0 ≤ (2 / ε ^ 2) * (v t - w t) ^ 2 * ((v t) ^ 2 + v t * w t + (w t) ^ 2) :=
        mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hsum_nn
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hbr
  have hant : AntitoneOn ψ (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hψ_cont
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        exact (hψ_deriv t ht).differentiableAt.differentiableWithinAt)
      hψ_nonpos
  intro t ht
  have hle : ψ t ≤ ψ 0 := hant self_mem_Ici ht ht
  have hψ0 : ψ 0 = 0 := by simp [ψ, w, hv_zero]
  rw [hψ0] at hle
  have hsq_eq : (v t - w t) ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle (Real.exp_pos _)) (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_eq)

/-! ### Section 3: Duhamel Principle for Spatially Homogeneous States (Theorem A.1) -/

/-- **Equations (A.3)–(A.5) of Appendix A**: If a strongly continuous semigroup `S` preserves
scalar multiples of `oneVec` and `reactionOp` acts on `c • oneVec` as
`allenCahnReaction c • oneVec`, then `tildeU t := exactHomogeneousSol ε u₀ t • oneVec` is a
fixed point of Duhamel's variation-of-constants operator for all `t ≥ 0`. -/
theorem exactHomogeneousSol_smul_duhamel {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (oneVec : X) (reactionOp : X → X)
    (hconst : ∀ (c : ℝ) {t : ℝ}, 0 ≤ t → S.realOperator t (c • oneVec) = c • oneVec)
    (hreact : ∀ c : ℝ, reactionOp (c • oneVec) = allenCahnReaction c • oneVec)
    {ε u₀ : ℝ} (hε : 0 < ε) (hu₀_pos : 0 < u₀) (hu₀_lt : u₀ < 1) {t : ℝ} (ht : 0 ≤ t) :
    exactHomogeneousSol ε u₀ t • oneVec =
      S.duhamel (fun s ↦ -(1 / ε ^ 2) • reactionOp (exactHomogeneousSol ε u₀ s • oneVec))
        (u₀ • oneVec) t := by
  rw [S.duhamel_apply, hconst u₀ ht]
  have hpt : ∀ s ∈ Set.Ioc 0 t,
      S.realOperator (t - s)
        (-(1 / ε ^ 2) • reactionOp (exactHomogeneousSol ε u₀ s • oneVec)) =
      (-(1 / ε ^ 2) * allenCahnReaction (exactHomogeneousSol ε u₀ s)) • oneVec := by
    intro s hs
    rw [hreact, smul_smul, hconst _ (sub_nonneg.mpr hs.2)]
  rw [setIntegral_congr_fun measurableSet_Ioc hpt, integral_smul_const,
    ← intervalIntegral.integral_of_le ht, intervalIntegral.integral_const_mul,
    exactHomogeneousSol_integral_eq hε hu₀_pos hu₀_lt ht, sub_smul]
  module

/-- The spatially homogeneous trajectory `t ↦ exactHomogeneousSol ε u₀ t • oneVec` is an
inhomogeneous mild solution of the linearized Allen--Cahn Cauchy problem along its own
reaction forcing. -/
theorem exactHomogeneousSol_smul_isInhomogeneousMildSolution {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (oneVec : X) (reactionOp : X → X)
    (hconst : ∀ (c : ℝ) {t : ℝ}, 0 ≤ t → S.realOperator t (c • oneVec) = c • oneVec)
    (hreact : ∀ c : ℝ, reactionOp (c • oneVec) = allenCahnReaction c • oneVec)
    {ε u₀ : ℝ} (hε : 0 < ε) (hu₀_pos : 0 < u₀) (hu₀_lt : u₀ < 1) :
    TauCeti.Semigroups.IsInhomogeneousMildSolution S.generator
      (fun s ↦ -(1 / ε ^ 2) • reactionOp (exactHomogeneousSol ε u₀ s • oneVec))
      (u₀ • oneVec) (fun t ↦ exactHomogeneousSol ε u₀ t • oneVec) := by
  have hv_cont : Continuous (exactHomogeneousSol ε u₀) :=
    continuous_iff_continuousAt.mpr fun s ↦
      (exactHomogeneousSol_hasDerivAt hε hu₀_pos hu₀_lt s).continuousAt
  have hf_eq : (fun s : ℝ ↦ -(1 / ε ^ 2) • reactionOp (exactHomogeneousSol ε u₀ s • oneVec)) =
      fun s : ℝ ↦ (-(1 / ε ^ 2) * allenCahnReaction (exactHomogeneousSol ε u₀ s)) • oneVec := by
    ext s
    rw [hreact, smul_smul]
  have hf_cont : ContinuousOn
      (fun s ↦ -(1 / ε ^ 2) • reactionOp (exactHomogeneousSol ε u₀ s • oneVec)) (Set.Ici 0) := by
    rw [hf_eq]
    exact ((continuous_const.mul ((hv_cont.pow 3).sub hv_cont)).smul continuous_const).continuousOn
  exact (S.isInhomogeneousMildSolution_duhamel hf_cont (u₀ • oneVec)).congr
    (Set.eqOn_refl _ _)
    (fun _ ht ↦ (exactHomogeneousSol_smul_duhamel S oneVec reactionOp hconst hreact
      hε hu₀_pos hu₀_lt ht).symm)

/-- **Theorem A.1 (`thm:homogeneous-reduction`, general semigroup form).**
If `S` preserves scalar multiples of `oneVec`, `reactionOp` restricts on constants to
`allenCahnReaction`, and `u` is the unique global mild Duhamel solution of the Allen--Cahn
evolution problem with constant initial datum `u₀ • oneVec` ($0 < u_0 < 1$), then
$u(t) = v(t) \mathbf{1}$ for all $t \ge 0$, where
$v = \mathrm{exactHomogeneousSol}\;\varepsilon\;u_0$. -/
theorem homogeneous_duhamel_reduction {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (oneVec : X) (reactionOp : X → X)
    (hconst : ∀ (c : ℝ) {t : ℝ}, 0 ≤ t → S.realOperator t (c • oneVec) = c • oneVec)
    (hreact : ∀ c : ℝ, reactionOp (c • oneVec) = allenCahnReaction c • oneVec)
    {ε u₀ : ℝ} (hε : 0 < ε) (hu₀_pos : 0 < u₀) (hu₀_lt : u₀ < 1)
    {u : ℝ → X}
    (hunique : ∀ w : ℝ → X, ContinuousOn w (Set.Ici 0) →
      (∀ t ≥ 0, w t = S.duhamel (fun s ↦ -(1 / ε ^ 2) • reactionOp (w s)) (u₀ • oneVec) t) →
      ∀ t ≥ 0, u t = w t) :
    ∀ t ≥ 0, u t = exactHomogeneousSol ε u₀ t • oneVec := by
  have hv_cont : Continuous (exactHomogeneousSol ε u₀) :=
    continuous_iff_continuousAt.mpr fun s ↦
      (exactHomogeneousSol_hasDerivAt hε hu₀_pos hu₀_lt s).continuousAt
  exact hunique (fun t ↦ exactHomogeneousSol ε u₀ t • oneVec)
    (hv_cont.smul continuous_const).continuousOn
    (fun _ ht ↦ exactHomogeneousSol_smul_duhamel S oneVec reactionOp hconst hreact
      hε hu₀_pos hu₀_lt ht)

/-- Direct `IsInhomogeneousMildSolution.unique` corollary of Theorem A.1: any inhomogeneous mild
solution for `S.generator` with initial datum `u₀ • oneVec` and forcing
`s ↦ -(1 / ε ^ 2) • reactionOp (exactHomogeneousSol ε u₀ s • oneVec)` agrees on `[0, ∞)` with
`t ↦ exactHomogeneousSol ε u₀ t • oneVec`. -/
theorem homogeneous_duhamel_reduction_of_same_forcing {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (oneVec : X) (reactionOp : X → X)
    (hconst : ∀ (c : ℝ) {t : ℝ}, 0 ≤ t → S.realOperator t (c • oneVec) = c • oneVec)
    (hreact : ∀ c : ℝ, reactionOp (c • oneVec) = allenCahnReaction c • oneVec)
    {ε u₀ : ℝ} (hε : 0 < ε) (hu₀_pos : 0 < u₀) (hu₀_lt : u₀ < 1)
    {u : ℝ → X}
    (hu : TauCeti.Semigroups.IsInhomogeneousMildSolution S.generator
      (fun s ↦ -(1 / ε ^ 2) • reactionOp (exactHomogeneousSol ε u₀ s • oneVec))
      (u₀ • oneVec) u) :
    ∀ t ≥ 0, u t = exactHomogeneousSol ε u₀ t • oneVec := by
  have htilde := exactHomogeneousSol_smul_isInhomogeneousMildSolution S oneVec reactionOp
    hconst hreact hε hu₀_pos hu₀_lt
  exact fun _ ht ↦ hu.unique htilde ht

/-- The constant function $\mathbf{1} \in L^2(\Omega)$ on an open set $\Omega \subset E$ of
finite Lebesgue measure. -/
@[expose] noncomputable def neumannOneL2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Ω : TopologicalSpace.Opens E) (hΩ : MeasureTheory.volume (Ω : Set E) ≠ ⊤) :
    MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Ω : Set E)) :=
  have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Ω : Set E)) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr hΩ
  (MeasureTheory.memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))

/-- Invariance of constant functions $c \mathbf{1} \in L^2(\Omega)$ under the Neumann heat
semigroup `TauCeti.PDE.neumannSemigroupL2 Ω` (Equation (A.2)). -/
theorem neumannSemigroupL2_realOperator_smul_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Ω : TopologicalSpace.Opens E) (hΩ : MeasureTheory.volume (Ω : Set E) ≠ ⊤)
    (c : ℝ) {t : ℝ} (_ht : 0 ≤ t) :
    (TauCeti.PDE.neumannSemigroupL2 Ω).toStronglyContinuousSemigroup.realOperator t
      (c • neumannOneL2 Ω hΩ) = c • neumannOneL2 Ω hΩ := by
  let μ := MeasureTheory.volume.restrict (Ω : Set E)
  have : MeasureTheory.IsFiniteMeasure μ := MeasureTheory.isFiniteMeasure_restrict.mpr hΩ
  have hsmul_eq : c • neumannOneL2 Ω hΩ =
      (MeasureTheory.memLp_const c).toLp (fun _ : E ↦ c) := by
    refine MeasureTheory.Lp.ext ?_
    filter_upwards [MeasureTheory.Lp.coeFn_smul c (neumannOneL2 Ω hΩ),
      (MeasureTheory.memLp_const (1 : ℝ)).coeFn_toLp,
      (MeasureTheory.memLp_const c).coeFn_toLp] with x hsm h1 hc
    rw [hsm, Pi.smul_apply, neumannOneL2, h1, hc, smul_eq_mul, mul_one]
  rw [hsmul_eq, TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
    TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  exact TauCeti.PDE.neumannSemigroupL2_const Ω hΩ c t.toNNReal

/-- **Theorem A.1 (`thm:homogeneous-reduction`, $L^2(\Omega)$ Neumann semigroup instantiation).**
For the Neumann heat semigroup `TauCeti.PDE.neumannSemigroupL2 Ω` on a finite-measure open set
$\Omega \subset E$, the global mild Allen--Cahn solution starting from $u_0 \mathbf{1}$
($0 < u_0 < 1$) equals
$t \mapsto \mathrm{exactHomogeneousSol}\;\varepsilon\;u_0\;t \cdot \mathbf{1}$. -/
theorem neumann_homogeneous_duhamel_reduction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Ω : TopologicalSpace.Opens E) (hΩ : MeasureTheory.volume (Ω : Set E) ≠ ⊤)
    (reactionOp : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Ω : Set E)) →
      MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Ω : Set E)))
    (hreact : ∀ c : ℝ, reactionOp (c • neumannOneL2 Ω hΩ) =
      allenCahnReaction c • neumannOneL2 Ω hΩ)
    {ε u₀ : ℝ} (hε : 0 < ε) (hu₀_pos : 0 < u₀) (hu₀_lt : u₀ < 1)
    {u : ℝ → MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Ω : Set E))}
    (hunique : ∀ w : ℝ → MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Ω : Set E)),
      ContinuousOn w (Set.Ici 0) →
      (∀ t ≥ 0, w t = (TauCeti.PDE.neumannSemigroupL2 Ω).toStronglyContinuousSemigroup.duhamel
        (fun s ↦ -(1 / ε ^ 2) • reactionOp (w s)) (u₀ • neumannOneL2 Ω hΩ) t) →
      ∀ t ≥ 0, u t = w t) :
    ∀ t ≥ 0, u t = exactHomogeneousSol ε u₀ t • neumannOneL2 Ω hΩ :=
  homogeneous_duhamel_reduction
    (TauCeti.PDE.neumannSemigroupL2 Ω).toStronglyContinuousSemigroup
    (neumannOneL2 Ω hΩ) reactionOp
    (fun c {_} ht ↦ neumannSemigroupL2_realOperator_smul_one Ω hΩ c ht)
    hreact hε hu₀_pos hu₀_lt hunique

/-! ### Section 4: Failure of Constant Invariance under Homogeneous Dirichlet Boundary Conditions -/

/-- Homogeneous Dirichlet boundary condition $u(0) = 0$ and $u(\pi) = 0$ on $(0, \pi)$. -/
@[expose] def HasHomogeneousDirichletPi (u : ℝ → ℝ) : Prop :=
  u 0 = 0 ∧ u Real.pi = 0

/-- Logical unfolding of `HasHomogeneousDirichletPi`. -/
@[simp]
theorem hasHomogeneousDirichletPi_iff (u : ℝ → ℝ) :
    HasHomogeneousDirichletPi u ↔ u 0 = 0 ∧ u Real.pi = 0 :=
  Iff.rfl

/-- **Remark A.3 (Failure of constant invariance under homogeneous Dirichlet boundary conditions).**
On $(0, \pi)$, a spatially constant function $u(x) \equiv c$ satisfies the homogeneous Dirichlet
boundary conditions $u(0) = u(\pi) = 0$ if and only if $c = 0$. -/
theorem dirichlet_noninvariance_of_constants (c : ℝ) :
    HasHomogeneousDirichletPi (fun _ : ℝ ↦ c) ↔ c = 0 := by
  simp [HasHomogeneousDirichletPi]

/-- No nonzero constant function satisfies homogeneous Dirichlet boundary conditions
on $(0, \pi)$. -/
theorem dirichlet_nonzero_const_not_compatible {c : ℝ} (hc : c ≠ 0) :
    ¬ HasHomogeneousDirichletPi (fun _ : ℝ ↦ c) := by
  rw [dirichlet_noninvariance_of_constants]
  exact hc

end

end Papers.arxiv_2609_19023
