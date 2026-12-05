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
public import Papers.arxiv_2609_19023.MaximumPrinciples
public import Papers.arxiv_2609_19023.ExactFlow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Continuous Initial-Velocity Diagnostics and Neumann Domain Instantiation

Formalization of the Section 1 introductory cosine sign-contrast analysis, the Subsection 5.1 and
Subsection 5.3 continuous initial-velocity diagnostics, and a concrete radial non-vacuity
instantiation on homogeneous-Neumann Euclidean balls in Pansheng Li and Dongling Wang, *Pointwise
Monotonicity of the Allen--Cahn Flow and Dynamical Limitations of Energy-Stable Schemes*
(`arXiv:2609.19023v1`).

## Main declarations

* `introductory_cosine_sign_contrast`: Section 1 introductory periodic cosine profile
  $u_0(x) = a + b\cos(kx)$ demonstrating $0 < u_0 < 1$ with mixed-sign initial PDE velocity.
* `diagnosticProfilePos`, `diagnosticProfileMix`, `diagnostic_cosine_pair`: 1D initial-velocity
  sign contrast on $(0, 2\pi)$ with $\varepsilon = 1/2$ (Subsection 5.1, Equation (5.1)).
* `diagnosticProfile2D`, `diagnostic_2d_cosine_admissible`: 2D cosine admissibility
  $\mathcal{R}_{1/2}(u_0) \ge 17/16 > 0$ on $(0, 2\pi)^2$ (Subsection 5.3, Equation (5.5)).
* `neumannBallRadialProfile`, `neumannBall_radial_compatible`,
  `neumannBall_nonhomogeneous_admissible`: concrete smooth radial profile
  $\phi(x) = (\|x\|^2 - R^2)^2$ on the homogeneous-Neumann ball $B(0, R) \subset \mathbb{R}^d$
  with $\Delta\phi(0) \neq 0$ and admissible small perturbations in $\mathcal{A}_\varepsilon^+$.
-/

namespace Papers.arxiv_2609_19023

open scoped InnerProductSpace Laplacian
open InnerProductSpace TauCeti

public section

/-! ### Section 1 introductory cosine sign contrast -/

/-- Section 1 introductory cosine sign contrast: for $u_0(x) = a + b \cos(k x)$ on $(0, 2\pi)$
with $k \ge 1$, $0 < a - b < a + b < 1$, and $\varepsilon > 0$, we have $0 < u_0(x) < 1$ everywhere
and $u_0 \in C^2_{\mathrm{per}}$, while $\mathcal{R}_\varepsilon(u_0)(0) < 0$ and
$\mathcal{R}_\varepsilon(u_0)(\pi/k) > 0$ whenever
$k^2 > (a + b)(1 - (a + b)^2) / (\varepsilon^2 b)$; hence $u_0 \notin \mathcal{A}_\varepsilon^+$. -/
theorem introductory_cosine_sign_contrast (P : PeriodicCell 1) (hP : P.period 0 = 2 * Real.pi)
    {ε a b : ℝ} {k : ℕ} (hε : 0 < ε) (hk : 1 ≤ k)
    (hab_lo : 0 < a - b) (hab_mid : a - b < a + b) (hab_hi : a + b < 1)
    (hk_freq : (a + b) * (1 - (a + b) ^ 2) / (ε ^ 2 * b) < (k : ℝ) ^ 2) :
    let u₀ : EuclidSpace 1 → ℝ := fun x ↦ a + b * Real.cos ((k : ℝ) * x.ofLp 0)
    IsBoundaryCompatible (.periodic P) u₀ ∧
    (∀ x : EuclidSpace 1, 0 < u₀ x ∧ u₀ x < 1) ∧
    (∀ x : EuclidSpace 1, allenCahnResidual ε u₀ x =
      -b * (k : ℝ) ^ 2 * Real.cos ((k : ℝ) * x.ofLp 0) +
        (1 / ε ^ 2) * (a + b * Real.cos ((k : ℝ) * x.ofLp 0)) *
          (1 - (a + b * Real.cos ((k : ℝ) * x.ofLp 0)) ^ 2)) ∧
    allenCahnResidual ε u₀ 0 < 0 ∧
    0 < allenCahnResidual ε u₀ (EuclideanSpace.single 0 (Real.pi / (k : ℝ))) ∧
    ¬ AdmissiblePos ε (.periodic P) u₀ := by
  dsimp only
  let g : ℝ → ℝ := fun t ↦ a + b * Real.cos ((k : ℝ) * t)
  let u₀ : EuclidSpace 1 → ℝ := fun x ↦ g (x.ofLp 0)
  have hb : 0 < b := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
  have hcoord_cd : ContDiff ℝ 2 (fun x : EuclidSpace 1 ↦ x.ofLp 0) :=
    ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0).comp
      (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap).contDiff
  have hg_cd : ContDiff ℝ 2 g :=
    contDiff_const.add
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
  have hu₀_compat : IsBoundaryCompatible (.periodic P) u₀ := by
    refine ⟨hg_cd.comp hcoord_cd, fun i x ↦ ?_⟩
    fin_cases i
    change u₀ (x + P.period 0 • EuclideanSpace.single 0 (1 : ℝ)) = u₀ x
    rw [hP]
    have hshift :
        (x + (2 * Real.pi) • EuclideanSpace.single 0 (1 : ℝ)).ofLp 0 =
          x.ofLp 0 + 2 * Real.pi := by
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply]; simp
    dsimp only [u₀, g]
    rw [hshift]
    have harg : (k : ℝ) * (x.ofLp 0 + 2 * Real.pi) =
        (k : ℝ) * x.ofLp 0 + (k : ℕ) * (2 * Real.pi) := by ring
    rw [harg, Real.cos_add_nat_mul_two_pi]
  have hderiv1 : deriv g = fun t ↦ -b * (k : ℝ) * Real.sin ((k : ℝ) * t) := by
    ext t
    have hd1 : HasDerivAt (fun s : ℝ ↦ (k : ℝ) * s) (k : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (k : ℝ)
    have hd2 : HasDerivAt g (0 + b * (-Real.sin ((k : ℝ) * t) * (k : ℝ))) t :=
      (hasDerivAt_const t a).add ((Real.hasDerivAt_cos ((k : ℝ) * t)).comp t hd1 |>.const_mul b)
    convert hd2.deriv using 1; ring
  have hderiv2 : deriv (deriv g) = fun t ↦ -b * (k : ℝ) ^ 2 * Real.cos ((k : ℝ) * t) := by
    ext t; rw [hderiv1]
    have hd1 : HasDerivAt (fun s : ℝ ↦ (k : ℝ) * s) (k : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (k : ℝ)
    have hd2 : HasDerivAt (fun s : ℝ ↦ -b * (k : ℝ) * Real.sin ((k : ℝ) * s))
        ((-b * (k : ℝ)) * (Real.cos ((k : ℝ) * t) * (k : ℝ))) t :=
      ((Real.hasDerivAt_sin ((k : ℝ) * t)).comp t hd1).const_mul (-b * (k : ℝ))
    convert hd2.deriv using 1; ring
  have hres_eq : ∀ x : EuclidSpace 1, allenCahnResidual ε u₀ x =
      -b * (k : ℝ) ^ 2 * Real.cos ((k : ℝ) * x.ofLp 0) +
        (1 / ε ^ 2) * (a + b * Real.cos ((k : ℝ) * x.ofLp 0)) *
          (1 - (a + b * Real.cos ((k : ℝ) * x.ofLp 0)) ^ 2) := by
    intro x
    have hlap : laplacianE u₀ x = -b * (k : ℝ) ^ 2 * Real.cos ((k : ℝ) * x.ofLp 0) := by
      change laplacianE (fun y : EuclidSpace 1 ↦ g (y.ofLp 0)) x = _
      rw [laplacianE_of_real_fn g x, hderiv2]
    rw [allenCahnResidual_apply, hlap]; dsimp only [u₀, g]; ring
  have hrange : ∀ x : EuclidSpace 1, 0 < u₀ x ∧ u₀ x < 1 := by
    intro x
    have hcos := abs_le.mp (Real.abs_cos_le_one ((k : ℝ) * x.ofLp 0))
    dsimp only [u₀, g]; exact ⟨by nlinarith, by nlinarith⟩
  have hres0 : allenCahnResidual ε u₀ 0 < 0 := by
    rw [hres_eq 0]; simp only [PiLp.zero_apply, mul_zero, Real.cos_zero, mul_one]
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    have hmul : (a + b) * (1 - (a + b) ^ 2) < (k : ℝ) ^ 2 * (ε ^ 2 * b) :=
      (div_lt_iff₀ (mul_pos hε2 hb)).mp hk_freq
    have hdiv : (1 / ε ^ 2) * (a + b) * (1 - (a + b) ^ 2) < b * (k : ℝ) ^ 2 := by
      rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div, div_lt_iff₀ hε2]
      linarith [show (k : ℝ) ^ 2 * (ε ^ 2 * b) = b * (k : ℝ) ^ 2 * ε ^ 2 by ring]
    linarith
  have hres_pi : 0 < allenCahnResidual ε u₀ (EuclideanSpace.single 0 (Real.pi / (k : ℝ))) := by
    rw [hres_eq]
    have hcoord :
        (EuclideanSpace.single 0 (Real.pi / (k : ℝ)) : EuclidSpace 1).ofLp 0 =
          Real.pi / (k : ℝ) := by simp
    rw [hcoord, mul_div_cancel₀ _ hk_pos.ne', Real.cos_pi]
    have h1ab : 0 < 1 - (a - b) ^ 2 := by nlinarith
    have hreact : 0 < (1 / ε ^ 2) * (a - b) * (1 - (a - b) ^ 2) := by positivity
    have hdiff : 0 < b * (k : ℝ) ^ 2 := by positivity
    linarith [show -b * (k : ℝ) ^ 2 * -1 = b * (k : ℝ) ^ 2 by ring]
  have hnot_adm : ¬ AdmissiblePos ε (.periodic P) u₀ := by
    intro hadm
    have h0_mem : (0 : EuclidSpace 1) ∈ (DomainSetting.periodic P).closedDomain :=
      zero_mem_closedBox P
    linarith [hadm.2.2 0 h0_mem]
  exact ⟨hu₀_compat, hrange, hres_eq, hres0, hres_pi, hnot_adm⟩

/-! ### Subsection 5.1 1D initial-velocity diagnostics -/

/-- Positive-residual cosine initial profile $u_0^+(x) = \frac{1}{2} + \frac{1}{4}\cos x$ on
$(0, 2\pi)$ (Section 5.1, Equation (5.1)). -/
@[expose] noncomputable def diagnosticProfilePos (x : EuclidSpace 1) : ℝ :=
  1 / 2 + (1 / 4) * Real.cos (x.ofLp 0)

@[simp]
theorem diagnosticProfilePos_apply (x : EuclidSpace 1) :
    diagnosticProfilePos x = 1 / 2 + (1 / 4) * Real.cos (x.ofLp 0) :=
  rfl

theorem diagnosticProfilePos_def :
    diagnosticProfilePos = fun x : EuclidSpace 1 ↦ 1 / 2 + (1 / 4) * Real.cos (x.ofLp 0) :=
  rfl

/-- Mixed-residual cosine initial profile
$u_0^{\mathrm{mix}}(x) = \frac{1}{2} + \frac{1}{4}\cos(3x)$ on $(0, 2\pi)$
(Section 5.1, Equation (5.1)). -/
@[expose] noncomputable def diagnosticProfileMix (x : EuclidSpace 1) : ℝ :=
  1 / 2 + (1 / 4) * Real.cos (3 * x.ofLp 0)

@[simp]
theorem diagnosticProfileMix_apply (x : EuclidSpace 1) :
    diagnosticProfileMix x = 1 / 2 + (1 / 4) * Real.cos (3 * x.ofLp 0) :=
  rfl

theorem diagnosticProfileMix_def :
    diagnosticProfileMix =
      fun x : EuclidSpace 1 ↦ 1 / 2 + (1 / 4) * Real.cos (3 * x.ofLp 0) :=
  rfl

/-- Section 5.1 initial-velocity diagnostic on $(0, 2\pi)$ with $\varepsilon = 1/2$: both
$u_0^+$ and $u_0^{\mathrm{mix}}$ take values in $[1/4, 3/4]$, yet
$\mathcal{R}_{1/2}(u_0^+) \ge 17/16 > 0$ (so $u_0^+ \in \mathcal{A}_{1/2}^+$) whereas
$\mathcal{R}_{1/2}(u_0^{\mathrm{mix}})(0) = -15/16 < 0$ and
$\mathcal{R}_{1/2}(u_0^{\mathrm{mix}})(\pi/3) = 51/16 > 0$ (so $u_0^{\mathrm{mix}} \notin
\mathcal{A}_{1/2}^+$). -/
theorem diagnostic_cosine_pair (P : PeriodicCell 1) (hP : P.period 0 = 2 * Real.pi) :
    (∀ x : EuclidSpace 1, 1 / 4 ≤ diagnosticProfilePos x ∧ diagnosticProfilePos x ≤ 3 / 4) ∧
    (∀ x : EuclidSpace 1, 1 / 4 ≤ diagnosticProfileMix x ∧ diagnosticProfileMix x ≤ 3 / 4) ∧
    (∀ x : EuclidSpace 1, 17 / 16 ≤ allenCahnResidual (1 / 2) diagnosticProfilePos x) ∧
    AdmissiblePos (1 / 2) (.periodic P) diagnosticProfilePos ∧
    allenCahnResidual (1 / 2) diagnosticProfileMix 0 = -15 / 16 ∧
    allenCahnResidual (1 / 2) diagnosticProfileMix (EuclideanSpace.single 0 (Real.pi / 3)) =
      51 / 16 ∧
    ¬ AdmissiblePos (1 / 2) (.periodic P) diagnosticProfileMix := by
  have hpos_range : ∀ x : EuclidSpace 1,
      1 / 4 ≤ diagnosticProfilePos x ∧ diagnosticProfilePos x ≤ 3 / 4 := by
    intro x
    have hcos := abs_le.mp (Real.abs_cos_le_one (x.ofLp 0))
    dsimp [diagnosticProfilePos]
    exact ⟨by linarith, by linarith⟩
  have hmix_range : ∀ x : EuclidSpace 1,
      1 / 4 ≤ diagnosticProfileMix x ∧ diagnosticProfileMix x ≤ 3 / 4 := by
    intro x
    have hcos := abs_le.mp (Real.abs_cos_le_one (3 * x.ofLp 0))
    dsimp [diagnosticProfileMix]
    exact ⟨by linarith, by linarith⟩
  have hpos_res_eq : ∀ x : EuclidSpace 1,
      allenCahnResidual (1 / 2) diagnosticProfilePos x =
        3 / 2 - (3 / 8) * (Real.cos (x.ofLp 0)) ^ 2 - (1 / 16) * (Real.cos (x.ofLp 0)) ^ 3 := by
    intro x
    let g : ℝ → ℝ := fun t ↦ 1 / 2 + (1 / 4) * Real.cos t
    have hd1 : deriv g = fun t ↦ -(1 / 4) * Real.sin t := by
      ext t
      have hd : HasDerivAt g (0 + (1 / 4) * (-Real.sin t)) t :=
        (hasDerivAt_const t (1 / 2 : ℝ)).add ((Real.hasDerivAt_cos t).const_mul (1 / 4 : ℝ))
      convert hd.deriv using 1
      ring
    have hd2 : deriv (deriv g) = fun t ↦ -(1 / 4) * Real.cos t := by
      ext t
      rw [hd1]
      have hd : HasDerivAt (fun s : ℝ ↦ -(1 / 4) * Real.sin s) (-(1 / 4) * Real.cos t) t :=
        (Real.hasDerivAt_sin t).const_mul (-(1 / 4 : ℝ))
      exact hd.deriv
    have hlap : laplacianE diagnosticProfilePos x = -(1 / 4) * Real.cos (x.ofLp 0) := by
      change laplacianE (fun y : EuclidSpace 1 ↦ g (y.ofLp 0)) x = _
      rw [laplacianE_of_real_fn g x, hd2]
    rw [allenCahnResidual_apply, hlap]
    dsimp [diagnosticProfilePos]
    ring
  have hpos_res_ge : ∀ x : EuclidSpace 1,
      17 / 16 ≤ allenCahnResidual (1 / 2) diagnosticProfilePos x := by
    intro x
    rw [hpos_res_eq x]
    have hcos := abs_le.mp (Real.abs_cos_le_one (x.ofLp 0))
    set c := Real.cos (x.ofLp 0)
    have hc2 : c ^ 2 ≤ 1 := by nlinarith
    have hc3 : c ^ 3 ≤ 1 := by nlinarith
    linarith
  have hadm_pos : AdmissiblePos (1 / 2) (.periodic P) diagnosticProfilePos := by
    have h1 := example_shifted_cosine_admissible P hP (ε := 1 / 2) (c := 1 / 2) (a := 1 / 4) 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hfn : (fun x : EuclidSpace 1 ↦ (1 / 2 : ℝ) + (1 / 4) * Real.cos ((1 : ℕ) * x.ofLp 0)) =
        diagnosticProfilePos := by
      ext x
      simp [diagnosticProfilePos]
    rwa [hfn] at h1
  have hmix_res_eq : ∀ x : EuclidSpace 1,
      allenCahnResidual (1 / 2) diagnosticProfileMix x =
        3 / 2 - 2 * Real.cos (3 * x.ofLp 0) -
          (3 / 8) * (Real.cos (3 * x.ofLp 0)) ^ 2 -
          (1 / 16) * (Real.cos (3 * x.ofLp 0)) ^ 3 := by
    intro x
    let g : ℝ → ℝ := fun t ↦ 1 / 2 + (1 / 4) * Real.cos (3 * t)
    have hd1 : deriv g = fun t ↦ -(3 / 4) * Real.sin (3 * t) := by
      ext t
      have ht3 : HasDerivAt (fun s : ℝ ↦ 3 * s) 3 t := by
        simpa using (hasDerivAt_id t).const_mul (3 : ℝ)
      have hd : HasDerivAt g (0 + (1 / 4) * (-Real.sin (3 * t) * 3)) t :=
        (hasDerivAt_const t (1 / 2 : ℝ)).add
          (((Real.hasDerivAt_cos (3 * t)).comp t ht3).const_mul (1 / 4 : ℝ))
      convert hd.deriv using 1
      ring
    have hd2 : deriv (deriv g) = fun t ↦ -(9 / 4) * Real.cos (3 * t) := by
      ext t
      rw [hd1]
      have ht3 : HasDerivAt (fun s : ℝ ↦ 3 * s) 3 t := by
        simpa using (hasDerivAt_id t).const_mul (3 : ℝ)
      have hd : HasDerivAt (fun s : ℝ ↦ -(3 / 4) * Real.sin (3 * s))
          (-(3 / 4) * (Real.cos (3 * t) * 3)) t :=
        (((Real.hasDerivAt_sin (3 * t)).comp t ht3).const_mul (-(3 / 4 : ℝ)))
      convert hd.deriv using 1
      ring
    have hlap : laplacianE diagnosticProfileMix x = -(9 / 4) * Real.cos (3 * x.ofLp 0) := by
      change laplacianE (fun y : EuclidSpace 1 ↦ g (y.ofLp 0)) x = _
      rw [laplacianE_of_real_fn g x, hd2]
    rw [allenCahnResidual_apply, hlap]
    dsimp [diagnosticProfileMix]
    ring
  have hmix_zero : allenCahnResidual (1 / 2) diagnosticProfileMix 0 = -15 / 16 := by
    rw [hmix_res_eq 0]
    simp
    norm_num
  have hmix_pi3 :
      allenCahnResidual (1 / 2) diagnosticProfileMix (EuclideanSpace.single 0 (Real.pi / 3)) =
        51 / 16 := by
    rw [hmix_res_eq]
    have hcoord : (EuclideanSpace.single 0 (Real.pi / 3) : EuclidSpace 1).ofLp 0 = Real.pi / 3 := by
      simp
    rw [hcoord]
    have h3 : 3 * (Real.pi / 3) = Real.pi := by ring
    rw [h3, Real.cos_pi]
    norm_num
  have hnot_adm : ¬ AdmissiblePos (1 / 2) (.periodic P) diagnosticProfileMix := by
    intro hadm
    have h0_mem : (0 : EuclidSpace 1) ∈ (DomainSetting.periodic P).closedDomain :=
      zero_mem_closedBox P
    have hnonneg := hadm.2.2 0 h0_mem
    rw [hmix_zero] at hnonneg
    linarith
  exact ⟨hpos_range, hmix_range, hpos_res_ge, hadm_pos, hmix_zero, hmix_pi3, hnot_adm⟩

/-! ### Subsection 5.3 2D cosine admissibility diagnostic -/

/-- Two-dimensional cosine initial profile $u_0(x, y) = \frac{1}{2} + \frac{1}{8}(\cos x + \cos y)$
on $\Omega_2 = (0, 2\pi)^2$ (Subsection 5.3). -/
@[expose] noncomputable def diagnosticProfile2D (x : EuclidSpace 2) : ℝ :=
  1 / 2 + (1 / 8) * (Real.cos (x.ofLp 0) + Real.cos (x.ofLp 1))

@[simp]
theorem diagnosticProfile2D_apply (x : EuclidSpace 2) :
    diagnosticProfile2D x = 1 / 2 + (1 / 8) * (Real.cos (x.ofLp 0) + Real.cos (x.ofLp 1)) :=
  rfl

theorem diagnosticProfile2D_def :
    diagnosticProfile2D =
      fun x : EuclidSpace 2 ↦ 1 / 2 + (1 / 8) * (Real.cos (x.ofLp 0) + Real.cos (x.ofLp 1)) :=
  rfl

/-- Subsection 5.3 two-dimensional cosine admissibility (`eq:two-dimensional-residual-positive`):
on $\Omega_2 = (0, 2\pi)^2$ with periodic boundary conditions and $\varepsilon = 1/2$,
$u_0(x, y) = \frac{1}{2} + \frac{1}{8}(\cos x + \cos y)$ satisfies
$\frac{1}{4} \le u_0(x, y) \le \frac{3}{4}$, $\Delta u_0 = -\frac{1}{8}(\cos x + \cos y)$, and
$\mathcal{R}_{1/2}(u_0) = \frac{3}{2} - \frac{3}{32} q^2 - \frac{1}{128} q^3 \ge \frac{17}{16} > 0$,
so $u_0 \in \mathcal{A}_{1/2}^+$. -/
theorem diagnostic_2d_cosine_admissible (P : PeriodicCell 2)
    (hP : ∀ i : Fin 2, P.period i = 2 * Real.pi) :
    (∀ x : EuclidSpace 2, 1 / 4 ≤ diagnosticProfile2D x ∧ diagnosticProfile2D x ≤ 3 / 4) ∧
    (∀ x : EuclidSpace 2,
      laplacianE diagnosticProfile2D x =
        -(1 / 8) * (Real.cos (x.ofLp 0) + Real.cos (x.ofLp 1))) ∧
    (∀ x : EuclidSpace 2,
      let q := Real.cos (x.ofLp 0) + Real.cos (x.ofLp 1)
      allenCahnResidual (1 / 2) diagnosticProfile2D x =
        3 / 2 - (3 / 32) * q ^ 2 - (1 / 128) * q ^ 3 ∧
      17 / 16 ≤ allenCahnResidual (1 / 2) diagnosticProfile2D x) ∧
    AdmissiblePos (1 / 2) (.periodic P) diagnosticProfile2D := by
  have hcoord_cd : ∀ i : Fin 2, ContDiff ℝ 2 (fun x : EuclidSpace 2 ↦ x.ofLp i) := fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) i).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).contDiff
  have hcos_cd : ∀ i : Fin 2, ContDiff ℝ 2 (fun x : EuclidSpace 2 ↦ Real.cos (x.ofLp i)) :=
    fun i ↦ Real.contDiff_cos.comp (hcoord_cd i)
  have h2d_cd : ContDiff ℝ 2 diagnosticProfile2D :=
    contDiff_const.add (contDiff_const.mul ((hcos_cd 0).add (hcos_cd 1)))
  have h2d_per : P.IsPeriodic diagnosticProfile2D := by
    intro i x
    fin_cases i
    · change diagnosticProfile2D (x + P.period 0 • EuclideanSpace.single 0 (1 : ℝ)) =
        diagnosticProfile2D x
      rw [hP 0]
      have hc0 : (x + (2 * Real.pi) • EuclideanSpace.single 0 (1 : ℝ)).ofLp 0 =
          x.ofLp 0 + 2 * Real.pi := by
        rw [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply]; simp
      have hc1 : (x + (2 * Real.pi) • EuclideanSpace.single 0 (1 : ℝ)).ofLp 1 = x.ofLp 1 := by
        rw [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply]; simp
      dsimp only [diagnosticProfile2D]
      rw [hc0, hc1, Real.cos_add_two_pi]
    · change diagnosticProfile2D (x + P.period 1 • EuclideanSpace.single 1 (1 : ℝ)) =
        diagnosticProfile2D x
      rw [hP 1]
      have hc0 : (x + (2 * Real.pi) • EuclideanSpace.single 1 (1 : ℝ)).ofLp 0 = x.ofLp 0 := by
        rw [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply]; simp
      have hc1 : (x + (2 * Real.pi) • EuclideanSpace.single 1 (1 : ℝ)).ofLp 1 =
          x.ofLp 1 + 2 * Real.pi := by
        rw [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply]; simp
      dsimp only [diagnosticProfile2D]
      rw [hc0, hc1, Real.cos_add_two_pi]
  have hlap_coord : ∀ (j : Fin 2) (x : EuclidSpace 2),
      laplacianE (fun y : EuclidSpace 2 ↦ Real.cos (y.ofLp j)) x = -Real.cos (x.ofLp j) := by
    intro j x
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    let L : EuclidSpace 2 →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) j).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
    have hdir1 : ∀ (i : Fin 2) (y : EuclidSpace 2),
        fderiv ℝ (fun z : EuclidSpace 2 ↦ Real.cos (z.ofLp j)) y (e i) =
          -Real.sin (y.ofLp j) * (e i).ofLp j := by
      intro i y
      have hd : HasFDerivAt ((fun t : ℝ ↦ Real.cos t) ∘ L)
          ((-Real.sin (y.ofLp j)) • L) y :=
        (Real.hasDerivAt_cos (y.ofLp j)).comp_hasFDerivAt y L.hasFDerivAt
      change fderiv ℝ ((fun t : ℝ ↦ Real.cos t) ∘ L) y (e i) = _
      rw [hd.fderiv]
      simp [L, smul_eq_mul]
    have hdiff_fderiv : DifferentiableAt ℝ
        (fderiv ℝ (fun z : EuclidSpace 2 ↦ Real.cos (z.ofLp j))) x := by
      have hfn : fderiv ℝ (fun z : EuclidSpace 2 ↦ Real.cos (z.ofLp j)) =
          fun y ↦ (-Real.sin (y.ofLp j)) • L := by
        ext y
        have hd : HasFDerivAt ((fun t : ℝ ↦ Real.cos t) ∘ L)
            ((-Real.sin (y.ofLp j)) • L) y :=
          (Real.hasDerivAt_cos (y.ofLp j)).comp_hasFDerivAt y L.hasFDerivAt
        exact congrFun (congrArg DFunLike.coe hd.fderiv) _
      rw [hfn]
      exact ((Real.differentiable_sin.comp L.differentiable).neg.smul_const L).differentiableAt
    have hsum := TauCeti.laplacian_eq_sum_fderiv_fderiv_apply e hdiff_fderiv
    rw [laplacianE_apply, hsum, Fin.sum_univ_two]
    have ht0 : fderiv ℝ (fun y : EuclidSpace 2 ↦
        fderiv ℝ (fun z : EuclidSpace 2 ↦ Real.cos (z.ofLp j)) y (e 0)) x (e 0) =
        -Real.cos (x.ofLp j) * ((e 0).ofLp j) ^ 2 := by
      have hfn : (fun y : EuclidSpace 2 ↦
          fderiv ℝ (fun z : EuclidSpace 2 ↦ Real.cos (z.ofLp j)) y (e 0)) =
          (fun t : ℝ ↦ -Real.sin t * (e 0).ofLp j) ∘ L := funext (hdir1 0)
      have hd1 : HasDerivAt (fun t : ℝ ↦ -Real.sin t * (e 0).ofLp j)
          (-Real.cos (x.ofLp j) * (e 0).ofLp j) (x.ofLp j) :=
        (Real.hasDerivAt_sin (x.ofLp j)).neg.mul_const ((e 0).ofLp j)
      have hd : HasFDerivAt ((fun t : ℝ ↦ -Real.sin t * (e 0).ofLp j) ∘ L)
          ((-Real.cos (x.ofLp j) * (e 0).ofLp j) • L) x :=
        hd1.comp_hasFDerivAt x L.hasFDerivAt
      rw [hfn, hd.fderiv]
      simp [L, smul_eq_mul]; ring
    have ht1 : fderiv ℝ (fun y : EuclidSpace 2 ↦
        fderiv ℝ (fun z : EuclidSpace 2 ↦ Real.cos (z.ofLp j)) y (e 1)) x (e 1) =
        -Real.cos (x.ofLp j) * ((e 1).ofLp j) ^ 2 := by
      have hfn : (fun y : EuclidSpace 2 ↦
          fderiv ℝ (fun z : EuclidSpace 2 ↦ Real.cos (z.ofLp j)) y (e 1)) =
          (fun t : ℝ ↦ -Real.sin t * (e 1).ofLp j) ∘ L := funext (hdir1 1)
      have hd1 : HasDerivAt (fun t : ℝ ↦ -Real.sin t * (e 1).ofLp j)
          (-Real.cos (x.ofLp j) * (e 1).ofLp j) (x.ofLp j) :=
        (Real.hasDerivAt_sin (x.ofLp j)).neg.mul_const ((e 1).ofLp j)
      have hd : HasFDerivAt ((fun t : ℝ ↦ -Real.sin t * (e 1).ofLp j) ∘ L)
          ((-Real.cos (x.ofLp j) * (e 1).ofLp j) • L) x :=
        hd1.comp_hasFDerivAt x L.hasFDerivAt
      rw [hfn, hd.fderiv]
      simp [L, smul_eq_mul]; ring
    rw [ht0, ht1]
    fin_cases j <;> simp [e]
  have hlap_2d : ∀ x : EuclidSpace 2,
      laplacianE diagnosticProfile2D x =
        -(1 / 8) * (Real.cos (x.ofLp 0) + Real.cos (x.ofLp 1)) := by
    intro x
    have heq : diagnosticProfile2D =
        (fun _ : EuclidSpace 2 ↦ (1 / 2 : ℝ)) +
          (1 / 8 : ℝ) • ((fun y : EuclidSpace 2 ↦ Real.cos (y.ofLp 0)) +
            (fun y : EuclidSpace 2 ↦ Real.cos (y.ofLp 1))) := by
      ext y; simp [diagnosticProfile2D, smul_eq_mul]; ring
    rw [heq, laplacianE_add, laplacianE_const, zero_add, laplacianE_smul,
      laplacianE_add, hlap_coord 0 x, hlap_coord 1 x]
    · ring
    · exact (hcos_cd 0).contDiffAt
    · exact (hcos_cd 1).contDiffAt
    · exact ((hcos_cd 0).add (hcos_cd 1)).contDiffAt
    · exact contDiff_const.contDiffAt
    · exact (((hcos_cd 0).add (hcos_cd 1)).const_smul (1 / 8 : ℝ)).contDiffAt
  have hrange : ∀ x : EuclidSpace 2,
      1 / 4 ≤ diagnosticProfile2D x ∧ diagnosticProfile2D x ≤ 3 / 4 := by
    intro x
    have hc0 := abs_le.mp (Real.abs_cos_le_one (x.ofLp 0))
    have hc1 := abs_le.mp (Real.abs_cos_le_one (x.ofLp 1))
    dsimp only [diagnosticProfile2D]
    exact ⟨by linarith, by linarith⟩
  have hres : ∀ x : EuclidSpace 2,
      let q := Real.cos (x.ofLp 0) + Real.cos (x.ofLp 1)
      allenCahnResidual (1 / 2) diagnosticProfile2D x =
        3 / 2 - (3 / 32) * q ^ 2 - (1 / 128) * q ^ 3 ∧
      17 / 16 ≤ allenCahnResidual (1 / 2) diagnosticProfile2D x := by
    intro x
    dsimp only
    set q := Real.cos (x.ofLp 0) + Real.cos (x.ofLp 1)
    have hres_eq : allenCahnResidual (1 / 2) diagnosticProfile2D x =
        3 / 2 - (3 / 32) * q ^ 2 - (1 / 128) * q ^ 3 := by
      rw [allenCahnResidual_apply, hlap_2d x]
      dsimp only [diagnosticProfile2D, q]
      ring
    refine ⟨hres_eq, ?_⟩
    rw [hres_eq]
    have hc0 := abs_le.mp (Real.abs_cos_le_one (x.ofLp 0))
    have hc1 := abs_le.mp (Real.abs_cos_le_one (x.ofLp 1))
    have hq_lo : -2 ≤ q := by dsimp [q]; linarith
    have hq_hi : q ≤ 2 := by dsimp [q]; linarith
    have hq2 : q ^ 2 ≤ 4 := by nlinarith
    have hq3 : q ^ 3 ≤ 8 := by nlinarith
    linarith
  refine ⟨hrange, hlap_2d, hres, ⟨⟨h2d_cd, h2d_per⟩,
    fun x _ ↦ ⟨by linarith [(hrange x).1], by linarith [(hrange x).2]⟩,
    fun x _ ↦ by linarith [(hres x).2]⟩⟩

/-! ### Non-vacuity instantiation on homogeneous-Neumann Euclidean balls -/

/-- Smooth radial profile $\phi(x) = (\langle x, x \rangle - R^2)^2$ on $\mathbb{R}^d$, which
vanishes together with its outward normal derivative on $\partial B(0, R)$. -/
@[expose] noncomputable def neumannBallRadialProfile (d : ℕ) (R : ℝ)
    (x : EuclidSpace d) : ℝ :=
  (⟪x, x⟫_ℝ - R ^ 2) ^ 2

@[simp]
theorem neumannBallRadialProfile_apply (d : ℕ) (R : ℝ) (x : EuclidSpace d) :
    neumannBallRadialProfile d R x = (⟪x, x⟫_ℝ - R ^ 2) ^ 2 :=
  rfl

theorem neumannBallRadialProfile_def (d : ℕ) (R : ℝ) :
    neumannBallRadialProfile d R = fun x : EuclidSpace d ↦ (⟪x, x⟫_ℝ - R ^ 2) ^ 2 :=
  rfl

/-- The radial profile $\phi(x) = (\langle x, x \rangle - R^2)^2$ is $C^2$ and satisfies the
homogeneous Neumann boundary condition on the Euclidean ball $B(0, R)$ ($d \ge 1$, $R > 0$). -/
theorem neumannBall_radial_compatible {d : ℕ} {R : ℝ} (hR : 0 < R) :
    IsBoundaryCompatible (.neumann (neumannBall d 0 hR)) (neumannBallRadialProfile d R) := by
  rw [isBoundaryCompatible_neumann]
  refine ⟨?_, ?_⟩
  · have hq : ContDiff ℝ 2 (fun x : EuclidSpace d ↦ ⟪x, x⟫_ℝ - R ^ 2) :=
      (contDiff_id.inner ℝ contDiff_id).sub contDiff_const
    exact hq.pow 2
  · intro x
    have hcl : x.1 ∈ Metric.closedBall (0 : EuclidSpace d) R :=
      Metric.closure_ball_subset_closedBall x.2.1
    have hnot : x.1 ∉ interior (Metric.ball (0 : EuclidSpace d) R) := x.2.2
    rw [Metric.isOpen_ball.interior_eq] at hnot
    rw [Metric.mem_closedBall] at hcl
    rw [Metric.mem_ball, not_lt] at hnot
    have hnorm : ‖x.1‖ = R := by
      simpa [dist_zero_right] using le_antisymm hcl hnot
    have hinner : ⟪x.1, x.1⟫_ℝ = R ^ 2 := by
      rw [real_inner_self_eq_norm_sq, hnorm]
    have hray_eq :
        (fun h : ℝ ↦ neumannBallRadialProfile d R
          (x.1 + h • (neumannBall d 0 hR).outerNormal x)) =
        fun h : ℝ ↦ (2 * R * h + h ^ 2) ^ 2 := by
      ext h
      change (⟪x.1 + h • (R⁻¹ • (x.1 - 0)),
          x.1 + h • (R⁻¹ • (x.1 - 0))⟫_ℝ - R ^ 2) ^ 2 =
        (2 * R * h + h ^ 2) ^ 2
      have hvec : x.1 + h • (R⁻¹ • (x.1 - 0)) = (1 + h * R⁻¹) • x.1 := by
        rw [sub_zero, smul_smul, add_smul, one_smul]
      rw [hvec, inner_smul_left, inner_smul_right, conj_trivial, hinner]
      have hRne : R ≠ 0 := hR.ne'
      field_simp [hRne]
      ring
    rw [hray_eq]
    have hquad : HasDerivAt (fun h : ℝ ↦ 2 * R * h + h ^ 2) (2 * R * 1 + 2 * (0 : ℝ)) 0 := by
      have hlin : HasDerivAt (fun h : ℝ ↦ 2 * R * h) (2 * R * 1) 0 :=
        (hasDerivAt_id (0 : ℝ)).const_mul (2 * R)
      have hsq : HasDerivAt (fun h : ℝ ↦ h ^ 2) ((2 : ℕ) * (0 : ℝ) ^ 1) 0 :=
        hasDerivAt_pow 2 (0 : ℝ)
      simpa using hlin.fun_add hsq
    have hpow : HasDerivAt ((fun t : ℝ ↦ t ^ 2) ∘ fun h : ℝ ↦ 2 * R * h + h ^ 2)
        ((2 : ℕ) * (2 * R * 0 + (0 : ℝ) ^ 2) ^ 1 * (2 * R * 1 + 2 * (0 : ℝ))) 0 :=
      (hasDerivAt_pow 2 (2 * R * 0 + (0 : ℝ) ^ 2)).comp (0 : ℝ) hquad
    exact (hpow.congr_deriv (by ring)).hasDerivWithinAt

/-- Concrete non-vacuity and nonhomogeneity on the homogeneous-Neumann ball $B(0, R)$
($d \ge 1$, $R > 0$): $\Delta\phi(0) = -4 d R^2 \ne 0$ and for every $\varepsilon > 0$ there
exists $\delta_0 > 0$ such that
$u_0(x) = \frac{1}{2} + \delta \phi(x) \in \mathcal{A}_\varepsilon^+$ whenever
$0 < |\delta| < \delta_0$. -/
theorem neumannBall_nonhomogeneous_admissible {d : ℕ} [NeZero d] {ε R : ℝ}
    (hε : 0 < ε) (hR : 0 < R) :
    laplacianE (neumannBallRadialProfile d R) 0 ≠ 0 ∧
    ∃ δ₀ > 0, ∀ δ : ℝ, 0 < |δ| → |δ| < δ₀ →
      AdmissiblePos ε (.neumann (neumannBall d 0 hR))
        (fun x : EuclidSpace d ↦ 1 / 2 + δ * neumannBallRadialProfile d R x) := by
  have hcompat_φ :
      IsBoundaryCompatible (.neumann (neumannBall d 0 hR)) (neumannBallRadialProfile d R) :=
    neumannBall_radial_compatible hR
  have hcd_φ : ContDiff ℝ 2 (neumannBallRadialProfile d R) := hcompat_φ.contDiff
  have hlap_zero : laplacianE (neumannBallRadialProfile d R) 0 = -4 * (d : ℝ) * R ^ 2 := by
    let e := EuclideanSpace.basisFun (Fin d) ℝ
    have hq_fd : ∀ y : EuclidSpace d,
        HasFDerivAt (fun z : EuclidSpace d ↦ ⟪z, z⟫_ℝ - R ^ 2) (2 • innerSL ℝ y) y := by
      intro y
      have hi := ((hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)).sub_const (R ^ 2)
      refine hi.congr_fderiv ?_
      ext v
      simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, id_eq, fderivInnerCLM_apply, nsmul_eq_mul, Nat.cast_ofNat]
      rw [real_inner_comm v y]
      ring
    have hφ_fd : ∀ y : EuclidSpace d,
        HasFDerivAt (neumannBallRadialProfile d R)
          ((4 * (⟪y, y⟫_ℝ - R ^ 2)) • innerSL ℝ y) y := by
      intro y
      have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2)
          ((2 : ℕ) * (⟪y, y⟫_ℝ - R ^ 2) ^ 1) (⟪y, y⟫_ℝ - R ^ 2) :=
        hasDerivAt_pow 2 (⟪y, y⟫_ℝ - R ^ 2)
      have hcomp := hpow.comp_hasFDerivAt y (hq_fd y)
      refine hcomp.congr_fderiv ?_
      rw [← Nat.cast_smul_eq_nsmul ℝ 2, ← mul_smul]
      congr 1
      push_cast
      ring
    have hfd_eq : fderiv ℝ (neumannBallRadialProfile d R) =
        fun y : EuclidSpace d ↦ (4 * (⟪y, y⟫_ℝ - R ^ 2)) • innerSL ℝ y := by
      ext y
      exact congrFun (congrArg DFunLike.coe (hφ_fd y).fderiv) _
    have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ (neumannBallRadialProfile d R)) 0 := by
      rw [hfd_eq]
      have hsc : Differentiable ℝ (fun y : EuclidSpace d ↦ 4 * (⟪y, y⟫_ℝ - R ^ 2)) :=
        (((differentiable_id.inner ℝ differentiable_id).sub_const (R ^ 2)).const_mul 4)
      exact (hsc.smul (innerSL ℝ).differentiable).differentiableAt
    have hsum := TauCeti.laplacian_eq_sum_fderiv_fderiv_apply e hdiff_fd
    rw [laplacianE_apply, hsum]
    have hdiag : ∀ i : Fin d,
        fderiv ℝ (fun y : EuclidSpace d ↦
          fderiv ℝ (neumannBallRadialProfile d R) y (e i)) 0 (e i) = -4 * R ^ 2 := by
      intro i
      have hfn : (fun y : EuclidSpace d ↦
          fderiv ℝ (neumannBallRadialProfile d R) y (e i)) =
          (fun y : EuclidSpace d ↦ 4 * (⟪y, y⟫_ℝ - R ^ 2)) *
            (fun y : EuclidSpace d ↦ ⟪y, e i⟫_ℝ) := by
        ext y
        rw [hfd_eq]
        simp [smul_eq_mul]
      have hf1 : HasFDerivAt (fun y : EuclidSpace d ↦ 4 * (⟪y, y⟫_ℝ - R ^ 2))
          ((4 : ℝ) • (2 • innerSL ℝ (0 : EuclidSpace d))) 0 :=
        (hq_fd 0).const_mul 4
      have hf2 : HasFDerivAt (fun y : EuclidSpace d ↦ ⟪y, e i⟫_ℝ) (innerSL ℝ (e i)) 0 := by
        have hlin : HasFDerivAt (innerSL ℝ (e i)) (innerSL ℝ (e i)) 0 :=
          (innerSL ℝ (e i)).hasFDerivAt
        convert hlin using 1
        ext y
        exact real_inner_comm (e i) y
      have hmul := hf1.mul hf2
      rw [hfn, hmul.fderiv]
      simp only [add_apply, smul_apply,
        innerSL_apply_apply, inner_zero_left, smul_eq_mul, zero_sub, zero_mul, add_zero]
      have horth : ⟪e i, e i⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow]
      rw [horth]
      ring
    simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hlap_ne : laplacianE (neumannBallRadialProfile d R) 0 ≠ 0 := by
    rw [hlap_zero]
    nlinarith [sq_pos_of_pos hR]
  refine ⟨hlap_ne, ?_⟩
  let B : DomainSetting d := .neumann (neumannBall d 0 hR)
  have hK : IsCompact B.closedDomain := isCompact_closedDomain B
  have hne : B.closedDomain.Nonempty := nonempty_closedDomain B
  obtain ⟨M_φ, hMφ⟩ := hK.exists_bound_of_continuousOn hcd_φ.continuous.continuousOn
  have hMφ_nn : 0 ≤ M_φ := (abs_nonneg _).trans (hMφ _ hne.some_mem)
  obtain ⟨M_L, hML⟩ := hK.exists_bound_of_continuousOn hcd_φ.continuous_laplacian.continuousOn
  have hML_nn : 0 ≤ M_L := (abs_nonneg _).trans (hML _ hne.some_mem)
  let B_φ : ℝ := M_φ + 1
  let B_L : ℝ := M_L + 1
  have hBφ : 0 < B_φ := by positivity
  have hBL : 0 < B_L := by positivity
  let δ₀ : ℝ := min (1 / (4 * B_φ)) (7 / (64 * (ε ^ 2 * B_L + 1)))
  have hδ₀ : 0 < δ₀ := lt_min (by positivity) (by positivity)
  refine ⟨δ₀, hδ₀, fun δ _ hδ_lt ↦ ?_⟩
  have hδ_le1 : |δ| ≤ 1 / (4 * B_φ) := hδ_lt.le.trans (min_le_left _ _)
  have hδ_le2 : |δ| ≤ 7 / (64 * (ε ^ 2 * B_L + 1)) := hδ_lt.le.trans (min_le_right _ _)
  have hδBφ : |δ| * B_φ ≤ 1 / 4 := by
    have hmul := mul_le_mul_of_nonneg_right hδ_le1 hBφ.le
    have hcancel : 1 / (4 * B_φ) * B_φ = 1 / 4 := by
      field_simp [hBφ.ne']
    linarith
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hε2BL : ε ^ 2 * (|δ| * B_L) ≤ 7 / 64 := by
    have hden : 0 < 64 * (ε ^ 2 * B_L + 1) := by positivity
    have h1 : |δ| * (64 * (ε ^ 2 * B_L + 1)) ≤ 7 := (le_div_iff₀ hden).mp hδ_le2
    nlinarith [abs_nonneg δ]
  have hu₀_eq :
      (fun x : EuclidSpace d ↦ 1 / 2 + δ * neumannBallRadialProfile d R x) =
        (fun _ ↦ 1 / 2) + δ • neumannBallRadialProfile d R := by
    ext x
    simp [smul_eq_mul]
  have hcompat_u₀ :
      IsBoundaryCompatible B
        (fun x : EuclidSpace d ↦ 1 / 2 + δ * neumannBallRadialProfile d R x) := by
    rw [hu₀_eq]
    exact isBoundaryCompatible_add (isBoundaryCompatible_const B (1 / 2))
      (isBoundaryCompatible_smul δ hcompat_φ)
  refine checkable_sufficient_condition hε hcompat_u₀ (m := 1 / 4) (M := 3 / 4) (L := |δ| * B_L)
    (by norm_num) (by norm_num) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    (by linarith [show (1 / 4 : ℝ) * (1 - (3 / 4) ^ 2) = 7 / 64 by norm_num])
  · have hφx : |neumannBallRadialProfile d R x| ≤ B_φ := (hMφ x hx).trans (by dsimp [B_φ]; linarith)
    have hprod : |δ * neumannBallRadialProfile d R x| ≤ 1 / 4 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hφx (abs_nonneg δ)).trans hδBφ
    have habs := abs_le.mp hprod
    exact ⟨by linarith, by linarith⟩
  · have hlap_sum :
        laplacianE ((fun _ : EuclidSpace d ↦ (1 / 2 : ℝ)) + δ • neumannBallRadialProfile d R) x =
          laplacianE (fun _ : EuclidSpace d ↦ (1 / 2 : ℝ)) x +
            laplacianE (δ • neumannBallRadialProfile d R) x :=
      laplacianE_add contDiff_const.contDiffAt (hcd_φ.const_smul δ).contDiffAt
    have hLx : |laplacianE (neumannBallRadialProfile d R) x| ≤ B_L :=
      (hML x hx).trans (by dsimp [B_L]; linarith)
    rw [hu₀_eq, hlap_sum, laplacianE_const, zero_add, laplacianE_smul δ hcd_φ.contDiffAt, abs_mul]
    exact mul_le_mul_of_nonneg_left hLx (abs_nonneg δ)

end

end Papers.arxiv_2609_19023
