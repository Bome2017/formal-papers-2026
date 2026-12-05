module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jörg Schröder, Maximilian Vorwerk,
   "Canonical structure of the LLG equation for exponential updates in micromagnetism",
   arXiv:2601.16122v1, https://arxiv.org/abs/2601.16122. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16122.DiscretePrecessionSchemes
public import Papers.arxiv_2601_16122.MagneticEnthalpy

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Comparative Numerical Studies: Renormalized Backward Euler, Implicit Midpoint, and Synthesis

This module formalizes the remaining analytical and discrete dynamical results of Section 5
("Comparative numerical studies") and Section 6 ("Conclusion") of `arXiv:2601.16122v1`, in Lean 4
with standard axioms:

1. Zeeman enthalpy dissipation along any differentiable trajectory of the canonical skew-symmetric
   Landau-Lifshitz-Gilbert (LLG) equation under a constant effective field $\bm{H}$
   (`hasDerivAt_zeemanEnthalpy_of_canonicalLLG`, `antitone_zeemanEnthalpy_of_canonicalLLG`);
2. renormalized backward Euler `undampedRenormBEIter`, which restores unit length while remaining
   positively collinear with `undampedBEIter`—so $\varphi = \arctan(m_2 / m_1)$ (`polarAngleAtan`)
   is invariant under vector length—suffering the identical phase lag and violating the backward
   Euler residual by $\sqrt{1 + \theta^2} - 1 > 0$ at every step;
3. the Cayley-form implicit midpoint rule `undampedMidpointIter`, which preserves unit norm with
   per-step angle $2 \arctan(\theta / 2) \in (\arctan \theta, \theta)$, yet still lags strictly
   behind $2\pi$ at every finite step count $k \ge 1$ while converging to $\bm{a}_1$ as
   $k \to \infty$; and
4. the headline comparative synthesis `galfenol_comparative_synthesis` instantiated directly on
   Fe$_{81.3}$Ga$_{18.7}$ (`galfenolParams`) under $H^{\mathrm{ext}} = 10^6\,\mathrm{A/m}$ across
   $\alpha \in \{0.01, 0.1, 1.0\}$ and $k \in \{100, 20, 10, 6, 4, 3, 2\}$.

## Main declarations

* `Papers.arxiv_2601_16122.hasDerivAt_zeemanEnthalpy_of_canonicalLLG`,
  `Papers.arxiv_2601_16122.antitone_zeemanEnthalpy_of_canonicalLLG`:
  Zeeman enthalpy dissipation rate and monotonic decay along canonical LLG trajectories.
* `Papers.arxiv_2601_16122.undampedRenormBEIter`, `Papers.arxiv_2601_16122.polarAngleAtan`,
  `Papers.arxiv_2601_16122.tan_polarAngleAtan`,
  `Papers.arxiv_2601_16122.polarAngleAtan_undampedBEIter`,
  `Papers.arxiv_2601_16122.undampedRenormBEIter_period_ne_anisoAxis_zero`,
  `Papers.arxiv_2601_16122.tendsto_undampedRenormBEIter_period_atTop`,
  `Papers.arxiv_2601_16122.norm_backwardEulerResidual_undampedRenormBEIter`,
  `Papers.arxiv_2601_16122.norm_backwardEulerResidual_undampedRenormBEIter_pos`:
  renormalized backward Euler trajectory, polar-angle collinearity invariance, phase lag,
  small-step convergence, and nonzero residual mismatch.
* `Papers.arxiv_2601_16122.undampedMidpointIter`,
  `Papers.arxiv_2601_16122.midpointResidual_undampedMidpointIter_eq_zero_iff`,
  `Papers.arxiv_2601_16122.midpointResidual_undampedMidpointIter`,
  `Papers.arxiv_2601_16122.undampedMidpointIter_eq`,
  `Papers.arxiv_2601_16122.norm_undampedMidpointIter`,
  `Papers.arxiv_2601_16122.midpoint_accumulated_angle_bounds`,
  `Papers.arxiv_2601_16122.undampedMidpointIter_period_ne_anisoAxis_zero`,
  `Papers.arxiv_2601_16122.tendsto_undampedMidpointIter_period_atTop`:
  Cayley implicit midpoint trajectory, norm preservation, phase-lag hierarchy, and small-step
  convergence.
* `Papers.arxiv_2601_16122.galfenol_comparative_synthesis`:
  joint Fe$_{81.3}$Ga$_{18.7}$ benchmark synthesis across continuous switching and discrete schemes.

## Source correspondence

* `sec_examples.tex` (lines 137–141, 223–338, 410–511):
  - Zeeman enthalpy dissipation along canonical LLG trajectories:
    `hasDerivAt_zeemanEnthalpy_of_canonicalLLG`, `antitone_zeemanEnthalpy_of_canonicalLLG`.
  - Renormalized backward Euler residual mismatch, collinearity, and polar-angle invariance
    , ,
     (lines 223–255, 336–338, 410–511):
    `undampedRenormBEIter`, `undampedRenormBEIter_eq`, `norm_undampedRenormBEIter`,
    `undampedBEIter_eq_norm_smul_renorm`, `polarAngleAtan`, `tan_polarAngleAtan`,
    `polarAngleAtan_smul`, `polarAngleAtan_undampedBEIter`,
    `undampedRenormBEIter_period_ne_anisoAxis_zero`,
    `tendsto_undampedRenormBEIter_period_atTop`,
    `norm_backwardEulerResidual_undampedRenormBEIter`,
    `norm_backwardEulerResidual_undampedRenormBEIter_pos`.
  - Implicit midpoint rule norm preservation and phase lag
    (lines 295–327): `undampedMidpointIter`, `midpointResidual_undampedMidpointIter_eq_zero_iff`,
    `midpointResidual_undampedMidpointIter`, `undampedMidpointIter_eq`,
    `norm_undampedMidpointIter`, `midpoint_accumulated_angle_bounds`,
    `undampedMidpointIter_period_ne_anisoAxis_zero`,
    `tendsto_undampedMidpointIter_period_atTop`.
* `sec_conclusion.tex` (lines 6–12):
  - Comparative synthesis across schemes on Fe$_{81.3}$Ga$_{18.7}$:
    `galfenol_comparative_synthesis`.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2601_16122

/-! ### Continuous Zeeman Enthalpy Dissipation -/

/-- Instantaneous Zeeman enthalpy dissipation rate along any differentiable trajectory of the
canonical LLG equation under a constant effective field $\bm{H}$:
$\frac{d}{dt}\mathcal{H}^{\mathrm{Z}}(\bm{m}(t), \bm{H})
= -\mu_0 M_s \alpha \beta \, \|\bm{m}(t) \times \bm{H}\|^2$. -/
theorem hasDerivAt_zeemanEnthalpy_of_canonicalLLG {μ₀ Ms γ α t : ℝ}
    {H : EuclideanSpace ℝ (Fin 3)} {m : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hd : HasDerivAt m ((canonicalLLGMatrix γ α H (m t)).toEuclideanLin (m t)) t) :
    HasDerivAt (fun s ↦ zeemanEnthalpy μ₀ Ms (m s) H)
      (-(μ₀ * Ms * α * llgBeta γ α * ‖crossVec (m t) H‖ ^ 2)) t := by
  have hfn : (fun s ↦ zeemanEnthalpy μ₀ Ms (m s) H) = fun s ↦ (-μ₀ * Ms) * ⟪m s, H⟫_ℝ :=
    funext fun s ↦ zeemanEnthalpy_def μ₀ Ms (m s) H
  rw [hfn]
  exact ((hasDerivAt_inner_field_of_canonicalLLG hd).const_mul (-μ₀ * Ms)).congr_deriv (by ring)

/-- Monotonic Zeeman enthalpy dissipation: for $\mu_0, M_s, \gamma, \alpha \ge 0$, the Zeeman
enthalpy $t \mapsto \mathcal{H}^{\mathrm{Z}}(\bm{m}(t), \bm{H})$ is monotonically non-increasing
along any differentiable trajectory of the canonical LLG equation under constant field $\bm{H}$. -/
theorem antitone_zeemanEnthalpy_of_canonicalLLG {μ₀ Ms γ α : ℝ} (hμ₀ : 0 ≤ μ₀) (hMs : 0 ≤ Ms)
    (hγ : 0 ≤ γ) (hα : 0 ≤ α) {H : EuclideanSpace ℝ (Fin 3)}
    {m : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hd : ∀ t, HasDerivAt m ((canonicalLLGMatrix γ α H (m t)).toEuclideanLin (m t)) t) :
    Antitone (fun t ↦ zeemanEnthalpy μ₀ Ms (m t) H) := by
  intro t₁ t₂ ht
  dsimp only
  rw [zeemanEnthalpy_def, zeemanEnthalpy_def]
  have hinner := inner_field_le_of_canonicalLLG hγ hα hd ht
  have hcoeff : 0 ≤ μ₀ * Ms := mul_nonneg hμ₀ hMs
  nlinarith

/-! ### Undamped Stepsize Stability: Renormalized Backward Euler and Polar Angle -/

/-- Exact $n$-step discrete trajectory of the post-step renormalized backward Euler scheme starting
from $\bm{m}_0 = \bm{a}_1 = [1, 0, 0]^T$ under undamped ($\alpha = 0$) uniform field
$\bm{H} = H_3 \bm{a}_3$ with time increment $\Delta t$. -/
def undampedRenormBEIter (γ H₃ Δt : ℝ) : ℕ → EuclideanSpace ℝ (Fin 3)
  | 0 => anisoAxis 0
  | n + 1 => normalizeVec (undampedBEStep (γ * H₃ * Δt) (undampedRenormBEIter γ H₃ Δt n))

/-- Definitional unfolding of `undampedRenormBEIter` by step cases. -/
theorem undampedRenormBEIter_def (γ H₃ Δt : ℝ) (n : ℕ) :
    undampedRenormBEIter γ H₃ Δt n =
      match n with
      | 0 => anisoAxis 0
      | k + 1 => normalizeVec (undampedBEStep (γ * H₃ * Δt) (undampedRenormBEIter γ H₃ Δt k)) := by
  cases n <;> rfl

/-- Initial state `undampedRenormBEIter γ H₃ Δt 0 = anisoAxis 0`. -/
@[simp, grind =]
theorem undampedRenormBEIter_zero (γ H₃ Δt : ℝ) :
    undampedRenormBEIter γ H₃ Δt 0 = anisoAxis 0 := by rfl

/-- One-step recurrence of `undampedRenormBEIter`. -/
@[simp, grind =]
theorem undampedRenormBEIter_succ (γ H₃ Δt : ℝ) (n : ℕ) :
    undampedRenormBEIter γ H₃ Δt (n + 1) =
      normalizeVec (undampedBEStep (γ * H₃ * Δt) (undampedRenormBEIter γ H₃ Δt n)) := by rfl

/-- Closed-form formula for the $n$-step renormalized backward Euler trajectory:
$\bm{m}_n^{\mathrm{RBE}} = [\cos(n \arctan(\gamma H_3 \Delta t)),
\sin(n \arctan(\gamma H_3 \Delta t)), 0]^T$. -/
theorem undampedRenormBEIter_eq (γ H₃ Δt : ℝ) (n : ℕ) :
    undampedRenormBEIter γ H₃ Δt n =
      vec3 (Real.cos ((n : ℝ) * Real.arctan (γ * H₃ * Δt)))
        (Real.sin ((n : ℝ) * Real.arctan (γ * H₃ * Δt))) 0 := by
  set θ := γ * H₃ * Δt
  induction n with
  | zero => rw [undampedRenormBEIter_zero, anisoAxis_zero_eq_vec3]; simp
  | succ n ih =>
    rw [undampedRenormBEIter_succ, ih, undampedBEStep_planar, normalizeVec_def]
    set r := (Real.sqrt (1 + θ ^ 2))⁻¹
    set u := vec3 (Real.cos ((n : ℝ) * Real.arctan θ + Real.arctan θ))
      (Real.sin ((n : ℝ) * Real.arctan θ + Real.arctan θ)) 0
    have hr_pos : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr (one_add_sq_pos θ))
    have hnorm : ‖r • u‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le, norm_planar_unit, mul_one]
    rw [hnorm, inv_smul_smul₀ hr_pos.ne']
    have hadd : (n : ℝ) * Real.arctan θ + Real.arctan θ =
        ((n + 1 : ℕ) : ℝ) * Real.arctan θ := by rw [Nat.cast_add, Nat.cast_one, add_one_mul]
    simp only [u, hadd]

/-- Exact unit-length preservation of `undampedRenormBEIter` for all parameters and steps. -/
theorem norm_undampedRenormBEIter (γ H₃ Δt : ℝ) (n : ℕ) :
    ‖undampedRenormBEIter γ H₃ Δt n‖ = 1 := by
  rw [undampedRenormBEIter_eq]; exact norm_planar_unit _

/-- Positive collinearity of classical and renormalized backward Euler at every step $n$:
$\bm{m}_n^{\mathrm{BE}} = \|\bm{m}_n^{\mathrm{BE}}\| \, \bm{m}_n^{\mathrm{RBE}}$. -/
theorem undampedBEIter_eq_norm_smul_renorm (γ H₃ Δt : ℝ) (n : ℕ) :
    undampedBEIter γ H₃ Δt n =
      ‖undampedBEIter γ H₃ Δt n‖ • undampedRenormBEIter γ H₃ Δt n := by
  rw [norm_undampedBEIter, undampedBEIter_eq, undampedRenormBEIter_eq]

/-- Principal planar polar-angle observable $\varphi(\bm{m}) = \arctan(m_2 / m_1)$
(i.e. `Real.arctan (m 1 / m 0)` in $0$-indexed Cartesian coordinates). -/
def polarAngleAtan (m : EuclideanSpace ℝ (Fin 3)) : ℝ := Real.arctan (m 1 / m 0)

/-- Definitional unfolding of `polarAngleAtan`. -/
theorem polarAngleAtan_def (m : EuclideanSpace ℝ (Fin 3)) :
    polarAngleAtan m = Real.arctan (m 1 / m 0) := by rfl

/-- Evaluation of `polarAngleAtan`. -/
@[simp, grind =]
theorem polarAngleAtan_apply (m : EuclideanSpace ℝ (Fin 3)) :
    polarAngleAtan m = Real.arctan (m 1 / m 0) := by rfl

/-- Tangent recovery $\tan(\varphi(\bm{m})) = m_2 / m_1$ for any vector $\bm{m}$ with
$m_1 \ne 0$. -/
theorem tan_polarAngleAtan {m : EuclideanSpace ℝ (Fin 3)} (hm0 : m 0 ≠ 0) :
    Real.tan (polarAngleAtan m) = m 1 / m 0 := by
  rw [polarAngleAtan_def, Real.tan_arctan, eq_div_iff hm0, div_mul_cancel₀ _ hm0]

/-- Scale invariance of `polarAngleAtan` under any nonzero scalar multiple $c \ne 0$: the length of
the magnetization vector has no influence on the planar rotation angle $\arctan(m_2 / m_1)$. -/
theorem polarAngleAtan_smul {c : ℝ} (hc : c ≠ 0) (m : EuclideanSpace ℝ (Fin 3)) :
    polarAngleAtan (c • m) = polarAngleAtan m := by
  rw [polarAngleAtan_def, polarAngleAtan_def, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
    smul_eq_mul, mul_div_mul_left _ _ hc]

/-- Exact polar-angle coincidence between classical backward Euler and renormalized backward Euler
at every step $n \in \mathbb{N}$ and for all real parameters $\gamma, H_3, \Delta t \in \mathbb{R}$.
-/
theorem polarAngleAtan_undampedBEIter (γ H₃ Δt : ℝ) (n : ℕ) :
    polarAngleAtan (undampedBEIter γ H₃ Δt n) =
      polarAngleAtan (undampedRenormBEIter γ H₃ Δt n) := by
  rw [undampedBEIter_eq_norm_smul_renorm,
    polarAngleAtan_smul (norm_undampedBEIter_pos γ H₃ Δt n).ne']

/-- Mismatch of start and finish positions for renormalized backward Euler: for every positive step
count $k \ge 1$ ($\gamma > 0$, $H_3 > 0$), taking $k$ steps of $\Delta t_k = t_{\max} / k$ fails to
return to $\bm{a}_1 = [1, 0, 0]^T$. -/
theorem undampedRenormBEIter_period_ne_anisoAxis_zero {γ H₃ : ℝ} (hγ : 0 < γ) (hH : 0 < H₃)
    {k : ℕ} (hk : 1 ≤ k) :
    undampedRenormBEIter γ H₃ (precessionPeriod γ H₃ / k) k ≠ anisoAxis 0 := by
  rw [undampedRenormBEIter_eq, period_step_angle (mul_ne_zero hγ.ne' hH.ne') k]
  obtain ⟨h0, h2pi⟩ := backwardEuler_accumulated_angle_bounds hk
  exact vec3_cos_sin_ne_anisoAxis_zero h0 h2pi

/-- Small-stepsize convergence of renormalized backward Euler to $\bm{a}_1 = [1, 0, 0]^T$ as
$k \to \infty$. -/
theorem tendsto_undampedRenormBEIter_period_atTop (γ H₃ : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ undampedRenormBEIter γ H₃ (precessionPeriod γ H₃ / k) k)
      Filter.atTop (nhds (anisoAxis 0)) := by
  by_cases h0 : γ * H₃ = 0
  · have hconst : ∀ k : ℕ,
        undampedRenormBEIter γ H₃ (precessionPeriod γ H₃ / k) k = anisoAxis 0 := fun k ↦ by
      rw [undampedRenormBEIter_eq, h0, zero_mul, Real.arctan_zero, mul_zero, Real.cos_zero,
        Real.sin_zero, anisoAxis_zero_eq_vec3]
    simp_rw [hconst]; exact tendsto_const_nhds
  · refine (tendsto_planar_two_pi
      (tendsto_nat_mul_arctan_div (c := 2 * Real.pi) (by positivity))).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k _
    rw [undampedRenormBEIter_eq, period_step_angle h0 k]

/-- Exact backward Euler residual norm of the renormalized backward Euler iterate at every step:
$\|\bm{R}_{\mathrm{BE}}(\bm{m}_{n+1}^{\mathrm{RBE}}, \bm{m}_n^{\mathrm{RBE}})\|
= \sqrt{1 + (\gamma H_3 \Delta t)^2} - 1$. -/
theorem norm_backwardEulerResidual_undampedRenormBEIter (γ H₃ Δt : ℝ) (n : ℕ) :
    ‖backwardEulerResidual γ 0 Δt (H₃ • anisoAxis 2)
      (undampedRenormBEIter γ H₃ Δt (n + 1)) (undampedRenormBEIter γ H₃ Δt n)‖ =
      Real.sqrt (1 + (γ * H₃ * Δt) ^ 2) - 1 := by
  set θ := γ * H₃ * Δt
  set mCurr := undampedRenormBEIter γ H₃ Δt n
  set mTilde := undampedBEStep θ mCurr
  have hres : backwardEulerResidual γ 0 Δt (H₃ • anisoAxis 2) mTilde mCurr = 0 :=
    (backwardEulerResidual_undampedBEStep_eq_zero_iff γ H₃ Δt mTilde mCurr).mpr rfl
  rw [undampedRenormBEIter_succ, backwardEulerResidual_normalizeVec_zero_damping hres]
  have hmTilde_norm : ‖mTilde‖ = (Real.sqrt (1 + θ ^ 2))⁻¹ := by
    have hnonneg : 0 ≤ (Real.sqrt (1 + θ ^ 2))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    simp only [mTilde, mCurr, undampedRenormBEIter_eq, undampedBEStep_planar, norm_smul,
      Real.norm_of_nonneg hnonneg, norm_planar_unit, mul_one]
  have hsqrt_ge : 1 ≤ Real.sqrt (1 + θ ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg θ])
  rw [hmTilde_norm, inv_inv, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hsqrt_ge),
    norm_undampedRenormBEIter, mul_one]

/-- Strictly positive backward Euler residual mismatch at every step of `undampedRenormBEIter`
whenever $\gamma > 0$, $H_3 > 0$, and $\Delta t > 0$. -/
theorem norm_backwardEulerResidual_undampedRenormBEIter_pos {γ H₃ Δt : ℝ} (hγ : 0 < γ)
    (hH : 0 < H₃) (hΔt : 0 < Δt) (n : ℕ) :
    0 < ‖backwardEulerResidual γ 0 Δt (H₃ • anisoAxis 2)
      (undampedRenormBEIter γ H₃ Δt (n + 1)) (undampedRenormBEIter γ H₃ Δt n)‖ := by
  rw [norm_backwardEulerResidual_undampedRenormBEIter]
  have hθ : 0 < γ * H₃ * Δt := mul_pos (mul_pos hγ hH) hΔt
  have hgt : 1 < Real.sqrt (1 + (γ * H₃ * Δt) ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by linarith [sq_pos_of_pos hθ])
  linarith

/-! ### Undamped Stepsize Stability: Implicit Midpoint Rule Trajectory -/

/-- Exact $n$-step discrete trajectory of the Cayley-form implicit midpoint rule starting from
$\bm{m}_0 = \bm{a}_1 = [1, 0, 0]^T$ under undamped ($\alpha = 0$) uniform field
$\bm{H} = H_3 \bm{a}_3$ with time increment $\Delta t$. -/
def undampedMidpointIter (γ H₃ Δt : ℝ) : ℕ → EuclideanSpace ℝ (Fin 3)
  | 0 => anisoAxis 0
  | n + 1 =>
    (Matrix.orthCayley (-(1 / 2 : ℝ) • axialMatrix (vec3 0 0 (γ * H₃ * Δt)))).toEuclideanLin
      (undampedMidpointIter γ H₃ Δt n)

/-- Definitional unfolding of `undampedMidpointIter` by step cases. -/
theorem undampedMidpointIter_def (γ H₃ Δt : ℝ) (n : ℕ) : undampedMidpointIter γ H₃ Δt n =
    match n with
    | 0 => anisoAxis 0
    | k + 1 =>
      (Matrix.orthCayley (-(1 / 2 : ℝ) • axialMatrix (vec3 0 0 (γ * H₃ * Δt)))).toEuclideanLin
        (undampedMidpointIter γ H₃ Δt k) := by
  cases n <;> rfl

/-- Initial state `undampedMidpointIter γ H₃ Δt 0 = anisoAxis 0`. -/
@[simp, grind =] theorem undampedMidpointIter_zero (γ H₃ Δt : ℝ) :
    undampedMidpointIter γ H₃ Δt 0 = anisoAxis 0 := by rfl

/-- One-step recurrence of `undampedMidpointIter`. -/
@[simp, grind =] theorem undampedMidpointIter_succ (γ H₃ Δt : ℝ) (n : ℕ) :
    undampedMidpointIter γ H₃ Δt (n + 1) =
      (Matrix.orthCayley (-(1 / 2 : ℝ) • axialMatrix (vec3 0 0 (γ * H₃ * Δt)))).toEuclideanLin
        (undampedMidpointIter γ H₃ Δt n) := by rfl

/-- At every step $n$, `undampedMidpointIter γ H₃ Δt (n + 1)` is the unique solution $\bm{m}_{n+1}$
of the implicit midpoint residual equation
`midpointResidual γ 0 Δt (H₃ • anisoAxis 2) (H₃ • anisoAxis 2) mNext m_n = 0`. -/
theorem midpointResidual_undampedMidpointIter_eq_zero_iff (γ H₃ Δt : ℝ) (n : ℕ)
    (mNext : EuclideanSpace ℝ (Fin 3)) :
    midpointResidual γ 0 Δt (H₃ • anisoAxis 2) (H₃ • anisoAxis 2) mNext
      (undampedMidpointIter γ H₃ Δt n) = 0 ↔
      mNext = undampedMidpointIter γ H₃ Δt (n + 1) := by
  rw [midpointResidual_eq_zero_iff_orthCayley, midpointLLGMatrix_def, midpointAvg_self,
    discreteLLGMatrix_zero_damping_anisoAxis_two, undampedMidpointIter_succ]

/-- `undampedMidpointIter` satisfies `midpointResidual = 0` at every step $n \in \mathbb{N}$. -/
theorem midpointResidual_undampedMidpointIter (γ H₃ Δt : ℝ) (n : ℕ) :
    midpointResidual γ 0 Δt (H₃ • anisoAxis 2) (H₃ • anisoAxis 2)
      (undampedMidpointIter γ H₃ Δt (n + 1)) (undampedMidpointIter γ H₃ Δt n) = 0 :=
  (midpointResidual_undampedMidpointIter_eq_zero_iff γ H₃ Δt n _).mpr rfl

private lemma orthCayley_half_axial_planar (θ φ : ℝ) :
    (Matrix.orthCayley (-(1 / 2 : ℝ) • axialMatrix (vec3 0 0 θ))).toEuclideanLin
      (vec3 (Real.cos φ) (Real.sin φ) 0) =
      vec3 (Real.cos (φ + 2 * Real.arctan (θ / 2)))
        (Real.sin (φ + 2 * Real.arctan (θ / 2))) 0 := by
  let τ := θ / 2
  let w := vec3 0 0 τ
  let v := vec3 (Real.cos φ) (Real.sin φ) 0
  have hA : -(1 / 2 : ℝ) • axialMatrix (vec3 0 0 θ) = -axialMatrix w := by
    rw [neg_smul, ← axialMatrix_smul, smul_vec3]
    congr 2
    exact vec3_eq_iff.mpr ⟨by ring, by ring, by ring⟩
  rw [hA, Matrix.orthCayley_eq_inv_mul, ← sub_eq_add_neg, sub_neg_eq_add,
    toEuclideanLin_mul_apply, ← undampedBEStep_def]
  have hcross : crossVec w v = vec3 (-τ * Real.sin φ) (τ * Real.cos φ) 0 :=
    ext_fin_three (by simp [w, v]) (by simp [w, v]) (by simp [w, v])
  have hsqrt_ne : Real.sqrt (1 + τ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (one_add_sq_pos τ)).ne'
  have hact : (1 + axialMatrix w).toEuclideanLin v =
      Real.sqrt (1 + τ ^ 2) •
        vec3 (Real.cos (φ + Real.arctan τ)) (Real.sin (φ + Real.arctan τ)) 0 := by
    rw [map_add, LinearMap.add_apply, toEuclideanLin_one_apply, toEuclideanLin_axialMatrix,
      hcross, vec3_add, add_zero, Real.cos_add, Real.sin_add, Real.cos_arctan, Real.sin_arctan,
      smul_vec3, mul_zero, vec3_eq_iff]
    refine ⟨?_, ?_, rfl⟩
    · field_simp [hsqrt_ne]; ring
    · field_simp [hsqrt_ne]
  rw [hact, undampedBEStep_smul, undampedBEStep_planar, smul_smul,
    mul_inv_cancel₀ hsqrt_ne, one_smul,
    show φ + Real.arctan τ + Real.arctan τ = φ + 2 * Real.arctan τ by ring]

/-- Closed-form formula for the $n$-step implicit midpoint trajectory:
$\bm{m}_n^{\mathrm{MPR}} = [\cos(n \cdot 2 \arctan(\theta / 2)),
\sin(n \cdot 2 \arctan(\theta / 2)), 0]^T$ where $\theta = \gamma H_3 \Delta t$. -/
theorem undampedMidpointIter_eq (γ H₃ Δt : ℝ) (n : ℕ) :
    undampedMidpointIter γ H₃ Δt n =
      vec3 (Real.cos ((n : ℝ) * (2 * Real.arctan (γ * H₃ * Δt / 2))))
        (Real.sin ((n : ℝ) * (2 * Real.arctan (γ * H₃ * Δt / 2)))) 0 := by
  set θ := γ * H₃ * Δt
  induction n with
  | zero => rw [undampedMidpointIter_zero, anisoAxis_zero_eq_vec3]; simp
  | succ n ih =>
    rw [undampedMidpointIter_succ, ih, orthCayley_half_axial_planar,
      show (n : ℝ) * (2 * Real.arctan (θ / 2)) + 2 * Real.arctan (θ / 2) =
        ((n + 1 : ℕ) : ℝ) * (2 * Real.arctan (θ / 2)) by
        rw [Nat.cast_add, Nat.cast_one, add_one_mul]]

/-- Unconditional unit-length conservation of `undampedMidpointIter` for all parameters and steps.
-/
theorem norm_undampedMidpointIter (γ H₃ Δt : ℝ) (n : ℕ) :
    ‖undampedMidpointIter γ H₃ Δt n‖ = 1 := by
  rw [undampedMidpointIter_eq]; exact norm_planar_unit _

/-- Phase-lag hierarchy over one nominal period ($k \ge 1$): the implicit midpoint accumulated
angle $k \cdot 2 \arctan(\pi / k)$ strictly exceeds the backward Euler angle
$k \arctan(2\pi / k)$ while remaining strictly below the exact exponential angle $2\pi$. -/
theorem midpoint_accumulated_angle_bounds {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * Real.arctan (2 * Real.pi / k) < (k : ℝ) * (2 * Real.arctan (Real.pi / k)) ∧
      (k : ℝ) * (2 * Real.arctan (Real.pi / k)) < 2 * Real.pi := by
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hθ_pos : 0 < 2 * Real.pi / (k : ℝ) := div_pos (mul_pos two_pos Real.pi_pos) hk_pos
  refine ⟨mul_lt_mul_of_pos_left ?_ hk_pos, ?_⟩
  · rw [show Real.pi / (k : ℝ) = (2 * Real.pi / k) / 2 by ring]
    exact arctan_lt_two_mul_arctan_half_of_pos hθ_pos
  · calc
      (k : ℝ) * (2 * Real.arctan (Real.pi / k)) < (k : ℝ) * (2 * (Real.pi / k)) :=
        mul_lt_mul_of_pos_left
          (mul_lt_mul_of_pos_left (arctan_lt_self_of_pos (div_pos Real.pi_pos hk_pos)) two_pos)
          hk_pos
      _ = 2 * Real.pi := by field_simp [hk_pos.ne']

/-- The implicit midpoint rule never returns to its initial position $\bm{a}_1 = [1, 0, 0]^T$ after
$k$ steps of $\Delta t_k = t_{\max} / k$ for any finite $k \ge 1$ ($\gamma > 0$, $H_3 > 0$). -/
theorem undampedMidpointIter_period_ne_anisoAxis_zero {γ H₃ : ℝ} (hγ : 0 < γ) (hH : 0 < H₃)
    {k : ℕ} (hk : 1 ≤ k) :
    undampedMidpointIter γ H₃ (precessionPeriod γ H₃ / k) k ≠ anisoAxis 0 := by
  have hθ_half : γ * H₃ * (precessionPeriod γ H₃ / k) / 2 = Real.pi / k := by
    rw [period_step_angle (mul_ne_zero hγ.ne' hH.ne') k]; ring
  rw [undampedMidpointIter_eq, hθ_half]
  obtain ⟨hbe_pos, _⟩ := backwardEuler_accumulated_angle_bounds hk
  obtain ⟨hgt_be, hlt_2pi⟩ := midpoint_accumulated_angle_bounds hk
  exact vec3_cos_sin_ne_anisoAxis_zero (hbe_pos.trans hgt_be) hlt_2pi

/-- Small-stepsize convergence of the implicit midpoint rule to $\bm{a}_1 = [1, 0, 0]^T$ as
$k \to \infty$. -/
theorem tendsto_undampedMidpointIter_period_atTop (γ H₃ : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ undampedMidpointIter γ H₃ (precessionPeriod γ H₃ / k) k)
      Filter.atTop (nhds (anisoAxis 0)) := by
  by_cases h0 : γ * H₃ = 0
  · have hconst : ∀ k : ℕ,
        undampedMidpointIter γ H₃ (precessionPeriod γ H₃ / k) k = anisoAxis 0 := fun k ↦ by
      rw [undampedMidpointIter_eq, h0, zero_mul, zero_div, Real.arctan_zero, mul_zero, mul_zero,
        Real.cos_zero, Real.sin_zero, anisoAxis_zero_eq_vec3]
    simp_rw [hconst]; exact tendsto_const_nhds
  · have hang : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) * (2 * Real.arctan (Real.pi / k)))
        Filter.atTop (nhds (2 * Real.pi)) := by
      have h1 : Filter.Tendsto (fun k : ℕ ↦ 2 * ((k : ℝ) * Real.arctan (Real.pi / k)))
          Filter.atTop (nhds (2 * Real.pi)) :=
        (tendsto_nat_mul_arctan_div Real.pi_pos.le).const_mul 2
      exact h1.congr fun k ↦ by ring
    refine (tendsto_planar_two_pi hang).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k _
    rw [undampedMidpointIter_eq, period_step_angle h0 k]
    have hhalf : 2 * Real.pi / (k : ℝ) / 2 = Real.pi / k := by ring
    rw [hhalf]

/-! ### Headline Comparative Synthesis on Fe$_{81.3}$Ga$_{18.7}$ Benchmark -/

/-- Headline comparative synthesis instantiated directly on the soft-magnetic Galfenol
Fe$_{81.3}$Ga$_{18.7}$ material parameter set (`galfenolParams`) under applied external field
$\bm{H}^{\mathrm{ext}} = 10^6 \bm{a}_3$ ($\mathrm{A/m}$):
1. For every studied positive damping parameter $\alpha \in \{0.01, 0.1, 1.0\}$, the exact
   analytical precessional-switching trajectory starts at $\bm{a}_1$, remains strictly on $S^2$,
   satisfies `IsSemiImplicitLLG` everywhere, strictly increases in $m_3(t)$, and converges as
   $t \to +\infty$ to $\bm{a}_3$ where Brown's equilibrium equation holds.
2. For every studied discretization step count $k \in \{100, 20, 10, 6, 4, 3, 2\}$ with
   $\Delta t_k = t_{\max} / k$ in the undamped regime ($\alpha = 0$):
   - the exponential integrator preserves $\|\bm{m}_n\| = 1$ at all steps $n$, returns identically
     to $\bm{a}_1$ at step $k$, and has zero deviation from the $k = 1000$ reference solution;
   - classical backward Euler strictly loses unit length ($\|\bm{m}_k^{\mathrm{BE}}\| < 1$) while
     sharing the exact planar polar angle $\arctan(m_2 / m_1)$ of renormalized backward Euler;
   - classical backward Euler, renormalized backward Euler, and the implicit midpoint rule all fail
     to return to $\bm{a}_1$ after $k$ steps ($\bm{m}_k \ne \bm{a}_1$), and renormalized backward
     Euler violates the backward Euler residual at every step. -/
theorem galfenol_comparative_synthesis :
    let γ := galfenolParams.gyromagneticRatio
    let H₃ : ℝ := 1e6
    let tmax := precessionPeriod γ H₃
    0 < tmax ∧
    (∀ α ∈ ({(0.01 : ℝ), 0.1, 1.0} : Finset ℝ),
      dampedPrecessionSol γ α H₃ 0 = anisoAxis 0 ∧
      (∀ t, ‖dampedPrecessionSol γ α H₃ t‖ = 1) ∧
      (∀ t, IsSemiImplicitLLG γ α (dampedPrecessionSol γ α H₃ t) (H₃ • anisoAxis 2)
        (deriv (dampedPrecessionSol γ α H₃) t)) ∧
      StrictMono (fun t : ℝ ↦ dampedPrecessionSol γ α H₃ t 2) ∧
      Filter.Tendsto (dampedPrecessionSol γ α H₃) Filter.atTop (nhds (anisoAxis 2)) ∧
      Filter.Tendsto (fun t ↦ crossVec (dampedPrecessionSol γ α H₃ t) (H₃ • anisoAxis 2))
        Filter.atTop (nhds 0)) ∧
    (∀ k ∈ ({100, 20, 10, 6, 4, 3, 2} : Finset ℕ),
      let Δt := tmax / k
      (∀ n, ‖undampedExpIter γ H₃ Δt n‖ = 1) ∧
      undampedExpIter γ H₃ Δt k = anisoAxis 0 ∧
      undampedExpIter γ H₃ Δt k = undampedExpIter γ H₃ (tmax / 1000) 1000 ∧
      ‖undampedBEIter γ H₃ Δt k‖ < 1 ∧
      (∀ n, polarAngleAtan (undampedBEIter γ H₃ Δt n) =
        polarAngleAtan (undampedRenormBEIter γ H₃ Δt n)) ∧
      (∀ n, 0 < ‖backwardEulerResidual γ 0 Δt (H₃ • anisoAxis 2)
        (undampedRenormBEIter γ H₃ Δt (n + 1)) (undampedRenormBEIter γ H₃ Δt n)‖) ∧
      undampedBEIter γ H₃ Δt k ≠ anisoAxis 0 ∧
      undampedRenormBEIter γ H₃ Δt k ≠ anisoAxis 0 ∧
      undampedMidpointIter γ H₃ Δt k ≠ anisoAxis 0) := by
  intro γ H₃ tmax
  have hγ : 0 < γ := galfenolParams_gyromagneticRatio_pos
  have hH : 0 < H₃ := by norm_num [H₃]
  refine ⟨precessionPeriod_pos hγ hH, ?_, ?_⟩
  · intro α hα_mem
    have hα : 0 < α := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hα_mem
      rcases hα_mem with rfl | rfl | rfl <;> norm_num
    exact ⟨dampedPrecessionSol_zero γ α H₃, norm_dampedPrecessionSol γ α H₃,
      isSemiImplicitLLG_dampedPrecessionSol γ α H₃, strictMono_dampedPrecessionSol_two hγ hα hH,
      tendsto_dampedPrecessionSol_atTop hγ hα hH,
      tendsto_crossVec_dampedPrecessionSol_atTop hγ hα hH⟩
  · intro k hk_mem
    have hk : 1 ≤ k := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk_mem
      rcases hk_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hΔt : 0 < tmax / k := div_pos (precessionPeriod_pos hγ hH) (Nat.cast_pos.mpr hk)
    exact ⟨norm_undampedExpIter γ H₃ (tmax / k),
      undampedExpIter_period_return hγ.ne' hH.ne' hk,
      undampedExpIter_eq_reference_1000 hγ.ne' hH.ne' hk,
      norm_undampedBEIter_lt_one hγ hH hΔt hk,
      polarAngleAtan_undampedBEIter γ H₃ (tmax / k),
      norm_backwardEulerResidual_undampedRenormBEIter_pos hγ hH hΔt,
      undampedBEIter_period_ne_anisoAxis_zero hγ hH hk,
      undampedRenormBEIter_period_ne_anisoAxis_zero hγ hH hk,
      undampedMidpointIter_period_ne_anisoAxis_zero hγ hH hk⟩

end Papers.arxiv_2601_16122
