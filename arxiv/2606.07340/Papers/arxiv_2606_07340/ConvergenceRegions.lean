module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ailun Jian, Xun Li, Weigang Sun, Gaohang
   Yu, "Explicit Convergence Regions of PID-Damped Accelerated Gradient Methods in Nonconvex
   Optimization", arXiv:2606.07340 (v1), https://arxiv.org/abs/2606.07340. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07340.TransferFDI

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Explicit Three-Dimensional Convergence Regions and Quadratic Valley Benchmark

Formalization of Section 4.2 ("Three-Dimensional Convergence Boundaries",
`\label{thm:analytical_convergence_region}`), Appendix A.8, and the ill-conditioned quadratic
valley benchmark of Section 5.2 (`\eqref{eq:test_func}`) from `arXiv:2606.07340v1`:

1. **Analytical Three-Dimensional Convergence Boundaries (Theorem 3,
   `\label{thm:analytical_convergence_region}`, `\eqref{eq:region_u}`, `\eqref{eq:region_d}`)**:
   `upperStepBound`, `discDelta`, `inOmegaU`, `inOmegaD`, `inOmega`, `fdiPoly_neg_of_inOmegaU`,
   `fdiPoly_neg_of_inOmegaD`, the Heavy Ball $\gamma = 0$ boundary convergence theorem
   `hb_boundary_linear_convergence`, and `theorem3_analytical_convergence_region`.
2. **Section 5.2 Ill-Conditioned Quadratic Valley Witness (`\eqref{eq:test_func}`)**:
   `testQuadraticValley`, `testQuadraticValley_satisfiesGlobalRC`, and
   `testQuadraticValley_phase_transition_witnesses`.

## Main declarations

- `upperStepBound`, `discDelta`, `inOmegaU`, `inOmegaD`, `inOmega`, `fdiPoly_neg_of_inOmegaU`,
  `fdiPoly_neg_of_inOmegaD`, `hb_boundary_linear_convergence`,
  `theorem3_analytical_convergence_region`.
- `testQuadraticValley`, `testQuadraticValley_satisfiesGlobalRC`,
  `testQuadraticValley_phase_transition_witnesses`.

## Source correspondence

Anchored to `autosam.tex` (`arXiv:2606.07340v1`):
- `\label{thm:analytical_convergence_region}`, `\eqref{eq:region_u}`, `\eqref{eq:region_d}`:
  `upperStepBound`, `discDelta`, `inOmegaU`, `inOmegaD`, `inOmega`, `fdiPoly_neg_of_inOmegaU`,
  `fdiPoly_neg_of_inOmegaD`, `hb_boundary_linear_convergence`,
  `theorem3_analytical_convergence_region`.
- `\eqref{eq:test_func}` (Section 5.2): `testQuadraticValley`,
  `testQuadraticValley_satisfiesGlobalRC`, `testQuadraticValley_phase_transition_witnesses`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2606_07340

private lemma pidTraj_pidParams_succ_eq {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (α β γ : ℝ) (x0 xm1 : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    let st := pidTraj f (pidParams α β γ) x0 xm1 n
    pidTraj f (pidParams α β γ) x0 xm1 (n + 1) =
      ((1 + β) • st.1 - β • st.2.1 - (α + γ) • gradient f st.1 + γ • st.2.2,
        st.1, gradient f st.1) := by
  change (let st := pidTraj f (pidParams α β γ) x0 xm1 n
    ((1 + β) • st.1 - β • st.2.1 -
      (α + γ) • gradient f ((1 + (0 : ℝ)) • st.1 - (0 : ℝ) • st.2.1) + γ • st.2.2,
      st.1, gradient f ((1 + (0 : ℝ)) • st.1 - (0 : ℝ) • st.2.1))) = _
  have hq (a b : EuclideanSpace ℝ (Fin d)) : (1 + (0 : ℝ)) • a - (0 : ℝ) • b = a := by module
  simp only [hq]

section AnalyticalRegions

/-- Explicit step-size upper bound
$U(\beta, \gamma) = \frac{2(1 + \beta)(1 - \sqrt{1 - \mu\lambda})}{\lambda} - 2\gamma$
(`\eqref{eq:region_u}`, `\eqref{eq:region_d}`). -/
noncomputable def upperStepBound (μ lam β γ : ℝ) : ℝ :=
  2 * (1 + β) * (1 - Real.sqrt (1 - μ * lam)) / lam - 2 * γ

/-- Definitional unfolding of `upperStepBound`. -/
theorem upperStepBound_def (μ lam β γ : ℝ) :
    upperStepBound μ lam β γ =
      2 * (1 + β) * (1 - Real.sqrt (1 - μ * lam)) / lam - 2 * γ := rfl

/-- Quadratic discriminant $\Delta(\alpha) = \Gamma_1^2 - 4\Gamma_2\Gamma_0$ governing the
under-damped stability boundary (`\eqref{eq:region_d}`). -/
def discDelta (μ lam α β γ : ℝ) : ℝ :=
  (gamma1 μ lam α β γ) ^ 2 - 4 * gamma2 μ β γ * gamma0 μ lam α β γ

/-- Definitional unfolding of `discDelta`. -/
theorem discDelta_def (μ lam α β γ : ℝ) :
    discDelta μ lam α β γ =
      (gamma1 μ lam α β γ) ^ 2 - 4 * gamma2 μ β γ * gamma0 μ lam α β γ := rfl

/-- Over-damped convergence region $\Omega_u$ (`\eqref{eq:region_u}`). -/
noncomputable def inOmegaU (μ lam α β γ : ℝ) : Prop :=
  -1 < β ∧ β < 1 ∧
    max 0 (μ * β) ≤ γ ∧ γ < μ * (1 + β) / (1 + Real.sqrt (1 - μ * lam)) ∧
    0 < α ∧ α < upperStepBound μ lam β γ

/-- Definitional unfolding of `inOmegaU`. -/
theorem inOmegaU_def (μ lam α β γ : ℝ) :
    inOmegaU μ lam α β γ =
      (-1 < β ∧ β < 1 ∧
        max 0 (μ * β) ≤ γ ∧ γ < μ * (1 + β) / (1 + Real.sqrt (1 - μ * lam)) ∧
        0 < α ∧ α < upperStepBound μ lam β γ) := rfl

/-- Under-damped convergence region $\Omega_d$ (`\eqref{eq:region_d}`). -/
noncomputable def inOmegaD (μ lam α β γ : ℝ) : Prop :=
  0 < β ∧ β < 1 ∧
    0 < γ ∧ γ < μ * β ∧
    0 < α ∧ α < upperStepBound μ lam β γ ∧
    discDelta μ lam α β γ < 0

/-- Definitional unfolding of `inOmegaD`. -/
theorem inOmegaD_def (μ lam α β γ : ℝ) :
    inOmegaD μ lam α β γ =
      (0 < β ∧ β < 1 ∧
        0 < γ ∧ γ < μ * β ∧
        0 < α ∧ α < upperStepBound μ lam β γ ∧
        discDelta μ lam α β γ < 0) := rfl

/-- Combined three-dimensional analytical convergence region $\Omega = \Omega_u \cup \Omega_d$
(`\label{thm:analytical_convergence_region}`). -/
noncomputable def inOmega (μ lam α β γ : ℝ) : Prop :=
  inOmegaU μ lam α β γ ∨ inOmegaD μ lam α β γ

/-- Definitional unfolding of `inOmega`. -/
theorem inOmega_def (μ lam α β γ : ℝ) :
    inOmega μ lam α β γ = (inOmegaU μ lam α β γ ∨ inOmegaD μ lam α β γ) := rfl

/-- Strict negativity of $P(x)$ on $[-1, 1]$ across the over-damped region $\Omega_u$
(`autosam.tex:804–820`). -/
theorem fdiPoly_neg_of_inOmegaU {μ lam α β γ : ℝ}
    (_hμ : 0 < μ) (hlam : 0 < lam) (hμlam : μ * lam ≤ 1)
    (hU : inOmegaU μ lam α β γ) :
    ∀ x : ℝ, -1 ≤ x → x ≤ 1 → fdiPoly μ lam α β γ x < 0 := by
  obtain ⟨hβ1, _, hγ_lo, _, hα_pos, hα_hi⟩ := hU
  have hγ_nn : 0 ≤ γ := le_trans (le_max_left 0 (μ * β)) hγ_lo
  have hμβ_le : μ * β ≤ γ := le_trans (le_max_right 0 (μ * β)) hγ_lo
  have hγ2_nn : 0 ≤ gamma2 μ β γ := by rw [gamma2_def]; linarith
  have hP1 : fdiPoly μ lam α β γ 1 < 0 := by
    have hid : fdiPoly μ lam α β γ 1 = -lam * α ^ 2 := by
      rw [fdiPoly_def, gamma2_def, gamma1_def, gamma0_def]; ring
    rw [hid]; nlinarith [sq_pos_of_pos hα_pos]
  have hPm1 : fdiPoly μ lam α β γ (-1) < 0 := by
    set s : ℝ := Real.sqrt (1 - μ * lam)
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = 1 - μ * lam := Real.sq_sqrt (sub_nonneg.mpr hμlam)
    set S : ℝ := α + 2 * γ
    set S1 : ℝ := 2 * (1 + β) * (1 - s) / lam
    set S2 : ℝ := 2 * (1 + β) * (1 + s) / lam
    have hS_lt : S < S1 := by rw [upperStepBound_def] at hα_hi; dsimp only [S, S1, s]; linarith
    have hS1_le : S1 ≤ S2 := by
      dsimp only [S1, S2]; rw [div_le_div_iff₀ hlam hlam]
      nlinarith [mul_pos (by linarith : 0 < 1 + β) hlam]
    have hfac : fdiPoly μ lam α β γ (-1) = -lam * ((S - S1) * (S - S2)) := by
      have hid1 :
          fdiPoly μ lam α β γ (-1) = -lam * S ^ 2 + 4 * (1 + β) * S - 4 * μ * (1 + β) ^ 2 := by
        rw [fdiPoly_def, gamma2_def, gamma1_def, gamma0_def]; dsimp only [S]; ring
      have hsum : S1 + S2 = 4 * (1 + β) / lam := by
        dsimp only [S1, S2]; field_simp [hlam.ne']; ring
      have hprod : S1 * S2 = 4 * μ * (1 + β) ^ 2 / lam := by
        dsimp only [S1, S2]; field_simp [hlam.ne']; linear_combination -4 * (1 + β) ^ 2 * hs_sq
      have hid2 :
          -lam * ((S - S1) * (S - S2)) = -lam * S ^ 2 + lam * (S1 + S2) * S - lam * (S1 * S2) :=
        by ring
      rw [hid1, hid2, hsum, hprod]; field_simp [hlam.ne']
    rw [hfac]
    have hprod_pos : 0 < (S - S1) * (S - S2) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    nlinarith
  intro x hx1 hx2
  have hconv : fdiPoly μ lam α β γ x =
      ((1 + x) / 2) * fdiPoly μ lam α β γ 1 + ((1 - x) / 2) * fdiPoly μ lam α β γ (-1) -
        gamma2 μ β γ * ((1 - x) * (1 + x)) := by
    simp only [fdiPoly_def]; ring
  rw [hconv]
  have h1x : 0 ≤ (1 + x) / 2 := by linarith
  have hmx : 0 ≤ (1 - x) / 2 := by linarith
  have hbox : 0 ≤ (1 - x) * (1 + x) := mul_nonneg (by linarith) (by linarith)
  have hmax_lt :
      ((1 + x) / 2) * fdiPoly μ lam α β γ 1 + ((1 - x) / 2) * fdiPoly μ lam α β γ (-1) < 0 := by
    rcases eq_or_lt_of_le h1x with h0 | hpos
    · have hw2 : (1 - x) / 2 = 1 := by linarith
      rw [← h0, hw2]; linarith
    · nlinarith
  nlinarith

/-- Strict negativity of $P(x)$ on $[-1, 1]$ across the under-damped region $\Omega_d$
(`autosam.tex:822–846`). -/
theorem fdiPoly_neg_of_inOmegaD {μ lam α β γ : ℝ} (hD : inOmegaD μ lam α β γ) :
    ∀ x : ℝ, -1 ≤ x → x ≤ 1 → fdiPoly μ lam α β γ x < 0 := by
  obtain ⟨_, _, _, hγ_hi, _, _, hdelta⟩ := hD
  have hγ2_neg : gamma2 μ β γ < 0 := by rw [gamma2_def]; linarith
  intro x _ _
  have hsq_id : 4 * gamma2 μ β γ * fdiPoly μ lam α β γ x =
      (2 * gamma2 μ β γ * x + gamma1 μ lam α β γ) ^ 2 - discDelta μ lam α β γ := by
    rw [fdiPoly_def, discDelta_def]; ring
  have hrhs_pos : 0 < 4 * gamma2 μ β γ * fdiPoly μ lam α β γ x := by
    rw [hsq_id]; nlinarith [sq_nonneg (2 * gamma2 μ β γ * x + gamma1 μ lam α β γ)]
  exact (mul_pos_iff.mp hrhs_pos).resolve_left
    (fun ⟨h1, _⟩ ↦ not_lt.mpr hγ2_neg.le (by linarith)) |>.2

private lemma exists_kypc_of_inOmega_pos_gamma {μ lam α β γ : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hμlam : μ * lam ≤ 1)
    (hγ : 0 < γ) (hΩ : inOmega μ lam α β γ) :
    ∃ δ : ℝ, SatisfiesRelaxedKYPC α β γ δ μ lam := by
  set s : ℝ := Real.sqrt (1 - μ * lam)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 - μ * lam := Real.sq_sqrt (sub_nonneg.mpr hμlam)
  have h1s_pos : 0 < 1 + s := by linarith
  have hμ_div : μ / (1 + s) ≤ (1 + s) / lam := by rw [div_le_div_iff₀ h1s_pos hlam]; nlinarith
  have hstep_bds : ∀ {b a g : ℝ}, -1 < b → b < 1 → g < μ * (1 + b) / (1 + s) →
      a < upperStepBound μ lam b g →
      g < (1 + b) * (1 + s) / lam ∧ a < 2 * (1 + b) * (1 + s) / lam - 2 * g := by
    intro b a g hb1 _ hg ha
    have h1 : μ * (1 + b) / (1 + s) ≤ (1 + b) * (1 + s) / lam := by
      have h1b : 0 < 1 + b := by linarith
      have := mul_le_mul_of_nonneg_left hμ_div h1b.le
      linarith [show μ * (1 + b) / (1 + s) = (1 + b) * (μ / (1 + s)) by ring,
        show (1 + b) * (1 + s) / lam = (1 + b) * ((1 + s) / lam) by ring]
    rw [upperStepBound_def] at ha
    have h2 : 2 * (1 + b) * (1 - s) / lam ≤ 2 * (1 + b) * (1 + s) / lam := by
      rw [div_le_div_iff₀ hlam hlam]; nlinarith [mul_pos (by linarith : 0 < 1 + b) hlam]
    dsimp only [s] at h2
    exact ⟨lt_of_lt_of_le hg h1, by linarith⟩
  rcases hΩ with ⟨hβ1, hβ2, _, hγ_hi, hα_pos, hα_hi⟩ | ⟨hβ1, hβ2, _, hγ_hi, hα_pos, hα_hi, _⟩
  · obtain ⟨hg, ha⟩ := hstep_bds hβ1 hβ2 hγ_hi hα_hi
    exact (theorem1_param_range hμ hlam hμlam hα_pos hγ hβ2).mpr ⟨hβ1, hg, ha⟩
  · have hs_le1 : s ≤ 1 := by nlinarith
    have h1 : μ * β < μ * (1 + β) / (1 + s) := by rw [lt_div_iff₀ h1s_pos]; nlinarith
    obtain ⟨hg, ha⟩ := hstep_bds (by linarith) hβ2 (lt_trans hγ_hi h1) hα_hi
    exact (theorem1_param_range hμ hlam hμlam hα_pos hγ hβ2).mpr ⟨by linarith, hg, ha⟩

private lemma gd_step_contraction_of_rc {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {μ lam a : ℝ}
    (hrc : SatisfiesGlobalRC f xStar μ lam) (hμlam : μ * lam ≤ 1)
    (ha_pos : 0 < a) (ha_hi : a < 2 * (1 - Real.sqrt (1 - μ * lam)) / lam) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      ∀ x : EuclideanSpace ℝ (Fin d),
        ‖(x - xStar) - a • gradient f x‖ ^ 2 ≤ q * ‖x - xStar‖ ^ 2 := by
  obtain ⟨hμ, hlam, _, hrc_ineq⟩ := hrc
  set s : ℝ := Real.sqrt (1 - μ * lam)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 - μ * lam := Real.sq_sqrt (sub_nonneg.mpr hμlam)
  set u : ℝ := 1 - a * lam / 2
  have hs_lt_u : s < u := by
    have : a * lam < 2 * (1 - s) := (lt_div_iff₀ hlam).mp ha_hi
    dsimp only [u]; linarith
  have hu_pos : 0 < u := lt_of_le_of_lt hs_nn hs_lt_u
  have hu_lt1 : u < 1 := by dsimp only [u]; nlinarith
  have hu_sq_gt : 1 - μ * lam < u ^ 2 := by rw [← hs_sq]; nlinarith
  set w : ℝ := 2 * a / u
  have hw_pos : 0 < w := div_pos (by linarith) hu_pos
  have hw_mu_pos : 0 < w * μ / 2 - a ^ 2 := by
    have hid : w * μ / 2 - a ^ 2 = a * (μ - a * u) / u := by
      dsimp only [w]; field_simp [hu_pos.ne']
    rw [hid]
    have hμ_gt : a * u < μ := by
      have h2 : a * lam * u = 2 * u * (1 - u) := by dsimp only [u]; ring
      have h3 : 0 < (1 - u) ^ 2 := sq_pos_of_pos (by linarith)
      have hlam_gt : a * u * lam < μ * lam := by nlinarith
      exact lt_of_mul_lt_mul_right hlam_gt hlam.le
    exact div_pos (mul_pos ha_pos (by linarith)) hu_pos
  set Q : ℝ := (w * lam / 2) * (w * μ / 2 - a ^ 2) - (a - w / 2) ^ 2
  have hQ_pos : 0 < Q := by
    have hid : Q = a ^ 2 * (u ^ 2 - (1 - μ * lam)) / u ^ 2 := by
      dsimp only [Q, w]; field_simp [hu_pos.ne']; ring
    rw [hid]
    exact div_pos (mul_pos (sq_pos_of_pos ha_pos) (by linarith)) (sq_pos_of_pos hu_pos)
  set eps : ℝ := min (1 / 2) (min (w * lam / 4) (Q / (2 * (w * μ / 2 - a ^ 2))))
  have heps_pos : 0 < eps :=
    lt_min (by norm_num) (lt_min (by positivity) (div_pos hQ_pos (by linarith)))
  have heps_lt1 : eps < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have heps_wlam : eps < w * lam / 2 := by
    have hle : eps ≤ w * lam / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hwlam_pos : 0 < w * lam := mul_pos hw_pos hlam
    linarith
  have heps_Q : eps * (w * μ / 2 - a ^ 2) < Q := by
    have hle : eps ≤ Q / (2 * (w * μ / 2 - a ^ 2)) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hmul := (le_div_iff₀ (by linarith)).mp hle
    nlinarith
  refine ⟨1 - eps, by linarith, by linarith, fun x ↦ ?_⟩
  set e : EuclideanSpace ℝ (Fin d) := x - xStar
  set g : EuclideanSpace ℝ (Fin d) := gradient f x
  have hexp : ‖e - a • g‖ ^ 2 = ‖e‖ ^ 2 - 2 * a * ⟪g, e⟫ + a ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_comm e g]; ring
  have hrc_x : (μ / 2) * ‖g‖ ^ 2 + (lam / 2) * ‖e‖ ^ 2 ≤ ⟪g, e⟫ := hrc_ineq x
  have hcs_x : ⟪g, e⟫ ≤ ‖g‖ * ‖e‖ := real_inner_le_norm g e
  have hw2a_nn : 0 ≤ w - 2 * a := by
    have h1 : w - 2 * a = 2 * a * (1 - u) / u := by dsimp only [w]; field_simp [hu_pos.ne']
    rw [h1]; exact div_nonneg (by nlinarith) hu_pos.le
  have hquad_bd :
      ‖e - a • g‖ ^ 2 ≤
        (1 - w * lam / 2) * ‖e‖ ^ 2 + (w - 2 * a) * (‖g‖ * ‖e‖) +
          (a ^ 2 - w * μ / 2) * ‖g‖ ^ 2 := by
    rw [hexp]
    have h1 : -w * ⟪g, e⟫ ≤ -w * ((μ / 2) * ‖g‖ ^ 2 + (lam / 2) * ‖e‖ ^ 2) :=
      mul_le_mul_of_nonpos_left hrc_x (by linarith)
    have h2 : (w - 2 * a) * ⟪g, e⟫ ≤ (w - 2 * a) * (‖g‖ * ‖e‖) :=
      mul_le_mul_of_nonneg_left hcs_x hw2a_nn
    linarith
  have hdisc_quad : 0 ≤ (w * lam / 2 - eps) * ‖e‖ ^ 2 - (w - 2 * a) * (‖g‖ * ‖e‖) +
      (w * μ / 2 - a ^ 2) * ‖g‖ ^ 2 := by
    have hsq : 0 ≤ ((w * lam / 2 - eps) * ‖e‖ - ((w - 2 * a) / 2) * ‖g‖) ^ 2 := sq_nonneg _
    have hgap : 0 ≤ ((w * lam / 2 - eps) * (w * μ / 2 - a ^ 2) - (a - w / 2) ^ 2) * ‖g‖ ^ 2 :=
      mul_nonneg (by dsimp only [Q] at heps_Q; linarith) (sq_nonneg _)
    nlinarith
  linarith

/-- **Heavy Ball Boundary Linear Convergence (`\label{thm:analytical_convergence_region}`,
$\gamma = 0$ boundary of $\Omega_u$)**: when $-1 < \beta \le 0$, $\gamma = 0$, and
$0 < \alpha < \frac{2(1+\beta)(1 - \sqrt{1 - \mu\lambda})}{\lambda}$, the PID recurrence reduces
to Heavy Ball $\boldsymbol{x}_{k+1} = (1+\beta)\boldsymbol{x}_k - \beta\boldsymbol{x}_{k-1} -
\alpha\nabla f(\boldsymbol{x}_k)$ and converges linearly to $\boldsymbol{x}_*$ under global
$\mathrm{RC}(\mu, \lambda)$. -/
theorem hb_boundary_linear_convergence {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {μ lam α β : ℝ}
    (hrc : SatisfiesGlobalRC f xStar μ lam)
    (hβ1 : -1 < β) (hβ2 : β ≤ 0)
    (hα_pos : 0 < α) (hα_hi : α < upperStepBound μ lam β 0) :
    ∃ C : ℝ, ∃ ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ (x0 xm1 : EuclideanSpace ℝ (Fin d)) (k : ℕ),
        ‖(pidTraj f (pidParams α β 0) x0 xm1 k).1 - xStar‖ ≤
          C * ρ ^ k *
            Real.sqrt (‖x0 - xStar‖ ^ 2 + ‖xm1 - xStar‖ ^ 2 + ‖gradient f xm1‖ ^ 2) := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨1, 1 / 2, zero_lt_one, by norm_num, by norm_num, fun x0 xm1 k ↦ ?_⟩
    have hzero : (pidTraj f (pidParams α β 0) x0 xm1 k).1 - xStar = 0 := by
      ext i; exact Fin.elim0 i
    rw [hzero, norm_zero]; positivity
  · have hx_ne : xStar + EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hd0⟩ 1 ≠ xStar := by
      intro heq
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, Nat.pos_of_ne_zero hd0⟩) heq
      simp at h0
    have hμlam : μ * lam ≤ 1 := hrc.mul_le_one hx_ne
    have hlam : 0 < lam := hrc.2.1
    set b : ℝ := -β
    have hb_nn : 0 ≤ b := by dsimp only [b]; linarith
    have h1b_pos : 0 < 1 - b := by dsimp only [b]; linarith
    set a : ℝ := α / (1 - b)
    have ha_pos : 0 < a := div_pos hα_pos h1b_pos
    have ha_hi : a < 2 * (1 - Real.sqrt (1 - μ * lam)) / lam := by
      rw [upperStepBound_def, mul_zero, sub_zero] at hα_hi
      dsimp only [a, b]
      rw [div_lt_iff₀ (by linarith), div_mul_eq_mul_div, lt_div_iff₀ hlam]
      have hmul := (lt_div_iff₀ hlam).mp hα_hi
      linarith
    obtain ⟨q, hq0, hq1, hgd⟩ := gd_step_contraction_of_rc hrc hμlam ha_pos ha_hi
    set c : ℝ := b + (1 - b) * (1 - q) / 2
    have hc_pos : 0 < c := by
      have : 0 < (1 - b) * (1 - q) / 2 := by nlinarith
      dsimp only [c]; linarith
    set r2 : ℝ := max ((1 - b) * q + c) (b / c)
    have hr2_pos : 0 < r2 := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hr2_lt1 : r2 < 1 := by
      refine max_lt ?_ ?_
      · have : (1 - b) * q + c = 1 - (1 - b) * (1 - q) / 2 := by dsimp only [c]; ring
        nlinarith
      · rw [div_lt_one hc_pos]
        have : 0 < (1 - b) * (1 - q) / 2 := by nlinarith
        dsimp only [c]; linarith
    set ρ : ℝ := Real.sqrt r2
    have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hr2_pos
    have hρ_lt1 : ρ < 1 := by
      have : ρ ^ 2 < 1 ^ 2 := by rw [Real.sq_sqrt hr2_pos.le, one_pow]; exact hr2_lt1
      nlinarith
    have hρ_sq : ρ ^ 2 = r2 := Real.sq_sqrt hr2_pos.le
    refine ⟨Real.sqrt (max 1 c), ρ,
      Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 c)),
      hρ_pos, hρ_lt1, fun x0 xm1 k ↦ ?_⟩
    set x : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦ (pidTraj f (pidParams α β 0) x0 xm1 n).1
    set xm : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦ (pidTraj f (pidParams α β 0) x0 xm1 n).2.1
    have hxm_step : ∀ n : ℕ, xm (n + 1) = x n := fun n ↦ by
      dsimp only [x, xm]; rw [pidTraj_pidParams_succ_eq]
    have hx_step : ∀ n : ℕ, x (n + 1) - xStar =
        (1 - b) • ((x n - xStar) - a • gradient f (x n)) + b • (xm n - xStar) := by
      intro n
      have hraw : x (n + 1) = (1 + β) • x n - β • xm n - (α + 0) • gradient f (x n) +
          (0 : ℝ) • (pidTraj f (pidParams α β 0) x0 xm1 n).2.2 := by
        dsimp only [x, xm]; rw [pidTraj_pidParams_succ_eq]
      have ha_mul : (1 - b) * a = α := by dsimp only [a]; field_simp [h1b_pos.ne']
      rw [hraw, zero_smul, add_zero, add_zero]
      have hcoeff : (1 + β) • x n - β • xm n - α • gradient f (x n) - xStar =
          (1 - b) • (x n - xStar) - ((1 - b) * a) • gradient f (x n) + b • (xm n - xStar) := by
        rw [ha_mul]; dsimp only [b]; module
      rw [hcoeff, ← smul_smul, ← smul_sub]
    set V : ℕ → ℝ := fun n ↦ ‖x n - xStar‖ ^ 2 + c * ‖xm n - xStar‖ ^ 2
    have hV_step : ∀ n : ℕ, V (n + 1) ≤ ρ ^ 2 * V n := by
      intro n
      set u1 : EuclideanSpace ℝ (Fin d) := (x n - xStar) - a • gradient f (x n)
      set u2 : EuclideanSpace ℝ (Fin d) := xm n - xStar
      have hconv_norm : ‖(1 - b) • u1 + b • u2‖ ^ 2 ≤ (1 - b) * ‖u1‖ ^ 2 + b * ‖u2‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
        have hcs : 2 * ⟪u1, u2⟫ ≤ ‖u1‖ ^ 2 + ‖u2‖ ^ 2 := by
          have := real_inner_le_norm u1 u2; nlinarith [sq_nonneg (‖u1‖ - ‖u2‖)]
        have hb1b : 0 ≤ b * (1 - b) := mul_nonneg hb_nn h1b_pos.le
        nlinarith
      have hx_bd :
          ‖x (n + 1) - xStar‖ ^ 2 ≤ (1 - b) * q * ‖x n - xStar‖ ^ 2 + b * ‖xm n - xStar‖ ^ 2 := by
        rw [hx_step n]; have := hgd (x n); nlinarith
      have hcoeff1 : (1 - b) * q + c ≤ ρ ^ 2 := by rw [hρ_sq]; exact le_max_left _ _
      have hcoeff2 : b ≤ ρ ^ 2 * c := by
        rw [hρ_sq]; exact (div_le_iff₀ hc_pos).mp (le_max_right _ _)
      dsimp only [V]; rw [hxm_step n]
      nlinarith [sq_nonneg ‖x n - xStar‖, sq_nonneg ‖xm n - xStar‖]
    have hV_pow : ∀ n : ℕ, V n ≤ ρ ^ (2 * n) * V 0 := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        calc V (n + 1) ≤ ρ ^ 2 * V n := hV_step n
          _ ≤ ρ ^ 2 * (ρ ^ (2 * n) * V 0) := mul_le_mul_of_nonneg_left ih (sq_nonneg ρ)
          _ = ρ ^ (2 * (n + 1)) * V 0 := by rw [Nat.mul_add, pow_add]; ring
    have hV0_le :
        V 0 ≤ max 1 c * (‖x0 - xStar‖ ^ 2 + ‖xm1 - xStar‖ ^ 2 + ‖gradient f xm1‖ ^ 2) := by
      have hV0_eq : V 0 = ‖x0 - xStar‖ ^ 2 + c * ‖xm1 - xStar‖ ^ 2 := rfl
      rw [hV0_eq]
      have h1 : (1 : ℝ) ≤ max 1 c := le_max_left 1 c
      have h2 : c ≤ max 1 c := le_max_right 1 c
      nlinarith [sq_nonneg ‖x0 - xStar‖, sq_nonneg ‖xm1 - xStar‖, sq_nonneg ‖gradient f xm1‖]
    have hx_sq_le : ‖x k - xStar‖ ^ 2 ≤
        (Real.sqrt (max 1 c) * ρ ^ k *
          Real.sqrt (‖x0 - xStar‖ ^ 2 + ‖xm1 - xStar‖ ^ 2 + ‖gradient f xm1‖ ^ 2)) ^ 2 := by
      have hx_le_V : ‖x k - xStar‖ ^ 2 ≤ V k := by
        dsimp only [V]; nlinarith [sq_nonneg ‖xm k - xStar‖]
      have hmax_nn : 0 ≤ max 1 c := le_trans zero_le_one (le_max_left 1 c)
      have hinit_nn : 0 ≤ ‖x0 - xStar‖ ^ 2 + ‖xm1 - xStar‖ ^ 2 + ‖gradient f xm1‖ ^ 2 := by
        positivity
      rw [mul_pow, mul_pow, Real.sq_sqrt hmax_nn, Real.sq_sqrt hinit_nn, ← pow_mul,
        Nat.mul_comm k 2]
      have h1 := le_trans hx_le_V (hV_pow k)
      have h2 := mul_le_mul_of_nonneg_left hV0_le (pow_nonneg hρ_pos.le (2 * k))
      linarith
    have hrhs_nn : 0 ≤ Real.sqrt (max 1 c) * ρ ^ k *
        Real.sqrt (‖x0 - xStar‖ ^ 2 + ‖xm1 - xStar‖ ^ 2 + ‖gradient f xm1‖ ^ 2) := by positivity
    nlinarith [norm_nonneg (x k - xStar)]

private lemma linear_convergence_of_pos_gamma {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {μ lam α β γ : ℝ}
    (hrc : SatisfiesGlobalRC f xStar μ lam)
    (hγ_pos : 0 < γ) (hΩ : inOmega μ lam α β γ) :
    ∃ C : ℝ, ∃ ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ (x0 xm1 : EuclideanSpace ℝ (Fin d)) (k : ℕ),
        ‖(pidTraj f (pidParams α β γ) x0 xm1 k).1 - xStar‖ ≤
          C * ρ ^ k *
            Real.sqrt (‖x0 - xStar‖ ^ 2 + ‖xm1 - xStar‖ ^ 2 + ‖gradient f xm1‖ ^ 2) := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨1, 1 / 2, zero_lt_one, by norm_num, by norm_num, fun x0 xm1 k ↦ ?_⟩
    have hzero : (pidTraj f (pidParams α β γ) x0 xm1 k).1 - xStar = 0 := by
      ext i; exact Fin.elim0 i
    rw [hzero, norm_zero]; positivity
  · have hx_ne : xStar + EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hd0⟩ 1 ≠ xStar := by
      intro heq
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, Nat.pos_of_ne_zero hd0⟩) heq
      simp at h0
    have hμlam : μ * lam ≤ 1 := hrc.mul_le_one hx_ne
    have hμ : 0 < μ := hrc.1
    have hlam : 0 < lam := hrc.2.1
    have hα_pos : 0 < α := by
      rcases hΩ with hU | hD
      · exact hU.2.2.2.2.1
      · exact hD.2.2.2.2.1
    obtain ⟨δ, hkypc⟩ := exists_kypc_of_inOmega_pos_gamma hμ hlam hμlam hγ_pos hΩ
    have hfdi : ∀ x : ℝ, -1 ≤ x → x ≤ 1 → fdiPoly μ lam α β γ x < 0 := by
      rcases hΩ with hU | hD
      · exact fdiPoly_neg_of_inOmegaU hμ hlam hμlam hU
      · exact fdiPoly_neg_of_inOmegaD hD
    obtain ⟨P, hP, ρ, hρ0, hρ1, hLMI⟩ :=
      (theorem2_fdi_polynomial hμ hlam hμlam hα_pos hγ_pos hkypc).mpr hfdi
    set cInit : ℝ := 1 + 2 * δ ^ 2 + 2 * γ ^ 2
    have hcInit_ge1 : 1 ≤ cInit := by dsimp only [cInit]; nlinarith [sq_nonneg δ, sq_nonneg γ]
    have hκ_ge1 : 1 ≤ condNum P hP := one_le_condNum P hP
    have hprod_pos : 0 < condNum P hP * cInit := by nlinarith
    set C : ℝ := Real.sqrt (condNum P hP * cInit)
    refine ⟨C, ρ, Real.sqrt_pos.mpr hprod_pos, hρ0, hρ1, fun x0 xm1 k ↦ ?_⟩
    have htraj := relaxedTraj_eq_pidTraj f (α := α) (β := β) (δ := δ) hγ_pos.ne' x0 xm1 k
    have hstab := lemma2_relaxed_stability hγ_pos.ne' hrc hP hρ0 hρ1.le hLMI x0 xm1 k
    have hx_le_sum : ‖(pidTraj f (pidParams α β γ) x0 xm1 k).1 - xStar‖ ^ 2 ≤
        ∑ i : Fin 3, ‖relaxedTraj f α β γ δ x0 xm1 k i - relaxedEquil δ xStar i‖ ^ 2 := by
      have h0_eq : relaxedTraj f α β γ δ x0 xm1 k 0 - relaxedEquil δ xStar 0 =
          (pidTraj f (pidParams α β γ) x0 xm1 k).1 - xStar := by
        rw [htraj]; simp
      rw [← h0_eq, Fin.sum_univ_three]
      nlinarith [sq_nonneg ‖relaxedTraj f α β γ δ x0 xm1 k 1 - relaxedEquil δ xStar 1‖,
        sq_nonneg ‖relaxedTraj f α β γ δ x0 xm1 k 2 - relaxedEquil δ xStar 2‖]
    have hinit_bd : ∑ i : Fin 3, ‖relaxedTraj f α β γ δ x0 xm1 0 i - relaxedEquil δ xStar i‖ ^ 2 ≤
        cInit * (‖x0 - xStar‖ ^ 2 + ‖xm1 - xStar‖ ^ 2 + ‖gradient f xm1‖ ^ 2) := by
      rw [Fin.sum_univ_three]
      have h0 : relaxedTraj f α β γ δ x0 xm1 0 0 - relaxedEquil δ xStar 0 = x0 - xStar := by
        simp; rfl
      have h1 : relaxedTraj f α β γ δ x0 xm1 0 1 - relaxedEquil δ xStar 1 = xm1 - xStar := by
        simp; rfl
      have h2 : relaxedTraj f α β γ δ x0 xm1 0 2 - relaxedEquil δ xStar 2 =
          (-γ) • gradient f xm1 - δ • (xm1 - xStar) := by
        simp only [relaxedEquil_apply, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        change (-γ) • gradient f xm1 - δ • xm1 - (-δ) • xStar = _
        module
      have h2_norm : ‖(-γ) • gradient f xm1 - δ • (xm1 - xStar)‖ ^ 2 ≤
          2 * γ ^ 2 * ‖gradient f xm1‖ ^ 2 + 2 * δ ^ 2 * ‖xm1 - xStar‖ ^ 2 := by
        have htri : ‖(-γ) • gradient f xm1 - δ • (xm1 - xStar)‖ ≤
            γ * ‖gradient f xm1‖ + |δ| * ‖xm1 - xStar‖ := by
          calc ‖(-γ) • gradient f xm1 - δ • (xm1 - xStar)‖
              ≤ ‖(-γ) • gradient f xm1‖ + ‖δ • (xm1 - xStar)‖ := norm_sub_le _ _
            _ = γ * ‖gradient f xm1‖ + |δ| * ‖xm1 - xStar‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
                  abs_of_pos hγ_pos]
        have habs_δ : |δ| ^ 2 = δ ^ 2 := sq_abs δ
        have hnn : 0 ≤ ‖(-γ) • gradient f xm1 - δ • (xm1 - xStar)‖ := norm_nonneg _
        nlinarith [sq_nonneg (γ * ‖gradient f xm1‖ - |δ| * ‖xm1 - xStar‖),
          norm_nonneg (gradient f xm1), norm_nonneg (xm1 - xStar)]
      rw [h0, h1, h2]; dsimp only [cInit]
      nlinarith [sq_nonneg ‖x0 - xStar‖, sq_nonneg ‖xm1 - xStar‖, sq_nonneg ‖gradient f xm1‖]
    have hsq_final : ‖(pidTraj f (pidParams α β γ) x0 xm1 k).1 - xStar‖ ^ 2 ≤
        (C * ρ ^ k *
          Real.sqrt (‖x0 - xStar‖ ^ 2 + ‖xm1 - xStar‖ ^ 2 + ‖gradient f xm1‖ ^ 2)) ^ 2 := by
      have hinit_nn : 0 ≤ ‖x0 - xStar‖ ^ 2 + ‖xm1 - xStar‖ ^ 2 + ‖gradient f xm1‖ ^ 2 := by
        positivity
      have hsq_rhs : (C * ρ ^ k *
            Real.sqrt (‖x0 - xStar‖ ^ 2 + ‖xm1 - xStar‖ ^ 2 + ‖gradient f xm1‖ ^ 2)) ^ 2 =
          condNum P hP * ρ ^ (2 * k) *
            (cInit * (‖x0 - xStar‖ ^ 2 + ‖xm1 - xStar‖ ^ 2 + ‖gradient f xm1‖ ^ 2)) := by
        dsimp only [C]
        rw [mul_pow, mul_pow, Real.sq_sqrt hprod_pos.le, Real.sq_sqrt hinit_nn, ← pow_mul,
          Nat.mul_comm k 2]; ring
      rw [hsq_rhs]
      have hκρ_nn : 0 ≤ condNum P hP * ρ ^ (2 * k) :=
        mul_nonneg (pos_condNum P hP).le (pow_nonneg hρ0.le (2 * k))
      have h1 := le_trans hx_le_sum hstab.2.2
      have h2 := mul_le_mul_of_nonneg_left hinit_bd hκρ_nn
      exact h1.trans h2
    have hrhs_nn : 0 ≤ C * ρ ^ k *
        Real.sqrt (‖x0 - xStar‖ ^ 2 + ‖xm1 - xStar‖ ^ 2 + ‖gradient f xm1‖ ^ 2) := by positivity
    exact (sq_le_sq₀ (norm_nonneg _) hrhs_nn).mp hsq_final

/-- **Theorem 3 (Analytical Three-Dimensional Convergence Region,
`\label{thm:analytical_convergence_region}`, `\eqref{eq:region_u}`, `\eqref{eq:region_d}`)**:
for every objective $f$ satisfying global $\mathrm{RC}(\mu, \lambda)$ around $\boldsymbol{x}_*$
and every parameter triple $(\alpha, \beta, \gamma) \in \Omega = \Omega_u \cup \Omega_d$, the
PID-damped accelerated gradient trajectory converges linearly to $\boldsymbol{x}_*$. -/
theorem theorem3_analytical_convergence_region {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {μ lam α β γ : ℝ}
    (hrc : SatisfiesGlobalRC f xStar μ lam)
    (hΩ : inOmega μ lam α β γ) :
    ∃ C : ℝ, ∃ ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ (x0 xm1 : EuclideanSpace ℝ (Fin d)) (k : ℕ),
        ‖(pidTraj f (pidParams α β γ) x0 xm1 k).1 - xStar‖ ≤
          C * ρ ^ k *
            Real.sqrt (‖x0 - xStar‖ ^ 2 + ‖xm1 - xStar‖ ^ 2 + ‖gradient f xm1‖ ^ 2) := by
  rcases hΩ with hU | hD
  · have ⟨hβ1, _, hγ_lo, _, hα_pos, hα_hi⟩ := hU
    have hγ_nn : 0 ≤ γ := le_trans (le_max_left 0 (μ * β)) hγ_lo
    rcases eq_or_lt_of_le hγ_nn with hγ0 | hγ_pos
    · subst hγ0
      have hμβ_le0 : μ * β ≤ 0 := le_trans (le_max_right 0 (μ * β)) hγ_lo
      have hβ2 : β ≤ 0 := nonpos_of_mul_nonpos_right hμβ_le0 hrc.1
      exact hb_boundary_linear_convergence hrc hβ1 hβ2 hα_pos hα_hi
    · exact linear_convergence_of_pos_gamma hrc hγ_pos (Or.inl hU)
  · exact linear_convergence_of_pos_gamma hrc hD.2.2.1 (Or.inr hD)

end AnalyticalRegions

section QuadraticValleyWitness

/-- Section 5.2 ill-conditioned quadratic valley benchmark $f(\boldsymbol{x}) = 2x_1^2 + 5x_2^2$
(`\eqref{eq:test_func}`, `autosam.tex:586–588`). -/
def testQuadraticValley (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * (x 0) ^ 2 + 5 * (x 1) ^ 2

/-- Definitional unfolding of `testQuadraticValley`. -/
theorem testQuadraticValley_def (x : EuclideanSpace ℝ (Fin 2)) :
    testQuadraticValley x = 2 * (x 0) ^ 2 + 5 * (x 1) ^ 2 := rfl

private lemma hasGradientAt_testQuadraticValley (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt testQuadraticValley (WithLp.toLp 2 ![4 * x 0, 10 * x 1]) x := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨c / 5, div_pos hc (by norm_num), fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hdiff : testQuadraticValley (x + h) - testQuadraticValley x -
        ⟪WithLp.toLp 2 ![4 * x 0, 10 * x 1], h⟫ = 2 * (h 0) ^ 2 + 5 * (h 1) ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [testQuadraticValley, WithLp.ofLp_add, Pi.add_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]; ring
  have hnorm_sq : (h 0) ^ 2 + (h 1) ^ 2 = ‖h‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  rw [hdiff, Real.norm_eq_abs]
  have habs_le : |2 * (h 0) ^ 2 + 5 * (h 1) ^ 2| ≤ 5 * ‖h‖ ^ 2 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg (h 0), sq_nonneg (h 1)]
  calc |2 * (h 0) ^ 2 + 5 * (h 1) ^ 2| ≤ 5 * ‖h‖ ^ 2 := habs_le
    _ = (5 * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg h)

/-- Global Regularity Condition $\mathrm{RC}(1/7, 4)$ around $\boldsymbol{x}_* = \mathbf{0}$ for
the Section 5.2 quadratic valley $f(\boldsymbol{x}) = 2x_1^2 + 5x_2^2$ (`autosam.tex:589`). -/
theorem testQuadraticValley_satisfiesGlobalRC :
    SatisfiesGlobalRC testQuadraticValley 0 (1 / 7) 4 := by
  refine ⟨by norm_num, by norm_num, ?_, fun x ↦ ?_⟩
  · rw [(hasGradientAt_testQuadraticValley 0).gradient]
    ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> simp
  · rw [(hasGradientAt_testQuadraticValley x).gradient, sub_zero,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, PiLp.inner_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
      RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Phase-transition parameter witnesses for the Section 5.2 benchmark ($\mu = 1/7$,
$\lambda = 4$, $\alpha = 0.01$, $\beta = 0.9$, critical boundary $\gamma^* = \mu\beta = 9/70
\approx 0.129$):
- $\gamma = 0.02$ and $\gamma = 0.05 < \gamma^*$ lie in the under-damped region $\Omega_d$ (note
  that $\gamma = 0.01$ fails the $\mathrm{RC}(1/7, 4)$ discriminant condition $\Delta < 0$);
- $\gamma = 0.15$ (`autosam.tex:591`) and $\gamma = 0.155$ cross $\gamma^*$ into the over-damped
  region $\Omega_u$;
- $\gamma = 0.30$ and $\gamma = 0.45$ exceed the worst-case $\mathrm{RC}(1/7, 4)$ upper bound
  $\frac{\mu(1+\beta)}{1+\sqrt{1-\mu\lambda}} \approx 0.164$ of $\Omega_u$. -/
theorem testQuadraticValley_phase_transition_witnesses :
    inOmegaD (1 / 7) 4 (1 / 100) (9 / 10) (1 / 50) ∧
      inOmegaD (1 / 7) 4 (1 / 100) (9 / 10) (1 / 20) ∧
      inOmegaU (1 / 7) 4 (1 / 100) (9 / 10) (3 / 20) ∧
      inOmegaU (1 / 7) 4 (1 / 100) (9 / 10) (31 / 200) ∧
      ¬ inOmegaU (1 / 7) 4 (1 / 100) (9 / 10) (3 / 10) ∧
      ¬ inOmegaU (1 / 7) 4 (1 / 100) (9 / 10) (9 / 20) := by
  set s : ℝ := Real.sqrt (1 - (1 / 7 : ℝ) * 4)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = 3 / 7 := by
    dsimp only [s]
    rw [show (1 : ℝ) - (1 / 7 : ℝ) * 4 = 3 / 7 by norm_num]
    exact Real.sq_sqrt (by norm_num)
  have hs_lo : 1 / 2 < s := by nlinarith [show (1 / 2 : ℝ) ^ 2 < s ^ 2 by rw [hs_sq]; norm_num]
  have hs_hi : s < 3 / 4 := by nlinarith [show s ^ 2 < (3 / 4 : ℝ) ^ 2 by rw [hs_sq]; norm_num]
  have h1s_pos : 0 < 1 + s := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · rw [upperStepBound_def]; dsimp only [s] at hs_hi; linarith
    · rw [discDelta_def, gamma1_def, gamma2_def, gamma0_def]; norm_num
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · rw [upperStepBound_def]; dsimp only [s] at hs_hi; linarith
    · rw [discDelta_def, gamma1_def, gamma2_def, gamma0_def]; norm_num
  · refine ⟨by norm_num, by norm_num, ?_, ?_, by norm_num, ?_⟩
    · rw [max_le_iff]; constructor <;> norm_num
    · rw [lt_div_iff₀ h1s_pos]
      have hs_ub : s < 17 / 21 := by
        nlinarith [show s ^ 2 < (17 / 21 : ℝ) ^ 2 by rw [hs_sq]; norm_num]
      dsimp only [s] at hs_ub; linarith
    · rw [upperStepBound_def]
      have hs_ub : s < 64 / 95 := by
        nlinarith [show s ^ 2 < (64 / 95 : ℝ) ^ 2 by rw [hs_sq]; norm_num]
      dsimp only [s] at hs_ub; linarith
  · refine ⟨by norm_num, by norm_num, ?_, ?_, by norm_num, ?_⟩
    · rw [max_le_iff]; constructor <;> norm_num
    · rw [lt_div_iff₀ h1s_pos]
      have hs_ub : s < 163 / 217 := by
        nlinarith [show s ^ 2 < (163 / 217 : ℝ) ^ 2 by rw [hs_sq]; norm_num]
      dsimp only [s] at hs_ub; linarith
    · rw [upperStepBound_def]
      have hs_ub : s < 63 / 95 := by
        nlinarith [show s ^ 2 < (63 / 95 : ℝ) ^ 2 by rw [hs_sq]; norm_num]
      dsimp only [s] at hs_ub; linarith
  · intro ⟨_, _, _, hγ_hi, _, _⟩
    have hmul := (lt_div_iff₀ h1s_pos).mp hγ_hi; dsimp only [s] at hs_lo; linarith
  · intro ⟨_, _, _, hγ_hi, _, _⟩
    have hmul := (lt_div_iff₀ h1s_pos).mp hγ_hi; dsimp only [s] at hs_lo; linarith

end QuadraticValleyWitness

end Papers.arxiv_2606_07340
