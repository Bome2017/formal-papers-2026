module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lars Grüne and Mario Sperl,
"Decaying Sensitivity of the Zero Solution for a Class of Nonlinear Optimal Control Problems",
arXiv:2602.05020 (v2), https://arxiv.org/abs/2602.05020.
Original paper copyright (c) 2026 Lars Grüne and Mario Sperl, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided
without warranties (Section 5 of CC BY 4.0; see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2602.05020/README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2602_05020.Setting

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Initial-Perturbation Estimate and Reduced Optimal Control Problem

This module formalizes the two auxiliary bounds in Section 4 (`\label{sec:proof}`) of
Grüne and Sperl (`arXiv:2602.05020v2`):

1. **Influence of an initial perturbation (`\label{subsec:initial_pert}`)**:
   `l2AggNorm_le_of_isAsymptoticallyControllable`, `l2AggNorm_le_of_single_perturbation`, and
   `l2AggNorm_le_of_single_perturbation_euclidean` (`Lemma 1`, `\label{lemma:inipert}`), bounding
   $\|x^\star\|_{L_2}$ in terms of the initial perturbation $|x_{0, i^\star}|$.
2. **Reduced optimal control problem (`\label{eq:ocp_II}`)**:
   `reducedCrossCost` ($\ell_1$), `reducedStateCost` ($\ell_2$), `reducedControlCost` ($\ell_3$),
   `reducedStageCost` ($\ell_{\mathcal{I}}$), `reducedTrajCost` ($J_{\mathcal{I}}$), and
   `IsReducedOptimalProcess`, together with algebraic block decompositions on $\mathcal{I}$,
   $\mathcal{J}$, and $\mathcal{I}^c$.
3. **Propagation of boundary perturbations (`\label{subsec:prop_pert}`)**:
   `l2SubvecNorm_le_of_isReducedOptimalProcess` (`Lemma 2`, `\label{lemma:pertprop}`), showing
   $\|\tilde{x}^\star_{\mathcal{I}}\|_{L_2} \le (2 M_Q / \mu)\|\hat{x}_{\mathcal{J}}\|_{L_2}$,
   and `isReducedOptimalProcess_of_isOptimalProcess` (`Lemma 3`, `\label{lem:optpert}`),
   showing that when all graph neighbors of $\mathcal{I}$ outside $\mathcal{I}$ lie in
   $\mathcal{J}$, the restriction $x^\star_{\mathcal{I}}$ is optimal for the reduced OCP.

## Main declarations

* `Papers.«arxiv-2602.05020».l2AggNorm_le_of_isAsymptoticallyControllable`,
  `Papers.«arxiv-2602.05020».l2AggNorm_le_of_single_perturbation`,
  `Papers.«arxiv-2602.05020».l2AggNorm_le_of_single_perturbation_euclidean`.
* `Papers.«arxiv-2602.05020».reducedCrossCost`, `Papers.«arxiv-2602.05020».reducedStateCost`,
  `Papers.«arxiv-2602.05020».reducedControlCost`, `Papers.«arxiv-2602.05020».reducedStageCost`,
  `Papers.«arxiv-2602.05020».reducedTrajCost`,
  `Papers.«arxiv-2602.05020».IsReducedOptimalProcess`.
* `Papers.«arxiv-2602.05020».stageCost_eq_reducedStageCost_add_compl`,
  `Papers.«arxiv-2602.05020».l2SubvecNorm_le_of_isReducedOptimalProcess`,
  `Papers.«arxiv-2602.05020».isReducedOptimalProcess_of_isOptimalProcess`,
  `Papers.«arxiv-2602.05020».isOptimalProcess_spliceSubvec_of_isReducedOptimalProcess`.

## Source correspondence

* Section 4, Subsection 4.1 (`\label{subsec:initial_pert}`, Lemma 1 `\label{lemma:inipert}`):
  `l2AggNorm_le_of_isAsymptoticallyControllable`, `l2AggNorm_le_of_single_perturbation`,
  `l2AggNorm_le_of_single_perturbation_euclidean`.
* Section 4, Subsection 4.2 (`\label{subsec:prop_pert}`, `\eqref{eq:ocp_II}`):
  `reducedCrossCost`, `reducedStateCost`, `reducedControlCost`, `reducedStageCost`,
  `reducedTrajCost`, `IsReducedOptimalProcess`.
* Section 4, Subsection 4.2, Lemma 2 (`\label{lemma:pertprop}`):
  `l2SubvecNorm_le_of_isReducedOptimalProcess`.
* Section 4, Subsection 4.2, Lemma 3 (`\label{lem:optpert}`, `\label{eq:II_JJ_connection}`,
  and Footnote 1): `stageCost_eq_reducedStageCost_add_compl`,
  `isReducedOptimalProcess_of_isOptimalProcess`,
  `isOptimalProcess_spliceSubvec_of_isReducedOptimalProcess`.
-/

@[expose] public section

open scoped ENNReal Matrix

namespace Papers.arxiv_2602_05020

/-! ### 1. Exponential Integral and Influence of Initial Perturbation (Lemma 1) -/

private lemma lintegral_exp_neg_mul_Ici {a : ℝ} (ha : 0 < a) :
    (∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-a * t))) = ENNReal.ofReal (1 / a) := by
  let g : ℝ → ℝ := fun t ↦ -(1 / a) * Real.exp (-a * t)
  have hg_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (Real.exp (-a * t)) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ -a * s) (-a) t := by
      simpa using (hasDerivAt_id t).const_mul (-a)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-a * s)) (Real.exp (-a * t) * (-a)) t :=
      (Real.hasDerivAt_exp (-a * t)).comp t hlin
    convert hexp.const_mul (-(1 / a)) using 1
    field_simp [ha.ne']
  have hg_lim : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun t : ℝ ↦ -a * t) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
    simpa [g] using (Real.tendsto_exp_atBot.comp h1).const_mul (-(1 / a))
  have hint_Ioi := MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hg_deriv
    (fun t _ ↦ Real.exp_nonneg _) hg_lim
  have hval_Ioi := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hg_deriv
    (fun t _ ↦ Real.exp_nonneg _) hg_lim
  have hint_Ici : MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t)) (Set.Ici 0) :=
    hint_Ioi.congr_set_ae MeasureTheory.Ioi_ae_eq_Ici.symm
  have hval_Ici : (∫ t in Set.Ici (0 : ℝ), Real.exp (-a * t)) = 1 / a := by
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi, hval_Ioi]
    simp [g]
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_Ici
    (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _), hval_Ici]

section InitialPerturbation

variable {s : ℕ} {n m : Fin s → ℕ}

/-- **Lemma 1 (`\label{lemma:inipert}`) — General initial state bound**:
Under asymptotic controllability with constants `C ≥ 0`, `σ > 0` and quadratic cost bounds
`μ ‖x‖² ≤ xᵀ Q x ≤ M_Q ‖x‖²` and `0 ≤ uᵀ R u ≤ M_R ‖u‖²`, every optimal trajectory `x_star`
starting at `x₀ ∈ Ω` has finite $L_2([0, \infty))$ norm and finite optimal cost bounded by
`√((M_Q + M_R) / (2 * σ * μ)) * C * ‖x₀‖`. -/
theorem l2AggNorm_le_of_isAsymptoticallyControllable
    {f : ∀ i : Fin s, (Fin (n i) → ℝ) → (Fin (m i) → ℝ) → (Fin (n i) → ℝ)}
    {Ω : Set (∀ i : Fin s, Fin (n i) → ℝ)} {U : ∀ i : Fin s, Set (Fin (m i) → ℝ)}
    {Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ}
    {R : ∀ k : Fin s, Matrix (Fin (m k)) (Fin (m k)) ℝ}
    {normX : ∀ i : Fin s, Seminorm ℝ (Fin (n i) → ℝ)}
    {normU : ∀ k : Fin s, Seminorm ℝ (Fin (m k) → ℝ)}
    {C sigma mu M_Q M_R : ℝ}
    (hC : 0 ≤ C) (hsigma : 0 < sigma) (hmu : 0 < mu) (hMQ : 0 ≤ M_Q) (hMR : 0 ≤ M_R)
    (hQ_low : ∀ x, mu * (aggNorm normX x) ^ 2 ≤ stateCost Q x)
    (hQ_up : ∀ x, stateCost Q x ≤ M_Q * (aggNorm normX x) ^ 2)
    (hR_nonneg : ∀ u, 0 ≤ controlCost R u)
    (hR_up : ∀ u, controlCost R u ≤ M_R * (aggNorm normU u) ^ 2)
    (hctrl : IsAsymptoticallyControllable f Ω U normX normU C sigma)
    {x₀ : ∀ i : Fin s, Fin (n i) → ℝ} (hx₀ : x₀ ∈ Ω)
    {x_star : ℝ → ∀ i : Fin s, Fin (n i) → ℝ} {u_star : ℝ → ∀ k : Fin s, Fin (m k) → ℝ}
    (hopt : IsOptimalProcess f U Q R x₀ x_star u_star) :
    trajCost Q R x_star u_star ≠ ⊤ ∧ l2AggENNormSq normX x_star ≠ ⊤ ∧
      l2AggNorm normX x_star ≤
        Real.sqrt ((M_Q + M_R) / (2 * sigma * mu)) * C * aggNorm normX x₀ := by
  obtain ⟨u_c, x_c, hu_c, hx_c, hdecay⟩ := hctrl x₀ hx₀
  let K : ℝ := (M_Q + M_R) * C ^ 2 * (aggNorm normX x₀) ^ 2
  have hK_nonneg : 0 ≤ K := by positivity
  have hstage_le : ∀ t ∈ Set.Ici (0 : ℝ),
      ENNReal.ofReal (stageCost Q R (x_c t) (u_c t)) ≤
        ENNReal.ofReal K * ENNReal.ofReal (Real.exp (-(2 * sigma) * t)) := by
    intro t ht
    obtain ⟨hx_b, hu_b⟩ := hdecay t ht
    have hx_nn : 0 ≤ aggNorm normX (x_c t) := aggNorm_nonneg normX _
    have hu_nn : 0 ≤ aggNorm normU (u_c t) := aggNorm_nonneg normU _
    have hx_sq : (aggNorm normX (x_c t)) ^ 2 ≤
        C ^ 2 * (aggNorm normX x₀) ^ 2 * Real.exp (-(2 * sigma) * t) := by
      calc
        (aggNorm normX (x_c t)) ^ 2
          ≤ (C * Real.exp (-sigma * t) * aggNorm normX x₀) ^ 2 :=
            pow_le_pow_left₀ hx_nn hx_b 2
        _ = C ^ 2 * (aggNorm normX x₀) ^ 2 * (Real.exp (-sigma * t) * Real.exp (-sigma * t)) := by
            ring
        _ = C ^ 2 * (aggNorm normX x₀) ^ 2 * Real.exp (-(2 * sigma) * t) := by
            rw [← Real.exp_add]; congr 2; ring
    have hu_sq : (aggNorm normU (u_c t)) ^ 2 ≤
        C ^ 2 * (aggNorm normX x₀) ^ 2 * Real.exp (-(2 * sigma) * t) := by
      calc
        (aggNorm normU (u_c t)) ^ 2
          ≤ (C * Real.exp (-sigma * t) * aggNorm normX x₀) ^ 2 :=
            pow_le_pow_left₀ hu_nn hu_b 2
        _ = C ^ 2 * (aggNorm normX x₀) ^ 2 * (Real.exp (-sigma * t) * Real.exp (-sigma * t)) := by
            ring
        _ = C ^ 2 * (aggNorm normX x₀) ^ 2 * Real.exp (-(2 * sigma) * t) := by
            rw [← Real.exp_add]; congr 2; ring
    have hsc : stageCost Q R (x_c t) (u_c t) ≤ K * Real.exp (-(2 * sigma) * t) := by
      rw [stageCost_def]
      have h1 := hQ_up (x_c t)
      have h2 := hR_up (u_c t)
      dsimp [K]
      nlinarith
    rw [← ENNReal.ofReal_mul hK_nonneg]
    exact ENNReal.ofReal_le_ofReal hsc
  have htraj_c : trajCost Q R x_c u_c ≤ ENNReal.ofReal (K * (1 / (2 * sigma))) := by
    rw [trajCost_def]
    calc
      (∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (stageCost Q R (x_c t) (u_c t)))
        ≤ ∫⁻ t in Set.Ici (0 : ℝ),
            ENNReal.ofReal K * ENNReal.ofReal (Real.exp (-(2 * sigma) * t)) :=
          MeasureTheory.setLIntegral_mono' measurableSet_Ici hstage_le
      _ = ENNReal.ofReal K *
            ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-(2 * sigma) * t)) :=
          MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (K * (1 / (2 * sigma))) := by
          rw [lintegral_exp_neg_mul_Ici (by positivity), ENNReal.ofReal_mul hK_nonneg]
  have htraj_star : trajCost Q R x_star u_star ≤ ENNReal.ofReal (K * (1 / (2 * sigma))) :=
    (hopt.2.2 u_c x_c hu_c hx_c).trans htraj_c
  have htraj_ne_top : trajCost Q R x_star u_star ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top htraj_star
  have hlow_pt : ∀ t : ℝ,
      ENNReal.ofReal mu * ENNReal.ofReal ((aggNorm normX (x_star t)) ^ 2) ≤
        ENNReal.ofReal (stageCost Q R (x_star t) (u_star t)) := by
    intro t
    rw [← ENNReal.ofReal_mul hmu.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      mu * (aggNorm normX (x_star t)) ^ 2 ≤ stateCost Q (x_star t) := hQ_low _
      _ ≤ stageCost Q R (x_star t) (u_star t) :=
          le_add_of_nonneg_right (hR_nonneg (u_star t))
  have hl2_mul :
      ENNReal.ofReal mu * l2AggENNormSq normX x_star ≤ ENNReal.ofReal (K * (1 / (2 * sigma))) := by
    calc
      ENNReal.ofReal mu * l2AggENNormSq normX x_star
        = ∫⁻ t in Set.Ici (0 : ℝ),
            ENNReal.ofReal mu * ENNReal.ofReal ((aggNorm normX (x_star t)) ^ 2) := by
          simp_rw [aggNorm_def]
          rw [l2AggENNormSq_def, l2SubvecENNormSq_def,
            MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ trajCost Q R x_star u_star := MeasureTheory.lintegral_mono hlow_pt
      _ ≤ ENNReal.ofReal (K * (1 / (2 * sigma))) := htraj_star
  have hmu_ne_zero : ENNReal.ofReal mu ≠ 0 := by simp [hmu]
  have hl2_ne_top : l2AggENNormSq normX x_star ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top hmu_ne_zero] at hl2_mul
    exact absurd (top_le_iff.mp hl2_mul) ENNReal.ofReal_ne_top
  have hl2_real :
      mu * (l2AggENNormSq normX x_star).toReal ≤ K * (1 / (2 * sigma)) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hl2_mul
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hmu.le,
      ENNReal.toReal_ofReal (by positivity)] at h
  have hl2_sq :
      (l2AggNorm normX x_star) ^ 2 ≤
        (Real.sqrt ((M_Q + M_R) / (2 * sigma * mu)) * C * aggNorm normX x₀) ^ 2 := by
    rw [l2AggNorm_eq_subvecNorm_univ, l2SubvecNorm_sq, ← l2AggENNormSq_def,
      mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hdiv : (l2AggENNormSq normX x_star).toReal ≤ (K * (1 / (2 * sigma))) / mu :=
      (le_div_iff₀' hmu).mpr hl2_real
    calc
      (l2AggENNormSq normX x_star).toReal ≤ (K * (1 / (2 * sigma))) / mu := hdiv
      _ = (M_Q + M_R) / (2 * sigma * mu) * C ^ 2 * (aggNorm normX x₀) ^ 2 := by
          dsimp [K]; field_simp [hsigma.ne', hmu.ne']
  have hrhs_nn : 0 ≤ Real.sqrt ((M_Q + M_R) / (2 * sigma * mu)) * C * aggNorm normX x₀ :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC) (aggNorm_nonneg normX x₀)
  refine ⟨htraj_ne_top, hl2_ne_top, ?_⟩
  nlinarith [l2AggNorm_nonneg normX x_star]

/-- **Lemma 1 (`\label{lemma:inipert}`) — Single-subsystem perturbation specialization**:
When `x₀` vanishes at all subsystems `i ≠ i_star`, `aggNorm normX x₀ = normX i_star (x₀ i_star)`,
yielding `‖x_star‖_{L_2} ≤ √((M_Q + M_R) / (2 * σ * μ)) * C * |x_{0, i_star}|`. -/
theorem l2AggNorm_le_of_single_perturbation
    {f : ∀ i : Fin s, (Fin (n i) → ℝ) → (Fin (m i) → ℝ) → (Fin (n i) → ℝ)}
    {Ω : Set (∀ i : Fin s, Fin (n i) → ℝ)} {U : ∀ i : Fin s, Set (Fin (m i) → ℝ)}
    {Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ}
    {R : ∀ k : Fin s, Matrix (Fin (m k)) (Fin (m k)) ℝ}
    {normX : ∀ i : Fin s, Seminorm ℝ (Fin (n i) → ℝ)}
    {normU : ∀ k : Fin s, Seminorm ℝ (Fin (m k) → ℝ)}
    {C sigma mu M_Q M_R : ℝ}
    (hC : 0 ≤ C) (hsigma : 0 < sigma) (hmu : 0 < mu) (hMQ : 0 ≤ M_Q) (hMR : 0 ≤ M_R)
    (hQ_low : ∀ x, mu * (aggNorm normX x) ^ 2 ≤ stateCost Q x)
    (hQ_up : ∀ x, stateCost Q x ≤ M_Q * (aggNorm normX x) ^ 2)
    (hR_nonneg : ∀ u, 0 ≤ controlCost R u)
    (hR_up : ∀ u, controlCost R u ≤ M_R * (aggNorm normU u) ^ 2)
    (hctrl : IsAsymptoticallyControllable f Ω U normX normU C sigma)
    {x₀ : ∀ i : Fin s, Fin (n i) → ℝ} (hx₀ : x₀ ∈ Ω)
    {i_star : Fin s} (hx₀_supp : ∀ i : Fin s, i ≠ i_star → x₀ i = 0)
    {x_star : ℝ → ∀ i : Fin s, Fin (n i) → ℝ} {u_star : ℝ → ∀ k : Fin s, Fin (m k) → ℝ}
    (hopt : IsOptimalProcess f U Q R x₀ x_star u_star) :
    trajCost Q R x_star u_star ≠ ⊤ ∧ l2AggENNormSq normX x_star ≠ ⊤ ∧
      l2AggNorm normX x_star ≤
        Real.sqrt ((M_Q + M_R) / (2 * sigma * mu)) * C * normX i_star (x₀ i_star) := by
  have h := l2AggNorm_le_of_isAsymptoticallyControllable hC hsigma hmu hMQ hMR
    hQ_low hQ_up hR_nonneg hR_up hctrl hx₀ hopt
  rwa [@aggNorm_eq_of_single_support s n normX x₀ i_star hx₀_supp] at h

/-- **Lemma 1 (`\label{lemma:inipert}`) — Euclidean operator-norm specialization**:
Derives the quadratic upper bounds directly from Euclidean operator-norm bounds
`\eqref{eq:Q_R_bounds}` on `Q` and `R`. -/
theorem l2AggNorm_le_of_single_perturbation_euclidean
    {f : ∀ i : Fin s, (Fin (n i) → ℝ) → (Fin (m i) → ℝ) → (Fin (n i) → ℝ)}
    {Ω : Set (∀ i : Fin s, Fin (n i) → ℝ)} {U : ∀ i : Fin s, Set (Fin (m i) → ℝ)}
    {Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ}
    {R : ∀ k : Fin s, Matrix (Fin (m k)) (Fin (m k)) ℝ}
    {C sigma mu M_Q M_R : ℝ}
    (hC : 0 ≤ C) (hsigma : 0 < sigma) (hmu : 0 < mu) (hMQ : 0 ≤ M_Q) (hMR : 0 ≤ M_R)
    (hQ_low : ∀ x, mu * (aggNorm (fun i ↦ euclideanSubsysNorm (n i)) x) ^ 2 ≤ stateCost Q x)
    (hQ_op : ∀ x,
      aggNorm (fun i ↦ euclideanSubsysNorm (n i)) ((flatEquiv n).symm (Q *ᵥ flatEquiv n x)) ≤
        M_Q * aggNorm (fun i ↦ euclideanSubsysNorm (n i)) x)
    (hR_psd : ∀ k : Fin s, (R k).PosSemidef)
    (hR_op : ∀ u,
      aggNorm (fun k ↦ euclideanSubsysNorm (m k))
          ((flatEquiv m).symm (Matrix.blockDiagonal' R *ᵥ flatEquiv m u)) ≤
        M_R * aggNorm (fun k ↦ euclideanSubsysNorm (m k)) u)
    (hctrl : IsAsymptoticallyControllable f Ω U
      (fun i ↦ euclideanSubsysNorm (n i)) (fun k ↦ euclideanSubsysNorm (m k)) C sigma)
    {x₀ : ∀ i : Fin s, Fin (n i) → ℝ} (hx₀ : x₀ ∈ Ω)
    {i_star : Fin s} (hx₀_supp : ∀ i : Fin s, i ≠ i_star → x₀ i = 0)
    {x_star : ℝ → ∀ i : Fin s, Fin (n i) → ℝ} {u_star : ℝ → ∀ k : Fin s, Fin (m k) → ℝ}
    (hopt : IsOptimalProcess f U Q R x₀ x_star u_star) :
    trajCost Q R x_star u_star ≠ ⊤ ∧
      l2AggENNormSq (fun i ↦ euclideanSubsysNorm (n i)) x_star ≠ ⊤ ∧
      l2AggNorm (fun i ↦ euclideanSubsysNorm (n i)) x_star ≤
        Real.sqrt ((M_Q + M_R) / (2 * sigma * mu)) * C *
          euclideanSubsysNorm (n i_star) (x₀ i_star) :=
  l2AggNorm_le_of_single_perturbation hC hsigma hmu hMQ hMR hQ_low
    (stateCost_le_of_euclidean_opNorm hQ_op) (controlCost_nonneg_of_posSemidef hR_psd)
    (controlCost_le_of_euclidean_opNorm hR_op) hctrl hx₀ hx₀_supp hopt

end InitialPerturbation

/-! ### 2. Reduced Optimal Control Problem (`\eqref{eq:ocp_II}`) -/

section ReducedProblem

variable {s : ℕ} {n m : Fin s → ℕ}

/-- Cross-coupling stage cost
$\ell_1(x_{\mathcal{I}}, x_{\mathcal{J}}) = \sum_{j \in \mathcal{J}, i \in \mathcal{I}}
(x_i^T Q_{ij} x_j + x_j^T Q_{ji} x_i)$. -/
def reducedCrossCost (Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ)
    (I J : Finset (Fin s)) (x_I x_J : ∀ i : Fin s, Fin (n i) → ℝ) : ℝ :=
  ∑ j ∈ J, ∑ i ∈ I,
    (dotProduct (x_I i) (subblock Q i j *ᵥ x_J j) + dotProduct (x_J j) (subblock Q j i *ᵥ x_I i))

/-- Internal state stage cost
$\ell_2(x_{\mathcal{I}}) = \sum_{i, i' \in \mathcal{I}} x_i^T Q_{ii'} x_{i'}$. -/
def reducedStateCost (Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ)
    (I : Finset (Fin s)) (x_I : ∀ i : Fin s, Fin (n i) → ℝ) : ℝ :=
  ∑ i ∈ I, ∑ i' ∈ I, dotProduct (x_I i) (subblock Q i i' *ᵥ x_I i')

/-- Internal control stage cost
$\ell_3(u_{\mathcal{I}}) = \sum_{i \in \mathcal{I}} u_i^T R_i u_i$. -/
def reducedControlCost (R : ∀ k : Fin s, Matrix (Fin (m k)) (Fin (m k)) ℝ)
    (I : Finset (Fin s)) (u_I : ∀ k : Fin s, Fin (m k) → ℝ) : ℝ :=
  ∑ i ∈ I, dotProduct (u_I i) (R i *ᵥ u_I i)

/-- Reduced stage cost
$\ell_{\mathcal{I}}(x_{\mathcal{I}}, u_{\mathcal{I}}, x_{\mathcal{J}}) =
\ell_1(x_{\mathcal{I}}, x_{\mathcal{J}}) + \ell_2(x_{\mathcal{I}}) + \ell_3(u_{\mathcal{I}})$. -/
def reducedStageCost (Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ)
    (R : ∀ k : Fin s, Matrix (Fin (m k)) (Fin (m k)) ℝ) (I J : Finset (Fin s))
    (x_I : ∀ i : Fin s, Fin (n i) → ℝ) (u_I : ∀ k : Fin s, Fin (m k) → ℝ)
    (x_J : ∀ i : Fin s, Fin (n i) → ℝ) : ℝ :=
  reducedCrossCost Q I J x_I x_J + reducedStateCost Q I x_I + reducedControlCost R I u_I

/-- Infinite-horizon reduced objective $J_{\mathcal{I}}(x_{\mathcal{I}, 0}, u_{\mathcal{I}},
\hat{x}_{\mathcal{J}}) = \int_0^\infty \ell_{\mathcal{I}}(x_{\mathcal{I}}(t), u_{\mathcal{I}}(t),
\hat{x}_{\mathcal{J}}(t))\,dt \in \mathrm{EReal}$ (`⊤` when not Bochner integrable). -/
noncomputable def reducedTrajCost
    (Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ)
    (R : ∀ k : Fin s, Matrix (Fin (m k)) (Fin (m k)) ℝ) (I J : Finset (Fin s))
    (x_I : ℝ → ∀ i : Fin s, Fin (n i) → ℝ) (u_I : ℝ → ∀ k : Fin s, Fin (m k) → ℝ)
    (x_hat : ℝ → ∀ i : Fin s, Fin (n i) → ℝ) : EReal :=
  by
    classical
    exact if MeasureTheory.IntegrableOn
        (fun t ↦ reducedStageCost Q R I J (x_I t) (u_I t) (x_hat t)) (Set.Ici 0) then
      ((∫ t in Set.Ici (0 : ℝ), reducedStageCost Q R I J (x_I t) (u_I t) (x_hat t) : ℝ) : EReal)
    else
      ⊤

/-- Optimality of `(x_tilde_star, u_tilde_star)` for the reduced optimal control problem
`\eqref{eq:ocp_II}` on `I` given prescribed external trajectories `x_hat` on `J`. -/
def IsReducedOptimalProcess
    (f : ∀ i : Fin s, (Fin (n i) → ℝ) → (Fin (m i) → ℝ) → (Fin (n i) → ℝ))
    (U : ∀ i : Fin s, Set (Fin (m i) → ℝ))
    (Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ)
    (R : ∀ k : Fin s, Matrix (Fin (m k)) (Fin (m k)) ℝ) (I J : Finset (Fin s))
    (x₀ : ∀ i : Fin s, Fin (n i) → ℝ) (x_hat : ℝ → ∀ i : Fin s, Fin (n i) → ℝ)
    (x_tilde_star : ℝ → ∀ i : Fin s, Fin (n i) → ℝ)
    (u_tilde_star : ℝ → ∀ k : Fin s, Fin (m k) → ℝ) : Prop :=
  IsSubsysAdmissibleControl U I u_tilde_star ∧
    IsSubsysSetSol f I x₀ u_tilde_star x_tilde_star ∧
    ∀ u_I x_I, IsSubsysAdmissibleControl U I u_I → IsSubsysSetSol f I x₀ u_I x_I →
      reducedTrajCost Q R I J x_tilde_star u_tilde_star x_hat ≤
        reducedTrajCost Q R I J x_I u_I x_hat

section ReducedAPI

variable (Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ)
  (R : ∀ k : Fin s, Matrix (Fin (m k)) (Fin (m k)) ℝ) (I J : Finset (Fin s))

theorem reducedCrossCost_def (x_I x_J : ∀ i : Fin s, Fin (n i) → ℝ) :
    reducedCrossCost Q I J x_I x_J =
      ∑ j ∈ J, ∑ i ∈ I,
        (dotProduct (x_I i) (subblock Q i j *ᵥ x_J j) +
          dotProduct (x_J j) (subblock Q j i *ᵥ x_I i)) := rfl

theorem reducedStateCost_def (x_I : ∀ i : Fin s, Fin (n i) → ℝ) :
    reducedStateCost Q I x_I = ∑ i ∈ I, ∑ i' ∈ I, dotProduct (x_I i) (subblock Q i i' *ᵥ x_I i') :=
  rfl

theorem reducedControlCost_def (u_I : ∀ k : Fin s, Fin (m k) → ℝ) :
    reducedControlCost R I u_I = ∑ i ∈ I, dotProduct (u_I i) (R i *ᵥ u_I i) := rfl

theorem reducedStageCost_def (x_I : ∀ i : Fin s, Fin (n i) → ℝ)
    (u_I : ∀ k : Fin s, Fin (m k) → ℝ) (x_J : ∀ i : Fin s, Fin (n i) → ℝ) :
    reducedStageCost Q R I J x_I u_I x_J =
      reducedCrossCost Q I J x_I x_J + reducedStateCost Q I x_I + reducedControlCost R I u_I := rfl

@[simp, grind =] theorem reducedCrossCost_zero_left (x_J : ∀ i : Fin s, Fin (n i) → ℝ) :
    reducedCrossCost Q I J 0 x_J = 0 := by simp [reducedCrossCost]

@[simp, grind =] theorem reducedCrossCost_zero_right (x_I : ∀ i : Fin s, Fin (n i) → ℝ) :
    reducedCrossCost Q I J x_I 0 = 0 := by simp [reducedCrossCost]

@[simp, grind =] theorem reducedStateCost_zero : reducedStateCost Q I 0 = 0 := by
  simp [reducedStateCost]

@[simp, grind =] theorem reducedControlCost_zero : reducedControlCost R I 0 = 0 := by
  simp [reducedControlCost]

@[simp, grind =] theorem reducedStageCost_zero (x_J : ∀ i : Fin s, Fin (n i) → ℝ) :
    reducedStageCost Q R I J 0 0 x_J = 0 := by simp [reducedStageCost]

@[simp, grind =] theorem reducedTrajCost_zero (x_hat : ℝ → ∀ i : Fin s, Fin (n i) → ℝ) :
    reducedTrajCost Q R I J 0 0 x_hat = 0 := by
  classical
  simp [reducedTrajCost]

theorem reducedTrajCost_eq_of_integrableOn {x_I : ℝ → ∀ i : Fin s, Fin (n i) → ℝ}
    {u_I : ℝ → ∀ k : Fin s, Fin (m k) → ℝ} {x_hat : ℝ → ∀ i : Fin s, Fin (n i) → ℝ}
    (hint : MeasureTheory.IntegrableOn
      (fun t ↦ reducedStageCost Q R I J (x_I t) (u_I t) (x_hat t)) (Set.Ici 0)) :
    reducedTrajCost Q R I J x_I u_I x_hat =
      ((∫ t in Set.Ici (0 : ℝ),
        reducedStageCost Q R I J (x_I t) (u_I t) (x_hat t) : ℝ) : EReal) := by
  classical
  simp [reducedTrajCost, hint]

/-- $\ell_2(x_{\mathcal{I}}) = \ell(x_{\mathrm{ext}, \mathcal{I}}, 0)$. -/
theorem reducedStateCost_eq_stateCost_extendSubvec (x_I : ∀ i : Fin s, Fin (n i) → ℝ) :
    reducedStateCost Q I x_I = stateCost Q (extendSubvec n I x_I) :=
  (stateCost_extendSubvec Q I x_I).symm

/-- $\ell_3(u_{\mathcal{I}}) = \sum_{i \in \mathcal{I}} u_i^T R_i u_i =
\mathrm{controlCost}(R, u_{\mathrm{ext}, \mathcal{I}})$. -/
theorem reducedControlCost_eq_controlCost_extendSubvec (u_I : ∀ k : Fin s, Fin (m k) → ℝ) :
    reducedControlCost R I u_I = controlCost R (extendSubvec m I u_I) :=
  (controlCost_extendSubvec R I u_I).symm

/-- $\ell_1(x_{\mathcal{I}}, x_{\mathcal{J}}) = \tilde{x}^T Q \hat{x} + \hat{x}^T Q \tilde{x}$
where $\tilde{x}$ and $\hat{x}$ are the zero-extensions from $\mathcal{I}$ and $\mathcal{J}$. -/
theorem reducedCrossCost_eq_dotProduct_extendSubvec (x_I x_J : ∀ i : Fin s, Fin (n i) → ℝ) :
    reducedCrossCost Q I J x_I x_J =
      dotProduct (flatEquiv n (extendSubvec n I x_I))
        (Q *ᵥ flatEquiv n (extendSubvec n J x_J)) +
        dotProduct (flatEquiv n (extendSubvec n J x_J))
          (Q *ᵥ flatEquiv n (extendSubvec n I x_I)) := by
  rw [dotProduct_mulVec_flatEquiv_extendSubvec Q I J x_I x_J,
    dotProduct_mulVec_flatEquiv_extendSubvec Q J I x_J x_I, reducedCrossCost_def,
    Finset.sum_comm (s := I) (t := J), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]

/-- Exact stage-cost splitting `\eqref{eq:ell}` = `\ell_{\mathcal{I}} + \ell_{\mathcal{I}^c}`
whenever `I` and `J` are disjoint and every node at distance `1` from `I` belongs to `J`. -/
theorem stageCost_eq_reducedStageCost_add_compl (hdisj : Disjoint I J)
    (hconn : ∀ j : Fin s, graphDistToSet Q j I = 1 → j ∈ J)
    (x : ∀ i : Fin s, Fin (n i) → ℝ) (u : ∀ k : Fin s, Fin (m k) → ℝ) :
    stageCost Q R x u =
      reducedStageCost Q R I J x u x +
        stageCost Q R (extendSubvec n Iᶜ x) (extendSubvec m Iᶜ u) := by
  have hQ_zero_right : ∀ i ∈ I, ∀ j ∈ Iᶜ, j ∉ J → subblock Q i j = 0 := by
    intro i hi j hj hjJ
    have hjI : j ∉ I := Finset.mem_compl.mp hj
    have hd2 : 2 ≤ graphDistToSet Q j I :=
      two_le_graphDistToSet_of_notMem Q hjI fun h1 ↦ hjJ (hconn j h1)
    have hji : 2 ≤ graphDist Q j i := hd2.trans (graphDistToSet_le_of_mem Q j hi)
    exact (subblock_eq_zero_of_two_le_graphDist hji).2
  have hQ_zero_left : ∀ i ∈ Iᶜ, i ∉ J → ∀ j ∈ I, subblock Q i j = 0 := by
    intro i hi hiJ j hj
    have hiI : i ∉ I := Finset.mem_compl.mp hi
    have hd2 : 2 ≤ graphDistToSet Q i I :=
      two_le_graphDistToSet_of_notMem Q hiI fun h1 ↦ hiJ (hconn i h1)
    have hij : 2 ≤ graphDist Q i j := hd2.trans (graphDistToSet_le_of_mem Q i hj)
    exact (subblock_eq_zero_of_two_le_graphDist hij).1
  have hJ_sub : J ⊆ Iᶜ := Finset.subset_compl_iff_disjoint_left.mpr hdisj
  have h_row_I :
      (∑ i ∈ I, ∑ j : Fin s, dotProduct (x i) (subblock Q i j *ᵥ x j)) =
        (∑ i ∈ I, ∑ j ∈ I, dotProduct (x i) (subblock Q i j *ᵥ x j)) +
          ∑ i ∈ I, ∑ j ∈ J, dotProduct (x i) (subblock Q i j *ᵥ x j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.sum_add_sum_compl I (fun j ↦ dotProduct (x i) (subblock Q i j *ᵥ x j))]
    congr 1
    rw [← Finset.sum_subset hJ_sub]
    intro j hj hjJ
    rw [hQ_zero_right i hi j hj hjJ]; simp
  have h_row_Ic :
      (∑ i ∈ Iᶜ, ∑ j : Fin s, dotProduct (x i) (subblock Q i j *ᵥ x j)) =
        (∑ j ∈ J, ∑ i ∈ I, dotProduct (x j) (subblock Q j i *ᵥ x i)) +
          ∑ i ∈ Iᶜ, ∑ j ∈ Iᶜ, dotProduct (x i) (subblock Q i j *ᵥ x j) := by
    have h1 :
        (∑ i ∈ Iᶜ, ∑ j : Fin s, dotProduct (x i) (subblock Q i j *ᵥ x j)) =
          (∑ i ∈ Iᶜ, ∑ j ∈ I, dotProduct (x i) (subblock Q i j *ᵥ x j)) +
            ∑ i ∈ Iᶜ, ∑ j ∈ Iᶜ, dotProduct (x i) (subblock Q i j *ᵥ x j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_sum_compl I (fun j ↦ dotProduct (x i) (subblock Q i j *ᵥ x j))]
    rw [h1]
    congr 1
    rw [← Finset.sum_subset hJ_sub]
    intro i hi hiJ
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [hQ_zero_left i hi hiJ j hj]; simp
  have hstate :
      stateCost Q x =
        reducedCrossCost Q I J x x + reducedStateCost Q I x +
          stateCost Q (extendSubvec n Iᶜ x) := by
    rw [stateCost_eq_sum_subblock, ← Finset.sum_add_sum_compl I, h_row_I, h_row_Ic,
      stateCost_extendSubvec, reducedCrossCost_def, reducedStateCost_def,
      Finset.sum_comm (s := I) (t := J)]
    simp_rw [Finset.sum_add_distrib]
    ring
  have hctrl :
      controlCost R u = reducedControlCost R I u + controlCost R (extendSubvec m Iᶜ u) := by
    rw [controlCost_def, ← Finset.sum_add_sum_compl I, reducedControlCost_def,
      controlCost_extendSubvec]
  rw [stageCost_def, hstate, hctrl, reducedStageCost_def, stageCost_def]
  ring

end ReducedAPI

/-! ### 3. Propagation of Boundary Perturbations (Lemma 2) -/

/-- **Lemma 2 (`\label{lemma:pertprop}`)**:
Let `I, J : Finset (Fin s)` be disjoint and `x₀` vanish on `I`. For fixed measurable `x_hat` with
finite $L_2([0, \infty))$ norm on `J`, any optimal trajectory `x_tilde_star` of the reduced optimal
control problem `\eqref{eq:ocp_II}` satisfies
`‖x_tilde_star_I‖_{L_2} ≤ (2 * M_Q / μ) * ‖x_hat_J‖_{L_2}`. -/
theorem l2SubvecNorm_le_of_isReducedOptimalProcess
    {f : ∀ i : Fin s, (Fin (n i) → ℝ) → (Fin (m i) → ℝ) → (Fin (n i) → ℝ)}
    {U : ∀ i : Fin s, Set (Fin (m i) → ℝ)}
    {Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ}
    {R : ∀ k : Fin s, Matrix (Fin (m k)) (Fin (m k)) ℝ}
    {I J : Finset (Fin s)}
    {mu M_Q : ℝ}
    (hmu : 0 < mu) (hMQ : 0 < M_Q)
    (hf : ∀ i ∈ I, f i 0 0 = 0)
    (hU : ∀ i ∈ I, (0 : Fin (m i) → ℝ) ∈ U i)
    (hQ_low : ∀ x, mu * (aggNorm (fun i ↦ euclideanSubsysNorm (n i)) x) ^ 2 ≤ stateCost Q x)
    (hQ_op : ∀ x,
      aggNorm (fun i ↦ euclideanSubsysNorm (n i)) ((flatEquiv n).symm (Q *ᵥ flatEquiv n x)) ≤
        M_Q * aggNorm (fun i ↦ euclideanSubsysNorm (n i)) x)
    (hR_psd : ∀ k ∈ I, (R k).PosSemidef)
    {x₀ : ∀ i : Fin s, Fin (n i) → ℝ} (hx₀ : ∀ i ∈ I, x₀ i = 0)
    {x_hat : ℝ → ∀ i : Fin s, Fin (n i) → ℝ}
    (hx_hat_meas : ∀ j ∈ J, MeasureTheory.AEStronglyMeasurable (fun t ↦ x_hat t j)
      (MeasureTheory.volume.restrict (Set.Ici 0)))
    (hx_hat_fin : l2SubvecENNormSq (fun i ↦ euclideanSubsysNorm (n i)) J x_hat ≠ ⊤)
    {x_tilde_star : ℝ → ∀ i : Fin s, Fin (n i) → ℝ}
    {u_tilde_star : ℝ → ∀ k : Fin s, Fin (m k) → ℝ}
    (hopt : IsReducedOptimalProcess f U Q R I J x₀ x_hat x_tilde_star u_tilde_star) :
    l2SubvecENNormSq (fun i ↦ euclideanSubsysNorm (n i)) I x_tilde_star ≠ ⊤ ∧
      l2SubvecNorm (fun i ↦ euclideanSubsysNorm (n i)) I x_tilde_star ≤
        (2 * M_Q / mu) * l2SubvecNorm (fun i ↦ euclideanSubsysNorm (n i)) J x_hat := by
  let normX := fun i : Fin s ↦ euclideanSubsysNorm (n i)
  have hsol0 : IsSubsysSetSol f I x₀ 0 0 := fun i hi ↦ by
    rw [hx₀ i hi]; exact isSubsysSol_zero (hf i hi)
  have hcost_le0 : reducedTrajCost Q R I J x_tilde_star u_tilde_star x_hat ≤ 0 := by
    calc
      reducedTrajCost Q R I J x_tilde_star u_tilde_star x_hat
        ≤ reducedTrajCost Q R I J 0 0 x_hat :=
          hopt.2.2 0 0 (isSubsysAdmissibleControl_zero hU) hsol0
      _ = 0 := reducedTrajCost_zero Q R I J x_hat
  have hint_stage : MeasureTheory.IntegrableOn
      (fun t ↦ reducedStageCost Q R I J (x_tilde_star t) (u_tilde_star t) (x_hat t))
      (Set.Ici 0) := by
    classical
    by_contra hnot
    simp [reducedTrajCost, hnot] at hcost_le0
  have h_int_stage_le :
      (∫ t in Set.Ici (0 : ℝ),
        reducedStageCost Q R I J (x_tilde_star t) (u_tilde_star t) (x_hat t)) ≤ 0 := by
    rw [reducedTrajCost_eq_of_integrableOn Q R I J hint_stage] at hcost_le0
    exact EReal.coe_nonpos.mp hcost_le0
  have h_pt : ∀ t : ℝ,
      (mu / 2) * (subvecNorm normX I (x_tilde_star t)) ^ 2 ≤
        reducedStageCost Q R I J (x_tilde_star t) (u_tilde_star t) (x_hat t) +
          (2 * M_Q ^ 2 / mu) * (subvecNorm normX J (x_hat t)) ^ 2 := by
    intro t
    let a := subvecNorm normX I (x_tilde_star t)
    let b := subvecNorm normX J (x_hat t)
    have ha_nn : 0 ≤ a := subvecNorm_nonneg normX I _
    have hb_nn : 0 ≤ b := subvecNorm_nonneg normX J _
    have h_l2 : mu * a ^ 2 ≤ reducedStateCost Q I (x_tilde_star t) := by
      have h1 := hQ_low (extendSubvec n I (x_tilde_star t))
      rwa [aggNorm_extendSubvec, ← reducedStateCost_eq_stateCost_extendSubvec] at h1
    have h_l1 : -2 * M_Q * a * b ≤ reducedCrossCost Q I J (x_tilde_star t) (x_hat t) := by
      rw [reducedCrossCost_eq_dotProduct_extendSubvec]
      have hcs1 := abs_dotProduct_mulVec_le_of_euclidean_opNorm hQ_op
        (extendSubvec n I (x_tilde_star t)) (extendSubvec n J (x_hat t))
      have hcs2 := abs_dotProduct_mulVec_le_of_euclidean_opNorm hQ_op
        (extendSubvec n J (x_hat t)) (extendSubvec n I (x_tilde_star t))
      simp only [aggNorm_extendSubvec] at hcs1 hcs2
      have hb1 : -dotProduct (flatEquiv n (extendSubvec n I (x_tilde_star t)))
          (Q *ᵥ flatEquiv n (extendSubvec n J (x_hat t))) ≤ M_Q * a * b :=
        (neg_le_abs _).trans hcs1
      have hb2 : -dotProduct (flatEquiv n (extendSubvec n J (x_hat t)))
          (Q *ᵥ flatEquiv n (extendSubvec n I (x_tilde_star t))) ≤ M_Q * b * a :=
        (neg_le_abs _).trans hcs2
      linarith [show M_Q * b * a = M_Q * a * b by ring]
    have h_l3 : 0 ≤ reducedControlCost R I (u_tilde_star t) :=
      Finset.sum_nonneg fun k hk ↦ by simpa using (hR_psd k hk).dotProduct_mulVec_nonneg _
    have h_young : 0 ≤ (mu / 2) * a ^ 2 - 2 * M_Q * a * b + (2 * M_Q ^ 2 / mu) * b ^ 2 := by
      have hsq : 0 ≤ ((mu / 2) * a - M_Q * b) ^ 2 := sq_nonneg _
      have h_id : (mu / 2) * ((mu / 2) * a ^ 2 - 2 * M_Q * a * b + (2 * M_Q ^ 2 / mu) * b ^ 2) =
          ((mu / 2) * a - M_Q * b) ^ 2 := by field_simp [hmu.ne']; ring
      nlinarith
    rw [reducedStageCost_def]
    linarith
  have hint_J := integrableOn_subvecNorm_sq_of_ne_top normX hx_hat_meas hx_hat_fin
  have h_tilde_meas : ∀ i ∈ I,
      MeasureTheory.AEStronglyMeasurable (fun t ↦ x_tilde_star t i)
        (MeasureTheory.volume.restrict (Set.Ici 0)) :=
    fun i hi ↦ (hopt.2.1 i hi).aestronglyMeasurable
  have hint_lhs : MeasureTheory.IntegrableOn
      (fun t ↦ (mu / 2) * (subvecNorm normX I (x_tilde_star t)) ^ 2) (Set.Ici 0) := by
    refine (hint_stage.add (hint_J.const_mul (2 * M_Q ^ 2 / mu))).mono'
      (((aestronglyMeasurable_subvecNorm normX h_tilde_meas).pow 2).const_mul (mu / 2))
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
    exact h_pt t
  have hint_I : MeasureTheory.IntegrableOn
      (fun t ↦ (subvecNorm normX I (x_tilde_star t)) ^ 2) (Set.Ici 0) :=
    MeasureTheory.IntegrableOn.congr_fun (hint_lhs.const_mul (2 / mu))
      (fun t _ ↦ by field_simp [hmu.ne']) measurableSet_Ici
  obtain ⟨hl2_I_ne_top, hI_sq_eq⟩ := l2SubvecNorm_eq_sqrt_integral normX hint_I
  obtain ⟨_, hJ_sq_eq⟩ := l2SubvecNorm_eq_sqrt_integral normX hint_J
  have hint_rhs : MeasureTheory.IntegrableOn
      (fun t ↦ reducedStageCost Q R I J (x_tilde_star t) (u_tilde_star t) (x_hat t) +
        (2 * M_Q ^ 2 / mu) * (subvecNorm normX J (x_hat t)) ^ 2) (Set.Ici 0) :=
    MeasureTheory.Integrable.add hint_stage (hint_J.const_mul (2 * M_Q ^ 2 / mu))
  have h_int_ineq :
      (mu / 2) * (l2SubvecNorm normX I x_tilde_star) ^ 2 ≤
        (2 * M_Q ^ 2 / mu) * (l2SubvecNorm normX J x_hat) ^ 2 := by
    rw [hI_sq_eq, hJ_sq_eq, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_const_mul]
    calc
      (∫ t in Set.Ici (0 : ℝ), (mu / 2) * (subvecNorm normX I (x_tilde_star t)) ^ 2)
        ≤ ∫ t in Set.Ici (0 : ℝ),
            (reducedStageCost Q R I J (x_tilde_star t) (u_tilde_star t) (x_hat t) +
              (2 * M_Q ^ 2 / mu) * (subvecNorm normX J (x_hat t)) ^ 2) :=
          MeasureTheory.integral_mono hint_lhs hint_rhs h_pt
      _ = (∫ t in Set.Ici (0 : ℝ),
            reducedStageCost Q R I J (x_tilde_star t) (u_tilde_star t) (x_hat t)) +
          ∫ t in Set.Ici (0 : ℝ),
            (2 * M_Q ^ 2 / mu) * (subvecNorm normX J (x_hat t)) ^ 2 :=
          MeasureTheory.integral_add hint_stage (hint_J.const_mul (2 * M_Q ^ 2 / mu))
      _ ≤ ∫ t in Set.Ici (0 : ℝ),
            (2 * M_Q ^ 2 / mu) * (subvecNorm normX J (x_hat t)) ^ 2 := by linarith
  have hl2_sq :
      (l2SubvecNorm normX I x_tilde_star) ^ 2 ≤
        ((2 * M_Q / mu) * l2SubvecNorm normX J x_hat) ^ 2 := by
    rw [mul_pow]
    have hdiv :
        (l2SubvecNorm normX I x_tilde_star) ^ 2 ≤
          ((2 * M_Q ^ 2 / mu) * (l2SubvecNorm normX J x_hat) ^ 2) / (mu / 2) :=
      (le_div_iff₀' (by positivity)).mpr h_int_ineq
    calc
      (l2SubvecNorm normX I x_tilde_star) ^ 2
        ≤ ((2 * M_Q ^ 2 / mu) * (l2SubvecNorm normX J x_hat) ^ 2) / (mu / 2) := hdiv
      _ = (2 * M_Q / mu) ^ 2 * (l2SubvecNorm normX J x_hat) ^ 2 := by
          field_simp [hmu.ne']
  refine ⟨hl2_I_ne_top, ?_⟩
  nlinarith [l2SubvecNorm_nonneg normX I x_tilde_star,
    mul_nonneg (by positivity : 0 ≤ 2 * M_Q / mu) (l2SubvecNorm_nonneg normX J x_hat)]

/-! ### 4. Optimality of Restricted Trajectories on Graph-Separated Subsets (Lemma 3) -/

private lemma reducedCost_spl_identity
    {Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ}
    {R : ∀ k : Fin s, Matrix (Fin (m k)) (Fin (m k)) ℝ}
    {I J : Finset (Fin s)}
    {M_Q : ℝ} (hMQ : 0 ≤ M_Q) (hQ_psd : Q.PosSemidef)
    (hQ_op : ∀ x,
      aggNorm (fun i ↦ euclideanSubsysNorm (n i)) ((flatEquiv n).symm (Q *ᵥ flatEquiv n x)) ≤
        M_Q * aggNorm (fun i ↦ euclideanSubsysNorm (n i)) x)
    (hR_psd : ∀ k : Fin s, (R k).PosSemidef)
    (hdisj : Disjoint I J)
    (hconn : ∀ j : Fin s, graphDistToSet Q j I = 1 → j ∈ J)
    {x_star : ℝ → ∀ i : Fin s, Fin (n i) → ℝ} {u_star : ℝ → ∀ k : Fin s, Fin (m k) → ℝ}
    (hu_star_meas : ∀ k : Fin s, MeasureTheory.AEStronglyMeasurable (fun t ↦ u_star t k)
      (MeasureTheory.volume.restrict (Set.Ici 0)))
    (hx_star_sub_meas : ∀ i : Fin s, MeasureTheory.AEStronglyMeasurable (fun t ↦ x_star t i)
      (MeasureTheory.volume.restrict (Set.Ici 0)))
    (htraj_fin : trajCost Q R x_star u_star ≠ ⊤)
    (hl2_fin : l2AggENNormSq (fun i ↦ euclideanSubsysNorm (n i)) x_star ≠ ⊤) :
    let rem : ℝ → ℝ :=
      fun t ↦ stageCost Q R (extendSubvec n Iᶜ (x_star t)) (extendSubvec m Iᶜ (u_star t))
    MeasureTheory.IntegrableOn (fun t ↦ stageCost Q R (x_star t) (u_star t)) (Set.Ici 0) ∧
      MeasureTheory.IntegrableOn rem (Set.Ici 0) ∧
      MeasureTheory.IntegrableOn
        (fun t ↦ reducedStageCost Q R I J (x_star t) (u_star t) (x_star t)) (Set.Ici 0) ∧
      (∀ t : ℝ,
        reducedStageCost Q R I J (x_star t) (u_star t) (x_star t) =
          stageCost Q R (x_star t) (u_star t) - rem t) ∧
      ∀ (x_I : ℝ → ∀ i : Fin s, Fin (n i) → ℝ) (u_I : ℝ → ∀ k : Fin s, Fin (m k) → ℝ) (t : ℝ),
        stageCost Q R (spliceSubvec n I (x_I t) (x_star t))
          (spliceSubvec m I (u_I t) (u_star t)) =
          reducedStageCost Q R I J (x_I t) (u_I t) (x_star t) + rem t := by
  intro rem
  let normX := fun i : Fin s ↦ euclideanSubsysNorm (n i)
  have hrem_nonneg : ∀ t : ℝ, 0 ≤ rem t := fun t ↦
    add_nonneg (stateCost_nonneg_of_posSemidef hQ_psd _) (controlCost_nonneg_of_posSemidef hR_psd _)
  have hstage_star_nonneg : ∀ t : ℝ, 0 ≤ stageCost Q R (x_star t) (u_star t) := fun t ↦
    add_nonneg (stateCost_nonneg_of_posSemidef hQ_psd _) (controlCost_nonneg_of_posSemidef hR_psd _)
  have hstage_star_meas :
      MeasureTheory.AEStronglyMeasurable (fun t ↦ stageCost Q R (x_star t) (u_star t))
        (MeasureTheory.volume.restrict (Set.Ici 0)) := by
    simp only [stageCost_def, stateCost_eq_sum_subblock, controlCost_def, dotProduct]
    fun_prop
  have hstage_star_int :
      MeasureTheory.IntegrableOn (fun t ↦ stageCost Q R (x_star t) (u_star t)) (Set.Ici 0) := by
    refine ⟨hstage_star_meas, ?_⟩
    rw [MeasureTheory.hasFiniteIntegral_iff_eNorm]
    have h_en :
        (∫⁻ t in Set.Ici (0 : ℝ), ‖stageCost Q R (x_star t) (u_star t)‖ₑ) =
          trajCost Q R x_star u_star :=
      MeasureTheory.lintegral_congr fun t ↦ Real.eNorm_eq_ofReal (hstage_star_nonneg t)
    exact h_en.symm ▸ htraj_fin.lt_top
  have hrem_meas :
      MeasureTheory.AEStronglyMeasurable rem (MeasureTheory.volume.restrict (Set.Ici 0)) := by
    simp only [rem, stageCost_def, stateCost_extendSubvec, controlCost_extendSubvec, dotProduct]
    fun_prop
  have hx_sq_int :
      MeasureTheory.IntegrableOn (fun t ↦ M_Q * (aggNorm normX (x_star t)) ^ 2) (Set.Ici 0) :=
    (integrableOn_subvecNorm_sq_of_ne_top normX
      (fun i _ ↦ hx_star_sub_meas i) hl2_fin).const_mul M_Q
  have hrem_int : MeasureTheory.IntegrableOn rem (Set.Ici 0) := by
    refine (hx_sq_int.add hstage_star_int).mono' hrem_meas
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (hrem_nonneg t)]
    have hq :
        stateCost Q (extendSubvec n Iᶜ (x_star t)) ≤ M_Q * (aggNorm normX (x_star t)) ^ 2 := by
      calc
        stateCost Q (extendSubvec n Iᶜ (x_star t))
          ≤ M_Q * (aggNorm normX (extendSubvec n Iᶜ (x_star t))) ^ 2 :=
            stateCost_le_of_euclidean_opNorm hQ_op _
        _ = M_Q * (subvecNorm normX Iᶜ (x_star t)) ^ 2 := by rw [aggNorm_extendSubvec]
        _ ≤ M_Q * (aggNorm normX (x_star t)) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (subvecNorm_nonneg normX Iᶜ _)
                (subvecNorm_mono normX (Finset.subset_univ Iᶜ) _) 2) hMQ
    have hc : controlCost R (extendSubvec m Iᶜ (u_star t)) ≤
        stageCost Q R (x_star t) (u_star t) := by
      calc
        controlCost R (extendSubvec m Iᶜ (u_star t))
          ≤ controlCost R (u_star t) := by
            rw [controlCost_extendSubvec, controlCost_def]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Iᶜ) fun k _ _ ↦ by
              simpa using (hR_psd k).dotProduct_mulVec_nonneg _
        _ ≤ stageCost Q R (x_star t) (u_star t) :=
            le_add_of_nonneg_left (stateCost_nonneg_of_posSemidef hQ_psd _)
    dsimp [rem]; rw [stageCost_def]; linarith
  have hstar_red_eq : ∀ t : ℝ,
      reducedStageCost Q R I J (x_star t) (u_star t) (x_star t) =
        stageCost Q R (x_star t) (u_star t) - rem t := fun t ↦ by
    linarith [stageCost_eq_reducedStageCost_add_compl Q R I J hdisj hconn (x_star t) (u_star t)]
  have hstar_red_int :
      MeasureTheory.IntegrableOn
        (fun t ↦ reducedStageCost Q R I J (x_star t) (u_star t) (x_star t)) (Set.Ici 0) :=
    (hstage_star_int.sub hrem_int).congr_fun (fun t _ ↦ (hstar_red_eq t).symm) measurableSet_Ici
  refine ⟨hstage_star_int, hrem_int, hstar_red_int, hstar_red_eq, fun x_I u_I t ↦ ?_⟩
  let x_spl := spliceSubvec n I (x_I t) (x_star t)
  let u_spl := spliceSubvec m I (u_I t) (u_star t)
  have hsplit := stageCost_eq_reducedStageCost_add_compl Q R I J hdisj hconn x_spl u_spl
  have hred_congr :
      reducedStageCost Q R I J x_spl u_spl x_spl =
        reducedStageCost Q R I J (x_I t) (u_I t) (x_star t) := by
    simp only [reducedStageCost_def, reducedCrossCost_def, reducedStateCost_def,
      reducedControlCost_def]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i hi ↦ ?_
        have hjI : j ∉ I := Finset.disjoint_right.mp hdisj hj
        simp [x_spl, hi, hjI]
      · refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun i' hi' ↦ ?_
        simp [x_spl, hi, hi']
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [u_spl, hi]
  have hrem_congr :
      stageCost Q R (extendSubvec n Iᶜ x_spl) (extendSubvec m Iᶜ u_spl) = rem t := by
    have hx_ext : extendSubvec n Iᶜ x_spl = extendSubvec n Iᶜ (x_star t) := by
      ext i a; by_cases hi : i ∈ I
      · have hic : i ∉ Iᶜ := Finset.notMem_compl.mpr hi
        simp [hic]
      · have hic : i ∈ Iᶜ := Finset.mem_compl.mpr hi
        simp [x_spl, hi, hic]
    have hu_ext : extendSubvec m Iᶜ u_spl = extendSubvec m Iᶜ (u_star t) := by
      ext i a; by_cases hi : i ∈ I
      · have hic : i ∉ Iᶜ := Finset.notMem_compl.mpr hi
        simp [hic]
      · have hic : i ∈ Iᶜ := Finset.mem_compl.mpr hi
        simp [u_spl, hi, hic]
    dsimp [rem]; rw [hx_ext, hu_ext]
  rw [hsplit, hred_congr, hrem_congr]

/-- **Lemma 3 (`\label{lem:optpert}`, `\label{eq:II_JJ_connection}`)**:
If `(x_star, u_star)` is globally optimal with finite cost and finite $L_2$-norm, `I` and `J` are
disjoint index sets such that every node `j` at graph distance `1` from `I` belongs to `J`, then
`(x_star, u_star)` is optimal for the reduced OCP `\eqref{eq:ocp_II}` with prescribed boundary
trajectory `x_hat = x_star`. -/
theorem isReducedOptimalProcess_of_isOptimalProcess
    {f : ∀ i : Fin s, (Fin (n i) → ℝ) → (Fin (m i) → ℝ) → (Fin (n i) → ℝ)}
    {U : ∀ i : Fin s, Set (Fin (m i) → ℝ)}
    {Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ}
    {R : ∀ k : Fin s, Matrix (Fin (m k)) (Fin (m k)) ℝ}
    {I J : Finset (Fin s)}
    {M_Q : ℝ}
    (hMQ : 0 ≤ M_Q)
    (hQ_psd : Q.PosSemidef)
    (hQ_op : ∀ x,
      aggNorm (fun i ↦ euclideanSubsysNorm (n i)) ((flatEquiv n).symm (Q *ᵥ flatEquiv n x)) ≤
        M_Q * aggNorm (fun i ↦ euclideanSubsysNorm (n i)) x)
    (hR_psd : ∀ k : Fin s, (R k).PosSemidef)
    (hdisj : Disjoint I J)
    (hconn : ∀ j : Fin s, graphDistToSet Q j I = 1 → j ∈ J)
    {x₀ : ∀ i : Fin s, Fin (n i) → ℝ}
    {x_star : ℝ → ∀ i : Fin s, Fin (n i) → ℝ} {u_star : ℝ → ∀ k : Fin s, Fin (m k) → ℝ}
    (hopt : IsOptimalProcess f U Q R x₀ x_star u_star)
    (htraj_fin : trajCost Q R x_star u_star ≠ ⊤)
    (hl2_fin : l2AggENNormSq (fun i ↦ euclideanSubsysNorm (n i)) x_star ≠ ⊤) :
    IsReducedOptimalProcess f U Q R I J x₀ x_star x_star u_star := by
  obtain ⟨hstage_star_int, hrem_int, hstar_red_int, hstar_red_eq, hspl_stage⟩ :=
    reducedCost_spl_identity hMQ hQ_psd hQ_op hR_psd hdisj hconn
      hopt.1.aestronglyMeasurable (fun i ↦ (hopt.2.1 i).aestronglyMeasurable) htraj_fin hl2_fin
  refine ⟨hopt.1.subsys I, hopt.2.1.subsysSet I, fun u_I x_I hu_I hx_I ↦ ?_⟩
  classical
  by_cases hcomp_int : MeasureTheory.IntegrableOn
      (fun t ↦ reducedStageCost Q R I J (x_I t) (u_I t) (x_star t)) (Set.Ici 0)
  · rw [reducedTrajCost_eq_of_integrableOn Q R I J hstar_red_int,
      reducedTrajCost_eq_of_integrableOn Q R I J hcomp_int, EReal.coe_le_coe_iff]
    let x_spl : ℝ → ∀ i : Fin s, Fin (n i) → ℝ := fun t ↦ spliceSubvec n I (x_I t) (x_star t)
    let u_spl : ℝ → ∀ k : Fin s, Fin (m k) → ℝ := fun t ↦ spliceSubvec m I (u_I t) (u_star t)
    have hspl_int :
        MeasureTheory.IntegrableOn (fun t ↦ stageCost Q R (x_spl t) (u_spl t)) (Set.Ici 0) :=
      (hcomp_int.add hrem_int).congr_fun
        (fun t _ ↦ (hspl_stage x_I u_I t).symm) measurableSet_Ici
    have hspl_nonneg : ∀ t : ℝ, 0 ≤ stageCost Q R (x_spl t) (u_spl t) := fun t ↦
      add_nonneg (stateCost_nonneg_of_posSemidef hQ_psd _)
        (controlCost_nonneg_of_posSemidef hR_psd _)
    have h_opt_le := hopt.2.2 u_spl x_spl
      (isAdmissibleControl_spliceSubvec hu_I hopt.1) (isSystemSol_spliceSubvec hx_I hopt.2.1)
    have h_ofReal_star :
        ENNReal.ofReal (∫ t in Set.Ici (0 : ℝ), stageCost Q R (x_star t) (u_star t)) =
          trajCost Q R x_star u_star :=
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hstage_star_int
        (Filter.Eventually.of_forall fun t ↦
          add_nonneg (stateCost_nonneg_of_posSemidef hQ_psd _)
            (controlCost_nonneg_of_posSemidef hR_psd _))
    have h_ofReal_spl :
        ENNReal.ofReal (∫ t in Set.Ici (0 : ℝ), stageCost Q R (x_spl t) (u_spl t)) =
          trajCost Q R x_spl u_spl :=
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hspl_int
        (Filter.Eventually.of_forall hspl_nonneg)
    rw [← h_ofReal_star, ← h_ofReal_spl,
      ENNReal.ofReal_le_ofReal_iff (MeasureTheory.integral_nonneg hspl_nonneg)] at h_opt_le
    have h_int_star :
        (∫ t in Set.Ici (0 : ℝ),
          reducedStageCost Q R I J (x_star t) (u_star t) (x_star t)) =
        (∫ t in Set.Ici (0 : ℝ), stageCost Q R (x_star t) (u_star t)) -
          ∫ t in Set.Ici (0 : ℝ),
            stageCost Q R (extendSubvec n Iᶜ (x_star t)) (extendSubvec m Iᶜ (u_star t)) := by
      rw [← MeasureTheory.integral_sub hstage_star_int hrem_int]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun t _ ↦ hstar_red_eq t
    have h_int_spl :
        (∫ t in Set.Ici (0 : ℝ), stageCost Q R (x_spl t) (u_spl t)) =
        (∫ t in Set.Ici (0 : ℝ), reducedStageCost Q R I J (x_I t) (u_I t) (x_star t)) +
          ∫ t in Set.Ici (0 : ℝ),
            stageCost Q R (extendSubvec n Iᶜ (x_star t)) (extendSubvec m Iᶜ (u_star t)) := by
      rw [← MeasureTheory.integral_add hcomp_int hrem_int]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun t _ ↦ hspl_stage x_I u_I t
    linarith
  · simp [reducedTrajCost, hcomp_int]

/-- **Lemma 3 (`\label{lem:optpert}`, Footnote 1 converse)**:
Conversely, if `(x_tilde_star, u_tilde_star)` is optimal for the reduced OCP `\eqref{eq:ocp_II}`
with `x_hat = x_star`, then splicing `(x_tilde_star, u_tilde_star)` on `I` with `(x_star, u_star)`
on `Iᶜ` produces a globally optimal process whose components on `I` coincide with `x_tilde_star`. -/
theorem isOptimalProcess_spliceSubvec_of_isReducedOptimalProcess
    {f : ∀ i : Fin s, (Fin (n i) → ℝ) → (Fin (m i) → ℝ) → (Fin (n i) → ℝ)}
    {U : ∀ i : Fin s, Set (Fin (m i) → ℝ)}
    {Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ}
    {R : ∀ k : Fin s, Matrix (Fin (m k)) (Fin (m k)) ℝ}
    {I J : Finset (Fin s)}
    {M_Q : ℝ}
    (hMQ : 0 ≤ M_Q)
    (hQ_psd : Q.PosSemidef)
    (hQ_op : ∀ x,
      aggNorm (fun i ↦ euclideanSubsysNorm (n i)) ((flatEquiv n).symm (Q *ᵥ flatEquiv n x)) ≤
        M_Q * aggNorm (fun i ↦ euclideanSubsysNorm (n i)) x)
    (hR_psd : ∀ k : Fin s, (R k).PosSemidef)
    (hdisj : Disjoint I J)
    (hconn : ∀ j : Fin s, graphDistToSet Q j I = 1 → j ∈ J)
    {x₀ : ∀ i : Fin s, Fin (n i) → ℝ}
    {x_star : ℝ → ∀ i : Fin s, Fin (n i) → ℝ} {u_star : ℝ → ∀ k : Fin s, Fin (m k) → ℝ}
    (hopt : IsOptimalProcess f U Q R x₀ x_star u_star)
    (htraj_fin : trajCost Q R x_star u_star ≠ ⊤)
    (hl2_fin : l2AggENNormSq (fun i ↦ euclideanSubsysNorm (n i)) x_star ≠ ⊤)
    {x_tilde_star : ℝ → ∀ i : Fin s, Fin (n i) → ℝ}
    {u_tilde_star : ℝ → ∀ k : Fin s, Fin (m k) → ℝ}
    (hred_opt : IsReducedOptimalProcess f U Q R I J x₀ x_star x_tilde_star u_tilde_star) :
    IsOptimalProcess f U Q R x₀
      (fun t ↦ spliceSubvec n I (x_tilde_star t) (x_star t))
      (fun t ↦ spliceSubvec m I (u_tilde_star t) (u_star t)) := by
  obtain ⟨hstage_star_int, hrem_int, hstar_red_int, hstar_red_eq, hspl_stage⟩ :=
    reducedCost_spl_identity hMQ hQ_psd hQ_op hR_psd hdisj hconn
      hopt.1.aestronglyMeasurable (fun i ↦ (hopt.2.1 i).aestronglyMeasurable) htraj_fin hl2_fin
  have hstar_red := isReducedOptimalProcess_of_isOptimalProcess hMQ hQ_psd hQ_op hR_psd
    hdisj hconn hopt htraj_fin hl2_fin
  have hle_red :
      reducedTrajCost Q R I J x_tilde_star u_tilde_star x_star ≤
        reducedTrajCost Q R I J x_star u_star x_star :=
    hred_opt.2.2 (fun t ↦ u_star t) (fun t ↦ x_star t) hstar_red.1 hstar_red.2.1
  classical
  have htilde_int :
      MeasureTheory.IntegrableOn
        (fun t ↦ reducedStageCost Q R I J (x_tilde_star t) (u_tilde_star t) (x_star t))
        (Set.Ici 0) := by
    by_contra hnot
    rw [reducedTrajCost_eq_of_integrableOn Q R I J hstar_red_int] at hle_red
    simp [reducedTrajCost, hnot] at hle_red
  rw [reducedTrajCost_eq_of_integrableOn Q R I J htilde_int,
    reducedTrajCost_eq_of_integrableOn Q R I J hstar_red_int, EReal.coe_le_coe_iff] at hle_red
  let x_spl : ℝ → ∀ i : Fin s, Fin (n i) → ℝ :=
    fun t ↦ spliceSubvec n I (x_tilde_star t) (x_star t)
  let u_spl : ℝ → ∀ k : Fin s, Fin (m k) → ℝ :=
    fun t ↦ spliceSubvec m I (u_tilde_star t) (u_star t)
  have hspl_int :
      MeasureTheory.IntegrableOn (fun t ↦ stageCost Q R (x_spl t) (u_spl t)) (Set.Ici 0) :=
    (htilde_int.add hrem_int).congr_fun
      (fun t _ ↦ (hspl_stage x_tilde_star u_tilde_star t).symm) measurableSet_Ici
  have hspl_nonneg : ∀ t : ℝ, 0 ≤ stageCost Q R (x_spl t) (u_spl t) := fun t ↦
    add_nonneg (stateCost_nonneg_of_posSemidef hQ_psd _)
      (controlCost_nonneg_of_posSemidef hR_psd _)
  have h_int_star :
      (∫ t in Set.Ici (0 : ℝ),
        reducedStageCost Q R I J (x_star t) (u_star t) (x_star t)) =
      (∫ t in Set.Ici (0 : ℝ), stageCost Q R (x_star t) (u_star t)) -
        ∫ t in Set.Ici (0 : ℝ),
          stageCost Q R (extendSubvec n Iᶜ (x_star t)) (extendSubvec m Iᶜ (u_star t)) := by
    rw [← MeasureTheory.integral_sub hstage_star_int hrem_int]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun t _ ↦ hstar_red_eq t
  have h_int_spl :
      (∫ t in Set.Ici (0 : ℝ), stageCost Q R (x_spl t) (u_spl t)) =
      (∫ t in Set.Ici (0 : ℝ),
        reducedStageCost Q R I J (x_tilde_star t) (u_tilde_star t) (x_star t)) +
        ∫ t in Set.Ici (0 : ℝ),
          stageCost Q R (extendSubvec n Iᶜ (x_star t)) (extendSubvec m Iᶜ (u_star t)) := by
    rw [← MeasureTheory.integral_add htilde_int hrem_int]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun t _ ↦
      hspl_stage x_tilde_star u_tilde_star t
  have h_cost_spl_le : trajCost Q R x_spl u_spl ≤ trajCost Q R x_star u_star := by
    rw [trajCost_def, trajCost_def, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hspl_int
          (Filter.Eventually.of_forall hspl_nonneg),
        ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hstage_star_int
          (Filter.Eventually.of_forall fun t ↦
            add_nonneg (stateCost_nonneg_of_posSemidef hQ_psd _)
              (controlCost_nonneg_of_posSemidef hR_psd _))]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨isAdmissibleControl_spliceSubvec hred_opt.1 hopt.1,
    isSystemSol_spliceSubvec hred_opt.2.1 hopt.2.1, fun u x hu hx ↦ ?_⟩
  exact h_cost_spl_le.trans (hopt.2.2 u x hu hx)

end ReducedProblem

end Papers.arxiv_2602_05020
