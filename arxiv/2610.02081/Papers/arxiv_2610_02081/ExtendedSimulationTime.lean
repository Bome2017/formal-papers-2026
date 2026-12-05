module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel McBride, Pratik Khandagale, Cristina
   Garcia-Cardona, Yen Ting Lin, "Wasserstein Gradient Flows and Forward-Only Diffusion Are Not
   Enough for Multimodal Sampling", arXiv:2610.02081 (v1), https://arxiv.org/abs/2610.02081v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02081.FokkerPlanckSpectral

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Effect of Extended Simulation Time

Formalization under standard Lean axioms of Appendix E ("Effect of Extended Simulation Time")
of `arXiv:2610.02081v1`, analyzing continuous Fokker--Planck eigenfunction expansions in
$L^2(\nu^{-1})$: monotone error decay with increasing horizon $T$, strict improvement away from
equilibrium, asymptotic exactness as $T \to \infty$, and required logarithmic horizon lower bounds
scales inversely with the slowest decaying eigenvalue $|\lambda_1|$.

## Main declarations

* `Papers.arxiv_2610_02081.finiteEigenExpansion`: finite $M$-mode Fokker--Planck
  eigenfunction expansion $\sum_{n=0}^{M-1} c_n e^{\lambda_n t} \psi_n(x)$.
* `Papers.arxiv_2610_02081.weightedL2Inner_finiteEigenExpansion_sub_eq`: exact weighted-$L^2$
  Parseval formula for the residual $\rho(t) - \nu$.
* `Papers.arxiv_2610_02081.weightedL2Inner_finiteEigenExpansion_sub_antitone`,
  `Papers.arxiv_2610_02081.weightedL2Inner_finiteEigenExpansion_sub_strictAnti`: monotone and
  strictly monotone reduction in weighted-$L^2(\nu^{-1})$ error as simulation time increases.
* `Papers.arxiv_2610_02081.tendsto_weightedL2Inner_finiteEigenExpansion_sub_atTop`: asymptotic
  exactness as $T \to \infty$.
* `Papers.arxiv_2610_02081.extended_simulation_time_ge_log`,
  `Papers.arxiv_2610_02081.extended_simulation_time_gt_inv_abs_eig`: required simulation
  horizon lower bounds in terms of $|\lambda_1|^{-1}$ and target error $\varepsilon > 0$.
* `Papers.arxiv_2610_02081.weightedL2Inner_eigenExpansion_sub_antitone`,
  `Papers.arxiv_2610_02081.tendsto_weightedL2Inner_eigenExpansion_sub_atTop`,
  `Papers.arxiv_2610_02081.eigenExpansion_time_ge_log`: infinite-series counterparts for
  `eigenExpansion` from `FokkerPlanckSpectral`.

## Source correspondence

`neurips_2026.tex`, Appendix `Effect of Extended Simulation Time`
(lines 1088--1099): monotone error decay, asymptotic exactness as $T \to \infty$, and required
time horizon $T \ge (2 |\lambda_1|)^{-1} \log(c_1^2 \|\psi_1\|_{L^2(\nu^{-1})}^2 / \varepsilon)$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology

namespace Papers.arxiv_2610_02081

section ExtendedSimulationTime

variable {D : ℕ}

/-- Finite $M$-mode continuous Fokker--Planck eigenfunction expansion
$\rho(x, t) = \sum_{n=0}^{M-1} c_n e^{\lambda_n t} \psi_n(x)$ on `EuclideanSpace ℝ (Fin D)`,
with stationary mode $n = 0$ ($\lambda_0 = 0$, $c_0 = 1$, $\psi_0 = \nu$). -/
def finiteEigenExpansion {M : ℕ} (c lam : Fin M → ℝ)
    (ψ : Fin M → EuclideanSpace ℝ (Fin D) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ n : Fin M, c n * Real.exp (lam n * t) * ψ n x

/-- Definitional unfolding of `finiteEigenExpansion`. -/
theorem finiteEigenExpansion_def {M : ℕ} (c lam : Fin M → ℝ)
    (ψ : Fin M → EuclideanSpace ℝ (Fin D) → ℝ) :
    finiteEigenExpansion c lam ψ = fun t x ↦ ∑ n : Fin M, c n * Real.exp (lam n * t) * ψ n x :=
  rfl

/-- Pointwise evaluation of `finiteEigenExpansion`. -/
@[simp, grind =]
theorem finiteEigenExpansion_apply {M : ℕ} (c lam : Fin M → ℝ)
    (ψ : Fin M → EuclideanSpace ℝ (Fin D) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    finiteEigenExpansion c lam ψ t x = ∑ n : Fin M, c n * Real.exp (lam n * t) * ψ n x := rfl

/-- Exact weighted-$L^2(\nu^{-1})$ Parseval expansion of the residual $\rho(t) - \nu$ for an
orthogonal eigenbasis `ψ` with stationary mode $\lambda_0 = 0$, $c_0 = 1$, $\psi_0 = \nu$:
$\|\rho(t) - \nu\|_{L^2(\nu^{-1})}^2
= \sum_{n \neq 0} c_n^2 e^{2 \lambda_n t} \|\psi_n\|_{L^2(\nu^{-1})}^2$. -/
theorem weightedL2Inner_finiteEigenExpansion_sub_eq
    {M : ℕ} (hM : 0 < M) {ν : EuclideanSpace ℝ (Fin D) → ℝ}
    {c lam : Fin M → ℝ} {ψ : Fin M → EuclideanSpace ℝ (Fin D) → ℝ}
    (hc₀ : c ⟨0, hM⟩ = 1) (hlam₀ : lam ⟨0, hM⟩ = 0) (hψ₀ : ψ ⟨0, hM⟩ = ν)
    (hint : ∀ m n : Fin M, Integrable (fun x ↦ ψ m x * ψ n x / ν x) volume)
    (horth : ∀ m n : Fin M, m ≠ n → weightedL2Inner ν (ψ m) (ψ n) = 0) (t : ℝ) :
    weightedL2Inner ν
        (fun x ↦ finiteEigenExpansion c lam ψ t x - ν x)
        (fun x ↦ finiteEigenExpansion c lam ψ t x - ν x) =
      ∑ n ∈ Finset.univ.erase ⟨0, hM⟩,
        c n ^ 2 * Real.exp (2 * lam n * t) * weightedL2Inner ν (ψ n) (ψ n) := by
  let S : Finset (Fin M) := Finset.univ.erase ⟨0, hM⟩
  have hsub : (fun x ↦ finiteEigenExpansion c lam ψ t x - ν x) =
      fun x ↦ ∑ n ∈ S, c n * Real.exp (lam n * t) * ψ n x := by
    ext x
    rw [finiteEigenExpansion_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hM⟩),
      hc₀, hlam₀, zero_mul, Real.exp_zero, one_mul, one_mul, hψ₀, add_sub_cancel_left]
  rw [hsub, weightedL2Inner_apply]
  have hexpand : (fun x ↦ (∑ m ∈ S, c m * Real.exp (lam m * t) * ψ m x) *
        (∑ n ∈ S, c n * Real.exp (lam n * t) * ψ n x) / ν x) =
      fun x ↦ ∑ m ∈ S, ∑ n ∈ S,
        (c m * Real.exp (lam m * t)) * (c n * Real.exp (lam n * t)) * (ψ m x * ψ n x / ν x) := by
    ext x
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [hexpand, integral_finsetSum S fun m _ ↦ integrable_finsetSum S fun n _ ↦
      (hint m n).const_mul _]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [integral_finsetSum S fun n _ ↦ (hint m n).const_mul _]
  have hinner : ∀ n ∈ S, (∫ x, (c m * Real.exp (lam m * t)) * (c n * Real.exp (lam n * t)) *
        (ψ m x * ψ n x / ν x)) =
      if m = n then c m ^ 2 * Real.exp (2 * lam m * t) * weightedL2Inner ν (ψ m) (ψ m) else 0 := by
    intro n _
    rw [integral_const_mul, ← weightedL2Inner_apply]
    split_ifs with hmn
    · subst hmn
      have hexp2 : Real.exp (lam m * t) * Real.exp (lam m * t) = Real.exp (2 * lam m * t) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (c m * Real.exp (lam m * t)) * (c m * Real.exp (lam m * t)) *
            weightedL2Inner ν (ψ m) (ψ m)
          = c m ^ 2 * (Real.exp (lam m * t) * Real.exp (lam m * t)) *
            weightedL2Inner ν (ψ m) (ψ m) := by ring
        _ = c m ^ 2 * Real.exp (2 * lam m * t) * weightedL2Inner ν (ψ m) (ψ m) := by
            rw [hexp2]
    · rw [horth m n hmn, mul_zero]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hm hnot

/-- **Monotone improvement with extended simulation time**: for $t_1 \le t_2$,
$\|\rho(t_2) - \nu\|_{L^2(\nu^{-1})}^2 \le \|\rho(t_1) - \nu\|_{L^2(\nu^{-1})}^2$. -/
theorem weightedL2Inner_finiteEigenExpansion_sub_antitone
    {M : ℕ} (hM : 0 < M) {ν : EuclideanSpace ℝ (Fin D) → ℝ} (hν_pos : ∀ x, 0 < ν x)
    {c lam : Fin M → ℝ} {ψ : Fin M → EuclideanSpace ℝ (Fin D) → ℝ}
    (hc₀ : c ⟨0, hM⟩ = 1) (hlam₀ : lam ⟨0, hM⟩ = 0) (hψ₀ : ψ ⟨0, hM⟩ = ν)
    (hlam_neg : ∀ n : Fin M, n ≠ ⟨0, hM⟩ → lam n < 0)
    (hint : ∀ m n : Fin M, Integrable (fun x ↦ ψ m x * ψ n x / ν x) volume)
    (horth : ∀ m n : Fin M, m ≠ n → weightedL2Inner ν (ψ m) (ψ n) = 0)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    weightedL2Inner ν
        (fun x ↦ finiteEigenExpansion c lam ψ t₂ x - ν x)
        (fun x ↦ finiteEigenExpansion c lam ψ t₂ x - ν x) ≤
      weightedL2Inner ν
        (fun x ↦ finiteEigenExpansion c lam ψ t₁ x - ν x)
        (fun x ↦ finiteEigenExpansion c lam ψ t₁ x - ν x) := by
  rw [weightedL2Inner_finiteEigenExpansion_sub_eq hM hc₀ hlam₀ hψ₀ hint horth t₂,
    weightedL2Inner_finiteEigenExpansion_sub_eq hM hc₀ hlam₀ hψ₀ hint horth t₁]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  have hne : n ≠ ⟨0, hM⟩ := (Finset.mem_erase.mp hn).1
  have hnorm_nn : 0 ≤ weightedL2Inner ν (ψ n) (ψ n) := weightedL2Inner_self_nonneg hν_pos (ψ n)
  have hexp : Real.exp (2 * lam n * t₂) ≤ Real.exp (2 * lam n * t₁) :=
    Real.exp_le_exp.mpr (by nlinarith [hlam_neg n hne])
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hexp (sq_nonneg _)) hnorm_nn

/-- **Strict monotone improvement**: when $t_1 < t_2$, the eigenfunctions $\psi_n$ are continuous,
and $\rho(0) \ne \nu$, extending the simulation horizon strictly decreases the weighted-$L^2$ error:
$\|\rho(t_2) - \nu\|_{L^2(\nu^{-1})}^2 < \|\rho(t_1) - \nu\|_{L^2(\nu^{-1})}^2$. -/
theorem weightedL2Inner_finiteEigenExpansion_sub_strictAnti
    {M : ℕ} (hM : 0 < M) {ν : EuclideanSpace ℝ (Fin D) → ℝ} (hν_pos : ∀ x, 0 < ν x)
    {c lam : Fin M → ℝ} {ψ : Fin M → EuclideanSpace ℝ (Fin D) → ℝ}
    (hc₀ : c ⟨0, hM⟩ = 1) (hlam₀ : lam ⟨0, hM⟩ = 0) (hψ₀ : ψ ⟨0, hM⟩ = ν)
    (hlam_neg : ∀ n : Fin M, n ≠ ⟨0, hM⟩ → lam n < 0)
    (hψ_cont : ∀ n : Fin M, Continuous (ψ n))
    (hint : ∀ m n : Fin M, Integrable (fun x ↦ ψ m x * ψ n x / ν x) volume)
    (horth : ∀ m n : Fin M, m ≠ n → weightedL2Inner ν (ψ m) (ψ n) = 0)
    (hinit_ne : finiteEigenExpansion c lam ψ 0 ≠ ν)
    {t₁ t₂ : ℝ} (ht : t₁ < t₂) :
    weightedL2Inner ν
        (fun x ↦ finiteEigenExpansion c lam ψ t₂ x - ν x)
        (fun x ↦ finiteEigenExpansion c lam ψ t₂ x - ν x) <
      weightedL2Inner ν
        (fun x ↦ finiteEigenExpansion c lam ψ t₁ x - ν x)
        (fun x ↦ finiteEigenExpansion c lam ψ t₁ x - ν x) := by
  have hres_cont : Continuous (fun x ↦ finiteEigenExpansion c lam ψ 0 x - ν x) := by
    have hcont0 : Continuous (fun x ↦ finiteEigenExpansion c lam ψ 0 x) := by
      simp_rw [finiteEigenExpansion_apply, mul_zero, Real.exp_zero, mul_one]
      fun_prop
    exact hcont0.sub (hψ₀ ▸ hψ_cont ⟨0, hM⟩)
  have h0_pos : 0 < weightedL2Inner ν
      (fun x ↦ finiteEigenExpansion c lam ψ 0 x - ν x)
      (fun x ↦ finiteEigenExpansion c lam ψ 0 x - ν x) := by
    have hnn := weightedL2Inner_self_nonneg hν_pos (fun x ↦ finiteEigenExpansion c lam ψ 0 x - ν x)
    refine lt_of_le_of_ne hnn ?_
    intro h0
    have hpt_ae : (fun x ↦ finiteEigenExpansion c lam ψ 0 x - ν x) =ᵐ[volume] 0 := by
      rw [weightedL2Inner_apply] at h0
      have hsq_int : Integrable (fun x ↦
          (finiteEigenExpansion c lam ψ 0 x - ν x) *
            (finiteEigenExpansion c lam ψ 0 x - ν x) / ν x) volume := by
        let S : Finset (Fin M) := Finset.univ.erase ⟨0, hM⟩
        have hsub : ∀ x, finiteEigenExpansion c lam ψ 0 x - ν x =
            ∑ n ∈ S, c n * ψ n x := fun x ↦ by
          rw [finiteEigenExpansion_apply,
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hM⟩),
            hc₀, hlam₀, zero_mul, Real.exp_zero, one_mul, one_mul, hψ₀, add_sub_cancel_left]
          exact Finset.sum_congr rfl fun n _ ↦ by simp
        have hexpand : (fun x ↦ (finiteEigenExpansion c lam ψ 0 x - ν x) *
              (finiteEigenExpansion c lam ψ 0 x - ν x) / ν x) =
            fun x ↦ ∑ m ∈ S, ∑ n ∈ S, (c m * c n) * (ψ m x * ψ n x / ν x) := by
          ext x
          rw [hsub x, Finset.sum_mul]
          simp_rw [Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hexpand]
        exact integrable_finsetSum S fun m _ ↦ integrable_finsetSum S fun n _ ↦
          (hint m n).const_mul _
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun x ↦ div_nonneg (mul_self_nonneg _) (hν_pos x).le) hsq_int).mp h0.symm
      filter_upwards [hae0] with x hx
      have hmul : (finiteEigenExpansion c lam ψ 0 x - ν x) *
          (finiteEigenExpansion c lam ψ 0 x - ν x) = 0 := (div_eq_zero_iff.mp hx).resolve_right
        (hν_pos x).ne'
      exact mul_self_eq_zero.mp hmul
    have hzero : (fun x ↦ finiteEigenExpansion c lam ψ 0 x - ν x) = 0 :=
      (hres_cont.ae_eq_iff_eq volume continuous_zero).mp hpt_ae
    exact hinit_ne (funext fun x ↦ sub_eq_zero.mp (congrFun hzero x))
  rw [weightedL2Inner_finiteEigenExpansion_sub_eq hM hc₀ hlam₀ hψ₀ hint horth 0] at h0_pos
  have hex : ∃ n₀ ∈ Finset.univ.erase ⟨0, hM⟩,
      0 < c n₀ ^ 2 * Real.exp (2 * lam n₀ * 0) * weightedL2Inner ν (ψ n₀) (ψ n₀) := by
    by_contra hno
    push Not at hno
    exact absurd (Finset.sum_nonpos hno) (not_le.mpr h0_pos)
  obtain ⟨n₀, hn₀, hn₀_pos⟩ := hex
  rw [weightedL2Inner_finiteEigenExpansion_sub_eq hM hc₀ hlam₀ hψ₀ hint horth t₂,
    weightedL2Inner_finiteEigenExpansion_sub_eq hM hc₀ hlam₀ hψ₀ hint horth t₁]
  refine Finset.sum_lt_sum (fun n hn ↦ ?_) ⟨n₀, hn₀, ?_⟩
  · have hne : n ≠ ⟨0, hM⟩ := (Finset.mem_erase.mp hn).1
    have hnorm_nn : 0 ≤ weightedL2Inner ν (ψ n) (ψ n) := weightedL2Inner_self_nonneg hν_pos (ψ n)
    have hexp : Real.exp (2 * lam n * t₂) ≤ Real.exp (2 * lam n * t₁) :=
      Real.exp_le_exp.mpr (by nlinarith [hlam_neg n hne])
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (sq_nonneg _)) hnorm_nn
  · have hne : n₀ ≠ ⟨0, hM⟩ := (Finset.mem_erase.mp hn₀).1
    simp only [mul_zero, Real.exp_zero, mul_one] at hn₀_pos
    have hexp_lt : Real.exp (2 * lam n₀ * t₂) < Real.exp (2 * lam n₀ * t₁) :=
      Real.exp_lt_exp.mpr (by nlinarith [hlam_neg n₀ hne])
    have hc_pos : 0 < c n₀ ^ 2 := by
      rcases lt_or_ge 0 (c n₀ ^ 2) with h | h
      · exact h
      · have hc0 : c n₀ ^ 2 = 0 := le_antisymm h (sq_nonneg _)
        rw [hc0, zero_mul] at hn₀_pos
        exact absurd hn₀_pos (lt_irrefl 0)
    have hnorm_pos : 0 < weightedL2Inner ν (ψ n₀) (ψ n₀) := by
      by_contra hle; push Not at hle
      have hle' : c n₀ ^ 2 * weightedL2Inner ν (ψ n₀) (ψ n₀) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hle
      linarith
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hexp_lt hc_pos) hnorm_pos

/-- **Asymptotic exactness as $T \to \infty$**: when all non-stationary eigenvalues satisfy
$\lambda_n < 0$, the weighted-$L^2(\nu^{-1})$ distance vanishes as $T \to \infty$. -/
theorem tendsto_weightedL2Inner_finiteEigenExpansion_sub_atTop
    {M : ℕ} (hM : 0 < M) {ν : EuclideanSpace ℝ (Fin D) → ℝ}
    {c lam : Fin M → ℝ} {ψ : Fin M → EuclideanSpace ℝ (Fin D) → ℝ}
    (hc₀ : c ⟨0, hM⟩ = 1) (hlam₀ : lam ⟨0, hM⟩ = 0) (hψ₀ : ψ ⟨0, hM⟩ = ν)
    (hlam_neg : ∀ n : Fin M, n ≠ ⟨0, hM⟩ → lam n < 0)
    (hint : ∀ m n : Fin M, Integrable (fun x ↦ ψ m x * ψ n x / ν x) volume)
    (horth : ∀ m n : Fin M, m ≠ n → weightedL2Inner ν (ψ m) (ψ n) = 0) :
    Tendsto (fun T ↦ weightedL2Inner ν
        (fun x ↦ finiteEigenExpansion c lam ψ T x - ν x)
        (fun x ↦ finiteEigenExpansion c lam ψ T x - ν x))
      atTop (𝓝 0) := by
  have hfn : (fun T ↦ weightedL2Inner ν
      (fun x ↦ finiteEigenExpansion c lam ψ T x - ν x)
      (fun x ↦ finiteEigenExpansion c lam ψ T x - ν x)) =
      fun T ↦ ∑ n ∈ Finset.univ.erase ⟨0, hM⟩,
        c n ^ 2 * Real.exp (2 * lam n * T) * weightedL2Inner ν (ψ n) (ψ n) := by
    ext T; exact weightedL2Inner_finiteEigenExpansion_sub_eq hM hc₀ hlam₀ hψ₀ hint horth T
  rw [hfn]
  have hterm : ∀ n ∈ Finset.univ.erase (⟨0, hM⟩ : Fin M),
      Tendsto (fun T ↦ c n ^ 2 * Real.exp (2 * lam n * T) * weightedL2Inner ν (ψ n) (ψ n))
        atTop (𝓝 0) := fun n hn ↦ by
    have hne : n ≠ ⟨0, hM⟩ := (Finset.mem_erase.mp hn).1
    have hmul_tend : Tendsto (fun T : ℝ ↦ 2 * lam n * T) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith [hlam_neg n hne])
    have hexp_tend : Tendsto (fun T : ℝ ↦ Real.exp (2 * lam n * T)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hmul_tend
    simpa using ((tendsto_const_nhds.mul hexp_tend).mul tendsto_const_nhds)
  suffices ∀ (s : Finset (Fin M)),
      (∀ n ∈ s, Tendsto (fun T ↦ c n ^ 2 * Real.exp (2 * lam n * T) *
        weightedL2Inner ν (ψ n) (ψ n)) atTop (𝓝 0)) →
      Tendsto (fun T ↦ ∑ n ∈ s,
        c n ^ 2 * Real.exp (2 * lam n * T) * weightedL2Inner ν (ψ n) (ψ n)) atTop (𝓝 0) from
    this _ hterm
  intro s hs
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      simpa using (hs a (Finset.mem_insert_self a s)).add
        (ih fun n hn ↦ hs n (Finset.mem_insert_of_mem hn))

/-- **Required simulation horizon lower bound**: if mode $1$ ($1 < M$) has $c_1 \ne 0$,
$\|\psi_1\|_{L^2(\nu^{-1})}^2 > 0$, and eigenvalue $\lambda_1 < 0$, then reaching
$\|\rho(T) - \nu\|_{L^2(\nu^{-1})}^2 \le \varepsilon$ for $\varepsilon > 0$ forces
$T \ge (2 |\lambda_1|)^{-1}
\log\!\left(\frac{c_1^2 \|\psi_1\|_{L^2(\nu^{-1})}^2}{\varepsilon}\right)$. -/
theorem extended_simulation_time_ge_log
    {M : ℕ} (hM : 1 < M) {ν : EuclideanSpace ℝ (Fin D) → ℝ} (hν_pos : ∀ x, 0 < ν x)
    {c lam : Fin M → ℝ} {ψ : Fin M → EuclideanSpace ℝ (Fin D) → ℝ}
    (hc₀ : c ⟨0, Nat.zero_lt_of_lt hM⟩ = 1)
    (hlam₀ : lam ⟨0, Nat.zero_lt_of_lt hM⟩ = 0)
    (hψ₀ : ψ ⟨0, Nat.zero_lt_of_lt hM⟩ = ν)
    (hlam₁ : lam ⟨1, hM⟩ < 0)
    (hc₁ : c ⟨1, hM⟩ ≠ 0)
    (hψ₁_pos : 0 < weightedL2Inner ν (ψ ⟨1, hM⟩) (ψ ⟨1, hM⟩))
    (hint : ∀ m n : Fin M, Integrable (fun x ↦ ψ m x * ψ n x / ν x) volume)
    (horth : ∀ m n : Fin M, m ≠ n → weightedL2Inner ν (ψ m) (ψ n) = 0)
    {ε T : ℝ} (hε : 0 < ε)
    (hverr : weightedL2Inner ν
        (fun x ↦ finiteEigenExpansion c lam ψ T x - ν x)
        (fun x ↦ finiteEigenExpansion c lam ψ T x - ν x) ≤ ε) :
    (2 * |lam ⟨1, hM⟩|)⁻¹ *
        Real.log (c ⟨1, hM⟩ ^ 2 * weightedL2Inner ν (ψ ⟨1, hM⟩) (ψ ⟨1, hM⟩) / ε) ≤ T := by
  have hM0 : 0 < M := Nat.zero_lt_of_lt hM
  rw [weightedL2Inner_finiteEigenExpansion_sub_eq hM0 hc₀ hlam₀ hψ₀ hint horth T] at hverr
  have hmem1 : (⟨1, hM⟩ : Fin M) ∈ Finset.univ.erase ⟨0, hM0⟩ := by
    rw [Finset.mem_erase]
    exact ⟨fun h ↦ absurd (congrArg Fin.val h) Nat.one_ne_zero, Finset.mem_univ _⟩
  have hterm_le : c ⟨1, hM⟩ ^ 2 * Real.exp (2 * lam ⟨1, hM⟩ * T) *
      weightedL2Inner ν (ψ ⟨1, hM⟩) (ψ ⟨1, hM⟩) ≤ ε := by
    refine le_trans (Finset.single_le_sum
      (f := fun n ↦ c n ^ 2 * Real.exp (2 * lam n * T) * weightedL2Inner ν (ψ n) (ψ n))
      (fun n _ ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
        (weightedL2Inner_self_nonneg hν_pos _)) hmem1) hverr
  let K : ℝ := c ⟨1, hM⟩ ^ 2 * weightedL2Inner ν (ψ ⟨1, hM⟩) (ψ ⟨1, hM⟩)
  have hK_pos : 0 < K := mul_pos (sq_pos_of_ne_zero hc₁) hψ₁_pos
  have hexp_le : Real.exp (2 * lam ⟨1, hM⟩ * T) ≤ ε / K := by
    rw [le_div_iff₀ hK_pos]
    linarith [hterm_le]
  have hlog : 2 * lam ⟨1, hM⟩ * T ≤ Real.log (ε / K) := by
    calc 2 * lam ⟨1, hM⟩ * T = Real.log (Real.exp (2 * lam ⟨1, hM⟩ * T)) :=
          (Real.log_exp _).symm
      _ ≤ Real.log (ε / K) := Real.log_le_log (Real.exp_pos _) hexp_le
  have hlog_inv : Real.log (K / ε) = -Real.log (ε / K) := by
    rw [Real.log_div hK_pos.ne' hε.ne', Real.log_div hε.ne' hK_pos.ne']
    ring
  have habs : |lam ⟨1, hM⟩| = -lam ⟨1, hM⟩ := abs_of_neg hlam₁
  have hmul_le : Real.log (K / ε) ≤ (2 * |lam ⟨1, hM⟩|) * T := by
    rw [habs, hlog_inv]; linarith
  have hden : 0 < 2 * |lam ⟨1, hM⟩| := mul_pos two_pos (abs_pos.mpr hlam₁.ne)
  rw [← div_eq_inv_mul, div_le_iff₀ hden]
  linarith

/-- Comparison with the spectral mixing timescale $|\lambda_1|^{-1}$: when
$c_1^2 \|\psi_1\|_{L^2(\nu^{-1})}^2 / \varepsilon > e^2$, any horizon $T$ achieving
$\varepsilon$-accuracy strictly exceeds $|\lambda_1|^{-1}$. -/
theorem extended_simulation_time_gt_inv_abs_eig
    {M : ℕ} (hM : 1 < M) {ν : EuclideanSpace ℝ (Fin D) → ℝ} (hν_pos : ∀ x, 0 < ν x)
    {c lam : Fin M → ℝ} {ψ : Fin M → EuclideanSpace ℝ (Fin D) → ℝ}
    (hc₀ : c ⟨0, Nat.zero_lt_of_lt hM⟩ = 1)
    (hlam₀ : lam ⟨0, Nat.zero_lt_of_lt hM⟩ = 0)
    (hψ₀ : ψ ⟨0, Nat.zero_lt_of_lt hM⟩ = ν)
    (hlam₁ : lam ⟨1, hM⟩ < 0)
    (hc₁ : c ⟨1, hM⟩ ≠ 0)
    (hψ₁_pos : 0 < weightedL2Inner ν (ψ ⟨1, hM⟩) (ψ ⟨1, hM⟩))
    (hint : ∀ m n : Fin M, Integrable (fun x ↦ ψ m x * ψ n x / ν x) volume)
    (horth : ∀ m n : Fin M, m ≠ n → weightedL2Inner ν (ψ m) (ψ n) = 0)
    {ε T : ℝ} (hε : 0 < ε)
    (hlarge : Real.exp 2 < c ⟨1, hM⟩ ^ 2 * weightedL2Inner ν (ψ ⟨1, hM⟩) (ψ ⟨1, hM⟩) / ε)
    (hverr : weightedL2Inner ν
        (fun x ↦ finiteEigenExpansion c lam ψ T x - ν x)
        (fun x ↦ finiteEigenExpansion c lam ψ T x - ν x) ≤ ε) :
    |lam ⟨1, hM⟩|⁻¹ < T := by
  have hge := extended_simulation_time_ge_log hM hν_pos hc₀ hlam₀ hψ₀ hlam₁ hc₁ hψ₁_pos
    hint horth hε hverr
  have hlog_gt : 2 < Real.log (c ⟨1, hM⟩ ^ 2 * weightedL2Inner ν (ψ ⟨1, hM⟩) (ψ ⟨1, hM⟩) / ε) := by
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ < Real.log (c ⟨1, hM⟩ ^ 2 * weightedL2Inner ν (ψ ⟨1, hM⟩) (ψ ⟨1, hM⟩) / ε) :=
          Real.log_lt_log (Real.exp_pos 2) hlarge
  have habs_pos : 0 < |lam ⟨1, hM⟩| := abs_pos.mpr hlam₁.ne
  have hinv_eq : |lam ⟨1, hM⟩|⁻¹ = (2 * |lam ⟨1, hM⟩|)⁻¹ * 2 := by
    field_simp [habs_pos.ne']
  have hlt : |lam ⟨1, hM⟩|⁻¹ < (2 * |lam ⟨1, hM⟩|)⁻¹ *
      Real.log (c ⟨1, hM⟩ ^ 2 * weightedL2Inner ν (ψ ⟨1, hM⟩) (ψ ⟨1, hM⟩) / ε) := by
    rw [hinv_eq]
    exact mul_lt_mul_of_pos_left hlog_gt (inv_pos.mpr (mul_pos two_pos habs_pos))
  exact lt_of_lt_of_le hlt hge

/-- **Monotone improvement for the infinite-series `eigenExpansion`** from
`FokkerPlanckSpectral`: under the Parseval identity, $\|\rho(t_2) - \nu\|_{L^2(\nu^{-1})}^2 \le
\|\rho(t_1) - \nu\|_{L^2(\nu^{-1})}^2$ for $0 \le t_1 \le t_2$. -/
theorem weightedL2Inner_eigenExpansion_sub_antitone
    {ν : EuclideanSpace ℝ (Fin D) → ℝ}
    {c lam : ℕ → ℝ} {φ : ℕ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hlam_np : ∀ n, lam n ≤ 0)
    (hsum₀ : Summable (fun n : ℕ ↦ c n ^ 2))
    (hparseval : ∀ s : ℝ, 0 ≤ s →
      weightedL2Inner ν
        (fun x ↦ eigenExpansion ν c lam φ s x - ν x)
        (fun x ↦ eigenExpansion ν c lam φ s x - ν x) =
        ∑' n : ℕ, c n ^ 2 * Real.exp (2 * lam n * s))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) :
    weightedL2Inner ν
        (fun x ↦ eigenExpansion ν c lam φ t₂ x - ν x)
        (fun x ↦ eigenExpansion ν c lam φ t₂ x - ν x) ≤
      weightedL2Inner ν
        (fun x ↦ eigenExpansion ν c lam φ t₁ x - ν x)
        (fun x ↦ eigenExpansion ν c lam φ t₁ x - ν x) := by
  have ht₂ : 0 ≤ t₂ := ht₁.trans ht
  rw [hparseval t₂ ht₂, hparseval t₁ ht₁]
  have hle : ∀ n : ℕ, c n ^ 2 * Real.exp (2 * lam n * t₂) ≤
      c n ^ 2 * Real.exp (2 * lam n * t₁) := fun n ↦
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hlam_np n])) (sq_nonneg _)
  have hs₁ : Summable (fun n : ℕ ↦ c n ^ 2 * Real.exp (2 * lam n * t₁)) := by
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      (fun n ↦ ?_) hsum₀
    exact mul_le_of_le_one_right (sq_nonneg _)
      (Real.exp_le_one_iff.mpr (by nlinarith [hlam_np n]))
  have hs₂ : Summable (fun n : ℕ ↦ c n ^ 2 * Real.exp (2 * lam n * t₂)) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hle hs₁
  exact hs₂.tsum_le_tsum hle hs₁

/-- **Asymptotic exactness for the infinite-series `eigenExpansion`** as $T \to \infty$ when
$\lambda_n \le \lambda_0 < 0$ for all non-stationary modes. -/
theorem tendsto_weightedL2Inner_eigenExpansion_sub_atTop
    {ν : EuclideanSpace ℝ (Fin D) → ℝ} (hν_pos : ∀ x, 0 < ν x)
    {c lam : ℕ → ℝ} {φ : ℕ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hlam₀ : lam 0 < 0) (hlam_le : ∀ n, lam n ≤ lam 0)
    (hsum₀ : Summable (fun n : ℕ ↦ c n ^ 2))
    (hparseval : ∀ s : ℝ, 0 ≤ s →
      weightedL2Inner ν
        (fun x ↦ eigenExpansion ν c lam φ s x - ν x)
        (fun x ↦ eigenExpansion ν c lam φ s x - ν x) =
        ∑' n : ℕ, c n ^ 2 * Real.exp (2 * lam n * s)) :
    Tendsto (fun T ↦ weightedL2Inner ν
        (fun x ↦ eigenExpansion ν c lam φ T x - ν x)
        (fun x ↦ eigenExpansion ν c lam φ T x - ν x))
      atTop (𝓝 0) := by
  let E0 : ℝ := weightedL2Inner ν
    (fun x ↦ eigenExpansion ν c lam φ 0 x - ν x)
    (fun x ↦ eigenExpansion ν c lam φ 0 x - ν x)
  have hbound : ∀ᶠ T : ℝ in atTop,
      0 ≤ weightedL2Inner ν
        (fun x ↦ eigenExpansion ν c lam φ T x - ν x)
        (fun x ↦ eigenExpansion ν c lam φ T x - ν x) ∧
      weightedL2Inner ν
        (fun x ↦ eigenExpansion ν c lam φ T x - ν x)
        (fun x ↦ eigenExpansion ν c lam φ T x - ν x) ≤
        Real.exp (2 * lam 0 * T) * E0 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact ⟨weightedL2Inner_self_nonneg hν_pos _,
      weightedL2Inner_eigenExpansion_sub_le_exp hT hlam_le hsum₀ hparseval⟩
  have htop_tend : Tendsto (fun T : ℝ ↦ Real.exp (2 * lam 0 * T) * E0) atTop (𝓝 0) := by
    have hm : Tendsto (fun T : ℝ ↦ 2 * lam 0 * T) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp hm).mul tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop_tend
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- **Required simulation horizon lower bound for the infinite-series `eigenExpansion`**:
when the slowest non-stationary mode $n = 0$ has $c_0 \ne 0$ and $\lambda_0 < 0$, achieving
$\|\rho(T) - \nu\|_{L^2(\nu^{-1})}^2 \le \varepsilon$ ($T \ge 0$, $\varepsilon > 0$) requires
$T \ge (2 |\lambda_0|)^{-1} \log(c_0^2 / \varepsilon)$. -/
theorem eigenExpansion_time_ge_log
    {ν : EuclideanSpace ℝ (Fin D) → ℝ}
    {c lam : ℕ → ℝ} {φ : ℕ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hlam₀ : lam 0 < 0) (hc₀ : c 0 ≠ 0) (hlam_np : ∀ n, lam n ≤ 0)
    (hsum₀ : Summable (fun n : ℕ ↦ c n ^ 2))
    (hparseval : ∀ s : ℝ, 0 ≤ s →
      weightedL2Inner ν
        (fun x ↦ eigenExpansion ν c lam φ s x - ν x)
        (fun x ↦ eigenExpansion ν c lam φ s x - ν x) =
        ∑' n : ℕ, c n ^ 2 * Real.exp (2 * lam n * s))
    {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    (hverr : weightedL2Inner ν
        (fun x ↦ eigenExpansion ν c lam φ T x - ν x)
        (fun x ↦ eigenExpansion ν c lam φ T x - ν x) ≤ ε) :
    (2 * |lam 0|)⁻¹ * Real.log (c 0 ^ 2 / ε) ≤ T := by
  rw [hparseval T hT] at hverr
  have hsT : Summable (fun n : ℕ ↦ c n ^ 2 * Real.exp (2 * lam n * T)) := by
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      (fun n ↦ mul_le_of_le_one_right (sq_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [hlam_np n]))) hsum₀
  have hterm : c 0 ^ 2 * Real.exp (2 * lam 0 * T) ≤ ε :=
    (hsT.le_tsum 0 fun n _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le).trans hverr
  have hc_pos : 0 < c 0 ^ 2 := sq_pos_of_ne_zero hc₀
  have hexp_le : Real.exp (2 * lam 0 * T) ≤ ε / c 0 ^ 2 := by
    rw [le_div_iff₀ hc_pos]; linarith
  have hlog : 2 * lam 0 * T ≤ Real.log (ε / c 0 ^ 2) := by
    calc 2 * lam 0 * T = Real.log (Real.exp (2 * lam 0 * T)) := (Real.log_exp _).symm
      _ ≤ Real.log (ε / c 0 ^ 2) := Real.log_le_log (Real.exp_pos _) hexp_le
  have hlog_inv : Real.log (c 0 ^ 2 / ε) = -Real.log (ε / c 0 ^ 2) := by
    rw [Real.log_div hc_pos.ne' hε.ne', Real.log_div hε.ne' hc_pos.ne']
    ring
  have habs : |lam 0| = -lam 0 := abs_of_neg hlam₀
  have hmul_le : Real.log (c 0 ^ 2 / ε) ≤ (2 * |lam 0|) * T := by
    rw [habs, hlog_inv]; linarith
  have hden : 0 < 2 * |lam 0| := mul_pos two_pos (abs_pos.mpr hlam₀.ne)
  rw [← div_eq_inv_mul, div_le_iff₀ hden]
  linarith

end ExtendedSimulationTime

end Papers.arxiv_2610_02081
