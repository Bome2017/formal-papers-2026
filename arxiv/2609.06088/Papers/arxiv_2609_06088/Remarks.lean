module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nguyen Nang Thieu, "Dynamical Systems and Nonconvex Quadratic Programs", arXiv:2609.06088
(2026-09-05), https://arxiv.org/abs/2609.06088. Original paper copyright (c) 2026 Nguyen Nang
Thieu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2609_06088.RatesAndMonotonicity

import PaperLib.Optimization.NonlinearProgramming.QuadraticAttainment
import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram

/-!
# Analytical Remarks on Spectral Regimes and Remark 1 Sign Discrepancy

Formalization of Remarks `\ref{rem:1}`--`\ref{rem:4}` of Nguyen Nang Thieu's *Dynamical Systems
and Nonconvex Quadratic Programs* (`arXiv:2609.06088`, 2026-09-05), including the repaired
exponential hitting-time estimate and a concrete `Fin 2` counterexample for Remark 1's printed sign
of $\alpha$.

## Main declarations

* `Papers.arxiv_2609_06088.remark_one_repaired`: repaired hitting-time estimate for Remark 1
  (`\ref{rem:1}`) with $\alpha < 0$ and $t \ge \max(0, \tau_\varepsilon)$.
* `Papers.arxiv_2609_06088.remark_one_sign_counterexample`: genuine `Fin 2` positive-definite
  quadratic program witness showing $\alpha = -3/4 < 0$ and $\tau_\varepsilon < 0$ when
  $\varepsilon > \|x^0 - x^*\|$.
* `Papers.arxiv_2609_06088.remark_two_posDef_tendsto`: Remark 2 (`\ref{rem:2}`), singleton KKT
  set and asymptotic convergence for positive definite $Q$ and any $\rho > 0$.
* `Papers.arxiv_2609_06088.remark_three_posSemidef_subseq`: Remark 3 (`\ref{rem:3}`),
  boundedness and subsequence convergence to a global minimizer when $Q \succeq 0$ has
  $\lambda_{\min}(Q) = 0$ and $\rho \ge \tfrac{1}{4}\lambda_{\max}(Q)$.
* `Papers.arxiv_2609_06088.remark_four_not_posSemidef`: Remark 4 (`\ref{rem:4}`), positive
  spectral exponent $\alpha > 0$ when $Q$ is not positive semidefinite.

## Source correspondence

* `Thieu_p3_260828_arxiv.tex` (`arXiv:2609.06088`, 2026-09-05),
  Section 3 (`Sect-3`), Remarks `\ref{rem:1}`--`\ref{rem:4}`.

## Formalization Notes

* In Remark 1 (`\ref{rem:1}`, line 628 of `Thieu_p3_260828_arxiv.tex`, `arXiv:2609.06088`), the
  text states `"from \eqref{sol_bound} any the fact that \alpha > 0 we can easily deduce that
  \|x(t) - x^*\| \le \varepsilon for all t \ge \tau_\varepsilon with
  \tau_\varepsilon := \frac{\eta}{\alpha} \ln \frac{\varepsilon}{\|x^0 - x^*\|}"`.
  Under the hypotheses of Remark 1 ($\sigma(Q) \subset (0, 4\rho)$), Lemma 4 gives $\alpha < 0$
  rather than $\alpha > 0$ (and when $\varepsilon > \|x^0 - x^*\|$, $\tau_\varepsilon < 0$).
  See `Papers.arxiv_2609_06088.remark_one_sign_counterexample` and
  `Papers.arxiv_2609_06088.remark_one_repaired`.
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2609_06088

section RemarksAndErratum

variable {m n : ℕ} [NeZero n]

/-- **Repaired Remark 1** (`rem:1`): when `Q` is symmetric and positive definite and
$\rho > \tfrac{1}{4}\lambda_{\max}(Q)$, we have $\sigma(Q) \subset (0, 4\rho)$ and $\alpha < 0$
(not $\alpha > 0$ as misprinted in the paper). Whenever $x^0 \neq x^*$,
$\tau_\varepsilon := \frac{\eta}{\alpha}\ln\frac{\varepsilon}{\|x^0 - x^*\|}$ satisfies
$\|x(t) - x^*\| \le \varepsilon$ for all $t \ge \max 0 \tau_\varepsilon$ (and for
$t = \tau_\varepsilon$ when $\varepsilon \le \|x^0 - x^*\|$). -/
theorem remark_one_repaired {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (hQ_pd : Q.PosDef)
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hC : (iqpFeasible A b).Nonempty) {η ρ : ℝ} (hη : 0 < η)
    (hρ_gt : (1 / 4 : ℝ) * (Matrix.isHermitian_iff_isSymm.mpr hQ).maxEigenvalue < ρ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    let x := iqpTrajectory Q q A b hC η ρ x₀
    let α := spectralRate Q ρ
    0 < ρ ∧ spectrum ℝ Q ⊆ Set.Ioo 0 (4 * ρ) ∧ α < 0 ∧
    ∃ xStar : EuclideanSpace ℝ (Fin n),
      xStar ∈ iqpKKTSet Q q A b ∧
      (x₀ = xStar → ∀ t ≥ (0 : ℝ), x t = xStar) ∧
      (x₀ ≠ xStar → ∀ ε > (0 : ℝ),
        let τ_ε := (η / α) * Real.log (ε / ‖x₀ - xStar‖)
        (∀ t ≥ max 0 τ_ε, ‖x t - xStar‖ ≤ ε) ∧
        (ε ≤ ‖x₀ - xStar‖ → 0 ≤ τ_ε ∧ ‖x τ_ε - xStar‖ ≤ ε)) := by
  let hH : Q.IsHermitian := hQ
  have hmax_pos : 0 < hH.maxEigenvalue :=
    lt_of_lt_of_le hQ_pd.minEigenvalue_pos hH.minEigenvalue_le_maxEigenvalue
  have hρ_lb : (1 / 4 : ℝ) * hH.maxEigenvalue < ρ := hρ_gt
  have hρ : 0 < ρ := lt_trans (mul_pos (by norm_num) hmax_pos) hρ_lb
  have hsub : spectrum ℝ Q ⊆ Set.Ioo 0 (4 * ρ) := fun lam hlam ↦ by
    rw [hH.spectrum_real_eq_range_eigenvalues, Set.mem_range] at hlam
    obtain ⟨i, rfl⟩ := hlam
    exact ⟨hQ_pd.eigenvalues_pos i,
      (hH.eigenvalues_le_maxEigenvalue i).trans_lt (by linarith [hρ_lb])⟩
  have hα_neg : spectralRate Q ρ < 0 := (spectralRate_trichotomy hQ hρ).1 hsub
  obtain ⟨xStar, _, _, _, _, _, hxStar_kkt⟩ :=
    exists_unique_isMinOn_of_posDef hQ hQ_pd q A b hC
  refine ⟨hρ, hsub, hα_neg, xStar, hxStar_kkt, fun h0 t ht ↦ ?_, fun hne ε hε ↦ ?_⟩
  · have hbd := iqpTrajectory_dist_solution_le hQ q A b hC hη hρ hxStar_kkt x₀ ht
    rw [h0, sub_self, norm_zero, mul_zero] at hbd
    change iqpTrajectory Q q A b hC η ρ x₀ t = xStar
    rw [h0]
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hbd (norm_nonneg _)))
  · dsimp only
    set α := spectralRate Q ρ
    set τ_ε := (η / α) * Real.log (ε / ‖x₀ - xStar‖)
    have hnorm_pos : 0 < ‖x₀ - xStar‖ := norm_sub_pos_iff.mpr hne
    have hα_div_neg : α / η < 0 := div_neg_of_neg_of_pos hα_neg hη
    have hexp_at_τ : Real.exp ((α / η) * τ_ε) * ‖x₀ - xStar‖ = ε := by
      have harg : (α / η) * τ_ε = Real.log (ε / ‖x₀ - xStar‖) := by
        dsimp [τ_ε]; field_simp [hη.ne', hα_neg.ne]
      rw [harg, Real.exp_log (div_pos hε hnorm_pos), div_mul_cancel₀ _ hnorm_pos.ne']
    have hbound : ∀ t ≥ max 0 τ_ε, ‖iqpTrajectory Q q A b hC η ρ x₀ t - xStar‖ ≤ ε :=
      fun t ht ↦ by
        have ht0 : 0 ≤ t := (le_max_left 0 τ_ε).trans ht
        have htτ : τ_ε ≤ t := (le_max_right 0 τ_ε).trans ht
        have hbd := iqpTrajectory_dist_solution_le hQ q A b hC hη hρ hxStar_kkt x₀ ht0
        have hmul : (α / η) * t ≤ (α / η) * τ_ε :=
          mul_le_mul_of_nonpos_left htτ hα_div_neg.le
        have hexp_le : Real.exp ((α / η) * t) ≤ Real.exp ((α / η) * τ_ε) :=
          Real.exp_le_exp.mpr hmul
        calc ‖iqpTrajectory Q q A b hC η ρ x₀ t - xStar‖
            ≤ Real.exp ((α / η) * t) * ‖x₀ - xStar‖ := hbd
          _ ≤ Real.exp ((α / η) * τ_ε) * ‖x₀ - xStar‖ :=
              mul_le_mul_of_nonneg_right hexp_le hnorm_pos.le
          _ = ε := hexp_at_τ
    refine ⟨hbound, fun hε_le ↦ ?_⟩
    have hlog_nonpos : Real.log (ε / ‖x₀ - xStar‖) ≤ 0 :=
      Real.log_nonpos (div_nonneg hε.le hnorm_pos.le) ((div_le_one hnorm_pos).mpr hε_le)
    have hτ_nn : 0 ≤ τ_ε :=
      mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonneg_of_nonpos hη.le hα_neg.le) hlog_nonpos
    exact ⟨hτ_nn, hbound τ_ε (max_le hτ_nn le_rfl)⟩

/-- **Source Erratum Witness for Remark 1 (`\ref{rem:1}`)**: concrete `Fin 2` positive-definite
quadratic program with $Q = I_2$, $q = 0$, $C = \mathbb{R}^2$ ($A = 0$, $b = 0$), $\eta = 1$,
$\rho = 1 > \frac{1}{4}\lambda_{\max}(I_2) = \frac{1}{4}$, $x^* = 0$, $x^0 = (1, 0) \neq x^*$,
and $\varepsilon = 2$. Every hypothesis of Remark 1 holds, yet $\alpha = -3/4 < 0$ (contradicting
the printed claim `"the fact that \alpha > 0"`) and $\tau_\varepsilon = -(4/3) \ln 2 < 0$ (so
solving on $[0, \tau_\varepsilon]$ is invalid and the printed sign claim fails). -/
theorem remark_one_sign_counterexample :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let q : EuclideanSpace ℝ (Fin 2) := 0
    let A : Matrix (Fin 0) (Fin 2) ℝ := 0
    let b : Fin 0 → ℝ := 0
    let η : ℝ := 1
    let ρ : ℝ := 1
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    let ε : ℝ := 2
    Q.IsSymm ∧ Q.PosDef ∧ (iqpFeasible A b).Nonempty ∧
    (1 / 4 : ℝ) * (isHermitian_one : Q.IsHermitian).maxEigenvalue < ρ ∧
    xStar ∈ iqpKKTSet Q q A b ∧ x₀ ≠ xStar ∧ 0 < ε ∧
    spectralRate Q ρ = -3 / 4 ∧ ¬ (0 < spectralRate Q ρ) ∧
    (η / spectralRate Q ρ) * Real.log (ε / ‖x₀ - xStar‖) < 0 := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
  let q : EuclideanSpace ℝ (Fin 2) := 0
  let A : Matrix (Fin 0) (Fin 2) ℝ := 0
  let b : Fin 0 → ℝ := 0
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let xStar : EuclideanSpace ℝ (Fin 2) := 0
  have hQ_symm : Q.IsSymm := isSymm_one
  have hQ_pd : Q.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨isHermitian_one, fun x hx ↦ ?_⟩
    have hdot : star x ⬝ᵥ (Q *ᵥ x) = x 0 * x 0 + x 1 * x 1 := by
      simp [Q, dotProduct, Fin.sum_univ_two]
    rw [hdot]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    rcases hne with h0 | h1
    · exact lt_of_lt_of_le (mul_self_pos.mpr h0) (le_add_of_nonneg_right (mul_self_nonneg _))
    · exact lt_of_lt_of_le (mul_self_pos.mpr h1) (le_add_of_nonneg_left (mul_self_nonneg _))
  have hC : (iqpFeasible A b).Nonempty := ⟨0, fun i ↦ Fin.elim0 i⟩
  have hmax : (isHermitian_one : Q.IsHermitian).maxEigenvalue = 1 :=
    Matrix.IsHermitian.maxEigenvalue_one
  have hxStar_kkt : xStar ∈ iqpKKTSet Q q A b :=
    ⟨0, by simp [Q, q, xStar], fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp⟩
  have hx_ne : x₀ ≠ xStar := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [x₀, xStar] at h0
  have hspec : spectrum ℝ Q = {1} := by
    have h1 : spectrum ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ) = {1} := by
      ext z
      rw [spectrum.mem_iff, Set.mem_singleton_iff]
      simp only [Algebra.algebraMap_eq_smul_one]
      constructor
      · intro hnot
        by_contra hne
        apply hnot
        have hunit : IsUnit (z - 1 : ℝ) := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)
        have hmat : ((z • (1 : Matrix (Fin 2) (Fin 2) ℝ)) - 1) =
            (z - 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
          rw [sub_smul, one_smul]
        rw [hmat, ← Algebra.algebraMap_eq_smul_one]
        exact hunit.map (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ))
      · rintro rfl
        rw [one_smul, sub_self]
        exact not_isUnit_zero
    exact h1
  have hα : spectralRate Q 1 = -3 / 4 := by
    rw [spectralRate_def, hspec, Set.image_singleton, csSup_singleton]
    norm_num
  have hnorm : ‖x₀ - xStar‖ = 1 := by
    rw [sub_zero, EuclideanSpace.norm_eq]
    simp [x₀, Fin.sum_univ_two]
  have hlog : 0 < Real.log (2 / ‖x₀ - xStar‖) := by
    rw [hnorm, div_one]
    exact Real.log_pos one_lt_two
  refine ⟨hQ_symm, hQ_pd, hC, by rw [hmax]; norm_num, hxStar_kkt, hx_ne, by norm_num, hα,
    by rw [hα]; norm_num, ?_⟩
  rw [hα]
  exact mul_neg_of_neg_of_pos (by norm_num) hlog

omit [NeZero n] in
/-- **Remark 2** (`rem:2`): if `Q` is symmetric and positive definite, then `C_* = {x^*}` is a
singleton, so Theorem 1 already yields `x(t) → x^*` for every `ρ > 0`. -/
theorem remark_two_posDef_tendsto {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (hQ_pd : Q.PosDef)
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hC : (iqpFeasible A b).Nonempty) {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hx₀ : x₀ ∈ iqpFeasible A b) :
    ∃ xStar : EuclideanSpace ℝ (Fin n),
      iqpKKTSet Q q A b = {xStar} ∧
      Tendsto (iqpTrajectory Q q A b hC η ρ x₀) atTop (𝓝 xStar) := by
  obtain ⟨xStar, pStar, rfl, hpStar, _, _, _⟩ :=
    exists_unique_isMinOn_of_posDef hQ hQ_pd q A b hC
  have hCstar_eq : iqpKKTSet Q q A b = {WithLp.toLp 2 pStar} := by
    ext z
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨lam, hstat, hzC, hlam, hcomp⟩
      have hcomp' := (dotProduct_sub_eq_zero_iff hzC hlam).mp hcomp
      have hgrad : q.ofLp + Q *ᵥ z.ofLp + (-A)ᵀ *ᵥ lam = 0 := by
        have h := congrArg WithLp.ofLp hstat
        ext j
        have hj := congrFun h j
        simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_zero, Pi.sub_apply,
          Pi.add_apply, Pi.zero_apply] at hj
        simp only [Pi.add_apply, Matrix.transpose_neg, Matrix.neg_mulVec, Pi.neg_apply,
          Pi.zero_apply]
        change (Q *ᵥ z.ofLp) j + q.ofLp j - (Aᵀ *ᵥ lam) j = 0 at hj
        linarith
      have hkkt_qp : Optimization.IsQPKKT Q q.ofLp (-A) (-b) z.ofLp lam :=
        ⟨(mem_iqpFeasible_iff_isQPFeasible A b z).mp hzC, hlam,
          fun i ↦ by
            have h1 := hcomp' i
            simp only [neg_mulVec, Pi.neg_apply]
            linarith,
          hgrad⟩
      have hz_opt := Optimization.isQPPrimalOpt_of_isQPKKT hQ_pd.posSemidef hkkt_qp
      exact WithLp.ofLp_injective 2 (Optimization.eq_of_isQPPrimalOpt_of_posDef hQ_pd hz_opt hpStar)
    · rintro rfl
      have hmin : IsMinOn (iqpObj Q q) (iqpFeasible A b) (WithLp.toLp 2 pStar) := fun y hy ↦ by
        have h1 := hpStar.le_of_feasible ((mem_iqpFeasible_iff_isQPFeasible A b y).mp hy)
        simpa [iqpObj_eq_qpObj] using h1
      exact mem_iqpKKTSet_of_isLocalMinOn hQ
        ((mem_iqpFeasible_iff_isQPFeasible A b (WithLp.toLp 2 pStar)).mpr hpStar.feasible)
        hmin.isLocalMinOn
  have hbdd : BddBelow (iqpObj Q q '' iqpFeasible A b) := by
    refine ⟨iqpObj Q q (WithLp.toLp 2 pStar), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have h1 := hpStar.le_of_feasible ((mem_iqpFeasible_iff_isQPFeasible A b y).mp hy)
    simpa [iqpObj_eq_qpObj] using h1
  have hfin : (iqpKKTSet Q q A b).Finite := by
    rw [hCstar_eq]
    exact Set.finite_singleton (WithLp.toLp 2 pStar)
  obtain ⟨xBar, hxBar_mem, hlim⟩ :=
    (iqpTrajectory_tendsto_kktSet hQ q A b hC hη hρ hbdd hx₀).2.2 hfin
  rw [hCstar_eq, Set.mem_singleton_iff] at hxBar_mem
  exact ⟨WithLp.toLp 2 pStar, hCstar_eq, hxBar_mem ▸ hlim⟩

/-- **Remark 3** (`rem:3`): if `Q` is symmetric and positive semidefinite with `minEigenvalue = 0`
and `ρ ≥ (1/4) * maxEigenvalue` (with `ρ > 0`), then `σ(Q) ⊆ [0, 4ρ]` and every trajectory
starting in `C` is bounded (`‖x(t) - x^*‖ ≤ ‖x^0 - x^*‖`), hence has a subsequence converging to a
global solution $\bar x \in C_*$ of the QP. -/
theorem remark_three_posSemidef_subseq {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (hQ_psd : Q.PosSemidef) (hmin0 : (Matrix.isHermitian_iff_isSymm.mpr hQ).minEigenvalue = 0)
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hC : (iqpFeasible A b).Nonempty) {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    (hρ_ge : (1 / 4 : ℝ) * (Matrix.isHermitian_iff_isSymm.mpr hQ).maxEigenvalue ≤ ρ)
    (hbdd : BddBelow (iqpObj Q q '' iqpFeasible A b))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ iqpFeasible A b) :
    ∃ (t : ℕ → ℝ) (xBar : EuclideanSpace ℝ (Fin n)),
      (∀ k, 0 ≤ t k) ∧ StrictMono t ∧ Tendsto t atTop atTop ∧
      xBar ∈ iqpFeasible A b ∧ IsMinOn (iqpObj Q q) (iqpFeasible A b) xBar ∧
      xBar ∈ iqpKKTSet Q q A b ∧
      Tendsto (fun k ↦ iqpTrajectory Q q A b hC η ρ x₀ (t k)) atTop (𝓝 xBar) := by
  let hH : Q.IsHermitian := hQ
  have hρ_lb : (1 / 4 : ℝ) * hH.maxEigenvalue ≤ ρ := hρ_ge
  have ⟨x_init, hx_init⟩ := hC
  have hne_poly : ((-A).halfspacePolyhedron (-b)).Nonempty := by
    refine ⟨x_init.ofLp, ?_⟩
    rw [Matrix.mem_halfspacePolyhedron_iff]
    intro i
    simpa [neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using hx_init i
  have hbdd_qp : BddBelow (Optimization.qpObj Q q.ofLp '' (-A).halfspacePolyhedron (-b)) := by
    obtain ⟨L, hL⟩ := hbdd
    refine ⟨L, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have hpC : WithLp.toLp 2 p ∈ iqpFeasible A b := fun i ↦ by
      rw [Matrix.mem_halfspacePolyhedron_iff] at hp
      simpa [neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using hp i
    have hval := hL ⟨WithLp.toLp 2 p, hpC, rfl⟩
    simpa [iqpObj_eq_qpObj] using hval
  obtain ⟨pStar, hpStar, hmin⟩ :=
    Optimization.exists_isMinOn_qpObj_of_bddBelow Q q.ofLp (-A) (-b) hne_poly hbdd_qp
  let xStar : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 pStar
  have hxStarC : xStar ∈ iqpFeasible A b := fun i ↦ by
    rw [Matrix.mem_halfspacePolyhedron_iff] at hpStar
    simpa [xStar, neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using hpStar i
  have hxStar_min : IsMinOn (iqpObj Q q) (iqpFeasible A b) xStar := fun y hy ↦ by
    have hy_poly : y.ofLp ∈ (-A).halfspacePolyhedron (-b) := by
      rw [Matrix.mem_halfspacePolyhedron_iff]
      intro i
      simpa [neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using hy i
    simpa [iqpObj_eq_qpObj, xStar] using hmin hy_poly
  have hxStar_kkt : xStar ∈ iqpKKTSet Q q A b :=
    mem_iqpKKTSet_of_isLocalMinOn hQ hxStarC hxStar_min.isLocalMinOn
  have hsub : spectrum ℝ Q ⊆ Set.Icc 0 (4 * ρ) := fun lam hlam ↦ by
    rw [hH.spectrum_real_eq_range_eigenvalues, Set.mem_range] at hlam
    obtain ⟨i, rfl⟩ := hlam
    exact ⟨hQ_psd.eigenvalues_nonneg i,
      (hH.eigenvalues_le_maxEigenvalue i).trans (by linarith [hρ_lb])⟩
  have hinter : (spectrum ℝ Q ∩ {0, 4 * ρ}).Nonempty := by
    refine ⟨0, ?_, Set.mem_insert _ _⟩
    obtain ⟨i, hi⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
    change hH.minEigenvalue = 0 at hmin0
    rw [hmin0] at hi
    exact hi.symm ▸ hH.eigenvalues_mem_spectrum_real i
  have hball : ∀ k : ℕ,
      iqpTrajectory Q q A b hC η ρ x₀ (k : ℝ) ∈ Metric.closedBall xStar ‖x₀ - xStar‖ := by
    intro k
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (iqpTrajectory_rate_trichotomy hQ q A b hC hη hρ x₀).2.1
      ⟨hsub, hinter⟩ xStar hxStar_kkt k (Nat.cast_nonneg k)
  obtain ⟨xBar, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall xStar ‖x₀ - xStar‖).tendsto_subseq hball
  have hmem_C : ∀ k : ℕ, iqpTrajectory Q q A b hC η ρ x₀ (φ k : ℝ) ∈ iqpFeasible A b := fun k ↦
    iqpFeasible_flow_invariant Q q A b hC hη ρ hx₀ (φ k : ℝ) (Nat.cast_nonneg _)
  have hxBar_C : xBar ∈ iqpFeasible A b := (isClosed_iqpFeasible A b).mem_of_tendsto hφ_lim
    (Filter.Eventually.of_forall hmem_C)
  have ht_lim : Tendsto (fun k ↦ (φ k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
  have hdist_thm := (iqpTrajectory_tendsto_kktSet hQ q A b hC hη hρ hbdd hx₀).1
  have hdist_sub : Tendsto (fun k ↦
      Metric.infDist (iqpTrajectory Q q A b hC η ρ x₀ (φ k : ℝ)) (iqpKKTSet Q q A b))
      atTop (𝓝 0) :=
    hdist_thm.comp ht_lim
  have hdist_xBar : Tendsto (fun k ↦
      Metric.infDist (iqpTrajectory Q q A b hC η ρ x₀ (φ k : ℝ)) (iqpKKTSet Q q A b))
      atTop (𝓝 (Metric.infDist xBar (iqpKKTSet Q q A b))) :=
    (Metric.continuous_infDist_pt (iqpKKTSet Q q A b)).continuousAt.tendsto.comp hφ_lim
  have hinf0 : Metric.infDist xBar (iqpKKTSet Q q A b) = 0 :=
    tendsto_nhds_unique hdist_xBar hdist_sub
  have hxBar_kkt : xBar ∈ iqpKKTSet Q q A b :=
    ((isClosed_iqpKKTSet Q q A b).mem_iff_infDist_zero ⟨xStar, hxStar_kkt⟩).mpr hinf0
  have hxBar_min : IsMinOn (iqpObj Q q) (iqpFeasible A b) xBar := by
    obtain ⟨lam, hstat, hxC, hlam, hcomp⟩ := hxBar_kkt
    have hcomp' := (dotProduct_sub_eq_zero_iff hxC hlam).mp hcomp
    have hgrad : q.ofLp + Q *ᵥ xBar.ofLp + (-A)ᵀ *ᵥ lam = 0 := by
      have h := congrArg WithLp.ofLp hstat
      ext j
      have hj := congrFun h j
      simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_zero, Pi.sub_apply,
        Pi.add_apply, Pi.zero_apply] at hj
      simp only [Pi.add_apply, Matrix.transpose_neg, Matrix.neg_mulVec, Pi.neg_apply,
        Pi.zero_apply]
      change (Q *ᵥ xBar.ofLp) j + q.ofLp j - (Aᵀ *ᵥ lam) j = 0 at hj
      linarith
    have hkkt_qp : Optimization.IsQPKKT Q q.ofLp (-A) (-b) xBar.ofLp lam :=
      ⟨(mem_iqpFeasible_iff_isQPFeasible A b xBar).mp hxC, hlam,
        fun i ↦ by
          have h1 := hcomp' i
          simp only [neg_mulVec, Pi.neg_apply]
          linarith,
        hgrad⟩
    have hopt := Optimization.isQPPrimalOpt_of_isQPKKT hQ_psd hkkt_qp
    intro y hy
    have h1 := hopt.le_of_feasible ((mem_iqpFeasible_iff_isQPFeasible A b y).mp hy)
    simpa [iqpObj_eq_qpObj] using h1
  exact ⟨fun k ↦ (φ k : ℝ), xBar, fun k ↦ Nat.cast_nonneg _,
    fun a b hab ↦ Nat.cast_lt.mpr (hφ_mono hab), ht_lim, hxBar_C, hxBar_min, hxBar_kkt, hφ_lim⟩

/-- **Remark 4** (`rem:4`): if symmetric `Q` is not positive semidefinite, then for every `ρ > 0`
one has `¬ spectrum ℝ Q ⊆ Set.Icc 0 (4 * ρ)` and `0 < spectralRate Q ρ`, giving the exponential
growth bound `‖x(t) - x^*‖ / ‖x^0 - x^*‖ ≤ exp((α / η) t)` whenever `x^0 ≠ x^*`. -/
theorem remark_four_not_posSemidef {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (hnot_psd : ¬ Q.PosSemidef)
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hC : (iqpFeasible A b).Nonempty) {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ¬ spectrum ℝ Q ⊆ Set.Icc 0 (4 * ρ) ∧ 0 < spectralRate Q ρ ∧
    ∀ xStar ∈ iqpKKTSet Q q A b, x₀ ≠ xStar → ∀ t ≥ (0 : ℝ),
      ‖iqpTrajectory Q q A b hC η ρ x₀ t - xStar‖ / ‖x₀ - xStar‖ ≤
        Real.exp ((spectralRate Q ρ / η) * t) := by
  let hH : Q.IsHermitian := hQ
  have hnot_sub : ¬ spectrum ℝ Q ⊆ Set.Icc 0 (4 * ρ) := fun hsub ↦ by
    apply hnot_psd
    rw [hH.posSemidef_iff_eigenvalues_nonneg]
    intro i
    exact (hsub (hH.eigenvalues_mem_spectrum_real i)).1
  have htri := (iqpTrajectory_rate_trichotomy hQ q A b hC hη hρ x₀).2.2 hnot_sub
  exact ⟨hnot_sub, htri.1, fun xStar hxStar hne ↦ (htri.2 xStar hxStar).2 hne⟩

end RemarksAndErratum

end Papers.arxiv_2609_06088
