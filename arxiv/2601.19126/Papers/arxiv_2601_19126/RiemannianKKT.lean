module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Parastoo Sadeghi, Guodong Shi,
   "How Entanglement Reshapes the Geometry of Quantum Differential Privacy", arXiv:2601.19126
   (v2), https://arxiv.org/abs/2601.19126. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19126.RiemannianGradients

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Riemannian KKT Optimality Conditions for Privacy Energies (Theorem 3)

Formalization of Theorem 3 (`\label{thm:manifold-opt-Jmax}`, Equations `\eqref{eq:ST-U}`–
`\eqref{eq:ST-lambda-min}`, Section 3.2, `main.tex:414-430`), Appendix D Step 3
(`main.tex:1053-1110`), and Appendix E (`main.tex:1175-1182`) of `arXiv:2601.19126v2`:

1. **Riemannian KKT conditions**: `KKTMaxCond` and `KKTMinCond`, encoding unitary stationarity
   `(ST-U)`, Schmidt-weight stationarity `(ST-λ)` (both interior `0 < lam j` and boundary
   `lam j = 0`), primal feasibility `(PF)`, dual feasibility `(DF)`, and complementary slackness
   `(CS)`.
2. **Simplex-entropy KKT sufficiency**: `kkt_simplex_max_sufficient`,
   `kkt_simplex_min_sufficient`, `KKTMaxCond.simplex_sufficient`, and
   `KKTMinCond.simplex_sufficient`, proving global optimality over
   $\Delta_N \cap \{\mathbf{H}(\lambda) \ge s\}$ from the KKT multipliers $(\nu^*, \xi^*, \eta^*)$.
3. **KKT necessity and witnesses**: see `RiemannianKKTNecessity.lean` for
   `kkt_max_necessary`, `kkt_min_necessary`, `exists_kktMaxCond_witness`, and
   `exists_kktMinCond_witness`.

## Source correspondence

From `main.tex` (`arXiv:2601.19126v2`):
- Theorem 3 (`\label{thm:manifold-opt-Jmax}`, `\label{eq:ST-U}`–`\label{eq:ST-lambda-min}`,
  Section 3.2, `main.tex:414-430`), Appendix D Step 3 (`main.tex:1053-1110`), & Appendix E
  (`main.tex:1175-1182`): `KKTMaxCond`, `KKTMinCond`, `kkt_simplex_max_sufficient`,
  `kkt_simplex_min_sufficient`, `KKTMaxCond.simplex_sufficient`, `KKTMinCond.simplex_sufficient`.

## Formalization Notes

Theorem 3 (`main.tex:414-430`) omits the regularity hypothesis $s < \log N$ for KKT necessity; see
`thm3_log_card_counterexample` in `Papers/arxiv_2601_19126/RiemannianKKTNecessity.lean` and
`Papers/arxiv_2601_19126/README.md`.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2601_19126

/-! ### Riemannian KKT Conditions (Theorem 3) -/

section RiemannianKKTConditions

/-- **Theorem 3 (`\label{thm:manifold-opt-Jmax}`, maximization KKT conditions)**:
stationarity `(ST-U)`, interior and boundary `(ST-λ)`, primal feasibility `(PF)`, dual feasibility
`(DF)`, and complementary slackness `(CS)` with Lagrange multipliers `(ν*, ξ*, η*)`
(Equations `\eqref{eq:ST-U}`–`\eqref{eq:CS}`, `main.tex:414-430`). -/
structure KKTMaxCond {N : ℕ} (KA KB : Matrix (Fin N) (Fin N) ℂ) (s : ℝ)
    (lam : Fin N → ℝ) (UA UB : Matrix.unitaryGroup (Fin N) ℂ)
    (nu xi : ℝ) (eta : Fin N → ℝ) : Prop where
  /-- `(ST-U)`: vanishing Riemannian gradients on `U(H_A)` and `U(H_B)`. -/
  st_UA : riemannianGradUnitary UA.1 (euclidGradUA KA KB lam UA.1 UB.1) = 0
  /-- `(ST-U)`: vanishing Riemannian gradient on `U(H_B)`. -/
  st_UB : riemannianGradUnitary UB.1 (euclidGradUB KA KB lam UA.1 UB.1) = 0
  /-- `(ST-λ)`: stationarity with respect to positive Schmidt weights `λ_j > 0`. -/
  st_lambda : ∀ j : Fin N, 0 < lam j →
    euclidGradLambda KA KB lam UA.1 UB.1 j = nu - eta j + xi * (1 + Real.log (lam j))
  /-- `(ST-λ₀)`: boundary stationarity at `λ_j = 0`. -/
  st_lambda_zero : ∀ j : Fin N, lam j = 0 →
    (rotatedObs UA.1 KA j j * rotatedObs UB.1 KB j j).re = nu - eta j
  /-- Boundary entropy constraint qualification: `λ_j = 0` implies `ξ = 0`. -/
  st_zero_xi : ∀ j : Fin N, lam j = 0 → xi = 0
  /-- Vanishing of the cross-term diagonal at `λ_j = 0`. -/
  st_cross_zero : ∀ j : Fin N, lam j = 0 →
    ((rotatedObs UA.1 KA * sqrtDiag lam * rotatedObs UB.1 KB +
      rotatedObs UB.1 KB * sqrtDiag lam * rotatedObs UA.1 KA) j j).re = 0
  /-- `(PF)`: nonnegativity of Schmidt weights `λ_j ≥ 0`. -/
  pf_nonneg : ∀ j : Fin N, 0 ≤ lam j
  /-- `(PF)`: unit-trace normalization `∑ j, λ_j = 1`. -/
  pf_sum : ∑ j : Fin N, lam j = 1
  /-- `(PF)`: entanglement entropy constraint `H(λ) ≥ s`. -/
  pf_entropy : s ≤ shannonEntropyVec lam
  /-- `(DF)`: dual nonnegativity `η_j ≥ 0`. -/
  df_eta : ∀ j : Fin N, 0 ≤ eta j
  /-- `(DF)`: dual nonnegativity `ξ ≥ 0`. -/
  df_xi : 0 ≤ xi
  /-- `(CS)`: complementary slackness `η_j λ_j = 0`. -/
  cs_eta : ∀ j : Fin N, eta j * lam j = 0
  /-- `(CS)`: complementary slackness `ξ (H(λ) - s) = 0`. -/
  cs_xi : xi * (shannonEntropyVec lam - s) = 0

/-- **Theorem 3 (`\label{thm:manifold-opt-Jmax}`, minimization KKT conditions)**:
identical to `KKTMaxCond` with reversed signs on `η_j` and `ξ` in `(ST-λ)` and boundary
stationarity (Equation `\eqref{eq:ST-lambda-min}`, `main.tex:425-428`). -/
structure KKTMinCond {N : ℕ} (KA KB : Matrix (Fin N) (Fin N) ℂ) (s : ℝ)
    (lam : Fin N → ℝ) (UA UB : Matrix.unitaryGroup (Fin N) ℂ)
    (nu xi : ℝ) (eta : Fin N → ℝ) : Prop where
  /-- `(ST-U)`: vanishing Riemannian gradient on `U(H_A)`. -/
  st_UA : riemannianGradUnitary UA.1 (euclidGradUA KA KB lam UA.1 UB.1) = 0
  /-- `(ST-U)`: vanishing Riemannian gradient on `U(H_B)`. -/
  st_UB : riemannianGradUnitary UB.1 (euclidGradUB KA KB lam UA.1 UB.1) = 0
  /-- `(ST-λ)`: stationarity with respect to positive Schmidt weights `λ_j > 0`. -/
  st_lambda : ∀ j : Fin N, 0 < lam j →
    euclidGradLambda KA KB lam UA.1 UB.1 j = nu + eta j - xi * (1 + Real.log (lam j))
  /-- `(ST-λ₀)`: boundary stationarity at `λ_j = 0`. -/
  st_lambda_zero : ∀ j : Fin N, lam j = 0 →
    (rotatedObs UA.1 KA j j * rotatedObs UB.1 KB j j).re = nu + eta j
  /-- Boundary entropy constraint qualification: `λ_j = 0` implies `ξ = 0`. -/
  st_zero_xi : ∀ j : Fin N, lam j = 0 → xi = 0
  /-- Vanishing of the cross-term diagonal at `λ_j = 0`. -/
  st_cross_zero : ∀ j : Fin N, lam j = 0 →
    ((rotatedObs UA.1 KA * sqrtDiag lam * rotatedObs UB.1 KB +
      rotatedObs UB.1 KB * sqrtDiag lam * rotatedObs UA.1 KA) j j).re = 0
  /-- `(PF)`: nonnegativity of Schmidt weights `λ_j ≥ 0`. -/
  pf_nonneg : ∀ j : Fin N, 0 ≤ lam j
  /-- `(PF)`: unit-trace normalization `∑ j, λ_j = 1`. -/
  pf_sum : ∑ j : Fin N, lam j = 1
  /-- `(PF)`: entanglement entropy constraint `H(λ) ≥ s`. -/
  pf_entropy : s ≤ shannonEntropyVec lam
  /-- `(DF)`: dual nonnegativity `η_j ≥ 0`. -/
  df_eta : ∀ j : Fin N, 0 ≤ eta j
  /-- `(DF)`: dual nonnegativity `ξ ≥ 0`. -/
  df_xi : 0 ≤ xi
  /-- `(CS)`: complementary slackness `η_j λ_j = 0`. -/
  cs_eta : ∀ j : Fin N, eta j * lam j = 0
  /-- `(CS)`: complementary slackness `ξ (H(λ) - s) = 0`. -/
  cs_xi : xi * (shannonEntropyVec lam - s) = 0

/-- Elementary convexity bound for `x ↦ x log x`: for `x > 0` and `y ≥ 0`,
`Real.negMulLog y - Real.negMulLog x ≤ -(1 + Real.log x) * (y - x)`. -/
lemma negMulLog_sub_le_linear {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    Real.negMulLog y - Real.negMulLog x ≤ -(1 + Real.log x) * (y - x) := by
  rcases eq_or_lt_of_le hy with rfl | hypos
  · simp only [Real.negMulLog_def, Real.log_zero, mul_zero, zero_sub]
    have hlog : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx
    nlinarith
  · simp only [Real.negMulLog_def]
    have hlog : Real.log (x / y) ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx hypos)
    rw [Real.log_div hx.ne' hypos.ne'] at hlog
    have hmul : y * (Real.log x - Real.log y) ≤ y * (x / y - 1) :=
      mul_le_mul_of_nonneg_left hlog hypos.le
    have hydiv : y * (x / y - 1) = x - y := by field_simp [hypos.ne']
    rw [hydiv] at hmul
    linarith

/-- **Sufficiency of simplex-entropy KKT conditions for maximization (`main.tex:1053-1110`)**:
if `lam` satisfies the simplex-entropy KKT conditions for `μ : Fin N → ℝ` with multipliers
`(nu, xi, eta)` (where `lam_j = 0 → xi = 0`), then `∑ j, μ_j lam'_j ≤ ∑ j, μ_j lam_j` for
every feasible distribution `lam'`. -/
theorem kkt_simplex_max_sufficient {N : ℕ} (μ lam : Fin N → ℝ) (s nu xi : ℝ) (eta : Fin N → ℝ)
    (hstat : ∀ j : Fin N, μ j = nu - eta j + xi * (if 0 < lam j then 1 + Real.log (lam j) else 0))
    (hzero_xi : ∀ j : Fin N, lam j = 0 → xi = 0)
    (hlam0 : ∀ j : Fin N, 0 ≤ lam j) (hlam1 : ∑ j : Fin N, lam j = 1)
    (heta0 : ∀ j : Fin N, 0 ≤ eta j) (hxi0 : 0 ≤ xi)
    (hcs_eta : ∀ j : Fin N, eta j * lam j = 0)
    (hcs_xi : xi * (shannonEntropyVec lam - s) = 0)
    {lam' : Fin N → ℝ} (hlam'0 : ∀ j : Fin N, 0 ≤ lam' j)
    (hlam'1 : ∑ j : Fin N, lam' j = 1) (hlam'_ent : s ≤ shannonEntropyVec lam') :
    ∑ j : Fin N, μ j * lam' j ≤ ∑ j : Fin N, μ j * lam j := by
  have hdiff :
      ∑ j : Fin N, μ j * (lam' j - lam j) =
        nu * (∑ j : Fin N, lam' j - ∑ j : Fin N, lam j) -
          ∑ j : Fin N, eta j * lam' j + ∑ j : Fin N, eta j * lam j +
          xi * ∑ j : Fin N,
            (if 0 < lam j then 1 + Real.log (lam j) else 0) * (lam' j - lam j) := by
    simp only [hstat, add_mul, sub_mul, mul_sub, mul_assoc, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have hent_bound :
      xi * ∑ j : Fin N, (if 0 < lam j then 1 + Real.log (lam j) else 0) * (lam' j - lam j) ≤
        xi * (shannonEntropyVec lam - shannonEntropyVec lam') := by
    rcases eq_or_lt_of_le hxi0 with rfl | hxipos
    · simp
    · refine mul_le_mul_of_nonneg_left ?_ hxipos.le
      simp only [shannonEntropyVec_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hjpos : 0 < lam j := by
        rcases eq_or_lt_of_le (hlam0 j) with h0 | hpos
        · exact absurd (hzero_xi j h0.symm) hxipos.ne'
        · exact hpos
      simp only [hjpos, ite_true]
      have hconv := negMulLog_sub_le_linear hjpos (hlam'0 j)
      linarith
  have heta_nonneg : 0 ≤ ∑ j : Fin N, eta j * lam' j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (heta0 j) (hlam'0 j)
  have hcs_eta_sum : ∑ j : Fin N, eta j * lam j = 0 :=
    Finset.sum_eq_zero fun j _ ↦ hcs_eta j
  have hxi_s : xi * (shannonEntropyVec lam - shannonEntropyVec lam') ≤ 0 := by
    have hle : shannonEntropyVec lam - shannonEntropyVec lam' ≤ shannonEntropyVec lam - s :=
      sub_le_sub_left hlam'_ent _
    calc xi * (shannonEntropyVec lam - shannonEntropyVec lam')
        ≤ xi * (shannonEntropyVec lam - s) := mul_le_mul_of_nonneg_left hle hxi0
      _ = 0 := hcs_xi
  have hsum_diff_le : ∑ j : Fin N, μ j * (lam' j - lam j) ≤ 0 := by
    rw [hdiff, hlam'1, hlam1, sub_self, mul_zero, zero_sub, hcs_eta_sum, add_zero]
    linarith
  simp only [mul_sub, Finset.sum_sub_distrib, sub_nonpos] at hsum_diff_le
  exact hsum_diff_le

/-- **Sufficiency of simplex-entropy KKT conditions for minimization (`main.tex:1175-1182`)**:
if `lam` satisfies the simplex-entropy minimization KKT conditions for `μ̃ : Fin N → ℝ` with
multipliers `(nu, xi, eta)`, then `∑ j, μ̃_j lam_j ≤ ∑ j, μ̃_j lam'_j` for every feasible
distribution `lam'`. -/
theorem kkt_simplex_min_sufficient {N : ℕ} (μt lam : Fin N → ℝ) (s nu xi : ℝ) (eta : Fin N → ℝ)
    (hstat : ∀ j : Fin N, μt j = nu + eta j - xi * (if 0 < lam j then 1 + Real.log (lam j) else 0))
    (hzero_xi : ∀ j : Fin N, lam j = 0 → xi = 0)
    (hlam0 : ∀ j : Fin N, 0 ≤ lam j) (hlam1 : ∑ j : Fin N, lam j = 1)
    (heta0 : ∀ j : Fin N, 0 ≤ eta j) (hxi0 : 0 ≤ xi)
    (hcs_eta : ∀ j : Fin N, eta j * lam j = 0)
    (hcs_xi : xi * (shannonEntropyVec lam - s) = 0)
    {lam' : Fin N → ℝ} (hlam'0 : ∀ j : Fin N, 0 ≤ lam' j)
    (hlam'1 : ∑ j : Fin N, lam' j = 1) (hlam'_ent : s ≤ shannonEntropyVec lam') :
    ∑ j : Fin N, μt j * lam j ≤ ∑ j : Fin N, μt j * lam' j := by
  have hmax := kkt_simplex_max_sufficient (fun j ↦ -μt j) lam s (-nu) xi eta
    (fun j ↦ by have h := hstat j; linarith)
    hzero_xi hlam0 hlam1 heta0 hxi0 hcs_eta hcs_xi hlam'0 hlam'1 hlam'_ent
  simp only [neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff] at hmax
  exact hmax

/-- Sufficiency of `KKTMaxCond` on diagonal observables at `U_A = U_B = I` over
`Δ_N ∩ {H(λ) ≥ s}` (`main.tex:1053-1110`). -/
theorem KKTMaxCond.simplex_sufficient {N : ℕ} {α β : Fin N → ℝ} {s : ℝ}
    {lam : Fin N → ℝ} {nu xi : ℝ} {eta : Fin N → ℝ}
    (hkkt : KKTMaxCond (Matrix.diagonal fun j ↦ (α j : ℂ))
      (Matrix.diagonal fun j ↦ (β j : ℂ)) s lam 1 1 nu xi eta)
    {lam' : Fin N → ℝ} (hlam'0 : ∀ j : Fin N, 0 ≤ lam' j)
    (hlam'1 : ∑ j : Fin N, lam' j = 1) (hlam'_ent : s ≤ shannonEntropyVec lam') :
    ∑ j : Fin N, (α j * β j) * lam' j ≤ ∑ j : Fin N, (α j * β j) * lam j := by
  refine kkt_simplex_max_sufficient (fun j ↦ α j * β j) lam s nu xi eta (fun j ↦ ?_)
    hkkt.st_zero_xi hkkt.pf_nonneg hkkt.pf_sum hkkt.df_eta hkkt.df_xi hkkt.cs_eta hkkt.cs_xi
    hlam'0 hlam'1 hlam'_ent
  rcases eq_or_lt_of_le (hkkt.pf_nonneg j) with h0 | hpos
  · have hj0 : lam j = 0 := h0.symm
    simp only [hj0, lt_self_iff_false, ↓reduceIte, mul_zero, add_zero]
    have hst0 := hkkt.st_lambda_zero j hj0
    simp only [rotatedObs_def, Submonoid.coe_one, Matrix.conjTranspose_one, Matrix.one_mul,
      Matrix.mul_one, Matrix.diagonal_apply_eq] at hst0
    rwa [← Complex.ofReal_mul, Complex.ofReal_re] at hst0
  · simp only [hpos, ↓reduceIte]
    have hst := hkkt.st_lambda j hpos
    simp only [Submonoid.coe_one] at hst
    rw [euclidGradLambda_diagonal_eye α β lam hpos] at hst
    exact hst

/-- Sufficiency of `KKTMinCond` on diagonal observables at `U_A = U_B = I` over
`Δ_N ∩ {H(λ) ≥ s}` (`main.tex:1175-1182`). -/
theorem KKTMinCond.simplex_sufficient {N : ℕ} {α β : Fin N → ℝ} {s : ℝ}
    {lam : Fin N → ℝ} {nu xi : ℝ} {eta : Fin N → ℝ}
    (hkkt : KKTMinCond (Matrix.diagonal fun j ↦ (α j : ℂ))
      (Matrix.diagonal fun j ↦ (β j : ℂ)) s lam 1 1 nu xi eta)
    {lam' : Fin N → ℝ} (hlam'0 : ∀ j : Fin N, 0 ≤ lam' j)
    (hlam'1 : ∑ j : Fin N, lam' j = 1) (hlam'_ent : s ≤ shannonEntropyVec lam') :
    ∑ j : Fin N, (α j * β j) * lam j ≤ ∑ j : Fin N, (α j * β j) * lam' j := by
  refine kkt_simplex_min_sufficient (fun j ↦ α j * β j) lam s nu xi eta (fun j ↦ ?_)
    hkkt.st_zero_xi hkkt.pf_nonneg hkkt.pf_sum hkkt.df_eta hkkt.df_xi hkkt.cs_eta hkkt.cs_xi
    hlam'0 hlam'1 hlam'_ent
  rcases eq_or_lt_of_le (hkkt.pf_nonneg j) with h0 | hpos
  · have hj0 : lam j = 0 := h0.symm
    simp only [hj0, lt_self_iff_false, ↓reduceIte, mul_zero, sub_zero]
    have hst0 := hkkt.st_lambda_zero j hj0
    simp only [rotatedObs_def, Submonoid.coe_one, Matrix.conjTranspose_one, Matrix.one_mul,
      Matrix.mul_one, Matrix.diagonal_apply_eq] at hst0
    rwa [← Complex.ofReal_mul, Complex.ofReal_re] at hst0
  · simp only [hpos, ↓reduceIte]
    have hst := hkkt.st_lambda j hpos
    simp only [Submonoid.coe_one] at hst
    rw [euclidGradLambda_diagonal_eye α β lam hpos] at hst
    exact hst

end RiemannianKKTConditions

end Papers.arxiv_2601_19126
