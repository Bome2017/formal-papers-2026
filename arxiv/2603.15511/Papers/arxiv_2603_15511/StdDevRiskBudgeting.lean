module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Fassino, Pierpaolo Uberti, "Some
   general results on risk budgeting portfolios", arXiv:2603.15511 (v1),
   https://arxiv.org/abs/2603.15511. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15511.GeneralRiskBudgeting
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Standard-Deviation Risk Budgeting Portfolios

Formalization of Section 3.1 ("The case of the standard deviation") and Theorem `\label{normrest}`
from Section 3.2 of Claudia Fassino and Pierpaolo Uberti, *Some general results on risk budgeting
portfolios* (`arXiv:2603.15511v1`).

## Main declarations

- `Papers.arxiv_2603_15511.stdDevRiskContrib`, `Papers.arxiv_2603_15511.portfolioVariance`,
  `Papers.arxiv_2603_15511.portfolioStdDev`: variance-scaled risk contributions
  $\mathrm{diag}(\mathbf{x}) V \mathbf{x}$, quadratic variance $\mathbf{x}^t V \mathbf{x}$,
  standard deviation $\sqrt{\mathbf{x}^t V \mathbf{x}}$, and the Euler equivalence bridge.
- `Papers.arxiv_2603_15511.exampleOneCovMatrix`,
  `Papers.arxiv_2603_15511.exampleOneCovMatrix_posDef`,
  `Papers.arxiv_2603_15511.exampleOne_simplex_negative_rc_and_decrease`,
  `Papers.arxiv_2603_15511.exists_mem_interiorPortfolioSimplex_exampleOne_rc_eq_zero`: Remark 5
  and Example 1, proving positive definiteness via rational $L D L^t$
  factorization and IVT existence of an interior zero-risk-contribution portfolio.
- `Papers.arxiv_2603_15511.stdDevD1`, `Papers.arxiv_2603_15511.stdDevD2`,
  `Papers.arxiv_2603_15511.stdDevD3`, `Papers.arxiv_2603_15511.stdDevQuartic`,
  `Papers.arxiv_2603_15511.stdDevCubic`: exact step expansion, quartic and cubic norm-square
  identities, inequality equivalences, and real-root / step-existence results.
- `Papers.arxiv_2603_15511.tendsto_riskDelta_stdDev_zero`,
  `Papers.arxiv_2603_15511.cauchySeq_stdDev_iterate`,
  `Papers.arxiv_2603_15511.stdDevRiskContrib_limit_eq`: Theorem 4, the
  Cauchy convergence theorem, and Theorem `\label{lallo}`.
- `Papers.arxiv_2603_15511.mem_portfolioSimplex_step_stdDev_iff`,
  `Papers.arxiv_2603_15511.mem_portfolioSimplex_step_stdDev_iff_le_inf'`,
  `Papers.arxiv_2603_15511.mem_portfolioSimplex_step_stdDev_of_le_inf'`: Theorem
  `\label{normrest}` (pointwise and nonempty `Finset.inf'` simplex step-size bounds).

## Formalization Notes

In `arXiv:2603.15511v1`, line 451 writes $Q(k_n) < 0 \iff \|\Delta(\mathbf{x}_{n+1})\|_2^2 \le
L^2 \|\Delta(\mathbf{x}_n)\|_2^2$ and $C(k_n) < 0 \iff \|\Delta(\mathbf{x}_{n+1})\|_2^2 \le
\|\Delta(\mathbf{x}_n)\|_2^2$. In fact, $\|\Delta(\mathbf{x}_{n+1})\|_2^2 - L^2
\|\Delta(\mathbf{x}_n)\|_2^2 = Q(k_n)$ (matching $\le$ for $Q \le 0$ and $<$ for $Q < 0$) and
$\|\Delta(\mathbf{x}_{n+1})\|_2^2 - \|\Delta(\mathbf{x}_n)\|_2^2 = k_n C(k_n)$ (matching lines
483–487 and Footnote 5). In Example 1 (lines 394 and 402), the printed 4-decimal vectors sum to
$1.0001$; replacing $0.3147$ by $0.3146$ yields exact unit-sum interior simplex portfolios. In
Theorem `\label{normrest}`, the minima require $k_n \ne 0$ and $\Delta(\mathbf{x}_n) \ne
\mathbf{0}$ so both filtered index sets are nonempty.
-/

public section

namespace Papers.arxiv_2603_15511

open Filter Topology
open scoped Matrix

section StdDevRiskContrib

variable {N : ℕ}

/-- Variance-scaled marginal risk contributions
$\mathrm{RC}(\mathbf{x}) = \mathrm{diag}(\mathbf{x}) V \mathbf{x}$ (Section 3.1, line 364). -/
noncomputable def stdDevRiskContrib (V : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i : Fin N ↦ x.ofLp i * (V *ᵥ x.ofLp) i

theorem stdDevRiskContrib_def (V : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    stdDevRiskContrib V x = WithLp.toLp 2 fun i : Fin N ↦ x.ofLp i * (V *ᵥ x.ofLp) i := by
  rfl

@[simp, grind =]
theorem stdDevRiskContrib_apply (V : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    (stdDevRiskContrib V x).ofLp i = x.ofLp i * (V *ᵥ x.ofLp) i := by
  rfl

theorem stdDevRiskContrib_eq_diagonal_mulVec (V : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    (stdDevRiskContrib V x).ofLp = Matrix.diagonal x.ofLp *ᵥ (V *ᵥ x.ofLp) := by
  ext i; simp [Matrix.mulVec_diagonal]

theorem continuous_stdDevRiskContrib (V : Matrix (Fin N) (Fin N) ℝ) :
    Continuous (stdDevRiskContrib V) := by
  refine (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  let L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
    ∑ j : Fin N, V i j • EuclideanSpace.proj (𝕜 := ℝ) j
  have hVx : (fun x : EuclideanSpace ℝ (Fin N) ↦ (V *ᵥ x.ofLp) i) = L := by
    funext x
    simp [L, Matrix.mulVec, dotProduct, sum_apply, smul_eq_mul]
  have heq : (fun x : EuclideanSpace ℝ (Fin N) ↦ x.ofLp i * (V *ᵥ x.ofLp) i) =
      fun x ↦ x.ofLp i * L x := by
    funext x
    rw [← hVx]
  rw [heq]
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul L.continuous

/-- Portfolio variance $\mathbf{x}^t V \mathbf{x}$. -/
noncomputable def portfolioVariance (V : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  dotProduct x.ofLp (V *ᵥ x.ofLp)

theorem portfolioVariance_def (V : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    portfolioVariance V x = dotProduct x.ofLp (V *ᵥ x.ofLp) := by
  rfl

/-- Portfolio standard deviation $\sigma(\mathbf{x}) = \sqrt{\mathbf{x}^t V \mathbf{x}}$. -/
noncomputable def portfolioStdDev (V : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.sqrt (portfolioVariance V x)

theorem portfolioStdDev_def (V : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    portfolioStdDev V x = Real.sqrt (portfolioVariance V x) := by
  rfl

theorem sum_stdDevRiskContrib_eq_portfolioVariance (V : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    ∑ i : Fin N, (stdDevRiskContrib V x).ofLp i = portfolioVariance V x := by
  rfl

theorem portfolioVariance_nonneg {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosSemidef)
    (x : EuclideanSpace ℝ (Fin N)) : 0 ≤ portfolioVariance V x := by
  simpa [portfolioVariance_def] using hV.dotProduct_mulVec_nonneg x.ofLp

theorem portfolioVariance_pos {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) : 0 < portfolioVariance V x := by
  have hx_ne : x.ofLp ≠ 0 := fun h ↦ hx (WithLp.ofLp_injective 2 (by simpa using h))
  simpa [portfolioVariance_def] using hV.dotProduct_mulVec_pos hx_ne

theorem portfolioStdDev_pos {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) : 0 < portfolioStdDev V x :=
  Real.sqrt_pos.mpr (portfolioVariance_pos hV hx)

theorem portfolioStdDev_sq_eq_portfolioVariance {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef)
    (x : EuclideanSpace ℝ (Fin N)) : portfolioStdDev V x ^ 2 = portfolioVariance V x :=
  Real.sq_sqrt (portfolioVariance_nonneg hV.posSemidef x)

theorem continuous_portfolioVariance (V : Matrix (Fin N) (Fin N) ℝ) :
    Continuous (portfolioVariance V) := by
  let L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := ∑ i : Fin N, EuclideanSpace.proj i
  have heq : portfolioVariance V = L ∘ stdDevRiskContrib V := by
    funext x
    simp [L, sum_apply, ← sum_stdDevRiskContrib_eq_portfolioVariance]
  rw [heq]
  exact L.continuous.comp (continuous_stdDevRiskContrib V)

theorem continuous_portfolioStdDev (V : Matrix (Fin N) (Fin N) ℝ) :
    Continuous (portfolioStdDev V) :=
  (continuous_portfolioVariance V).sqrt

/-- Euler risk contributions $\sigma(\mathbf{x})^{-1}\mathrm{diag}(\mathbf{x})V\mathbf{x}$ sum
to $\sigma(\mathbf{x})$ when $V \succ 0$ and $\mathbf{x} \ne \mathbf{0}$. -/
theorem sum_inv_portfolioStdDev_smul_stdDevRiskContrib {V : Matrix (Fin N) (Fin N) ℝ}
    (hV : V.PosDef) {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    ∑ i : Fin N, ((portfolioStdDev V x)⁻¹ • stdDevRiskContrib V x).ofLp i =
      portfolioStdDev V x := by
  have hσ := (portfolioStdDev_pos hV hx).ne'
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    sum_stdDevRiskContrib_eq_portfolioVariance, ← portfolioStdDev_sq_eq_portfolioVariance hV x]
  field_simp [hσ]

/-- Euler risk contributions share the exact normalized risk-budgeting ratio with
`stdDevRiskContrib`. -/
theorem smul_inv_eulerRiskContrib_eq {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    (∑ i : Fin N, ((portfolioStdDev V x)⁻¹ • stdDevRiskContrib V x).ofLp i)⁻¹ •
        ((portfolioStdDev V x)⁻¹ • stdDevRiskContrib V x) =
      (∑ i : Fin N, (stdDevRiskContrib V x).ofLp i)⁻¹ • stdDevRiskContrib V x := by
  have hσ := (portfolioStdDev_pos hV hx).ne'
  rw [sum_inv_portfolioStdDev_smul_stdDevRiskContrib hV hx,
    sum_stdDevRiskContrib_eq_portfolioVariance, ← portfolioStdDev_sq_eq_portfolioVariance hV x,
    smul_smul]
  congr 1; field_simp [hσ]

theorem isRiskBudgetingPortfolio_euler_iff {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef)
    (xb : EuclideanSpace ℝ (Fin N)) {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    IsRiskBudgetingPortfolio (fun y ↦ (portfolioStdDev V y)⁻¹ • stdDevRiskContrib V y) xb x ↔
      IsRiskBudgetingPortfolio (stdDevRiskContrib V) xb x := by
  have htot1 : ∑ i : Fin N, ((portfolioStdDev V x)⁻¹ • stdDevRiskContrib V x).ofLp i ≠ 0 := by
    rw [sum_inv_portfolioStdDev_smul_stdDevRiskContrib hV hx]
    exact (portfolioStdDev_pos hV hx).ne'
  have htot2 : ∑ i : Fin N, (stdDevRiskContrib V x).ofLp i ≠ 0 := by
    rw [sum_stdDevRiskContrib_eq_portfolioVariance]; exact (portfolioVariance_pos hV hx).ne'
  rw [isRiskBudgetingPortfolio_iff_smul_inv_eq _ xb x htot1,
    isRiskBudgetingPortfolio_iff_smul_inv_eq _ xb x htot2, smul_inv_eulerRiskContrib_eq hV hx]

theorem riskDelta_euler_eq {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef)
    (xb : EuclideanSpace ℝ (Fin N)) {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    riskDelta (fun y ↦ (portfolioStdDev V y)⁻¹ • stdDevRiskContrib V y) xb x =
      (portfolioStdDev V x)⁻¹ • riskDelta (stdDevRiskContrib V) xb x := by
  have hσ := (portfolioStdDev_pos hV hx).ne'
  rw [riskDelta_def, riskDelta_def, sum_inv_portfolioStdDev_smul_stdDevRiskContrib hV hx,
    sum_stdDevRiskContrib_eq_portfolioVariance, ← portfolioStdDev_sq_eq_portfolioVariance hV x,
    smul_sub, smul_smul]
  congr 2; field_simp [hσ]

/-- Standard-deviation residual (lines 366, 368):
$\Delta(\mathbf{x}) = \mathrm{diag}(\mathbf{x})V\mathbf{x} -
(\mathbf{x}^t V \mathbf{x})\mathbf{x}^b$. -/
theorem riskDelta_stdDevRiskContrib_eq (V : Matrix (Fin N) (Fin N) ℝ)
    (xb x : EuclideanSpace ℝ (Fin N)) :
    riskDelta (stdDevRiskContrib V) xb x =
      stdDevRiskContrib V x - portfolioVariance V x • xb := by
  rw [riskDelta_def, sum_stdDevRiskContrib_eq_portfolioVariance]

theorem riskDelta_stdDevRiskContrib_apply (V : Matrix (Fin N) (Fin N) ℝ)
    (xb x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    (riskDelta (stdDevRiskContrib V) xb x).ofLp i =
      x.ofLp i * (V *ᵥ x.ofLp) i - dotProduct x.ofLp (V *ᵥ x.ofLp) * xb.ofLp i := by
  rw [riskDelta_stdDevRiskContrib_eq]; rfl

theorem continuous_riskDelta_stdDev (V : Matrix (Fin N) (Fin N) ℝ)
    (xb : EuclideanSpace ℝ (Fin N)) :
    Continuous (riskDelta (stdDevRiskContrib V) xb) :=
  continuous_riskDelta (continuous_stdDevRiskContrib V) xb

end StdDevRiskContrib

section RemarkFiveAndExampleOne

/-- **Remark 5 (general IVT principle, lines 371–372)**: between any $\mathbf{x}_0, \mathbf{x}_1
\in \mathring{S}$ with $\mathrm{RC}_i(\mathbf{x}_0) \le 0 \le \mathrm{RC}_i(\mathbf{x}_1)$, there
exists $\mathbf{x} \in \mathring{S}$ with $\mathrm{RC}_i(\mathbf{x}) = 0$. -/
theorem exists_mem_interiorPortfolioSimplex_stdDevRiskContrib_eq_zero_of_between {N : ℕ}
    (V : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) {x₀ x₁ : EuclideanSpace ℝ (Fin N)}
    (hx₀ : x₀ ∈ interiorPortfolioSimplex N) (hx₁ : x₁ ∈ interiorPortfolioSimplex N)
    (hle : (stdDevRiskContrib V x₀).ofLp i ≤ 0)
    (hge : 0 ≤ (stdDevRiskContrib V x₁).ofLp i) :
    ∃ x ∈ interiorPortfolioSimplex N, (stdDevRiskContrib V x).ofLp i = 0 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ (1 - t) • x₀ + t • x₁
  have hγ : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hf : Continuous fun t ↦ (stdDevRiskContrib V (γ t)).ofLp i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp ((continuous_stdDevRiskContrib V).comp hγ)
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (zero_le_one' ℝ) hf.continuousOn
    ⟨by simpa [γ] using hle, by simpa [γ] using hge⟩
  exact ⟨γ t, convex_interiorPortfolioSimplex N hx₀ hx₁ (sub_nonneg.mpr ht.2) ht.1 (by ring), hft⟩

/-- When $V$ is positive definite, every asset admits an interior portfolio with strictly
positive marginal risk contribution. -/
theorem exists_mem_interiorPortfolioSimplex_stdDevRiskContrib_pos {N : ℕ}
    {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef) (i : Fin N) :
    ∃ x ∈ interiorPortfolioSimplex N, 0 < (stdDevRiskContrib V x).ofLp i := by
  by_cases hN1 : N = 1
  · subst hN1
    refine ⟨barycenterPortfolio 1,
      barycenterPortfolio_mem_interiorPortfolioSimplex Nat.one_pos, ?_⟩
    obtain rfl : i = 0 := Fin.eq_zero i
    simpa [stdDevRiskContrib_apply, Matrix.mulVec, dotProduct] using hV.diag_pos (i := 0)
  · have hN_pos : 0 < N := Fin.pos i
    have hN_ge : 2 ≤ N := by omega
    have hN_real : (2 : ℝ) ≤ N := by exact_mod_cast hN_ge
    let M : ℝ := ∑ j : Fin N, |V i j|
    let ε : ℝ := min (1 / (2 * (N : ℝ))) (V i i / (2 * (M + 1)))
    have hVii : 0 < V i i := hV.diag_pos
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
    let x : EuclideanSpace ℝ (Fin N) :=
      WithLp.toLp 2 fun j : Fin N ↦ if j = i then 1 - ((N : ℝ) - 1) * ε else ε
    have hrem : ((N : ℝ) - 1) * ε < 1 / 2 := by
      calc ((N : ℝ) - 1) * ε
        _ ≤ ((N : ℝ) - 1) * (1 / (2 * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
        _ < (N : ℝ) * (1 / (2 * (N : ℝ))) := by gcongr; linarith
        _ = 1 / 2 := by field_simp [(by positivity : (N : ℝ) ≠ 0)]
    have hx_mem : x ∈ interiorPortfolioSimplex N := by
      rw [mem_interiorPortfolioSimplex_iff]
      refine ⟨fun j ↦ by dsimp [x]; split_ifs <;> linarith [hε_pos], ?_⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest : ∑ j ∈ Finset.univ.erase i, x.ofLp j = ((N : ℝ) - 1) * ε := by
        rw [Finset.sum_congr rfl fun j hj ↦
          ite_eq_right_iff.mpr (fun h ↦ False.elim (Finset.ne_of_mem_erase hj h)),
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
          nsmul_eq_mul, Nat.cast_sub hN_pos, Nat.cast_one]
      have hi_eq : x.ofLp i = 1 - ((N : ℝ) - 1) * ε := ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)
      rw [hi_eq, hrest]; ring
    refine ⟨x, hx_mem, mul_pos (((mem_interiorPortfolioSimplex_iff N x).mp hx_mem).1 i) ?_⟩
    have hsplit : (V *ᵥ x.ofLp) i =
        V i i * (1 - ((N : ℝ) - 1) * ε) + ∑ j ∈ Finset.univ.erase i, V i j * ε := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · simp [x]
      · refine Finset.sum_congr rfl fun j hj ↦ by simp [x, Finset.ne_of_mem_erase hj]
    have hsum_abs : |∑ j ∈ Finset.univ.erase i, V i j * ε| ≤ M * ε := by
      calc |∑ j ∈ Finset.univ.erase i, V i j * ε|
        _ ≤ ∑ j ∈ Finset.univ.erase i, |V i j * ε| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.univ.erase i, |V i j| * ε := by simp_rw [abs_mul, abs_of_pos hε_pos]
        _ ≤ ∑ j : Fin N, |V i j| * ε :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ by
            positivity
        _ = M * ε := by rw [← Finset.sum_mul]
    have hbound2 : M * ε < V i i / 2 := by
      calc M * ε
        _ ≤ M * (V i i / (2 * (M + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM_nn
        _ < (M + 1) * (V i i / (2 * (M + 1))) := by gcongr; linarith
        _ = V i i / 2 := by field_simp [(by positivity : M + 1 ≠ 0)]
    linarith [(abs_le.mp hsum_abs).1,
      (by nlinarith : V i i / 2 < V i i * (1 - ((N : ℝ) - 1) * ε))]

/-- **Remark 5 (`lines 371–372`)**: if $V \succ 0$ and $\mathrm{RC}_i(\mathbf{x}_0) \le 0$ for
some $\mathbf{x}_0 \in \mathring{S}$, then $\mathrm{RC}_i(\mathbf{x}) = 0$ for some
$\mathbf{x} \in \mathring{S}$. -/
theorem exists_mem_interiorPortfolioSimplex_stdDevRiskContrib_eq_zero_of_le_zero {N : ℕ}
    {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef) (i : Fin N)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ interiorPortfolioSimplex N)
    (hle : (stdDevRiskContrib V x₀).ofLp i ≤ 0) :
    ∃ x ∈ interiorPortfolioSimplex N, (stdDevRiskContrib V x).ofLp i = 0 := by
  obtain ⟨x₁, hx₁, hpos⟩ := exists_mem_interiorPortfolioSimplex_stdDevRiskContrib_pos hV i
  exact exists_mem_interiorPortfolioSimplex_stdDevRiskContrib_eq_zero_of_between V i hx₀ hx₁ hle
    hpos.le

private def sel5 {α : Type*} (a₀ a₁ a₂ a₃ a₄ : α) (i : Fin 5) : α :=
  if i = 0 then a₀ else if i = 1 then a₁ else if i = 2 then a₂ else if i = 3 then a₃ else a₄

@[simp] private lemma sel5_0 {α : Type*} (a₀ a₁ a₂ a₃ a₄ : α) :
    sel5 a₀ a₁ a₂ a₃ a₄ 0 = a₀ := rfl
@[simp] private lemma sel5_1 {α : Type*} (a₀ a₁ a₂ a₃ a₄ : α) :
    sel5 a₀ a₁ a₂ a₃ a₄ 1 = a₁ := by simp [sel5]
@[simp] private lemma sel5_2 {α : Type*} (a₀ a₁ a₂ a₃ a₄ : α) :
    sel5 a₀ a₁ a₂ a₃ a₄ 2 = a₂ := by simp [sel5]
@[simp] private lemma sel5_3 {α : Type*} (a₀ a₁ a₂ a₃ a₄ : α) :
    sel5 a₀ a₁ a₂ a₃ a₄ 3 = a₃ := by simp [sel5]
@[simp] private lemma sel5_4 {α : Type*} (a₀ a₁ a₂ a₃ a₄ : α) :
    sel5 a₀ a₁ a₂ a₃ a₄ 4 = a₄ := by simp [sel5]

/-- The $5 \times 5$ covariance matrix $V$ of Example 1 (`\label{es1}`, lines 379–383). -/
noncomputable def exampleOneCovMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of (sel5
    (sel5 (1137 / 10000) (-289 / 10000) (295 / 10000) (279 / 10000) (437 / 10000))
    (sel5 (-289 / 10000) (255 / 10000) (-337 / 10000) (-156 / 10000) (-159 / 10000))
    (sel5 (295 / 10000) (-337 / 10000) (1002 / 10000) (68 / 10000) (427 / 10000))
    (sel5 (279 / 10000) (-156 / 10000) (68 / 10000) (281 / 10000) (262 / 10000))
    (sel5 (437 / 10000) (-159 / 10000) (427 / 10000) (262 / 10000) (884 / 10000)))

theorem exampleOneCovMatrix_isSymm : exampleOneCovMatrix.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [exampleOneCovMatrix]

private noncomputable def exampleOneDiag : Fin 5 → ℝ :=
  sel5 (1137 / 10000) (103207 / 5685000) (11296937 / 206414000)
    (3233256649 / 225938740000) (5565778753229 / 161662832450000)

private noncomputable def exampleOneUpper : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of (sel5
    (sel5 1 (-289 / 1137) (295 / 1137) (93 / 379) (437 / 1137))
    (sel5 0 1 (-148957 / 103207) (-96741 / 206414) (-27245 / 103207))
    (sel5 0 0 1 (-2625356 / 11296937) (25228934 / 56484685))
    (sel5 0 0 0 1 (4272860616 / 3233256649))
    (sel5 0 0 0 0 1))

/-- Positive definiteness of `exampleOneCovMatrix` via exact rational $L D L^t$ factorization. -/
theorem exampleOneCovMatrix_posDef : exampleOneCovMatrix.PosDef := by
  have hD : ∀ i : Fin 5, 0 < exampleOneDiag i := fun i ↦ by
    fin_cases i <;> norm_num [exampleOneDiag]
  have hU_inj (z : Fin 5 → ℝ) (hz : exampleOneUpper *ᵥ z = 0) : z = 0 := by
    have hc (i : Fin 5) : (exampleOneUpper *ᵥ z) i = 0 := congrFun hz i
    have h4 : z 4 = 0 := by
      have h := hc 4
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five, exampleOneUpper] using h
    have h3 : z 3 = 0 := by
      have h := hc 3
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five, exampleOneUpper, h4] using h
    have h2 : z 2 = 0 := by
      have h := hc 2
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five, exampleOneUpper, h3, h4] using h
    have h1 : z 1 = 0 := by
      have h := hc 1
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five, exampleOneUpper, h2, h3, h4] using h
    have h0 : z 0 = 0 := by
      have h := hc 0
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five, exampleOneUpper,
        h1, h2, h3, h4] using h
    ext i; fin_cases i <;> assumption
  have hquad (z : Fin 5 → ℝ) : z ⬝ᵥ (exampleOneCovMatrix *ᵥ z) =
      ∑ k : Fin 5, exampleOneDiag k * (exampleOneUpper *ᵥ z) k ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_five, Matrix.of_apply, exampleOneCovMatrix,
      exampleOneDiag, exampleOneUpper, sel5_0, sel5_1, sel5_2, sel5_3, sel5_4]
    ring
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr exampleOneCovMatrix_isSymm) fun z hz ↦ ?_
  rw [star_trivial, hquad z]
  have hUz : exampleOneUpper *ᵥ z ≠ 0 := fun h ↦ hz (hU_inj z h)
  obtain ⟨k, hk⟩ : ∃ k : Fin 5, (exampleOneUpper *ᵥ z) k ≠ 0 := by
    by_contra! hall; exact hUz (funext hall)
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hD j).le (sq_nonneg _))
    ⟨k, Finset.mem_univ k, mul_pos (hD k) (sq_pos_of_ne_zero hk)⟩

/-- Printed first portfolio of Example 1 (line 394; sums to $1.0001$). -/
noncomputable def exampleOnePortfolioOnePrinted : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![932 / 10000, 495 / 10000, 215 / 10000, 5212 / 10000, 3147 / 10000]

/-- Printed shifted portfolio of Example 1 (line 402; sums to $1.0001$). -/
noncomputable def exampleOnePortfolioTwoPrinted : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![932 / 10000, 595 / 10000, 215 / 10000, 5112 / 10000, 3147 / 10000]

/-- Exact unit-sum interior simplex variant of the first Example 1 portfolio. -/
noncomputable def exampleOnePortfolioOne : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![932 / 10000, 495 / 10000, 215 / 10000, 5212 / 10000, 3146 / 10000]

/-- Exact unit-sum interior simplex variant of the shifted Example 1 portfolio. -/
noncomputable def exampleOnePortfolioTwo : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![932 / 10000, 595 / 10000, 215 / 10000, 5112 / 10000, 3146 / 10000]

/-- Third portfolio of Example 1 (line 410). -/
noncomputable def exampleOnePortfolioThree : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![1450 / 10000, 4049 / 10000, 298 / 10000, 2896 / 10000, 1307 / 10000]

private lemma exampleOne_rc_eq (x : EuclideanSpace ℝ (Fin 5)) (i : Fin 5) :
    (stdDevRiskContrib exampleOneCovMatrix x).ofLp i =
      x.ofLp i * ∑ j : Fin 5, exampleOneCovMatrix i j * x.ofLp j := by
  rfl

/-- Example 1 (`\label{es1}`, lines 394–407) on the printed vectors: asset 2 has negative
marginal risk contribution and strictly decreases under a $+0.01$ / $-0.01$ shift with asset 4. -/
theorem exampleOne_printed_negative_rc_and_decrease :
    (∀ i : Fin 5, 0 < exampleOnePortfolioOnePrinted.ofLp i) ∧
    (∀ i : Fin 5, 0 < exampleOnePortfolioTwoPrinted.ofLp i) ∧
    exampleOnePortfolioTwoPrinted =
      exampleOnePortfolioOnePrinted + (1 / 100 : ℝ) • WithLp.toLp 2 ![0, 1, 0, -1, 0] ∧
    (stdDevRiskContrib exampleOneCovMatrix exampleOnePortfolioTwoPrinted).ofLp 1 <
      (stdDevRiskContrib exampleOneCovMatrix exampleOnePortfolioOnePrinted).ofLp 1 ∧
    (stdDevRiskContrib exampleOneCovMatrix exampleOnePortfolioOnePrinted).ofLp 1 < 0 := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [exampleOnePortfolioOnePrinted],
    fun i ↦ by fin_cases i <;> norm_num [exampleOnePortfolioTwoPrinted], ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> norm_num [exampleOnePortfolioOnePrinted, exampleOnePortfolioTwoPrinted]
  · rw [exampleOne_rc_eq, exampleOne_rc_eq]
    simp only [Fin.sum_univ_five, exampleOnePortfolioOnePrinted, exampleOnePortfolioTwoPrinted,
      exampleOneCovMatrix]; norm_num
  · rw [exampleOne_rc_eq]
    simp only [Fin.sum_univ_five, exampleOnePortfolioOnePrinted, exampleOneCovMatrix]; norm_num

/-- Example 1 (`\label{es1}`, lines 394–407) on exact unit-sum interior simplex portfolios. -/
theorem exampleOne_simplex_negative_rc_and_decrease :
    exampleOnePortfolioOne ∈ interiorPortfolioSimplex 5 ∧
    exampleOnePortfolioTwo ∈ interiorPortfolioSimplex 5 ∧
    exampleOnePortfolioTwo =
      exampleOnePortfolioOne + (1 / 100 : ℝ) • WithLp.toLp 2 ![0, 1, 0, -1, 0] ∧
    (stdDevRiskContrib exampleOneCovMatrix exampleOnePortfolioTwo).ofLp 1 <
      (stdDevRiskContrib exampleOneCovMatrix exampleOnePortfolioOne).ofLp 1 ∧
    (stdDevRiskContrib exampleOneCovMatrix exampleOnePortfolioOne).ofLp 1 < 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_interiorPortfolioSimplex_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [exampleOnePortfolioOne], ?_⟩
    simp [Fin.sum_univ_five, exampleOnePortfolioOne]; norm_num
  · rw [mem_interiorPortfolioSimplex_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [exampleOnePortfolioTwo], ?_⟩
    simp [Fin.sum_univ_five, exampleOnePortfolioTwo]; norm_num
  · ext i; fin_cases i <;> norm_num [exampleOnePortfolioOne, exampleOnePortfolioTwo]
  · rw [exampleOne_rc_eq, exampleOne_rc_eq]
    simp only [Fin.sum_univ_five, exampleOnePortfolioOne, exampleOnePortfolioTwo,
      exampleOneCovMatrix]; norm_num
  · rw [exampleOne_rc_eq]
    simp only [Fin.sum_univ_five, exampleOnePortfolioOne, exampleOneCovMatrix]; norm_num

/-- Third portfolio of Example 1 (lines 410–416): lies in $\mathring{S}$, $\mathrm{RC}_2 < 0$,
and $|\mathrm{RC}_3| < 5 \times 10^{-5}$ (rounds to `0.0000` at four decimal places). -/
theorem exampleOne_portfolioThree_properties :
    exampleOnePortfolioThree ∈ interiorPortfolioSimplex 5 ∧
    (stdDevRiskContrib exampleOneCovMatrix exampleOnePortfolioThree).ofLp 1 < 0 ∧
    |(stdDevRiskContrib exampleOneCovMatrix exampleOnePortfolioThree).ofLp 2| < 5 / 100000 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_interiorPortfolioSimplex_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [exampleOnePortfolioThree], ?_⟩
    simp [Fin.sum_univ_five, exampleOnePortfolioThree]; norm_num
  · rw [exampleOne_rc_eq]
    simp only [Fin.sum_univ_five, exampleOnePortfolioThree, exampleOneCovMatrix]; norm_num
  · rw [exampleOne_rc_eq]
    simp only [Fin.sum_univ_five, exampleOnePortfolioThree, exampleOneCovMatrix]; norm_num

/-- Remark 5 + Example 1 continuity consequence: exact interior portfolios in $\mathring{S}$
with zero marginal risk contribution for assets 2 and 3. -/
theorem exists_mem_interiorPortfolioSimplex_exampleOne_rc_eq_zero :
    (∃ x ∈ interiorPortfolioSimplex 5, (stdDevRiskContrib exampleOneCovMatrix x).ofLp 1 = 0) ∧
    (∃ y ∈ interiorPortfolioSimplex 5, (stdDevRiskContrib exampleOneCovMatrix y).ofLp 2 = 0) := by
  have hx3 := exampleOne_portfolioThree_properties.1
  have hrc1_neg := exampleOne_portfolioThree_properties.2.1.le
  refine ⟨exists_mem_interiorPortfolioSimplex_stdDevRiskContrib_eq_zero_of_le_zero
    exampleOneCovMatrix_posDef 1 hx3 hrc1_neg, ?_⟩
  let y₀ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![1 / 20, 16 / 20, 1 / 20, 1 / 20, 1 / 20]
  have hy₀ : y₀ ∈ interiorPortfolioSimplex 5 := by
    rw [mem_interiorPortfolioSimplex_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [y₀], ?_⟩
    simp [Fin.sum_univ_five, y₀]; norm_num
  have hrc2_neg : (stdDevRiskContrib exampleOneCovMatrix y₀).ofLp 2 ≤ 0 := by
    rw [exampleOne_rc_eq]
    simp only [Fin.sum_univ_five, y₀, exampleOneCovMatrix]; norm_num
  exact exists_mem_interiorPortfolioSimplex_stdDevRiskContrib_eq_zero_of_le_zero
    exampleOneCovMatrix_posDef 2 hy₀ hrc2_neg

end RemarkFiveAndExampleOne

section QuarticAndCubicStep

variable {N : ℕ}

/-- Auxiliary vector $D_1 = \mathrm{diag}(\mathbf{x}) V \Delta(\mathbf{x}) -
(\mathbf{x}^t V \Delta(\mathbf{x})) \mathbf{x}^b$ (line 432). -/
noncomputable def stdDevD1 (V : Matrix (Fin N) (Fin N) ℝ)
    (xb x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  let Δ := riskDelta (stdDevRiskContrib V) xb x
  WithLp.toLp 2 (fun i : Fin N ↦ x.ofLp i * (V *ᵥ Δ.ofLp) i) -
    dotProduct x.ofLp (V *ᵥ Δ.ofLp) • xb

theorem stdDevD1_def (V : Matrix (Fin N) (Fin N) ℝ) (xb x : EuclideanSpace ℝ (Fin N)) :
    stdDevD1 V xb x =
      WithLp.toLp 2 (fun i : Fin N ↦
        x.ofLp i * (V *ᵥ (riskDelta (stdDevRiskContrib V) xb x).ofLp) i) -
      dotProduct x.ofLp (V *ᵥ (riskDelta (stdDevRiskContrib V) xb x).ofLp) • xb := by
  rfl

@[simp, grind =]
theorem stdDevD1_apply (V : Matrix (Fin N) (Fin N) ℝ) (xb x : EuclideanSpace ℝ (Fin N))
    (i : Fin N) :
    (stdDevD1 V xb x).ofLp i =
      x.ofLp i * (V *ᵥ (riskDelta (stdDevRiskContrib V) xb x).ofLp) i -
        dotProduct x.ofLp (V *ᵥ (riskDelta (stdDevRiskContrib V) xb x).ofLp) * xb.ofLp i := by
  rfl

/-- Auxiliary vector $D_2 = \mathrm{diag}(\Delta(\mathbf{x})) V \mathbf{x} -
(\Delta(\mathbf{x})^t V \mathbf{x}) \mathbf{x}^b$ (line 433). -/
noncomputable def stdDevD2 (V : Matrix (Fin N) (Fin N) ℝ)
    (xb x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  let Δ := riskDelta (stdDevRiskContrib V) xb x
  WithLp.toLp 2 (fun i : Fin N ↦ Δ.ofLp i * (V *ᵥ x.ofLp) i) -
    dotProduct Δ.ofLp (V *ᵥ x.ofLp) • xb

theorem stdDevD2_def (V : Matrix (Fin N) (Fin N) ℝ) (xb x : EuclideanSpace ℝ (Fin N)) :
    stdDevD2 V xb x =
      WithLp.toLp 2 (fun i : Fin N ↦
        (riskDelta (stdDevRiskContrib V) xb x).ofLp i * (V *ᵥ x.ofLp) i) -
      dotProduct (riskDelta (stdDevRiskContrib V) xb x).ofLp (V *ᵥ x.ofLp) • xb := by
  rfl

@[simp, grind =]
theorem stdDevD2_apply (V : Matrix (Fin N) (Fin N) ℝ) (xb x : EuclideanSpace ℝ (Fin N))
    (i : Fin N) :
    (stdDevD2 V xb x).ofLp i =
      (riskDelta (stdDevRiskContrib V) xb x).ofLp i * (V *ᵥ x.ofLp) i -
        dotProduct (riskDelta (stdDevRiskContrib V) xb x).ofLp (V *ᵥ x.ofLp) * xb.ofLp i := by
  rfl

/-- Auxiliary vector $D_3 = \Delta(\Delta(\mathbf{x}))$ (line 434). -/
noncomputable def stdDevD3 (V : Matrix (Fin N) (Fin N) ℝ)
    (xb x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  riskDelta (stdDevRiskContrib V) xb (riskDelta (stdDevRiskContrib V) xb x)

theorem stdDevD3_def (V : Matrix (Fin N) (Fin N) ℝ) (xb x : EuclideanSpace ℝ (Fin N)) :
    stdDevD3 V xb x =
      riskDelta (stdDevRiskContrib V) xb (riskDelta (stdDevRiskContrib V) xb x) := by
  rfl

@[simp, grind =]
theorem stdDevD3_apply (V : Matrix (Fin N) (Fin N) ℝ) (xb x : EuclideanSpace ℝ (Fin N))
    (i : Fin N) :
    (stdDevD3 V xb x).ofLp i =
      (riskDelta (stdDevRiskContrib V) xb x).ofLp i *
          (V *ᵥ (riskDelta (stdDevRiskContrib V) xb x).ofLp) i -
        dotProduct (riskDelta (stdDevRiskContrib V) xb x).ofLp
          (V *ᵥ (riskDelta (stdDevRiskContrib V) xb x).ofLp) * xb.ofLp i := by
  rw [stdDevD3_def, riskDelta_stdDevRiskContrib_apply]

/-- Symmetric simplification of $D_1 + D_2$ (line 467). -/
theorem stdDevD1_add_stdDevD2_of_isSymm {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.IsSymm)
    (xb x : EuclideanSpace ℝ (Fin N)) :
    stdDevD1 V xb x + stdDevD2 V xb x =
      WithLp.toLp 2 (fun i : Fin N ↦
        x.ofLp i * (V *ᵥ (riskDelta (stdDevRiskContrib V) xb x).ofLp) i +
          (riskDelta (stdDevRiskContrib V) xb x).ofLp i * (V *ᵥ x.ofLp) i) -
        (2 * dotProduct x.ofLp (V *ᵥ (riskDelta (stdDevRiskContrib V) xb x).ofLp)) • xb := by
  have hsymm : dotProduct (riskDelta (stdDevRiskContrib V) xb x).ofLp (V *ᵥ x.ofLp) =
      dotProduct x.ofLp (V *ᵥ (riskDelta (stdDevRiskContrib V) xb x).ofLp) :=
    hV.dotProduct_mulVec_comm
  ext i; simp [stdDevD1_apply, stdDevD2_apply, hsymm]; ring

/-- Exact step-update expansion (lines 460–469):
$\Delta(\mathbf{x} + k \Delta(\mathbf{x})) = \Delta(\mathbf{x}) + k (D_1 + D_2) + k^2 D_3$. -/
theorem riskDelta_stdDev_add_smul (V : Matrix (Fin N) (Fin N) ℝ)
    (xb x : EuclideanSpace ℝ (Fin N)) (k : ℝ) :
    riskDelta (stdDevRiskContrib V) xb (x + k • riskDelta (stdDevRiskContrib V) xb x) =
      riskDelta (stdDevRiskContrib V) xb x + k • (stdDevD1 V xb x + stdDevD2 V xb x) +
        k ^ 2 • stdDevD3 V xb x := by
  set Δ := riskDelta (stdDevRiskContrib V) xb x
  have hVx : V *ᵥ (x + k • Δ).ofLp = V *ᵥ x.ofLp + k • (V *ᵥ Δ.ofLp) := by
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul]
  have hdot : dotProduct (x + k • Δ).ofLp (V *ᵥ (x + k • Δ).ofLp) =
      dotProduct x.ofLp (V *ᵥ x.ofLp) +
        k * (dotProduct x.ofLp (V *ᵥ Δ.ofLp) + dotProduct Δ.ofLp (V *ᵥ x.ofLp)) +
        k ^ 2 * dotProduct Δ.ofLp (V *ᵥ Δ.ofLp) := by
    rw [hVx]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    ring
  ext i
  have hΔi : (riskDelta (stdDevRiskContrib V) xb x).ofLp i =
      x.ofLp i * (V *ᵥ x.ofLp) i - dotProduct x.ofLp (V *ᵥ x.ofLp) * xb.ofLp i :=
    riskDelta_stdDevRiskContrib_apply V xb x i
  rw [riskDelta_stdDevRiskContrib_apply, hdot, hVx]
  dsimp only [Δ]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    stdDevD1_apply, stdDevD2_apply, stdDevD3_apply]
  rw [hΔi]
  ring

/-- The quartic step-selection polynomial $Q(k)$ (lines 440–441). -/
noncomputable def stdDevQuartic (V : Matrix (Fin N) (Fin N) ℝ)
    (xb : EuclideanSpace ℝ (Fin N)) (L : ℝ) (x : EuclideanSpace ℝ (Fin N)) (k : ℝ) : ℝ :=
  let Δ := riskDelta (stdDevRiskContrib V) xb x
  let D12 := stdDevD1 V xb x + stdDevD2 V xb x
  let D3 := stdDevD3 V xb x
  k ^ 4 * ‖D3‖ ^ 2 + 2 * k ^ 3 * inner ℝ D12 D3 +
    k ^ 2 * (2 * inner ℝ Δ D3 + ‖D12‖ ^ 2) + 2 * k * inner ℝ Δ D12 + (1 - L ^ 2) * ‖Δ‖ ^ 2

/-- The cubic fallback step-selection polynomial $C(k)$ (lines 446–447). -/
noncomputable def stdDevCubic (V : Matrix (Fin N) (Fin N) ℝ)
    (xb x : EuclideanSpace ℝ (Fin N)) (k : ℝ) : ℝ :=
  let Δ := riskDelta (stdDevRiskContrib V) xb x
  let D12 := stdDevD1 V xb x + stdDevD2 V xb x
  let D3 := stdDevD3 V xb x
  k ^ 3 * ‖D3‖ ^ 2 + 2 * k ^ 2 * inner ℝ D12 D3 +
    k * (2 * inner ℝ Δ D3 + ‖D12‖ ^ 2) + 2 * inner ℝ Δ D12

theorem stdDevQuartic_def (V : Matrix (Fin N) (Fin N) ℝ) (xb : EuclideanSpace ℝ (Fin N))
    (L : ℝ) (x : EuclideanSpace ℝ (Fin N)) (k : ℝ) :
    stdDevQuartic V xb L x k =
      let Δ := riskDelta (stdDevRiskContrib V) xb x
      let D12 := stdDevD1 V xb x + stdDevD2 V xb x
      let D3 := stdDevD3 V xb x
      k ^ 4 * ‖D3‖ ^ 2 + 2 * k ^ 3 * inner ℝ D12 D3 +
        k ^ 2 * (2 * inner ℝ Δ D3 + ‖D12‖ ^ 2) +
        2 * k * inner ℝ Δ D12 + (1 - L ^ 2) * ‖Δ‖ ^ 2 := by
  rfl

theorem stdDevCubic_def (V : Matrix (Fin N) (Fin N) ℝ) (xb : EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (k : ℝ) :
    stdDevCubic V xb x k =
      let Δ := riskDelta (stdDevRiskContrib V) xb x
      let D12 := stdDevD1 V xb x + stdDevD2 V xb x
      let D3 := stdDevD3 V xb x
      k ^ 3 * ‖D3‖ ^ 2 + 2 * k ^ 2 * inner ℝ D12 D3 +
        k * (2 * inner ℝ Δ D3 + ‖D12‖ ^ 2) + 2 * inner ℝ Δ D12 := by
  rfl

@[simp]
theorem stdDevQuartic_zero (V : Matrix (Fin N) (Fin N) ℝ) (xb : EuclideanSpace ℝ (Fin N))
    (L : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    stdDevQuartic V xb L x 0 = (1 - L ^ 2) * ‖riskDelta (stdDevRiskContrib V) xb x‖ ^ 2 := by
  simp [stdDevQuartic]

@[simp]
theorem stdDevCubic_zero (V : Matrix (Fin N) (Fin N) ℝ) (xb : EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    stdDevCubic V xb x 0 =
      2 * inner ℝ (riskDelta (stdDevRiskContrib V) xb x) (stdDevD1 V xb x + stdDevD2 V xb x) := by
  simp [stdDevCubic]

theorem stdDevQuartic_eq_mul_stdDevCubic_add (V : Matrix (Fin N) (Fin N) ℝ)
    (xb : EuclideanSpace ℝ (Fin N)) (L : ℝ) (x : EuclideanSpace ℝ (Fin N)) (k : ℝ) :
    stdDevQuartic V xb L x k =
      k * stdDevCubic V xb x k + (1 - L ^ 2) * ‖riskDelta (stdDevRiskContrib V) xb x‖ ^ 2 := by
  simp only [stdDevQuartic, stdDevCubic]; ring

theorem stdDevQuartic_one_eq_mul_stdDevCubic (V : Matrix (Fin N) (Fin N) ℝ)
    (xb x : EuclideanSpace ℝ (Fin N)) (k : ℝ) :
    stdDevQuartic V xb 1 x k = k * stdDevCubic V xb x k := by
  simp [stdDevQuartic_eq_mul_stdDevCubic_add]

theorem continuous_stdDevQuartic (V : Matrix (Fin N) (Fin N) ℝ) (xb : EuclideanSpace ℝ (Fin N))
    (L : ℝ) (x : EuclideanSpace ℝ (Fin N)) : Continuous (stdDevQuartic V xb L x) := by
  have heq : stdDevQuartic V xb L x = fun k ↦
      let Δ := riskDelta (stdDevRiskContrib V) xb x
      let D12 := stdDevD1 V xb x + stdDevD2 V xb x
      let D3 := stdDevD3 V xb x
      k ^ 4 * ‖D3‖ ^ 2 + 2 * k ^ 3 * inner ℝ D12 D3 +
        k ^ 2 * (2 * inner ℝ Δ D3 + ‖D12‖ ^ 2) +
        2 * k * inner ℝ Δ D12 + (1 - L ^ 2) * ‖Δ‖ ^ 2 :=
    funext fun k ↦ stdDevQuartic_def V xb L x k
  rw [heq]; fun_prop

theorem continuous_stdDevCubic (V : Matrix (Fin N) (Fin N) ℝ) (xb x : EuclideanSpace ℝ (Fin N)) :
    Continuous (stdDevCubic V xb x) := by
  have heq : stdDevCubic V xb x = fun k ↦
      let Δ := riskDelta (stdDevRiskContrib V) xb x
      let D12 := stdDevD1 V xb x + stdDevD2 V xb x
      let D3 := stdDevD3 V xb x
      k ^ 3 * ‖D3‖ ^ 2 + 2 * k ^ 2 * inner ℝ D12 D3 +
        k * (2 * inner ℝ Δ D3 + ‖D12‖ ^ 2) + 2 * inner ℝ Δ D12 :=
    funext fun k ↦ stdDevCubic_def V xb x k
  rw [heq]; fun_prop

/-- Quartic norm-square identity (lines 471–479). -/
theorem norm_sq_riskDelta_step_sub_eq_stdDevQuartic (V : Matrix (Fin N) (Fin N) ℝ)
    (xb : EuclideanSpace ℝ (Fin N)) (L : ℝ) (x : EuclideanSpace ℝ (Fin N)) (k : ℝ) :
    ‖riskDelta (stdDevRiskContrib V) xb (x + k • riskDelta (stdDevRiskContrib V) xb x)‖ ^ 2 -
        L ^ 2 * ‖riskDelta (stdDevRiskContrib V) xb x‖ ^ 2 =
      stdDevQuartic V xb L x k := by
  set Δ := riskDelta (stdDevRiskContrib V) xb x
  set D12 := stdDevD1 V xb x + stdDevD2 V xb x
  set D3 := stdDevD3 V xb x
  rw [riskDelta_stdDev_add_smul, ← real_inner_self_eq_norm_sq (Δ + k • D12 + k ^ 2 • D3)]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm Δ D12, real_inner_comm Δ D3, real_inner_comm D12 D3]
  dsimp only [Δ, D12, D3]
  rw [stdDevQuartic_def]
  ring

/-- Cubic norm-square identity (lines 482–486). -/
theorem norm_sq_riskDelta_step_sub_eq_mul_stdDevCubic (V : Matrix (Fin N) (Fin N) ℝ)
    (xb x : EuclideanSpace ℝ (Fin N)) (k : ℝ) :
    ‖riskDelta (stdDevRiskContrib V) xb (x + k • riskDelta (stdDevRiskContrib V) xb x)‖ ^ 2 -
        ‖riskDelta (stdDevRiskContrib V) xb x‖ ^ 2 =
      k * stdDevCubic V xb x k := by
  simpa [stdDevQuartic_one_eq_mul_stdDevCubic] using
    norm_sq_riskDelta_step_sub_eq_stdDevQuartic V xb 1 x k

theorem stdDevQuartic_le_zero_iff (V : Matrix (Fin N) (Fin N) ℝ)
    (xb : EuclideanSpace ℝ (Fin N)) {L : ℝ} (hL : 0 ≤ L) (x : EuclideanSpace ℝ (Fin N))
    (k : ℝ) :
    stdDevQuartic V xb L x k ≤ 0 ↔
      ‖riskDelta (stdDevRiskContrib V) xb (x + k • riskDelta (stdDevRiskContrib V) xb x)‖ ≤
        L * ‖riskDelta (stdDevRiskContrib V) xb x‖ := by
  rw [← norm_sq_riskDelta_step_sub_eq_stdDevQuartic, sub_nonpos, ← mul_pow,
    sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))]

theorem stdDevQuartic_lt_zero_iff (V : Matrix (Fin N) (Fin N) ℝ)
    (xb : EuclideanSpace ℝ (Fin N)) {L : ℝ} (hL : 0 ≤ L) (x : EuclideanSpace ℝ (Fin N))
    (k : ℝ) :
    stdDevQuartic V xb L x k < 0 ↔
      ‖riskDelta (stdDevRiskContrib V) xb (x + k • riskDelta (stdDevRiskContrib V) xb x)‖ <
        L * ‖riskDelta (stdDevRiskContrib V) xb x‖ := by
  rw [← norm_sq_riskDelta_step_sub_eq_stdDevQuartic, sub_lt_zero, ← mul_pow,
    sq_lt_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))]

theorem mul_stdDevCubic_le_zero_iff (V : Matrix (Fin N) (Fin N) ℝ)
    (xb x : EuclideanSpace ℝ (Fin N)) (k : ℝ) :
    k * stdDevCubic V xb x k ≤ 0 ↔
      ‖riskDelta (stdDevRiskContrib V) xb (x + k • riskDelta (stdDevRiskContrib V) xb x)‖ ≤
        ‖riskDelta (stdDevRiskContrib V) xb x‖ := by
  rw [← norm_sq_riskDelta_step_sub_eq_mul_stdDevCubic, sub_nonpos,
    sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]

theorem mul_stdDevCubic_lt_zero_iff (V : Matrix (Fin N) (Fin N) ℝ)
    (xb x : EuclideanSpace ℝ (Fin N)) (k : ℝ) :
    k * stdDevCubic V xb x k < 0 ↔
      ‖riskDelta (stdDevRiskContrib V) xb (x + k • riskDelta (stdDevRiskContrib V) xb x)‖ <
        ‖riskDelta (stdDevRiskContrib V) xb x‖ := by
  rw [← norm_sq_riskDelta_step_sub_eq_mul_stdDevCubic, sub_lt_zero,
    sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]

theorem exists_contraction_step_of_stdDevQuartic_root (V : Matrix (Fin N) (Fin N) ℝ)
    (xb : EuclideanSpace ℝ (Fin N)) {L : ℝ} (hL : 0 ≤ L) (x : EuclideanSpace ℝ (Fin N))
    (hroot : ∃ α : ℝ, stdDevQuartic V xb L x α = 0) :
    ∃ k : ℝ,
      ‖riskDelta (stdDevRiskContrib V) xb (x + k • riskDelta (stdDevRiskContrib V) xb x)‖ ≤
        L * ‖riskDelta (stdDevRiskContrib V) xb x‖ :=
  let ⟨α, hα⟩ := hroot; ⟨α, (stdDevQuartic_le_zero_iff V xb hL x α).mp hα.le⟩

/-- Whenever $\langle \Delta, D_1 + D_2 \rangle \ne 0$, some nonzero $k$ satisfies
$k C(k) < 0$. -/
theorem exists_mul_stdDevCubic_lt_zero_of_inner_ne_zero (V : Matrix (Fin N) (Fin N) ℝ)
    (xb x : EuclideanSpace ℝ (Fin N))
    (hinner : inner ℝ (riskDelta (stdDevRiskContrib V) xb x)
      (stdDevD1 V xb x + stdDevD2 V xb x) ≠ 0) :
    ∃ k : ℝ, k ≠ 0 ∧ k * stdDevCubic V xb x k < 0 := by
  set Δ := riskDelta (stdDevRiskContrib V) xb x
  set D12 := stdDevD1 V xb x + stdDevD2 V xb x
  set D3 := stdDevD3 V xb x
  let b := 2 * inner ℝ Δ D12
  let a₂ := 2 * inner ℝ Δ D3 + ‖D12‖ ^ 2
  let a₃ := 2 * inner ℝ D12 D3
  let a₄ := ‖D3‖ ^ 2
  have hb_ne : b ≠ 0 := mul_ne_zero two_ne_zero hinner
  have hb_pos : 0 < |b| := abs_pos.mpr hb_ne
  let M := |a₂| + |a₃| + a₄ + 1
  have hM_pos : 0 < M := by positivity
  let ε := min 1 (|b| / (2 * M))
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  let k := if 0 < b then -ε else ε
  have hk_abs : |k| = ε := by dsimp [k]; split_ifs <;> simp [abs_of_pos hε_pos]
  have hk_ne : k ≠ 0 := abs_pos.mp (hk_abs.symm ▸ hε_pos)
  have hk_b : k * b = -(ε * |b|) := by
    dsimp [k]; split_ifs with hb
    · rw [abs_of_pos hb]; ring
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hb) hb_ne)]; ring
  have hk_le1 : |k| ≤ 1 := hk_abs.symm ▸ min_le_left _ _
  have htail : |k * a₂ + k ^ 2 * a₃ + k ^ 3 * a₄| ≤ |b| / 2 := by
    have ha₄ : 0 ≤ a₄ := sq_nonneg _
    have hk2 : |k ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg k) hk_le1
    have hsum : |k * a₂ + k ^ 2 * a₃ + k ^ 3 * a₄| ≤ |k| * (|a₂| + |a₃| + a₄) := by
      calc |k * a₂ + k ^ 2 * a₃ + k ^ 3 * a₄|
        _ ≤ |k * a₂| + |k ^ 2 * a₃| + |k ^ 3 * a₄| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ = |k| * |a₂| + |k| * (|k| * |a₃|) + |k| * (|k ^ 2| * a₄) := by
          simp only [abs_mul, abs_pow, abs_of_nonneg ha₄]; ring
        _ ≤ |k| * |a₂| + |k| * (1 * |a₃|) + |k| * (1 * a₄) := by gcongr
        _ = |k| * (|a₂| + |a₃| + a₄) := by ring
    calc |k * a₂ + k ^ 2 * a₃ + k ^ 3 * a₄|
      _ ≤ |k| * (|a₂| + |a₃| + a₄) := hsum
      _ ≤ ε * M := by
        rw [hk_abs]; exact mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) hε_pos.le
      _ ≤ (|b| / (2 * M)) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM_pos.le
      _ = |b| / 2 := by field_simp [hM_pos.ne']
  have hrem : k * (k * a₂ + k ^ 2 * a₃ + k ^ 3 * a₄) ≤ ε * (|b| / 2) :=
    (le_abs_self _).trans
      (by rw [abs_mul, hk_abs]; exact mul_le_mul_of_nonneg_left htail hε_pos.le)
  have hterm : k * stdDevCubic V xb x k = k * b + k * (k * a₂ + k ^ 2 * a₃ + k ^ 3 * a₄) := by
    rw [stdDevCubic_def]; ring
  exact ⟨k, hk_ne, by rw [hterm, hk_b]; linarith [mul_pos hε_pos hb_pos]⟩

/-- Whenever $\langle \Delta, D_1 + D_2 \rangle \ne 0$, for $L < 1$ sufficiently close to $1$,
$Q(k)$ attains negative values and admits a real root (Remark 2 / line 438). -/
theorem exists_stdDevQuartic_lt_zero_near_one_of_inner_ne_zero (V : Matrix (Fin N) (Fin N) ℝ)
    (xb x : EuclideanSpace ℝ (Fin N))
    (hinner : inner ℝ (riskDelta (stdDevRiskContrib V) xb x)
      (stdDevD1 V xb x + stdDevD2 V xb x) ≠ 0) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ L₀ < 1 ∧ ∀ L : ℝ, L₀ ≤ L → L < 1 →
      ∃ k : ℝ, stdDevQuartic V xb L x k < 0 ∧ ∃ α : ℝ, stdDevQuartic V xb L x α = 0 := by
  have hΔ_ne : riskDelta (stdDevRiskContrib V) xb x ≠ 0 := fun h0 ↦ hinner (by simp [h0])
  have hΔ_sq : 0 < ‖riskDelta (stdDevRiskContrib V) xb x‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hΔ_ne)
  obtain ⟨k, _, hk_neg⟩ := exists_mul_stdDevCubic_lt_zero_of_inner_ne_zero V xb x hinner
  let c := -(k * stdDevCubic V xb x k) / ‖riskDelta (stdDevRiskContrib V) xb x‖ ^ 2
  have hc_pos : 0 < c := div_pos (neg_pos.mpr hk_neg) hΔ_sq
  let L₀ := max (1 / 2) (1 - min (1 / 2) (c / 4))
  have hmin_pos : 0 < min (1 / 2 : ℝ) (c / 4) := lt_min (by norm_num) (by positivity)
  refine ⟨L₀, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) (by linarith), fun L hL₀ hL₁ ↦ ?_⟩
  have hL_ge : 1 - min (1 / 2 : ℝ) (c / 4) ≤ L := (le_max_right _ _).trans hL₀
  have h1mL : 1 - L ≤ c / 4 :=
    (by linarith : 1 - L ≤ min (1 / 2) (c / 4)).trans (min_le_right _ _)
  have hL_nn : 0 ≤ L := (lt_of_lt_of_le (by norm_num) (le_max_left _ _)).le.trans hL₀
  have h1L2 : 1 - L ^ 2 < c := by nlinarith
  have hQ_neg : stdDevQuartic V xb L x k < 0 := by
    rw [stdDevQuartic_eq_mul_stdDevCubic_add]
    have hmul := mul_lt_mul_of_pos_right h1L2 hΔ_sq
    dsimp [c] at hmul; rw [div_mul_cancel₀ _ hΔ_sq.ne'] at hmul; linarith
  have hQ0_pos : 0 < stdDevQuartic V xb L x 0 := by
    rw [stdDevQuartic_zero]; exact mul_pos (by nlinarith) hΔ_sq
  refine ⟨k, hQ_neg, ?_⟩
  rcases le_total k 0 with hk_le | hk_ge
  · obtain ⟨α, _, hα⟩ := intermediate_value_Icc hk_le
      (continuous_stdDevQuartic V xb L x).continuousOn ⟨hQ_neg.le, hQ0_pos.le⟩
    exact ⟨α, hα⟩
  · obtain ⟨α, _, hα⟩ := intermediate_value_Icc' hk_ge
      (continuous_stdDevQuartic V xb L x).continuousOn ⟨hQ_neg.le, hQ0_pos.le⟩
    exact ⟨α, hα⟩

/-- Whenever $D_3 \ne \mathbf{0}$, $C(k)$ admits at least one real root (lines 449, 487). -/
theorem exists_stdDevCubic_root_of_d3_ne_zero (V : Matrix (Fin N) (Fin N) ℝ)
    (xb x : EuclideanSpace ℝ (Fin N)) (hD3 : stdDevD3 V xb x ≠ 0) :
    ∃ α : ℝ, stdDevCubic V xb x α = 0 := by
  set Δ := riskDelta (stdDevRiskContrib V) xb x
  set D12 := stdDevD1 V xb x + stdDevD2 V xb x
  set D3 := stdDevD3 V xb x
  let a₃ := ‖D3‖ ^ 2
  let a₂ := 2 * inner ℝ D12 D3
  let a₁ := 2 * inner ℝ Δ D3 + ‖D12‖ ^ 2
  let a₀ := 2 * inner ℝ Δ D12
  have ha₃_pos : 0 < a₃ := sq_pos_of_pos (norm_pos_iff.mpr hD3)
  let M := |a₂| + |a₁| + |a₀| + 1
  have hM_pos : 0 < M := by positivity
  let R := max 1 (M / a₃ + 1)
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  have ha₃R : M < a₃ * R := by
    have hlt : M / a₃ < R := lt_of_lt_of_le (lt_add_one (M / a₃)) (le_max_right 1 _)
    have h := mul_lt_mul_of_pos_left hlt ha₃_pos
    rwa [mul_div_cancel₀ _ ha₃_pos.ne'] at h
  have htail (r : ℝ) (hr : 1 ≤ |r|) : |a₂ * r ^ 2 + a₁ * r + a₀| ≤ M * r ^ 2 := by
    have h1r : 1 ≤ r ^ 2 := by nlinarith [abs_nonneg r, sq_abs r]
    have har : |r| ≤ r ^ 2 := by nlinarith [abs_nonneg r, sq_abs r]
    calc |a₂ * r ^ 2 + a₁ * r + a₀|
      _ ≤ |a₂ * r ^ 2| + |a₁ * r| + |a₀| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = |a₂| * r ^ 2 + |a₁| * |r| + |a₀| * 1 := by simp [abs_mul, abs_pow, sq_abs]
      _ ≤ |a₂| * r ^ 2 + |a₁| * r ^ 2 + |a₀| * r ^ 2 := by gcongr
      _ ≤ M * r ^ 2 := by
        rw [← add_mul, ← add_mul]
        exact mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (sq_nonneg r)
  have hMR : M * R ^ 2 < a₃ * R ^ 3 := by
    calc M * R ^ 2 < (a₃ * R) * R ^ 2 := mul_lt_mul_of_pos_right ha₃R (sq_pos_of_pos hR_pos)
      _ = a₃ * R ^ 3 := by ring
  have hC_pos : 0 < stdDevCubic V xb x R := by
    have h1 : 1 ≤ |R| := by rwa [abs_of_pos hR_pos]
    have hlow := (abs_le.mp (htail R h1)).1
    have heq : stdDevCubic V xb x R = a₃ * R ^ 3 + (a₂ * R ^ 2 + a₁ * R + a₀) := by
      rw [stdDevCubic_def]; ring
    linarith
  have hC_neg : stdDevCubic V xb x (-R) < 0 := by
    have h1 : 1 ≤ |-R| := by rwa [abs_neg, abs_of_pos hR_pos]
    have hhi := (abs_le.mp (htail (-R) h1)).2
    have heq : stdDevCubic V xb x (-R) = -(a₃ * R ^ 3) + (a₂ * (-R) ^ 2 + a₁ * (-R) + a₀) := by
      rw [stdDevCubic_def]; ring
    rw [neg_sq] at hhi; linarith
  obtain ⟨α, _, hα⟩ := intermediate_value_Icc (by linarith : -R ≤ R)
    (continuous_stdDevCubic V xb x).continuousOn ⟨hC_neg.le, hC_pos.le⟩
  exact ⟨α, hα⟩

/-- For every $\mathbf{x}$, there exists $k \in \mathbb{R}$ satisfying $k C(k) \le 0$. -/
theorem exists_mul_stdDevCubic_le_zero (V : Matrix (Fin N) (Fin N) ℝ)
    (xb x : EuclideanSpace ℝ (Fin N)) :
    ∃ k : ℝ, k * stdDevCubic V xb x k ≤ 0 := by
  by_cases h :
      inner ℝ (riskDelta (stdDevRiskContrib V) xb x) (stdDevD1 V xb x + stdDevD2 V xb x) = 0
  · exact ⟨0, by simp⟩
  · obtain ⟨k, _, hk⟩ := exists_mul_stdDevCubic_lt_zero_of_inner_ne_zero V xb x h
    exact ⟨k, hk.le⟩

end QuarticAndCubicStep

section StandardDeviationConvergence

variable {N : ℕ}

/-- Step acceptance predicate (lines 437–450 & 480–489): either $Q(k) \le 0$ or $k C(k) \le 0$. -/
def IsQuarticOrCubicStep (V : Matrix (Fin N) (Fin N) ℝ) (xb : EuclideanSpace ℝ (Fin N))
    (L : ℝ) (x : EuclideanSpace ℝ (Fin N)) (k : ℝ) : Prop :=
  stdDevQuartic V xb L x k ≤ 0 ∨ k * stdDevCubic V xb x k ≤ 0

theorem isQuarticOrCubicStep_def (V : Matrix (Fin N) (Fin N) ℝ)
    (xb : EuclideanSpace ℝ (Fin N)) (L : ℝ) (x : EuclideanSpace ℝ (Fin N)) (k : ℝ) :
    IsQuarticOrCubicStep V xb L x k =
      (stdDevQuartic V xb L x k ≤ 0 ∨ k * stdDevCubic V xb x k ≤ 0) := by
  rfl

@[simp, grind =]
theorem isQuarticOrCubicStep_iff (V : Matrix (Fin N) (Fin N) ℝ)
    (xb : EuclideanSpace ℝ (Fin N)) (L : ℝ) (x : EuclideanSpace ℝ (Fin N)) (k : ℝ) :
    IsQuarticOrCubicStep V xb L x k ↔
      stdDevQuartic V xb L x k ≤ 0 ∨ k * stdDevCubic V xb x k ≤ 0 := by
  rfl

/-- Number of quartic steps $Q(k_j) \le 0$ among $j < n$. -/
noncomputable def quarticStepCount (V : Matrix (Fin N) (Fin N) ℝ)
    (xb : EuclideanSpace ℝ (Fin N)) (L : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin N))
    (k : ℕ → ℝ) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter fun j ↦ stdDevQuartic V xb L (x j) (k j) ≤ 0).card

@[simp]
theorem quarticStepCount_zero (V : Matrix (Fin N) (Fin N) ℝ) (xb : EuclideanSpace ℝ (Fin N))
    (L : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin N)) (k : ℕ → ℝ) :
    quarticStepCount V xb L x k 0 = 0 := by classical simp [quarticStepCount]

theorem quarticStepCount_succ_of_le (V : Matrix (Fin N) (Fin N) ℝ)
    (xb : EuclideanSpace ℝ (Fin N)) (L : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin N))
    (k : ℕ → ℝ) {n : ℕ} (hq : stdDevQuartic V xb L (x n) (k n) ≤ 0) :
    quarticStepCount V xb L x k (n + 1) = quarticStepCount V xb L x k n + 1 := by
  classical simp [quarticStepCount, Finset.range_add_one, Finset.filter_insert, hq]

theorem quarticStepCount_succ_of_not_le (V : Matrix (Fin N) (Fin N) ℝ)
    (xb : EuclideanSpace ℝ (Fin N)) (L : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin N))
    (k : ℕ → ℝ) {n : ℕ} (hq : ¬ stdDevQuartic V xb L (x n) (k n) ≤ 0) :
    quarticStepCount V xb L x k (n + 1) = quarticStepCount V xb L x k n := by
  classical simp [quarticStepCount, Finset.range_add_one, Finset.filter_insert, hq]

theorem quarticStepCount_le (V : Matrix (Fin N) (Fin N) ℝ) (xb : EuclideanSpace ℝ (Fin N))
    (L : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin N)) (k : ℕ → ℝ) (n : ℕ) :
    quarticStepCount V xb L x k n ≤ n := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)

private lemma tail_quartic_of_finite (V : Matrix (Fin N) (Fin N) ℝ)
    (xb : EuclideanSpace ℝ (Fin N)) (L : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin N)) (k : ℕ → ℝ)
    (hfin : {n : ℕ | ¬ stdDevQuartic V xb L (x n) (k n) ≤ 0}.Finite) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, stdDevQuartic V xb L (x n) (k n) ≤ 0 := by
  rcases hfin.bddAbove with ⟨M, hM⟩
  refine ⟨M + 1, fun n hn ↦ ?_⟩
  by_contra hnot
  exact absurd (hM hnot) (by omega)

theorem tendsto_quarticStepCount_atTop_of_finite (V : Matrix (Fin N) (Fin N) ℝ)
    (xb : EuclideanSpace ℝ (Fin N)) (L : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin N))
    (k : ℕ → ℝ) (hfin : {n : ℕ | ¬ stdDevQuartic V xb L (x n) (k n) ≤ 0}.Finite) :
    Tendsto (quarticStepCount V xb L x k) atTop atTop := by
  obtain ⟨N₀, hN₀⟩ := tail_quartic_of_finite V xb L x k hfin
  have hge (n : ℕ) : n - N₀ ≤ quarticStepCount V xb L x k n := by
    induction n with
    | zero => simp
    | succ n ih =>
      by_cases hn : n < N₀
      · simp [show n + 1 - N₀ = 0 by omega]
      · rw [quarticStepCount_succ_of_le V xb L x k (hN₀ n (Nat.le_of_not_lt hn))]; omega
  rw [tendsto_atTop_atTop]
  exact fun b ↦ ⟨b + N₀, fun n hn ↦ by have := hge n; omega⟩

/-- Intermediate residual decay bound (line 488):
$\|\Delta(\mathbf{x}_n)\|_2 \le L^{m_n} \|\Delta(\mathbf{x}_0)\|_2$ with $m_n \le n$. -/
theorem norm_riskDelta_stdDev_le_pow_quarticCount
    (V : Matrix (Fin N) (Fin N) ℝ) (xb : EuclideanSpace ℝ (Fin N))
    {x : ℕ → EuclideanSpace ℝ (Fin N)} {k : ℕ → ℝ}
    (hx_succ : ∀ n : ℕ, x (n + 1) = x n + k n • riskDelta (stdDevRiskContrib V) xb (x n))
    {L : ℝ} (hL₀ : 0 ≤ L) (hstep : ∀ n : ℕ, IsQuarticOrCubicStep V xb L (x n) (k n)) (n : ℕ) :
    ‖riskDelta (stdDevRiskContrib V) xb (x n)‖ ≤
      L ^ (quarticStepCount V xb L x k n) * ‖riskDelta (stdDevRiskContrib V) xb (x 0)‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hx_succ n]
    by_cases hq : stdDevQuartic V xb L (x n) (k n) ≤ 0
    · rw [quarticStepCount_succ_of_le V xb L x k hq]
      have hle := (stdDevQuartic_le_zero_iff V xb hL₀ (x n) (k n)).mp hq
      calc ‖riskDelta (stdDevRiskContrib V) xb
              (x n + k n • riskDelta (stdDevRiskContrib V) xb (x n))‖
        _ ≤ L * ‖riskDelta (stdDevRiskContrib V) xb (x n)‖ := hle
        _ ≤ L * (L ^ (quarticStepCount V xb L x k n) *
              ‖riskDelta (stdDevRiskContrib V) xb (x 0)‖) := mul_le_mul_of_nonneg_left ih hL₀
        _ = L ^ (quarticStepCount V xb L x k n + 1) *
              ‖riskDelta (stdDevRiskContrib V) xb (x 0)‖ := by ring
    · rw [quarticStepCount_succ_of_not_le V xb L x k hq]
      have hc : k n * stdDevCubic V xb (x n) (k n) ≤ 0 := by
        simpa [IsQuarticOrCubicStep, hq] using hstep n
      exact ((mul_stdDevCubic_le_zero_iff V xb (x n) (k n)).mp hc).trans ih

/-- **Theorem 4 (`\label{lim_delta}`, lines 453–490)**: if $0 \le L < 1$, every step satisfies
`IsQuarticOrCubicStep`, and $Q(k_n) \le 0$ fails finitely often, then
$\|\Delta(\mathbf{x}_n)\|_2 \to 0$ and $\Delta(\mathbf{x}_n) \to \mathbf{0}$. -/
theorem tendsto_riskDelta_stdDev_zero
    (V : Matrix (Fin N) (Fin N) ℝ) (xb : EuclideanSpace ℝ (Fin N))
    {x : ℕ → EuclideanSpace ℝ (Fin N)} {k : ℕ → ℝ}
    (hx_succ : ∀ n : ℕ, x (n + 1) = x n + k n • riskDelta (stdDevRiskContrib V) xb (x n))
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hstep : ∀ n : ℕ, IsQuarticOrCubicStep V xb L (x n) (k n))
    (hfin : {n : ℕ | ¬ stdDevQuartic V xb L (x n) (k n) ≤ 0}.Finite) :
    Tendsto (fun n ↦ ‖riskDelta (stdDevRiskContrib V) xb (x n)‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ riskDelta (stdDevRiskContrib V) xb (x n)) atTop (𝓝 0) := by
  have hm := tendsto_quarticStepCount_atTop_of_finite V xb L x k hfin
  have hpow : Tendsto (fun n ↦ L ^ (quarticStepCount V xb L x k n) *
      ‖riskDelta (stdDevRiskContrib V) xb (x 0)‖) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hL₀ hL₁).comp hm).mul_const
      ‖riskDelta (stdDevRiskContrib V) xb (x 0)‖
  have hnorm : Tendsto (fun n ↦ ‖riskDelta (stdDevRiskContrib V) xb (x n)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (norm_riskDelta_stdDev_le_pow_quarticCount V xb hx_succ hL₀ hstep) hpow
  exact ⟨hnorm, tendsto_zero_iff_norm_tendsto_zero.mpr hnorm⟩

/-- **Unlabelled Cauchy Theorem (lines 493–518)**: under finitely many cubic fallback steps and
bounded multipliers $|k_n| \le K$, $\{\mathbf{x}_n\}$ is Cauchy in $\mathbb{R}^N$. -/
theorem cauchySeq_stdDev_iterate
    (V : Matrix (Fin N) (Fin N) ℝ) (xb : EuclideanSpace ℝ (Fin N))
    {x : ℕ → EuclideanSpace ℝ (Fin N)} {k : ℕ → ℝ}
    (hx_succ : ∀ n : ℕ, x (n + 1) = x n + k n • riskDelta (stdDevRiskContrib V) xb (x n))
    {L K : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hfin : {n : ℕ | ¬ stdDevQuartic V xb L (x n) (k n) ≤ 0}.Finite)
    (hk_bdd : ∀ n : ℕ, |k n| ≤ K) :
    CauchySeq x := by
  obtain ⟨N₀, hN₀⟩ := tail_quartic_of_finite V xb L x k hfin
  have hK₀ : 0 ≤ K := (abs_nonneg (k 0)).trans (hk_bdd 0)
  let y : ℕ → EuclideanSpace ℝ (Fin N) := fun j ↦ x (N₀ + j)
  have hy_succ (j : ℕ) :
      y (j + 1) = y j + k (N₀ + j) • riskDelta (stdDevRiskContrib V) xb (y j) := by
    simpa [y, Nat.add_assoc] using hx_succ (N₀ + j)
  have hy_step (j : ℕ) : ‖riskDelta (stdDevRiskContrib V) xb (y (j + 1))‖ ≤
      L * ‖riskDelta (stdDevRiskContrib V) xb (y j)‖ := by
    rw [hy_succ j]
    exact (stdDevQuartic_le_zero_iff V xb hL₀ (y j) (k (N₀ + j))).mp
      (hN₀ (N₀ + j) (Nat.le_add_right _ _))
  have hcauchy_y : CauchySeq y :=
    (tendsto_riskDelta_zero_and_cauchySeq hy_succ hL₀ hL₁ hK₀ hy_step
      (fun j ↦ hk_bdd (N₀ + j))).2
  rw [Metric.cauchySeq_iff] at hcauchy_y ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := hcauchy_y ε hε
  refine ⟨N₀ + M, fun p hp q hq ↦ ?_⟩
  have hp_eq : p = N₀ + (p - N₀) :=
    (Nat.add_sub_cancel' (le_trans (Nat.le_add_right N₀ M) hp)).symm
  have hq_eq : q = N₀ + (q - N₀) :=
    (Nat.add_sub_cancel' (le_trans (Nat.le_add_right N₀ M) hq)).symm
  rw [hp_eq, hq_eq]
  exact hM (p - N₀) (by omega) (q - N₀) (by omega)

/-- Strict multiplier-bound variant of the Cauchy theorem matching `|k_n| < k` (line 494). -/
theorem cauchySeq_stdDev_iterate_of_lt
    (V : Matrix (Fin N) (Fin N) ℝ) (xb : EuclideanSpace ℝ (Fin N))
    {x : ℕ → EuclideanSpace ℝ (Fin N)} {k : ℕ → ℝ}
    (hx_succ : ∀ n : ℕ, x (n + 1) = x n + k n • riskDelta (stdDevRiskContrib V) xb (x n))
    {L K : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hfin : {n : ℕ | ¬ stdDevQuartic V xb L (x n) (k n) ≤ 0}.Finite)
    (hk_bdd : ∀ n : ℕ, |k n| < K) :
    CauchySeq x :=
  cauchySeq_stdDev_iterate V xb hx_succ hL₀ hL₁ hfin (fun n ↦ (hk_bdd n).le)

/-- **Theorem `\label{lallo}` (lines 521–533)**: if $\mathbf{x}_n \to \widetilde{\mathbf{x}}$,
then $\mathrm{diag}(\widetilde{\mathbf{x}}) V \widetilde{\mathbf{x}} =
(\widetilde{\mathbf{x}}^t V \widetilde{\mathbf{x}}) \mathbf{x}^b$ and $\widetilde{\mathbf{x}}$
is a fixed point of $G(\mathbf{x}) = \mathbf{x} - k(\mathbf{x}) \Delta(\mathbf{x})$. -/
theorem stdDevRiskContrib_limit_eq
    (V : Matrix (Fin N) (Fin N) ℝ) (xb x_tilde : EuclideanSpace ℝ (Fin N))
    {x : ℕ → EuclideanSpace ℝ (Fin N)} {k : ℕ → ℝ} (k_fn : EuclideanSpace ℝ (Fin N) → ℝ)
    (hx_succ : ∀ n : ℕ, x (n + 1) = x n + k n • riskDelta (stdDevRiskContrib V) xb (x n))
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hstep : ∀ n : ℕ, IsQuarticOrCubicStep V xb L (x n) (k n))
    (hfin : {n : ℕ | ¬ stdDevQuartic V xb L (x n) (k n) ≤ 0}.Finite)
    (hlim_x : Tendsto x atTop (𝓝 x_tilde)) :
    riskDelta (stdDevRiskContrib V) xb x_tilde = 0 ∧
      stdDevRiskContrib V x_tilde = portfolioVariance V x_tilde • xb ∧
      Function.IsFixedPt (fixedPointOpMinus (stdDevRiskContrib V) xb k_fn) x_tilde := by
  have hlim_Δ := (tendsto_riskDelta_stdDev_zero V xb hx_succ hL₀ hL₁ hstep hfin).2
  obtain ⟨hΔ0, hEq⟩ := riskDelta_limit_eq_zero_of_tendsto hlim_Δ hlim_x
    (continuous_riskDelta_stdDev V xb).continuousAt
  rw [sum_stdDevRiskContrib_eq_portfolioVariance] at hEq
  exact ⟨hΔ0, hEq, isFixedPt_fixedPointOpMinus_of_riskDelta (stdDevRiskContrib V) xb k_fn hΔ0⟩

/-- Completeness synthesis for Section 3.1 (lines 519–533). -/
theorem exists_stdDev_riskBudgetingPortfolio
    (V : Matrix (Fin N) (Fin N) ℝ) (xb : EuclideanSpace ℝ (Fin N))
    {x : ℕ → EuclideanSpace ℝ (Fin N)} {k : ℕ → ℝ}
    (hx_succ : ∀ n : ℕ, x (n + 1) = x n + k n • riskDelta (stdDevRiskContrib V) xb (x n))
    {L K : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hstep : ∀ n : ℕ, IsQuarticOrCubicStep V xb L (x n) (k n))
    (hfin : {n : ℕ | ¬ stdDevQuartic V xb L (x n) (k n) ≤ 0}.Finite)
    (hk_bdd : ∀ n : ℕ, |k n| ≤ K) (hx_mem : ∀ n : ℕ, x n ∈ portfolioSimplex N) :
    ∃ x_tilde : EuclideanSpace ℝ (Fin N),
      Tendsto x atTop (𝓝 x_tilde) ∧
      IsRiskBudgetingPortfolio (stdDevRiskContrib V) xb x_tilde ∧
      stdDevRiskContrib V x_tilde = portfolioVariance V x_tilde • xb := by
  obtain ⟨x_tilde, hlim_x⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_stdDev_iterate V xb hx_succ hL₀ hL₁ hfin hk_bdd)
  have hx_tilde_mem : x_tilde ∈ portfolioSimplex N :=
    (isClosed_portfolioSimplex N).mem_of_tendsto hlim_x (Eventually.of_forall hx_mem)
  obtain ⟨hΔ0, hEq, _⟩ :=
    stdDevRiskContrib_limit_eq V xb x_tilde (fun _ ↦ 0) hx_succ hL₀ hL₁ hstep hfin hlim_x
  exact ⟨x_tilde, hlim_x,
    (isRiskBudgetingPortfolio_iff_riskDelta_eq_zero (stdDevRiskContrib V) xb x_tilde).mpr
      ⟨hx_tilde_mem, hΔ0⟩, hEq⟩

end StandardDeviationConvergence

section SimplexStepBound

variable {N : ℕ}

/-- Whenever $\mathbf{1}^t \mathbf{x}^b = 1$, $\mathbf{1}^t \Delta(\mathbf{x}) = 0$ (line 583). -/
theorem sum_riskDelta_stdDev_eq_zero (V : Matrix (Fin N) (Fin N) ℝ)
    {xb : EuclideanSpace ℝ (Fin N)} (hxb : ∑ i : Fin N, xb.ofLp i = 1)
    (x : EuclideanSpace ℝ (Fin N)) :
    ∑ i : Fin N, (riskDelta (stdDevRiskContrib V) xb x).ofLp i = 0 :=
  sum_riskDelta_eq_zero (stdDevRiskContrib V) hxb x

private lemma exists_pos_and_exists_neg_of_sum_eq_zero_of_ne_zero
    {f : Fin N → ℝ} (hsum : ∑ i : Fin N, f i = 0) (hne : ∃ i₀ : Fin N, f i₀ ≠ 0) :
    (∃ i : Fin N, 0 < f i) ∧ (∃ i : Fin N, f i < 0) := by
  obtain ⟨i₀, hi₀⟩ := hne
  refine ⟨?_, ?_⟩
  · by_contra! hle
    rcases lt_or_gt_of_ne hi₀ with hi₀_lt | hi₀_gt
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsum
      have hrest : ∑ i ∈ Finset.univ.erase i₀, f i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hle i
      linarith
    · exact absurd hi₀_gt (not_lt.mpr (hle i₀))
  · by_contra! hge
    rcases lt_or_gt_of_ne hi₀ with hi₀_lt | hi₀_gt
    · exact absurd hi₀_lt (not_lt.mpr (hge i₀))
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsum
      have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, f i := Finset.sum_nonneg fun i _ ↦ hge i
      linarith

private lemma stdDevRiskDelta_mul_exists_pos_and_neg (V : Matrix (Fin N) (Fin N) ℝ)
    {xb : EuclideanSpace ℝ (Fin N)} (hxb : xb ∈ portfolioSimplex N)
    (x : EuclideanSpace ℝ (Fin N)) {k : ℝ} (hk : k ≠ 0)
    (hΔ : riskDelta (stdDevRiskContrib V) xb x ≠ 0) :
    (∃ i : Fin N, 0 < k * (riskDelta (stdDevRiskContrib V) xb x).ofLp i) ∧
    (∃ i : Fin N, k * (riskDelta (stdDevRiskContrib V) xb x).ofLp i < 0) := by
  have hxb_sum := ((mem_portfolioSimplex_iff N xb).mp hxb).2
  have hsum : ∑ i : Fin N, k * (riskDelta (stdDevRiskContrib V) xb x).ofLp i = 0 := by
    rw [← Finset.mul_sum, sum_riskDelta_stdDev_eq_zero V hxb_sum x, mul_zero]
  have hne : ∃ i₀ : Fin N, k * (riskDelta (stdDevRiskContrib V) xb x).ofLp i₀ ≠ 0 := by
    by_contra! hall
    exact hΔ (by ext i; exact (mul_eq_zero.mp (hall i)).resolve_left hk)
  exact exists_pos_and_exists_neg_of_sum_eq_zero_of_ne_zero hsum hne

theorem stdDevRiskDelta_posIdx_nonempty (V : Matrix (Fin N) (Fin N) ℝ)
    {xb : EuclideanSpace ℝ (Fin N)} (hxb : xb ∈ portfolioSimplex N)
    (x : EuclideanSpace ℝ (Fin N)) {k : ℝ} (hk : k ≠ 0)
    (hΔ : riskDelta (stdDevRiskContrib V) xb x ≠ 0) :
    (Finset.univ.filter fun i : Fin N ↦
      0 < k * (riskDelta (stdDevRiskContrib V) xb x).ofLp i).Nonempty :=
  let ⟨i, hi⟩ := (stdDevRiskDelta_mul_exists_pos_and_neg V hxb x hk hΔ).1
  ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

theorem stdDevRiskDelta_negIdx_nonempty (V : Matrix (Fin N) (Fin N) ℝ)
    {xb : EuclideanSpace ℝ (Fin N)} (hxb : xb ∈ portfolioSimplex N)
    (x : EuclideanSpace ℝ (Fin N)) {k : ℝ} (hk : k ≠ 0)
    (hΔ : riskDelta (stdDevRiskContrib V) xb x ≠ 0) :
    (Finset.univ.filter fun i : Fin N ↦
      k * (riskDelta (stdDevRiskContrib V) xb x).ofLp i < 0).Nonempty :=
  let ⟨i, hi⟩ := (stdDevRiskDelta_mul_exists_pos_and_neg V hxb x hk hΔ).2
  ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- **Theorem `\label{normrest}` (pointwise equivalence, lines 570–620)**: for
$\mathbf{x}^b, \mathbf{x} \in S$, $\mathbf{x} + k \Delta(\mathbf{x}) \in S$ iff $|k| \le
(1 - x_i) / |\Delta(\mathbf{x})_i|$ when $k \Delta(\mathbf{x})_i > 0$ and
$|k| \le x_i / |\Delta(\mathbf{x})_i|$ when $k \Delta(\mathbf{x})_i < 0$. -/
theorem mem_portfolioSimplex_step_stdDev_iff (V : Matrix (Fin N) (Fin N) ℝ)
    {xb x : EuclideanSpace ℝ (Fin N)} (hxb : xb ∈ portfolioSimplex N)
    (hx : x ∈ portfolioSimplex N) (k : ℝ) :
    x + k • riskDelta (stdDevRiskContrib V) xb x ∈ portfolioSimplex N ↔
      (∀ i : Fin N, 0 < k * (riskDelta (stdDevRiskContrib V) xb x).ofLp i →
        |k| ≤ (1 - x.ofLp i) / |(riskDelta (stdDevRiskContrib V) xb x).ofLp i|) ∧
      (∀ i : Fin N, k * (riskDelta (stdDevRiskContrib V) xb x).ofLp i < 0 →
        |k| ≤ x.ofLp i / |(riskDelta (stdDevRiskContrib V) xb x).ofLp i|) := by
  have hxb_sum := ((mem_portfolioSimplex_iff N xb).mp hxb).2
  have hx_nn := ((mem_portfolioSimplex_iff N x).mp hx).1
  have hx_sum := ((mem_portfolioSimplex_iff N x).mp hx).2
  have hstep_sum : ∑ i : Fin N, (x + k • riskDelta (stdDevRiskContrib V) xb x).ofLp i = 1 := by
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hx_sum,
      sum_riskDelta_stdDev_eq_zero V hxb_sum x, mul_zero, add_zero]
  constructor
  · intro hmem
    have hnn := ((mem_portfolioSimplex_iff N _).mp hmem).1
    have hle1 := mem_portfolioSimplex_le_one hmem
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hΔabs : 0 < |(riskDelta (stdDevRiskContrib V) xb x).ofLp i| :=
        abs_pos.mpr (right_ne_zero_of_mul hi.ne')
      have hkΔ : k * (riskDelta (stdDevRiskContrib V) xb x).ofLp i =
          |k| * |(riskDelta (stdDevRiskContrib V) xb x).ofLp i| := by
        rw [← abs_mul, abs_of_pos hi]
      have hi1 := hle1 i
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hkΔ] at hi1
      exact (le_div_iff₀ hΔabs).mpr (by linarith)
    · have hΔabs : 0 < |(riskDelta (stdDevRiskContrib V) xb x).ofLp i| :=
        abs_pos.mpr (right_ne_zero_of_mul hi.ne)
      have hkΔ : k * (riskDelta (stdDevRiskContrib V) xb x).ofLp i =
          -(|k| * |(riskDelta (stdDevRiskContrib V) xb x).ofLp i|) := by
        rw [← abs_mul, abs_of_neg hi, neg_neg]
      have hi0 := hnn i
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hkΔ] at hi0
      exact (le_div_iff₀ hΔabs).mpr (by linarith)
  · rintro ⟨hpos, hneg⟩
    rw [mem_portfolioSimplex_iff]
    refine ⟨fun i ↦ ?_, hstep_sum⟩
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases lt_trichotomy (k * (riskDelta (stdDevRiskContrib V) xb x).ofLp i) 0 with
      hlt | heq | hgt
    · have hΔabs : 0 < |(riskDelta (stdDevRiskContrib V) xb x).ofLp i| :=
        abs_pos.mpr (right_ne_zero_of_mul hlt.ne)
      have hbound := (le_div_iff₀ hΔabs).mp (hneg i hlt)
      have hkΔ : k * (riskDelta (stdDevRiskContrib V) xb x).ofLp i =
          -(|k| * |(riskDelta (stdDevRiskContrib V) xb x).ofLp i|) := by
        rw [← abs_mul, abs_of_neg hlt, neg_neg]
      linarith
    · rw [heq, add_zero]; exact hx_nn i
    · linarith [hx_nn i]

/-- **Theorem `\label{normrest}` (`Finset.inf'` minimum equivalence, lines 570–620)**. -/
theorem mem_portfolioSimplex_step_stdDev_iff_le_inf' (V : Matrix (Fin N) (Fin N) ℝ)
    {xb x : EuclideanSpace ℝ (Fin N)} (hxb : xb ∈ portfolioSimplex N)
    (hx : x ∈ portfolioSimplex N) {k : ℝ} (hk : k ≠ 0)
    (hΔ : riskDelta (stdDevRiskContrib V) xb x ≠ 0) :
    x + k • riskDelta (stdDevRiskContrib V) xb x ∈ portfolioSimplex N ↔
      |k| ≤ (Finset.univ.filter fun i : Fin N ↦
          0 < k * (riskDelta (stdDevRiskContrib V) xb x).ofLp i).inf'
        (stdDevRiskDelta_posIdx_nonempty V hxb x hk hΔ)
        (fun i ↦ (1 - x.ofLp i) / |(riskDelta (stdDevRiskContrib V) xb x).ofLp i|) ∧
      |k| ≤ (Finset.univ.filter fun i : Fin N ↦
          k * (riskDelta (stdDevRiskContrib V) xb x).ofLp i < 0).inf'
        (stdDevRiskDelta_negIdx_nonempty V hxb x hk hΔ)
        (fun i ↦ x.ofLp i / |(riskDelta (stdDevRiskContrib V) xb x).ofLp i|) := by
  rw [mem_portfolioSimplex_step_stdDev_iff V hxb hx k, Finset.le_inf'_iff, Finset.le_inf'_iff]
  simp

/-- **Theorem `\label{normrest}` (sufficient `Finset.inf'` bound, lines 570–578)**. -/
theorem mem_portfolioSimplex_step_stdDev_of_le_inf' (V : Matrix (Fin N) (Fin N) ℝ)
    {xb x : EuclideanSpace ℝ (Fin N)} (hxb : xb ∈ portfolioSimplex N)
    (hx : x ∈ portfolioSimplex N) {k : ℝ} (hk : k ≠ 0)
    (hΔ : riskDelta (stdDevRiskContrib V) xb x ≠ 0)
    (hpos_le : |k| ≤ (Finset.univ.filter fun i : Fin N ↦
        0 < k * (riskDelta (stdDevRiskContrib V) xb x).ofLp i).inf'
      (stdDevRiskDelta_posIdx_nonempty V hxb x hk hΔ)
      (fun i ↦ (1 - x.ofLp i) / |(riskDelta (stdDevRiskContrib V) xb x).ofLp i|))
    (hneg_le : |k| ≤ (Finset.univ.filter fun i : Fin N ↦
        k * (riskDelta (stdDevRiskContrib V) xb x).ofLp i < 0).inf'
      (stdDevRiskDelta_negIdx_nonempty V hxb x hk hΔ)
      (fun i ↦ x.ofLp i / |(riskDelta (stdDevRiskContrib V) xb x).ofLp i|)) :
    x + k • riskDelta (stdDevRiskContrib V) xb x ∈ portfolioSimplex N :=
  (mem_portfolioSimplex_step_stdDev_iff_le_inf' V hxb hx hk hΔ).mpr ⟨hpos_le, hneg_le⟩

end SimplexStepBound

end Papers.arxiv_2603_15511
