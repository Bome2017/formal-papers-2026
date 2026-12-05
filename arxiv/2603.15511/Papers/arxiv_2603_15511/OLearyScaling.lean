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

public import PaperLib.LinearAlgebra.Matrix.PosDefScaling
public import Papers.arxiv_2603_15511.StdDevRiskBudgeting

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# O'Leary Matrix Scaling and Standard-Deviation Fixed-Point Uniqueness

Formalization of Subsection 3.2 ("Existence and uniqueness of the fixed point in $S$") of Claudia
Fassino and Pierpaolo Uberti, *Some general results on risk budgeting portfolios*
(`arXiv:2603.15511v1`), together with the end-to-end standard-deviation convergence synthesis
combining Theorem 4, the Cauchy convergence theorem,
Theorem `\label{lallo}`, Theorem `\label{normrest}`, and Corollary 1.

## Main declarations

- `Papers.arxiv_2603_15511.oleary_matrix_scaling`,
  `Papers.arxiv_2603_15511.oleary_matrix_scaling_diagonal_mulVec`: Theorem 6
  (`\label{th:Oleary}`, Eq. `\label{eq:OLeary}`), proving unique existence of a solution
  $\mathrm{diag}(\mathbf{y}) V \mathbf{y} = \mathbf{x}^b$ in each of the $2^N$ open orthants
  and exact cardinality $2^N$ of the full solution set for $V \succ 0$ and
  $\mathbf{x}^b > \mathbf{0}$.
- `Papers.arxiv_2603_15511.oleary_pos_solution_dotProduct_eq_one`,
  `Papers.arxiv_2603_15511.normalized_oleary_pos_solution_mem_and_riskDelta_eq_zero`,
  `Papers.arxiv_2603_15511.mem_interiorPortfolioSimplex_of_riskDelta_stdDev_eq_zero`,
  `Papers.arxiv_2603_15511.existsUnique_riskDelta_stdDev_zero_of_posDef`: the exact proof steps
  of Corollary 1, showing $\mathbf{y}^t V \mathbf{y} = 1$, simplex normalization
  $\mathbf{z} = (\mathbf{1}^t \mathbf{y})^{-1}\mathbf{y} \in \mathring{S}$, and uniqueness of the
  zero of $\Delta$ in $S$.
- `Papers.arxiv_2603_15511.existsUnique_fixedPoint_stdDev_of_posDef`,
  `Papers.arxiv_2603_15511.existsUnique_fixedPoint_stdDev_of_posDef_general`,
  `Papers.arxiv_2603_15511.existsUnique_riskBudgetingPortfolio_stdDev_of_posDef`,
  `Papers.arxiv_2603_15511.existsUnique_riskBudgetingPortfolio_euler_of_posDef`: Corollary 1 for
  both $G(\mathbf{x}) = \mathbf{x} - (\mathrm{diag}(\mathbf{x}) V \mathbf{x} -
  (\mathbf{x}^t V \mathbf{x})\mathbf{x}^b)$ and general nonzero multipliers
  $k(\mathbf{x}) \ne 0$ on $S$, plus unique standard-deviation and Euler risk budgeting
  portfolios.
- `Papers.arxiv_2603_15511.tendsto_stdDev_iterate_unique_riskBudgetingPortfolio`,
  `Papers.arxiv_2603_15511.tendsto_stdDev_iterate_unique_riskBudgetingPortfolio_of_normrest`:
  end-to-end convergence of the standard-deviation iteration to the unique risk budgeting
  portfolio in $\mathring{S}$ (and unique fixed point of $G$ in $S$).
- `Papers.arxiv_2603_15511.nonvacuity_corollaryOne_exampleOne`,
  `Papers.arxiv_2603_15511.nonvacuity_fin2_nondiagonal_riskParity`,
  `Papers.arxiv_2603_15511.nonvacuity_fin2_diagonal_riskParity`: joint non-vacuity
  witnesses on the $5 \times 5$ covariance matrix `exampleOneCovMatrix` of Example 1 and on
  concrete $2 \times 2$ non-diagonal and diagonal symmetric positive definite matrices.

## Source correspondence

Corresponds to `fassino_uberti_manuscript.tex`
(`arXiv:2603.15511v1`), Subsection 3.2 (`lines 535–567`):
- Lines 538–545 (Theorem 6, Eq. `\label{eq:OLeary}`):
  `stdDevRiskContrib_eq_iff`, `stdDevRiskContrib_eq_iff_diagonal_mulVec`,
  `oleary_matrix_scaling`, `oleary_matrix_scaling_diagonal_mulVec`.
- Lines 547–556 (Corollary 1 setup and $\widehat{\mathbf{y}}^t V \widehat{\mathbf{y}} = 1$):
  `oleary_pos_solution_dotProduct_eq_one`.
- Lines 557–565 (normalized positive solution $\widehat{\mathbf{z}} \in \mathring{S}$ and
  uniqueness of $\Delta(\mathbf{x}) = \mathbf{0}$ in $S$):
  `stdDevRiskContrib_smul`, `portfolioVariance_smul`, `riskDelta_stdDevRiskContrib_smul`,
  `normalized_oleary_pos_solution_mem_and_riskDelta_eq_zero`,
  `mem_interiorPortfolioSimplex_of_riskDelta_stdDev_eq_zero`,
  `existsUnique_riskDelta_stdDev_zero_of_posDef`.
- Lines 548, 564–566 (Corollary 1 fixed-point uniqueness):
  `fixedPointOpMinus_stdDev_one_eq`, `existsUnique_fixedPoint_stdDev_of_posDef`,
  `existsUnique_fixedPoint_stdDev_of_posDef_general`,
  `existsUnique_riskBudgetingPortfolio_stdDev_of_posDef`,
  `existsUnique_riskBudgetingPortfolio_euler_of_posDef`.

## Formalization Notes

In `arXiv:2603.15511v1`:
1. Theorem 6 (`\label{th:Oleary}`, lines 538–545) states $\mathbf{x}^b \in \mathbb{R}^N$, whereas
   existence of $2^N$ solutions across all $2^N$ open orthants holds only when every coordinate
   of $\mathbf{x}^b$ is strictly positive ($\forall i,\; x^b_i > 0$). When $\mathbf{x}^b$ has
   negative or zero entries, solutions can fail to exist or have fewer than $2^N$ elements (see
   `Matrix.PosDef.diag_mulVec_eq_empty_fin1_neg`, `Matrix.PosDef.diag_mulVec_eq_fin2_zero_entry`,
   and `Papers.arxiv_2603_15511.Errata`).
2. Corollary 1 (lines 547–566) states $\mathbf{x}^b \in S$ (`portfolioSimplex N`), whereas
   uniqueness in $S$ fails for boundary risk budgets $\mathbf{x}^b \in S \setminus \mathring{S}$
   (proved by counterexample in `Papers.arxiv_2603_15511.Errata`). The sharp repaired
   hypothesis is $\mathbf{x}^b \in \mathring{S}$ (`interiorPortfolioSimplex N`), i.e.
   $\sum_{i=1}^N x^b_i = 1$ and $x^b_i > 0$ for every $i$.
-/

public section

namespace Papers.arxiv_2603_15511

open Filter Topology
open scoped Matrix

section TheoremSix

variable {N : ℕ}

/-- Coordinatewise characterization of `stdDevRiskContrib V y = xb`. -/
theorem stdDevRiskContrib_eq_iff (V : Matrix (Fin N) (Fin N) ℝ)
    (y xb : EuclideanSpace ℝ (Fin N)) :
    stdDevRiskContrib V y = xb ↔ ∀ i : Fin N, y.ofLp i * (V *ᵥ y.ofLp) i = xb.ofLp i := by
  constructor
  · intro h i
    rw [← stdDevRiskContrib_apply V y i, h]
  · intro h
    ext i
    rw [stdDevRiskContrib_apply, h i]

/-- Matrix-diagonal characterization `Matrix.diagonal y.ofLp *ᵥ (V *ᵥ y.ofLp) = xb.ofLp` of
`stdDevRiskContrib V y = xb`. -/
theorem stdDevRiskContrib_eq_iff_diagonal_mulVec (V : Matrix (Fin N) (Fin N) ℝ)
    (y xb : EuclideanSpace ℝ (Fin N)) :
    stdDevRiskContrib V y = xb ↔ Matrix.diagonal y.ofLp *ᵥ (V *ᵥ y.ofLp) = xb.ofLp := by
  rw [← stdDevRiskContrib_eq_diagonal_mulVec]
  exact ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ by ext i; exact congrFun h i⟩

/-- **Theorem 6 (`\label{th:Oleary}`, Eq. `\label{eq:OLeary}`, lines 538–545, sharpened to
$\mathbf{x}^b > \mathbf{0}$)**: for positive definite $V \in \mathbb{R}^{N \times N}$ and
strictly positive $\mathbf{x}^b \in \mathbb{R}^N$, each open orthant indexed by
$\sigma : \mathrm{Fin}\,N \to \mathrm{Bool}$ contains a unique $\mathbf{y} \in \mathbb{R}^N$
solving $\mathrm{diag}(\mathbf{y}) V \mathbf{y} = \mathbf{x}^b$, and the full solution set is
finite of cardinality $2^N$. -/
theorem oleary_matrix_scaling {N : ℕ} {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef)
    {xb : EuclideanSpace ℝ (Fin N)} (hxb : ∀ i : Fin N, 0 < xb.ofLp i) :
    (∀ σ : Fin N → Bool,
      ∃! y : EuclideanSpace ℝ (Fin N),
        (∀ i : Fin N, 0 < (if σ i then (1 : ℝ) else -1) * y.ofLp i) ∧
        stdDevRiskContrib V y = xb) ∧
    {y : EuclideanSpace ℝ (Fin N) | stdDevRiskContrib V y = xb}.Finite ∧
    {y : EuclideanSpace ℝ (Fin N) | stdDevRiskContrib V y = xb}.ncard = 2 ^ N := by
  let S₁ : Set (EuclideanSpace ℝ (Fin N)) := {y | stdDevRiskContrib V y = xb}
  let S₂ : Set (Fin N → ℝ) := {u | ∀ i : Fin N, u i * (V *ᵥ u) i = xb.ofLp i}
  have himg : WithLp.ofLp '' S₁ = S₂ := by
    ext u
    simp only [Set.mem_image, Set.mem_ofPred_eq, S₁, S₂]
    constructor
    · rintro ⟨y, hy, rfl⟩ i
      exact (stdDevRiskContrib_eq_iff V y xb).mp hy i
    · intro hu
      exact ⟨WithLp.toLp 2 u, (stdDevRiskContrib_eq_iff V (WithLp.toLp 2 u) xb).mpr hu, rfl⟩
  have hinj : Function.Injective (WithLp.ofLp : EuclideanSpace ℝ (Fin N) → Fin N → ℝ) :=
    WithLp.ofLp_injective 2
  refine ⟨fun σ ↦ ?_, ?_, ?_⟩
  · obtain ⟨u, ⟨hu_orth, hu_eq⟩, hu_uniq⟩ :=
      PaperLib.Matrix.PosDef.existsUnique_orthant_diag_mulVec_eq hV hxb σ
    refine ⟨WithLp.toLp 2 u, ⟨hu_orth, (stdDevRiskContrib_eq_iff V _ xb).mpr hu_eq⟩, ?_⟩
    rintro y ⟨hy_orth, hy_eq⟩
    have hy_u : y.ofLp = u := hu_uniq y.ofLp ⟨hy_orth, (stdDevRiskContrib_eq_iff V y xb).mp hy_eq⟩
    exact hinj hy_u
  · have hfin₂ : S₂.Finite := PaperLib.Matrix.PosDef.finite_diag_mulVec_eq hV hxb
    rw [← himg] at hfin₂
    exact hfin₂.of_finite_image hinj.injOn
  · rw [← Set.ncard_image_of_injective S₁ hinj, himg]
    simpa using PaperLib.Matrix.PosDef.ncard_diag_mulVec_eq hV hxb

/-- Diagonal-matrix-vector formulation of Theorem 6 (`\label{th:Oleary}`,
Eq. `\label{eq:OLeary}`): every open orthant contains a unique solution to
`Matrix.diagonal y.ofLp *ᵥ (V *ᵥ y.ofLp) = xb.ofLp`, and the solution set has cardinality
`2 ^ N`. -/
theorem oleary_matrix_scaling_diagonal_mulVec {N : ℕ} {V : Matrix (Fin N) (Fin N) ℝ}
    (hV : V.PosDef) {xb : EuclideanSpace ℝ (Fin N)} (hxb : ∀ i : Fin N, 0 < xb.ofLp i) :
    (∀ σ : Fin N → Bool,
      ∃! y : EuclideanSpace ℝ (Fin N),
        (∀ i : Fin N, 0 < (if σ i then (1 : ℝ) else -1) * y.ofLp i) ∧
        Matrix.diagonal y.ofLp *ᵥ (V *ᵥ y.ofLp) = xb.ofLp) ∧
    {y : EuclideanSpace ℝ (Fin N) |
      Matrix.diagonal y.ofLp *ᵥ (V *ᵥ y.ofLp) = xb.ofLp}.Finite ∧
    {y : EuclideanSpace ℝ (Fin N) |
      Matrix.diagonal y.ofLp *ᵥ (V *ᵥ y.ofLp) = xb.ofLp}.ncard = 2 ^ N := by
  simpa only [← stdDevRiskContrib_eq_iff_diagonal_mulVec] using oleary_matrix_scaling hV hxb

end TheoremSix

section CorollaryOne

variable {N : ℕ}

private lemma ne_zero_of_mem_portfolioSimplex {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ portfolioSimplex N) : x ≠ 0 := by
  intro h0
  have hsum := ((mem_portfolioSimplex_iff N x).mp hx).2
  rw [h0] at hsum
  simp at hsum

private lemma pos_of_mem_portfolioSimplex {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ portfolioSimplex N) : 0 < N := by
  by_contra h0
  have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
  subst hN0
  have hsum := ((mem_portfolioSimplex_iff 0 x).mp hx).2
  simp at hsum

/-- Quadratic degree-$2$ homogeneity of `stdDevRiskContrib`. -/
theorem stdDevRiskContrib_smul (V : Matrix (Fin N) (Fin N) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    stdDevRiskContrib V (c • x) = (c ^ 2) • stdDevRiskContrib V x := by
  ext i
  simp only [stdDevRiskContrib_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec_smul]
  ring

/-- Quadratic degree-$2$ homogeneity of `portfolioVariance`. -/
theorem portfolioVariance_smul (V : Matrix (Fin N) (Fin N) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    portfolioVariance V (c • x) = c ^ 2 * portfolioVariance V x := by
  rw [← sum_stdDevRiskContrib_eq_portfolioVariance, stdDevRiskContrib_smul]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    sum_stdDevRiskContrib_eq_portfolioVariance]

/-- Quadratic degree-$2$ homogeneity of the standard-deviation residual
$\Delta(\mathbf{x}) = \mathrm{diag}(\mathbf{x}) V \mathbf{x} -
(\mathbf{x}^t V \mathbf{x}) \mathbf{x}^b$. -/
theorem riskDelta_stdDevRiskContrib_smul (V : Matrix (Fin N) (Fin N) ℝ)
    (xb x : EuclideanSpace ℝ (Fin N)) (c : ℝ) :
    riskDelta (stdDevRiskContrib V) xb (c • x) =
      (c ^ 2) • riskDelta (stdDevRiskContrib V) xb x := by
  rw [riskDelta_stdDevRiskContrib_eq, stdDevRiskContrib_smul, portfolioVariance_smul,
    riskDelta_stdDevRiskContrib_eq, smul_sub, smul_smul]

/-- **Corollary 1, Proof Step 1 (line 554)**: if $\mathbf{x}^b \in \mathring{S}$ and
$\mathbf{y}$ is a strictly positive solution to $\mathrm{diag}(\mathbf{y}) V \mathbf{y} =
\mathbf{x}^b$, then $\mathbf{y}^t V \mathbf{y} = 1$, $\mathbf{y} \ne \mathbf{0}$, and
$\sum_{i=1}^N y_i > 0$. -/
theorem oleary_pos_solution_dotProduct_eq_one {V : Matrix (Fin N) (Fin N) ℝ}
    {xb y : EuclideanSpace ℝ (Fin N)} (hxb : xb ∈ interiorPortfolioSimplex N)
    (hy_pos : ∀ i : Fin N, 0 < y.ofLp i) (hy_eq : stdDevRiskContrib V y = xb) :
    portfolioVariance V y = 1 ∧ y ≠ 0 ∧ 0 < ∑ i : Fin N, y.ofLp i := by
  have hN : 0 < N := pos_of_mem_portfolioSimplex (interiorPortfolioSimplex_subset N hxb)
  have hxb_sum : ∑ i : Fin N, xb.ofLp i = 1 := ((mem_interiorPortfolioSimplex_iff N xb).mp hxb).2
  have hvar : portfolioVariance V y = 1 := by
    rw [← sum_stdDevRiskContrib_eq_portfolioVariance, hy_eq, hxb_sum]
  obtain ⟨i₀⟩ := Fin.pos_iff_nonempty.mp hN
  have hy_ne : y ≠ 0 := by
    intro h0
    have hlt := hy_pos i₀
    rw [h0] at hlt
    exact lt_irrefl 0 hlt
  have hy_sum : 0 < ∑ i : Fin N, y.ofLp i :=
    Finset.sum_pos (fun i _ ↦ hy_pos i) ⟨i₀, Finset.mem_univ i₀⟩
  exact ⟨hvar, hy_ne, hy_sum⟩

/-- **Corollary 1, Proof Step 2 (lines 557–564)**: normalizing a strictly positive O'Leary scaling
solution $\mathbf{y}$ via $\mathbf{z} = (\sum_{i=1}^N y_i)^{-1} \mathbf{y}$ produces an interior
simplex portfolio $\mathbf{z} \in \mathring{S}$ satisfying $\Delta(\mathbf{z}) = \mathbf{0}$. -/
theorem normalized_oleary_pos_solution_mem_and_riskDelta_eq_zero {V : Matrix (Fin N) (Fin N) ℝ}
    {xb y : EuclideanSpace ℝ (Fin N)} (hxb : xb ∈ interiorPortfolioSimplex N)
    (hy_pos : ∀ i : Fin N, 0 < y.ofLp i) (hy_eq : stdDevRiskContrib V y = xb) :
    let z : EuclideanSpace ℝ (Fin N) := (∑ i : Fin N, y.ofLp i)⁻¹ • y
    z ∈ interiorPortfolioSimplex N ∧ riskDelta (stdDevRiskContrib V) xb z = 0 := by
  obtain ⟨hvar, _, hy_sum⟩ := oleary_pos_solution_dotProduct_eq_one hxb hy_pos hy_eq
  dsimp only
  set s : ℝ := ∑ i : Fin N, y.ofLp i
  have hs_ne : s ≠ 0 := hy_sum.ne'
  refine ⟨?_, ?_⟩
  · rw [mem_interiorPortfolioSimplex_iff]
    refine ⟨fun i ↦ mul_pos (inv_pos.mpr hy_sum) (hy_pos i), ?_⟩
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hs_ne
  · have hΔy : riskDelta (stdDevRiskContrib V) xb y = 0 := by
      rw [riskDelta_stdDevRiskContrib_eq, hy_eq, hvar, one_smul, sub_self]
    rw [riskDelta_stdDevRiskContrib_smul, hΔy, smul_zero]

/-- **Corollary 1, Proof Step 3 (converse interiority, lines 557–565)**: when $V \succ 0$ and
$\mathbf{x}^b \in \mathring{S}$, every simplex solution $\mathbf{z}' \in S$ of
$\Delta(\mathbf{z}') = \mathbf{0}$ satisfies $\mathbf{z}' \ne \mathbf{0}$,
$(\mathbf{z}')^t V \mathbf{z}' > 0$, and $\mathbf{z}' \in \mathring{S}$. -/
theorem mem_interiorPortfolioSimplex_of_riskDelta_stdDev_eq_zero
    {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef) {xb z : EuclideanSpace ℝ (Fin N)}
    (hxb : xb ∈ interiorPortfolioSimplex N) (hz : z ∈ portfolioSimplex N)
    (hΔ : riskDelta (stdDevRiskContrib V) xb z = 0) :
    z ∈ interiorPortfolioSimplex N ∧ 0 < portfolioVariance V z := by
  have hz_ne : z ≠ 0 := ne_zero_of_mem_portfolioSimplex hz
  have hvar : 0 < portfolioVariance V z := portfolioVariance_pos hV hz_ne
  have htot : 0 < ∑ i : Fin N, (stdDevRiskContrib V z).ofLp i := by
    rwa [sum_stdDevRiskContrib_eq_portfolioVariance]
  have hz_pos : ∀ i : Fin N, 0 < z.ofLp i := fun i ↦ by
    have hrc : 0 < (stdDevRiskContrib V z).ofLp i := rc_pos_of_riskDelta_eq_zero hxb hΔ htot i
    rw [stdDevRiskContrib_apply] at hrc
    have hzi_nn : 0 ≤ z.ofLp i := ((mem_portfolioSimplex_iff N z).mp hz).1 i
    exact lt_of_le_of_ne hzi_nn (left_ne_zero_of_mul hrc.ne').symm
  refine ⟨(mem_interiorPortfolioSimplex_iff N z).mpr
    ⟨hz_pos, ((mem_portfolioSimplex_iff N z).mp hz).2⟩, hvar⟩

/-- **Corollary 1, Proof Step 4 (lines 557–565)**: for $N > 0$, $V \succ 0$, and
$\mathbf{x}^b \in \mathring{S}$, there exists a unique $\mathbf{z} \in S$ satisfying
$\Delta(\mathbf{z}) = \mathbf{0}$, and $\mathbf{z} \in \mathring{S}$. -/
theorem existsUnique_riskDelta_stdDev_zero_of_posDef {N : ℕ} (hN : 0 < N)
    {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef)
    {xb : EuclideanSpace ℝ (Fin N)} (hxb : xb ∈ interiorPortfolioSimplex N) :
    ∃! z : EuclideanSpace ℝ (Fin N),
      z ∈ portfolioSimplex N ∧ riskDelta (stdDevRiskContrib V) xb z = 0 := by
  have _ := Fin.pos_iff_nonempty.mp hN
  have hxb_pos : ∀ i : Fin N, 0 < xb.ofLp i := ((mem_interiorPortfolioSimplex_iff N xb).mp hxb).1
  have hO := oleary_matrix_scaling hV hxb_pos
  obtain ⟨y, ⟨hy_pos_raw, hy_eq⟩, hy_uniq⟩ := hO.1 (fun _ ↦ true)
  have hy_pos : ∀ i : Fin N, 0 < y.ofLp i := fun i ↦ by simpa using hy_pos_raw i
  obtain ⟨hz_int, hΔz⟩ :=
    normalized_oleary_pos_solution_mem_and_riskDelta_eq_zero hxb hy_pos hy_eq
  refine ⟨(∑ i : Fin N, y.ofLp i)⁻¹ • y, ⟨interiorPortfolioSimplex_subset N hz_int, hΔz⟩, ?_⟩
  rintro z' ⟨hz'_mem, hΔz'⟩
  obtain ⟨hz'_int, hvar'⟩ :=
    mem_interiorPortfolioSimplex_of_riskDelta_stdDev_eq_zero hV hxb hz'_mem hΔz'
  have hz'_ne : z' ≠ 0 := ne_zero_of_mem_portfolioSimplex hz'_mem
  have hσ_pos : 0 < portfolioStdDev V z' := portfolioStdDev_pos hV hz'_ne
  let y' : EuclideanSpace ℝ (Fin N) := (portfolioStdDev V z')⁻¹ • z'
  have hy'_pos : ∀ i : Fin N, 0 < y'.ofLp i := fun i ↦
    mul_pos (inv_pos.mpr hσ_pos) (((mem_interiorPortfolioSimplex_iff N z').mp hz'_int).1 i)
  have hy'_eq : stdDevRiskContrib V y' = xb := by
    have hrc' : stdDevRiskContrib V z' = portfolioVariance V z' • xb :=
      sub_eq_zero.mp (by simpa [riskDelta_stdDevRiskContrib_eq] using hΔz')
    rw [show y' = (portfolioStdDev V z')⁻¹ • z' from rfl, stdDevRiskContrib_smul, hrc', smul_smul,
      ← portfolioStdDev_sq_eq_portfolioVariance hV z']
    have hcoeff : (portfolioStdDev V z')⁻¹ ^ 2 * portfolioStdDev V z' ^ 2 = 1 := by
      field_simp [hσ_pos.ne']
    rw [hcoeff, one_smul]
  have hy'_eq_y : y' = y := hy_uniq y' ⟨fun i ↦ by simpa using hy'_pos i, hy'_eq⟩
  have hsum_z' : ∑ i : Fin N, z'.ofLp i = 1 := ((mem_portfolioSimplex_iff N z').mp hz'_mem).2
  have hsum_y' : ∑ i : Fin N, y'.ofLp i = (portfolioStdDev V z')⁻¹ := by
    simp only [y', WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      hsum_z', mul_one]
  calc z'
    _ = portfolioStdDev V z' • y' := by
      rw [show y' = (portfolioStdDev V z')⁻¹ • z' from rfl, smul_smul,
        mul_inv_cancel₀ hσ_pos.ne', one_smul]
    _ = (∑ i : Fin N, y'.ofLp i)⁻¹ • y' := by rw [hsum_y', inv_inv]
    _ = (∑ i : Fin N, y.ofLp i)⁻¹ • y := by rw [hy'_eq_y]

/-- Equivalence between `fixedPointOpMinus (stdDevRiskContrib V) xb (fun _ ↦ 1)` and the literal
fixed-point operator $G(\mathbf{x}) = \mathbf{x} - (\mathrm{diag}(\mathbf{x}) V \mathbf{x} -
(\mathbf{x}^t V \mathbf{x}) \mathbf{x}^b)$ of Corollary 1 (line 548). -/
theorem fixedPointOpMinus_stdDev_one_eq (V : Matrix (Fin N) (Fin N) ℝ)
    (xb x : EuclideanSpace ℝ (Fin N)) :
    fixedPointOpMinus (stdDevRiskContrib V) xb (fun _ ↦ 1) x =
      x - (stdDevRiskContrib V x - portfolioVariance V x • xb) := by
  rw [fixedPointOpMinus_def, one_smul, riskDelta_stdDevRiskContrib_eq]

/-- **Corollary 1 (general nonzero multiplier, lines 547–566)**: for $N > 0$, $V \succ 0$,
$\mathbf{x}^b \in \mathring{S}$, and any multiplier function $k$ nonvanishing on $S$, the operator
$G(\mathbf{x}) = \mathbf{x} - k(\mathbf{x})\Delta(\mathbf{x})$ has a unique fixed point
$\widehat{\mathbf{x}} \in S$; moreover $\widehat{\mathbf{x}} \in \mathring{S}$ and
$\widehat{\mathbf{x}}$ is a standard-deviation risk budgeting portfolio. -/
theorem existsUnique_fixedPoint_stdDev_of_posDef_general {N : ℕ} (hN : 0 < N)
    {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef)
    {xb : EuclideanSpace ℝ (Fin N)} (hxb : xb ∈ interiorPortfolioSimplex N)
    {k : EuclideanSpace ℝ (Fin N) → ℝ} (hk : ∀ x ∈ portfolioSimplex N, k x ≠ 0) :
    (∃! x_hat : EuclideanSpace ℝ (Fin N),
      x_hat ∈ portfolioSimplex N ∧
        Function.IsFixedPt (fixedPointOpMinus (stdDevRiskContrib V) xb k) x_hat) ∧
    ∀ x_hat ∈ portfolioSimplex N,
      Function.IsFixedPt (fixedPointOpMinus (stdDevRiskContrib V) xb k) x_hat →
        x_hat ∈ interiorPortfolioSimplex N ∧
        IsRiskBudgetingPortfolio (stdDevRiskContrib V) xb x_hat := by
  obtain ⟨z, ⟨hz_mem, hΔz⟩, hz_uniq⟩ := existsUnique_riskDelta_stdDev_zero_of_posDef hN hV hxb
  refine ⟨⟨z, ⟨hz_mem, isFixedPt_fixedPointOpMinus_of_riskDelta _ _ k hΔz⟩, ?_⟩, ?_⟩
  · rintro x' ⟨hx'_mem, hx'_fix⟩
    have hΔ' : riskDelta (stdDevRiskContrib V) xb x' = 0 :=
      (isFixedPt_fixedPointOpMinus_iff _ _ (hk x' hx'_mem)).mp hx'_fix
    exact hz_uniq x' ⟨hx'_mem, hΔ'⟩
  · intro x_hat hx_mem hx_fix
    have hΔ : riskDelta (stdDevRiskContrib V) xb x_hat = 0 :=
      (isFixedPt_fixedPointOpMinus_iff _ _ (hk x_hat hx_mem)).mp hx_fix
    refine ⟨(mem_interiorPortfolioSimplex_of_riskDelta_stdDev_eq_zero hV hxb hx_mem hΔ).1, ?_⟩
    exact (isRiskBudgetingPortfolio_iff_riskDelta_eq_zero _ _ _).mpr ⟨hx_mem, hΔ⟩

/-- **Corollary 1 (lines 547–566, sharpened to $\mathbf{x}^b \in \mathring{S}$)**: for $N > 0$,
$V \succ 0$, and $\mathbf{x}^b \in \mathring{S}$, the literal map
$G(\mathbf{x}) = \mathbf{x} - (\mathrm{diag}(\mathbf{x}) V \mathbf{x} -
(\mathbf{x}^t V \mathbf{x}) \mathbf{x}^b)$ admits a unique fixed point
$\widehat{\mathbf{x}} \in S$; moreover $\widehat{\mathbf{x}} \in \mathring{S}$ and
$\widehat{\mathbf{x}}$ is a standard-deviation risk budgeting portfolio. -/
theorem existsUnique_fixedPoint_stdDev_of_posDef {N : ℕ} (hN : 0 < N)
    {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef)
    {xb : EuclideanSpace ℝ (Fin N)} (hxb : xb ∈ interiorPortfolioSimplex N) :
    (∃! x_hat : EuclideanSpace ℝ (Fin N),
      x_hat ∈ portfolioSimplex N ∧
        Function.IsFixedPt
          (fun x ↦ x - (stdDevRiskContrib V x - portfolioVariance V x • xb)) x_hat) ∧
    ∀ x_hat ∈ portfolioSimplex N,
      Function.IsFixedPt
        (fun x ↦ x - (stdDevRiskContrib V x - portfolioVariance V x • xb)) x_hat →
        x_hat ∈ interiorPortfolioSimplex N ∧
        IsRiskBudgetingPortfolio (stdDevRiskContrib V) xb x_hat := by
  have heq : fixedPointOpMinus (stdDevRiskContrib V) xb (fun _ ↦ 1) =
      fun x ↦ x - (stdDevRiskContrib V x - portfolioVariance V x • xb) :=
    funext (fixedPointOpMinus_stdDev_one_eq V xb)
  simpa only [heq] using
    existsUnique_fixedPoint_stdDev_of_posDef_general hN hV hxb (k := fun _ ↦ 1)
      (fun _ _ ↦ one_ne_zero)

/-- Unique existence of the standard-deviation risk budgeting portfolio in $S$ (and
$\mathring{S}$) for $N > 0$, $V \succ 0$, and $\mathbf{x}^b \in \mathring{S}$. -/
theorem existsUnique_riskBudgetingPortfolio_stdDev_of_posDef {N : ℕ} (hN : 0 < N)
    {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef)
    {xb : EuclideanSpace ℝ (Fin N)} (hxb : xb ∈ interiorPortfolioSimplex N) :
    (∃! x_hat : EuclideanSpace ℝ (Fin N),
      IsRiskBudgetingPortfolio (stdDevRiskContrib V) xb x_hat) ∧
    ∀ x_hat : EuclideanSpace ℝ (Fin N),
      IsRiskBudgetingPortfolio (stdDevRiskContrib V) xb x_hat →
        x_hat ∈ interiorPortfolioSimplex N := by
  have huniq := existsUnique_riskDelta_stdDev_zero_of_posDef hN hV hxb
  refine ⟨?_, ?_⟩
  · simpa only [isRiskBudgetingPortfolio_iff_riskDelta_eq_zero] using huniq
  · intro x_hat hx_rb
    obtain ⟨hx_mem, hΔ⟩ := (isRiskBudgetingPortfolio_iff_riskDelta_eq_zero _ _ _).mp hx_rb
    exact (mem_interiorPortfolioSimplex_of_riskDelta_stdDev_eq_zero hV hxb hx_mem hΔ).1

/-- Unique existence of the Euler standard-deviation risk budgeting portfolio
$\mathrm{RC}^\sigma(\mathbf{x}) = \sigma(\mathbf{x})^{-1} \mathrm{diag}(\mathbf{x}) V \mathbf{x}$
for $N > 0$, $V \succ 0$, and $\mathbf{x}^b \in \mathring{S}$. -/
theorem existsUnique_riskBudgetingPortfolio_euler_of_posDef {N : ℕ} (hN : 0 < N)
    {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef)
    {xb : EuclideanSpace ℝ (Fin N)} (hxb : xb ∈ interiorPortfolioSimplex N) :
    ∃! x_hat : EuclideanSpace ℝ (Fin N),
      IsRiskBudgetingPortfolio
        (fun y ↦ (portfolioStdDev V y)⁻¹ • stdDevRiskContrib V y) xb x_hat := by
  have heq :
      ∀ x : EuclideanSpace ℝ (Fin N),
        IsRiskBudgetingPortfolio
            (fun y ↦ (portfolioStdDev V y)⁻¹ • stdDevRiskContrib V y) xb x ↔
          IsRiskBudgetingPortfolio (stdDevRiskContrib V) xb x := by
    intro x
    by_cases hx : x ∈ portfolioSimplex N
    · exact isRiskBudgetingPortfolio_euler_iff hV xb (ne_zero_of_mem_portfolioSimplex hx)
    · constructor <;> intro h <;>
        exact False.elim (hx ((isRiskBudgetingPortfolio_iff _ _ _).mp h).1)
  simpa only [heq] using (existsUnique_riskBudgetingPortfolio_stdDev_of_posDef hN hV hxb).1

end CorollaryOne

section ConvergenceSynthesis

variable {N : ℕ}

/-- **End-to-end standard-deviation convergence synthesis**: combining Theorem 4, the Cauchy
theorem, Theorem `\label{lallo}`, and Corollary 1, for $N > 0$,
$V \succ 0$, and $\mathbf{x}^b \in \mathring{S}$, every sequence $\{\mathbf{x}_n\} \subset S$
generated by $\mathbf{x}_{n+1} = \mathbf{x}_n + k_n \Delta(\mathbf{x}_n)$ with finitely many
cubic fallback steps ($0 \le L < 1$) and bounded multipliers $|k_n| \le K$ converges to the unique
standard-deviation risk budgeting portfolio $\widehat{\mathbf{x}} \in \mathring{S}$, which is also
the unique fixed point of $G(\mathbf{x}) = \mathbf{x} - (\mathrm{diag}(\mathbf{x}) V \mathbf{x} -
(\mathbf{x}^t V \mathbf{x}) \mathbf{x}^b)$ in $S$. -/
theorem tendsto_stdDev_iterate_unique_riskBudgetingPortfolio {N : ℕ} (hN : 0 < N)
    {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef)
    {xb : EuclideanSpace ℝ (Fin N)} (hxb : xb ∈ interiorPortfolioSimplex N)
    {x : ℕ → EuclideanSpace ℝ (Fin N)} {k : ℕ → ℝ}
    (hx_succ : ∀ n : ℕ, x (n + 1) = x n + k n • riskDelta (stdDevRiskContrib V) xb (x n))
    {L K : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hstep : ∀ n : ℕ, IsQuarticOrCubicStep V xb L (x n) (k n))
    (hfin : {n : ℕ | ¬ stdDevQuartic V xb L (x n) (k n) ≤ 0}.Finite)
    (hk_bdd : ∀ n : ℕ, |k n| ≤ K) (hx_mem : ∀ n : ℕ, x n ∈ portfolioSimplex N) :
    ∃ x_hat : EuclideanSpace ℝ (Fin N),
      x_hat ∈ interiorPortfolioSimplex N ∧
      IsRiskBudgetingPortfolio (stdDevRiskContrib V) xb x_hat ∧
      Function.IsFixedPt
        (fun y ↦ y - (stdDevRiskContrib V y - portfolioVariance V y • xb)) x_hat ∧
      Tendsto x atTop (𝓝 x_hat) ∧
      (∀ x' : EuclideanSpace ℝ (Fin N),
        IsRiskBudgetingPortfolio (stdDevRiskContrib V) xb x' → x' = x_hat) ∧
      ∀ x' ∈ portfolioSimplex N,
        Function.IsFixedPt
          (fun y ↦ y - (stdDevRiskContrib V y - portfolioVariance V y • xb)) x' → x' = x_hat := by
  obtain ⟨x_tilde, hlim_x, hrb, _⟩ :=
    exists_stdDev_riskBudgetingPortfolio V xb hx_succ hL₀ hL₁ hstep hfin hk_bdd hx_mem
  obtain ⟨⟨x_u, hx_u_rb, hx_u_uniq⟩, hx_u_int⟩ :=
    existsUnique_riskBudgetingPortfolio_stdDev_of_posDef hN hV hxb
  obtain ⟨⟨x_g, ⟨hx_g_mem, hx_g_fix⟩, hx_g_uniq⟩, _⟩ :=
    existsUnique_fixedPoint_stdDev_of_posDef hN hV hxb
  have htilde_eq : x_tilde = x_u := hx_u_uniq x_tilde hrb
  have hΔtilde : riskDelta (stdDevRiskContrib V) xb x_tilde = 0 :=
    ((isRiskBudgetingPortfolio_iff_riskDelta_eq_zero _ _ _).mp hrb).2
  have htilde_fix : Function.IsFixedPt
      (fun y ↦ y - (stdDevRiskContrib V y - portfolioVariance V y • xb)) x_tilde := by
    simp [Function.IsFixedPt, ← riskDelta_stdDevRiskContrib_eq, hΔtilde]
  have htilde_mem : x_tilde ∈ portfolioSimplex N :=
    ((isRiskBudgetingPortfolio_iff _ _ _).mp hrb).1
  have htilde_eq_g : x_tilde = x_g := hx_g_uniq x_tilde ⟨htilde_mem, htilde_fix⟩
  refine ⟨x_tilde, hx_u_int x_tilde hrb, hrb, htilde_fix, hlim_x, ?_, ?_⟩
  · intro x' hx'
    rw [htilde_eq]
    exact hx_u_uniq x' hx'
  · intro x' hx'_mem hx'_fix
    rw [htilde_eq_g]
    exact hx_g_uniq x' ⟨hx'_mem, hx'_fix⟩

/-- Variant of `tendsto_stdDev_iterate_unique_riskBudgetingPortfolio` where simplex invariance
$\mathbf{x}_n \in S$ is deduced from $\mathbf{x}_0 \in S$ and the Theorem `\label{normrest}`
step-size bounds on $|k_n|$. -/
theorem tendsto_stdDev_iterate_unique_riskBudgetingPortfolio_of_normrest {N : ℕ} (hN : 0 < N)
    {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef)
    {xb : EuclideanSpace ℝ (Fin N)} (hxb : xb ∈ interiorPortfolioSimplex N)
    {x : ℕ → EuclideanSpace ℝ (Fin N)} {k : ℕ → ℝ}
    (hx₀ : x 0 ∈ portfolioSimplex N)
    (hx_succ : ∀ n : ℕ, x (n + 1) = x n + k n • riskDelta (stdDevRiskContrib V) xb (x n))
    {L K : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hstep : ∀ n : ℕ, IsQuarticOrCubicStep V xb L (x n) (k n))
    (hfin : {n : ℕ | ¬ stdDevQuartic V xb L (x n) (k n) ≤ 0}.Finite)
    (hk_bdd : ∀ n : ℕ, |k n| ≤ K)
    (hnormrest : ∀ n : ℕ, ∀ (hk : k n ≠ 0)
      (hΔ : riskDelta (stdDevRiskContrib V) xb (x n) ≠ 0),
      |k n| ≤ (Finset.univ.filter fun i : Fin N ↦
          0 < k n * (riskDelta (stdDevRiskContrib V) xb (x n)).ofLp i).inf'
        (stdDevRiskDelta_posIdx_nonempty V (interiorPortfolioSimplex_subset N hxb) (x n) hk hΔ)
        (fun i ↦ (1 - (x n).ofLp i) / |(riskDelta (stdDevRiskContrib V) xb (x n)).ofLp i|) ∧
      |k n| ≤ (Finset.univ.filter fun i : Fin N ↦
          k n * (riskDelta (stdDevRiskContrib V) xb (x n)).ofLp i < 0).inf'
        (stdDevRiskDelta_negIdx_nonempty V (interiorPortfolioSimplex_subset N hxb) (x n) hk hΔ)
        (fun i ↦ (x n).ofLp i / |(riskDelta (stdDevRiskContrib V) xb (x n)).ofLp i|)) :
    ∃ x_hat : EuclideanSpace ℝ (Fin N),
      x_hat ∈ interiorPortfolioSimplex N ∧
      IsRiskBudgetingPortfolio (stdDevRiskContrib V) xb x_hat ∧
      Function.IsFixedPt
        (fun y ↦ y - (stdDevRiskContrib V y - portfolioVariance V y • xb)) x_hat ∧
      Tendsto x atTop (𝓝 x_hat) ∧
      (∀ x' : EuclideanSpace ℝ (Fin N),
        IsRiskBudgetingPortfolio (stdDevRiskContrib V) xb x' → x' = x_hat) ∧
      ∀ x' ∈ portfolioSimplex N,
        Function.IsFixedPt
          (fun y ↦ y - (stdDevRiskContrib V y - portfolioVariance V y • xb)) x' → x' = x_hat := by
  have hx_mem : ∀ n : ℕ, x n ∈ portfolioSimplex N := fun n ↦ by
    induction n with
    | zero => exact hx₀
    | succ n ih =>
      rw [hx_succ n]
      by_cases hk0 : k n = 0
      · simpa [hk0] using ih
      · by_cases hΔ0 : riskDelta (stdDevRiskContrib V) xb (x n) = 0
        · simpa [hΔ0] using ih
        · obtain ⟨hpos, hneg⟩ := hnormrest n hk0 hΔ0
          exact mem_portfolioSimplex_step_stdDev_of_le_inf' V
            (interiorPortfolioSimplex_subset N hxb) ih hk0 hΔ0 hpos hneg
  exact tendsto_stdDev_iterate_unique_riskBudgetingPortfolio hN hV hxb hx_succ hL₀ hL₁ hstep hfin
    hk_bdd hx_mem

end ConvergenceSynthesis

section NonVacuity

/-- Joint non-vacuity check on `exampleOneCovMatrix` ($5 \times 5$ SPD matrix of Example 1) and
the equal-weight risk-parity budget `barycenterPortfolio 5`: all hypotheses of Theorem 6 and
Corollary 1 hold jointly, yielding $2^5$ O'Leary scaling solutions and a unique risk-parity
portfolio $\widehat{\mathbf{x}} \in \mathring{S}$. -/
theorem nonvacuity_corollaryOne_exampleOne :
    let xb := barycenterPortfolio 5
    (0 < (5 : ℕ) ∧ exampleOneCovMatrix.PosDef ∧ xb ∈ interiorPortfolioSimplex 5) ∧
    {y : EuclideanSpace ℝ (Fin 5) | stdDevRiskContrib exampleOneCovMatrix y = xb}.ncard = 2 ^ 5 ∧
    (∃! x_hat : EuclideanSpace ℝ (Fin 5),
      x_hat ∈ portfolioSimplex 5 ∧
        Function.IsFixedPt
          (fun x ↦ x - (stdDevRiskContrib exampleOneCovMatrix x -
            portfolioVariance exampleOneCovMatrix x • xb)) x_hat) ∧
    ∃ x_hat ∈ interiorPortfolioSimplex 5,
      IsRiskBudgetingPortfolio (stdDevRiskContrib exampleOneCovMatrix) xb x_hat := by
  intro xb
  have h5 : 0 < (5 : ℕ) := by norm_num
  have hxb : xb ∈ interiorPortfolioSimplex 5 :=
    barycenterPortfolio_mem_interiorPortfolioSimplex h5
  have hxb_pos : ∀ i : Fin 5, 0 < xb.ofLp i := ((mem_interiorPortfolioSimplex_iff 5 xb).mp hxb).1
  obtain ⟨_, _, hcard⟩ := oleary_matrix_scaling exampleOneCovMatrix_posDef hxb_pos
  obtain ⟨⟨x_hat, ⟨hx_mem, hx_fix⟩, hx_uniq⟩, hprop_fix⟩ :=
    existsUnique_fixedPoint_stdDev_of_posDef h5 exampleOneCovMatrix_posDef hxb
  obtain ⟨hx_int, hx_rb⟩ := hprop_fix x_hat hx_mem hx_fix
  exact ⟨⟨h5, exampleOneCovMatrix_posDef, hxb⟩, hcard,
    ⟨x_hat, ⟨hx_mem, hx_fix⟩, hx_uniq⟩, x_hat, hx_int, hx_rb⟩

/-- Concrete $2 \times 2$ non-diagonal symmetric positive definite witness
$V_2 = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ with equal risk-parity budget
$\mathbf{x}^b = (1/2, 1/2)$: verifies $V_2 \succ 0$, O'Leary scaling count $4 = 2^2$, exact
unique risk-parity fixed point $\widehat{\mathbf{x}} = (1/2, 1/2) \in \mathring{S}$, and
convergence of the geometric standard-deviation iteration starting at $(3/4, 1/4)$. -/
theorem nonvacuity_fin2_nondiagonal_riskParity :
    let V₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let xb₂ : EuclideanSpace ℝ (Fin 2) := barycenterPortfolio 2
    let x_hat₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
      WithLp.toLp 2 ![1 / 2 + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n,
        1 / 2 - (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n]
    let k : ℕ → ℝ := fun _ ↦ -(1 / 4 : ℝ)
    V₂.PosDef ∧
    xb₂ = x_hat₂ ∧
    xb₂ ∈ interiorPortfolioSimplex 2 ∧
    {y : EuclideanSpace ℝ (Fin 2) | stdDevRiskContrib V₂ y = xb₂}.ncard = 4 ∧
    (∃! x_hat : EuclideanSpace ℝ (Fin 2),
      x_hat ∈ portfolioSimplex 2 ∧
        Function.IsFixedPt
          (fun w ↦ w - (stdDevRiskContrib V₂ w - portfolioVariance V₂ w • xb₂)) x_hat) ∧
    IsRiskBudgetingPortfolio (stdDevRiskContrib V₂) xb₂ x_hat₂ ∧
    Tendsto x atTop (𝓝 x_hat₂) ∧
    (∀ n : ℕ, x (n + 1) = x n + k n • riskDelta (stdDevRiskContrib V₂) xb₂ (x n)) := by
  intro V₂ xb₂ x_hat₂ x k
  have hV₂ : V₂.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun z hz ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
      intro i j
      fin_cases i <;> fin_cases j <;> rfl
    · have hsum : star z ⬝ᵥ (V₂ *ᵥ z) = z 0 ^ 2 + z 1 ^ 2 + (z 0 + z 1) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two, V₂, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hsum]
      have hne : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
        by_contra h
        push Not at h
        exact hz (by ext i; fin_cases i <;> simp [h.1, h.2])
      rcases hne with h0 | h1
      · linarith [sq_pos_of_ne_zero h0, sq_nonneg (z 1), sq_nonneg (z 0 + z 1)]
      · linarith [sq_pos_of_ne_zero h1, sq_nonneg (z 0), sq_nonneg (z 0 + z 1)]
  have h2 : 0 < (2 : ℕ) := by norm_num
  have hxb_mem : xb₂ ∈ interiorPortfolioSimplex 2 :=
    barycenterPortfolio_mem_interiorPortfolioSimplex h2
  have hxb_eq : xb₂ = x_hat₂ := by
    ext i
    fin_cases i <;> simp [xb₂, x_hat₂]
  have hxb_pos : ∀ i : Fin 2, 0 < xb₂.ofLp i :=
    ((mem_interiorPortfolioSimplex_iff 2 xb₂).mp hxb_mem).1
  have hcard : {y : EuclideanSpace ℝ (Fin 2) | stdDevRiskContrib V₂ y = xb₂}.ncard = 4 := by
    simpa using (oleary_matrix_scaling hV₂ hxb_pos).2.2
  have hΔ_n (n : ℕ) :
      riskDelta (stdDevRiskContrib V₂) xb₂ (x n) =
        WithLp.toLp 2 ![(1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n, -((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n)] := by
    ext i
    fin_cases i <;>
      simp [V₂, x, xb₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      ring
  have hx_succ (n : ℕ) : x (n + 1) = x n + k n • riskDelta (stdDevRiskContrib V₂) xb₂ (x n) := by
    rw [hΔ_n n]
    ext i
    fin_cases i <;> simp [x, k] <;> ring
  have hnorm_half (n : ℕ) :
      ‖riskDelta (stdDevRiskContrib V₂) xb₂ (x (n + 1))‖ =
        (1 / 2 : ℝ) * ‖riskDelta (stdDevRiskContrib V₂) xb₂ (x n)‖ := by
    have hstep_Δ :
        riskDelta (stdDevRiskContrib V₂) xb₂ (x (n + 1)) =
          (1 / 2 : ℝ) • riskDelta (stdDevRiskContrib V₂) xb₂ (x n) := by
      rw [hΔ_n (n + 1), hΔ_n n]
      ext i
      fin_cases i <;> simp <;> ring
    rw [hstep_Δ, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hq (n : ℕ) : stdDevQuartic V₂ xb₂ (1 / 2) (x n) (k n) ≤ 0 := by
    rw [stdDevQuartic_le_zero_iff V₂ xb₂ (by norm_num), ← hx_succ n, hnorm_half n]
  have hstep : ∀ n : ℕ, IsQuarticOrCubicStep V₂ xb₂ (1 / 2) (x n) (k n) := fun n ↦
    (isQuarticOrCubicStep_iff V₂ xb₂ (1 / 2) (x n) (k n)).mpr (Or.inl (hq n))
  have hfin : {n : ℕ | ¬ stdDevQuartic V₂ xb₂ (1 / 2) (x n) (k n) ≤ 0}.Finite := by
    have heq : {n : ℕ | ¬ stdDevQuartic V₂ xb₂ (1 / 2) (x n) (k n) ≤ 0} = ∅ :=
      Set.eq_empty_of_forall_notMem fun n hn ↦ hn (hq n)
    rw [heq]
    exact Set.finite_empty
  have hx_mem (n : ℕ) : x n ∈ portfolioSimplex 2 := by
    have hpow_nn : (0 : ℝ) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := by positivity
    have hpow_le : (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n ≤ 1 / 2 := by
      have h1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    rw [mem_portfolioSimplex_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · change (0 : ℝ) ≤ 1 / 2 + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n; linarith
      · change (0 : ℝ) ≤ 1 / 2 - (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n; linarith
    · simp [x, Fin.sum_univ_two]
      norm_num
  obtain ⟨x_u, _, hrb_u, _, hlim_u, huniq_rb, _⟩ :=
    tendsto_stdDev_iterate_unique_riskBudgetingPortfolio h2 hV₂ hxb_mem hx_succ (by norm_num)
      (by norm_num) hstep hfin (K := 1 / 4) (fun _ ↦ by norm_num [k]) hx_mem
  have hrb₂ : IsRiskBudgetingPortfolio (stdDevRiskContrib V₂) xb₂ x_hat₂ := by
    rw [isRiskBudgetingPortfolio_iff]
    refine ⟨?_, ?_⟩
    · rw [mem_portfolioSimplex_iff]
      refine ⟨fun i ↦ by fin_cases i <;> norm_num [x_hat₂], ?_⟩
      simp [x_hat₂, Fin.sum_univ_two]
      norm_num
    · ext i
      fin_cases i <;>
        simp [V₂, x_hat₂, xb₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
        norm_num
  have hu_eq : x_u = x_hat₂ := (huniq_rb x_hat₂ hrb₂).symm
  rw [hu_eq] at hlim_u
  exact ⟨hV₂, hxb_eq, hxb_mem, hcard,
    (existsUnique_fixedPoint_stdDev_of_posDef h2 hV₂ hxb_mem).1, hrb₂, hlim_u, hx_succ⟩

/-- Concrete $2 \times 2$ diagonal symmetric positive definite witness
$V_{\mathrm{diag}} = \mathrm{diag}(1, 4)$ with equal risk-parity budget
$\mathbf{x}^b = (1/2, 1/2)$: verifies positive definiteness and identifies the unique interior
risk-parity fixed point $\widehat{\mathbf{x}} = (2/3, 1/3) \in \mathring{S}$. -/
theorem nonvacuity_fin2_diagonal_riskParity :
    let Vd : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let xb₂ : EuclideanSpace ℝ (Fin 2) := barycenterPortfolio 2
    let x_hat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 / 3, 1 / 3]
    Vd.PosDef ∧
    x_hat ∈ interiorPortfolioSimplex 2 ∧
    IsRiskBudgetingPortfolio (stdDevRiskContrib Vd) xb₂ x_hat ∧
    (∃! w : EuclideanSpace ℝ (Fin 2),
      w ∈ portfolioSimplex 2 ∧
        Function.IsFixedPt
          (fun y ↦ y - (stdDevRiskContrib Vd y - portfolioVariance Vd y • xb₂)) w) := by
  intro Vd xb₂ x_hat
  have hVd : Vd.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun z hz ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      exact Matrix.isSymm_diagonal _
    · have hsum : star z ⬝ᵥ (Vd *ᵥ z) = z 0 ^ 2 + 4 * z 1 ^ 2 := by
        simp only [dotProduct, Matrix.mulVec_diagonal, star_trivial, Fin.sum_univ_two, Vd,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hsum]
      have hne : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
        by_contra h
        push Not at h
        exact hz (by ext i; fin_cases i <;> simp [h.1, h.2])
      rcases hne with h0 | h1
      · linarith [sq_pos_of_ne_zero h0, sq_nonneg (z 1)]
      · linarith [sq_pos_of_ne_zero h1, sq_nonneg (z 0)]
  have h2 : 0 < (2 : ℕ) := by norm_num
  have hxb : xb₂ ∈ interiorPortfolioSimplex 2 :=
    barycenterPortfolio_mem_interiorPortfolioSimplex h2
  have hx_int : x_hat ∈ interiorPortfolioSimplex 2 := by
    rw [mem_interiorPortfolioSimplex_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [x_hat], ?_⟩
    simp [x_hat, Fin.sum_univ_two]
    norm_num
  have hrb : IsRiskBudgetingPortfolio (stdDevRiskContrib Vd) xb₂ x_hat := by
    rw [isRiskBudgetingPortfolio_iff]
    refine ⟨interiorPortfolioSimplex_subset 2 hx_int, ?_⟩
    ext i
    fin_cases i <;>
      simp [Vd, x_hat, xb₂, Matrix.mulVec_diagonal, Fin.sum_univ_two] <;>
      norm_num
  exact ⟨hVd, hx_int, hrb, (existsUnique_fixedPoint_stdDev_of_posDef h2 hVd hxb).1⟩

end NonVacuity

end Papers.arxiv_2603_15511
