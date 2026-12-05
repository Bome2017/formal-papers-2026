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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Risk Budgeting Portfolios and Fixed-Point Iteration

Formalization of Section 2 ("The general idea for an arbitrary risk measure") of Claudia Fassino
and Pierpaolo Uberti, *Some general results on risk budgeting portfolios* (`arXiv:2603.15511v1`),
excluding Kellogg's fixed-point theorem in Subsection 2.3 (formalized in
`Papers.arxiv_2603_15511.KelloggUniqueness`).

## Main declarations

- `Papers.arxiv_2603_15511.portfolioSimplex`,
  `Papers.arxiv_2603_15511.interiorPortfolioSimplex`,
  `Papers.arxiv_2603_15511.boundaryPortfolioSimplex`,
  `Papers.arxiv_2603_15511.barycenterPortfolio`: the long-only portfolio simplex
  $S \subset \mathbb{R}^N$, its relative interior $\mathring{S}$, its relative boundary
  $S \setminus \mathring{S}$, and the equal-weight / risk-parity benchmark $\frac{1}{N}\mathbf{1}$
  built on `Convexity.StdSimplex` and `TauCeti.stdSimplexBoundary`.
- `Papers.arxiv_2603_15511.IsRiskBudgetingPortfolio`: definition of a risk budgeting portfolio
  $\mathbf{x}^* \in S$ satisfying
  $\mathrm{RC}^\rho(\mathbf{x}^*) = (\mathbf{1}^t \mathrm{RC}^\rho(\mathbf{x}^*)) \mathbf{x}^b$
  (and normalized ratio characterization when $\mathbf{1}^t \mathrm{RC}^\rho(\mathbf{x}^*) \ne 0$).
- `Papers.arxiv_2603_15511.riskDelta`, `Papers.arxiv_2603_15511.fixedPointOpMinus`,
  `Papers.arxiv_2603_15511.fixedPointOpPlus`, `Papers.arxiv_2603_15511.rbIterate`:
  the risk-budgeting residual $\Delta(\mathbf{x})$, the fixed-point operator $G(\mathbf{x})$, the
  step operator, and the iterative sequence $\{\mathbf{x}_n\}$.
- `Papers.arxiv_2603_15511.tendsto_riskDelta_zero_and_cauchySeq`,
  `Papers.arxiv_2603_15511.tendsto_riskDelta_rbIterate_and_cauchySeq`: sharp repaired form of
  Theorem 1, proving $\lim_{n \to \infty} \Delta(\mathbf{x}_n) = \mathbf{0}$ and
  that $\{\mathbf{x}_n\}$ is a Cauchy sequence under
  $\|\Delta(\mathbf{x}_{n+1})\|_2 \le L \|\Delta(\mathbf{x}_n)\|_2$ ($0 \le L < 1$) and bounded
  step multipliers $|k(\mathbf{x}_n)| \le K$.
- `Papers.arxiv_2603_15511.riskDelta_limit_eq_zero`,
  `exists_riskBudgetingPortfolio_of_contraction`: Theorem 2 and its completeness corollary on $S$.
- `Papers.arxiv_2603_15511.rbAlgoStep`, `Papers.arxiv_2603_15511.rbAlgoRun`,
  `Papers.arxiv_2603_15511.rbAlgoRun_mem_portfolioSimplex`,
  `exists_norm_riskDelta_rbAlgoRun_le_tol`: Algorithm 1, its simplex-preservation invariant, and
  finite-step termination within
  tolerance `tol > 0`.

## Source correspondence

Corresponds to `fassino_uberti_manuscript.tex`
(`arXiv:2603.15511v1`):
- Subsection 2.1 (`Notation and basic assumptions`, lines 187–195): `portfolioSimplex`,
  `interiorPortfolioSimplex`, `boundaryPortfolioSimplex`, `barycenterPortfolio`,
  `IsRiskBudgetingPortfolio`, `isRiskBudgetingPortfolio_iff_smul_inv_eq`.
- Subsection 2.2 (`\label{fix_gen}`, Remark at lines 215–217): `riskDelta`, `fixedPointOpMinus`,
  `fixedPointOpPlus`, `rbIterate`, `sum_rbIterate_eq_one`,
  `exists_rbIterate_notMem_portfolioSimplex`, `norm_riskDelta_le_pow_mul`,
  `tendsto_riskDelta_zero_and_cauchySeq`, `tendsto_riskDelta_rbIterate_and_cauchySeq`,
  `riskDelta_limit_eq_zero_of_tendsto`, `riskDelta_limit_eq_zero`,
  `exists_riskBudgetingPortfolio_of_contraction`.
- Subsection 2.3 (`\label{fixed_risk}` and Remark at lines 315–317):
  `isFixedPt_fixedPointOpMinus_of_riskDelta`, `isFixedPt_fixedPointOpMinus_iff`,
  `exists_tendsto_riskDelta_zero_and_ne_zero_of_not_continuousAt`.
- Subsection 2.4 (`\label{algo}`, Remark at lines 357–360): `rbAlgoStep`,
  `rbAlgoRun`, `rbAlgoRun_mem_portfolioSimplex`, `norm_riskDelta_rbAlgoRun_le_tol_or_pow`,
  `exists_norm_riskDelta_rbAlgoRun_le_tol`, `fixedPointOpPlus_eq_add_abs_smul_sign`,
  `exists_strict_decrease_not_tendsto_zero`.

## Formalization Notes

In `arXiv:2603.15511v1`, Theorem 1 (`\label{main}`, line 221; see also Remark at line 262) writes
the contraction inequality with reversed direction as
$\|\Delta(\mathbf{x}_n)\|_2 \ge L \|\Delta(\mathbf{x}_{n+1})\|_2$ ($0 < L < 1$), whereas line 228
of the proof and Eq. `(4)` use
$\|\Delta(\mathbf{x}_{n+1})\|_2 \le L \|\Delta(\mathbf{x}_n)\|_2$. The theorems
`tendsto_riskDelta_zero_and_cauchySeq` and `tendsto_riskDelta_rbIterate_and_cauchySeq` formalize
the sharp repaired statement under
$\|\Delta(\mathbf{x}_{n+1})\|_2 \le L \|\Delta(\mathbf{x}_n)\|_2$;
a compiling counterexample to the literal reversed inequality under all standing assumptions is
proved in `Papers.arxiv_2603_15511.Errata`.
-/

public section

namespace Papers.arxiv_2603_15511

open Filter Topology Convexity

section PortfolioSimplex

variable (N : ℕ)

/-- The long-only portfolio simplex
$S = \{\mathbf{x} \in \mathbb{R}^N : \sum_{i=1}^N x_i = 1,\; x_i \ge 0\}$ in
`EuclideanSpace ℝ (Fin N)`, defined via the canonical weight vectors of
`Convexity.StdSimplex ℝ (Fin N)`. -/
def portfolioSimplex : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | x.ofLp ∈ Set.range fun s : StdSimplex ℝ (Fin N) ↦ ⇑s.weights}

/-- The relative interior $\mathring{S} = \{\mathbf{x} \in S : x_i > 0 \;\forall i\}$ of the
long-only portfolio simplex in `EuclideanSpace ℝ (Fin N)`. -/
def interiorPortfolioSimplex : Set (EuclideanSpace ℝ (Fin N)) :=
  {x ∈ portfolioSimplex N | ∀ i : Fin N, 0 < x.ofLp i}

/-- The relative boundary $S \setminus \mathring{S} = \{\mathbf{x} \in S : \exists i,\; x_i = 0\}$
of the long-only portfolio simplex, defined via `TauCeti.stdSimplexBoundary`. -/
def boundaryPortfolioSimplex : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | x.ofLp ∈ TauCeti.stdSimplexBoundary (Fin N)}

/-- The equal-weight (risk-parity budget) vector $\frac{1}{N}\mathbf{1} \in \mathbb{R}^N$. -/
noncomputable def barycenterPortfolio : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun _ : Fin N ↦ (N : ℝ)⁻¹

theorem portfolioSimplex_def :
    portfolioSimplex N =
      {x : EuclideanSpace ℝ (Fin N) |
        x.ofLp ∈ Set.range fun s : StdSimplex ℝ (Fin N) ↦ ⇑s.weights} := by
  rfl

@[simp, grind =]
theorem mem_portfolioSimplex_iff (x : EuclideanSpace ℝ (Fin N)) :
    x ∈ portfolioSimplex N ↔ (∀ i : Fin N, 0 ≤ x.ofLp i) ∧ ∑ i : Fin N, x.ofLp i = 1 := by
  rw [portfolioSimplex, Set.mem_ofPred_eq, StdSimplex.mem_range_toFun_comp_weights_iff]

theorem interiorPortfolioSimplex_def :
    interiorPortfolioSimplex N =
      {x ∈ portfolioSimplex N | ∀ i : Fin N, 0 < x.ofLp i} := by
  rfl

@[simp, grind =]
theorem mem_interiorPortfolioSimplex_iff (x : EuclideanSpace ℝ (Fin N)) :
    x ∈ interiorPortfolioSimplex N ↔ (∀ i : Fin N, 0 < x.ofLp i) ∧ ∑ i : Fin N, x.ofLp i = 1 := by
  simp only [interiorPortfolioSimplex, Set.mem_ofPred_eq, mem_portfolioSimplex_iff]
  exact ⟨fun ⟨⟨_, hsum⟩, hpos⟩ ↦ ⟨hpos, hsum⟩,
    fun ⟨hpos, hsum⟩ ↦ ⟨⟨fun i ↦ (hpos i).le, hsum⟩, hpos⟩⟩

theorem boundaryPortfolioSimplex_def :
    boundaryPortfolioSimplex N =
      {x : EuclideanSpace ℝ (Fin N) | x.ofLp ∈ TauCeti.stdSimplexBoundary (Fin N)} := by
  rfl

@[simp, grind =]
theorem mem_boundaryPortfolioSimplex_iff (x : EuclideanSpace ℝ (Fin N)) :
    x ∈ boundaryPortfolioSimplex N ↔ x ∈ portfolioSimplex N ∧ ∃ i : Fin N, x.ofLp i = 0 := by
  rw [boundaryPortfolioSimplex, Set.mem_ofPred_eq, TauCeti.mem_stdSimplexBoundary,
    portfolioSimplex, Set.mem_ofPred_eq]
  rfl

theorem barycenterPortfolio_def :
    barycenterPortfolio N = WithLp.toLp 2 fun _ : Fin N ↦ (N : ℝ)⁻¹ := by
  rfl

@[simp, grind =]
theorem barycenterPortfolio_apply (i : Fin N) :
    (barycenterPortfolio N).ofLp i = (N : ℝ)⁻¹ := by
  rfl

/-- Every point of the relative interior $\mathring{S}$ belongs to the simplex $S$. -/
theorem interiorPortfolioSimplex_subset :
    interiorPortfolioSimplex N ⊆ portfolioSimplex N :=
  fun _ hx ↦ hx.1

/-- The relative boundary $S \setminus \mathring{S}$ equals `boundaryPortfolioSimplex N`. -/
theorem boundaryPortfolioSimplex_eq_diff :
    boundaryPortfolioSimplex N = portfolioSimplex N \ interiorPortfolioSimplex N := by
  ext x
  simp only [mem_boundaryPortfolioSimplex_iff, Set.mem_sdiff, mem_interiorPortfolioSimplex_iff,
    mem_portfolioSimplex_iff]
  constructor
  · rintro ⟨⟨hnn, hsum⟩, i, hi⟩
    exact ⟨⟨hnn, hsum⟩, fun ⟨hpos, _⟩ ↦ (hpos i).ne' hi⟩
  · rintro ⟨⟨hnn, hsum⟩, hnot⟩
    refine ⟨⟨hnn, hsum⟩, ?_⟩
    by_contra! hall
    exact hnot ⟨fun i ↦ lt_of_le_of_ne (hnn i) (hall i).symm, hsum⟩

/-- For $N > 0$, the equal-weight vector $\frac{1}{N}\mathbf{1}$ lies in $\mathring{S}$. -/
theorem barycenterPortfolio_mem_interiorPortfolioSimplex {N : ℕ} (hN : 0 < N) :
    barycenterPortfolio N ∈ interiorPortfolioSimplex N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [mem_interiorPortfolioSimplex_iff]
  refine ⟨fun _ ↦ inv_pos.mpr hN_pos, ?_⟩
  simp [Finset.sum_const, mul_inv_cancel₀ hN_pos.ne']

/-- For $N > 0$, the equal-weight vector $\frac{1}{N}\mathbf{1}$ lies in $S$. -/
theorem barycenterPortfolio_mem_portfolioSimplex {N : ℕ} (hN : 0 < N) :
    barycenterPortfolio N ∈ portfolioSimplex N :=
  interiorPortfolioSimplex_subset N (barycenterPortfolio_mem_interiorPortfolioSimplex hN)

/-- The portfolio simplex $S$ is compact in `EuclideanSpace ℝ (Fin N)`. -/
theorem isCompact_portfolioSimplex : IsCompact (portfolioSimplex N) := by
  have hcomp : IsCompact (Set.range fun s : StdSimplex ℝ (Fin N) ↦ ⇑s.weights) :=
    isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin N)).continuous
  have heq : portfolioSimplex N =
      (EuclideanSpace.equiv (Fin N) ℝ).symm ''
        (Set.range fun s : StdSimplex ℝ (Fin N) ↦ ⇑s.weights) := by
    ext x
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨⇑s.weights, ⟨s, rfl⟩, ?_⟩
      ext i
      exact congrFun hs i
    · rintro ⟨y, ⟨s, rfl⟩, rfl⟩
      exact ⟨s, rfl⟩
  rw [heq]
  exact hcomp.image (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous

/-- The portfolio simplex $S$ is closed in `EuclideanSpace ℝ (Fin N)`. -/
theorem isClosed_portfolioSimplex : IsClosed (portfolioSimplex N) :=
  (isCompact_portfolioSimplex N).isClosed

/-- The portfolio simplex $S$ is bounded in `EuclideanSpace ℝ (Fin N)`. -/
theorem isBounded_portfolioSimplex : Bornology.IsBounded (portfolioSimplex N) :=
  (isCompact_portfolioSimplex N).isBounded

/-- The portfolio simplex $S$ is convex. -/
theorem convex_portfolioSimplex : Convex ℝ (portfolioSimplex N) :=
  (StdSimplex.convex_range_toFun_comp_weights ℝ (Fin N)).linear_preimage
    (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).toLinearMap

/-- The relative interior $\mathring{S}$ of the portfolio simplex is convex. -/
theorem convex_interiorPortfolioSimplex : Convex ℝ (interiorPortfolioSimplex N) := by
  intro x hx y hy a b ha hb hab
  rw [mem_interiorPortfolioSimplex_iff] at hx hy ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢
      subst hab
      simpa using hy.1 i
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx.1 i)) (mul_nonneg hb (hy.1 i).le)
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]

/-- Coordinates of any portfolio in $S$ lie in $[0, 1]$. -/
theorem mem_portfolioSimplex_le_one {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ portfolioSimplex N) (i : Fin N) : x.ofLp i ≤ 1 := by
  rw [mem_portfolioSimplex_iff] at hx
  have hle : x.ofLp i ≤ ∑ j : Fin N, x.ofLp j :=
    Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)
  linarith [hx.2]

/-- Strictly positive coordinates in $S$ are strictly bounded above by $1$ when $2 \le N$. -/
theorem mem_interiorPortfolioSimplex_lt_one {N : ℕ} (hN : 2 ≤ N) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ interiorPortfolioSimplex N) (i : Fin N) : x.ofLp i < 1 := by
  have hcard : 1 < Fintype.card (Fin N) := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨j, hji⟩ := Fintype.exists_ne_of_one_lt_card hcard i
  exact StdSimplex.apply_lt_one_of_mem_range_weights hx.1 hji
    (((mem_interiorPortfolioSimplex_iff N x).mp hx).1 j)

end PortfolioSimplex

section GeneralIteration

variable {N : ℕ}

/-- A portfolio $\mathbf{x}^* \in S$ is a risk budgeting portfolio for risk contribution map
$\mathrm{RC}^\rho$ and target risk budget $\mathbf{x}^b \in S$ if
$\mathrm{RC}^\rho(\mathbf{x}^*) = (\mathbf{1}^t \mathrm{RC}^\rho(\mathbf{x}^*)) \mathbf{x}^b$. -/
def IsRiskBudgetingPortfolio
    (RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (xb x : EuclideanSpace ℝ (Fin N)) : Prop :=
  x ∈ portfolioSimplex N ∧ RC x = (∑ i : Fin N, (RC x).ofLp i) • xb

theorem isRiskBudgetingPortfolio_def
    (RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (xb x : EuclideanSpace ℝ (Fin N)) :
    IsRiskBudgetingPortfolio RC xb x =
      (x ∈ portfolioSimplex N ∧ RC x = (∑ i : Fin N, (RC x).ofLp i) • xb) := by
  rfl

@[simp, grind =]
theorem isRiskBudgetingPortfolio_iff
    (RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (xb x : EuclideanSpace ℝ (Fin N)) :
    IsRiskBudgetingPortfolio RC xb x ↔
      x ∈ portfolioSimplex N ∧ RC x = (∑ i : Fin N, (RC x).ofLp i) • xb := by
  rfl

/-- Normalized ratio characterization of a risk budgeting portfolio (Subsection 2.1, line 194):
when $\mathbf{1}^t \mathrm{RC}^\rho(\mathbf{x}) \ne 0$, $\mathbf{x}$ is a risk budgeting portfolio
if and only if $\mathbf{x} \in S$ and
$\mathrm{RC}^\rho(\mathbf{x}) / (\mathbf{1}^t \mathrm{RC}^\rho(\mathbf{x})) = \mathbf{x}^b$. -/
theorem isRiskBudgetingPortfolio_iff_smul_inv_eq
    (RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (xb x : EuclideanSpace ℝ (Fin N))
    (htot : ∑ i : Fin N, (RC x).ofLp i ≠ 0) :
    IsRiskBudgetingPortfolio RC xb x ↔
      x ∈ portfolioSimplex N ∧ (∑ i : Fin N, (RC x).ofLp i)⁻¹ • RC x = xb := by
  rw [isRiskBudgetingPortfolio_iff, inv_smul_eq_iff₀ htot, eq_comm]

/-- The risk-budgeting residual $\Delta(\mathbf{x}) = \mathrm{RC}^\rho(\mathbf{x}) -
(\mathbf{1}^t \mathrm{RC}^\rho(\mathbf{x})) \mathbf{x}^b$ (Eq. (1)). -/
noncomputable def riskDelta
    (RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (xb x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  RC x - (∑ i : Fin N, (RC x).ofLp i) • xb

theorem riskDelta_def
    (RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (xb x : EuclideanSpace ℝ (Fin N)) :
    riskDelta RC xb x = RC x - (∑ i : Fin N, (RC x).ofLp i) • xb := by
  rfl

@[simp, grind =]
theorem riskDelta_apply
    (RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (xb x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    (riskDelta RC xb x).ofLp i = (RC x).ofLp i - (∑ j : Fin N, (RC x).ofLp j) * xb.ofLp i := by
  rfl

/-- Continuity of the risk contribution map $\mathrm{RC}^\rho$ implies continuity of
$\Delta(\mathbf{x})$ (Subsection 2.2, line 214). -/
theorem continuous_riskDelta
    {RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hRC : Continuous RC) (xb : EuclideanSpace ℝ (Fin N)) :
    Continuous (riskDelta RC xb) := by
  let L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := ∑ i : Fin N, EuclideanSpace.proj i
  have heq : (fun x : EuclideanSpace ℝ (Fin N) ↦ ∑ i : Fin N, (RC x).ofLp i) = L ∘ RC := by
    funext x
    simp [L, sum_apply]
  have hsum : Continuous fun x : EuclideanSpace ℝ (Fin N) ↦ ∑ i : Fin N, (RC x).ofLp i := by
    rw [heq]
    exact L.continuous.comp hRC
  exact hRC.sub (hsum.smul continuous_const)

/-- Pointwise continuity of $\mathrm{RC}^\rho$ at $\widetilde{\mathbf{x}}$ implies continuity of
$\Delta$ at $\widetilde{\mathbf{x}}$. -/
theorem continuousAt_riskDelta
    {RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x_tilde : EuclideanSpace ℝ (Fin N)} (hRC : ContinuousAt RC x_tilde)
    (xb : EuclideanSpace ℝ (Fin N)) :
    ContinuousAt (riskDelta RC xb) x_tilde := by
  let L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := ∑ i : Fin N, EuclideanSpace.proj i
  have heq : (fun x : EuclideanSpace ℝ (Fin N) ↦ ∑ i : Fin N, (RC x).ofLp i) = L ∘ RC := by
    funext x
    simp [L, sum_apply]
  have hsum : ContinuousAt (fun x : EuclideanSpace ℝ (Fin N) ↦ ∑ i : Fin N, (RC x).ofLp i)
      x_tilde := by
    rw [heq]
    exact L.continuous.continuousAt.comp hRC
  exact hRC.sub (hsum.smul continuousAt_const)

/-- Continuity of $\mathrm{RC}^\rho$ on a set $A$ implies continuity of $\Delta$ on $A$. -/
theorem continuousOn_riskDelta
    {RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {A : Set (EuclideanSpace ℝ (Fin N))} (hRC : ContinuousOn RC A)
    (xb : EuclideanSpace ℝ (Fin N)) :
    ContinuousOn (riskDelta RC xb) A := by
  let L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := ∑ i : Fin N, EuclideanSpace.proj i
  have heq : (fun y : EuclideanSpace ℝ (Fin N) ↦ ∑ i : Fin N, (RC y).ofLp i) = L ∘ RC := by
    funext y
    simp [L, sum_apply]
  have hsum : ContinuousOn (fun y : EuclideanSpace ℝ (Fin N) ↦ ∑ i : Fin N, (RC y).ofLp i) A := by
    rw [heq]
    exact L.continuous.comp_continuousOn hRC
  exact hRC.sub (hsum.smul continuousOn_const)

/-- For any target risk budget $\mathbf{x}^b$ with unit coordinate sum, the components of
$\Delta(\mathbf{x})$ sum to $0$. -/
theorem sum_riskDelta_eq_zero
    (RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {xb : EuclideanSpace ℝ (Fin N)} (hxb : ∑ i : Fin N, xb.ofLp i = 1)
    (x : EuclideanSpace ℝ (Fin N)) :
    ∑ i : Fin N, (riskDelta RC xb x).ofLp i = 0 := by
  simp only [riskDelta_apply, Finset.sum_sub_distrib, ← Finset.mul_sum, hxb, mul_one, sub_self]

/-- Characterization of risk budgeting portfolios as zeros of $\Delta(\mathbf{x})$ in $S$. -/
theorem isRiskBudgetingPortfolio_iff_riskDelta_eq_zero
    (RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (xb x : EuclideanSpace ℝ (Fin N)) :
    IsRiskBudgetingPortfolio RC xb x ↔ x ∈ portfolioSimplex N ∧ riskDelta RC xb x = 0 := by
  simp only [isRiskBudgetingPortfolio_iff, riskDelta_def, sub_eq_zero]

/-- If the total risk contribution $\mathbf{1}^t \mathrm{RC}^\rho(\mathbf{x}^*)$ is strictly
positive and $\mathbf{x}^b \in \mathring{S}$, any zero $\mathbf{x}^*$ of $\Delta$ has strictly
positive risk contributions. -/
theorem rc_pos_of_riskDelta_eq_zero
    {RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {xb x : EuclideanSpace ℝ (Fin N)} (hxb : xb ∈ interiorPortfolioSimplex N)
    (hΔ : riskDelta RC xb x = 0) (htot : 0 < ∑ i : Fin N, (RC x).ofLp i) (i : Fin N) :
    0 < (RC x).ofLp i := by
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v.ofLp i) hΔ
  simp only [riskDelta_apply, WithLp.ofLp_zero, Pi.zero_apply, sub_eq_zero] at hi
  rw [hi]
  exact mul_pos htot (((mem_interiorPortfolioSimplex_iff N xb).mp hxb).1 i)

/-- The fixed-point operator $G(\mathbf{x}) = \mathbf{x} - k(\mathbf{x})\Delta(\mathbf{x})$
from Eq. (2). -/
noncomputable def fixedPointOpMinus
    (RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (xb : EuclideanSpace ℝ (Fin N)) (k : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  x - k x • riskDelta RC xb x

theorem fixedPointOpMinus_def
    (RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (xb : EuclideanSpace ℝ (Fin N)) (k : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    fixedPointOpMinus RC xb k x = x - k x • riskDelta RC xb x := by
  rfl

@[simp, grind =]
theorem fixedPointOpMinus_apply
    (RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (xb : EuclideanSpace ℝ (Fin N)) (k : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    (fixedPointOpMinus RC xb k x).ofLp i = x.ofLp i - k x * (riskDelta RC xb x).ofLp i := by
  rfl

/-- The iterative step operator $\mathbf{x} \mapsto \mathbf{x} + k(\mathbf{x})\Delta(\mathbf{x})$
from Eq. (3). -/
noncomputable def fixedPointOpPlus
    (RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (xb : EuclideanSpace ℝ (Fin N)) (k : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  x + k x • riskDelta RC xb x

theorem fixedPointOpPlus_def
    (RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (xb : EuclideanSpace ℝ (Fin N)) (k : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    fixedPointOpPlus RC xb k x = x + k x • riskDelta RC xb x := by
  rfl

@[simp, grind =]
theorem fixedPointOpPlus_apply
    (RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (xb : EuclideanSpace ℝ (Fin N)) (k : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    (fixedPointOpPlus RC xb k x).ofLp i = x.ofLp i + k x * (riskDelta RC xb x).ofLp i := by
  rfl

/-- Equation (5): any zero of $\Delta(\mathbf{x})$ (in particular any risk
budgeting portfolio $\mathbf{x}^*$) is a fixed point of
$G(\mathbf{x}) = \mathbf{x} - k(\mathbf{x})\Delta(\mathbf{x})$. -/
theorem isFixedPt_fixedPointOpMinus_of_riskDelta
    (RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (xb : EuclideanSpace ℝ (Fin N)) (k : EuclideanSpace ℝ (Fin N) → ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hΔ : riskDelta RC xb x = 0) :
    Function.IsFixedPt (fixedPointOpMinus RC xb k) x := by
  simp [Function.IsFixedPt, fixedPointOpMinus, hΔ]

/-- Whenever $k(\mathbf{x}) \ne 0$, $\mathbf{x}$ is a fixed point of $G$ if and only if
$\Delta(\mathbf{x}) = \mathbf{0}$. -/
theorem isFixedPt_fixedPointOpMinus_iff
    (RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (xb : EuclideanSpace ℝ (Fin N)) {k : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hk : k x ≠ 0) :
    Function.IsFixedPt (fixedPointOpMinus RC xb k) x ↔ riskDelta RC xb x = 0 := by
  simp only [Function.IsFixedPt, fixedPointOpMinus, sub_eq_self, smul_eq_zero, hk, false_or]

/-- The iterative sequence $\mathbf{x}_{n+1} = \mathbf{x}_n + k(\mathbf{x}_n)\Delta(\mathbf{x}_n)$
starting from $\mathbf{x}_0$. -/
noncomputable def rbIterate
    (RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (xb : EuclideanSpace ℝ (Fin N)) (k : EuclideanSpace ℝ (Fin N) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) : ℕ → EuclideanSpace ℝ (Fin N)
  | 0 => x₀
  | n + 1 => fixedPointOpPlus RC xb k (rbIterate RC xb k x₀ n)

@[simp]
theorem rbIterate_zero
    (RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (xb : EuclideanSpace ℝ (Fin N)) (k : EuclideanSpace ℝ (Fin N) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) :
    rbIterate RC xb k x₀ 0 = x₀ := by
  rfl

@[simp]
theorem rbIterate_succ
    (RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (xb : EuclideanSpace ℝ (Fin N)) (k : EuclideanSpace ℝ (Fin N) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (n : ℕ) :
    rbIterate RC xb k x₀ (n + 1) =
      rbIterate RC xb k x₀ n + k (rbIterate RC xb k x₀ n) •
        riskDelta RC xb (rbIterate RC xb k x₀ n) := by
  rfl

/-- Remark 1 (part 1, lines 215–217): if $\mathbf{1}^t \mathbf{x}_0 = 1$ and
$\mathbf{1}^t \mathbf{x}^b = 1$, every iterate $\mathbf{x}_n$ satisfies
$\mathbf{1}^t \mathbf{x}_n = 1$ regardless of $k(\mathbf{x}_n)$. -/
theorem sum_rbIterate_eq_one
    (RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {xb x₀ : EuclideanSpace ℝ (Fin N)}
    (hxb : ∑ i : Fin N, xb.ofLp i = 1) (hx₀ : ∑ i : Fin N, x₀.ofLp i = 1)
    (k : EuclideanSpace ℝ (Fin N) → ℝ) (n : ℕ) :
    ∑ i : Fin N, (rbIterate RC xb k x₀ n).ofLp i = 1 := by
  induction n with
  | zero => exact hx₀
  | succ n ih =>
    simp only [rbIterate_succ, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ih,
      sum_riskDelta_eq_zero RC hxb, mul_zero, add_zero]

/-- Remark 1 (part 2, lines 215–217): $\mathbf{x}_0 \in S$ and $\mathbf{x}^b \in \mathring{S}$ do
not guarantee $\mathbf{x}_1 \in S$ without a bound on $|k(\mathbf{x}_0)|$, because an entry of
$\mathbf{x}_1$ can become negative even though $\mathbf{1}^t \mathbf{x}_1 = 1$. -/
theorem exists_rbIterate_notMem_portfolioSimplex :
    ∃ (xb x₀ : EuclideanSpace ℝ (Fin 2)) (k : EuclideanSpace ℝ (Fin 2) → ℝ),
      xb ∈ interiorPortfolioSimplex 2 ∧ x₀ ∈ portfolioSimplex 2 ∧
      ∑ i : Fin 2, (rbIterate id xb k x₀ 1).ofLp i = 1 ∧
      rbIterate id xb k x₀ 1 ∉ portfolioSimplex 2 := by
  let xb : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 1 / 4]
  let k : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ -4
  have hxb : xb ∈ interiorPortfolioSimplex 2 := by
    rw [mem_interiorPortfolioSimplex_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [xb], ?_⟩
    simp [xb, Fin.sum_univ_two]
    norm_num
  have hx₀ : x₀ ∈ portfolioSimplex 2 := by
    rw [mem_portfolioSimplex_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [x₀], ?_⟩
    simp [x₀, Fin.sum_univ_two]
    norm_num
  refine ⟨xb, x₀, k, hxb, hx₀,
    sum_rbIterate_eq_one id ((mem_interiorPortfolioSimplex_iff 2 xb).mp hxb).2
      ((mem_portfolioSimplex_iff 2 x₀).mp hx₀).2 k 1, ?_⟩
  rw [mem_portfolioSimplex_iff]
  rintro ⟨hnn, _⟩
  have h0 := hnn 0
  simp [rbIterate_succ, riskDelta_apply, xb, x₀, k, Fin.sum_univ_two] at h0
  linarith

/-- Equation (4): inductive geometric decay
$\|\Delta(\mathbf{x}_n)\|_2 \le L^n \|\Delta(\mathbf{x}_0)\|_2$. -/
theorem norm_riskDelta_le_pow_mul
    {RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {xb : EuclideanSpace ℝ (Fin N)} {x : ℕ → EuclideanSpace ℝ (Fin N)}
    {L : ℝ} (hL₀ : 0 ≤ L)
    (hstep : ∀ n : ℕ, ‖riskDelta RC xb (x (n + 1))‖ ≤ L * ‖riskDelta RC xb (x n)‖)
    (n : ℕ) :
    ‖riskDelta RC xb (x n)‖ ≤ L ^ n * ‖riskDelta RC xb (x 0)‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc ‖riskDelta RC xb (x (n + 1))‖
      _ ≤ L * ‖riskDelta RC xb (x n)‖ := hstep n
      _ ≤ L * (L ^ n * ‖riskDelta RC xb (x 0)‖) := mul_le_mul_of_nonneg_left ih hL₀
      _ = L ^ (n + 1) * ‖riskDelta RC xb (x 0)‖ := by ring

/-- **Theorem 1 (`\label{main}`, general sequence form)**: if $0 \le L < 1$,
$\|\Delta(\mathbf{x}_{n+1})\|_2 \le L \|\Delta(\mathbf{x}_n)\|_2$ for all $n$, and the step
multipliers satisfy $|k_n| \le K$ for all $n$, then
$\lim_{n \to \infty} \Delta(\mathbf{x}_n) = \mathbf{0}$ and $\{\mathbf{x}_n\}$ is a Cauchy sequence
in $\mathbb{R}^N$. -/
theorem tendsto_riskDelta_zero_and_cauchySeq
    {RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {xb : EuclideanSpace ℝ (Fin N)} {x : ℕ → EuclideanSpace ℝ (Fin N)}
    {k : ℕ → ℝ} (hx_succ : ∀ n : ℕ, x (n + 1) = x n + k n • riskDelta RC xb (x n))
    {L K : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hK₀ : 0 ≤ K)
    (hstep : ∀ n : ℕ, ‖riskDelta RC xb (x (n + 1))‖ ≤ L * ‖riskDelta RC xb (x n)‖)
    (hk_bdd : ∀ n : ℕ, |k n| ≤ K) :
    Tendsto (fun n ↦ riskDelta RC xb (x n)) atTop (𝓝 0) ∧ CauchySeq x := by
  have hlim_norm : Tendsto (fun n ↦ ‖riskDelta RC xb (x n)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (norm_riskDelta_le_pow_mul hL₀ hstep) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hL₀ hL₁).mul_const ‖riskDelta RC xb (x 0)‖
  have hlim : Tendsto (fun n ↦ riskDelta RC xb (x n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hlim_norm
  refine ⟨hlim, ?_⟩
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have h1L : 0 < 1 - L := sub_pos.mpr hL₁
  let C : ℝ := K / (1 - L)
  have hC₀ : 0 ≤ C := div_nonneg hK₀ h1L.le
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim_norm (ε / (C + 1)) (by positivity)
  have h_geom (m d : ℕ) :
      dist (x m) (x (m + d)) ≤ (K * (1 - L ^ d) / (1 - L)) * ‖riskDelta RC xb (x m)‖ := by
    induction d with
    | zero => simp
    | succ d ih =>
      have htri : dist (x m) (x (m + (d + 1))) ≤
          dist (x m) (x (m + d)) + dist (x (m + d)) (x (m + (d + 1))) :=
        dist_triangle _ _ _
      have hstep_d : dist (x (m + d)) (x (m + (d + 1))) ≤
          K * (L ^ d * ‖riskDelta RC xb (x m)‖) := by
        rw [← Nat.add_assoc, hx_succ (m + d), dist_eq_norm, sub_add_cancel_left, norm_neg,
          norm_smul, Real.norm_eq_abs]
        have hdec : ‖riskDelta RC xb (x (m + d))‖ ≤ L ^ d * ‖riskDelta RC xb (x m)‖ := by
          have := norm_riskDelta_le_pow_mul (x := fun j ↦ x (m + j)) hL₀
            (fun j ↦ by simpa [Nat.add_assoc] using hstep (m + j)) d
          simpa using this
        exact mul_le_mul (hk_bdd (m + d)) hdec (norm_nonneg _) hK₀
      have hid : K * (1 - L ^ d) / (1 - L) + K * L ^ d = K * (1 - L ^ (d + 1)) / (1 - L) := by
        have hne : 1 - L ≠ 0 := h1L.ne'
        field_simp [hne]
        ring
      calc dist (x m) (x (m + (d + 1)))
        _ ≤ dist (x m) (x (m + d)) + dist (x (m + d)) (x (m + (d + 1))) := htri
        _ ≤ (K * (1 - L ^ d) / (1 - L)) * ‖riskDelta RC xb (x m)‖ +
              K * (L ^ d * ‖riskDelta RC xb (x m)‖) := add_le_add ih hstep_d
        _ = (K * (1 - L ^ d) / (1 - L) + K * L ^ d) * ‖riskDelta RC xb (x m)‖ := by ring
        _ = (K * (1 - L ^ (d + 1)) / (1 - L)) * ‖riskDelta RC xb (x m)‖ := by rw [hid]
  have h_dist_le (m d : ℕ) : dist (x m) (x (m + d)) ≤ C * ‖riskDelta RC xb (x m)‖ := by
    refine (h_geom m d).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    dsimp only [C]
    have hnum : K * (1 - L ^ d) ≤ K := by
      have hKL : 0 ≤ K * L ^ d := mul_nonneg hK₀ (pow_nonneg hL₀ d)
      linarith
    exact div_le_div_of_nonneg_right hnum h1L.le
  have h_small (m : ℕ) (hm : N₀ ≤ m) (d : ℕ) : dist (x m) (x (m + d)) < ε := by
    have hm_lt : ‖riskDelta RC xb (x m)‖ < ε / (C + 1) := by
      simpa [Real.dist_eq, norm_nonneg] using hN₀ m hm
    calc dist (x m) (x (m + d))
      _ ≤ C * ‖riskDelta RC xb (x m)‖ := h_dist_le m d
      _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hm_lt.le hC₀
      _ < (C + 1) * (ε / (C + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one C) (div_pos hε (by positivity))
      _ = ε := mul_div_cancel₀ ε (by positivity)
  refine ⟨N₀, fun p hp q hq ↦ ?_⟩
  rcases le_total p q with hpq | hqp
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
    exact h_small p hp d
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hqp
    rw [dist_comm]
    exact h_small q hq d

/-- **Theorem 1 (`\label{main}`, specialization to `rbIterate`)**: for the iteration
$\mathbf{x}_{n+1} = \mathbf{x}_n + k(\mathbf{x}_n)\Delta(\mathbf{x}_n)$, if $0 < L < 1$,
$\|\Delta(\mathbf{x}_{n+1})\|_2 \le L \|\Delta(\mathbf{x}_n)\|_2$ for all $n$, and
$|k(\mathbf{x}_n)| < K$ for all $n$, then $\lim_{n \to \infty} \Delta(\mathbf{x}_n) = \mathbf{0}$
and $\{\mathbf{x}_n\}$ is a Cauchy sequence. -/
theorem tendsto_riskDelta_rbIterate_and_cauchySeq
    {RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {xb x₀ : EuclideanSpace ℝ (Fin N)} {k : EuclideanSpace ℝ (Fin N) → ℝ}
    {L K : ℝ} (hL₀ : 0 < L) (hL₁ : L < 1)
    (hstep : ∀ n : ℕ, ‖riskDelta RC xb (rbIterate RC xb k x₀ (n + 1))‖ ≤
      L * ‖riskDelta RC xb (rbIterate RC xb k x₀ n)‖)
    (hk_bdd : ∀ n : ℕ, |k (rbIterate RC xb k x₀ n)| < K) :
    Tendsto (fun n ↦ riskDelta RC xb (rbIterate RC xb k x₀ n)) atTop (𝓝 0) ∧
      CauchySeq (rbIterate RC xb k x₀) :=
  tendsto_riskDelta_zero_and_cauchySeq (fun n ↦ rbIterate_succ RC xb k x₀ n) hL₀.le hL₁
    ((abs_nonneg _).trans (hk_bdd 0).le) hstep (fun n ↦ (hk_bdd n).le)

/-- **Remark 3 (local continuity at the limit, lines 315–317)**: if
$\lim_{n \to \infty} \Delta(\mathbf{x}_n) = \mathbf{0}$,
$\lim_{n \to \infty} \mathbf{x}_n = \widetilde{\mathbf{x}}$, and $\Delta$ is continuous at
$\widetilde{\mathbf{x}}$, then $\Delta(\widetilde{\mathbf{x}}) = \mathbf{0}$, i.e.
$\mathrm{RC}^\rho(\widetilde{\mathbf{x}}) = (\mathbf{1}^t \mathrm{RC}^\rho(\widetilde{\mathbf{x}}))
\mathbf{x}^b$. -/
theorem riskDelta_limit_eq_zero_of_tendsto
    {RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {xb x_tilde : EuclideanSpace ℝ (Fin N)} {x : ℕ → EuclideanSpace ℝ (Fin N)}
    (hlim_Δ : Tendsto (fun n ↦ riskDelta RC xb (x n)) atTop (𝓝 0))
    (hlim_x : Tendsto x atTop (𝓝 x_tilde))
    (hcont : ContinuousAt (riskDelta RC xb) x_tilde) :
    riskDelta RC xb x_tilde = 0 ∧
      RC x_tilde = (∑ i : Fin N, (RC x_tilde).ofLp i) • xb := by
  have hcomp : Tendsto (fun n ↦ riskDelta RC xb (x n)) atTop (𝓝 (riskDelta RC xb x_tilde)) :=
    hcont.tendsto.comp hlim_x
  have hΔ0 : riskDelta RC xb x_tilde = 0 := tendsto_nhds_unique hcomp hlim_Δ
  exact ⟨hΔ0, sub_eq_zero.mp hΔ0⟩

/-- **Theorem 2**: under the contraction decay assumption
$\|\Delta(\mathbf{x}_{n+1})\|_2 \le L \|\Delta(\mathbf{x}_n)\|_2$ ($0 \le L < 1$) and continuity of
$\mathrm{RC}^\rho$ at $\widetilde{\mathbf{x}}$, if
$\lim_{n \to \infty} \mathbf{x}_n = \widetilde{\mathbf{x}}$ in $\mathbb{R}^N$, then
$\Delta(\widetilde{\mathbf{x}}) = \mathbf{0}$, i.e.
$\mathrm{RC}^\rho(\widetilde{\mathbf{x}}) = (\mathbf{1}^t \mathrm{RC}^\rho(\widetilde{\mathbf{x}}))
\mathbf{x}^b$. -/
theorem riskDelta_limit_eq_zero
    {RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {xb x_tilde : EuclideanSpace ℝ (Fin N)} {x : ℕ → EuclideanSpace ℝ (Fin N)}
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hstep : ∀ n : ℕ, ‖riskDelta RC xb (x (n + 1))‖ ≤ L * ‖riskDelta RC xb (x n)‖)
    (hRC : ContinuousAt RC x_tilde)
    (hlim_x : Tendsto x atTop (𝓝 x_tilde)) :
    riskDelta RC xb x_tilde = 0 ∧
      RC x_tilde = (∑ i : Fin N, (RC x_tilde).ofLp i) • xb := by
  have hlim_norm : Tendsto (fun n ↦ ‖riskDelta RC xb (x n)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (norm_riskDelta_le_pow_mul hL₀ hstep) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hL₀ hL₁).mul_const ‖riskDelta RC xb (x 0)‖
  exact riskDelta_limit_eq_zero_of_tendsto
    (tendsto_zero_iff_norm_tendsto_zero.mpr hlim_norm) hlim_x (continuousAt_riskDelta hRC xb)

/-- Completeness consequence of Theorems 1 and 2 (lines 266 and 281): since
`EuclideanSpace ℝ (Fin N)` is complete, every sequence satisfying Theorem 1 converges to a limit
$\widetilde{\mathbf{x}}$ with $\Delta(\widetilde{\mathbf{x}}) = \mathbf{0}$; if all iterates belong
to the closed simplex $S$, then $\widetilde{\mathbf{x}} \in S$ is a risk budgeting portfolio. -/
theorem exists_riskBudgetingPortfolio_of_contraction
    {RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {xb : EuclideanSpace ℝ (Fin N)} {x : ℕ → EuclideanSpace ℝ (Fin N)}
    {k : ℕ → ℝ} (hx_succ : ∀ n : ℕ, x (n + 1) = x n + k n • riskDelta RC xb (x n))
    {L K : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hK₀ : 0 ≤ K)
    (hstep : ∀ n : ℕ, ‖riskDelta RC xb (x (n + 1))‖ ≤ L * ‖riskDelta RC xb (x n)‖)
    (hk_bdd : ∀ n : ℕ, |k n| ≤ K)
    (hRC : Continuous RC)
    (hx_mem : ∀ n : ℕ, x n ∈ portfolioSimplex N) :
    ∃ x_tilde : EuclideanSpace ℝ (Fin N),
      Tendsto x atTop (𝓝 x_tilde) ∧ IsRiskBudgetingPortfolio RC xb x_tilde := by
  obtain ⟨_, hcauchy⟩ :=
    tendsto_riskDelta_zero_and_cauchySeq hx_succ hL₀ hL₁ hK₀ hstep hk_bdd
  obtain ⟨x_tilde, hlim_x⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hx_tilde_mem : x_tilde ∈ portfolioSimplex N :=
    (isClosed_portfolioSimplex N).mem_of_tendsto hlim_x (Eventually.of_forall hx_mem)
  obtain ⟨hΔ0, _⟩ := riskDelta_limit_eq_zero hL₀ hL₁ hstep hRC.continuousAt hlim_x
  exact ⟨x_tilde, hlim_x, (isRiskBudgetingPortfolio_iff_riskDelta_eq_zero RC xb x_tilde).mpr
    ⟨hx_tilde_mem, hΔ0⟩⟩

/-- **Remark 3 sharpness (lines 315–317)**: if $\Delta$ is discontinuous at $\mathbf{x}^*$,
$\mathbf{x}_n \to \mathbf{x}^*$ and $\Delta(\mathbf{x}_n) \to \mathbf{0}$ do not imply
$\Delta(\mathbf{x}^*) = \mathbf{0}$. -/
theorem exists_tendsto_riskDelta_zero_and_ne_zero_of_not_continuousAt :
    ∃ (RC : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xb x_star : EuclideanSpace ℝ (Fin 2)) (x : ℕ → EuclideanSpace ℝ (Fin 2)),
      xb ∈ interiorPortfolioSimplex 2 ∧ x_star ∈ interiorPortfolioSimplex 2 ∧
      (∀ n : ℕ, x n ∈ interiorPortfolioSimplex 2) ∧
      Tendsto x atTop (𝓝 x_star) ∧
      Tendsto (fun n ↦ riskDelta RC xb (x n)) atTop (𝓝 0) ∧
      riskDelta RC xb x_star ≠ 0 := by
  classical
  let xb : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  let x_star : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  let RC : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun y ↦ if y = x_star then WithLp.toLp 2 ![1, 0] else xb
  let x : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun n ↦ WithLp.toLp 2 ![1 / 2 + 1 / ((n : ℝ) + 4), 1 / 2 - 1 / ((n : ℝ) + 4)]
  have hxb : xb ∈ interiorPortfolioSimplex 2 := by
    rw [mem_interiorPortfolioSimplex_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [xb], ?_⟩
    simp [xb, Fin.sum_univ_two]
    norm_num
  have hx_mem (n : ℕ) : x n ∈ interiorPortfolioSimplex 2 := by
    have hn : (0 : ℝ) < (n : ℝ) + 4 := by positivity
    have hlt : 1 / ((n : ℝ) + 4) < 1 / 2 := by
      rw [one_div_lt_one_div hn (by norm_num)]
      linarith
    have hpos0 : 0 < 1 / 2 + 1 / ((n : ℝ) + 4) := by positivity
    have hpos1 : 0 < 1 / 2 - 1 / ((n : ℝ) + 4) := sub_pos.mpr hlt
    rw [mem_interiorPortfolioSimplex_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact hpos0
      · exact hpos1
    · simp [x, Fin.sum_univ_two]
      norm_num
  have hx_ne (n : ℕ) : x n ≠ x_star := by
    intro hEq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hEq
    simp only [x, x_star, Matrix.cons_val_zero, add_eq_left, one_div, inv_eq_zero] at h0
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hΔ_n (n : ℕ) : riskDelta RC xb (x n) = 0 := by
    ext i
    fin_cases i <;> (simp [riskDelta_apply, RC, hx_ne n, xb, Fin.sum_univ_two]; norm_num)
  have hlim_inv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 4)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h := h1.comp (tendsto_add_atTop_nat 3)
    refine h.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    push_cast
    ring
  have hlim_x : Tendsto x atTop (𝓝 x_star) := by
    have hpi : Tendsto
        (fun n : ℕ ↦ ![(1 / 2 : ℝ) + 1 / ((n : ℝ) + 4), (1 / 2 : ℝ) - 1 / ((n : ℝ) + 4)])
        atTop (𝓝 ![(1 / 2 : ℝ), (1 / 2 : ℝ)]) := by
      rw [tendsto_pi_nhds]
      intro i
      fin_cases i
      · simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hlim_inv
      · simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hlim_inv
    exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.tendsto _).comp hpi
  refine ⟨RC, xb, x_star, x, hxb, hxb, hx_mem, hlim_x, ?_, ?_⟩
  · simp [hΔ_n]
  · intro h0
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    simp [riskDelta_apply, RC, xb, x_star, Fin.sum_univ_two] at hc
    norm_num at hc

end GeneralIteration

section AlgorithmOne

variable {N : ℕ}

/-- One iteration step of Algorithm 1 (`\label{algo_gen}`, lines 330–339): if
$\|\Delta(\mathbf{x})\|_2 \le \mathrm{tol}$, stop at $\mathbf{x}$; otherwise accept
$\mathbf{x} + k(\mathbf{x})\Delta(\mathbf{x})$ when it lies in $S$, and otherwise apply the damped
step $\mathbf{x} + (\gamma(\mathbf{x}) k(\mathbf{x})) \Delta(\mathbf{x})$. -/
noncomputable def rbAlgoStep
    (RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (xb : EuclideanSpace ℝ (Fin N)) (tol : ℝ)
    (k gamma : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) := by
  classical
  exact if ‖riskDelta RC xb x‖ ≤ tol then x
    else if x + k x • riskDelta RC xb x ∈ portfolioSimplex N then
      x + k x • riskDelta RC xb x
    else
      x + (gamma x * k x) • riskDelta RC xb x

/-- Execution of Algorithm 1 for `n` steps from `x₀`. -/
noncomputable def rbAlgoRun
    (RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (xb : EuclideanSpace ℝ (Fin N)) (tol : ℝ)
    (k gamma : EuclideanSpace ℝ (Fin N) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) : ℕ → EuclideanSpace ℝ (Fin N)
  | 0 => x₀
  | n + 1 => rbAlgoStep RC xb tol k gamma (rbAlgoRun RC xb tol k gamma x₀ n)

@[simp]
theorem rbAlgoRun_zero
    (RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (xb : EuclideanSpace ℝ (Fin N)) (tol : ℝ)
    (k gamma : EuclideanSpace ℝ (Fin N) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) :
    rbAlgoRun RC xb tol k gamma x₀ 0 = x₀ := by
  rfl

@[simp]
theorem rbAlgoRun_succ
    (RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (xb : EuclideanSpace ℝ (Fin N)) (tol : ℝ)
    (k gamma : EuclideanSpace ℝ (Fin N) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (n : ℕ) :
    rbAlgoRun RC xb tol k gamma x₀ (n + 1) =
      rbAlgoStep RC xb tol k gamma (rbAlgoRun RC xb tol k gamma x₀ n) := by
  rfl

/-- Simplex invariance of Algorithm 1: if `x₀ ∈ S` and the damped fallback
branch lands in `S` whenever the undamped step leaves `S`, every iterate of `rbAlgoRun` stays in
`S`. -/
theorem rbAlgoRun_mem_portfolioSimplex
    (RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (xb : EuclideanSpace ℝ (Fin N)) (tol : ℝ)
    (k gamma : EuclideanSpace ℝ (Fin N) → ℝ)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ portfolioSimplex N)
    (hdamp_mem : ∀ x ∈ portfolioSimplex N, tol < ‖riskDelta RC xb x‖ →
      x + k x • riskDelta RC xb x ∉ portfolioSimplex N →
      x + (gamma x * k x) • riskDelta RC xb x ∈ portfolioSimplex N)
    (n : ℕ) :
    rbAlgoRun RC xb tol k gamma x₀ n ∈ portfolioSimplex N := by
  induction n with
  | zero => exact hx₀
  | succ n ih =>
    classical
    dsimp only [rbAlgoRun, rbAlgoStep]
    split_ifs with htol hundamp
    · exact ih
    · exact hundamp
    · exact hdamp_mem _ ih (not_le.mp htol) hundamp

/-- Residual bound for Algorithm 1: if every active step reduces
$\|\Delta(\mathbf{x})\|_2$ by factor $L \ge 0$, then at step $n$ either
$\|\Delta(\mathbf{x}_n)\|_2 \le \mathrm{tol}$ or
$\|\Delta(\mathbf{x}_n)\|_2 \le L^n \|\Delta(\mathbf{x}_0)\|_2$. -/
theorem norm_riskDelta_rbAlgoRun_le_tol_or_pow
    (RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (xb : EuclideanSpace ℝ (Fin N)) (tol : ℝ)
    (k gamma : EuclideanSpace ℝ (Fin N) → ℝ)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ portfolioSimplex N)
    {L : ℝ} (hL₀ : 0 ≤ L)
    (hk_step : ∀ x ∈ portfolioSimplex N, tol < ‖riskDelta RC xb x‖ →
      x + k x • riskDelta RC xb x ∈ portfolioSimplex N →
      ‖riskDelta RC xb (x + k x • riskDelta RC xb x)‖ ≤ L * ‖riskDelta RC xb x‖)
    (hdamp_mem : ∀ x ∈ portfolioSimplex N, tol < ‖riskDelta RC xb x‖ →
      x + k x • riskDelta RC xb x ∉ portfolioSimplex N →
      x + (gamma x * k x) • riskDelta RC xb x ∈ portfolioSimplex N)
    (hdamp_step : ∀ x ∈ portfolioSimplex N, tol < ‖riskDelta RC xb x‖ →
      x + k x • riskDelta RC xb x ∉ portfolioSimplex N →
      ‖riskDelta RC xb (x + (gamma x * k x) • riskDelta RC xb x)‖ ≤ L * ‖riskDelta RC xb x‖)
    (n : ℕ) :
    ‖riskDelta RC xb (rbAlgoRun RC xb tol k gamma x₀ n)‖ ≤ tol ∨
      ‖riskDelta RC xb (rbAlgoRun RC xb tol k gamma x₀ n)‖ ≤
        L ^ n * ‖riskDelta RC xb x₀‖ := by
  induction n with
  | zero =>
    exact Or.inr (by simp)
  | succ n ih =>
    classical
    set xn := rbAlgoRun RC xb tol k gamma x₀ n
    have hxn : xn ∈ portfolioSimplex N :=
      rbAlgoRun_mem_portfolioSimplex RC xb tol k gamma hx₀ hdamp_mem n
    by_cases htol : ‖riskDelta RC xb xn‖ ≤ tol
    · left
      simp [rbAlgoRun, rbAlgoStep, xn, htol]
    · rcases ih with hle | hpow
      · exact False.elim (htol hle)
      · right
        have hlt : tol < ‖riskDelta RC xb xn‖ := not_le.mp htol
        have hstep_n : ‖riskDelta RC xb (rbAlgoStep RC xb tol k gamma xn)‖ ≤
            L * ‖riskDelta RC xb xn‖ := by
          dsimp only [rbAlgoStep]
          split_ifs with hundamp
          · exact hk_step xn hxn hlt hundamp
          · exact hdamp_step xn hxn hlt hundamp
        calc ‖riskDelta RC xb (rbAlgoRun RC xb tol k gamma x₀ (n + 1))‖
          _ = ‖riskDelta RC xb (rbAlgoStep RC xb tol k gamma xn)‖ := rfl
          _ ≤ L * ‖riskDelta RC xb xn‖ := hstep_n
          _ ≤ L * (L ^ n * ‖riskDelta RC xb x₀‖) := mul_le_mul_of_nonneg_left hpow hL₀
          _ = L ^ (n + 1) * ‖riskDelta RC xb x₀‖ := by ring

/-- Finite-time termination of Algorithm 1 within any tolerance `tol > 0`
when $0 \le L < 1$. -/
theorem exists_norm_riskDelta_rbAlgoRun_le_tol
    (RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (xb : EuclideanSpace ℝ (Fin N)) {tol : ℝ} (htol : 0 < tol)
    (k gamma : EuclideanSpace ℝ (Fin N) → ℝ)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ portfolioSimplex N)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hk_step : ∀ x ∈ portfolioSimplex N, tol < ‖riskDelta RC xb x‖ →
      x + k x • riskDelta RC xb x ∈ portfolioSimplex N →
      ‖riskDelta RC xb (x + k x • riskDelta RC xb x)‖ ≤ L * ‖riskDelta RC xb x‖)
    (hdamp_mem : ∀ x ∈ portfolioSimplex N, tol < ‖riskDelta RC xb x‖ →
      x + k x • riskDelta RC xb x ∉ portfolioSimplex N →
      x + (gamma x * k x) • riskDelta RC xb x ∈ portfolioSimplex N)
    (hdamp_step : ∀ x ∈ portfolioSimplex N, tol < ‖riskDelta RC xb x‖ →
      x + k x • riskDelta RC xb x ∉ portfolioSimplex N →
      ‖riskDelta RC xb (x + (gamma x * k x) • riskDelta RC xb x)‖ ≤ L * ‖riskDelta RC xb x‖) :
    ∃ maxit : ℕ, ‖riskDelta RC xb (rbAlgoRun RC xb tol k gamma x₀ maxit)‖ ≤ tol := by
  have hlim : Tendsto (fun n : ℕ ↦ L ^ n * ‖riskDelta RC xb x₀‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hL₀ hL₁).mul_const ‖riskDelta RC xb x₀‖
  obtain ⟨maxit, hmaxit⟩ := Metric.tendsto_atTop.mp hlim tol htol
  refine ⟨maxit, ?_⟩
  rcases norm_riskDelta_rbAlgoRun_le_tol_or_pow RC xb tol k gamma hx₀ hL₀ hk_step hdamp_mem
    hdamp_step maxit with hle | hpow
  · exact hle
  · have hlt : L ^ maxit * ‖riskDelta RC xb x₀‖ < tol := by
      have hdist := hmaxit maxit le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hL₀ _) (norm_nonneg _))]
        at hdist
      exact hdist
    exact hpow.trans hlt.le

private lemma abs_mul_sign_real (r : ℝ) : |r| * (SignType.sign r : ℝ) = r := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [sign_neg h, abs_of_neg h]
    simp
  · simp
  · rw [sign_pos h, abs_of_pos h]
    simp

/-- **Remark 4 (search direction and step length, lines 357–359)**: the iterative update decomposes
as $\mathbf{x} + |k(\mathbf{x})| \cdot (\mathrm{sign}(k(\mathbf{x})) \Delta(\mathbf{x}))$ with
Euclidean step length $|k(\mathbf{x})| \|\Delta(\mathbf{x})\|_2$. -/
theorem fixedPointOpPlus_eq_add_abs_smul_sign
    (RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (xb : EuclideanSpace ℝ (Fin N)) (k : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    fixedPointOpPlus RC xb k x =
      x + |k x| • ((SignType.sign (k x) : ℝ) • riskDelta RC xb x) ∧
      ‖fixedPointOpPlus RC xb k x - x‖ = |k x| * ‖riskDelta RC xb x‖ := by
  refine ⟨?_, ?_⟩
  · rw [fixedPointOpPlus_def, smul_smul, abs_mul_sign_real]
  · rw [fixedPointOpPlus_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]

/-- **Remark 4 (stagnation without $L < 1$, line 360)**: requiring only strict decrease
$\|\Delta(\mathbf{x}_{n+1})\|_2^2 < \|\Delta(\mathbf{x}_n)\|_2^2$ at every step does not force
$\Delta(\mathbf{x}_n) \to \mathbf{0}$ (the sequence can stagnate above a positive residual). -/
theorem exists_strict_decrease_not_tendsto_zero :
    ∃ (xb : EuclideanSpace ℝ (Fin 2)) (x : ℕ → EuclideanSpace ℝ (Fin 2)) (k : ℕ → ℝ),
      xb ∈ interiorPortfolioSimplex 2 ∧
      (∀ n : ℕ, x n ∈ portfolioSimplex 2) ∧
      (∀ n : ℕ, x (n + 1) = x n + k n • riskDelta id xb (x n)) ∧
      (∀ n : ℕ, ‖riskDelta id xb (x (n + 1))‖ ^ 2 < ‖riskDelta id xb (x n)‖ ^ 2) ∧
      ¬ Tendsto (fun n ↦ riskDelta id xb (x n)) atTop (𝓝 0) := by
  let xb : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  let a : ℕ → ℝ := fun n ↦ (1 / 4 : ℝ) * (1 + 1 / ((n : ℝ) + 1))
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ WithLp.toLp 2 ![1 / 2 + a n, 1 / 2 - a n]
  let k : ℕ → ℝ := fun n ↦ a (n + 1) / a n - 1
  have ha_pos (n : ℕ) : 0 < a n := by
    dsimp only [a]
    positivity
  have ha_le (n : ℕ) : a n ≤ 1 / 2 := by
    dsimp only [a]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (by positivity)
    linarith
  have ha_lt (n : ℕ) : a (n + 1) < a n := by
    dsimp only [a]
    gcongr
    linarith
  have hΔ_eq (n : ℕ) : riskDelta id xb (x n) = WithLp.toLp 2 ![a n, -a n] := by
    ext i
    fin_cases i <;> simp [riskDelta_apply, x, xb, Fin.sum_univ_two] <;> ring
  have hxb : xb ∈ interiorPortfolioSimplex 2 := by
    rw [mem_interiorPortfolioSimplex_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [xb], ?_⟩
    simp [xb, Fin.sum_univ_two]
    norm_num
  have hx_mem (n : ℕ) : x n ∈ portfolioSimplex 2 := by
    rw [mem_portfolioSimplex_iff]
    refine ⟨fun i ↦ by fin_cases i <;> simp [x] <;> linarith [ha_pos n, ha_le n], ?_⟩
    simp [x, Fin.sum_univ_two]
    norm_num
  have hx_succ (n : ℕ) : x (n + 1) = x n + k n • riskDelta id xb (x n) := by
    have hne : a n ≠ 0 := (ha_pos n).ne'
    rw [hΔ_eq n]
    ext i
    fin_cases i <;> simp [x, k] <;> field_simp [hne] <;> ring
  have hnorm_sq (n : ℕ) : ‖riskDelta id xb (x n)‖ ^ 2 = 2 * a n ^ 2 := by
    rw [hΔ_eq, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
    ring
  refine ⟨xb, x, k, hxb, hx_mem, hx_succ, fun n ↦ ?_, ?_⟩
  · rw [hnorm_sq (n + 1), hnorm_sq n]
    have hsq : a (n + 1) ^ 2 < a n ^ 2 := sq_lt_sq.mpr (by
      rw [abs_of_pos (ha_pos (n + 1)), abs_of_pos (ha_pos n)]
      exact ha_lt n)
    linarith
  · intro hlim
    have hproj : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have hlim0 : Tendsto (fun n ↦ (riskDelta id xb (x n)).ofLp 0) atTop (𝓝 0) :=
      (hproj.tendsto (0 : EuclideanSpace ℝ (Fin 2))).comp hlim
    have h0_eq : (fun n ↦ (riskDelta id xb (x n)).ofLp 0) = a := by
      funext n
      rw [hΔ_eq n]
      rfl
    rw [h0_eq] at hlim0
    have hge : ∀ n : ℕ, (1 / 4 : ℝ) ≤ a n := fun n ↦ by
      dsimp only [a]
      have hnn : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hle : (1 / 4 : ℝ) ≤ 0 := ge_of_tendsto' hlim0 hge
    norm_num at hle

/-- Concrete non-vacuity check on $N = 2$ with risk contributions $\mathrm{RC}(\mathbf{x}) =
\mathbf{x}$, risk budget $\mathbf{x}^b = (1/3, 2/3) \in \mathring{S}$, initial portfolio
$\mathbf{x}_0 = (1, 0) \in S$, and $k(\mathbf{x}) = -1/2$: all iterates stay in $S$, Theorem 1
holds with $L = 1/2$, $K = 1$, and $\mathbf{x}^b$ is a risk budgeting portfolio. -/
theorem nonvacuity_general_two_assets :
    let xb : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 3, 2 / 3]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let k : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ -1 / 2
    IsRiskBudgetingPortfolio id xb xb ∧
      (∀ n : ℕ, ‖riskDelta id xb (rbIterate id xb k x₀ (n + 1))‖ ≤
        (1 / 2 : ℝ) * ‖riskDelta id xb (rbIterate id xb k x₀ n)‖) ∧
      CauchySeq (rbIterate id xb k x₀) := by
  intro xb x₀ k
  have hxb_sum : ∑ i : Fin 2, xb.ofLp i = 1 := by
    simp [xb, Fin.sum_univ_two]
    norm_num
  have hx₀_sum : ∑ i : Fin 2, x₀.ofLp i = 1 := by
    simp [x₀, Fin.sum_univ_two]
  have hstep : ∀ n : ℕ, ‖riskDelta id xb (rbIterate id xb k x₀ (n + 1))‖ ≤
      (1 / 2 : ℝ) * ‖riskDelta id xb (rbIterate id xb k x₀ n)‖ := fun n ↦ by
    have hstep_eq : riskDelta id xb (rbIterate id xb k x₀ (n + 1)) =
        (1 / 2 : ℝ) • riskDelta id xb (rbIterate id xb k x₀ n) := by
      have hsum_n := sum_rbIterate_eq_one id hxb_sum hx₀_sum k n
      rw [Fin.sum_univ_two] at hsum_n
      ext i
      fin_cases i <;> simp [rbIterate_succ, riskDelta_apply, xb, k, Fin.sum_univ_two] <;>
        linarith
    rw [hstep_eq, norm_smul, Real.norm_of_nonneg (by norm_num)]
  refine ⟨⟨?_, ?_⟩, hstep,
    (tendsto_riskDelta_rbIterate_and_cauchySeq (K := 1) (by norm_num) (by norm_num) hstep
      (fun _ ↦ by simp [k]; norm_num)).2⟩
  · rw [mem_portfolioSimplex_iff]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [xb], hxb_sum⟩
  · ext i
    fin_cases i <;> (simp [xb, Fin.sum_univ_two]; norm_num)

end AlgorithmOne

end Papers.arxiv_2603_15511
