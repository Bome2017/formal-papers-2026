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

public import PaperLib.Dynamics.FixedPoints.KelloggUniqueness
public import Papers.arxiv_2603_15511.GeneralRiskBudgeting

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kellogg's Fixed-Point Uniqueness Theorem on the Portfolio Simplex

Formalization of Subsection 2.3 ("Existence and uniqueness of the fixed point in the simplex",
lines 284–318) of Claudia Fassino and Pierpaolo Uberti, *Some general results on risk budgeting
portfolios* (`arXiv:2603.15511v1`), using `Dynamics.existsUnique_fixedPoint_kellogg` and
`Dynamics.existsUnique_fixedPoint_kellogg_finiteDimensional`.

## Main declarations

- `Papers.arxiv_2603_15511.kellogg_fixedPoint_uniqueness`,
  `Papers.arxiv_2603_15511.kellogg_fixedPoint_uniqueness_finiteDimensional`: Theorem 3
  (`\label{kellogg}`, lines 292–301), both in general Banach spaces and in the finite-dimensional
  specialization without the explicit compactness hypothesis.
- `Papers.arxiv_2603_15511.simplexTangentSubspace`,
  `Papers.arxiv_2603_15511.simplexRelOpen`,
  `Papers.arxiv_2603_15511.simplexChart`,
  `Papers.arxiv_2603_15511.simplexTangentProj`,
  `Papers.arxiv_2603_15511.simplexPullbackMap`: the codimension-one tangent hyperplane
  $\{\mathbf{v} \in \mathbb{R}^N : \sum_{i=1}^N v_i = 0\}$, the bounded convex open subset
  representing $\mathring{S}$ in the affine hyperplane topology, its bijections onto
  $\mathring{S}$, $S$, and $\partial S$, and the smooth linear projection and pullback operator.
- `Papers.arxiv_2603_15511.existsUnique_fixedPoint_portfolioSimplex_kellogg` and
  `existsUnique_fixedPoint_portfolioSimplex_kellogg_of_not_hasEigenvalue`:
  relative-interior Kellogg fixed-point uniqueness on the portfolio simplex $S$
  (lines 303–305).
- `Papers.arxiv_2603_15511.tendsto_rbIterate_unique_riskBudgetingPortfolio_kellogg`:
  end-to-end uniqueness and iterative convergence to the unique interior risk budgeting portfolio
  $\mathbf{x}^* \in \mathring{S}$ (lines 307–313).
- `Papers.arxiv_2603_15511.nonvacuity_kellogg_two_assets`: concrete non-vacuity check on
  $N = 2$ assets verifying every hypothesis and conclusion under standard Lean axioms.

## Source correspondence

Corresponds to `fassino_uberti_manuscript.tex`
(`arXiv:2603.15511v1`), Subsection 2.3 (lines 284–318; `\label{fixed_risk}` and Remark 3 at
lines 315–317 are formalized in `Papers.arxiv_2603_15511.GeneralRiskBudgeting`):
- Eq. (5) (`\label{fixed_risk}`, lines 288–291):
  `isFixedPt_fixedPointOpMinus_of_isRiskBudgetingPortfolio`,
  `isRiskBudgetingPortfolio_iff_isFixedPt_fixedPointOpMinus`.
- Theorem 3 (`\label{kellogg}`, lines 292–301): `kellogg_fixedPoint_uniqueness`,
  `kellogg_fixedPoint_uniqueness_finiteDimensional`.
- Relative-interior simplex formulation (lines 303–305): `simplexTangentSubspace`,
  `simplexRelOpen`, `simplexChart`, `existsUnique_fixedPoint_portfolioSimplex_kellogg`.
- Items 1–3 and convergence synthesis (lines 307–313): `continuousOn_fixedPointOpMinus`,
  `exists_bound_abs_on_portfolioSimplex`,
  `tendsto_rbIterate_unique_riskBudgetingPortfolio_kellogg`.
-/

public section

namespace Papers.arxiv_2603_15511

open Filter Topology Metric

section KelloggTheorem

/-- **Theorem 3 (`\label{kellogg}`, Kellogg's theorem)**: let $D$ be a nonempty open convex
subset of a real Banach space $E$, and let $F : \overline{D} \to \overline{D}$ be a continuous map
such that $\overline{F(\overline{D})}$ is compact. If $F$ is continuously Fréchet differentiable
on $D$, $1$ is not an eigenvalue of $F'(\mathbf{x})$ for every $\mathbf{x} \in D$, and
$F(\mathbf{x}) \ne \mathbf{x}$ for every $\mathbf{x} \in \partial D$, then $F$ has a unique
fixed point in $\overline{D}$, and every fixed point of $F$ in $\overline{D}$ lies in $D$. -/
theorem kellogg_fixedPoint_uniqueness {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {D : Set E} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hD_ne : D.Nonempty) {F : E → E} (hF_maps : Set.MapsTo F (closure D) (closure D))
    (hF_cont : ContinuousOn F (closure D)) (hF_comp : IsCompact (closure (F '' closure D)))
    (hF_diff : ContDiffOn ℝ 1 F D)
    (hF_eig : ∀ x ∈ D, ¬ Module.End.HasEigenvalue (fderiv ℝ F x).toLinearMap 1)
    (hF_bdry : ∀ x ∈ frontier D, F x ≠ x) :
    (∃! x, x ∈ closure D ∧ Function.IsFixedPt F x) ∧
      ∀ x ∈ closure D, Function.IsFixedPt F x → x ∈ D :=
  Dynamics.existsUnique_fixedPoint_kellogg hD_open hD_conv hD_ne hF_maps hF_cont hF_comp hF_diff
    hF_eig hF_bdry

/-- **Theorem 3 (`\label{kellogg}`, finite-dimensional specialization, lines 292–293)**: in a
finite-dimensional real normed vector space $E$, if $D$ is a bounded nonempty open convex set,
then compactness of $\overline{F(\overline{D})}$ follows automatically from continuity of $F$
on $\overline{D}$. -/
theorem kellogg_fixedPoint_uniqueness_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {D : Set E} (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D) (hD_conv : Convex ℝ D) (hD_ne : D.Nonempty) {F : E → E}
    (hF_maps : Set.MapsTo F (closure D) (closure D)) (hF_cont : ContinuousOn F (closure D))
    (hF_diff : ContDiffOn ℝ 1 F D)
    (hF_eig : ∀ x ∈ D, ¬ Module.End.HasEigenvalue (fderiv ℝ F x).toLinearMap 1)
    (hF_bdry : ∀ x ∈ frontier D, F x ≠ x) :
    (∃! x, x ∈ closure D ∧ Function.IsFixedPt F x) ∧
      ∀ x ∈ closure D, Function.IsFixedPt F x → x ∈ D :=
  Dynamics.existsUnique_fixedPoint_kellogg_finiteDimensional hD_open hD_bdd hD_conv hD_ne hF_maps
    hF_cont hF_diff hF_eig hF_bdry

end KelloggTheorem

section SimplexChart

private noncomputable def coordSumCLM (N : ℕ) : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
  ∑ i : Fin N, EuclideanSpace.proj (𝕜 := ℝ) i

private lemma coordSumCLM_apply {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    coordSumCLM N v = ∑ i : Fin N, v.ofLp i := by
  simp [coordSumCLM]

/-- The tangent hyperplane subspace
$\{\mathbf{v} \in \mathbb{R}^N : \sum_{i=1}^N v_i = 0\}$ parallel to the affine hull of the
portfolio simplex $S$. -/
noncomputable def simplexTangentSubspace (N : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  LinearMap.ker (coordSumCLM N).toLinearMap

theorem simplexTangentSubspace_def (N : ℕ) :
    simplexTangentSubspace N =
      LinearMap.ker (∑ i : Fin N, (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap) := by
  ext v
  simp [simplexTangentSubspace, coordSumCLM]

@[simp, grind =]
theorem mem_simplexTangentSubspace_iff {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    v ∈ simplexTangentSubspace N ↔ ∑ i : Fin N, v.ofLp i = 0 := by
  simp [simplexTangentSubspace, coordSumCLM_apply]

/-- `simplexTangentSubspace N` is closed in `EuclideanSpace ℝ (Fin N)`. -/
theorem isClosed_simplexTangentSubspace (N : ℕ) :
    IsClosed (simplexTangentSubspace N : Set (EuclideanSpace ℝ (Fin N))) := by
  have hpre : (simplexTangentSubspace N : Set (EuclideanSpace ℝ (Fin N))) =
      (coordSumCLM N) ⁻¹' {(0 : ℝ)} := by
    ext v
    simp [mem_simplexTangentSubspace_iff, coordSumCLM_apply]
  rw [hpre]
  exact isClosed_singleton.preimage (coordSumCLM N).continuous

/-- The open simplex chart domain in `simplexTangentSubspace N` centered at `b`:
$\{\mathbf{v} : \sum_i v_i = 0 \text{ and } b_i + v_i > 0 \;\forall i\}$. -/
def simplexRelOpen {N : ℕ} (b : EuclideanSpace ℝ (Fin N)) :
    Set (simplexTangentSubspace N) :=
  {v | ∀ i : Fin N, 0 < b.ofLp i + v.1.ofLp i}

theorem simplexRelOpen_def {N : ℕ} (b : EuclideanSpace ℝ (Fin N)) :
    simplexRelOpen b =
      {v : simplexTangentSubspace N | ∀ i : Fin N, 0 < b.ofLp i + v.1.ofLp i} := by
  rfl

@[simp, grind =]
theorem mem_simplexRelOpen_iff {N : ℕ} (b : EuclideanSpace ℝ (Fin N))
    (v : simplexTangentSubspace N) :
    v ∈ simplexRelOpen b ↔ ∀ i : Fin N, 0 < b.ofLp i + v.1.ofLp i := by
  rfl

/-- `simplexRelOpen b` is open in `simplexTangentSubspace N`. -/
theorem isOpen_simplexRelOpen {N : ℕ} (b : EuclideanSpace ℝ (Fin N)) :
    IsOpen (simplexRelOpen b) := by
  have heq : simplexRelOpen b =
      ⋂ i : Fin N, (fun v : simplexTangentSubspace N ↦ b.ofLp i + v.1.ofLp i) ⁻¹' Set.Ioi 0 := by
    ext v
    simp [mem_simplexRelOpen_iff]
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage ?_
  exact continuous_const.add
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val)

/-- `simplexRelOpen b` is convex in `simplexTangentSubspace N`. -/
theorem convex_simplexRelOpen {N : ℕ} (b : EuclideanSpace ℝ (Fin N)) :
    Convex ℝ (simplexRelOpen b) := by
  intro u hu v hv r s hr hs hrs
  rw [mem_simplexRelOpen_iff] at hu hv ⊢
  intro i
  have hcomb : b.ofLp i + (r • u + s • v).1.ofLp i =
      r * (b.ofLp i + u.1.ofLp i) + s * (b.ofLp i + v.1.ofLp i) := by
    simp only [SetLike.val_smul, Submodule.coe_add, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      b.ofLp i + (r * u.1.ofLp i + s * v.1.ofLp i)
          = (r + s) * b.ofLp i + (r * u.1.ofLp i + s * v.1.ofLp i) := by rw [hrs, one_mul]
      _ = r * (b.ofLp i + u.1.ofLp i) + s * (b.ofLp i + v.1.ofLp i) := by ring
  rw [hcomb]
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp only [zero_mul, zero_add] at hrs ⊢
    subst hrs
    simpa using hv i
  · exact add_pos_of_pos_of_nonneg (mul_pos hr_pos (hu i)) (mul_nonneg hs (hv i).le)

/-- For `b ∈ interiorPortfolioSimplex N`, `0 ∈ simplexRelOpen b`. -/
theorem zero_mem_simplexRelOpen {N : ℕ} {b : EuclideanSpace ℝ (Fin N)}
    (hb : b ∈ interiorPortfolioSimplex N) :
    (0 : simplexTangentSubspace N) ∈ simplexRelOpen b := by
  rw [mem_simplexRelOpen_iff]
  intro i
  simpa using ((mem_interiorPortfolioSimplex_iff N b).mp hb).1 i

/-- For `b ∈ interiorPortfolioSimplex N`, `simplexRelOpen b` is nonempty. -/
theorem nonempty_simplexRelOpen {N : ℕ} {b : EuclideanSpace ℝ (Fin N)}
    (hb : b ∈ interiorPortfolioSimplex N) :
    (simplexRelOpen b).Nonempty :=
  ⟨0, zero_mem_simplexRelOpen hb⟩

/-- The affine chart `v ↦ b + v.1` from `simplexTangentSubspace N` into
`EuclideanSpace ℝ (Fin N)`. -/
def simplexChart {N : ℕ} (b : EuclideanSpace ℝ (Fin N)) (v : simplexTangentSubspace N) :
    EuclideanSpace ℝ (Fin N) :=
  b + v.1

theorem simplexChart_def {N : ℕ} (b : EuclideanSpace ℝ (Fin N)) (v : simplexTangentSubspace N) :
    simplexChart b v = b + v.1 := by
  rfl

@[simp, grind =]
theorem simplexChart_apply {N : ℕ} (b : EuclideanSpace ℝ (Fin N)) (v : simplexTangentSubspace N)
    (i : Fin N) :
    (simplexChart b v).ofLp i = b.ofLp i + v.1.ofLp i := by
  rfl

/-- `simplexChart b` is continuous. -/
theorem continuous_simplexChart {N : ℕ} (b : EuclideanSpace ℝ (Fin N)) :
    Continuous (simplexChart b) :=
  continuous_const.add continuous_subtype_val

/-- `simplexChart b` is continuously Fréchet differentiable (`C¹`) on
`simplexTangentSubspace N`. -/
theorem contDiff_simplexChart {N : ℕ} (b : EuclideanSpace ℝ (Fin N)) :
    ContDiff ℝ 1 (simplexChart b) := by
  have heq : simplexChart b = fun v ↦ b + (simplexTangentSubspace N).subtypeL v := by
    funext v
    rfl
  rw [heq]
  exact contDiff_const.add (simplexTangentSubspace N).subtypeL.contDiff

/-- The Fréchet derivative of `simplexChart b` at any `v` is the subspace inclusion
`(simplexTangentSubspace N).subtypeL`. -/
theorem hasFDerivAt_simplexChart {N : ℕ} (b : EuclideanSpace ℝ (Fin N))
    (v : simplexTangentSubspace N) :
    HasFDerivAt (simplexChart b) (simplexTangentSubspace N).subtypeL v := by
  have heq : simplexChart b = fun u ↦ b + (simplexTangentSubspace N).subtypeL u := by
    funext u
    rfl
  rw [heq]
  exact (simplexTangentSubspace N).subtypeL.hasFDerivAt.const_add b

/-- If `x` and `b` both have unit coordinate sum, then `x - b ∈ simplexTangentSubspace N`. -/
theorem sub_mem_simplexTangentSubspace_of_sum_eq_one {N : ℕ} {x b : EuclideanSpace ℝ (Fin N)}
    (hx : ∑ i : Fin N, x.ofLp i = 1) (hb : ∑ i : Fin N, b.ofLp i = 1) :
    x - b ∈ simplexTangentSubspace N := by
  rw [mem_simplexTangentSubspace_iff]
  simp [Finset.sum_sub_distrib, hx, hb]

/-- For `b` with unit coordinate sum, `simplexChart b v` lies in `interiorPortfolioSimplex N`
if and only if `v ∈ simplexRelOpen b`. -/
theorem simplexChart_mem_interiorPortfolioSimplex_iff {N : ℕ} {b : EuclideanSpace ℝ (Fin N)}
    (hb : ∑ i : Fin N, b.ofLp i = 1) (v : simplexTangentSubspace N) :
    simplexChart b v ∈ interiorPortfolioSimplex N ↔ v ∈ simplexRelOpen b := by
  rw [mem_interiorPortfolioSimplex_iff, mem_simplexRelOpen_iff]
  have hv_sum : ∑ i : Fin N, v.1.ofLp i = 0 := (mem_simplexTangentSubspace_iff v.1).mp v.2
  have hsum : ∑ i : Fin N, (simplexChart b v).ofLp i = 1 := by
    simp [Finset.sum_add_distrib, hb, hv_sum]
  refine ⟨fun ⟨hpos, _⟩ i ↦ ?_, fun hpos ↦ ⟨fun i ↦ ?_, hsum⟩⟩
  · simpa using hpos i
  · simpa using hpos i

/-- `simplexRelOpen b` is bounded whenever `b ∈ interiorPortfolioSimplex N`. -/
theorem isBounded_simplexRelOpen {N : ℕ} {b : EuclideanSpace ℝ (Fin N)}
    (hb : b ∈ interiorPortfolioSimplex N) :
    Bornology.IsBounded (simplexRelOpen b) := by
  obtain ⟨R, hR⟩ := (isBounded_portfolioSimplex N).subset_closedBall 0
  refine (Metric.isBounded_closedBall (x := (0 : simplexTangentSubspace N)) (r := R + ‖b‖)).subset
    fun v hv ↦ ?_
  have hbx : simplexChart b v ∈ portfolioSimplex N :=
    interiorPortfolioSimplex_subset N
      ((simplexChart_mem_interiorPortfolioSimplex_iff
        ((mem_interiorPortfolioSimplex_iff N b).mp hb).2 v).mpr hv)
  have hnorm_bx : ‖simplexChart b v‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hbx
  have hv_eq : (v : EuclideanSpace ℝ (Fin N)) = simplexChart b v - b := by
    simp [simplexChart_def]
  rw [Metric.mem_closedBall, dist_zero_right]
  change ‖(v : EuclideanSpace ℝ (Fin N))‖ ≤ R + ‖b‖
  rw [hv_eq]
  linarith [norm_sub_le (simplexChart b v) b]

/-- For `b ∈ interiorPortfolioSimplex N`, the closure of `simplexRelOpen b` in
`simplexTangentSubspace N` is `{v | ∀ i, 0 ≤ b.ofLp i + v.1.ofLp i}`. -/
theorem closure_simplexRelOpen_eq {N : ℕ} {b : EuclideanSpace ℝ (Fin N)}
    (hb : b ∈ interiorPortfolioSimplex N) :
    closure (simplexRelOpen b) =
      {v : simplexTangentSubspace N | ∀ i : Fin N, 0 ≤ b.ofLp i + v.1.ofLp i} := by
  let K : Set (simplexTangentSubspace N) :=
    {v : simplexTangentSubspace N | ∀ i : Fin N, 0 ≤ b.ofLp i + v.1.ofLp i}
  have hK_closed : IsClosed K := by
    have heq : K =
        ⋂ i : Fin N,
          (fun v : simplexTangentSubspace N ↦ b.ofLp i + v.1.ofLp i) ⁻¹' Set.Ici 0 := by
      ext v
      simp [K]
    rw [heq]
    refine isClosed_iInter fun i ↦ isClosed_Ici.preimage ?_
    exact continuous_const.add
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val)
  refine Set.Subset.antisymm (closure_minimal (fun v hv i ↦ (hv i).le) hK_closed) ?_
  intro v hv
  have hb_pos : ∀ i : Fin N, 0 < b.ofLp i := ((mem_interiorPortfolioSimplex_iff N b).mp hb).1
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  let w : ℕ → simplexTangentSubspace N := fun n ↦ (1 - t n) • v
  have hw_mem (n : ℕ) : w n ∈ simplexRelOpen b := by
    have ht_pos : 0 < t n := by
      dsimp only [t]
      positivity
    have ht_lt : t n < 1 := by
      dsimp only [t]
      rw [div_lt_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [mem_simplexRelOpen_iff]
    intro i
    have hcomb : b.ofLp i + (w n).1.ofLp i =
        (1 - t n) * (b.ofLp i + v.1.ofLp i) + t n * b.ofLp i := by
      simp only [w, SetLike.val_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hcomb]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht_lt.le) (hv i))
      (mul_pos ht_pos (hb_pos i))
  have ht_lim : Tendsto t atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine (h1.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
    dsimp only [Function.comp_apply, t]
    push_cast
    ring
  have hw_lim : Tendsto w atTop (𝓝 v) := by
    have hcoeff : Tendsto (fun n : ℕ ↦ 1 - t n) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub ht_lim
    simpa [w] using hcoeff.smul (tendsto_const_nhds (x := v))
  exact mem_closure_of_tendsto hw_lim (Eventually.of_forall hw_mem)

/-- For `b ∈ interiorPortfolioSimplex N`, the frontier of `simplexRelOpen b` in
`simplexTangentSubspace N` consists of non-negative chart vectors with at least one zero
coordinate `b.ofLp i + v.1.ofLp i = 0`. -/
theorem frontier_simplexRelOpen_eq {N : ℕ} {b : EuclideanSpace ℝ (Fin N)}
    (hb : b ∈ interiorPortfolioSimplex N) :
    frontier (simplexRelOpen b) =
      {v : simplexTangentSubspace N |
        (∀ i : Fin N, 0 ≤ b.ofLp i + v.1.ofLp i) ∧ ∃ i : Fin N, b.ofLp i + v.1.ofLp i = 0} := by
  rw [frontier, (isOpen_simplexRelOpen b).interior_eq, closure_simplexRelOpen_eq hb]
  ext v
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_simplexRelOpen_iff]
  constructor
  · rintro ⟨hnn, hnot⟩
    refine ⟨hnn, ?_⟩
    by_contra! hne
    exact hnot fun i ↦ lt_of_le_of_ne (hnn i) (hne i).symm
  · rintro ⟨hnn, i, hi⟩
    exact ⟨hnn, fun hpos ↦ (hpos i).ne' hi⟩

/-- For `b ∈ interiorPortfolioSimplex N`, `simplexChart b v ∈ portfolioSimplex N` if and only if
`v ∈ closure (simplexRelOpen b)`. -/
theorem simplexChart_mem_portfolioSimplex_iff {N : ℕ} {b : EuclideanSpace ℝ (Fin N)}
    (hb : b ∈ interiorPortfolioSimplex N) (v : simplexTangentSubspace N) :
    simplexChart b v ∈ portfolioSimplex N ↔ v ∈ closure (simplexRelOpen b) := by
  rw [closure_simplexRelOpen_eq hb, mem_portfolioSimplex_iff]
  have hb_sum : ∑ i : Fin N, b.ofLp i = 1 := ((mem_interiorPortfolioSimplex_iff N b).mp hb).2
  have hv_sum : ∑ i : Fin N, v.1.ofLp i = 0 := (mem_simplexTangentSubspace_iff v.1).mp v.2
  have hsum : ∑ i : Fin N, (simplexChart b v).ofLp i = 1 := by
    simp [Finset.sum_add_distrib, hb_sum, hv_sum]
  refine ⟨fun ⟨hnn, _⟩ i ↦ ?_, fun hnn ↦ ⟨fun i ↦ ?_, hsum⟩⟩
  · simpa using hnn i
  · simpa using hnn i

/-- For `b ∈ interiorPortfolioSimplex N`, `simplexChart b v ∈ boundaryPortfolioSimplex N` if and
only if `v ∈ frontier (simplexRelOpen b)`. -/
theorem simplexChart_mem_boundaryPortfolioSimplex_iff {N : ℕ} {b : EuclideanSpace ℝ (Fin N)}
    (hb : b ∈ interiorPortfolioSimplex N) (v : simplexTangentSubspace N) :
    simplexChart b v ∈ boundaryPortfolioSimplex N ↔ v ∈ frontier (simplexRelOpen b) := by
  rw [boundaryPortfolioSimplex_eq_diff, Set.mem_sdiff, simplexChart_mem_portfolioSimplex_iff hb,
    simplexChart_mem_interiorPortfolioSimplex_iff
      ((mem_interiorPortfolioSimplex_iff N b).mp hb).2,
    frontier, (isOpen_simplexRelOpen b).interior_eq, Set.mem_sdiff]

private lemma bijOn_simplexChart_aux {N : ℕ} {b : EuclideanSpace ℝ (Fin N)}
    (hb_sum : ∑ i : Fin N, b.ofLp i = 1)
    {A : Set (simplexTangentSubspace N)} {B : Set (EuclideanSpace ℝ (Fin N))}
    (hAB : ∀ v : simplexTangentSubspace N, simplexChart b v ∈ B ↔ v ∈ A)
    (hB_sum : ∀ x ∈ B, ∑ i : Fin N, x.ofLp i = 1) :
    Set.BijOn (simplexChart b) A B := by
  refine ⟨fun v hv ↦ (hAB v).mpr hv, ?_, ?_⟩
  · intro u _ v _ huv
    ext i
    have hi := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x.ofLp i) huv
    simp only [simplexChart_apply, add_right_inj] at hi
    exact hi
  · intro x hx
    let v : simplexTangentSubspace N :=
      ⟨x - b, sub_mem_simplexTangentSubspace_of_sum_eq_one (hB_sum x hx) hb_sum⟩
    have hv_eq : simplexChart b v = x := by
      simp [simplexChart_def, v]
    refine ⟨v, (hAB v).mp (hv_eq ▸ hx), hv_eq⟩

/-- `simplexChart b` maps `simplexRelOpen b` bijectively onto `interiorPortfolioSimplex N`. -/
theorem bijOn_simplexChart_interior {N : ℕ} {b : EuclideanSpace ℝ (Fin N)}
    (hb : b ∈ interiorPortfolioSimplex N) :
    Set.BijOn (simplexChart b) (simplexRelOpen b) (interiorPortfolioSimplex N) :=
  bijOn_simplexChart_aux ((mem_interiorPortfolioSimplex_iff N b).mp hb).2
    (simplexChart_mem_interiorPortfolioSimplex_iff
      ((mem_interiorPortfolioSimplex_iff N b).mp hb).2)
    fun x hx ↦ ((mem_interiorPortfolioSimplex_iff N x).mp hx).2

/-- `simplexChart b` maps `closure (simplexRelOpen b)` bijectively onto `portfolioSimplex N`. -/
theorem bijOn_simplexChart_closure {N : ℕ} {b : EuclideanSpace ℝ (Fin N)}
    (hb : b ∈ interiorPortfolioSimplex N) :
    Set.BijOn (simplexChart b) (closure (simplexRelOpen b)) (portfolioSimplex N) :=
  bijOn_simplexChart_aux ((mem_interiorPortfolioSimplex_iff N b).mp hb).2
    (simplexChart_mem_portfolioSimplex_iff hb)
    fun x hx ↦ ((mem_portfolioSimplex_iff N x).mp hx).2

/-- `simplexChart b` maps `frontier (simplexRelOpen b)` bijectively onto
`boundaryPortfolioSimplex N`. -/
theorem bijOn_simplexChart_frontier {N : ℕ} {b : EuclideanSpace ℝ (Fin N)}
    (hb : b ∈ interiorPortfolioSimplex N) :
    Set.BijOn (simplexChart b) (frontier (simplexRelOpen b)) (boundaryPortfolioSimplex N) :=
  bijOn_simplexChart_aux ((mem_interiorPortfolioSimplex_iff N b).mp hb).2
    (simplexChart_mem_boundaryPortfolioSimplex_iff hb)
    fun x hx ↦
      ((mem_portfolioSimplex_iff N x).mp ((mem_boundaryPortfolioSimplex_iff N x).mp hx).1).2

private lemma sum_sub_coordSum_smul_barycenter (N : ℕ) (y : EuclideanSpace ℝ (Fin N)) :
    y - coordSumCLM N y • barycenterPortfolio N ∈ simplexTangentSubspace N := by
  rw [mem_simplexTangentSubspace_iff]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      barycenterPortfolio_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, coordSumCLM_apply]
    field_simp [hN_ne]
    ring

/-- Continuous linear projection from `EuclideanSpace ℝ (Fin N)` onto `simplexTangentSubspace N`,
defined by $\mathbf{y} \mapsto \mathbf{y} - (\sum_i y_i) \mathbf{b}_N$ where $\mathbf{b}_N$
is the barycenter $\frac{1}{N}\mathbf{1}$. It restricts to the identity on
`simplexTangentSubspace N`. -/
noncomputable def simplexTangentProj (N : ℕ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] simplexTangentSubspace N :=
  (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) -
    (coordSumCLM N).smulRight (barycenterPortfolio N)).codRestrict
    (simplexTangentSubspace N) (sum_sub_coordSum_smul_barycenter N)

theorem simplexTangentProj_coe {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) :
    (simplexTangentProj N y : EuclideanSpace ℝ (Fin N)) =
      y - (∑ i : Fin N, y.ofLp i) • barycenterPortfolio N := by
  have h0 : (simplexTangentProj N y : EuclideanSpace ℝ (Fin N)) =
      y - coordSumCLM N y • barycenterPortfolio N := rfl
  rw [h0, coordSumCLM_apply]

@[simp]
theorem simplexTangentProj_subtype_val {N : ℕ} (w : simplexTangentSubspace N) :
    simplexTangentProj N w.1 = w := by
  ext i
  have hw : ∑ j : Fin N, w.1.ofLp j = 0 := (mem_simplexTangentSubspace_iff w.1).mp w.2
  simp [simplexTangentProj_coe, hw]

/-- `simplexTangentProj N y` has underlying vector `y` whenever `y ∈ simplexTangentSubspace N`. -/
theorem simplexTangentProj_coe_of_mem {N : ℕ} {y : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ simplexTangentSubspace N) :
    (simplexTangentProj N y : EuclideanSpace ℝ (Fin N)) = y := by
  rw [simplexTangentProj_coe, (mem_simplexTangentSubspace_iff y).mp hy, zero_smul, sub_zero]

/-- Smooth pullback of a map `G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)` to the
chart domain `simplexTangentSubspace N` centered at `b`. Wherever `G (b + v)` has unit coordinate
sum, `(simplexPullbackMap b G v).1 = G (b + v) - b`. -/
noncomputable def simplexPullbackMap {N : ℕ} (b : EuclideanSpace ℝ (Fin N))
    (G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (v : simplexTangentSubspace N) : simplexTangentSubspace N :=
  simplexTangentProj N (G (simplexChart b v) - b)

theorem simplexPullbackMap_def {N : ℕ} (b : EuclideanSpace ℝ (Fin N))
    (G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (v : simplexTangentSubspace N) :
    simplexPullbackMap b G v = simplexTangentProj N (G (simplexChart b v) - b) := by
  rfl

/-- Whenever `G (simplexChart b v)` and `b` both have unit coordinate sum, `simplexPullbackMap`
gives the exact translated vector `G (simplexChart b v) - b`. -/
theorem simplexPullbackMap_coe_of_sum_eq_one {N : ℕ} {b : EuclideanSpace ℝ (Fin N)}
    (hb : ∑ i : Fin N, b.ofLp i = 1)
    {G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {v : simplexTangentSubspace N}
    (hG_sum : ∑ i : Fin N, (G (simplexChart b v)).ofLp i = 1) :
    (simplexPullbackMap b G v : EuclideanSpace ℝ (Fin N)) = G (simplexChart b v) - b := by
  rw [simplexPullbackMap_def]
  exact simplexTangentProj_coe_of_mem (sub_mem_simplexTangentSubspace_of_sum_eq_one hG_sum hb)

end SimplexChart

section SimplexKellogg

private lemma fderiv_simplexPullbackMap_apply {N : ℕ} {b : EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU_open : IsOpen U)
    (hU_sub : interiorPortfolioSimplex N ⊆ U) (hG_diff : ContDiffOn ℝ 1 G U)
    (hb_sum : ∑ i : Fin N, b.ofLp i = 1)
    (hG_maps : Set.MapsTo G (portfolioSimplex N) (portfolioSimplex N))
    {v : simplexTangentSubspace N} (hv : v ∈ simplexRelOpen b)
    (w : simplexTangentSubspace N) :
    fderiv ℝ (simplexPullbackMap b G) v w =
        simplexTangentProj N (fderiv ℝ G (simplexChart b v) w.1) ∧
      fderiv ℝ G (simplexChart b v) w.1 ∈ simplexTangentSubspace N := by
  let x := simplexChart b v
  have hx_int : x ∈ interiorPortfolioSimplex N :=
    (simplexChart_mem_interiorPortfolioSimplex_iff hb_sum v).mpr hv
  have hxU : x ∈ U := hU_sub hx_int
  have hG_at : DifferentiableAt ℝ G x :=
    (hG_diff.contDiffAt (hU_open.mem_nhds hxU)).differentiableAt one_ne_zero
  have hd_chart : HasFDerivAt (simplexChart b) (simplexTangentSubspace N).subtypeL v :=
    hasFDerivAt_simplexChart b v
  have hd_Gchart : HasFDerivAt (fun u ↦ G (simplexChart b u) - b)
      ((fderiv ℝ G x).comp (simplexTangentSubspace N).subtypeL) v :=
    (hG_at.hasFDerivAt.comp v hd_chart).sub_const b
  have hd_F : HasFDerivAt (simplexPullbackMap b G)
      ((simplexTangentProj N).comp ((fderiv ℝ G x).comp (simplexTangentSubspace N).subtypeL)) v :=
    (simplexTangentProj N).hasFDerivAt.comp v hd_Gchart
  have h_eq : fderiv ℝ (simplexPullbackMap b G) v w =
      simplexTangentProj N (fderiv ℝ G x w.1) := by
    rw [hd_F.fderiv]
    rfl
  refine ⟨h_eq, ?_⟩
  have hopen := isOpen_simplexRelOpen b
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen v hv
  let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ x + t • w.1
  let φ : ℝ → ℝ := fun t ↦ ∑ i : Fin N, (G (γ t)).ofLp i
  have h_ev : ∀ᶠ t : ℝ in 𝓝 0, φ t = 1 := by
    have h_ball_ev : ∀ᶠ t : ℝ in 𝓝 0, v + t • w ∈ Metric.ball v r := by
      by_cases hw0 : ‖w‖ = 0
      · refine Filter.Eventually.of_forall fun t ↦ ?_
        have hw_eq : w = 0 := norm_eq_zero.mp hw0
        simp [hw_eq, hr]
      · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
        refine Metric.eventually_nhds_iff.mpr ⟨r / (2 * ‖w‖), by positivity, fun {t} ht ↦ ?_⟩
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        rw [Real.dist_eq, sub_zero] at ht
        calc
          |t| * ‖w‖ < (r / (2 * ‖w‖)) * ‖w‖ := mul_lt_mul_of_pos_right ht hw_pos
          _ = r / 2 := by field_simp [hw0]
          _ < r := half_lt_self hr
    filter_upwards [h_ball_ev] with t hv_ball
    have hmem_int : γ t ∈ interiorPortfolioSimplex N := by
      have hvw : v + t • w ∈ simplexRelOpen b := hball hv_ball
      have hchart : simplexChart b (v + t • w) = γ t := by
        simp [simplexChart_def, γ, x, add_assoc]
      rw [← hchart, simplexChart_mem_interiorPortfolioSimplex_iff hb_sum]
      exact hvw
    have hG_mem : G (γ t) ∈ portfolioSimplex N :=
      hG_maps (interiorPortfolioSimplex_subset N hmem_int)
    exact ((mem_portfolioSimplex_iff N (G (γ t))).mp hG_mem).2
  have hd_const : HasDerivAt φ 0 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq h_ev
  have hd_γ : HasDerivAt γ w.1 0 := by
    have hs : HasDerivAt (fun t : ℝ ↦ t • w.1) w.1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w.1
    exact hs.const_add x
  have hd_Gγ : HasDerivAt (G ∘ γ) (fderiv ℝ G x w.1) 0 := by
    have hγ0 : γ 0 = x := by simp [γ]
    have hG_at0 : HasFDerivAt G (fderiv ℝ G x) (γ 0) := by
      rw [hγ0]
      exact hG_at.hasFDerivAt
    exact hG_at0.comp_hasDerivAt 0 hd_γ
  have hφ_eq : φ = coordSumCLM N ∘ G ∘ γ := by
    funext t
    simp [φ, coordSumCLM_apply]
  have hd_φ : HasDerivAt φ (coordSumCLM N (fderiv ℝ G x w.1)) 0 := by
    rw [hφ_eq]
    exact (coordSumCLM N).hasFDerivAt.comp_hasDerivAt 0 hd_Gγ
  rw [mem_simplexTangentSubspace_iff, ← coordSumCLM_apply]
  exact hd_φ.unique hd_const

/-- **Relative-interior Kellogg uniqueness on the portfolio simplex** (lines 303–305):
for $N > 0$, if $G : \mathbb{R}^N \to \mathbb{R}^N$ maps the simplex $S$ continuously into $S$,
is $C^1$ on an open neighborhood $U \supseteq \mathring{S}$, has no tangent eigenvector with
eigenvalue $1$ on $\mathring{S}$, and has no fixed points on the relative boundary
$\partial S = S \setminus \mathring{S}$, then $G$ has a unique fixed point in $S$, and every fixed
point of $G$ in $S$ lies in $\mathring{S}$. -/
theorem existsUnique_fixedPoint_portfolioSimplex_kellogg {N : ℕ} (hN : 0 < N)
    {G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hG_maps : Set.MapsTo G (portfolioSimplex N) (portfolioSimplex N))
    (hG_cont : ContinuousOn G (portfolioSimplex N))
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU_open : IsOpen U)
    (hU_sub : interiorPortfolioSimplex N ⊆ U) (hG_diff : ContDiffOn ℝ 1 G U)
    (hG_eig : ∀ x ∈ interiorPortfolioSimplex N,
      ∀ w ∈ simplexTangentSubspace N, w ≠ 0 → fderiv ℝ G x w ≠ w)
    (hG_bdry : ∀ x ∈ boundaryPortfolioSimplex N, G x ≠ x) :
    (∃! x, x ∈ portfolioSimplex N ∧ Function.IsFixedPt G x) ∧
      ∀ x ∈ portfolioSimplex N, Function.IsFixedPt G x → x ∈ interiorPortfolioSimplex N := by
  let b := barycenterPortfolio N
  have hb : b ∈ interiorPortfolioSimplex N := barycenterPortfolio_mem_interiorPortfolioSimplex hN
  have hb_sum : ∑ i : Fin N, b.ofLp i = 1 := ((mem_interiorPortfolioSimplex_iff N b).mp hb).2
  let D := simplexRelOpen b
  let F := simplexPullbackMap b G
  have hF_maps : Set.MapsTo F (closure D) (closure D) := by
    intro v hv
    have hx : simplexChart b v ∈ portfolioSimplex N :=
      (simplexChart_mem_portfolioSimplex_iff hb v).mpr hv
    have hGx : G (simplexChart b v) ∈ portfolioSimplex N := hG_maps hx
    have hGx_sum : ∑ i : Fin N, (G (simplexChart b v)).ofLp i = 1 :=
      ((mem_portfolioSimplex_iff N (G (simplexChart b v))).mp hGx).2
    have hF_coe : (F v : EuclideanSpace ℝ (Fin N)) = G (simplexChart b v) - b :=
      simplexPullbackMap_coe_of_sum_eq_one hb_sum hGx_sum
    have hchart_F : simplexChart b (F v) = G (simplexChart b v) := by
      simp [simplexChart_def, hF_coe]
    rw [← simplexChart_mem_portfolioSimplex_iff hb, hchart_F]
    exact hGx
  have hF_cont : ContinuousOn F (closure D) := by
    have hG_chart : ContinuousOn (fun v ↦ G (simplexChart b v)) (closure D) :=
      hG_cont.comp (continuous_simplexChart b).continuousOn
        (bijOn_simplexChart_closure hb).mapsTo
    exact (simplexTangentProj N).continuous.continuousOn.comp
      (hG_chart.sub continuousOn_const) fun _ _ ↦ Set.mem_univ _
  have hF_diff : ContDiffOn ℝ 1 F D := by
    have hG_chart : ContDiffOn ℝ 1 (fun v ↦ G (simplexChart b v)) D :=
      hG_diff.comp (contDiff_simplexChart b).contDiffOn
        ((bijOn_simplexChart_interior hb).mapsTo.mono_right hU_sub)
    exact (simplexTangentProj N).contDiff.comp_contDiffOn (hG_chart.sub contDiffOn_const)
  have hF_eig : ∀ v ∈ D, ¬ Module.End.HasEigenvalue (fderiv ℝ F v).toLinearMap 1 := by
    intro v hv heig
    obtain ⟨w, hw_vec⟩ := heig.exists_hasEigenvector
    have hw_fix : fderiv ℝ F v w = w := by
      simpa using hw_vec.apply_eq_smul
    have hderiv := fderiv_simplexPullbackMap_apply hU_open hU_sub hG_diff hb_sum hG_maps hv w
    have hGw : fderiv ℝ G (simplexChart b v) w.1 = w.1 := by
      have h1 : (simplexTangentProj N (fderiv ℝ G (simplexChart b v) w.1) :
          EuclideanSpace ℝ (Fin N)) = w.1 := by
        rw [← hderiv.1, hw_fix]
      rwa [simplexTangentProj_coe_of_mem hderiv.2] at h1
    have hx_int : simplexChart b v ∈ interiorPortfolioSimplex N :=
      (bijOn_simplexChart_interior hb).mapsTo hv
    have hw1_ne : w.1 ≠ 0 := fun h0 ↦ hw_vec.2 (Subtype.ext h0)
    exact hG_eig (simplexChart b v) hx_int w.1 w.2 hw1_ne hGw
  have hF_bdry : ∀ v ∈ frontier D, F v ≠ v := by
    intro v hv hFv
    have hv_cl : v ∈ closure D := frontier_subset_closure hv
    have hx_mem : simplexChart b v ∈ portfolioSimplex N :=
      (simplexChart_mem_portfolioSimplex_iff hb v).mpr hv_cl
    have hGx_sum : ∑ i : Fin N, (G (simplexChart b v)).ofLp i = 1 :=
      ((mem_portfolioSimplex_iff N (G (simplexChart b v))).mp (hG_maps hx_mem)).2
    have hF_coe : (F v : EuclideanSpace ℝ (Fin N)) = G (simplexChart b v) - b :=
      simplexPullbackMap_coe_of_sum_eq_one hb_sum hGx_sum
    have hGx_fix : G (simplexChart b v) = simplexChart b v := by
      have h1 : (F v : EuclideanSpace ℝ (Fin N)) = v.1 := congrArg Subtype.val hFv
      rw [hF_coe] at h1
      calc
        G (simplexChart b v) = b + (G (simplexChart b v) - b) := by abel
        _ = b + v.1 := by rw [h1]
        _ = simplexChart b v := rfl
    have hx_bdry : simplexChart b v ∈ boundaryPortfolioSimplex N :=
      (bijOn_simplexChart_frontier hb).mapsTo hv
    exact hG_bdry (simplexChart b v) hx_bdry hGx_fix
  obtain ⟨⟨v_star, ⟨hv_cl, hv_fix⟩, hv_uniq⟩, hv_int⟩ :=
    kellogg_fixedPoint_uniqueness_finiteDimensional (isOpen_simplexRelOpen b)
      (isBounded_simplexRelOpen hb) (convex_simplexRelOpen b) (nonempty_simplexRelOpen hb)
      hF_maps hF_cont hF_diff hF_eig hF_bdry
  have hfix_iff : ∀ v ∈ closure D, Function.IsFixedPt F v ↔
      Function.IsFixedPt G (simplexChart b v) := by
    intro v hv
    have hx_mem : simplexChart b v ∈ portfolioSimplex N :=
      (simplexChart_mem_portfolioSimplex_iff hb v).mpr hv
    have hGx_sum : ∑ i : Fin N, (G (simplexChart b v)).ofLp i = 1 :=
      ((mem_portfolioSimplex_iff N (G (simplexChart b v))).mp (hG_maps hx_mem)).2
    have hF_coe : (F v : EuclideanSpace ℝ (Fin N)) = G (simplexChart b v) - b :=
      simplexPullbackMap_coe_of_sum_eq_one hb_sum hGx_sum
    constructor
    · intro hFv
      have h1 : (F v : EuclideanSpace ℝ (Fin N)) = v.1 := congrArg Subtype.val hFv
      rw [hF_coe] at h1
      change G (simplexChart b v) = simplexChart b v
      calc
        G (simplexChart b v) = b + (G (simplexChart b v) - b) := by abel
        _ = b + v.1 := by rw [h1]
        _ = simplexChart b v := rfl
    · intro hGv
      apply Subtype.ext
      rw [hF_coe]
      change G (simplexChart b v) = simplexChart b v at hGv
      rw [hGv, simplexChart_def]
      abel
  have hbij := bijOn_simplexChart_closure hb
  refine ⟨⟨simplexChart b v_star, ⟨hbij.mapsTo hv_cl, (hfix_iff v_star hv_cl).mp hv_fix⟩,
      fun x ⟨hx_mem, hx_fix⟩ ↦ ?_⟩, fun x hx_mem hx_fix ↦ ?_⟩
  · obtain ⟨v, hv_cl', rfl⟩ := hbij.surjOn hx_mem
    have hv_eq : v = v_star := hv_uniq v ⟨hv_cl', (hfix_iff v hv_cl').mpr hx_fix⟩
    rw [hv_eq]
  · obtain ⟨v, hv_cl', rfl⟩ := hbij.surjOn hx_mem
    have hv_mem_D : v ∈ D := hv_int v hv_cl' ((hfix_iff v hv_cl').mpr hx_fix)
    exact (bijOn_simplexChart_interior hb).mapsTo hv_mem_D

/-- Corollary of `existsUnique_fixedPoint_portfolioSimplex_kellogg` when $1$ is not an eigenvalue
of $G'(\mathbf{x})$ on the whole ambient space $\mathbb{R}^N$ for every
$\mathbf{x} \in \mathring{S}$. -/
theorem existsUnique_fixedPoint_portfolioSimplex_kellogg_of_not_hasEigenvalue {N : ℕ} (hN : 0 < N)
    {G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hG_maps : Set.MapsTo G (portfolioSimplex N) (portfolioSimplex N))
    (hG_cont : ContinuousOn G (portfolioSimplex N))
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU_open : IsOpen U)
    (hU_sub : interiorPortfolioSimplex N ⊆ U) (hG_diff : ContDiffOn ℝ 1 G U)
    (hG_eig : ∀ x ∈ interiorPortfolioSimplex N,
      ¬ Module.End.HasEigenvalue (fderiv ℝ G x).toLinearMap 1)
    (hG_bdry : ∀ x ∈ boundaryPortfolioSimplex N, G x ≠ x) :
    (∃! x, x ∈ portfolioSimplex N ∧ Function.IsFixedPt G x) ∧
      ∀ x ∈ portfolioSimplex N, Function.IsFixedPt G x → x ∈ interiorPortfolioSimplex N := by
  refine existsUnique_fixedPoint_portfolioSimplex_kellogg hN hG_maps hG_cont hU_open hU_sub
    hG_diff (fun x hx w _ hw0 hGw ↦ ?_) hG_bdry
  exact hG_eig x hx (Module.End.hasEigenvalue_of_hasEigenvector
    (Module.End.hasEigenvector_iff.mpr ⟨by simpa [Module.End.mem_eigenspace_iff] using hGw, hw0⟩))

/-- If $\mathrm{RC}^\rho$ and $k$ are continuous on $A \subseteq \mathbb{R}^N$, then the
fixed-point operator $G(\mathbf{x}) = \mathbf{x} - k(\mathbf{x})\Delta(\mathbf{x})$ is continuous
on $A$ (Subsection 2.3, line 307). -/
theorem continuousOn_fixedPointOpMinus {N : ℕ}
    {RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {k : EuclideanSpace ℝ (Fin N) → ℝ} {A : Set (EuclideanSpace ℝ (Fin N))}
    (hRC_cont : ContinuousOn RC A) (hk_cont : ContinuousOn k A)
    (xb : EuclideanSpace ℝ (Fin N)) :
    ContinuousOn (fixedPointOpMinus RC xb k) A := by
  have heq : fixedPointOpMinus RC xb k = fun x ↦ x - k x • riskDelta RC xb x := by
    funext x
    rw [fixedPointOpMinus_def]
  rw [heq]
  exact continuousOn_id.sub (hk_cont.smul (continuousOn_riskDelta hRC_cont xb))

/-- Every function $k : \mathbb{R}^N \to \mathbb{R}$ that is continuous on the compact portfolio
simplex $S$ is bounded on $S$ (Subsection 2.3, line 307), proved via `IsCompact.bddAbove_image`.
-/
theorem exists_bound_abs_on_portfolioSimplex {N : ℕ}
    {k : EuclideanSpace ℝ (Fin N) → ℝ} (hk_cont : ContinuousOn k (portfolioSimplex N)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ portfolioSimplex N, |k x| ≤ K := by
  obtain ⟨K₀, hK₀⟩ := (isCompact_portfolioSimplex N).bddAbove_image hk_cont.abs
  refine ⟨max K₀ 0, le_max_right K₀ 0, fun x hx ↦ ?_⟩
  exact (hK₀ ⟨x, hx, rfl⟩).trans (le_max_left K₀ 0)

/-- Equation (5) (`\label{fixed_risk}`, lines 288–291): every risk budgeting portfolio
$\mathbf{x}^*$ is a fixed point of $G(\mathbf{x}) = \mathbf{x} - k(\mathbf{x})\Delta(\mathbf{x})$.
-/
theorem isFixedPt_fixedPointOpMinus_of_isRiskBudgetingPortfolio {N : ℕ}
    {RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {xb x : EuclideanSpace ℝ (Fin N)} (k : EuclideanSpace ℝ (Fin N) → ℝ)
    (hx : IsRiskBudgetingPortfolio RC xb x) :
    Function.IsFixedPt (fixedPointOpMinus RC xb k) x :=
  isFixedPt_fixedPointOpMinus_of_riskDelta RC xb k
    ((isRiskBudgetingPortfolio_iff_riskDelta_eq_zero RC xb x).mp hx).2

/-- Equivalence between risk budgeting portfolios and fixed points of $G$ in $S$ whenever
$k(\mathbf{x}) \ne 0$ on $S$ (lines 312–313). -/
theorem isRiskBudgetingPortfolio_iff_isFixedPt_fixedPointOpMinus {N : ℕ}
    {RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {xb x : EuclideanSpace ℝ (Fin N)} {k : EuclideanSpace ℝ (Fin N) → ℝ}
    (hk : x ∈ portfolioSimplex N → k x ≠ 0) :
    IsRiskBudgetingPortfolio RC xb x ↔
      x ∈ portfolioSimplex N ∧ Function.IsFixedPt (fixedPointOpMinus RC xb k) x := by
  rw [isRiskBudgetingPortfolio_iff_riskDelta_eq_zero]
  constructor
  · rintro ⟨hx, hΔ⟩
    exact ⟨hx, isFixedPt_fixedPointOpMinus_of_riskDelta RC xb k hΔ⟩
  · rintro ⟨hx, hfix⟩
    exact ⟨hx, (isFixedPt_fixedPointOpMinus_iff RC xb (hk hx)).mp hfix⟩

/-- If $\mathbf{x}^b \in \mathring{S}$, $\mathbf{1}^t \mathrm{RC}^\rho(\mathbf{x}) > 0$, some
coordinate satisfies $\mathrm{RC}^\rho_i(\mathbf{x}) \le 0$, and $k(\mathbf{x}) \ne 0$, then
$\mathbf{x}$ cannot be a fixed point of
$G(\mathbf{x}) = \mathbf{x} - k(\mathbf{x})\Delta(\mathbf{x})$. -/
theorem ne_fixedPointOpMinus_of_sum_rc_pos_of_rc_nonpos {N : ℕ}
    {RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {xb x : EuclideanSpace ℝ (Fin N)} {k : EuclideanSpace ℝ (Fin N) → ℝ}
    (hxb : xb ∈ interiorPortfolioSimplex N) (htot : 0 < ∑ i : Fin N, (RC x).ofLp i)
    (hnonpos : ∃ i : Fin N, (RC x).ofLp i ≤ 0) (hk : k x ≠ 0) :
    fixedPointOpMinus RC xb k x ≠ x := by
  intro hfix
  obtain ⟨i, hi⟩ := hnonpos
  have hΔ0 : riskDelta RC xb x = 0 := (isFixedPt_fixedPointOpMinus_iff RC xb hk).mp hfix
  have hpos := rc_pos_of_riskDelta_eq_zero hxb hΔ0 htot i
  linarith

/-- **Main convergence and uniqueness theorem of Subsection 2.3 (lines 307–313)**:
under continuity of $\mathrm{RC}^\rho$, $k_G$, and $k$ on $S$, $k_G(\mathbf{x}) \ne 0$ on $S$,
simplex self-mapping and Kellogg conditions (1)–(2) for $G = \mathrm{fixedPointOpMinus}(k_G)$,
and contraction condition (3) $\|\Delta(\mathbf{x}_{n+1})\|_2 \le L\|\Delta(\mathbf{x}_n)\|_2$
($0 \le L < 1$) for iterates $\mathbf{x}_n \in S$ driven by $k$:
1. $G$ is continuous on $S$ and $k$ is bounded on $S$;
2. $G$ has a unique fixed point $\mathbf{x}^* \in S$, which lies in $\mathring{S}$ and is the
   unique risk budgeting portfolio in $S$;
3. $\Delta(\mathbf{x}_n) \to \mathbf{0}$, $k(\mathbf{x}_n)\Delta(\mathbf{x}_n) \to \mathbf{0}$,
   and $\lim_{n \to \infty} \mathbf{x}_n = \mathbf{x}^*$. -/
theorem tendsto_rbIterate_unique_riskBudgetingPortfolio_kellogg {N : ℕ} (hN : 0 < N)
    {RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {xb x₀ : EuclideanSpace ℝ (Fin N)}
    {kG k : EuclideanSpace ℝ (Fin N) → ℝ}
    (hRC_cont : ContinuousOn RC (portfolioSimplex N))
    (hkG_cont : ContinuousOn kG (portfolioSimplex N))
    (hk_cont : ContinuousOn k (portfolioSimplex N))
    (hkG_ne : ∀ x ∈ portfolioSimplex N, kG x ≠ 0)
    (hG_maps : Set.MapsTo (fixedPointOpMinus RC xb kG) (portfolioSimplex N) (portfolioSimplex N))
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU_open : IsOpen U)
    (hU_sub : interiorPortfolioSimplex N ⊆ U)
    (hG_diff : ContDiffOn ℝ 1 (fixedPointOpMinus RC xb kG) U)
    (hG_eig : ∀ x ∈ interiorPortfolioSimplex N,
      ∀ w ∈ simplexTangentSubspace N, w ≠ 0 →
        fderiv ℝ (fixedPointOpMinus RC xb kG) x w ≠ w)
    (hG_bdry : ∀ x ∈ boundaryPortfolioSimplex N, fixedPointOpMinus RC xb kG x ≠ x)
    (hx_mem : ∀ n : ℕ, rbIterate RC xb k x₀ n ∈ portfolioSimplex N)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hstep : ∀ n : ℕ,
      ‖riskDelta RC xb (rbIterate RC xb k x₀ (n + 1))‖ ≤
        L * ‖riskDelta RC xb (rbIterate RC xb k x₀ n)‖) :
    ContinuousOn (fixedPointOpMinus RC xb kG) (portfolioSimplex N) ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ portfolioSimplex N, |k x| ≤ K) ∧
      (∃ x_star : EuclideanSpace ℝ (Fin N),
        x_star ∈ interiorPortfolioSimplex N ∧
        IsRiskBudgetingPortfolio RC xb x_star ∧
        Function.IsFixedPt (fixedPointOpMinus RC xb kG) x_star ∧
        (∀ y : EuclideanSpace ℝ (Fin N), IsRiskBudgetingPortfolio RC xb y → y = x_star) ∧
        (∀ y ∈ portfolioSimplex N,
          Function.IsFixedPt (fixedPointOpMinus RC xb kG) y → y = x_star) ∧
        Tendsto (fun n ↦ riskDelta RC xb (rbIterate RC xb k x₀ n)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ k (rbIterate RC xb k x₀ n) •
          riskDelta RC xb (rbIterate RC xb k x₀ n)) atTop (𝓝 0) ∧
        Tendsto (rbIterate RC xb k x₀) atTop (𝓝 x_star)) := by
  have hG_cont : ContinuousOn (fixedPointOpMinus RC xb kG) (portfolioSimplex N) :=
    continuousOn_fixedPointOpMinus hRC_cont hkG_cont xb
  obtain ⟨K, hK₀, hK_bdd⟩ := exists_bound_abs_on_portfolioSimplex hk_cont
  obtain ⟨⟨x_star, ⟨hx_star_S, hx_star_fix⟩, hx_star_uniq⟩, hx_star_int⟩ :=
    existsUnique_fixedPoint_portfolioSimplex_kellogg hN hG_maps hG_cont hU_open hU_sub hG_diff
      hG_eig hG_bdry
  have hx_star_mem_int : x_star ∈ interiorPortfolioSimplex N :=
    hx_star_int x_star hx_star_S hx_star_fix
  have hx_star_rb : IsRiskBudgetingPortfolio RC xb x_star :=
    (isRiskBudgetingPortfolio_iff_isFixedPt_fixedPointOpMinus
      (fun hx ↦ hkG_ne x_star hx)).mpr ⟨hx_star_S, hx_star_fix⟩
  let xseq : ℕ → EuclideanSpace ℝ (Fin N) := rbIterate RC xb k x₀
  have h_conv : Tendsto (fun n ↦ riskDelta RC xb (xseq n)) atTop (𝓝 0) ∧ CauchySeq xseq :=
    tendsto_riskDelta_zero_and_cauchySeq (fun n ↦ rbIterate_succ RC xb k x₀ n) hL₀ hL₁ hK₀ hstep
      fun n ↦ hK_bdd (xseq n) (hx_mem n)
  have hkΔ_lim : Tendsto (fun n ↦ k (xseq n) • riskDelta RC xb (xseq n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (f := fun n ↦ ‖k (xseq n) • riskDelta RC xb (xseq n)‖)
      (g := fun n ↦ K * ‖riskDelta RC xb (xseq n)‖) (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hK_bdd (xseq n) (hx_mem n)) (norm_nonneg _)
    · simpa using (tendsto_zero_iff_norm_tendsto_zero.mp h_conv.1).const_mul K
  obtain ⟨x_tilde, hx_tilde_lim⟩ := cauchySeq_tendsto_of_complete h_conv.2
  have hx_tilde_S : x_tilde ∈ portfolioSimplex N :=
    (isClosed_portfolioSimplex N).mem_of_tendsto hx_tilde_lim (Eventually.of_forall hx_mem)
  have hx_tilde_within : Tendsto xseq atTop (𝓝[portfolioSimplex N] x_tilde) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within xseq hx_tilde_lim
      (Eventually.of_forall hx_mem)
  have hΔ_cont : ContinuousOn (riskDelta RC xb) (portfolioSimplex N) :=
    continuousOn_riskDelta hRC_cont xb
  have hΔ_tilde : riskDelta RC xb x_tilde = 0 :=
    tendsto_nhds_unique ((hΔ_cont.continuousWithinAt hx_tilde_S).tendsto.comp hx_tilde_within)
      h_conv.1
  have hx_tilde_fix : Function.IsFixedPt (fixedPointOpMinus RC xb kG) x_tilde :=
    isFixedPt_fixedPointOpMinus_of_riskDelta RC xb kG hΔ_tilde
  have hx_tilde_eq : x_tilde = x_star := hx_star_uniq x_tilde ⟨hx_tilde_S, hx_tilde_fix⟩
  refine ⟨hG_cont, ⟨K, hK₀, hK_bdd⟩, x_star, hx_star_mem_int, hx_star_rb, hx_star_fix, ?_,
    fun y hy_S hy_fix ↦ hx_star_uniq y ⟨hy_S, hy_fix⟩, h_conv.1, hkΔ_lim,
    hx_tilde_eq ▸ hx_tilde_lim⟩
  intro y hy_rb
  obtain ⟨hy_S, hy_fix⟩ :=
    (isRiskBudgetingPortfolio_iff_isFixedPt_fixedPointOpMinus
      (fun hy ↦ hkG_ne y hy)).mp hy_rb
  exact hx_star_uniq y ⟨hy_S, hy_fix⟩

/-- Specialization of `tendsto_rbIterate_unique_riskBudgetingPortfolio_kellogg` when the same
multiplier function $k$ is used in both $G = \mathrm{fixedPointOpMinus}$ and `rbIterate`. -/
theorem tendsto_rbIterate_unique_riskBudgetingPortfolio_kellogg_of_eq {N : ℕ} (hN : 0 < N)
    {RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {xb x₀ : EuclideanSpace ℝ (Fin N)}
    {k : EuclideanSpace ℝ (Fin N) → ℝ}
    (hRC_cont : ContinuousOn RC (portfolioSimplex N))
    (hk_cont : ContinuousOn k (portfolioSimplex N))
    (hk_ne : ∀ x ∈ portfolioSimplex N, k x ≠ 0)
    (hG_maps : Set.MapsTo (fixedPointOpMinus RC xb k) (portfolioSimplex N) (portfolioSimplex N))
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU_open : IsOpen U)
    (hU_sub : interiorPortfolioSimplex N ⊆ U)
    (hG_diff : ContDiffOn ℝ 1 (fixedPointOpMinus RC xb k) U)
    (hG_eig : ∀ x ∈ interiorPortfolioSimplex N,
      ∀ w ∈ simplexTangentSubspace N, w ≠ 0 →
        fderiv ℝ (fixedPointOpMinus RC xb k) x w ≠ w)
    (hG_bdry : ∀ x ∈ boundaryPortfolioSimplex N, fixedPointOpMinus RC xb k x ≠ x)
    (hx_mem : ∀ n : ℕ, rbIterate RC xb k x₀ n ∈ portfolioSimplex N)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hstep : ∀ n : ℕ,
      ‖riskDelta RC xb (rbIterate RC xb k x₀ (n + 1))‖ ≤
        L * ‖riskDelta RC xb (rbIterate RC xb k x₀ n)‖) :
    ContinuousOn (fixedPointOpMinus RC xb k) (portfolioSimplex N) ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ portfolioSimplex N, |k x| ≤ K) ∧
      (∃ x_star : EuclideanSpace ℝ (Fin N),
        x_star ∈ interiorPortfolioSimplex N ∧
        IsRiskBudgetingPortfolio RC xb x_star ∧
        Function.IsFixedPt (fixedPointOpMinus RC xb k) x_star ∧
        (∀ y : EuclideanSpace ℝ (Fin N), IsRiskBudgetingPortfolio RC xb y → y = x_star) ∧
        (∀ y ∈ portfolioSimplex N,
          Function.IsFixedPt (fixedPointOpMinus RC xb k) y → y = x_star) ∧
        Tendsto (fun n ↦ riskDelta RC xb (rbIterate RC xb k x₀ n)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ k (rbIterate RC xb k x₀ n) •
          riskDelta RC xb (rbIterate RC xb k x₀ n)) atTop (𝓝 0) ∧
        Tendsto (rbIterate RC xb k x₀) atTop (𝓝 x_star)) :=
  tendsto_rbIterate_unique_riskBudgetingPortfolio_kellogg hN hRC_cont hk_cont hk_cont hk_ne
    hG_maps hU_open hU_sub hG_diff hG_eig hG_bdry hx_mem hL₀ hL₁ hstep

/-- Specialization of `tendsto_rbIterate_unique_riskBudgetingPortfolio_kellogg` to
$G = \mathrm{fixedPointOpPlus} = \mathbf{x} + k(\mathbf{x})\Delta(\mathbf{x})$ (Remark 4,
line 358: $\mathbf{x}_{n+1} = G(\mathbf{x}_n)$). -/
theorem tendsto_rbIterate_unique_riskBudgetingPortfolio_kellogg_plus {N : ℕ} (hN : 0 < N)
    {RC : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {xb x₀ : EuclideanSpace ℝ (Fin N)}
    {k : EuclideanSpace ℝ (Fin N) → ℝ}
    (hRC_cont : ContinuousOn RC (portfolioSimplex N))
    (hk_cont : ContinuousOn k (portfolioSimplex N))
    (hk_ne : ∀ x ∈ portfolioSimplex N, k x ≠ 0)
    (hG_maps : Set.MapsTo (fixedPointOpPlus RC xb k) (portfolioSimplex N) (portfolioSimplex N))
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU_open : IsOpen U)
    (hU_sub : interiorPortfolioSimplex N ⊆ U)
    (hG_diff : ContDiffOn ℝ 1 (fixedPointOpPlus RC xb k) U)
    (hG_eig : ∀ x ∈ interiorPortfolioSimplex N,
      ∀ w ∈ simplexTangentSubspace N, w ≠ 0 →
        fderiv ℝ (fixedPointOpPlus RC xb k) x w ≠ w)
    (hG_bdry : ∀ x ∈ boundaryPortfolioSimplex N, fixedPointOpPlus RC xb k x ≠ x)
    (hx_mem : ∀ n : ℕ, rbIterate RC xb k x₀ n ∈ portfolioSimplex N)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hstep : ∀ n : ℕ,
      ‖riskDelta RC xb (rbIterate RC xb k x₀ (n + 1))‖ ≤
        L * ‖riskDelta RC xb (rbIterate RC xb k x₀ n)‖) :
    ContinuousOn (fixedPointOpPlus RC xb k) (portfolioSimplex N) ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ portfolioSimplex N, |k x| ≤ K) ∧
      (∃ x_star : EuclideanSpace ℝ (Fin N),
        x_star ∈ interiorPortfolioSimplex N ∧
        IsRiskBudgetingPortfolio RC xb x_star ∧
        Function.IsFixedPt (fixedPointOpPlus RC xb k) x_star ∧
        (∀ y : EuclideanSpace ℝ (Fin N), IsRiskBudgetingPortfolio RC xb y → y = x_star) ∧
        (∀ y ∈ portfolioSimplex N, Function.IsFixedPt (fixedPointOpPlus RC xb k) y → y = x_star) ∧
        Tendsto (fun n ↦ riskDelta RC xb (rbIterate RC xb k x₀ n)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ k (rbIterate RC xb k x₀ n) •
          riskDelta RC xb (rbIterate RC xb k x₀ n)) atTop (𝓝 0) ∧
        Tendsto (rbIterate RC xb k x₀) atTop (𝓝 x_star)) := by
  have hplus_eq : fixedPointOpPlus RC xb k = fixedPointOpMinus RC xb (-k) := by
    funext x
    rw [fixedPointOpPlus_def, fixedPointOpMinus_def]
    simp [sub_neg_eq_add]
  rw [hplus_eq] at hG_maps hG_diff hG_eig hG_bdry ⊢
  exact tendsto_rbIterate_unique_riskBudgetingPortfolio_kellogg hN hRC_cont hk_cont.neg
    hk_cont (fun x hx ↦ neg_ne_zero.mpr (hk_ne x hx)) hG_maps hU_open hU_sub hG_diff hG_eig
    hG_bdry hx_mem hL₀ hL₁ hstep

end SimplexKellogg

section NonVacuity

/-- Concrete non-vacuity check on $N = 2$ assets with $\mathrm{RC}(\mathbf{x}) = \mathbf{x}$,
risk budget $\mathbf{x}^b = (1/3, 2/3) \in \mathring{S}$, $G(\mathbf{x}) = \mathbf{x} -
\frac{1}{2}\Delta(\mathbf{x})$, and iterative sequence $\mathbf{x}_{n+1} = \mathbf{x}_n -
\frac{1}{2}\Delta(\mathbf{x}_n)$ from $\mathbf{x}_0 = (1, 0) \in S$: every hypothesis of
`existsUnique_fixedPoint_portfolioSimplex_kellogg` and
`tendsto_rbIterate_unique_riskBudgetingPortfolio_kellogg` holds jointly, and $\mathbf{x}_n \to
\mathbf{x}^b$. -/
theorem nonvacuity_kellogg_two_assets :
    let xb : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 3, 2 / 3]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let kG : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1 / 2
    let k : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ -1 / 2
    (∃! x, x ∈ portfolioSimplex 2 ∧ Function.IsFixedPt (fixedPointOpMinus id xb kG) x) ∧
      (∀ x ∈ portfolioSimplex 2,
        Function.IsFixedPt (fixedPointOpMinus id xb kG) x → x ∈ interiorPortfolioSimplex 2) ∧
      Tendsto (rbIterate id xb k x₀) atTop (𝓝 xb) := by
  intro xb x₀ kG k
  have hxb_int : xb ∈ interiorPortfolioSimplex 2 := by
    rw [mem_interiorPortfolioSimplex_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [xb], ?_⟩
    simp [xb, Fin.sum_univ_two]
    norm_num
  have hxb_S : xb ∈ portfolioSimplex 2 := interiorPortfolioSimplex_subset 2 hxb_int
  have hxb_sum : ∑ i : Fin 2, xb.ofLp i = 1 :=
    ((mem_interiorPortfolioSimplex_iff 2 xb).mp hxb_int).2
  have hx₀_S : x₀ ∈ portfolioSimplex 2 := by
    rw [mem_portfolioSimplex_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [x₀], ?_⟩
    simp [x₀, Fin.sum_univ_two]
  have hx₀_sum : ∑ i : Fin 2, x₀.ofLp i = 1 := ((mem_portfolioSimplex_iff 2 x₀).mp hx₀_S).2
  let L_G : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
      ((1 / 2 : ℝ) • coordSumCLM 2).smulRight xb
  have hG_eq : fixedPointOpMinus id xb kG = L_G := by
    funext x
    ext i
    simp [fixedPointOpMinus_apply, riskDelta_apply, kG, L_G, coordSumCLM_apply]
    ring
  have hG_on_sum {x : EuclideanSpace ℝ (Fin 2)} (hx : ∑ i : Fin 2, x.ofLp i = 1) :
      fixedPointOpMinus id xb kG x = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • xb := by
    ext i
    simp [fixedPointOpMinus_apply, riskDelta_apply, kG, hx]
    ring
  have hG_maps :
      Set.MapsTo (fixedPointOpMinus id xb kG) (portfolioSimplex 2) (portfolioSimplex 2) := by
    intro x hx
    have hx_sum : ∑ i : Fin 2, x.ofLp i = 1 := ((mem_portfolioSimplex_iff 2 x).mp hx).2
    rw [hG_on_sum hx_sum]
    exact convex_portfolioSimplex 2 hx hxb_S (by norm_num) (by norm_num) (by norm_num)
  have hG_diff : ContDiffOn ℝ 1 (fixedPointOpMinus id xb kG) Set.univ := by
    rw [hG_eq]
    exact L_G.contDiff.contDiffOn
  have hG_eig : ∀ x ∈ interiorPortfolioSimplex 2,
      ∀ w ∈ simplexTangentSubspace 2, w ≠ 0 → fderiv ℝ (fixedPointOpMinus id xb kG) x w ≠ w := by
    intro x _ w hw hw0
    have hderiv : fderiv ℝ (fixedPointOpMinus id xb kG) x = L_G := by
      rw [hG_eq]
      exact L_G.hasFDerivAt.fderiv
    have hw_sum : ∑ i : Fin 2, w.ofLp i = 0 := (mem_simplexTangentSubspace_iff w).mp hw
    have hLGw : L_G w = (1 / 2 : ℝ) • w := by
      simp [L_G, coordSumCLM_apply, hw_sum]
    rw [hderiv, hLGw]
    intro hhalf
    have hzero : (1 / 2 : ℝ) • w = 0 := by
      have h1 : w - (1 / 2 : ℝ) • w = 0 := sub_eq_zero.mpr hhalf.symm
      rwa [show w - (1 / 2 : ℝ) • w = (1 / 2 : ℝ) • w by
        ext i; simp; ring] at h1
    rcases smul_eq_zero.mp hzero with h12 | hw_eq
    · norm_num at h12
    · exact hw0 hw_eq
  have hG_bdry : ∀ x ∈ boundaryPortfolioSimplex 2, fixedPointOpMinus id xb kG x ≠ x := by
    intro x hx hfix
    have hx_S : x ∈ portfolioSimplex 2 := ((mem_boundaryPortfolioSimplex_iff 2 x).mp hx).1
    have hx_sum : ∑ i : Fin 2, x.ofLp i = 1 := ((mem_portfolioSimplex_iff 2 x).mp hx_S).2
    rw [hG_on_sum hx_sum] at hfix
    have hxb_eq : x = xb := by
      ext i
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp i) hfix
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hi
      linarith
    obtain ⟨_, i, hi0⟩ := (mem_boundaryPortfolioSimplex_iff 2 x).mp hx
    have hpos := ((mem_interiorPortfolioSimplex_iff 2 xb).mp hxb_int).1 i
    rw [← hxb_eq] at hpos
    linarith
  have hplus_eq_G (x : EuclideanSpace ℝ (Fin 2)) :
      fixedPointOpPlus id xb k x = fixedPointOpMinus id xb kG x := by
    ext i
    simp [fixedPointOpPlus_apply, fixedPointOpMinus_apply, k, kG]
    ring
  have hx_mem : ∀ n : ℕ, rbIterate id xb k x₀ n ∈ portfolioSimplex 2 := by
    intro n
    induction n with
    | zero =>
      rw [rbIterate_zero]
      exact hx₀_S
    | succ n ih =>
      rw [rbIterate_succ, ← fixedPointOpPlus_def, hplus_eq_G]
      exact hG_maps ih
  have hstep : ∀ n : ℕ, ‖riskDelta id xb (rbIterate id xb k x₀ (n + 1))‖ ≤
      (1 / 2 : ℝ) * ‖riskDelta id xb (rbIterate id xb k x₀ n)‖ := by
    intro n
    have hsum_n := sum_rbIterate_eq_one id hxb_sum hx₀_sum k n
    have hΔ_eq : riskDelta id xb (rbIterate id xb k x₀ (n + 1)) =
        (1 / 2 : ℝ) • riskDelta id xb (rbIterate id xb k x₀ n) := by
      rw [Fin.sum_univ_two] at hsum_n
      ext i
      fin_cases i <;> simp [rbIterate_succ, riskDelta_apply, xb, k, Fin.sum_univ_two] <;>
        linarith
    rw [hΔ_eq, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have huniq := existsUnique_fixedPoint_portfolioSimplex_kellogg (by norm_num : 0 < 2) hG_maps
    (continuousOn_fixedPointOpMinus continuous_id.continuousOn continuousOn_const xb)
    isOpen_univ (Set.subset_univ _) hG_diff hG_eig hG_bdry
  obtain ⟨_, _, x_star, _, hx_star_rb, _, hx_star_uniq_rb, _, _, _, hlim⟩ :=
    tendsto_rbIterate_unique_riskBudgetingPortfolio_kellogg (by norm_num : 0 < 2)
      continuous_id.continuousOn continuousOn_const continuousOn_const
      (fun _ _ ↦ by norm_num [kG]) hG_maps isOpen_univ (Set.subset_univ _) hG_diff hG_eig
      hG_bdry hx_mem (by norm_num) (by norm_num) hstep
  have hxb_rb : IsRiskBudgetingPortfolio id xb xb := by
    rw [isRiskBudgetingPortfolio_iff]
    refine ⟨hxb_S, ?_⟩
    ext i
    fin_cases i <;> (simp [xb, Fin.sum_univ_two]; norm_num)
  have hxb_eq : xb = x_star := hx_star_uniq_rb xb hxb_rb
  exact ⟨huniq.1, huniq.2, hxb_eq ▸ hlim⟩

end NonVacuity

end Papers.arxiv_2603_15511
