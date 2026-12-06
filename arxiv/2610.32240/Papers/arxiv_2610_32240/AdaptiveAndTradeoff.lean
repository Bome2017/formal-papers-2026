module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismat Beg, Muhammad Aslam Javed, "Nadler
   Theorem on Generalized Metric Spaces with Weighted Graphs", arXiv:2610.32240,
   https://arxiv.org/abs/2610.32240. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32240.FixedPoint

/-!
# Exact Selection, Grade-Adaptive Convergence Rate, Threshold Trade-Off, and Non-Uniqueness

This module formalizes the remaining theoretical results of Section 3 (`Beg.tex:178-430`) of Beg and
Javed (`arXiv:2610.32240v1`):

1. **Exact selection on compact sets and single-threshold envelope (Remark 3.6, `Beg.tex:268-274`;
   Eq. (12), `Beg.tex:270`)**: attainment of $d(a, B)$ on compact sets when $d(a, \cdot)$ is lower
   semicontinuous, automatic lower semicontinuity for metric spaces, `BMetric.sqDist`, and discrete
   spaces, construction of the exact-selection orbit `exactOrbit` for compact-valued graded
   contractions, the single-threshold geometric decay bound $d(x_n, x_{n+1}) \le \lambda_\alpha^n
   d(x_0, x_1)$, and counterexamples without lower semicontinuity
   (`exists_isCompact_not_attained_ptSetDist`, `exists_compact_gradedContraction_no_exactStep`).
2. **Grade-adaptive convergence rate (Proposition 3.9, `Beg.tex:338-348`; Eq. (13),
   `Beg.tex:344`)**:
   monotonicity of edge grades $g_k = w(x_{k-1}, x_k) \ge \alpha$ along exact-selection orbits,
   the sharpened product estimate
   $d(x_n, x_{n+1}) \le \bigl(\prod_{k=1}^n \lambda_{g_k}\bigr) d(x_0, x_1)$ and
   $\bigl(\prod_{k=1}^n \lambda_{g_k}\bigr) d(x_0, x_1) \le \lambda_\alpha^n d(x_0, x_1)$,
   strictness whenever some $g_k$ has $\lambda_{g_k} < \lambda_\alpha$ (`prod_grade_lt_pow` and,
   under $d(x_0, x_1) > 0$, `prod_grade_mul_lt_pow_mul`), and finite-step termination at the limit
   when $\lambda_{g_k} = 0$.
3. **Threshold trade-off (Proposition 3.11, `Beg.tex:368-379`; Eqs. (14)–(15), `Beg.tex:360-366`)**:
   antitonicity of the admissible initial set $X_F^\alpha$, improvement of the guaranteed rate
   interval $(\lambda_\alpha, 1/M)$ as $\alpha$ increases, and optimality of
   $\alpha^\ast(x_0) = \sup \mathcal{A}(x_0)$ whenever $\alpha^\ast(x_0) \in \mathcal{A}(x_0)$.
4. **Non-uniqueness of fixed points (Proposition 3.12, `Beg.tex:416-430`)**: construction of a
   generalized metric space with $M = 1$, a connected weighted digraph with $N(1) < \infty$, and a
   non-constant graded set-valued contraction with $\lambda_1 > 0$ possessing two distinct fixed
   points.

## Main declarations

- `exists_dist_eq_ptSetDist_of_isCompact`, `exists_dist_le_excess_of_isCompact`,
  `lowerSemicontinuous_dist_left`, `lowerSemicontinuous_sqDist_left`,
  `lowerSemicontinuous_of_discreteTopology`, `exists_isCompact_not_attained_ptSetDist`,
  `exists_compact_gradedContraction_no_exactStep`
- `exactOrbit`, `exactOrbit_zero`, `exactOrbit_one`, `exactOrbit_mem`,
  `exactOrbit_succ_mem_image`, `exactOrbit_levelCut_adj`, `exactOrbit_grade_mono`,
  `dist_exactOrbit_succ_le_excess`, `dist_exactOrbit_succ_le_grade_mul`,
  `dist_exactOrbit_succ_le_pow_mul`
- `dist_orbit_succ_le_prod_grade`, `dist_exactOrbit_succ_le_prod_grade`,
  `prod_grade_lt_pow`, `prod_grade_mul_lt_pow_mul`,
  `exactOrbit_eventually_eq_of_grade_rate_eq_zero`
- `admissibleInitSet`, `admissibleInitSet_anti`, `admissibleThresholds`, `optimalThreshold`,
  `exists_fixedPt_and_rate_of_mem_admissibleThresholds`, `optimalThreshold_spec`
- `exists_nonunique_fixedPt_of_isGradedContraction`

## Source correspondence

- `Beg.tex`, Section 3 (`Beg.tex:178-430`):
  - Remark 3.6 (`Beg.tex:268-274`), Eq. (12) (`Beg.tex:270`):
    `exists_dist_eq_ptSetDist_of_isCompact`, `exists_dist_le_excess_of_isCompact`,
    `lowerSemicontinuous_dist_left`, `lowerSemicontinuous_sqDist_left`,
    `lowerSemicontinuous_of_discreteTopology`, `exists_isCompact_not_attained_ptSetDist`,
    `exists_compact_gradedContraction_no_exactStep`, `exactOrbit`, `exactOrbit_zero`,
    `exactOrbit_one`, `exactOrbit_mem`, `exactOrbit_succ_mem_image`, `exactOrbit_levelCut_adj`,
    `exactOrbit_grade_mono`, `dist_exactOrbit_succ_le_excess`,
    `dist_exactOrbit_succ_le_grade_mul`, `dist_exactOrbit_succ_le_pow_mul`.
  - Proposition 3.9 (`Beg.tex:338-348`), Eq. (13) (`Beg.tex:344`):
    `dist_orbit_succ_le_prod_grade`, `dist_exactOrbit_succ_le_prod_grade`, `prod_grade_lt_pow`,
    `prod_grade_mul_lt_pow_mul`, `exactOrbit_eventually_eq_of_grade_rate_eq_zero`.
  - Proposition 3.11 (`Beg.tex:368-379`), Eqs. (14)–(15) (`Beg.tex:360-366`):
    `admissibleInitSet`, `admissibleInitSet_def`, `mem_admissibleInitSet_iff`,
    `admissibleInitSet_anti`, `admissibleThresholds`, `admissibleThresholds_def`,
    `mem_admissibleThresholds_iff`, `optimalThreshold`, `optimalThreshold_def`,
    `IsGradedContraction.rateInterval_mono`,
    `exists_fixedPt_and_rate_of_mem_admissibleThresholds`, `optimalThreshold_spec`.
  - Proposition 3.12 (`Beg.tex:416-430`): `exists_nonunique_fixedPt_of_isGradedContraction`.

## Formalization Notes

- In `Beg.tex` (line 269, and line 339), Remark 3.6 and Proposition 3.9 deduce attainment of
  $\inf_{b \in F(y)} d(a, b)$ from compactness of $F(y)$ in $(X, d_1)$ without explicitly noting
  lower semicontinuity of $b \mapsto d(a, b)$ in $(X, d_1)$ (which holds automatically in all
  metric spaces, all $d(x, y) = |x - y|^2$ spaces, and all discrete spaces:
  `lowerSemicontinuous_dist_left`, `lowerSemicontinuous_sqDist_left`,
  `lowerSemicontinuous_of_discreteTopology`), and in line 347 state strictness of
  $\bigl(\prod_{k=1}^n \lambda_{g_k}\bigr) a_1 < \lambda_\alpha^n a_1$ whenever some $g_k > \alpha$
  has $\lambda_{g_k} < \lambda_\alpha$ (tacitly assuming $a_1 > 0$, i.e., $x_0 \ne x_1$). In Lean,
  `exists_dist_eq_ptSetDist_of_isCompact` and `exactOrbit` state `LowerSemicontinuous` explicitly;
  `exists_isCompact_not_attained_ptSetDist` and `exists_compact_gradedContraction_no_exactStep`
  construct a generalized metric space ($M = 2$) where compact exact selection fails without lower
  semicontinuity; `prod_grade_lt_pow` proves strictness of the unscaled product without $a_1 > 0$;
  and `prod_grade_mul_lt_pow_mul` includes `0 < a₁`.
-/

public section

open Filter Function Set
open scoped Topology Uniformity

namespace Papers.arxiv_2610_32240

/-! ### Exact Selection on Compact Sets and Exact-Selection Orbits -/

section ExactSelection
variable {X : Type*} [TopologicalSpace X]

/-- If $B \subseteq X$ is nonempty and compact and $b \mapsto d(a, b)$ is lower semicontinuous,
then $d(a, B) = \inf_{b \in B} d(a, b)$ is attained at some $b \in B$. -/
theorem exists_dist_eq_ptSetDist_of_isCompact {d : X → X → ℝ} (hnonneg : ∀ x y, 0 ≤ d x y)
    (a : X) {B : Set X} (hBne : B.Nonempty) (hBcomp : IsCompact B)
    (hlsc : LowerSemicontinuous (fun b ↦ d a b)) :
    ∃ b ∈ B, d a b = BMetric.ptSetDist d a B := by
  by_contra hno
  push Not at hno
  set r₀ : ℝ := BMetric.ptSetDist d a B
  have hgt : ∀ b ∈ B, r₀ < d a b := fun b hbB ↦
    lt_of_le_of_ne (ptSetDist_le_of_mem_of_nonneg hnonneg a hbB) (Ne.symm (hno b hbB))
  let U : ℕ → Set X := fun n ↦ {b : X | r₀ + 1 / ((n : ℝ) + 1) < d a b}
  have hcov : B ⊆ ⋃ n : ℕ, U n := by
    intro b hbB
    rcases exists_nat_one_div_lt (sub_pos.mpr (hgt b hbB)) with ⟨n, hn⟩
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    change r₀ + 1 / ((n : ℝ) + 1) < d a b
    linarith
  rcases hBcomp.elim_finite_subcover U
    (fun n ↦ isOpen_iff_mem_nhds.mpr fun x hx ↦ hlsc x _ hx) hcov with
    ⟨t, htcov⟩
  set N : ℕ := t.sup id
  have h_all : ∀ b ∈ B, r₀ + 1 / ((N : ℝ) + 1) ≤ d a b := by
    intro b hbB
    rcases Set.mem_iUnion₂.mp (htcov hbB) with ⟨n, hnt, hbn⟩
    have hnN : n ≤ N := Finset.le_sup (f := id) hnt
    have hdiv : 1 / ((N : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnN 1)
    change r₀ + 1 / ((n : ℝ) + 1) < d a b at hbn
    linarith
  have hle : r₀ + 1 / ((N : ℝ) + 1) ≤ r₀ :=
    (le_ptSetDist_iff_of_nonneg hnonneg hBne).mpr h_all
  have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
  linarith

/-- **Exact selection on compact sets**: under `IsRelaxedTriangleWith M d`, if $A \in CB(K)$,
$B \subseteq X$ is nonempty and compact, $b \mapsto d(a, b)$ is lower semicontinuous, and
$a \in A$, then there exists $b \in B$ with $d(a, b) \le H(A, B)$. -/
theorem exists_dist_le_excess_of_isCompact {d : X → X → ℝ} (hnonneg : ∀ x y, 0 ≤ d x y)
    {M : ℝ} (hM : IsRelaxedTriangleWith M d) {K A B : Set X}
    (hA : IsClosedBoundedSub d K A) (hBne : B.Nonempty) (hBcomp : IsCompact B)
    {a : X} (hlsc : LowerSemicontinuous (fun b ↦ d a b)) (ha : a ∈ A) :
    ∃ b ∈ B, d a b ≤ excess d A B := by
  rcases exists_dist_eq_ptSetDist_of_isCompact hnonneg a hBne hBcomp hlsc with ⟨b, hbB, hbeq⟩
  exact ⟨b, hbB, hbeq.trans_le (ptSetDist_le_excess hnonneg hM hA.isBoundedSet hBne ha)⟩

/-- In any `MetricSpace X`, $b \mapsto \mathrm{dist}(a, b)$ is continuous, hence lower
semicontinuous. -/
theorem lowerSemicontinuous_dist_left {Y : Type*} [MetricSpace Y] (a : Y) :
    LowerSemicontinuous (fun b ↦ dist a b) :=
  (continuous_const.dist continuous_id).lowerSemicontinuous

/-- For the quadratic $b$-metric `BMetric.sqDist` on $\mathbb{R}$, $b \mapsto |a - b|^2$ is
continuous, hence lower semicontinuous. -/
theorem lowerSemicontinuous_sqDist_left (a : ℝ) :
    LowerSemicontinuous (fun b ↦ BMetric.sqDist a b) := by
  have hcont : Continuous (fun b ↦ BMetric.sqDist a b) := by
    have h : Continuous (fun b : ℝ ↦ (a - b) ^ 2) := (continuous_const.sub continuous_id).pow 2
    simpa only [BMetric.sqDist_apply] using h
  exact hcont.lowerSemicontinuous

/-- On any `DiscreteTopology`, every real-valued distance function $b \mapsto d(a, b)$ is
continuous, hence lower semicontinuous. -/
theorem lowerSemicontinuous_of_discreteTopology {Y : Type*} [TopologicalSpace Y]
    [DiscreteTopology Y] (d : Y → Y → ℝ) (a : Y) :
    LowerSemicontinuous (fun b ↦ d a b) :=
  continuous_of_discreteTopology.lowerSemicontinuous

end ExactSelection

section ExactOrbit
variable {X : Type*} [UniformSpace X] {M : ℝ} {d : X → X → ℝ} {G : WeightedDigraph X}
  {K : Set X} {lam : ℝ → ℝ} {F : X → Set X} {α : ℝ} {x₀ x₁ : X}

private lemma exists_exactStep (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d)
    (hlsc : ∀ x, LowerSemicontinuous (fun y ↦ d x y))
    (hF : IsGradedContraction d G K lam F) (hFcomp : ∀ x ∈ K, IsCompact (F x))
    (s : {p : X × X // p.1 ∈ K ∧ p.2 ∈ F p.1 ∧ (G.levelCut α).Adj p.1 p.2}) :
    ∃ w ∈ F s.1.2,
      d s.1.2 w ≤ excess d (F s.1.1) (F s.1.2) ∧
      (G.levelCut α).Adj s.1.2 w ∧ G.grade s.1.1 s.1.2 ≤ G.grade s.1.2 w := by
  have hu : s.1.1 ∈ K := s.2.1
  have hvF : s.1.2 ∈ F s.1.1 := s.2.2.1
  have hv : s.1.2 ∈ K := hF.isClosedBoundedMapOn.subset hu hvF
  rcases exists_dist_le_excess_of_isCompact hd.nonneg hM (hF.isClosedBoundedMapOn hu)
      (hF.isClosedBoundedMapOn.nonempty hv) (hFcomp s.1.2 hv) (hlsc s.1.2) hvF with
    ⟨w, hwF, hw_dist⟩
  have hadj_cut := (WeightedDigraph.levelCut_adj G α s.1.1 s.1.2).mp s.2.2.2
  have hw_dist1 : d s.1.2 w ≤ excess d (F s.1.1) (F s.1.2) + 1 := by linarith
  have hcompat := hF.isGradeCompatible.adj_and_grade_le hu hv hadj_cut.1 hvF
    zero_lt_one hwF hw_dist1
  exact ⟨w, hwF, hw_dist,
    (WeightedDigraph.levelCut_adj G α s.1.2 w).mpr ⟨hcompat.1, hadj_cut.2.trans hcompat.2⟩,
    hcompat.2⟩

private noncomputable def exactStep (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d)
    (hlsc : ∀ x, LowerSemicontinuous (fun y ↦ d x y))
    (hF : IsGradedContraction d G K lam F) (hFcomp : ∀ x ∈ K, IsCompact (F x))
    (s : {p : X × X // p.1 ∈ K ∧ p.2 ∈ F p.1 ∧ (G.levelCut α).Adj p.1 p.2}) :
    {p : X × X // p.1 ∈ K ∧ p.2 ∈ F p.1 ∧ (G.levelCut α).Adj p.1 p.2} :=
  let hex := exists_exactStep hd hM hlsc hF hFcomp s
  ⟨(s.1.2, Classical.choose hex), hF.isClosedBoundedMapOn.subset s.2.1 s.2.2.1,
    (Classical.choose_spec hex).1, (Classical.choose_spec hex).2.2.1⟩

private noncomputable def exactPair (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d)
    (hlsc : ∀ x, LowerSemicontinuous (fun y ↦ d x y))
    (hF : IsGradedContraction d G K lam F) (hFcomp : ∀ x ∈ K, IsCompact (F x))
    (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ F x₀) (he₀ : (G.levelCut α).Adj x₀ x₁) :
    ℕ → {p : X × X // p.1 ∈ K ∧ p.2 ∈ F p.1 ∧ (G.levelCut α).Adj p.1 p.2}
  | 0 => ⟨(x₀, x₁), hx₀, hx₁, he₀⟩
  | k + 1 => exactStep hd hM hlsc hF hFcomp (exactPair hd hM hlsc hF hFcomp hx₀ hx₁ he₀ k)

/-- Canonical exact-selection orbit $(x_n)_{n \in \mathbb{N}}$ launched from $x_0 \in K$ and
$x_1 \in F(x_0)$ with $(x_0, x_1) \in E_\alpha$ when $F$ has compact values. -/
noncomputable def exactOrbit (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d)
    (hlsc : ∀ x, LowerSemicontinuous (fun y ↦ d x y))
    (hF : IsGradedContraction d G K lam F) (hFcomp : ∀ x ∈ K, IsCompact (F x))
    (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ F x₀) (he₀ : (G.levelCut α).Adj x₀ x₁) (n : ℕ) : X :=
  (exactPair hd hM hlsc hF hFcomp hx₀ hx₁ he₀ n).1.1

private lemma exactOrbit_zero_aux (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d)
    (hlsc : ∀ x, LowerSemicontinuous (fun y ↦ d x y))
    (hF : IsGradedContraction d G K lam F) (hFcomp : ∀ x ∈ K, IsCompact (F x))
    (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ F x₀) (he₀ : (G.levelCut α).Adj x₀ x₁) :
    exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ 0 = x₀ := rfl

private lemma exactOrbit_one_aux (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d)
    (hlsc : ∀ x, LowerSemicontinuous (fun y ↦ d x y))
    (hF : IsGradedContraction d G K lam F) (hFcomp : ∀ x ∈ K, IsCompact (F x))
    (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ F x₀) (he₀ : (G.levelCut α).Adj x₀ x₁) :
    exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ 1 = x₁ := rfl

@[simp]
theorem exactOrbit_zero (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d)
    (hlsc : ∀ x, LowerSemicontinuous (fun y ↦ d x y))
    (hF : IsGradedContraction d G K lam F) (hFcomp : ∀ x ∈ K, IsCompact (F x))
    (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ F x₀) (he₀ : (G.levelCut α).Adj x₀ x₁) :
    exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ 0 = x₀ :=
  exactOrbit_zero_aux hd hM hlsc hF hFcomp hx₀ hx₁ he₀

@[simp]
theorem exactOrbit_one (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d)
    (hlsc : ∀ x, LowerSemicontinuous (fun y ↦ d x y))
    (hF : IsGradedContraction d G K lam F) (hFcomp : ∀ x ∈ K, IsCompact (F x))
    (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ F x₀) (he₀ : (G.levelCut α).Adj x₀ x₁) :
    exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ 1 = x₁ :=
  exactOrbit_one_aux hd hM hlsc hF hFcomp hx₀ hx₁ he₀

/-- Every iterate of `exactOrbit` lies in $K$. -/
theorem exactOrbit_mem (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d)
    (hlsc : ∀ x, LowerSemicontinuous (fun y ↦ d x y))
    (hF : IsGradedContraction d G K lam F) (hFcomp : ∀ x ∈ K, IsCompact (F x))
    (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ F x₀) (he₀ : (G.levelCut α).Adj x₀ x₁) (n : ℕ) :
    exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ n ∈ K :=
  (exactPair hd hM hlsc hF hFcomp hx₀ hx₁ he₀ n).2.1

/-- Every consecutive step of `exactOrbit` satisfies $x_{n+1} \in F(x_n)$. -/
theorem exactOrbit_succ_mem_image (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d)
    (hlsc : ∀ x, LowerSemicontinuous (fun y ↦ d x y))
    (hF : IsGradedContraction d G K lam F) (hFcomp : ∀ x ∈ K, IsCompact (F x))
    (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ F x₀) (he₀ : (G.levelCut α).Adj x₀ x₁) (n : ℕ) :
    exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ (n + 1) ∈
      F (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ n) :=
  (exactPair hd hM hlsc hF hFcomp hx₀ hx₁ he₀ n).2.2.1

/-- Every consecutive step of `exactOrbit` lies in the $\alpha$-level cut $G_\alpha$. -/
theorem exactOrbit_levelCut_adj (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d)
    (hlsc : ∀ x, LowerSemicontinuous (fun y ↦ d x y))
    (hF : IsGradedContraction d G K lam F) (hFcomp : ∀ x ∈ K, IsCompact (F x))
    (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ F x₀) (he₀ : (G.levelCut α).Adj x₀ x₁) (n : ℕ) :
    (G.levelCut α).Adj (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ n)
      (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ (n + 1)) :=
  (exactPair hd hM hlsc hF hFcomp hx₀ hx₁ he₀ n).2.2.2

/-- Edge grades along `exactOrbit` are non-decreasing:
$w(x_n, x_{n+1}) \le w(x_{n+1}, x_{n+2})$ for every $n \in \mathbb{N}$. -/
theorem exactOrbit_grade_mono (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d)
    (hlsc : ∀ x, LowerSemicontinuous (fun y ↦ d x y))
    (hF : IsGradedContraction d G K lam F) (hFcomp : ∀ x ∈ K, IsCompact (F x))
    (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ F x₀) (he₀ : (G.levelCut α).Adj x₀ x₁) (n : ℕ) :
    G.grade (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ n)
        (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ (n + 1)) ≤
      G.grade (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ (n + 1))
        (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ (n + 2)) :=
  (Classical.choose_spec
    (exists_exactStep hd hM hlsc hF hFcomp
      (exactPair hd hM hlsc hF hFcomp hx₀ hx₁ he₀ n))).2.2.2

/-- Exact selection bound $d(x_{n+1}, x_{n+2}) \le H(F(x_n), F(x_{n+1}))$ along `exactOrbit`. -/
theorem dist_exactOrbit_succ_le_excess (hd : IsGeneralizedMetric d)
    (hM : IsRelaxedTriangleWith M d) (hlsc : ∀ x, LowerSemicontinuous (fun y ↦ d x y))
    (hF : IsGradedContraction d G K lam F) (hFcomp : ∀ x ∈ K, IsCompact (F x))
    (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ F x₀) (he₀ : (G.levelCut α).Adj x₀ x₁) (n : ℕ) :
    d (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ (n + 1))
        (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ (n + 2)) ≤
      excess d (F (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ n))
        (F (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ (n + 1))) :=
  (Classical.choose_spec
    (exists_exactStep hd hM hlsc hF hFcomp
      (exactPair hd hM hlsc hF hFcomp hx₀ hx₁ he₀ n))).2.1

/-- Grade-weighted step contraction
$d(x_{n+1}, x_{n+2}) \le \lambda_{w(x_n, x_{n+1})} d(x_n, x_{n+1})$ along `exactOrbit`. -/
theorem dist_exactOrbit_succ_le_grade_mul (hd : IsGeneralizedMetric d)
    (hM : IsRelaxedTriangleWith M d) (hlsc : ∀ x, LowerSemicontinuous (fun y ↦ d x y))
    (hF : IsGradedContraction d G K lam F) (hFcomp : ∀ x ∈ K, IsCompact (F x))
    (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ F x₀) (he₀ : (G.levelCut α).Adj x₀ x₁) (n : ℕ) :
    d (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ (n + 1))
        (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ (n + 2)) ≤
      lam (G.grade (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ n)
        (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ (n + 1))) *
      d (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ n)
        (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ (n + 1)) :=
  (dist_exactOrbit_succ_le_excess hd hM hlsc hF hFcomp hx₀ hx₁ he₀ n).trans
    (hF.excess_le (exactOrbit_mem hd hM hlsc hF hFcomp hx₀ hx₁ he₀ n)
      (exactOrbit_mem hd hM hlsc hF hFcomp hx₀ hx₁ he₀ (n + 1))
      ((WeightedDigraph.levelCut_adj G α _ _).mp
        (exactOrbit_levelCut_adj hd hM hlsc hF hFcomp hx₀ hx₁ he₀ n)).1)

end ExactOrbit

/-! ### Grade-Adaptive Convergence Rate (Proposition `prop:adaptive`) -/

section AdaptiveRate
variable {X : Type*} [UniformSpace X]

/-- **Grade-adaptive convergence rate**: along any exact-selection orbit $(x_n)$ in $K$ on
$G_\alpha$ ($\alpha \in (0, 1]$), letting $g_k = w(x_{k-1}, x_k)$ ($k \ge 1$), the grades satisfy
$\alpha \le g_1 \le g_2 \le \cdots$ and
$d(x_n, x_{n+1}) \le \bigl(\prod_{k=1}^n \lambda_{g_k}\bigr) d(x_0, x_1) \le
\lambda_\alpha^n d(x_0, x_1)$ for every $n \in \mathbb{N}$. -/
theorem dist_orbit_succ_le_prod_grade {d : X → X → ℝ} (hnonneg : ∀ x y, 0 ≤ d x y)
    {G : WeightedDigraph X} {K : Set X} {lam : ℝ → ℝ} {F : X → Set X}
    (hF : IsGradedContraction d G K lam F) {α : ℝ} (hα : α ∈ Set.Ioc 0 1) {x : ℕ → X}
    (hxK : ∀ n, x n ∈ K) (hadj : ∀ n, (G.levelCut α).Adj (x n) (x (n + 1)))
    (hgrade_mono : ∀ n,
      G.grade (x n) (x (n + 1)) ≤ G.grade (x (n + 1)) (x (n + 2)))
    (hexact : ∀ n, d (x (n + 1)) (x (n + 2)) ≤ excess d (F (x n)) (F (x (n + 1)))) :
    MonotoneOn (fun k : ℕ ↦ G.grade (x (k - 1)) (x k)) (Set.Ici 1) ∧
      (∀ k ≥ 1, α ≤ G.grade (x (k - 1)) (x k)) ∧
      ∀ n : ℕ,
        d (x n) (x (n + 1)) ≤
          (∏ k ∈ Finset.Icc 1 n, lam (G.grade (x (k - 1)) (x k))) * d (x 0) (x 1) ∧
        (∏ k ∈ Finset.Icc 1 n, lam (G.grade (x (k - 1)) (x k))) * d (x 0) (x 1) ≤
          lam α ^ n * d (x 0) (x 1) := by
  have hmono0 : Monotone (fun j : ℕ ↦ G.grade (x j) (x (j + 1))) :=
    monotone_nat_of_le_succ hgrade_mono
  have hmono1 : MonotoneOn (fun k : ℕ ↦ G.grade (x (k - 1)) (x k)) (Set.Ici 1) := by
    intro a (ha : 1 ≤ a) b (hb : 1 ≤ b) hab
    have h1 : a - 1 + 1 = a := Nat.sub_add_cancel ha
    have h2 : b - 1 + 1 = b := Nat.sub_add_cancel hb
    simpa only [h1, h2] using hmono0 (Nat.sub_le_sub_right hab 1)
  have hge_alpha : ∀ k ≥ 1, α ≤ G.grade (x (k - 1)) (x k) := by
    intro k hk
    have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
    exact ((WeightedDigraph.levelCut_adj G α (x (k - 1)) (x k)).mp (hk1 ▸ hadj (k - 1))).2
  have hprod_eq : ∀ n : ℕ,
      (∏ k ∈ Finset.Icc 1 n, lam (G.grade (x (k - 1)) (x k))) =
        ∏ j ∈ Finset.range n, lam (G.grade (x j) (x (j + 1))) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hIcc, Finset.prod_insert hnot, ih, Finset.prod_range_succ, Nat.add_sub_cancel, mul_comm]
  have hstep : ∀ j : ℕ, d (x (j + 1)) (x (j + 2)) ≤
      lam (G.grade (x j) (x (j + 1))) * d (x j) (x (j + 1)) := fun j ↦
    (hexact j).trans (hF.excess_le (hxK j) (hxK (j + 1))
      ((WeightedDigraph.levelCut_adj G α (x j) (x (j + 1))).mp (hadj j)).1)
  have hbound : ∀ n : ℕ, d (x n) (x (n + 1)) ≤
      (∏ j ∈ Finset.range n, lam (G.grade (x j) (x (j + 1)))) * d (x 0) (x 1) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      have hnonneg_g : 0 ≤ lam (G.grade (x m) (x (m + 1))) :=
        hF.isRateProfile.nonneg (G.grade_mem_Ioc
          ((WeightedDigraph.levelCut_adj G α (x m) (x (m + 1))).mp (hadj m)).1)
      calc
        d (x (m + 1)) (x (m + 2)) ≤
            lam (G.grade (x m) (x (m + 1))) * d (x m) (x (m + 1)) := hstep m
        _ ≤ lam (G.grade (x m) (x (m + 1))) *
              ((∏ j ∈ Finset.range m, lam (G.grade (x j) (x (j + 1)))) * d (x 0) (x 1)) :=
          mul_le_mul_of_nonneg_left ih hnonneg_g
        _ = (∏ j ∈ Finset.range (m + 1), lam (G.grade (x j) (x (j + 1)))) * d (x 0) (x 1) := by
          rw [Finset.prod_range_succ]; ring
  have hcomp : ∀ n : ℕ,
      (∏ j ∈ Finset.range n, lam (G.grade (x j) (x (j + 1)))) * d (x 0) (x 1) ≤
        lam α ^ n * d (x 0) (x 1) := fun n ↦ by
    have hprod_le : (∏ j ∈ Finset.range n, lam (G.grade (x j) (x (j + 1)))) ≤ lam α ^ n := by
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, pow_succ]
        have hadj_m := (WeightedDigraph.levelCut_adj G α (x m) (x (m + 1))).mp (hadj m)
        have hnonneg_prod : 0 ≤ ∏ j ∈ Finset.range m, lam (G.grade (x j) (x (j + 1))) :=
          Finset.prod_nonneg fun j _ ↦ hF.isRateProfile.nonneg (G.grade_mem_Ioc
            ((WeightedDigraph.levelCut_adj G α (x j) (x (j + 1))).mp (hadj j)).1)
        have hle_m : lam (G.grade (x m) (x (m + 1))) ≤ lam α :=
          hF.isRateProfile.antitoneOn hα (G.grade_mem_Ioc hadj_m.1) hadj_m.2
        exact mul_le_mul ih hle_m (hF.isRateProfile.nonneg (G.grade_mem_Ioc hadj_m.1))
          (pow_nonneg (hF.isRateProfile.nonneg hα) m)
    exact mul_le_mul_of_nonneg_right hprod_le (hnonneg (x 0) (x 1))
  refine ⟨hmono1, hge_alpha, fun n ↦ ?_⟩
  rw [hprod_eq n]
  exact ⟨hbound n, hcomp n⟩

/-- Grade-adaptive convergence rate applied directly to `exactOrbit`. -/
theorem dist_exactOrbit_succ_le_prod_grade {M : ℝ} {d : X → X → ℝ}
    (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d)
    (hlsc : ∀ x, LowerSemicontinuous (fun y ↦ d x y))
    {G : WeightedDigraph X} {K : Set X} {lam : ℝ → ℝ} {F : X → Set X}
    (hF : IsGradedContraction d G K lam F) (hFcomp : ∀ x ∈ K, IsCompact (F x))
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) {x₀ x₁ : X} (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ F x₀)
    (he₀ : (G.levelCut α).Adj x₀ x₁) (n : ℕ) :
    let x := exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀
    d (x n) (x (n + 1)) ≤
      (∏ k ∈ Finset.Icc 1 n, lam (G.grade (x (k - 1)) (x k))) * d x₀ x₁ ∧
    (∏ k ∈ Finset.Icc 1 n, lam (G.grade (x (k - 1)) (x k))) * d x₀ x₁ ≤
      lam α ^ n * d x₀ x₁ := by
  have h := (dist_orbit_succ_le_prod_grade hd.nonneg hF hα
    (exactOrbit_mem hd hM hlsc hF hFcomp hx₀ hx₁ he₀)
    (exactOrbit_levelCut_adj hd hM hlsc hF hFcomp hx₀ hx₁ he₀)
    (exactOrbit_grade_mono hd hM hlsc hF hFcomp hx₀ hx₁ he₀)
    (dist_exactOrbit_succ_le_excess hd hM hlsc hF hFcomp hx₀ hx₁ he₀)).2.2 n
  simpa only [exactOrbit_zero, exactOrbit_one] using h

/-- Single-threshold geometric decay bound $d(x_n, x_{n+1}) \le \lambda_\alpha^n d(x_0, x_1)$
along `exactOrbit` (Eq. (12), `Beg.tex:270`). -/
theorem dist_exactOrbit_succ_le_pow_mul {M : ℝ} {d : X → X → ℝ}
    (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d)
    (hlsc : ∀ x, LowerSemicontinuous (fun y ↦ d x y))
    {G : WeightedDigraph X} {K : Set X} {lam : ℝ → ℝ} {F : X → Set X}
    (hF : IsGradedContraction d G K lam F) (hFcomp : ∀ x ∈ K, IsCompact (F x))
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) {x₀ x₁ : X} (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ F x₀)
    (he₀ : (G.levelCut α).Adj x₀ x₁) (n : ℕ) :
    d (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ n)
        (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ (n + 1)) ≤
      lam α ^ n * d x₀ x₁ :=
  have h := dist_exactOrbit_succ_le_prod_grade hd hM hlsc hF hFcomp hα hx₀ hx₁ he₀ n
  h.1.trans h.2

/-- **Unscaled strict improvement of the grade-adaptive product**: whenever at least one edge
$k \in \{1, \dots, n\}$ along the orbit achieves $\lambda_{g_k} < \lambda_\alpha$,
$\prod_{j=1}^n \lambda_{g_j} < \lambda_\alpha^n$ unconditionally without requiring $a_1 > 0$. -/
theorem prod_grade_lt_pow {G : WeightedDigraph X} {K : Set X} {lam : ℝ → ℝ}
    {F : X → Set X} {d : X → X → ℝ} (hF : IsGradedContraction d G K lam F)
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) {x : ℕ → X}
    (hadj : ∀ n, (G.levelCut α).Adj (x n) (x (n + 1)))
    {n k : ℕ} (hk : k ∈ Finset.Icc 1 n)
    (hlt : lam (G.grade (x (k - 1)) (x k)) < lam α) :
    (∏ j ∈ Finset.Icc 1 n, lam (G.grade (x (j - 1)) (x j))) < lam α ^ n := by
  have hle : ∀ j : ℕ, lam (G.grade (x j) (x (j + 1))) ≤ lam α := fun j ↦ by
    have hadj_j := (WeightedDigraph.levelCut_adj G α (x j) (x (j + 1))).mp (hadj j)
    exact hF.isRateProfile.antitoneOn hα (G.grade_mem_Ioc hadj_j.1) hadj_j.2
  have hnonneg : ∀ j : ℕ, 0 ≤ lam (G.grade (x j) (x (j + 1))) := fun j ↦
    hF.isRateProfile.nonneg (G.grade_mem_Ioc
      ((WeightedDigraph.levelCut_adj G α (x j) (x (j + 1))).mp (hadj j)).1)
  have hprod_lt : ∀ m : ℕ, ∀ k₀ ∈ Finset.Icc 1 m,
      lam (G.grade (x (k₀ - 1)) (x k₀)) < lam α →
      (∏ j ∈ Finset.Icc 1 m, lam (G.grade (x (j - 1)) (x j))) < lam α ^ m := by
    intro m
    induction m with
    | zero => intro k₀ hk₀; simp at hk₀
    | succ m ih =>
      intro k₀ hk₀ hlt₀
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hIcc, Finset.prod_insert hnot, Nat.add_sub_cancel, pow_succ']
      have hprod_le : (∏ j ∈ Finset.Icc 1 m, lam (G.grade (x (j - 1)) (x j))) ≤ lam α ^ m := by
        have h1 : (∏ j ∈ Finset.Icc 1 m, lam (G.grade (x (j - 1)) (x j))) ≤
            ∏ _ ∈ Finset.Icc 1 m, lam α := by
          clear ih hk₀ hlt₀ hk hlt k k₀ hIcc hnot
          induction m with
          | zero => simp
          | succ r ihr =>
            have hIcc' : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot' : r + 1 ∉ Finset.Icc 1 r := by simp
            rw [hIcc', Finset.prod_insert hnot', Finset.prod_insert hnot', Nat.add_sub_cancel]
            exact mul_le_mul (hle r) ihr
              (Finset.prod_nonneg fun j hj ↦ by
                have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
                have hs : j - 1 + 1 = j := Nat.sub_add_cancel hj1
                simpa only [hs] using hnonneg (j - 1))
              (hF.isRateProfile.nonneg hα)
        have hcard : (Finset.Icc 1 m).card = m := by simp
        simpa only [Finset.prod_const, hcard] using h1
      have hprod_nonneg : 0 ≤ ∏ j ∈ Finset.Icc 1 m, lam (G.grade (x (j - 1)) (x j)) :=
        Finset.prod_nonneg fun j hj ↦ by
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hs : j - 1 + 1 = j := Nat.sub_add_cancel hj1
          simpa only [hs] using hnonneg (j - 1)
      rcases Finset.mem_insert.mp (hIcc ▸ hk₀) with rfl | hk_mem
      · rw [Nat.add_sub_cancel] at hlt₀
        have hlam_pos : 0 < lam α := (hnonneg m).trans_lt hlt₀
        exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt₀ hprod_le (hnonneg m) (pow_pos hlam_pos m)
      · have hlam_pos : 0 < lam α := (hnonneg (k₀ - 1)).trans_lt (by
          have hk01 : 1 ≤ k₀ := (Finset.mem_Icc.mp hk_mem).1
          have hs : k₀ - 1 + 1 = k₀ := Nat.sub_add_cancel hk01
          simpa only [hs] using hlt₀)
        exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (hle m) (ih k₀ hk_mem hlt₀) hprod_nonneg
          hlam_pos
  exact hprod_lt n k hk hlt

/-- **Strict improvement of the grade-adaptive rate**: whenever $a_1 = d(x_0, x_1) > 0$ and at
least one edge $k \in \{1, \dots, n\}$ along the orbit achieves $\lambda_{g_k} < \lambda_\alpha$,
the adaptive bound is strictly tighter than the single-threshold bound $\lambda_\alpha^n a_1$. -/
theorem prod_grade_mul_lt_pow_mul {G : WeightedDigraph X} {K : Set X} {lam : ℝ → ℝ}
    {F : X → Set X} {d : X → X → ℝ} (hF : IsGradedContraction d G K lam F)
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) {x : ℕ → X}
    (hadj : ∀ n, (G.levelCut α).Adj (x n) (x (n + 1))) {a₁ : ℝ} (ha₁ : 0 < a₁)
    {n k : ℕ} (hk : k ∈ Finset.Icc 1 n)
    (hlt : lam (G.grade (x (k - 1)) (x k)) < lam α) :
    (∏ j ∈ Finset.Icc 1 n, lam (G.grade (x (j - 1)) (x j))) * a₁ < lam α ^ n * a₁ :=
  mul_lt_mul_of_pos_right (prod_grade_lt_pow hF hα hadj hk hlt) ha₁

/-- **Finite-step termination when a zero contraction factor is reached**: if $\lambda_{g_k} = 0$
for some $k \ge 1$ along `exactOrbit`, then $x_k \in F(x_k)$, the orbit is constant with
$x_m = x_k$ for all $m \ge k$, and `exactOrbit` converges to $x_k$. -/
theorem exactOrbit_eventually_eq_of_grade_rate_eq_zero {M : ℝ} {d : X → X → ℝ}
    (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d)
    (hlsc : ∀ x, LowerSemicontinuous (fun y ↦ d x y))
    {G : WeightedDigraph X} {K : Set X} {lam : ℝ → ℝ} {F : X → Set X}
    (hF : IsGradedContraction d G K lam F) (hFcomp : ∀ x ∈ K, IsCompact (F x))
    {α : ℝ} {x₀ x₁ : X} (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ F x₀)
    (he₀ : (G.levelCut α).Adj x₀ x₁) {k : ℕ} (hk : 1 ≤ k)
    (hzero : lam (G.grade (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ (k - 1))
      (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ k)) = 0) :
    let x := exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀
    x k ∈ F (x k) ∧ (∀ m ≥ k, x m = x k) ∧ Tendsto x atTop (nhds (x k)) := by
  dsimp only
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hk2 : k - 1 + 2 = k + 1 := by omega
  have hstep_k :
      d (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ k)
        (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ (k + 1)) ≤
      lam (G.grade (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ (k - 1))
        (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ k)) *
      d (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ (k - 1))
        (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ k) := by
    have hs := dist_exactOrbit_succ_le_grade_mul hd hM hlsc hF hFcomp hx₀ hx₁ he₀ (k - 1)
    rwa [hk1, hk2] at hs
  have hdk0 :
      d (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ k)
        (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ (k + 1)) = 0 := by
    rw [hzero, zero_mul] at hstep_k
    exact le_antisymm hstep_k (hd.nonneg _ _)
  have hxk1 :
      exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ (k + 1) =
        exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ k :=
    ((hd.eq_zero_iff).mp hdk0).symm
  have hfix :
      exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ k ∈
        F (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ k) := by
    have hm := exactOrbit_succ_mem_image hd hM hlsc hF hFcomp hx₀ hx₁ he₀ k
    rwa [hxk1] at hm
  have hconst : ∀ m ≥ k,
      exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ m =
        exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ k := by
    intro m hm
    rcases Nat.exists_eq_add_of_le hm with ⟨r, rfl⟩
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      rcases r with _ | _ | r'
      · simp
      · exact hxk1
      · have hr0 :
            exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ (k + r') =
              exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ k := ih r' (by omega) (by omega)
        have hr1 :
            exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ (k + r' + 1) =
              exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ k := ih (r' + 1) (by omega) (by omega)
        have hex_step := dist_exactOrbit_succ_le_excess hd hM hlsc hF hFcomp hx₀ hx₁ he₀ (k + r')
        have hF_cb := hF.isClosedBoundedMapOn
          (exactOrbit_mem hd hM hlsc hF hFcomp hx₀ hx₁ he₀ k)
        have hex_zero :
            excess d (F (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ k))
              (F (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ k)) = 0 :=
          excess_self_eq_zero hd.nonneg hd.self hM hF_cb.nonempty hF_cb.isBoundedSet
        have hex_rhs :
            excess d (F (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ (k + r')))
              (F (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ (k + r' + 1))) = 0 := by
          rw [hr0, hr1]
          exact hex_zero
        rw [hex_rhs] at hex_step
        have hd_zero :
            d (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ (k + r' + 1))
              (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ (k + r' + 2)) = 0 :=
          le_antisymm hex_step (hd.nonneg _ _)
        have heq_step :
            exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ (k + r' + 2) =
              exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ (k + r' + 1) :=
          ((hd.eq_zero_iff).mp hd_zero).symm
        exact heq_step.trans hr1
  have htend :
      Tendsto (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀) atTop
        (nhds (exactOrbit hd hM hlsc hF hFcomp hx₀ hx₁ he₀ k)) :=
    tendsto_atTop_of_eventually_const (i₀ := k) hconst
  exact ⟨hfix, hconst, htend⟩

end AdaptiveRate

/-! ### Entry-Threshold Trade-Off (Proposition `prop:tradeoff`) -/

section ThresholdTradeoff
variable {X : Type*}

/-- Set $X_F^\alpha = \{x \in K \mid \exists u \in F(x),\; (x, u) \in E_\alpha\}$ of admissible
initial points at threshold $\alpha$. -/
@[expose]
def admissibleInitSet (G : WeightedDigraph X) (K : Set X) (F : X → Set X) (α : ℝ) : Set X :=
  {x ∈ K | ∃ u ∈ F x, (G.levelCut α).Adj x u}

theorem admissibleInitSet_def (G : WeightedDigraph X) (K : Set X) (F : X → Set X) (α : ℝ) :
    admissibleInitSet G K F α = {x ∈ K | ∃ u ∈ F x, (G.levelCut α).Adj x u} := rfl

@[simp, grind =]
lemma mem_admissibleInitSet_iff {G : WeightedDigraph X} {K : Set X} {F : X → Set X}
    {α : ℝ} {x : X} :
    x ∈ admissibleInitSet G K F α ↔ x ∈ K ∧ ∃ u ∈ F x, (G.levelCut α).Adj x u := Iff.rfl

/-- Antitonicity of $X_F^\alpha$: $\alpha \le \beta$ implies $X_F^\beta \subseteq X_F^\alpha$
(Proposition 3.11(i), `Beg.tex:371`). -/
theorem admissibleInitSet_anti (G : WeightedDigraph X) (K : Set X) (F : X → Set X)
    {α β : ℝ} (hαβ : α ≤ β) :
    admissibleInitSet G K F β ⊆ admissibleInitSet G K F α := by
  rintro x ⟨hxK, u, huF, hadj⟩
  exact ⟨hxK, u, huF, G.levelCut_anti hαβ hadj⟩

/-- Set $\mathcal{A}(x_0) = \{\alpha \in (0, 1] \mid M \lambda_\alpha < 1,\;
\text{HasPropertyA}\; G\; K\; \alpha,\; x_0 \in X_F^\alpha\}$ of admissible thresholds at $x_0$. -/
@[expose]
def admissibleThresholds [TopologicalSpace X] (M : ℝ) (G : WeightedDigraph X)
    (K : Set X) (lam : ℝ → ℝ) (F : X → Set X) (x₀ : X) : Set ℝ :=
  {α ∈ Set.Ioc 0 1 | M * lam α < 1 ∧ HasPropertyA G K α ∧ x₀ ∈ admissibleInitSet G K F α}

theorem admissibleThresholds_def [TopologicalSpace X] (M : ℝ) (G : WeightedDigraph X) (K : Set X)
    (lam : ℝ → ℝ) (F : X → Set X) (x₀ : X) :
    admissibleThresholds M G K lam F x₀ =
      {α ∈ Set.Ioc 0 1 | M * lam α < 1 ∧ HasPropertyA G K α ∧ x₀ ∈ admissibleInitSet G K F α} :=
  rfl

@[simp, grind =]
lemma mem_admissibleThresholds_iff [TopologicalSpace X] {M : ℝ} {G : WeightedDigraph X}
    {K : Set X} {lam : ℝ → ℝ} {F : X → Set X} {x₀ : X} {α : ℝ} :
    α ∈ admissibleThresholds M G K lam F x₀ ↔
      α ∈ Set.Ioc 0 1 ∧ M * lam α < 1 ∧ HasPropertyA G K α ∧ x₀ ∈ admissibleInitSet G K F α :=
  Iff.rfl

/-- Optimal single-threshold parameter $\alpha^\ast(x_0) = \sup \mathcal{A}(x_0)$ at $x_0$. -/
@[expose]
noncomputable def optimalThreshold [TopologicalSpace X] (M : ℝ) (G : WeightedDigraph X)
    (K : Set X) (lam : ℝ → ℝ) (F : X → Set X) (x₀ : X) : ℝ :=
  sSup (admissibleThresholds M G K lam F x₀)

theorem optimalThreshold_def [TopologicalSpace X] (M : ℝ) (G : WeightedDigraph X) (K : Set X)
    (lam : ℝ → ℝ) (F : X → Set X) (x₀ : X) :
    optimalThreshold M G K lam F x₀ = sSup (admissibleThresholds M G K lam F x₀) := rfl

/-- Monotonicity of the admissible rate interval $(\lambda_\alpha, 1/M)$ as $\alpha$ grows
(Proposition 3.11(ii), `Beg.tex:372`). -/
theorem IsGradedContraction.rateInterval_mono [TopologicalSpace X] {M : ℝ} {d : X → X → ℝ}
    {G : WeightedDigraph X} {K : Set X} {lam : ℝ → ℝ} {F : X → Set X}
    (hF : IsGradedContraction d G K lam F) {α β : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) (hαβ : α ≤ β) :
    lam β ≤ lam α ∧ Set.Ioo (lam α) (1 / M) ⊆ Set.Ioo (lam β) (1 / M) := by
  have hle : lam β ≤ lam α := hF.isRateProfile.antitoneOn hα hβ hαβ
  exact ⟨hle, fun _ hlp ↦ ⟨hle.trans_lt hlp.1, hlp.2⟩⟩

/-- **Threshold applicability** (Proposition 3.11(iii), `Beg.tex:373-377`, first part): for every
$x_0 \in K$ and every $\alpha \in \mathcal{A}(x_0)$, there exists $x_1 \in F(x_0)$ with
$(x_0, x_1) \in E_\alpha$ launching a sequence converging to a fixed point $x^\ast \in K$ with
$x^\ast \in F(x^\ast)$ at geometric rate governed by $\lambda_\alpha$. -/
theorem exists_fixedPt_and_rate_of_mem_admissibleThresholds [MetricSpace X] [CompleteSpace X]
    {M : ℝ} {d : X → X → ℝ} (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d)
    {K : Set X} (hK_closed : IsClosed K) {G : WeightedDigraph X} {lam : ℝ → ℝ} {F : X → Set X}
    (hF : IsGradedContraction d G K lam F) {x₀ : X} {α : ℝ}
    (hα_mem : α ∈ admissibleThresholds M G K lam F x₀) :
    ∃ x₁ ∈ F x₀, (G.levelCut α).Adj x₀ x₁ ∧
      ∃ xStar ∈ K, ∃ x : ℕ → X,
        x 0 = x₀ ∧ x 1 = x₁ ∧ (∀ n, x n ∈ K) ∧ (∀ n, x (n + 1) ∈ F (x n)) ∧
        (∀ n, (G.levelCut α).Adj (x n) (x (n + 1))) ∧ Tendsto x atTop (nhds xStar) ∧
        xStar ∈ F xStar ∧
        ∀ lamPrime ∈ Set.Ioo (lam α) (1 / M),
          0 < rateConst (d x₀ x₁) (lam α) lamPrime M ∧
            ∀ n : ℕ, BddAbove ((fun m ↦ d (x n) (x m)) '' Set.Ici n) ∧
              sSup ((fun m ↦ d (x n) (x m)) '' Set.Ici n) ≤
                rateConst (d x₀ x₁) (lam α) lamPrime M * lamPrime ^ n := by
  rcases hα_mem with ⟨hα, hMlam, hA, hx₀K, x₁, hx₁F, he₀⟩
  exact ⟨x₁, hx₁F, he₀,
    exists_fixedPt_and_rate_of_isGradedContraction hd hM hK_closed hF hα hMlam hA hx₀K hx₁F he₀⟩

/-- **Sharpest single-threshold guarantee at $\alpha^\ast(x_0)$**
(Proposition 3.11(iii), `Beg.tex:373-377`, second part): whenever
$\alpha^\ast(x_0) \in \mathcal{A}(x_0)$, the fixed-point and rate theorem applies at
$\alpha^\ast(x_0)$ and $\lambda_{\alpha^\ast(x_0)} \le \lambda_\alpha$ for every
$\alpha \in \mathcal{A}(x_0)$. -/
theorem optimalThreshold_spec [MetricSpace X] [CompleteSpace X]
    {M : ℝ} {d : X → X → ℝ} (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d)
    {K : Set X} (hK_closed : IsClosed K) {G : WeightedDigraph X} {lam : ℝ → ℝ} {F : X → Set X}
    (hF : IsGradedContraction d G K lam F) {x₀ : X}
    (hopt : optimalThreshold M G K lam F x₀ ∈ admissibleThresholds M G K lam F x₀) :
    (∀ α ∈ admissibleThresholds M G K lam F x₀,
      lam (optimalThreshold M G K lam F x₀) ≤ lam α ∧
        Set.Ioo (lam α) (1 / M) ⊆ Set.Ioo (lam (optimalThreshold M G K lam F x₀)) (1 / M)) ∧
    ∃ x₁ ∈ F x₀, (G.levelCut (optimalThreshold M G K lam F x₀)).Adj x₀ x₁ ∧
      ∃ xStar ∈ K, ∃ x : ℕ → X,
        x 0 = x₀ ∧ x 1 = x₁ ∧ (∀ n, x n ∈ K) ∧ (∀ n, x (n + 1) ∈ F (x n)) ∧
        (∀ n, (G.levelCut (optimalThreshold M G K lam F x₀)).Adj (x n) (x (n + 1))) ∧
        Tendsto x atTop (nhds xStar) ∧ xStar ∈ F xStar := by
  have hbdd : BddAbove (admissibleThresholds M G K lam F x₀) :=
    ⟨1, fun _ hα ↦ hα.1.2⟩
  refine ⟨fun α hα ↦ ?_, ?_⟩
  · have hle : α ≤ optimalThreshold M G K lam F x₀ := le_csSup hbdd hα
    exact hF.rateInterval_mono hα.1 hopt.1 hle
  · rcases exists_fixedPt_and_rate_of_mem_admissibleThresholds hd hM hK_closed hF hopt with
      ⟨x₁, hx₁F, he₀, xStar, hxStarK, x, hx0, hx1, hxK, hxF, hadj, htend, hxStarF, _⟩
    exact ⟨x₁, hx₁F, he₀, xStar, hxStarK, x, hx0, hx1, hxK, hxF, hadj, htend, hxStarF⟩

end ThresholdTradeoff

/-! ### Non-Uniqueness of Fixed Points (Proposition `prop:nonunique`) -/

section NonUniqueness

private noncomputable def nonuniqueDigraph : WeightedDigraph ℝ :=
  WeightedDigraph.ofGrade
    ⟨fun x y ↦ x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 2 ∧ y = 1)⟩
    (fun _ ↦ Or.inl rfl)
    (fun _ _ ↦ 1)
    (fun _ _ _ ↦ ⟨zero_lt_one, le_rfl⟩)

private lemma nonuniqueDigraph_adj (x y : ℝ) :
    nonuniqueDigraph.Adj x y ↔ x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 2 ∧ y = 1) :=
  WeightedDigraph.ofGrade_adj _ _ _ _ x y

private lemma nonuniqueDigraph_grade_of_adj {x y : ℝ} (h : nonuniqueDigraph.Adj x y) :
    nonuniqueDigraph.grade x y = 1 :=
  WeightedDigraph.ofGrade_grade_of_adj _ _ _ _ ((nonuniqueDigraph_adj x y).mp h)

private noncomputable def nonuniqueMap (x : ℝ) : Set ℝ := by
  classical
  exact if x = 1 then ({0, 2} : Set ℝ) else if x = 2 then ({2} : Set ℝ) else ({0} : Set ℝ)

private lemma nonuniqueMap_zero : nonuniqueMap 0 = ({0} : Set ℝ) := by
  dsimp only [nonuniqueMap]; split_ifs <;> norm_num at *

private lemma nonuniqueMap_one : nonuniqueMap 1 = ({0, 2} : Set ℝ) := by
  dsimp only [nonuniqueMap]; split_ifs <;> norm_num at *

private lemma nonuniqueMap_two : nonuniqueMap 2 = ({2} : Set ℝ) := by
  dsimp only [nonuniqueMap]; split_ifs <;> norm_num at *

private lemma nonunique_isGradedContraction :
    IsGradedContraction (dist : ℝ → ℝ → ℝ) nonuniqueDigraph ({0, 1, 2} : Set ℝ)
      (fun _ ↦ 1 / 2) nonuniqueMap := by
  have hcb : IsClosedBoundedMapOn (dist : ℝ → ℝ → ℝ) ({0, 1, 2} : Set ℝ) nonuniqueMap := by
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · rw [nonuniqueMap_zero]
      exact isClosedBoundedSub_singleton dist_self (by simp)
    · rw [nonuniqueMap_one]
      refine ⟨fun z hz ↦ by simp only [mem_insert_iff, mem_singleton_iff] at hz ⊢; tauto,
        ⟨0, by simp⟩, ((Set.finite_singleton (2 : ℝ)).insert 0).isClosed, ?_⟩
      rw [BMetric.isBoundedSet_iff]
      refine ⟨2, by norm_num, fun a ha b hb ↦ ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num [Real.dist_eq]
    · rw [nonuniqueMap_two]
      exact isClosedBoundedSub_singleton dist_self (by simp)
  refine ⟨⟨hcb, fun x y hx hy hadj hyF γ hγ v hv hdist ↦ ?_⟩,
    isRateProfile_const (by norm_num), fun x y hx hy hadj ↦ ?_⟩
  · have hgr : nonuniqueDigraph.grade x y = 1 := nonuniqueDigraph_grade_of_adj hadj
    rw [nonuniqueDigraph_adj] at hadj
    rcases hadj with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · rw [nonuniqueMap_zero, mem_singleton_iff] at hv; subst hv
        exact ⟨(nonuniqueDigraph_adj 0 0).mpr (Or.inl rfl),
          hgr.trans_le (nonuniqueDigraph_grade_of_adj
            ((nonuniqueDigraph_adj 0 0).mpr (Or.inl rfl))).ge⟩
      · exfalso
        rw [nonuniqueMap_one, mem_insert_iff, mem_singleton_iff] at hyF
        norm_num at hyF
      · rw [nonuniqueMap_two, mem_singleton_iff] at hv; subst hv
        exact ⟨(nonuniqueDigraph_adj 2 2).mpr (Or.inl rfl),
          hgr.trans_le (nonuniqueDigraph_grade_of_adj
            ((nonuniqueDigraph_adj 2 2).mpr (Or.inl rfl))).ge⟩
    · exfalso
      rw [nonuniqueMap_zero, mem_singleton_iff] at hyF
      norm_num at hyF
    · exfalso
      rw [nonuniqueMap_two, mem_singleton_iff] at hyF
      norm_num at hyF
  · have hgr : nonuniqueDigraph.grade x y = 1 := nonuniqueDigraph_grade_of_adj hadj
    rw [hgr]
    rw [nonuniqueDigraph_adj] at hadj
    rcases hadj with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [dist_self, mul_zero]
      exact (excess_self_eq_zero (d := (dist : ℝ → ℝ → ℝ)) (fun _ _ ↦ dist_nonneg) dist_self
        isRelaxedTriangleWith_one_dist (hcb hx).nonempty (hcb hx).isBoundedSet).le
    · rw [nonuniqueMap_zero, nonuniqueMap_one, excess_singleton_left]
      have h0 : BMetric.ptSetDist (dist : ℝ → ℝ → ℝ) 0 ({0, 2} : Set ℝ) = 0 := by
        refine le_antisymm ?_ (ptSetDist_nonneg_of_nonneg (fun _ _ ↦ dist_nonneg) 0 ⟨0, by simp⟩)
        exact (ptSetDist_le_of_mem_of_nonneg (fun _ _ ↦ dist_nonneg) 0
          (by simp : (0 : ℝ) ∈ ({0, 2} : Set ℝ))).trans_eq (dist_self 0)
      rw [h0]; positivity
    · rw [nonuniqueMap_two, nonuniqueMap_one, excess_singleton_left]
      have h0 : BMetric.ptSetDist (dist : ℝ → ℝ → ℝ) 2 ({0, 2} : Set ℝ) = 0 := by
        refine le_antisymm ?_ (ptSetDist_nonneg_of_nonneg (fun _ _ ↦ dist_nonneg) 2 ⟨2, by simp⟩)
        exact (ptSetDist_le_of_mem_of_nonneg (fun _ _ ↦ dist_nonneg) 2
          (by simp : (2 : ℝ) ∈ ({0, 2} : Set ℝ))).trans_eq (dist_self 2)
      rw [h0]; positivity

/-- **Non-uniqueness of fixed points (Proposition 3.12, `Beg.tex:416-430`)**: there exist a
generalized metric space $(X, d)$ satisfying the relaxed triangle inequality with constant
$M \ge 1$ and complete induced metric space, a closed subset $K \subseteq X$, a weighted digraph
$(G, w)$ whose level cut at $\alpha \in (0, 1]$ has finite symmetrized diameter $N(\alpha) < \infty$
and satisfies property $(A_\alpha)$, and a non-constant graded set-valued contraction $F$ on $K$
obeying $M \lambda_\alpha < 1$ with $\lambda_\alpha > 0$, whose fixed-point set
$\{x \in K \mid x \in F(x)\}$ contains two distinct points. -/
theorem exists_nonunique_fixedPt_of_isGradedContraction :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X)
      (M : ℝ) (d : X → X → ℝ) (K : Set X) (G : WeightedDigraph X)
      (lam : ℝ → ℝ) (F : X → Set X) (α : ℝ),
      IsGeneralizedMetric d ∧ IsRelaxedTriangleWith M d ∧
      IsClosed K ∧ α ∈ Set.Ioc 0 1 ∧
      G.levelCutDiam K α < ⊤ ∧ HasPropertyA G K α ∧
      IsGradedContraction d G K lam F ∧
      M * lam α < 1 ∧ 0 < lam α ∧
      (∃ u ∈ K, ∃ v ∈ K, F u ≠ F v) ∧
      ∃ x₁ ∈ K, ∃ x₂ ∈ K, x₁ ≠ x₂ ∧ x₁ ∈ F x₁ ∧ x₂ ∈ F x₂ := by
  have hK_fin : ({0, 1, 2} : Set ℝ).Finite :=
    ((Set.finite_singleton (2 : ℝ)).insert 1).insert 0
  have hadj01 : (nonuniqueDigraph.levelCut 1).Adj 0 1 := by
    rw [WeightedDigraph.levelCut_adj]
    have h1 : nonuniqueDigraph.Adj 0 1 :=
      (nonuniqueDigraph_adj 0 1).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    exact ⟨h1, (nonuniqueDigraph_grade_of_adj h1).ge⟩
  have hadj21 : (nonuniqueDigraph.levelCut 1).Adj 2 1 := by
    rw [WeightedDigraph.levelCut_adj]
    have h1 : nonuniqueDigraph.Adj 2 1 :=
      (nonuniqueDigraph_adj 2 1).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    exact ⟨h1, (nonuniqueDigraph_grade_of_adj h1).ge⟩
  have hdiam : nonuniqueDigraph.levelCutDiam ({0, 1, 2} : Set ℝ) 1 ≤ 2 := by
    rw [WeightedDigraph.levelCutDiam_def, Digraph.ediam_le_iff]
    intro u v
    have hu := u.2; have hv := v.2
    simp only [mem_insert_iff, mem_singleton_iff] at hu hv
    have e01 : ((nonuniqueDigraph.symmLevelCut 1).induce ({0, 1, 2} : Set ℝ)).Adj
        ⟨0, by simp⟩ ⟨1, by simp⟩ :=
      Digraph.induce_adj.mpr (.inl hadj01)
    have e10 : ((nonuniqueDigraph.symmLevelCut 1).induce ({0, 1, 2} : Set ℝ)).Adj
        ⟨1, by simp⟩ ⟨0, by simp⟩ :=
      Digraph.induce_adj.mpr (.inr hadj01)
    have e21 : ((nonuniqueDigraph.symmLevelCut 1).induce ({0, 1, 2} : Set ℝ)).Adj
        ⟨2, by simp⟩ ⟨1, by simp⟩ :=
      Digraph.induce_adj.mpr (.inl hadj21)
    have e12 : ((nonuniqueDigraph.symmLevelCut 1).induce ({0, 1, 2} : Set ℝ)).Adj
        ⟨1, by simp⟩ ⟨2, by simp⟩ :=
      Digraph.induce_adj.mpr (.inr hadj21)
    rcases hu with hu0 | hu1 | hu2 <;> rcases hv with hv0 | hv1 | hv2
    · have huv : u = v := Subtype.ext (hu0.trans hv0.symm); subst huv; simp
    · have hu' : u = ⟨0, by simp⟩ := Subtype.ext hu0
      have hv' : v = ⟨1, by simp⟩ := Subtype.ext hv1
      subst hu' hv'; exact (Digraph.edist_le_of_adj e01).trans (by norm_num)
    · have hu' : u = ⟨0, by simp⟩ := Subtype.ext hu0
      have hv' : v = ⟨2, by simp⟩ := Subtype.ext hv2
      subst hu' hv'
      calc _ ≤ _ + _ := Digraph.edist_triangle
              ((nonuniqueDigraph.symmLevelCut 1).induce ({0, 1, 2} : Set ℝ))
              ⟨0, by simp⟩ ⟨1, by simp⟩ ⟨2, by simp⟩
        _ ≤ 1 + 1 := add_le_add (Digraph.edist_le_of_adj e01) (Digraph.edist_le_of_adj e12)
        _ = 2 := by norm_num
    · have hu' : u = ⟨1, by simp⟩ := Subtype.ext hu1
      have hv' : v = ⟨0, by simp⟩ := Subtype.ext hv0
      subst hu' hv'; exact (Digraph.edist_le_of_adj e10).trans (by norm_num)
    · have huv : u = v := Subtype.ext (hu1.trans hv1.symm); subst huv; simp
    · have hu' : u = ⟨1, by simp⟩ := Subtype.ext hu1
      have hv' : v = ⟨2, by simp⟩ := Subtype.ext hv2
      subst hu' hv'; exact (Digraph.edist_le_of_adj e12).trans (by norm_num)
    · have hu' : u = ⟨2, by simp⟩ := Subtype.ext hu2
      have hv' : v = ⟨0, by simp⟩ := Subtype.ext hv0
      subst hu' hv'
      calc _ ≤ _ + _ := Digraph.edist_triangle
              ((nonuniqueDigraph.symmLevelCut 1).induce ({0, 1, 2} : Set ℝ))
              ⟨2, by simp⟩ ⟨1, by simp⟩ ⟨0, by simp⟩
        _ ≤ 1 + 1 := add_le_add (Digraph.edist_le_of_adj e21) (Digraph.edist_le_of_adj e10)
        _ = 2 := by norm_num
    · have hu' : u = ⟨2, by simp⟩ := Subtype.ext hu2
      have hv' : v = ⟨1, by simp⟩ := Subtype.ext hv1
      subst hu' hv'; exact (Digraph.edist_le_of_adj e21).trans (by norm_num)
    · have huv : u = v := Subtype.ext (hu2.trans hv2.symm); subst huv; simp
  refine ⟨ℝ, inferInstance, inferInstance, 1, dist, ({0, 1, 2} : Set ℝ), nonuniqueDigraph,
    (fun _ ↦ 1 / 2), nonuniqueMap, 1,
    isGeneralizedMetric_dist, isRelaxedTriangleWith_one_dist,
    hK_fin.isClosed, ⟨zero_lt_one, le_rfl⟩,
    hdiam.trans_lt (WithTop.coe_lt_top 2), hasPropertyA_of_finite nonuniqueDigraph hK_fin 1,
    nonunique_isGradedContraction, by norm_num, by norm_num,
    ⟨0, by simp, 2, by simp, ?_⟩,
    0, by simp, 2, by simp, by norm_num, ?_, ?_⟩
  · intro h_eq
    have h2 : (2 : ℝ) ∈ nonuniqueMap 2 := by rw [nonuniqueMap_two]; simp
    rw [← h_eq, nonuniqueMap_zero] at h2
    simp at h2
  · rw [nonuniqueMap_zero]; simp
  · rw [nonuniqueMap_two]; simp

end NonUniqueness

/-! ### Counterexamples to Exact Selection Without Lower Semicontinuity (Remark 3.6) -/

section ExactSelectionCounterexamples

private noncomputable def discontBumpDist (x y : ℝ) : ℝ := by
  classical exact if |x - y| = 1 then 2 else |x - y|

private lemma discontBumpDist_nonneg (x y : ℝ) : 0 ≤ discontBumpDist x y := by
  dsimp only [discontBumpDist]; split_ifs <;> positivity

private lemma abs_sub_le_discontBumpDist (x y : ℝ) : |x - y| ≤ discontBumpDist x y := by
  dsimp only [discontBumpDist]; split_ifs with h
  · linarith
  · exact le_rfl

private lemma discontBumpDist_le_two_mul_abs_sub (x y : ℝ) :
    discontBumpDist x y ≤ 2 * |x - y| := by
  dsimp only [discontBumpDist]; split_ifs with h
  · linarith
  · linarith [abs_nonneg (x - y)]

private lemma discontBumpDist_symm (x y : ℝ) : discontBumpDist x y = discontBumpDist y x := by
  dsimp only [discontBumpDist]; rw [abs_sub_comm]

private lemma discontBumpDist_eq_zero_iff (x y : ℝ) : discontBumpDist x y = 0 ↔ x = y := by
  dsimp only [discontBumpDist]; split_ifs with h
  · exact ⟨fun h2 ↦ by norm_num at h2, fun hxy ↦ by subst hxy; norm_num at h⟩
  · simp [sub_eq_zero]

private lemma isRelaxedTriangleWith_two_discontBumpDist :
    IsRelaxedTriangleWith 2 discontBumpDist := by
  refine ⟨by norm_num, fun x y z ↦ ?_⟩
  have h1 := discontBumpDist_le_two_mul_abs_sub x z
  have h2 := abs_sub_le_discontBumpDist x y
  have h3 := abs_sub_le_discontBumpDist y z
  have htri : |x - z| ≤ |x - y| + |y - z| := abs_sub_le x y z
  linarith

private lemma isGeneralizedMetric_discontBumpDist : IsGeneralizedMetric discontBumpDist := by
  refine ⟨discontBumpDist_nonneg, discontBumpDist_eq_zero_iff,
    HasSymmetryModulus.of_symm discontBumpDist_symm,
    isRelaxedTriangleWith_two_discontBumpDist.hasTriangleModulus, ?_⟩
  refine Filter.HasBasis.mk fun s ↦ ?_
  rw [Metric.mem_uniformity_dist]
  refine ⟨fun ⟨ε, hε, hs⟩ ↦
      ⟨min (ε / 2) (1 / 2), lt_min (half_pos hε) (by norm_num), fun ⟨x, y⟩ hxy ↦ ?_⟩,
    fun ⟨ε, hε, hs⟩ ↦ ⟨ε / 2, half_pos hε, fun {x y} hxy ↦ hs ?_⟩⟩
  · have hle : |x - y| ≤ discontBumpDist x y := abs_sub_le_discontBumpDist x y
    have hlt : dist x y < ε := by
      rw [Real.dist_eq]
      linarith [hle, hxy.1, min_le_left (ε / 2) (1 / 2)]
    exact hs hlt
  · have h2 : discontBumpDist x y ≤ 2 * |x - y| := discontBumpDist_le_two_mul_abs_sub x y
    have h2' : discontBumpDist y x ≤ 2 * |y - x| := discontBumpDist_le_two_mul_abs_sub y x
    rw [Real.dist_eq] at hxy
    rw [mem_entourage_iff]
    constructor <;> [linarith; (rw [abs_sub_comm] at hxy; linarith)]

/-- **Counterexample to infimum attainment on compact sets without lower semicontinuity
(Remark 3.6)**: there exist a complete generalized metric space $(X, d)$ obeying the relaxed
triangle inequality with $M = 2$, a point $a \in X$, and a nonempty compact set $B \subseteq X$
such that $\inf_{b \in B} d(a, b)$ is strictly smaller than $d(a, b)$ for every $b \in B$. -/
theorem exists_isCompact_not_attained_ptSetDist :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (M : ℝ) (d : X → X → ℝ)
      (a : X) (B : Set X),
      IsGeneralizedMetric d ∧ IsRelaxedTriangleWith M d ∧ B.Nonempty ∧ IsCompact B ∧
        ∀ b ∈ B, BMetric.ptSetDist d a B < d a b := by
  let B : Set ℝ := Set.Icc 1 2
  have hBne : B.Nonempty := ⟨1, by simp [B]⟩
  have hge1 : ∀ b ∈ B, 1 < discontBumpDist 0 b := by
    intro b hb
    rcases eq_or_lt_of_le hb.1 with rfl | hb1
    · simp [discontBumpDist]
    · have hne : |(0 : ℝ) - b| ≠ 1 := by
        rw [zero_sub, abs_neg, abs_of_pos (by linarith)]
        linarith
      rw [zero_sub, abs_neg] at hne
      dsimp only [discontBumpDist]
      rw [zero_sub, abs_neg]
      simp only [hne, ↓reduceIte]
      rw [abs_of_pos (by linarith)]
      exact hb1
  have hle1 : BMetric.ptSetDist discontBumpDist 0 B ≤ 1 := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let δ : ℝ := min (1 / 2) (ε / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hε)
    have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_lt : δ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
    have hbmem : 1 + δ ∈ B := ⟨by linarith, by linarith⟩
    have hne : |(0 : ℝ) - (1 + δ)| ≠ 1 := by
      rw [zero_sub, abs_neg, abs_of_pos (by linarith)]
      linarith
    rw [zero_sub, abs_neg] at hne
    have hdb : discontBumpDist 0 (1 + δ) = 1 + δ := by
      dsimp only [discontBumpDist]
      rw [zero_sub, abs_neg]
      simp only [hne, ↓reduceIte]
      rw [abs_of_pos (by linarith)]
    calc
      BMetric.ptSetDist discontBumpDist 0 B ≤ discontBumpDist 0 (1 + δ) :=
        ptSetDist_le_of_mem_of_nonneg discontBumpDist_nonneg 0 hbmem
      _ = 1 + δ := hdb
      _ < 1 + ε := by linarith
  refine ⟨ℝ, inferInstance, inferInstance, 2, discontBumpDist, 0, B,
    isGeneralizedMetric_discontBumpDist, isRelaxedTriangleWith_two_discontBumpDist,
    hBne, isCompact_Icc, fun b hb ↦ hle1.trans_lt (hge1 b hb)⟩

/-- **Counterexample to exact-selection orbits without lower semicontinuity (Remark 3.6 and
Proposition 3.9)**: there exist a complete generalized metric space $(X, d)$ with $M = 2$, a
closed subset $K \subseteq X$, a weighted digraph $(G, w)$ with property $(A_1)$ on $K$, and a
compact-valued graded set-valued contraction $F : K \to CB(K)$ with $M \lambda_1 < 1$ admitting
an initial edge $(x_0, x_1) \in E_1$ with $x_1 \in F(x_0)$, yet no $x_2 \in F(x_1)$ satisfies
$d(x_1, x_2) \le H(F(x_0), F(x_1))$. -/
theorem exists_compact_gradedContraction_no_exactStep :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (M : ℝ) (d : X → X → ℝ)
      (K : Set X) (G : WeightedDigraph X) (lam : ℝ → ℝ) (F : X → Set X)
      (α : ℝ) (x₀ x₁ : X),
      IsGeneralizedMetric d ∧ IsRelaxedTriangleWith M d ∧ IsClosed K ∧
      α ∈ Set.Ioc 0 1 ∧ M * lam α < 1 ∧ HasPropertyA G K α ∧
      IsGradedContraction d G K lam F ∧ (∀ x ∈ K, IsCompact (F x)) ∧
      x₀ ∈ K ∧ x₁ ∈ F x₀ ∧ (G.levelCut α).Adj x₀ x₁ ∧
      ¬ ∃ x₂ ∈ F x₁, d x₁ x₂ ≤ excess d (F x₀) (F x₁) := by
  let B : Set ℝ := Set.Icc 1 2
  let K : Set ℝ := ({0, 3} : Set ℝ) ∪ B
  have hK_closed : IsClosed K :=
    ((({0, 3} : Set ℝ).toFinite.isClosed).union isClosed_Icc)
  let adjRel : ℝ → ℝ → Prop := fun x y ↦
    x = y ∨ (x = 0 ∧ y = 3) ∨ (x = 3 ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ B)
  let G : WeightedDigraph ℝ :=
    WeightedDigraph.ofGrade ⟨adjRel⟩ (fun _ ↦ Or.inl rfl) (fun _ _ ↦ 1)
      (fun _ _ _ ↦ ⟨zero_lt_one, le_rfl⟩)
  have hG_adj : ∀ x y, G.Adj x y ↔ adjRel x y := fun x y ↦
    WeightedDigraph.ofGrade_adj ⟨adjRel⟩ (fun _ ↦ Or.inl rfl) (fun _ _ ↦ 1)
      (fun _ _ _ ↦ ⟨zero_lt_one, le_rfl⟩) x y
  have hG_grade : ∀ {x y}, G.Adj x y → G.grade x y = 1 := fun {x y} h ↦
    WeightedDigraph.ofGrade_grade_of_adj ⟨adjRel⟩ (fun _ ↦ Or.inl rfl) (fun _ _ ↦ 1)
      (fun _ _ _ ↦ ⟨zero_lt_one, le_rfl⟩) ((hG_adj x y).mp h)
  let lam : ℝ → ℝ := fun _ ↦ 1 / 3
  let F : ℝ → Set ℝ := fun x ↦ by classical exact if x = 0 then ({0, 3} : Set ℝ) else B
  have hF0 : F 0 = ({0, 3} : Set ℝ) := by dsimp only [F]; simp
  have hF_ne0 : ∀ {x : ℝ}, x ≠ 0 → F x = B := fun hx ↦ by dsimp only [F]; simp [hx]
  have hFcomp : ∀ x ∈ K, IsCompact (F x) := fun x _ ↦ by
    by_cases hx : x = 0
    · subst hx; rw [hF0]; exact ({0, 3} : Set ℝ).toFinite.isCompact
    · rw [hF_ne0 hx]; exact isCompact_Icc
  have hFcb : IsClosedBoundedMapOn discontBumpDist K F := fun x hx ↦ by
    by_cases hx0 : x = 0
    · subst hx0; rw [hF0]
      refine ⟨fun z hz ↦ Or.inl hz, ⟨0, by simp⟩,
        ({0, 3} : Set ℝ).toFinite.isClosed, ?_⟩
      exact isGeneralizedMetric_discontBumpDist.isBoundedSet_of_isCompact
        isRelaxedTriangleWith_two_discontBumpDist ({0, 3} : Set ℝ).toFinite.isCompact
    · rw [hF_ne0 hx0]
      refine ⟨fun z hz ↦ Or.inr hz, ⟨1, by simp [B]⟩, isClosed_Icc, ?_⟩
      exact isGeneralizedMetric_discontBumpDist.isBoundedSet_of_isCompact
        isRelaxedTriangleWith_two_discontBumpDist isCompact_Icc
  have hcompat : IsGradeCompatible discontBumpDist G K F := by
    refine ⟨hFcb, fun {x y} _ _ hadj hyF {γ} _ {v} hv _ ↦ ?_⟩
    have hgrade_eq : G.grade x y = 1 := hG_grade hadj
    have hadj_yv : G.Adj y v := by
      rw [hG_adj]
      by_cases hx0 : x = 0
      · subst hx0; rw [hF0] at hyF
        rcases hyF with rfl | rfl
        · rw [hF0] at hv
          rcases hv with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · rw [hF_ne0 (by norm_num)] at hv
          exact Or.inr (Or.inr (Or.inl ⟨rfl, hv⟩))
      · have hyB : y ∈ B := by rw [hF_ne0 hx0] at hyF; exact hyF
        have hy0 : y ≠ 0 := by rintro rfl; norm_num [B] at hyB
        rw [hF_ne0 hy0] at hv
        exact Or.inr (Or.inr (Or.inr ⟨hyB, hv⟩))
    exact ⟨hadj_yv, by linarith [hG_grade hadj_yv]⟩
  have hB_bdd : BMetric.IsBoundedSet discontBumpDist B :=
    isGeneralizedMetric_discontBumpDist.isBoundedSet_of_isCompact
      isRelaxedTriangleWith_two_discontBumpDist isCompact_Icc
  have h03_bdd : BMetric.IsBoundedSet discontBumpDist ({0, 3} : Set ℝ) := by
    have h0K : (0 : ℝ) ∈ K := Or.inl (by simp)
    simpa only [hF0] using hFcb.isBoundedSet h0K
  have hex03 : excess discontBumpDist (F 0) (F 3) ≤ 1 := by
    rw [hF0, hF_ne0 (by norm_num)]
    rw [excess_le_iff (A := ({0, 3} : Set ℝ)) (B := B) discontBumpDist_nonneg
      isRelaxedTriangleWith_two_discontBumpDist ⟨0, by simp⟩ h03_bdd ⟨1, by simp [B]⟩]
    intro a ha
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let δ : ℝ := min (1 / 2) (ε / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hε)
    have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_lt : δ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
    rcases ha with rfl | rfl
    · have hbmem : 1 + δ ∈ B := ⟨by linarith, by linarith⟩
      have hne : |(0 : ℝ) - (1 + δ)| ≠ 1 := by
        rw [zero_sub, abs_neg, abs_of_pos (by linarith)]; linarith
      rw [zero_sub, abs_neg] at hne
      have hdb : discontBumpDist 0 (1 + δ) = 1 + δ := by
        dsimp only [discontBumpDist]
        rw [zero_sub, abs_neg]
        simp only [hne, ↓reduceIte]
        rw [abs_of_pos (by linarith)]
      calc BMetric.ptSetDist discontBumpDist 0 B ≤ discontBumpDist 0 (1 + δ) :=
            ptSetDist_le_of_mem_of_nonneg discontBumpDist_nonneg 0 hbmem
        _ = 1 + δ := hdb
        _ < 1 + ε := by linarith
    · have hbmem : 2 - δ ∈ B := ⟨by linarith, by linarith⟩
      have hne : |(3 : ℝ) - (2 - δ)| ≠ 1 := by
        rw [abs_of_pos (by linarith)]; linarith
      have hdb : discontBumpDist 3 (2 - δ) = 1 + δ := by
        dsimp only [discontBumpDist]
        simp only [hne, ↓reduceIte]
        rw [abs_of_pos (by linarith)]; linarith
      calc BMetric.ptSetDist discontBumpDist 3 B ≤ discontBumpDist 3 (2 - δ) :=
            ptSetDist_le_of_mem_of_nonneg discontBumpDist_nonneg 3 hbmem
        _ = 1 + δ := hdb
        _ < 1 + ε := by linarith
  have hcontr : IsGradedContraction discontBumpDist G K lam F := by
    refine ⟨hcompat, isRateProfile_const ⟨by norm_num, by norm_num⟩, fun {x y} hx hy hadj ↦ ?_⟩
    rw [hG_adj] at hadj
    rcases hadj with rfl | ⟨rfl, rfl⟩ | ⟨rfl, hyB⟩ | ⟨hxB, hyB⟩
    · rw [excess_self_eq_zero discontBumpDist_nonneg
        (fun z ↦ (discontBumpDist_eq_zero_iff z z).mpr rfl)
        isRelaxedTriangleWith_two_discontBumpDist (hFcb.nonempty hx) (hFcb.isBoundedSet hx),
        (discontBumpDist_eq_zero_iff x x).mpr rfl, mul_zero]
    · have hd03 : discontBumpDist 0 3 = 3 := by
        dsimp only [discontBumpDist]; norm_num
      change excess discontBumpDist (F 0) (F 3) ≤ (1 / 3) * discontBumpDist 0 3
      rw [hd03]; linarith
    · rw [hF_ne0 (by norm_num), hF_ne0 (by rintro rfl; norm_num [B] at hyB)]
      rw [excess_self_eq_zero (A := B) discontBumpDist_nonneg
        (fun z ↦ (discontBumpDist_eq_zero_iff z z).mpr rfl)
        isRelaxedTriangleWith_two_discontBumpDist ⟨1, by simp [B]⟩ hB_bdd]
      exact mul_nonneg (by norm_num) (discontBumpDist_nonneg _ _)
    · rw [hF_ne0 (by rintro rfl; norm_num [B] at hxB),
        hF_ne0 (by rintro rfl; norm_num [B] at hyB)]
      rw [excess_self_eq_zero (A := B) discontBumpDist_nonneg
        (fun z ↦ (discontBumpDist_eq_zero_iff z z).mpr rfl)
        isRelaxedTriangleWith_two_discontBumpDist ⟨1, by simp [B]⟩ hB_bdd]
      exact mul_nonneg (by norm_num) (discontBumpDist_nonneg _ _)
  have hA : HasPropertyA G K 1 := by
    intro x xStar hxK hxStar _ htend
    have hmem : ∀ n, (G.levelCut 1).Adj (x n) xStar ↔ G.Adj (x n) xStar := fun n ↦ by
      rw [WeightedDigraph.levelCut_adj]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (hG_grade h).ge⟩⟩
    rcases hxStar with (rfl | rfl) | hxStarB
    · rcases Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num) with ⟨N, hN⟩
      refine ⟨fun k ↦ N + k, fun a b hab ↦ Nat.add_lt_add_left hab N, fun k ↦ (hmem _).mpr ?_⟩
      have hdist := hN (N + k) (Nat.le_add_right N k)
      rw [Real.dist_eq, sub_zero] at hdist
      have hxk : x (N + k) = 0 := by
        rcases hxK (N + k) with (h | h) | h
        · exact h
        · rw [h] at hdist; norm_num at hdist
        · have := h.1; rw [abs_of_nonneg (by linarith)] at hdist; linarith
      rw [hxk]; exact G.adj_self 0
    · rcases Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num) with ⟨N, hN⟩
      refine ⟨fun k ↦ N + k, fun a b hab ↦ Nat.add_lt_add_left hab N, fun k ↦ (hmem _).mpr ?_⟩
      have hdist := hN (N + k) (Nat.le_add_right N k)
      rw [Real.dist_eq] at hdist
      have hxk : x (N + k) = 3 := by
        rcases hxK (N + k) with (h | h) | h
        · rw [h] at hdist; norm_num at hdist
        · exact h
        · have := h.2; linarith [abs_lt.mp hdist]
      rw [hxk]; exact G.adj_self 3
    · rcases Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num) with ⟨N, hN⟩
      refine ⟨fun k ↦ N + k, fun a b hab ↦ Nat.add_lt_add_left hab N, fun k ↦ (hmem _).mpr ?_⟩
      have hdist := hN (N + k) (Nat.le_add_right N k)
      rw [Real.dist_eq] at hdist
      have hxkB : x (N + k) ∈ B := by
        rcases hxK (N + k) with (h | h) | h
        · rw [h] at hdist; linarith [hxStarB.1, abs_lt.mp hdist]
        · rw [h] at hdist; linarith [hxStarB.2, abs_lt.mp hdist]
        · exact h
      rw [hG_adj]
      exact Or.inr (Or.inr (Or.inr ⟨hxkB, hxStarB⟩))
  have hadj03 : (G.levelCut 1).Adj 0 3 := by
    rw [WeightedDigraph.levelCut_adj]
    have h1 : G.Adj 0 3 := (hG_adj 0 3).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    exact ⟨h1, (hG_grade h1).ge⟩
  refine ⟨ℝ, inferInstance, inferInstance, 2, discontBumpDist, K, G, lam, F, 1, 0, 3,
    isGeneralizedMetric_discontBumpDist, isRelaxedTriangleWith_two_discontBumpDist, hK_closed,
    ⟨zero_lt_one, le_rfl⟩, by norm_num [lam], hA, hcontr, hFcomp,
    Or.inl (by simp), by rw [hF0]; simp, hadj03, ?_⟩
  rintro ⟨x₂, hx₂, hle⟩
  rw [hF_ne0 (by norm_num)] at hx₂
  have hgt : 1 < discontBumpDist 3 x₂ := by
    dsimp only [discontBumpDist]
    split_ifs with h
    · norm_num
    · have : 1 < 3 - x₂ := by
        by_contra hle'
        have hx₂2 : x₂ = 2 := by linarith [hx₂.2]
        subst hx₂2; norm_num at h
      have hab : |3 - x₂| = 3 - x₂ := abs_of_nonneg (by linarith [hx₂.2])
      linarith
  linarith

end ExactSelectionCounterexamples

end Papers.arxiv_2610_32240
