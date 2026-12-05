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

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2610_32240.Preliminaries

/-!
# Graded Set-Valued Contractions and Fixed-Point Theorem on Weighted Digraphs

This module formalizes the core fixed-point theory for set-valued mappings on asymmetric
generalized metric spaces equipped with edge-graded reflexive digraphs: grade-compatibility of
mappings into $CB(K)$, non-increasing contraction-rate profiles $\{\lambda_\alpha\}_{\alpha \in
(0, 1]}$, graded set-valued contractions controlled via the one-sided excess $H(Fx, Fy)$, the
sequential level-cut reachability property $(A_\alpha)$, the canonical approximate selection orbit
and geometric convergence rate under $M \lambda_\alpha < 1$ (using positive super-exponential
approximate-selection slacks when $\lambda_\alpha = 0$ so that a single sequence satisfies the rate
bound across all $\lambda' \in (\lambda_\alpha, 1 / M)$), finite-step stationarity on arbitrary
finite subsets $K$ (including $|K| \le 1$), and the complete-graph set-valued contraction principle.

## Main declarations

- `IsGradeCompatible`, `isGradeCompatible_complete`
- `IsRateProfile`, `isRateProfile_const`
- `IsGradedContraction`, `excess_le_of_levelCut`
- `HasPropertyA`, `hasPropertyA_complete`,
  `eventually_eq_of_tendsto_of_finite`, `hasPropertyA_of_finite`
- `mem_image_of_tendsto_levelCut_orbit`,
  `dist_le_mul_div_sub_of_succ_bound`, `cauchySeq_of_succ_bound`
- `approxOrbit`, `rateConst`, `dist_approxOrbit_le_rateConst`,
  `sSup_dist_approxOrbit_le_rateConst`, `approxLimit`, `tendsto_approxOrbit`,
  `approxLimit_mem`, `approxLimit_mem_image`,
  `exists_fixedPt_and_rate_of_isGradedContraction`
- `eventually_eq_approxOrbit_of_finite`, `exists_fixedPt_of_excess_le_mul`

## Source correspondence

- `Beg.tex`, Section `\label{sec:main}` and
  Section `\label{sec:applications}`:
  - `\label{def:compatible}`: `IsGradeCompatible`, `isGradeCompatible_def`,
    `isGradeCompatible_iff`, `IsGradeCompatible.isClosedBoundedMapOn`,
    `IsGradeCompatible.adj_and_grade_le`, `isGradeCompatible_complete`.
  - `\label{def:contraction}`, `\eqref{eq:contraction}`: `IsRateProfile`, `isRateProfile_def`,
    `isRateProfile_iff`, `IsRateProfile.mem_Ico`, `IsRateProfile.nonneg`, `IsRateProfile.lt_one`,
    `IsRateProfile.antitoneOn`, `isRateProfile_const`, `IsGradedContraction`,
    `isGradedContraction_def`, `isGradedContraction_iff`, `IsGradedContraction.isGradeCompatible`,
    `IsGradedContraction.isClosedBoundedMapOn`, `IsGradedContraction.isRateProfile`,
    `IsGradedContraction.excess_le`, `excess_le_of_levelCut`.
  - `\label{def:propertyA}`: `HasPropertyA`, `hasPropertyA_def`, `hasPropertyA_iff`,
    `hasPropertyA_complete`, `eventually_eq_of_tendsto_of_finite`, `hasPropertyA_of_finite`.
  - `\label{thm:main}`, `\eqref{eq:hyp}`, `\eqref{eq:rate}`:
    `mem_image_of_tendsto_levelCut_orbit`, `dist_le_mul_div_sub_of_succ_bound`,
    `cauchySeq_of_succ_bound`, `approxOrbit`, `approxOrbit_zero`, `approxOrbit_one`,
    `approxOrbit_mem`, `approxOrbit_succ_mem_image`, `approxOrbit_levelCut_adj`,
    `approxOrbit_grade_mono`, `rateConst`, `rateConst_def`, `rateConst_pos`,
    `dist_approxOrbit_le_rateConst`, `bddAbove_dist_approxOrbit`,
    `sSup_dist_approxOrbit_le_rateConst`, `approxLimit`, `tendsto_approxOrbit`, `approxLimit_mem`,
    `approxLimit_mem_image`, `exists_fixedPt_and_rate_of_isGradedContraction`.
  - `\label{cor:finite}`: `eventually_eq_approxOrbit_of_finite`.
  - `\label{prop:complete}`: `exists_fixedPt_of_excess_le_mul`.

## Formalization Notes

None.
-/

public section

open Filter Function Set
open scoped Topology Uniformity

namespace Papers.arxiv_2610_32240

/-! ### Grade-Compatibility, Rate Profiles, Graded Contractions, and Property $(A_\alpha)$ -/

section Definitions

section Topological
variable {X : Type*} [TopologicalSpace X]

/-- A set-valued map $F$ on $K \subseteq X$ is *grade-compatible* with $(G, w)$ if $F$ maps $K$
into $CB(K)$ and, whenever $x, y \in K$ satisfy $(x, y) \in E(G)$ and $y \in F(x)$, every
approximate successor $v \in F(y)$ with $d(y, v) \le H(Fx, Fy) + \gamma$ ($\gamma > 0$) satisfies
$(y, v) \in E(G)$ and $w(x, y) \le w(y, v)$. -/
@[expose]
def IsGradeCompatible (d : X → X → ℝ) (G : WeightedDigraph X) (K : Set X)
    (F : X → Set X) : Prop :=
  IsClosedBoundedMapOn d K F ∧
    ∀ ⦃x y : X⦄, x ∈ K → y ∈ K → G.Adj x y → y ∈ F x →
      ∀ ⦃γ : ℝ⦄, 0 < γ → ∀ ⦃v : X⦄, v ∈ F y →
        d y v ≤ excess d (F x) (F y) + γ → G.Adj y v ∧ G.grade x y ≤ G.grade y v

lemma isGradeCompatible_def (d : X → X → ℝ) (G : WeightedDigraph X) (K : Set X)
    (F : X → Set X) :
    IsGradeCompatible d G K F =
      (IsClosedBoundedMapOn d K F ∧
        ∀ ⦃x y : X⦄, x ∈ K → y ∈ K → G.Adj x y → y ∈ F x →
          ∀ ⦃γ : ℝ⦄, 0 < γ → ∀ ⦃v : X⦄, v ∈ F y →
            d y v ≤ excess d (F x) (F y) + γ → G.Adj y v ∧ G.grade x y ≤ G.grade y v) := rfl

@[grind =]
lemma isGradeCompatible_iff {d : X → X → ℝ} {G : WeightedDigraph X} {K : Set X}
    {F : X → Set X} :
    IsGradeCompatible d G K F ↔
      IsClosedBoundedMapOn d K F ∧
        ∀ ⦃x y : X⦄, x ∈ K → y ∈ K → G.Adj x y → y ∈ F x →
          ∀ ⦃γ : ℝ⦄, 0 < γ → ∀ ⦃v : X⦄, v ∈ F y →
            d y v ≤ excess d (F x) (F y) + γ → G.Adj y v ∧ G.grade x y ≤ G.grade y v := Iff.rfl

/-- Every grade-compatible mapping on $K$ takes $CB(K)$-values on $K$. -/
lemma IsGradeCompatible.isClosedBoundedMapOn {d : X → X → ℝ} {G : WeightedDigraph X}
    {K : Set X} {F : X → Set X} (hF : IsGradeCompatible d G K F) :
    IsClosedBoundedMapOn d K F := hF.1

/-- Approximate-selection edge and grade preservation under `IsGradeCompatible`. -/
lemma IsGradeCompatible.adj_and_grade_le {d : X → X → ℝ} {G : WeightedDigraph X} {K : Set X}
    {F : X → Set X} (hF : IsGradeCompatible d G K F) {x y : X} (hx : x ∈ K) (hy : y ∈ K)
    (hadj : G.Adj x y) (hyFx : y ∈ F x) {γ : ℝ} (hγ : 0 < γ) {v : X} (hv : v ∈ F y)
    (hdist : d y v ≤ excess d (F x) (F y) + γ) :
    G.Adj y v ∧ G.grade x y ≤ G.grade y v :=
  hF.2 hx hy hadj hyFx hγ hv hdist

/-- Every $CB(K)$-valued mapping on $K$ is grade-compatible with `WeightedDigraph.complete X`. -/
theorem isGradeCompatible_complete {d : X → X → ℝ} {K : Set X} {F : X → Set X}
    (hF : IsClosedBoundedMapOn d K F) :
    IsGradeCompatible d (WeightedDigraph.complete X) K F := by
  refine ⟨hF, fun _ _ _ _ _ _ _ _ _ _ _ ↦ ⟨WeightedDigraph.complete_adj _ _, ?_⟩⟩
  simp only [WeightedDigraph.complete_grade, le_rfl]

end Topological

/-- A *rate profile* $\{\lambda_\alpha\}_{\alpha \in (0, 1]}$ maps $(0, 1]$ into $[0, 1)$ and is
antitone on $(0, 1]$. -/
@[expose]
def IsRateProfile (lam : ℝ → ℝ) : Prop :=
  (∀ ⦃α : ℝ⦄, α ∈ Set.Ioc 0 1 → lam α ∈ Set.Ico 0 1) ∧ AntitoneOn lam (Set.Ioc 0 1)

lemma isRateProfile_def (lam : ℝ → ℝ) :
    IsRateProfile lam =
      ((∀ ⦃α : ℝ⦄, α ∈ Set.Ioc 0 1 → lam α ∈ Set.Ico 0 1) ∧ AntitoneOn lam (Set.Ioc 0 1)) := rfl

@[grind =]
lemma isRateProfile_iff {lam : ℝ → ℝ} :
    IsRateProfile lam ↔
      (∀ ⦃α : ℝ⦄, α ∈ Set.Ioc 0 1 → lam α ∈ Set.Ico 0 1) ∧ AntitoneOn lam (Set.Ioc 0 1) :=
  Iff.rfl

/-- Values of a rate profile on $(0, 1]$ belong to $[0, 1)$. -/
lemma IsRateProfile.mem_Ico {lam : ℝ → ℝ} (h : IsRateProfile lam) {α : ℝ}
    (hα : α ∈ Set.Ioc 0 1) : lam α ∈ Set.Ico 0 1 := h.1 hα

/-- Values of a rate profile on $(0, 1]$ are nonnegative. -/
lemma IsRateProfile.nonneg {lam : ℝ → ℝ} (h : IsRateProfile lam) {α : ℝ}
    (hα : α ∈ Set.Ioc 0 1) : 0 ≤ lam α := (h.mem_Ico hα).1

/-- Values of a rate profile on $(0, 1]$ are strictly less than $1$. -/
lemma IsRateProfile.lt_one {lam : ℝ → ℝ} (h : IsRateProfile lam) {α : ℝ}
    (hα : α ∈ Set.Ioc 0 1) : lam α < 1 := (h.mem_Ico hα).2

/-- A rate profile is antitone on $(0, 1]$. -/
lemma IsRateProfile.antitoneOn {lam : ℝ → ℝ} (h : IsRateProfile lam) :
    AntitoneOn lam (Set.Ioc 0 1) := h.2

/-- Every constant $\lambda_0 \in [0, 1)$ defines a valid `IsRateProfile`. -/
theorem isRateProfile_const {lam₀ : ℝ} (h : lam₀ ∈ Set.Ico 0 1) :
    IsRateProfile (fun _ ↦ lam₀) :=
  ⟨fun _ _ ↦ h, fun _ _ _ _ _ ↦ le_rfl⟩

section ContractionAndPropertyA
variable {X : Type*} [TopologicalSpace X]

/-- A set-valued map $F$ on $K \subseteq X$ is a *graded set-valued contraction* with respect to
$(G, w)$ and rate profile `lam` if $F$ is grade-compatible, `lam` is a rate profile, and
$H(Fx, Fy) \le \lambda_{w(x, y)} d(x, y)$ along every directed edge $(x, y) \in E(G)$ in $K$. -/
@[expose]
def IsGradedContraction (d : X → X → ℝ) (G : WeightedDigraph X) (K : Set X) (lam : ℝ → ℝ)
    (F : X → Set X) : Prop :=
  IsGradeCompatible d G K F ∧ IsRateProfile lam ∧
    ∀ ⦃x y : X⦄, x ∈ K → y ∈ K → G.Adj x y → excess d (F x) (F y) ≤ lam (G.grade x y) * d x y

lemma isGradedContraction_def (d : X → X → ℝ) (G : WeightedDigraph X) (K : Set X)
    (lam : ℝ → ℝ) (F : X → Set X) :
    IsGradedContraction d G K lam F =
      (IsGradeCompatible d G K F ∧ IsRateProfile lam ∧
        ∀ ⦃x y : X⦄, x ∈ K → y ∈ K → G.Adj x y →
          excess d (F x) (F y) ≤ lam (G.grade x y) * d x y) := rfl

@[grind =]
lemma isGradedContraction_iff {d : X → X → ℝ} {G : WeightedDigraph X} {K : Set X}
    {lam : ℝ → ℝ} {F : X → Set X} :
    IsGradedContraction d G K lam F ↔
      IsGradeCompatible d G K F ∧ IsRateProfile lam ∧
        ∀ ⦃x y : X⦄, x ∈ K → y ∈ K → G.Adj x y →
          excess d (F x) (F y) ≤ lam (G.grade x y) * d x y := Iff.rfl

/-- Every graded contraction is grade-compatible with $(G, w)$. -/
lemma IsGradedContraction.isGradeCompatible {d : X → X → ℝ} {G : WeightedDigraph X} {K : Set X}
    {lam : ℝ → ℝ} {F : X → Set X} (h : IsGradedContraction d G K lam F) :
    IsGradeCompatible d G K F := h.1

/-- Every graded contraction on $K$ maps $K$ into $CB(K)$. -/
lemma IsGradedContraction.isClosedBoundedMapOn {d : X → X → ℝ} {G : WeightedDigraph X}
    {K : Set X} {lam : ℝ → ℝ} {F : X → Set X} (h : IsGradedContraction d G K lam F) :
    IsClosedBoundedMapOn d K F := h.1.isClosedBoundedMapOn

/-- The rate function of a graded contraction satisfies `IsRateProfile`. -/
lemma IsGradedContraction.isRateProfile {d : X → X → ℝ} {G : WeightedDigraph X} {K : Set X}
    {lam : ℝ → ℝ} {F : X → Set X} (h : IsGradedContraction d G K lam F) :
    IsRateProfile lam := h.2.1

/-- Edgewise one-sided excess bound $H(Fx, Fy) \le \lambda_{w(x, y)} d(x, y)$ for a graded
contraction. -/
lemma IsGradedContraction.excess_le {d : X → X → ℝ} {G : WeightedDigraph X} {K : Set X}
    {lam : ℝ → ℝ} {F : X → Set X} (h : IsGradedContraction d G K lam F) {x y : X}
    (hx : x ∈ K) (hy : y ∈ K) (hadj : G.Adj x y) :
    excess d (F x) (F y) ≤ lam (G.grade x y) * d x y := h.2.2 hx hy hadj

/-- Along any $\alpha$-level-cut edge $(x, y) \in E_\alpha$ in $K$ with $\alpha \in (0, 1]$ and
nonnegative $d$, a graded contraction obeys $H(Fx, Fy) \le \lambda_\alpha d(x, y)$. -/
theorem excess_le_of_levelCut {d : X → X → ℝ} (hnonneg : ∀ x y, 0 ≤ d x y)
    {G : WeightedDigraph X} {K : Set X} {lam : ℝ → ℝ} {F : X → Set X}
    (hF : IsGradedContraction d G K lam F) {α : ℝ} (hα : α ∈ Set.Ioc 0 1) {x y : X}
    (hx : x ∈ K) (hy : y ∈ K) (hadj : (G.levelCut α).Adj x y) :
    excess d (F x) (F y) ≤ lam α * d x y := by
  rw [WeightedDigraph.levelCut_adj] at hadj
  have hlam : lam (G.grade x y) ≤ lam α :=
    hF.isRateProfile.antitoneOn hα (G.grade_mem_Ioc hadj.1) hadj.2
  exact (hF.excess_le hx hy hadj.1).trans (mul_le_mul_of_nonneg_right hlam (hnonneg x y))

/-- Sequential reachability *property $(A_\alpha)$* on $K$: every sequence $(x_n)$ in $K$ with
$(x_n, x_{n+1}) \in E_\alpha$ for all $n$ converging to $x^\ast \in K$ admits a subsequence
$(x_{\varphi(k)})$ with $(x_{\varphi(k)}, x^\ast) \in E_\alpha$ for all $k$. -/
@[expose]
def HasPropertyA (G : WeightedDigraph X) (K : Set X) (α : ℝ) : Prop :=
  ∀ ⦃x : ℕ → X⦄ ⦃xStar : X⦄, (∀ n, x n ∈ K) → xStar ∈ K →
    (∀ n, (G.levelCut α).Adj (x n) (x (n + 1))) → Tendsto x atTop (nhds xStar) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, (G.levelCut α).Adj (x (φ k)) xStar

lemma hasPropertyA_def (G : WeightedDigraph X) (K : Set X) (α : ℝ) :
    HasPropertyA G K α =
      (∀ ⦃x : ℕ → X⦄ ⦃xStar : X⦄, (∀ n, x n ∈ K) → xStar ∈ K →
        (∀ n, (G.levelCut α).Adj (x n) (x (n + 1))) → Tendsto x atTop (nhds xStar) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, (G.levelCut α).Adj (x (φ k)) xStar) := rfl

@[grind =]
lemma hasPropertyA_iff {G : WeightedDigraph X} {K : Set X} {α : ℝ} :
    HasPropertyA G K α ↔
      ∀ ⦃x : ℕ → X⦄ ⦃xStar : X⦄, (∀ n, x n ∈ K) → xStar ∈ K →
        (∀ n, (G.levelCut α).Adj (x n) (x (n + 1))) → Tendsto x atTop (nhds xStar) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, (G.levelCut α).Adj (x (φ k)) xStar := Iff.rfl

/-- On `WeightedDigraph.complete X`, property $(A_\alpha)$ holds on every subset $K$ whenever
$\alpha \le 1$. -/
theorem hasPropertyA_complete (K : Set X) {α : ℝ} (hα : α ≤ 1) :
    HasPropertyA (WeightedDigraph.complete X) K α := by
  intro _ _ _ _ _ _
  refine ⟨id, strictMono_id, fun _ ↦ ?_⟩
  rw [WeightedDigraph.levelCut_adj]
  exact ⟨WeightedDigraph.complete_adj _ _, by simpa only [WeightedDigraph.complete_grade] using hα⟩

/-- In a $T_1$ topological space, every convergent sequence contained in a finite subset $K$ is
eventually constant and equal to its limit. -/
theorem eventually_eq_of_tendsto_of_finite [T1Space X] {K : Set X} (hK : K.Finite)
    {x : ℕ → X} (hx : ∀ n, x n ∈ K) {xStar : X} (htend : Tendsto x atTop (nhds xStar)) :
    ∃ N : ℕ, ∀ n ≥ N, x n = xStar := by
  have hnhds : (K \ {xStar})ᶜ ∈ nhds xStar :=
    hK.sdiff.isClosed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl
  rcases eventually_atTop.mp (htend hnhds) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  by_contra hne
  exact hN n hn ⟨hx n, hne⟩

/-- On any finite subset $K$ of a Hausdorff space, every weighted digraph $(G, w)$ satisfies
property $(A_\alpha)$ at every threshold $\alpha \in \mathbb{R}$. -/
theorem hasPropertyA_of_finite [T2Space X] (G : WeightedDigraph X) {K : Set X} (hK : K.Finite)
    (α : ℝ) : HasPropertyA G K α := by
  intro x xStar hx _ hadj htend
  rcases eventually_eq_of_tendsto_of_finite hK hx htend with ⟨N, hN⟩
  refine ⟨fun k ↦ N + k, fun a b hab ↦ Nat.add_lt_add_left hab N, fun k ↦ ?_⟩
  have heq : x (N + k + 1) = xStar := hN (N + k + 1) (by omega)
  simpa only [heq] using hadj (N + k)

end ContractionAndPropertyA
end Definitions

/-! ### Reusable Limit Fixed-Point Step and Geometric Relaxed-Triangle Chain Bound -/

section ReusableSteps
variable {X : Type*} [UniformSpace X]

/-- Limit fixed-point principle along a level-cut selection orbit: if $F$ is a graded contraction,
$(G, w)$ satisfies property $(A_\alpha)$ on $K$ with $\alpha \in (0, 1]$, and $(x_n)$ is a
sequence in $K$ satisfying $x_{n+1} \in F(x_n)$, $(x_n, x_{n+1}) \in E_\alpha$, and
$x_n \to x^\ast \in K$, then $x^\ast \in F(x^\ast)$. -/
theorem mem_image_of_tendsto_levelCut_orbit {M : ℝ} {d : X → X → ℝ}
    (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d) {G : WeightedDigraph X}
    {K : Set X} {lam : ℝ → ℝ} {F : X → Set X} (hF : IsGradedContraction d G K lam F)
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (hA : HasPropertyA G K α) {x : ℕ → X} {xStar : X}
    (hxK : ∀ n, x n ∈ K) (hxStar : xStar ∈ K) (hxF : ∀ n, x (n + 1) ∈ F (x n))
    (hadj : ∀ n, (G.levelCut α).Adj (x n) (x (n + 1)))
    (htend : Tendsto x atTop (nhds xStar)) :
    xStar ∈ F xStar := by
  have hFxStar := hF.isClosedBoundedMapOn hxStar
  rw [hd.mem_iff_ptSetDist_eq_zero hFxStar.nonempty hFxStar.isClosed]
  rcases hA hxK hxStar hadj htend with ⟨φ, hφ, hφ_adj⟩
  rcases (hd.tendsto_nhds_iff.mp htend) with ⟨htL, htR⟩
  have hbound : ∀ k : ℕ, BMetric.ptSetDist d xStar (F xStar) ≤
      M * (d xStar (x (φ k + 1)) + lam α * d (x (φ k)) xStar) := fun k ↦ by
    have htri := ptSetDist_le_mul_add_of_relaxedTriangle hd.nonneg hM xStar (x (φ k + 1))
      hFxStar.nonempty
    have hexcess : BMetric.ptSetDist d (x (φ k + 1)) (F xStar) ≤
        excess d (F (x (φ k))) (F xStar) :=
      ptSetDist_le_excess hd.nonneg hM (hF.isClosedBoundedMapOn.isBoundedSet (hxK (φ k)))
        hFxStar.nonempty (hxF (φ k))
    have hcontr := excess_le_of_levelCut hd.nonneg hF hα (hxK (φ k)) hxStar (hφ_adj k)
    exact htri.trans (mul_le_mul_of_nonneg_left (by linarith) hM.nonneg)
  have ht_subL : Tendsto (fun k ↦ d (x (φ k)) xStar) atTop (nhds 0) :=
    htL.comp hφ.tendsto_atTop
  have ht_subR : Tendsto (fun k ↦ d xStar (x (φ k + 1))) atTop (nhds 0) :=
    htR.comp (tendsto_atTop_mono (fun k ↦ Nat.le_succ (φ k)) hφ.tendsto_atTop)
  have ht_rhs : Tendsto (fun k ↦ M * (d xStar (x (φ k + 1)) + lam α * d (x (φ k)) xStar))
      atTop (nhds 0) := by
    simpa using (ht_subR.add (ht_subL.const_mul (lam α))).const_mul M
  exact le_antisymm (ge_of_tendsto ht_rhs (Eventually.of_forall hbound))
    (ptSetDist_nonneg_of_nonneg hd.nonneg xStar hFxStar.nonempty)

/-- Quantitative relaxed-triangle geometric chain bound: if $d(x_n, x_{n+1}) \le C_1 q^n$ for all
$n \in \mathbb{N}$ with $C_1 \ge 0$, $q \ge 0$, and $M q < 1$, then
$d(x_n, x_m) \le \frac{M C_1}{1 - M q} q^n$ for all $n \le m$. -/
theorem dist_le_mul_div_sub_of_succ_bound {M C₁ q : ℝ} {d : X → X → ℝ}
    (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d) (hC₁ : 0 ≤ C₁) (hq : 0 ≤ q)
    (hMq : M * q < 1) {x : ℕ → X} (hsucc : ∀ n, d (x n) (x (n + 1)) ≤ C₁ * q ^ n)
    {n m : ℕ} (hnm : n ≤ m) :
    d (x n) (x m) ≤ (M * C₁ / (1 - M * q)) * q ^ n := by
  have hden : 0 < 1 - M * q := sub_pos.mpr hMq
  set C : ℝ := M * C₁ / (1 - M * q)
  have hC0 : 0 ≤ C := div_nonneg (mul_nonneg hM.nonneg hC₁) hden.le
  have hchain : ∀ p n : ℕ, d (x n) (x (n + p)) ≤ C * q ^ n := by
    intro p
    induction p with
    | zero =>
      intro k
      rw [Nat.add_zero, hd.self]
      exact mul_nonneg hC0 (pow_nonneg hq k)
    | succ p ih =>
      intro k
      have hidx : k + (p + 1) = (k + 1) + p := by omega
      rw [hidx]
      have hstep : d (x k) (x ((k + 1) + p)) ≤ M * (C₁ * q ^ k + C * q ^ (k + 1)) :=
        (hM.triangle (x k) (x (k + 1)) (x ((k + 1) + p))).trans
          (mul_le_mul_of_nonneg_left (add_le_add (hsucc k) (ih (k + 1))) hM.nonneg)
      have hid : M * (C₁ + C * q) = C := by
        dsimp only [C]
        field_simp [hden.ne']
        ring
      calc
        d (x k) (x ((k + 1) + p)) ≤ M * (C₁ * q ^ k + C * q ^ (k + 1)) := hstep
        _ = M * (C₁ + C * q) * q ^ k := by rw [pow_succ]; ring
        _ = C * q ^ k := by rw [hid]
  rcases Nat.exists_eq_add_of_le hnm with ⟨p, rfl⟩
  exact hchain p n

/-- Any sequence $(x_n)$ in a generalized metric space obeying $d(x_n, x_{n+1}) \le C_1 q^n$ with
$C_1 \ge 0$, $q \ge 0$, and $M q < 1$ is Cauchy in the induced uniformity. -/
theorem cauchySeq_of_succ_bound {M C₁ q : ℝ} {d : X → X → ℝ} (hd : IsGeneralizedMetric d)
    (hM : IsRelaxedTriangleWith M d) (hC₁ : 0 ≤ C₁) (hq : 0 ≤ q) (hMq : M * q < 1)
    {x : ℕ → X} (hsucc : ∀ n, d (x n) (x (n + 1)) ≤ C₁ * q ^ n) :
    CauchySeq x := by
  rw [hd.cauchySeq_iff]
  have hq1 : q < 1 := (le_mul_of_one_le_left hq hM.one_le).trans_lt hMq
  have htend : Tendsto (fun n : ℕ ↦ (M * C₁ / (1 - M * q)) * q ^ n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).const_mul (M * C₁ / (1 - M * q))
  intro ε hε
  rcases eventually_atTop.mp (htend.eventually (gt_mem_nhds hε)) with ⟨N, hN⟩
  exact ⟨N, fun n hn m hnm ↦
    (dist_le_mul_div_sub_of_succ_bound hd hM hC₁ hq hMq hsucc hnm).trans (hN n hn).le⟩

end ReusableSteps

/-! ### Canonical Approximate Selection Orbit, Rate Constant, and Main Fixed-Point Theorem -/

section MainTheorem

private noncomputable def orbitSlack (lamAlpha : ℝ) (k : ℕ) : ℝ := by
  classical
  exact if lamAlpha = 0 then (1 / ((k : ℝ) + 2)) ^ (k + 1) else lamAlpha ^ k

private lemma orbitSlack_pos {lamAlpha : ℝ} (hnonneg : 0 ≤ lamAlpha) (k : ℕ) :
    0 < orbitSlack lamAlpha k := by
  dsimp only [orbitSlack]
  split_ifs with h0
  · positivity
  · exact pow_pos (lt_of_le_of_ne hnonneg (Ne.symm h0)) k

section OrbitConstruction
variable {X : Type*} [UniformSpace X] {M : ℝ} {d : X → X → ℝ} {G : WeightedDigraph X}
  {K : Set X} {lam : ℝ → ℝ} {F : X → Set X} {α : ℝ} {x₀ x₁ : X}

private lemma exists_orbitStep (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d)
    (hF : IsGradedContraction d G K lam F) (hα : α ∈ Set.Ioc 0 1) (k : ℕ)
    (s : {p : X × X // p.1 ∈ K ∧ p.2 ∈ F p.1 ∧ (G.levelCut α).Adj p.1 p.2}) :
    ∃ w ∈ F s.1.2,
      d s.1.2 w ≤ excess d (F s.1.1) (F s.1.2) + orbitSlack (lam α) k ∧
      (G.levelCut α).Adj s.1.2 w ∧ G.grade s.1.1 s.1.2 ≤ G.grade s.1.2 w := by
  have hu : s.1.1 ∈ K := s.2.1
  have hvF : s.1.2 ∈ F s.1.1 := s.2.2.1
  have hv : s.1.2 ∈ K := hF.isClosedBoundedMapOn.subset hu hvF
  have hγ : 0 < orbitSlack (lam α) k := orbitSlack_pos (hF.isRateProfile.nonneg hα) k
  rcases exists_dist_le_excess_add hd.nonneg hM (hF.isClosedBoundedMapOn hu)
      (hF.isClosedBoundedMapOn hv) hvF hγ with ⟨w, hwF, hw_dist⟩
  have hadj_cut := (WeightedDigraph.levelCut_adj G α s.1.1 s.1.2).mp s.2.2.2
  have hcompat := hF.isGradeCompatible.adj_and_grade_le hu hv hadj_cut.1 hvF hγ hwF hw_dist
  exact ⟨w, hwF, hw_dist,
    (WeightedDigraph.levelCut_adj G α s.1.2 w).mpr ⟨hcompat.1, hadj_cut.2.trans hcompat.2⟩,
    hcompat.2⟩

private noncomputable def orbitStep (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d)
    (hF : IsGradedContraction d G K lam F) (hα : α ∈ Set.Ioc 0 1) (k : ℕ)
    (s : {p : X × X // p.1 ∈ K ∧ p.2 ∈ F p.1 ∧ (G.levelCut α).Adj p.1 p.2}) :
    {p : X × X // p.1 ∈ K ∧ p.2 ∈ F p.1 ∧ (G.levelCut α).Adj p.1 p.2} :=
  let hex := exists_orbitStep hd hM hF hα k s
  ⟨(s.1.2, Classical.choose hex), hF.isClosedBoundedMapOn.subset s.2.1 s.2.2.1,
    (Classical.choose_spec hex).1, (Classical.choose_spec hex).2.2.1⟩

private noncomputable def orbitPair (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d)
    (hF : IsGradedContraction d G K lam F) (hα : α ∈ Set.Ioc 0 1) (hx₀ : x₀ ∈ K)
    (hx₁ : x₁ ∈ F x₀) (he₀ : (G.levelCut α).Adj x₀ x₁) :
    ℕ → {p : X × X // p.1 ∈ K ∧ p.2 ∈ F p.1 ∧ (G.levelCut α).Adj p.1 p.2}
  | 0 => ⟨(x₀, x₁), hx₀, hx₁, he₀⟩
  | k + 1 => orbitStep hd hM hF hα k (orbitPair hd hM hF hα hx₀ hx₁ he₀ k)

/-- Canonical approximate-selection sequence $(x_n)_{n \in \mathbb{N}}$ launched from an initial
edge $(x_0, x_1) \in E_\alpha$ with $x_0 \in K$ and $x_1 \in F(x_0)$, constructed independently
of any auxiliary rate $\lambda' \in (\lambda_\alpha, 1 / M)$. -/
noncomputable def approxOrbit (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d)
    (hF : IsGradedContraction d G K lam F) (hα : α ∈ Set.Ioc 0 1) (hx₀ : x₀ ∈ K)
    (hx₁ : x₁ ∈ F x₀) (he₀ : (G.levelCut α).Adj x₀ x₁) (n : ℕ) : X :=
  (orbitPair hd hM hF hα hx₀ hx₁ he₀ n).1.1

private lemma approxOrbit_zero_aux (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d)
    (hF : IsGradedContraction d G K lam F) (hα : α ∈ Set.Ioc 0 1) (hx₀ : x₀ ∈ K)
    (hx₁ : x₁ ∈ F x₀) (he₀ : (G.levelCut α).Adj x₀ x₁) :
    approxOrbit hd hM hF hα hx₀ hx₁ he₀ 0 = x₀ := rfl

private lemma approxOrbit_one_aux (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d)
    (hF : IsGradedContraction d G K lam F) (hα : α ∈ Set.Ioc 0 1) (hx₀ : x₀ ∈ K)
    (hx₁ : x₁ ∈ F x₀) (he₀ : (G.levelCut α).Adj x₀ x₁) :
    approxOrbit hd hM hF hα hx₀ hx₁ he₀ 1 = x₁ := rfl

@[simp]
theorem approxOrbit_zero (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d)
    (hF : IsGradedContraction d G K lam F) (hα : α ∈ Set.Ioc 0 1) (hx₀ : x₀ ∈ K)
    (hx₁ : x₁ ∈ F x₀) (he₀ : (G.levelCut α).Adj x₀ x₁) :
    approxOrbit hd hM hF hα hx₀ hx₁ he₀ 0 = x₀ :=
  approxOrbit_zero_aux hd hM hF hα hx₀ hx₁ he₀

@[simp]
theorem approxOrbit_one (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d)
    (hF : IsGradedContraction d G K lam F) (hα : α ∈ Set.Ioc 0 1) (hx₀ : x₀ ∈ K)
    (hx₁ : x₁ ∈ F x₀) (he₀ : (G.levelCut α).Adj x₀ x₁) :
    approxOrbit hd hM hF hα hx₀ hx₁ he₀ 1 = x₁ :=
  approxOrbit_one_aux hd hM hF hα hx₀ hx₁ he₀

/-- Every iterate of `approxOrbit` belongs to $K$. -/
theorem approxOrbit_mem (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d)
    (hF : IsGradedContraction d G K lam F) (hα : α ∈ Set.Ioc 0 1) (hx₀ : x₀ ∈ K)
    (hx₁ : x₁ ∈ F x₀) (he₀ : (G.levelCut α).Adj x₀ x₁) (n : ℕ) :
    approxOrbit hd hM hF hα hx₀ hx₁ he₀ n ∈ K :=
  (orbitPair hd hM hF hα hx₀ hx₁ he₀ n).2.1

/-- Every consecutive pair along `approxOrbit` satisfies $x_{n+1} \in F(x_n)$. -/
theorem approxOrbit_succ_mem_image (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d)
    (hF : IsGradedContraction d G K lam F) (hα : α ∈ Set.Ioc 0 1) (hx₀ : x₀ ∈ K)
    (hx₁ : x₁ ∈ F x₀) (he₀ : (G.levelCut α).Adj x₀ x₁) (n : ℕ) :
    approxOrbit hd hM hF hα hx₀ hx₁ he₀ (n + 1) ∈
      F (approxOrbit hd hM hF hα hx₀ hx₁ he₀ n) :=
  (orbitPair hd hM hF hα hx₀ hx₁ he₀ n).2.2.1

/-- Every consecutive step of `approxOrbit` lies in the $\alpha$-level cut $G_\alpha$. -/
theorem approxOrbit_levelCut_adj (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d)
    (hF : IsGradedContraction d G K lam F) (hα : α ∈ Set.Ioc 0 1) (hx₀ : x₀ ∈ K)
    (hx₁ : x₁ ∈ F x₀) (he₀ : (G.levelCut α).Adj x₀ x₁) (n : ℕ) :
    (G.levelCut α).Adj (approxOrbit hd hM hF hα hx₀ hx₁ he₀ n)
      (approxOrbit hd hM hF hα hx₀ hx₁ he₀ (n + 1)) :=
  (orbitPair hd hM hF hα hx₀ hx₁ he₀ n).2.2.2

private lemma dist_approxOrbit_add_two_le_excess_add (hd : IsGeneralizedMetric d)
    (hM : IsRelaxedTriangleWith M d) (hF : IsGradedContraction d G K lam F)
    (hα : α ∈ Set.Ioc 0 1) (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ F x₀)
    (he₀ : (G.levelCut α).Adj x₀ x₁) (n : ℕ) :
    d (approxOrbit hd hM hF hα hx₀ hx₁ he₀ (n + 1))
        (approxOrbit hd hM hF hα hx₀ hx₁ he₀ (n + 2)) ≤
      excess d (F (approxOrbit hd hM hF hα hx₀ hx₁ he₀ n))
        (F (approxOrbit hd hM hF hα hx₀ hx₁ he₀ (n + 1))) + orbitSlack (lam α) n :=
  (Classical.choose_spec
    (exists_orbitStep hd hM hF hα n (orbitPair hd hM hF hα hx₀ hx₁ he₀ n))).2.1

/-- Edge grades along `approxOrbit` are non-decreasing:
$w(x_n, x_{n+1}) \le w(x_{n+1}, x_{n+2})$ for every $n \in \mathbb{N}$. -/
theorem approxOrbit_grade_mono (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d)
    (hF : IsGradedContraction d G K lam F) (hα : α ∈ Set.Ioc 0 1) (hx₀ : x₀ ∈ K)
    (hx₁ : x₁ ∈ F x₀) (he₀ : (G.levelCut α).Adj x₀ x₁) (n : ℕ) :
    G.grade (approxOrbit hd hM hF hα hx₀ hx₁ he₀ n)
        (approxOrbit hd hM hF hα hx₀ hx₁ he₀ (n + 1)) ≤
      G.grade (approxOrbit hd hM hF hα hx₀ hx₁ he₀ (n + 1))
        (approxOrbit hd hM hF hα hx₀ hx₁ he₀ (n + 2)) :=
  (Classical.choose_spec
    (exists_orbitStep hd hM hF hα n (orbitPair hd hM hF hα hx₀ hx₁ he₀ n))).2.2.2

end OrbitConstruction

private noncomputable def rateStepConst (a₁ lamAlpha lamPrime : ℝ) : ℝ :=
  a₁ + Real.exp (1 / lamPrime) + 1 / (lamPrime - max lamAlpha (lamPrime / 2))

private lemma rateStepConst_pos {a₁ lamAlpha lamPrime : ℝ} (ha₁ : 0 ≤ a₁)
    (hlam : 0 ≤ lamAlpha) (hlt : lamAlpha < lamPrime) :
    0 < rateStepConst a₁ lamAlpha lamPrime := by
  have hlp : 0 < lamPrime := hlam.trans_lt hlt
  have hmax : max lamAlpha (lamPrime / 2) < lamPrime := max_lt hlt (half_lt_self hlp)
  have hdiv : 0 < 1 / (lamPrime - max lamAlpha (lamPrime / 2)) :=
    one_div_pos.mpr (sub_pos.mpr hmax)
  have hexp : 0 < Real.exp (1 / lamPrime) := Real.exp_pos _
  dsimp only [rateStepConst]
  linarith

/-- Explicit positive convergence-rate constant $C(a_1, \lambda_\alpha, \lambda', M)$ depending
solely on the initial gap $a_1 = d(x_0, x_1)$, the threshold contraction factor $\lambda_\alpha$,
the chosen geometric rate $\lambda' \in (\lambda_\alpha, 1 / M)$, and the relaxed-triangle
constant $M$. -/
@[expose]
noncomputable def rateConst (a₁ lamAlpha lamPrime M : ℝ) : ℝ :=
  M * (a₁ + Real.exp (1 / lamPrime) + 1 / (lamPrime - max lamAlpha (lamPrime / 2))) /
    (1 - M * lamPrime)

lemma rateConst_def (a₁ lamAlpha lamPrime M : ℝ) :
    rateConst a₁ lamAlpha lamPrime M =
      M * (a₁ + Real.exp (1 / lamPrime) + 1 / (lamPrime - max lamAlpha (lamPrime / 2))) /
        (1 - M * lamPrime) := rfl

/-- Strict positivity of `rateConst` whenever $a_1 \ge 0$, $0 \le \lambda_\alpha < \lambda'$,
$1 \le M$, and $M \lambda' < 1$. -/
theorem rateConst_pos {a₁ lamAlpha lamPrime M : ℝ} (ha₁ : 0 ≤ a₁) (hlam : 0 ≤ lamAlpha)
    (hlt : lamAlpha < lamPrime) (hM : 1 ≤ M) (hMlam : M * lamPrime < 1) :
    0 < rateConst a₁ lamAlpha lamPrime M := by
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hc₁ : 0 < rateStepConst a₁ lamAlpha lamPrime := rateStepConst_pos ha₁ hlam hlt
  exact div_pos (mul_pos hMpos hc₁) (sub_pos.mpr hMlam)

private lemma inv_add_two_pow_le_exp_mul_pow {lamPrime : ℝ} (hlp : 0 < lamPrime) (m : ℕ) :
    (1 / ((m : ℝ) + 2)) ^ (m + 1) ≤ Real.exp (1 / lamPrime) * lamPrime ^ (m + 1) := by
  have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  let u : ℝ := 1 / (((m : ℝ) + 2) * lamPrime)
  have hu0 : 0 ≤ u := by positivity
  have hu_exp : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
  have hpow : u ^ (m + 1) ≤ Real.exp (((m : ℝ) + 1) * (u - 1)) := by
    calc
      u ^ (m + 1) ≤ (Real.exp (u - 1)) ^ (m + 1) := pow_le_pow_left₀ hu0 hu_exp (m + 1)
      _ = Real.exp ((m + 1 : ℕ) * (u - 1)) := (Real.exp_nat_mul (u - 1) (m + 1)).symm
      _ = Real.exp (((m : ℝ) + 1) * (u - 1)) := by push_cast; rfl
  have hexp_arg : ((m : ℝ) + 1) * (u - 1) ≤ 1 / lamPrime := by
    have hmu : ((m : ℝ) + 1) * u ≤ 1 / lamPrime := by
      calc
        ((m : ℝ) + 1) * u = ((m : ℝ) + 1) / (((m : ℝ) + 2) * lamPrime) :=
          mul_one_div ((m : ℝ) + 1) _
        _ ≤ ((m : ℝ) + 2) / (((m : ℝ) + 2) * lamPrime) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = 1 / lamPrime := by field_simp [hm2.ne']
    have hm1 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
    linarith
  have hu_pow_le : u ^ (m + 1) ≤ Real.exp (1 / lamPrime) :=
    hpow.trans (Real.exp_le_exp.mpr hexp_arg)
  have hu_mul : u * lamPrime = 1 / ((m : ℝ) + 2) := by
    dsimp only [u]
    field_simp [hm2.ne', hlp.ne']
  calc
    (1 / ((m : ℝ) + 2)) ^ (m + 1) = (u * lamPrime) ^ (m + 1) := by rw [← hu_mul]
    _ = u ^ (m + 1) * lamPrime ^ (m + 1) := mul_pow u lamPrime (m + 1)
    _ ≤ Real.exp (1 / lamPrime) * lamPrime ^ (m + 1) :=
      mul_le_mul_of_nonneg_right hu_pow_le (by positivity)

private lemma mul_pow_le_div_sub_max_mul_pow {lamAlpha lamPrime : ℝ} (hlam : 0 ≤ lamAlpha)
    (hlt : lamAlpha < lamPrime) (m : ℕ) :
    ((m : ℝ) + 1) * lamAlpha ^ m ≤
      (1 / (lamPrime - max lamAlpha (lamPrime / 2))) * lamPrime ^ (m + 1) := by
  have hlp : 0 < lamPrime := hlam.trans_lt hlt
  set θ : ℝ := max lamAlpha (lamPrime / 2)
  have hθ_pos : 0 < θ := (half_pos hlp).trans_le (le_max_right _ _)
  have hθ_lt : θ < lamPrime := max_lt hlt (half_lt_self hlp)
  have hsub : 0 < lamPrime - θ := sub_pos.mpr hθ_lt
  let r : ℝ := (lamPrime - θ) / θ
  have hr_pos : 0 < r := div_pos hsub hθ_pos
  have hr_le_one : r ≤ 1 :=
    (div_le_one hθ_pos).mpr (by linarith [le_max_right lamAlpha (lamPrime / 2)])
  have hbern : ∀ k : ℕ, 1 + (k : ℝ) * r ≤ (1 + r) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hkr2 : 0 ≤ (k : ℝ) * r ^ 2 := by positivity
      calc
        1 + (↑(k + 1) : ℝ) * r ≤ (1 + (k : ℝ) * r) * (1 + r) := by
          push_cast
          have hid : (1 + (k : ℝ) * r) * (1 + r) = 1 + ((k : ℝ) + 1) * r + (k : ℝ) * r ^ 2 := by
            ring
          linarith
        _ ≤ (1 + r) ^ k * (1 + r) := mul_le_mul_of_nonneg_right ih (by positivity)
        _ = (1 + r) ^ (k + 1) := (pow_succ (1 + r) k).symm
  have hm_bern : ((m : ℝ) + 1) * r ≤ (1 + r) ^ m := by linarith [hbern m]
  have hθr : θ * r = lamPrime - θ := by dsimp only [r]; field_simp [hθ_pos.ne']
  have hθ1r : θ * (1 + r) = lamPrime := by linarith [hθr]
  have hkey : ((m : ℝ) + 1) * θ ^ m * (lamPrime - θ) ≤ lamPrime ^ (m + 1) := by
    calc
      ((m : ℝ) + 1) * θ ^ m * (lamPrime - θ) = θ ^ m * (θ * r) * ((m : ℝ) + 1) := by
        rw [hθr]; ring
      _ = θ ^ (m + 1) * (((m : ℝ) + 1) * r) := by rw [pow_succ]; ring
      _ ≤ θ ^ (m + 1) * (1 + r) ^ m :=
        mul_le_mul_of_nonneg_left hm_bern (by positivity)
      _ = θ * (θ * (1 + r)) ^ m := by rw [pow_succ', mul_pow, mul_assoc]
      _ = θ * lamPrime ^ m := by rw [hθ1r]
      _ ≤ lamPrime * lamPrime ^ m := mul_le_mul_of_nonneg_right hθ_lt.le (by positivity)
      _ = lamPrime ^ (m + 1) := (pow_succ' lamPrime m).symm
  have hθ_pow : ((m : ℝ) + 1) * lamAlpha ^ m ≤ ((m : ℝ) + 1) * θ ^ m :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlam (le_max_left _ _) m) (by positivity)
  have hdiv : ((m : ℝ) + 1) * θ ^ m ≤ (1 / (lamPrime - θ)) * lamPrime ^ (m + 1) := by
    rw [one_div_mul_eq_div]
    exact (le_div_iff₀ hsub).mpr hkey
  exact hθ_pow.trans hdiv

section OrbitRatesAndLimit
variable {X : Type*} [UniformSpace X] {M : ℝ} {d : X → X → ℝ} {G : WeightedDigraph X}
  {K : Set X} {lam : ℝ → ℝ} {F : X → Set X} {α : ℝ} {x₀ x₁ : X}

private lemma dist_approxOrbit_succ_le_stepConst (hd : IsGeneralizedMetric d)
    (hM : IsRelaxedTriangleWith M d) (hF : IsGradedContraction d G K lam F)
    (hα : α ∈ Set.Ioc 0 1) (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ F x₀)
    (he₀ : (G.levelCut α).Adj x₀ x₁) {lamPrime : ℝ} (hlt : lam α < lamPrime) (n : ℕ) :
    d (approxOrbit hd hM hF hα hx₀ hx₁ he₀ n)
        (approxOrbit hd hM hF hα hx₀ hx₁ he₀ (n + 1)) ≤
      rateStepConst (d x₀ x₁) (lam α) lamPrime * lamPrime ^ n := by
  set x := approxOrbit hd hM hF hα hx₀ hx₁ he₀
  have hlam0 : 0 ≤ lam α := hF.isRateProfile.nonneg hα
  have hlp : 0 < lamPrime := hlam0.trans_lt hlt
  have hrec : ∀ k : ℕ, d (x (k + 1)) (x (k + 2)) ≤ lam α * d (x k) (x (k + 1)) +
      orbitSlack (lam α) k := fun k ↦ by
    have hsel := dist_approxOrbit_add_two_le_excess_add hd hM hF hα hx₀ hx₁ he₀ k
    have hex := excess_le_of_levelCut hd.nonneg hF hα
      (approxOrbit_mem hd hM hF hα hx₀ hx₁ he₀ k)
      (approxOrbit_mem hd hM hF hα hx₀ hx₁ he₀ (k + 1))
      (approxOrbit_levelCut_adj hd hM hF hα hx₀ hx₁ he₀ k)
    linarith
  have hx0_eq : x 0 = x₀ := rfl
  have hx1_eq : x 1 = x₁ := rfl
  cases n with
  | zero =>
    rw [Nat.zero_add, hx0_eq, hx1_eq, pow_zero, mul_one]
    dsimp only [rateStepConst]
    have hexp : 0 < Real.exp (1 / lamPrime) := Real.exp_pos _
    have hdiv : 0 < 1 / (lamPrime - max (lam α) (lamPrime / 2)) :=
      one_div_pos.mpr (sub_pos.mpr (max_lt hlt (half_lt_self hlp)))
    linarith
  | succ m =>
    by_cases h0 : lam α = 0
    · have hslack : orbitSlack (lam α) m = (1 / ((m : ℝ) + 2)) ^ (m + 1) := by
        dsimp only [orbitSlack]; simp [h0]
      have hstep : d (x (m + 1)) (x (m + 2)) ≤ (1 / ((m : ℝ) + 2)) ^ (m + 1) := by
        have hrm := hrec m
        rw [hslack, h0, zero_mul, zero_add] at hrm
        exact hrm
      have hexp_bd := inv_add_two_pow_le_exp_mul_pow hlp m
      have ha₁ : 0 ≤ d x₀ x₁ := hd.nonneg x₀ x₁
      have hdiv : 0 ≤ 1 / (lamPrime - max (lam α) (lamPrime / 2)) :=
        (one_div_pos.mpr (sub_pos.mpr (max_lt hlt (half_lt_self hlp)))).le
      calc
        d (x (m + 1)) (x (m + 2)) ≤ Real.exp (1 / lamPrime) * lamPrime ^ (m + 1) :=
          hstep.trans hexp_bd
        _ ≤ rateStepConst (d x₀ x₁) (lam α) lamPrime * lamPrime ^ (m + 1) := by
          dsimp only [rateStepConst]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · have hgap : ∀ k : ℕ, d (x (k + 1)) (x (k + 2)) ≤
          d x₀ x₁ * (lam α) ^ (k + 1) + ((k : ℝ) + 1) * (lam α) ^ k := by
        intro k
        induction k with
        | zero =>
          have hs0 : orbitSlack (lam α) 0 = 1 := by dsimp only [orbitSlack]; simp [h0]
          have hr0 : d (x 1) (x 2) ≤ lam α * d (x 0) (x 1) + orbitSlack (lam α) 0 := hrec 0
          rw [hx0_eq, hx1_eq, hs0] at hr0
          rw [Nat.zero_add, Nat.zero_add, hx1_eq]
          simp only [pow_one, Nat.cast_zero, zero_add, pow_zero, mul_one]
          linarith
        | succ k ih =>
          have hsk : orbitSlack (lam α) (k + 1) = (lam α) ^ (k + 1) := by
            dsimp only [orbitSlack]; simp [h0]
          have hrk := hrec (k + 1)
          rw [hsk] at hrk
          have hmul : lam α * d (x (k + 1)) (x (k + 2)) ≤
              lam α * (d x₀ x₁ * (lam α) ^ (k + 1) + ((k : ℝ) + 1) * (lam α) ^ k) :=
            mul_le_mul_of_nonneg_left ih hlam0
          calc
            d (x (k + 2)) (x (k + 3)) ≤
                lam α * (d x₀ x₁ * (lam α) ^ (k + 1) + ((k : ℝ) + 1) * (lam α) ^ k) +
                  (lam α) ^ (k + 1) := by linarith
            _ = d x₀ x₁ * (lam α) ^ (k + 2) + (((k : ℝ) + 1) + 1) * (lam α) ^ (k + 1) := by
              ring
            _ = d x₀ x₁ * (lam α) ^ (k + 2) + ((↑(k + 1) : ℝ) + 1) * (lam α) ^ (k + 1) := by
              push_cast; ring
      have hterm1 : d x₀ x₁ * (lam α) ^ (m + 1) ≤ d x₀ x₁ * lamPrime ^ (m + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlam0 hlt.le (m + 1)) (hd.nonneg x₀ x₁)
      have hterm2 := mul_pow_le_div_sub_max_mul_pow hlam0 hlt m
      have hexp0 : 0 ≤ Real.exp (1 / lamPrime) * lamPrime ^ (m + 1) := by positivity
      dsimp only [rateStepConst]
      calc
        d (x (m + 1)) (x (m + 2)) ≤
            d x₀ x₁ * (lam α) ^ (m + 1) + ((m : ℝ) + 1) * (lam α) ^ m := hgap m
        _ ≤ d x₀ x₁ * lamPrime ^ (m + 1) +
              (1 / (lamPrime - max (lam α) (lamPrime / 2))) * lamPrime ^ (m + 1) :=
          add_le_add hterm1 hterm2
        _ ≤ (d x₀ x₁ + Real.exp (1 / lamPrime) +
              1 / (lamPrime - max (lam α) (lamPrime / 2))) * lamPrime ^ (m + 1) := by
          linarith [ (by ring :
            (d x₀ x₁ + Real.exp (1 / lamPrime) +
              1 / (lamPrime - max (lam α) (lamPrime / 2))) * lamPrime ^ (m + 1) =
            d x₀ x₁ * lamPrime ^ (m + 1) + Real.exp (1 / lamPrime) * lamPrime ^ (m + 1) +
              (1 / (lamPrime - max (lam α) (lamPrime / 2))) * lamPrime ^ (m + 1)) ]

/-- Uniform forward-tail bound $d(x_n, x_m) \le C(d(x_0, x_1), \lambda_\alpha, \lambda', M)
(\lambda')^n$ for all $n \le m$ and $\lambda' \in (\lambda_\alpha, 1 / M)$. -/
theorem dist_approxOrbit_le_rateConst (hd : IsGeneralizedMetric d)
    (hM : IsRelaxedTriangleWith M d) (hF : IsGradedContraction d G K lam F)
    (hα : α ∈ Set.Ioc 0 1) (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ F x₀)
    (he₀ : (G.levelCut α).Adj x₀ x₁) {lamPrime : ℝ}
    (hlamPrime : lamPrime ∈ Set.Ioo (lam α) (1 / M)) {n m : ℕ} (hnm : n ≤ m) :
    d (approxOrbit hd hM hF hα hx₀ hx₁ he₀ n)
        (approxOrbit hd hM hF hα hx₀ hx₁ he₀ m) ≤
      rateConst (d x₀ x₁) (lam α) lamPrime M * lamPrime ^ n := by
  have hlam0 : 0 ≤ lam α := hF.isRateProfile.nonneg hα
  have hlp0 : 0 ≤ lamPrime := hlam0.trans hlamPrime.1.le
  have hMlp : M * lamPrime < 1 := by
    have := (lt_div_iff₀ hM.pos).mp hlamPrime.2
    linarith
  have hc₁ : 0 ≤ rateStepConst (d x₀ x₁) (lam α) lamPrime :=
    (rateStepConst_pos (hd.nonneg x₀ x₁) hlam0 hlamPrime.1).le
  exact dist_le_mul_div_sub_of_succ_bound hd hM hc₁ hlp0 hMlp
    (dist_approxOrbit_succ_le_stepConst hd hM hF hα hx₀ hx₁ he₀ hlamPrime.1) hnm

/-- Under $M \lambda_\alpha < 1$, the forward-tail distance set
$\{d(x_n, x_m) \mid m \ge n\}$ along `approxOrbit` is bounded above for every $n \in \mathbb{N}$. -/
theorem bddAbove_dist_approxOrbit (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d)
    (hF : IsGradedContraction d G K lam F) (hα : α ∈ Set.Ioc 0 1) (hMlam : M * lam α < 1)
    (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ F x₀) (he₀ : (G.levelCut α).Adj x₀ x₁) (n : ℕ) :
    BddAbove ((fun m ↦ d (approxOrbit hd hM hF hα hx₀ hx₁ he₀ n)
      (approxOrbit hd hM hF hα hx₀ hx₁ he₀ m)) '' Set.Ici n) := by
  have hlt : lam α < 1 / M := (lt_div_iff₀ hM.pos).mpr (by linarith)
  let lamPrime : ℝ := (lam α + 1 / M) / 2
  have hmem : lamPrime ∈ Set.Ioo (lam α) (1 / M) := ⟨by dsimp [lamPrime]; linarith,
    by dsimp [lamPrime]; linarith⟩
  refine ⟨rateConst (d x₀ x₁) (lam α) lamPrime M * lamPrime ^ n, ?_⟩
  rintro _ ⟨m, hm, rfl⟩
  exact dist_approxOrbit_le_rateConst hd hM hF hα hx₀ hx₁ he₀ hmem hm

/-- Geometric supremum convergence rate
$\sup_{m \ge n} d(x_n, x_m) \le C(d(x_0, x_1), \lambda_\alpha, \lambda', M) (\lambda')^n$ along
`approxOrbit` for every $\lambda' \in (\lambda_\alpha, 1 / M)$ and $n \in \mathbb{N}$. -/
theorem sSup_dist_approxOrbit_le_rateConst (hd : IsGeneralizedMetric d)
    (hM : IsRelaxedTriangleWith M d) (hF : IsGradedContraction d G K lam F)
    (hα : α ∈ Set.Ioc 0 1) (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ F x₀)
    (he₀ : (G.levelCut α).Adj x₀ x₁) {lamPrime : ℝ}
    (hlamPrime : lamPrime ∈ Set.Ioo (lam α) (1 / M)) (n : ℕ) :
    sSup ((fun m ↦ d (approxOrbit hd hM hF hα hx₀ hx₁ he₀ n)
        (approxOrbit hd hM hF hα hx₀ hx₁ he₀ m)) '' Set.Ici n) ≤
      rateConst (d x₀ x₁) (lam α) lamPrime M * lamPrime ^ n := by
  refine csSup_le (Set.nonempty_Ici.image _) ?_
  rintro _ ⟨m, hm, rfl⟩
  exact dist_approxOrbit_le_rateConst hd hM hF hα hx₀ hx₁ he₀ hlamPrime hm

/-- Under $M \lambda_\alpha < 1$, `approxOrbit` is a Cauchy sequence in `UniformSpace X`. -/
theorem cauchySeq_approxOrbit (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d)
    (hF : IsGradedContraction d G K lam F) (hα : α ∈ Set.Ioc 0 1) (hMlam : M * lam α < 1)
    (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ F x₀) (he₀ : (G.levelCut α).Adj x₀ x₁) :
    CauchySeq (approxOrbit hd hM hF hα hx₀ hx₁ he₀) := by
  have hlt : lam α < 1 / M := (lt_div_iff₀ hM.pos).mpr (by linarith)
  let lamPrime : ℝ := (lam α + 1 / M) / 2
  have hmem : lamPrime ∈ Set.Ioo (lam α) (1 / M) := ⟨by dsimp [lamPrime]; linarith,
    by dsimp [lamPrime]; linarith⟩
  have hlam0 : 0 ≤ lam α := hF.isRateProfile.nonneg hα
  have hlp0 : 0 ≤ lamPrime := hlam0.trans hmem.1.le
  have hMlp : M * lamPrime < 1 := by
    have := (lt_div_iff₀ hM.pos).mp hmem.2
    linarith
  have hc₁ : 0 ≤ rateStepConst (d x₀ x₁) (lam α) lamPrime :=
    (rateStepConst_pos (hd.nonneg x₀ x₁) hlam0 hmem.1).le
  exact cauchySeq_of_succ_bound hd hM hc₁ hlp0 hMlp
    (dist_approxOrbit_succ_le_stepConst hd hM hF hα hx₀ hx₁ he₀ hmem.1)

end OrbitRatesAndLimit

section ApproxLimit
variable {X : Type*} [UniformSpace X] [CompleteSpace X] {M : ℝ} {d : X → X → ℝ}
  {G : WeightedDigraph X} {K : Set X} {lam : ℝ → ℝ} {F : X → Set X} {α : ℝ} {x₀ x₁ : X}

/-- Canonical limit point $x^\ast \in X$ of `approxOrbit` in a complete uniform space under
$M \lambda_\alpha < 1$. -/
noncomputable def approxLimit (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d)
    (hF : IsGradedContraction d G K lam F) (hα : α ∈ Set.Ioc 0 1) (hMlam : M * lam α < 1)
    (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ F x₀) (he₀ : (G.levelCut α).Adj x₀ x₁) : X :=
  have : Nonempty X := ⟨x₀⟩
  Classical.choose
    (cauchySeq_tendsto_of_complete (cauchySeq_approxOrbit hd hM hF hα hMlam hx₀ hx₁ he₀))

/-- Convergence $x_n \to x^\ast$ of `approxOrbit` to `approxLimit` in a complete uniform space. -/
theorem tendsto_approxOrbit (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d)
    (hF : IsGradedContraction d G K lam F) (hα : α ∈ Set.Ioc 0 1) (hMlam : M * lam α < 1)
    (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ F x₀) (he₀ : (G.levelCut α).Adj x₀ x₁) :
    Tendsto (approxOrbit hd hM hF hα hx₀ hx₁ he₀) atTop
      (nhds (approxLimit hd hM hF hα hMlam hx₀ hx₁ he₀)) := by
  have : Nonempty X := ⟨x₀⟩
  exact Classical.choose_spec
    (cauchySeq_tendsto_of_complete (cauchySeq_approxOrbit hd hM hF hα hMlam hx₀ hx₁ he₀))

/-- When $K$ is closed, `approxLimit` belongs to $K$. -/
theorem approxLimit_mem (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d)
    (hK_closed : IsClosed K) (hF : IsGradedContraction d G K lam F) (hα : α ∈ Set.Ioc 0 1)
    (hMlam : M * lam α < 1) (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ F x₀)
    (he₀ : (G.levelCut α).Adj x₀ x₁) :
    approxLimit hd hM hF hα hMlam hx₀ hx₁ he₀ ∈ K :=
  hK_closed.mem_of_tendsto (tendsto_approxOrbit hd hM hF hα hMlam hx₀ hx₁ he₀)
    (Eventually.of_forall (approxOrbit_mem hd hM hF hα hx₀ hx₁ he₀))

/-- When $K$ is closed and $(G, w)$ satisfies property $(A_\alpha)$ on $K$, `approxLimit` is a
fixed point of $F$: $x^\ast \in F(x^\ast)$. -/
theorem approxLimit_mem_image (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d)
    (hK_closed : IsClosed K) (hF : IsGradedContraction d G K lam F) (hα : α ∈ Set.Ioc 0 1)
    (hMlam : M * lam α < 1) (hA : HasPropertyA G K α) (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ F x₀)
    (he₀ : (G.levelCut α).Adj x₀ x₁) :
    approxLimit hd hM hF hα hMlam hx₀ hx₁ he₀ ∈
      F (approxLimit hd hM hF hα hMlam hx₀ hx₁ he₀) :=
  mem_image_of_tendsto_levelCut_orbit hd hM hF hα hA
    (approxOrbit_mem hd hM hF hα hx₀ hx₁ he₀)
    (approxLimit_mem hd hM hK_closed hF hα hMlam hx₀ hx₁ he₀)
    (approxOrbit_succ_mem_image hd hM hF hα hx₀ hx₁ he₀)
    (approxOrbit_levelCut_adj hd hM hF hα hx₀ hx₁ he₀)
    (tendsto_approxOrbit hd hM hF hα hMlam hx₀ hx₁ he₀)

end ApproxLimit

section MetricHeadlines
variable {X : Type*} [MetricSpace X] [CompleteSpace X]

/-- **Fixed-point and geometric convergence-rate theorem for graded set-valued contractions**:
on a generalized metric space $(X, d)$ obeying the relaxed triangle inequality with constant $M$
whose induced metric space is complete, if $K \subseteq X$ is closed, $F : K \to CB(K)$ is a
graded set-valued contraction with respect to $(G, w)$ and $\{\lambda_\alpha\}$, and
$\alpha \in (0, 1]$ satisfies $M \lambda_\alpha < 1$ and property $(A_\alpha)$ on $K$, then every
initial edge $(x_0, x_1) \in E_\alpha$ with $x_0 \in K$ and $x_1 \in F(x_0)$ launches a selection
sequence $(x_n)$ in $K$ along $G_\alpha$ converging to a fixed point $x^\ast \in K$ with
$x^\ast \in F(x^\ast)$ and $\sup_{m \ge n} d(x_n, x_m) \le C (\lambda')^n$ for all
$\lambda' \in (\lambda_\alpha, 1 / M)$. -/
theorem exists_fixedPt_and_rate_of_isGradedContraction {M : ℝ} {d : X → X → ℝ}
    (hd : IsGeneralizedMetric d) (hM : IsRelaxedTriangleWith M d) {K : Set X}
    (hK_closed : IsClosed K) {G : WeightedDigraph X} {lam : ℝ → ℝ} {F : X → Set X}
    (hF : IsGradedContraction d G K lam F) {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hMlam : M * lam α < 1) (hA : HasPropertyA G K α) {x₀ x₁ : X} (hx₀ : x₀ ∈ K)
    (hx₁ : x₁ ∈ F x₀) (he₀ : (G.levelCut α).Adj x₀ x₁) :
    ∃ xStar ∈ K, ∃ x : ℕ → X,
      x 0 = x₀ ∧ x 1 = x₁ ∧ (∀ n, x n ∈ K) ∧ (∀ n, x (n + 1) ∈ F (x n)) ∧
      (∀ n, (G.levelCut α).Adj (x n) (x (n + 1))) ∧ Tendsto x atTop (nhds xStar) ∧
      xStar ∈ F xStar ∧
      ∀ lamPrime ∈ Set.Ioo (lam α) (1 / M),
        0 < rateConst (d x₀ x₁) (lam α) lamPrime M ∧
          ∀ n : ℕ, BddAbove ((fun m ↦ d (x n) (x m)) '' Set.Ici n) ∧
            sSup ((fun m ↦ d (x n) (x m)) '' Set.Ici n) ≤
              rateConst (d x₀ x₁) (lam α) lamPrime M * lamPrime ^ n := by
  refine ⟨approxLimit hd hM hF hα hMlam hx₀ hx₁ he₀,
    approxLimit_mem hd hM hK_closed hF hα hMlam hx₀ hx₁ he₀,
    approxOrbit hd hM hF hα hx₀ hx₁ he₀,
    approxOrbit_zero hd hM hF hα hx₀ hx₁ he₀,
    approxOrbit_one hd hM hF hα hx₀ hx₁ he₀,
    approxOrbit_mem hd hM hF hα hx₀ hx₁ he₀,
    approxOrbit_succ_mem_image hd hM hF hα hx₀ hx₁ he₀,
    approxOrbit_levelCut_adj hd hM hF hα hx₀ hx₁ he₀,
    tendsto_approxOrbit hd hM hF hα hMlam hx₀ hx₁ he₀,
    approxLimit_mem_image hd hM hK_closed hF hα hMlam hA hx₀ hx₁ he₀,
    fun lamPrime hlp ↦ ⟨?_, fun n ↦ ⟨bddAbove_dist_approxOrbit hd hM hF hα hMlam hx₀ hx₁ he₀ n,
      sSup_dist_approxOrbit_le_rateConst hd hM hF hα hx₀ hx₁ he₀ hlp n⟩⟩⟩
  have hMlp : M * lamPrime < 1 := by
    have := (lt_div_iff₀ hM.pos).mp hlp.2
    linarith
  exact rateConst_pos (hd.nonneg x₀ x₁) (hF.isRateProfile.nonneg hα) hlp.1 hM.one_le hMlp

/-- **Finite-network termination**: when $K$ is finite, the canonical selection sequence
`approxOrbit` becomes stationary after finitely many steps, satisfying $x_{n+1} = x_n = x^\ast$
for all sufficiently large $n$. -/
theorem eventually_eq_approxOrbit_of_finite {M : ℝ} {d : X → X → ℝ} (hd : IsGeneralizedMetric d)
    (hM : IsRelaxedTriangleWith M d) {G : WeightedDigraph X} {K : Set X} {lam : ℝ → ℝ}
    {F : X → Set X} (hF : IsGradedContraction d G K lam F) {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hMlam : M * lam α < 1) {x₀ x₁ : X} (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ F x₀)
    (he₀ : (G.levelCut α).Adj x₀ x₁) (hK_fin : K.Finite) :
    ∃ N : ℕ, ∀ n ≥ N,
      approxOrbit hd hM hF hα hx₀ hx₁ he₀ (n + 1) =
        approxOrbit hd hM hF hα hx₀ hx₁ he₀ n ∧
      approxOrbit hd hM hF hα hx₀ hx₁ he₀ n =
        approxLimit hd hM hF hα hMlam hx₀ hx₁ he₀ := by
  rcases eventually_eq_of_tendsto_of_finite hK_fin
      (approxOrbit_mem hd hM hF hα hx₀ hx₁ he₀)
      (tendsto_approxOrbit hd hM hF hα hMlam hx₀ hx₁ he₀) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn1 := hN (n + 1) (Nat.le_succ_of_le hn)
  have hn0 := hN n hn
  exact ⟨hn1.trans hn0.symm, hn0⟩

/-- **Complete-graph set-valued contraction principle**: on a generalized metric space $(X, d)$
satisfying the relaxed triangle inequality with constant $M$ whose induced metric space is
complete, if $K \subseteq X$ is nonempty and closed and $F : K \to CB(K)$ satisfies
$H(Fx, Fy) \le \lambda_0 d(x, y)$ for all $x, y \in K$ with $\lambda_0 \in [0, 1)$ and
$M \lambda_0 < 1$, then $F$ admits a fixed point $x^\ast \in K$ with $x^\ast \in F(x^\ast)$. -/
theorem exists_fixedPt_of_excess_le_mul {M lam₀ : ℝ} {d : X → X → ℝ} (hd : IsGeneralizedMetric d)
    (hM : IsRelaxedTriangleWith M d) {K : Set X} (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    {F : X → Set X} (hF_cb : IsClosedBoundedMapOn d K F) (hlam : lam₀ ∈ Set.Ico 0 1)
    (hMlam : M * lam₀ < 1)
    (hF_contr : ∀ ⦃x y : X⦄, x ∈ K → y ∈ K → excess d (F x) (F y) ≤ lam₀ * d x y) :
    ∃ xStar ∈ K, xStar ∈ F xStar := by
  rcases hK_ne with ⟨x₀, hx₀⟩
  rcases hF_cb.nonempty hx₀ with ⟨x₁, hx₁⟩
  have hF : IsGradedContraction d (WeightedDigraph.complete X) K (fun _ ↦ lam₀) F :=
    ⟨isGradeCompatible_complete hF_cb, isRateProfile_const hlam,
      fun _ _ hx hy _ ↦ by simpa only [WeightedDigraph.complete_grade] using hF_contr hx hy⟩
  have hα : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have hA : HasPropertyA (WeightedDigraph.complete X) K 1 := hasPropertyA_complete K le_rfl
  have he₀ : ((WeightedDigraph.complete X).levelCut 1).Adj x₀ x₁ := by
    rw [WeightedDigraph.levelCut_adj]
    exact ⟨WeightedDigraph.complete_adj x₀ x₁,
      by simp only [WeightedDigraph.complete_grade, le_rfl]⟩
  rcases exists_fixedPt_and_rate_of_isGradedContraction hd hM hK_closed hF hα hMlam hA hx₀ hx₁
      he₀ with ⟨xStar, hxStarK, _, _, _, _, _, _, _, hxStarF, _⟩
  exact ⟨xStar, hxStarK, hxStarF⟩

end MetricHeadlines
end MainTheorem

end Papers.arxiv_2610_32240
