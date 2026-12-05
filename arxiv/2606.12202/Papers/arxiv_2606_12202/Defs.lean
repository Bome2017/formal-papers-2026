module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Geller, Michal Misiurewicz, "Sparse
   metric spaces and sparse ends", arXiv:2606.12202, https://arxiv.org/abs/2606.12202. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Coarse.AsymptoticDimension
public import PaperLib.Topology.Coarse.Invariance
public import PaperLib.Topology.Coarse.Maps
public import PaperLib.Topology.MetricSpace.QuasiIsometry
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.LiminfLimsup

/-!
# Core Definitions for Sparse Metric Spaces, Tryposity, and Sparse Ends

This module defines the mathematical objects introduced in William Geller and Michał Misiurewicz,
*Sparse metric spaces and sparse ends* (`arXiv:2606.12202v1`):

* **Section 2**:
  * `sparsityDistSet`, `sparsityFunc`: $s(R) = \inf\{d(x, y) : x, y \in X \setminus B(x_0, R),
    x \neq y\}$.
  * `IsSparseAtInfinityAt`, `IsSparseAtInfinity`: unbounded metric space with
    $\lim_{R \to \infty} s(R) = \infty$.
  * `sparsityRatio`, `lowerSparsityOrder`, `upperSparsityOrder`, `HasSparsityOrderAt`,
    `HasSparsityOrder`: $\underline{\sigma}(X)$, $\overline{\sigma}(X)$, and $\sigma(X)$.
  * `IsCoarseEmbeddingMetric`, `IsCoarseEquivalenceMetric`: metric gauge coarse embeddings and
    coarse equivalences.
  * `IsSparseSkeleton`, `IsQuasiSparse`: sparse skeletons and quasi-sparse spaces.
  * `IsFinitelySparse`: finitely sparse partition $X = \bigsqcup_{n=0}^\infty X_n$.
  * `IsRDisjointFamily`, `HasAsymptoticDimZero`: metric asymptotic dimension zero.
* **Section 3**:
  * `hyperdist`, `leipodist`, `convexityGap`, `ballConvexityGap`: $hd(x, y)$, $ld(x, y)$,
    $\gamma(X)$, and $\gamma(\overline{B}(x_0, R))$.
  * `tryposityRatio`, `lowerTryposityOrder`, `upperTryposityOrder`, `HasTryposityOrderAt`:
    $\underline{\tau}(X)$, $\overline{\tau}(X)$, and $\tau(X)$.
* **Section 4**:
  * `IsAlphaKClose`, `IsAlphaKChained`, `alphaKComponent`, `IsAlphaKConnected`,
    `IsAlphaConnected`, `setDistBase`: $(\alpha, K)$-closeness, chaining, components, and
    $\alpha$-connectedness.
  * `realAlphaKRay`, `realAlphaKRayTypoRel`: real $(\alpha, K)$-ray recurrence
    $a_0 = 0, a_{n+1} = a_n + K a_n^\alpha + K$ and the paper's literal typo relation
    $a_{n+1} = a_n + K a_{n+1}^\alpha + K$.
  * `IsAlphaKQuasiRay`, `AlphaKQuasiRay`, `AlphaKQuasiRaySameComponentAt`,
    `AlphaKQuasiRayEquiv`, `AlphaKEnd`, `AlphaEnd`: $(\alpha, K)$-quasi-rays, $(\alpha, K)$-ends
    $\mathcal{E}^\alpha_K(S)$, and $\alpha$-ends $\mathcal{E}^\alpha_\infty(S)$ equipped with the
    direct limit topology.
-/

public section

namespace Papers.arxiv_2606_12202

open Set Filter Topology

/-! ### Section 2: Sparse Metric Spaces -/

section Section2

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The set of pairwise distances between distinct points outside the open ball $B(x_0, R)$
(`sparse.tex`, line 155). -/
def sparsityDistSet (x₀ : X) (R : ℝ) : Set ℝ :=
  {d : ℝ | ∃ x y : X, x ∉ Metric.ball x₀ R ∧ y ∉ Metric.ball x₀ R ∧ x ≠ y ∧ d = dist x y}

theorem sparsityDistSet_def (x₀ : X) (R : ℝ) :
    sparsityDistSet x₀ R =
      {d : ℝ | ∃ x y : X, x ∉ Metric.ball x₀ R ∧ y ∉ Metric.ball x₀ R ∧ x ≠ y ∧ d = dist x y} := by
  rfl

@[simp]
theorem mem_sparsityDistSet_iff {x₀ : X} {R d : ℝ} :
    d ∈ sparsityDistSet x₀ R ↔
      ∃ x y : X, x ∉ Metric.ball x₀ R ∧ y ∉ Metric.ball x₀ R ∧ x ≠ y ∧ d = dist x y := by
  rfl

/-- The sparsity profile function
$s(R) = \inf\{d(x, y) : x, y \in X \setminus B(x_0, R), x \neq y\}$
relative to a base point $x_0 \in X$ (`sparse.tex`, lines 153–156). -/
noncomputable def sparsityFunc (x₀ : X) (R : ℝ) : ℝ :=
  sInf (sparsityDistSet x₀ R)

theorem sparsityFunc_def (x₀ : X) (R : ℝ) :
    sparsityFunc x₀ R = sInf (sparsityDistSet x₀ R) := by
  rfl

/-- A metric space $X$ is **sparse at infinity** (or **sparse**) relative to a base point $x_0$ if
for every $R$, $X \setminus B(x_0, R)$ contains at least two distinct points (i.e. $X$ is
unbounded) and $\lim_{R \to \infty} s(R) = \infty$ (`sparse.tex`, lines 158–160). -/
def IsSparseAtInfinityAt (x₀ : X) : Prop :=
  (∀ R : ℝ, (sparsityDistSet x₀ R).Nonempty) ∧
    Tendsto (sparsityFunc x₀) atTop atTop

theorem isSparseAtInfinityAt_def (x₀ : X) :
    IsSparseAtInfinityAt x₀ =
      ((∀ R : ℝ, (sparsityDistSet x₀ R).Nonempty) ∧
        Tendsto (sparsityFunc x₀) atTop atTop) := by
  rfl

@[simp]
theorem isSparseAtInfinityAt_iff {x₀ : X} :
    IsSparseAtInfinityAt x₀ ↔
      (∀ R : ℝ, (sparsityDistSet x₀ R).Nonempty) ∧
        Tendsto (sparsityFunc x₀) atTop atTop := by
  rfl

variable (X) in
/-- A metric space $X$ is **sparse at infinity** (or **sparse**) if it is nonempty and sparse at
infinity relative to some (equivalently every) base point $x_0 \in X$ (`sparse.tex`,
lines 158–162). -/
def IsSparseAtInfinity : Prop :=
  ∃ x₀ : X, IsSparseAtInfinityAt x₀

variable (X) in
theorem isSparseAtInfinity_def :
    IsSparseAtInfinity X = ∃ x₀ : X, IsSparseAtInfinityAt x₀ := by
  rfl

@[simp]
theorem isSparseAtInfinity_iff :
    IsSparseAtInfinity X ↔ ∃ x₀ : X, IsSparseAtInfinityAt x₀ := by
  rfl

/-- The logarithmic ratio $\frac{\log s(R)}{\log R}$ used to define the lower and upper sparsity
orders at infinity (`sparse.tex`, lines 166–169). -/
noncomputable def sparsityRatio (x₀ : X) (R : ℝ) : ℝ :=
  Real.log (sparsityFunc x₀ R) / Real.log R

theorem sparsityRatio_def (x₀ : X) (R : ℝ) :
    sparsityRatio x₀ R = Real.log (sparsityFunc x₀ R) / Real.log R := by
  rfl

/-- The **lower sparsity order at infinity** $\underline{\sigma}(X) = \varliminf_{R \to \infty}
\frac{\log s(R)}{\log R} \in \overline{\mathbb{R}}$ (`sparse.tex`, lines 164–169). Valued in
`EReal` so that $\varliminf$ is never subject to conditionally-complete lattice junk values. -/
noncomputable def lowerSparsityOrder (x₀ : X) : EReal :=
  liminf (fun R : ℝ ↦ (sparsityRatio x₀ R : EReal)) atTop

theorem lowerSparsityOrder_def (x₀ : X) :
    lowerSparsityOrder x₀ = liminf (fun R : ℝ ↦ (sparsityRatio x₀ R : EReal)) atTop := by
  rfl

/-- The **upper sparsity order at infinity** $\overline{\sigma}(X) = \varlimsup_{R \to \infty}
\frac{\log s(R)}{\log R} \in \overline{\mathbb{R}}$ (`sparse.tex`, lines 164–169). -/
noncomputable def upperSparsityOrder (x₀ : X) : EReal :=
  limsup (fun R : ℝ ↦ (sparsityRatio x₀ R : EReal)) atTop

theorem upperSparsityOrder_def (x₀ : X) :
    upperSparsityOrder x₀ = limsup (fun R : ℝ ↦ (sparsityRatio x₀ R : EReal)) atTop := by
  rfl

/-- Predicate asserting that $(X, x_0)$ has sparsity order $\sigma \in \mathbb{R}$ at infinity,
i.e., $\underline{\sigma}(X) = \overline{\sigma}(X) = \sigma$ (equivalently
$\lim_{R \to \infty} \frac{\log s(R)}{\log R} = \sigma$, `sparse.tex`, lines 170–172). -/
def HasSparsityOrderAt (x₀ : X) (σ : ℝ) : Prop :=
  Tendsto (sparsityRatio x₀) atTop (𝓝 σ)

theorem hasSparsityOrderAt_def (x₀ : X) (σ : ℝ) :
    HasSparsityOrderAt x₀ σ = Tendsto (sparsityRatio x₀) atTop (𝓝 σ) := by
  rfl

@[simp]
theorem hasSparsityOrderAt_iff {x₀ : X} {σ : ℝ} :
    HasSparsityOrderAt x₀ σ ↔ Tendsto (sparsityRatio x₀) atTop (𝓝 σ) := by
  rfl

variable (X) in
/-- Predicate asserting that a sparse space $X$ has sparsity order $\sigma \in \mathbb{R}$ at
infinity (`sparse.tex`, lines 170–174). -/
def HasSparsityOrder (σ : ℝ) : Prop :=
  IsSparseAtInfinity X ∧ ∀ x₀ : X, HasSparsityOrderAt x₀ σ

variable (X) in
theorem hasSparsityOrder_def (σ : ℝ) :
    HasSparsityOrder X σ = (IsSparseAtInfinity X ∧ ∀ x₀ : X, HasSparsityOrderAt x₀ σ) := by
  rfl

@[simp]
theorem hasSparsityOrder_iff {σ : ℝ} :
    HasSparsityOrder X σ ↔ IsSparseAtInfinity X ∧ ∀ x₀ : X, HasSparsityOrderAt x₀ σ := by
  rfl

/-- A map $\varphi : X \to Y$ between metric spaces is a **coarse embedding** in the metric sense
of `sparse.tex` (lines 263–266) if there exist nondecreasing unbounded control functions
$\rho_-, \rho_+ : \mathbb{R} \to \mathbb{R}$ with $\rho_-(t) \ge 0$ for $t \ge 0$ such that
$\rho_-(d(x, x')) \le d(\varphi(x), \varphi(x')) \le \rho_+(d(x, x'))$ for all $x, x' \in X$. -/
def IsCoarseEmbeddingMetric (φ : X → Y) : Prop :=
  ∃ ρ_minus ρ_plus : ℝ → ℝ,
    MonotoneOn ρ_minus (Ici 0) ∧
    MonotoneOn ρ_plus (Ici 0) ∧
    (∀ t ≥ 0, 0 ≤ ρ_minus t) ∧
    (∀ t ≥ 0, 0 ≤ ρ_plus t) ∧
    Tendsto ρ_minus atTop atTop ∧
    Tendsto ρ_plus atTop atTop ∧
    ∀ x x' : X,
      ρ_minus (dist x x') ≤ dist (φ x) (φ x') ∧
        dist (φ x) (φ x') ≤ ρ_plus (dist x x')

theorem isCoarseEmbeddingMetric_def (φ : X → Y) :
    IsCoarseEmbeddingMetric φ =
      (∃ ρ_minus ρ_plus : ℝ → ℝ,
        MonotoneOn ρ_minus (Ici 0) ∧
        MonotoneOn ρ_plus (Ici 0) ∧
        (∀ t ≥ 0, 0 ≤ ρ_minus t) ∧
        (∀ t ≥ 0, 0 ≤ ρ_plus t) ∧
        Tendsto ρ_minus atTop atTop ∧
        Tendsto ρ_plus atTop atTop ∧
        ∀ x x' : X,
          ρ_minus (dist x x') ≤ dist (φ x) (φ x') ∧
            dist (φ x) (φ x') ≤ ρ_plus (dist x x')) := by
  rfl

/-- A map $\varphi : X \to Y$ between metric spaces is a **coarse equivalence** in the sense of
`sparse.tex` (lines 266–268) if it is a metric coarse embedding and $Y$ is contained in an
$A$-neighborhood of $\varphi(X)$ for some $A \ge 0$. -/
def IsCoarseEquivalenceMetric (φ : X → Y) : Prop :=
  IsCoarseEmbeddingMetric φ ∧ ∃ A ≥ (0 : ℝ), ∀ y : Y, ∃ x : X, dist y (φ x) ≤ A

theorem isCoarseEquivalenceMetric_def (φ : X → Y) :
    IsCoarseEquivalenceMetric φ =
      (IsCoarseEmbeddingMetric φ ∧ ∃ A ≥ (0 : ℝ), ∀ y : Y, ∃ x : X, dist y (φ x) ≤ A) := by
  rfl

@[simp]
theorem isCoarseEquivalenceMetric_iff {φ : X → Y} :
    IsCoarseEquivalenceMetric φ ↔
      IsCoarseEmbeddingMetric φ ∧ ∃ A ≥ (0 : ℝ), ∀ y : Y, ∃ x : X, dist y (φ x) ≤ A := by
  rfl

/-- A subset $S \subseteq X$ is a **sparse skeleton** of $X$ if the subspace $S$ is sparse at
infinity and $X$ is contained in some $A$-neighborhood of $S$ (`sparse.tex`, lines 327–330). -/
def IsSparseSkeleton (S : Set X) : Prop :=
  IsSparseAtInfinity S ∧ ∃ A ≥ (0 : ℝ), ∀ x : X, ∃ s ∈ S, dist x s ≤ A

theorem isSparseSkeleton_def (S : Set X) :
    IsSparseSkeleton S =
      (IsSparseAtInfinity S ∧ ∃ A ≥ (0 : ℝ), ∀ x : X, ∃ s ∈ S, dist x s ≤ A) := by
  rfl

@[simp]
theorem isSparseSkeleton_iff {S : Set X} :
    IsSparseSkeleton S ↔
      IsSparseAtInfinity S ∧ ∃ A ≥ (0 : ℝ), ∀ x : X, ∃ s ∈ S, dist x s ≤ A := by
  rfl

variable (X) in
/-- A metric space $X$ is **quasi-sparse** if it admits a sparse skeleton (shown equivalent in
Proposition 2.6 to being quasi-isometric or coarsely equivalent to a sparse space;
`sparse.tex`, Definition 2.7, lines 348–351). -/
def IsQuasiSparse : Prop :=
  ∃ S : Set X, IsSparseSkeleton S

variable (X) in
theorem isQuasiSparse_def :
    IsQuasiSparse X = ∃ S : Set X, IsSparseSkeleton S := by
  rfl

@[simp]
theorem isQuasiSparse_iff :
    IsQuasiSparse X ↔ ∃ S : Set X, IsSparseSkeleton S := by
  rfl

variable (X) in
/-- A metric space $X$ is **finitely sparse** (`sparse.tex`, Definition 2.9, lines 368–373) if
there exists a countable partition $X = \bigsqcup_{n=0}^\infty X_n$ into finite sets $X_n$ such
that $d(X_n, X_m) \to \infty$ as $n + m \to \infty$ ($n \neq m$), i.e., for every $R > 0$ there
exists $N \in \mathbb{N}$ such that whenever $n \neq m$ and $N \le n + m$, every $x \in X_n$ and
$y \in X_m$ satisfy $R \le d(x, y)$. -/
def IsFinitelySparse : Prop :=
  ∃ X_part : ℕ → Set X,
    (∀ n, (X_part n).Finite) ∧
    (∀ n, (X_part n).Nonempty) ∧
    Pairwise (fun m n ↦ Disjoint (X_part m) (X_part n)) ∧
    (⋃ n, X_part n) = univ ∧
    ∀ R : ℝ, ∃ N : ℕ, ∀ ⦃n m : ℕ⦄, n ≠ m → N ≤ n + m →
      ∀ x ∈ X_part n, ∀ y ∈ X_part m, R ≤ dist x y

variable (X) in
theorem isFinitelySparse_def :
    IsFinitelySparse X =
      (∃ X_part : ℕ → Set X,
        (∀ n, (X_part n).Finite) ∧
        (∀ n, (X_part n).Nonempty) ∧
        Pairwise (fun m n ↦ Disjoint (X_part m) (X_part n)) ∧
        (⋃ n, X_part n) = univ ∧
        ∀ R : ℝ, ∃ N : ℕ, ∀ ⦃n m : ℕ⦄, n ≠ m → N ≤ n + m →
          ∀ x ∈ X_part n, ∀ y ∈ X_part m, R ≤ dist x y) := by
  rfl

/-- An indexed family $U : \iota \to \mathcal{P}(X)$ of subsets of $X$ is **$r$-disjoint** if
distinct members are at pairwise distance strictly larger than $r$ (`sparse.tex`, lines 466–467). -/
def IsRDisjointFamily {ι : Type*} (r : ℝ) (U : ι → Set X) : Prop :=
  Pairwise fun i j ↦ ∀ x ∈ U i, ∀ y ∈ U j, r < dist x y

theorem isRDisjointFamily_def {ι : Type*} (r : ℝ) (U : ι → Set X) :
    IsRDisjointFamily r U = Pairwise fun i j ↦ ∀ x ∈ U i, ∀ y ∈ U j, r < dist x y := by
  rfl

@[simp]
theorem isRDisjointFamily_iff {ι : Type*} {r : ℝ} {U : ι → Set X} :
    IsRDisjointFamily r U ↔ Pairwise fun i j ↦ ∀ x ∈ U i, ∀ y ∈ U j, r < dist x y := by
  rfl

variable (X) in
/-- A metric space $X$ has **asymptotic dimension zero** in the metric sense of `sparse.tex`
(Definition 2.12, lines 460–467) if for every $r > 0$, there is a partition of $X$ into uniformly
bounded $r$-disjoint sets. -/
def HasAsymptoticDimZero : Prop :=
  ∀ r > (0 : ℝ), ∃ (P : Set (Set X)) (D : ℝ),
    0 ≤ D ∧
    (∀ A ∈ P, ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) ∧
    (∀ A ∈ P, ∀ B ∈ P, A ≠ B → ∀ x ∈ A, ∀ y ∈ B, r < dist x y) ∧
    ⋃₀ P = univ

variable (X) in
theorem hasAsymptoticDimZero_def :
    HasAsymptoticDimZero X =
      (∀ r > (0 : ℝ), ∃ (P : Set (Set X)) (D : ℝ),
        0 ≤ D ∧
        (∀ A ∈ P, ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) ∧
        (∀ A ∈ P, ∀ B ∈ P, A ≠ B → ∀ x ∈ A, ∀ y ∈ B, r < dist x y) ∧
        ⋃₀ P = univ) := by
  rfl

end Section2

/-! ### Section 3: Sparsity and Tryposity at Infinity -/

section Section3

variable {X : Type*} [PseudoMetricSpace X]

/-- The set of radii $r \in \mathbb{R}$ for which the closed balls $\overline{B}(x, r)$ and
$\overline{B}(y, r)$ intersect (`sparse.tex`, line 518). -/
def hyperdistRadiusSet (x y : X) : Set ℝ :=
  {r : ℝ | (Metric.closedBall x r ∩ Metric.closedBall y r).Nonempty}

theorem hyperdistRadiusSet_def (x y : X) :
    hyperdistRadiusSet x y =
      {r : ℝ | (Metric.closedBall x r ∩ Metric.closedBall y r).Nonempty} := by
  rfl

@[simp]
theorem mem_hyperdistRadiusSet_iff {x y : X} {r : ℝ} :
    r ∈ hyperdistRadiusSet x y ↔ (Metric.closedBall x r ∩ Metric.closedBall y r).Nonempty := by
  rfl

/-- The **hyperdistance** $hd(x, y) = 2 \inf\{r : \overline{B}(x, r) \cap \overline{B}(y, r) \neq
\emptyset\}$ between $x, y \in X$ (`sparse.tex`, lines 516–519). -/
noncomputable def hyperdist (x y : X) : ℝ :=
  2 * sInf (hyperdistRadiusSet x y)

theorem hyperdist_def (x y : X) :
    hyperdist x y = 2 * sInf (hyperdistRadiusSet x y) := by
  rfl

/-- The **leipodistance** $ld(x, y) = hd(x, y) - d(x, y)$ between $x, y \in X$, measuring the
degree of their failure to have a midpoint (`sparse.tex`, lines 522–525). -/
noncomputable def leipodist (x y : X) : ℝ :=
  hyperdist x y - dist x y

theorem leipodist_def (x y : X) :
    leipodist x y = hyperdist x y - dist x y := by
  rfl

variable (X) in
/-- The **convexity gap** $\gamma(X) = \sup\{ld(x, y) : x, y \in X\}$ of a metric space $X$
(`sparse.tex`, lines 530–534). -/
noncomputable def convexityGap : ℝ :=
  sSup {t : ℝ | ∃ x y : X, t = leipodist x y}

variable (X) in
theorem convexityGap_def :
    convexityGap X = sSup {t : ℝ | ∃ x y : X, t = leipodist x y} := by
  rfl

/-- The convexity gap $\gamma(\overline{B}(x_0, R))$ of the closed ball $\overline{B}(x_0, R)$
viewed as a metric subspace of $X$ (`sparse.tex`, lines 545–546). -/
noncomputable def ballConvexityGap (x₀ : X) (R : ℝ) : ℝ :=
  convexityGap (Metric.closedBall x₀ R)

theorem ballConvexityGap_def (x₀ : X) (R : ℝ) :
    ballConvexityGap x₀ R = convexityGap (Metric.closedBall x₀ R) := by
  rfl

/-- The logarithmic ratio $\frac{\log \gamma(\overline{B}(x_0, R))}{\log R}$ used to define the
lower and upper tryposity orders at infinity (`sparse.tex`, lines 544–547). -/
noncomputable def tryposityRatio (x₀ : X) (R : ℝ) : ℝ :=
  Real.log (ballConvexityGap x₀ R) / Real.log R

theorem tryposityRatio_def (x₀ : X) (R : ℝ) :
    tryposityRatio x₀ R = Real.log (ballConvexityGap x₀ R) / Real.log R := by
  rfl

/-- The **lower tryposity order at infinity** $\underline{\tau}(X) = \varliminf_{R \to \infty}
\frac{\log \gamma(\overline{B}(x_0, R))}{\log R} \in \overline{\mathbb{R}}$ (`sparse.tex`,
lines 542–547). -/
noncomputable def lowerTryposityOrder (x₀ : X) : EReal :=
  liminf (fun R : ℝ ↦ (tryposityRatio x₀ R : EReal)) atTop

theorem lowerTryposityOrder_def (x₀ : X) :
    lowerTryposityOrder x₀ = liminf (fun R : ℝ ↦ (tryposityRatio x₀ R : EReal)) atTop := by
  rfl

/-- The **upper tryposity order at infinity** $\overline{\tau}(X) = \varlimsup_{R \to \infty}
\frac{\log \gamma(\overline{B}(x_0, R))}{\log R} \in \overline{\mathbb{R}}$ (`sparse.tex`,
lines 542–547). -/
noncomputable def upperTryposityOrder (x₀ : X) : EReal :=
  limsup (fun R : ℝ ↦ (tryposityRatio x₀ R : EReal)) atTop

theorem upperTryposityOrder_def (x₀ : X) :
    upperTryposityOrder x₀ = limsup (fun R : ℝ ↦ (tryposityRatio x₀ R : EReal)) atTop := by
  rfl

/-- Predicate asserting that $(X, x_0)$ has tryposity order $\tau \in \mathbb{R}$ at infinity
(`sparse.tex`, lines 548–550). -/
def HasTryposityOrderAt (x₀ : X) (τ : ℝ) : Prop :=
  Tendsto (tryposityRatio x₀) atTop (𝓝 τ)

theorem hasTryposityOrderAt_def (x₀ : X) (τ : ℝ) :
    HasTryposityOrderAt x₀ τ = Tendsto (tryposityRatio x₀) atTop (𝓝 τ) := by
  rfl

@[simp]
theorem hasTryposityOrderAt_iff {x₀ : X} {τ : ℝ} :
    HasTryposityOrderAt x₀ τ ↔ Tendsto (tryposityRatio x₀) atTop (𝓝 τ) := by
  rfl

end Section3

/-! ### Section 4: $(\alpha, K)$-Connectedness and Sparse Ends -/

section Section4

variable {X : Type*} [PseudoMetricSpace X]

/-- Two points $x, y \in X$ are **$(\alpha, K)$-close** relative to a base point $x_0 \in X$ if
$d(x, y) \le K [\min\{d(x, x_0), d(y, x_0)\}]^\alpha + K$ (`sparse.tex`, lines 688–694). -/
def IsAlphaKClose (x₀ : X) (α K : ℝ) (x y : X) : Prop :=
  dist x y ≤ K * (min (dist x x₀) (dist y x₀)) ^ α + K

theorem isAlphaKClose_def (x₀ : X) (α K : ℝ) (x y : X) :
    IsAlphaKClose x₀ α K x y =
      (dist x y ≤ K * (min (dist x x₀) (dist y x₀)) ^ α + K) := by
  rfl

@[simp]
theorem isAlphaKClose_iff {x₀ : X} {α K : ℝ} {x y : X} :
    IsAlphaKClose x₀ α K x y ↔
      dist x y ≤ K * (min (dist x x₀) (dist y x₀)) ^ α + K := by
  rfl

/-- Two points $x, y$ are **$(\alpha, K)$-chained** in $S \subseteq X$ (relative to $x_0$) if there
is a finite chain $x = x_1, x_2, \dots, x_n = y$ in $S$ such that $x_i$ and $x_{i+1}$ are
$(\alpha, K)$-close for each $1 \le i < n$ (`sparse.tex`, lines 695–699). -/
def IsAlphaKChained (x₀ : X) (α K : ℝ) (S : Set X) (x y : X) : Prop :=
  x ∈ S ∧ y ∈ S ∧
    Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ IsAlphaKClose x₀ α K a b) x y

theorem isAlphaKChained_def (x₀ : X) (α K : ℝ) (S : Set X) (x y : X) :
    IsAlphaKChained x₀ α K S x y =
      (x ∈ S ∧ y ∈ S ∧
        Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ IsAlphaKClose x₀ α K a b) x y) := by
  rfl

@[simp]
theorem isAlphaKChained_iff {x₀ : X} {α K : ℝ} {S : Set X} {x y : X} :
    IsAlphaKChained x₀ α K S x y ↔
      x ∈ S ∧ y ∈ S ∧
        Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ IsAlphaKClose x₀ α K a b) x y := by
  rfl

/-- The **$(\alpha, K)$-component** of $x$ in $S \subseteq X$ (relative to $x_0$), defined as the
equivalence class of points $y \in S$ that are $(\alpha, K)$-chained to $x$ in $S$
(`sparse.tex`, lines 701–702). -/
def alphaKComponent (x₀ : X) (α K : ℝ) (S : Set X) (x : X) : Set X :=
  {y : X | IsAlphaKChained x₀ α K S x y}

theorem alphaKComponent_def (x₀ : X) (α K : ℝ) (S : Set X) (x : X) :
    alphaKComponent x₀ α K S x = {y : X | IsAlphaKChained x₀ α K S x y} := by
  rfl

@[simp]
theorem mem_alphaKComponent_iff {x₀ : X} {α K : ℝ} {S : Set X} {x y : X} :
    y ∈ alphaKComponent x₀ α K S x ↔ IsAlphaKChained x₀ α K S x y := by
  rfl

/-- A subset $S \subseteq X$ is **$(\alpha, K)$-connected** (relative to $x_0$) if any two points
$x, y \in S$ are $(\alpha, K)$-chained in $S$ (`sparse.tex`, lines 702–703). -/
def IsAlphaKConnected (x₀ : X) (α K : ℝ) (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, IsAlphaKChained x₀ α K S x y

theorem isAlphaKConnected_def (x₀ : X) (α K : ℝ) (S : Set X) :
    IsAlphaKConnected x₀ α K S = ∀ x ∈ S, ∀ y ∈ S, IsAlphaKChained x₀ α K S x y := by
  rfl

@[simp]
theorem isAlphaKConnected_iff {x₀ : X} {α K : ℝ} {S : Set X} :
    IsAlphaKConnected x₀ α K S ↔ ∀ x ∈ S, ∀ y ∈ S, IsAlphaKChained x₀ α K S x y := by
  rfl

/-- A subset $S \subseteq X$ is **$\alpha$-connected** (relative to $x_0$) if it is
$(\alpha, K)$-connected for some $K > 0$ (`sparse.tex`, lines 702–703). -/
def IsAlphaConnected (x₀ : X) (α : ℝ) (S : Set X) : Prop :=
  ∃ K > (0 : ℝ), IsAlphaKConnected x₀ α K S

theorem isAlphaConnected_def (x₀ : X) (α : ℝ) (S : Set X) :
    IsAlphaConnected x₀ α S = ∃ K > (0 : ℝ), IsAlphaKConnected x₀ α K S := by
  rfl

@[simp]
theorem isAlphaConnected_iff {x₀ : X} {α : ℝ} {S : Set X} :
    IsAlphaConnected x₀ α S ↔ ∃ K > (0 : ℝ), IsAlphaKConnected x₀ α K S := by
  rfl

/-- The distance $d(A, x_0) = \inf\{d(x, x_0) : x \in A\}$ from a subset $A \subseteq X$ to the
base point $x_0$ (`sparse.tex`, line 721). -/
noncomputable def setDistBase (x₀ : X) (A : Set X) : ℝ :=
  sInf ((fun x ↦ dist x x₀) '' A)

theorem setDistBase_def (x₀ : X) (A : Set X) :
    setDistBase x₀ A = sInf ((fun x ↦ dist x x₀) '' A) := by
  rfl

/-- The **real $(\alpha, K)$-ray** sequence $(a_n)_{n=0}^\infty \subset \mathbb{R}_{\ge 0}$, defined
as the barely $(\alpha, K)$-connected sequence starting at $a_0 = 0$ with
$a_{n+1} = a_n + K a_n^\alpha + K$ (`sparse.tex`, lines 869–871, repaired from the subscript
typo $a_n = a_{n-1} + K a_n^\alpha + K$; see `realAlphaKRayTypoRel` and
`README.md#formalization-notes`). -/
noncomputable def realAlphaKRay (α K : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => realAlphaKRay α K n + K * (realAlphaKRay α K n) ^ α + K

theorem realAlphaKRay_zero (α K : ℝ) : realAlphaKRay α K 0 = 0 := by
  rfl

theorem realAlphaKRay_succ (α K : ℝ) (n : ℕ) :
    realAlphaKRay α K (n + 1) =
      realAlphaKRay α K n + K * (realAlphaKRay α K n) ^ α + K := by
  rfl

/-- The literal un-repaired subscript relation $a_0 = 0, a_{n+1} = a_n + K a_{n+1}^\alpha + K$
printed at `sparse.tex:870`, recorded for the errata disproof showing that for $\alpha > 0$ any
positive solution fails to be $(\alpha, K)$-connected and for $\alpha = 1, K \ge 1$ no
nonnegative sequence satisfies the relation. -/
def realAlphaKRayTypoRel (α K : ℝ) (a : ℕ → ℝ) : Prop :=
  a 0 = 0 ∧ (∀ n, 0 ≤ a n) ∧ ∀ n : ℕ, a (n + 1) = a n + K * (a (n + 1)) ^ α + K

theorem realAlphaKRayTypoRel_def (α K : ℝ) (a : ℕ → ℝ) :
    realAlphaKRayTypoRel α K a =
      (a 0 = 0 ∧ (∀ n, 0 ≤ a n) ∧ ∀ n : ℕ, a (n + 1) = a n + K * (a (n + 1)) ^ α + K) := by
  rfl

/-- A sequence $x : \mathbb{N} \to X$ is an **$(\alpha, K)$-quasi-ray** in $S \subseteq X$ (relative
to $x_0$) if $x_n \in S$ for all $n$, consecutive points in the tail outside any ball $B(x_0, R)$
are $(\alpha, K)$-chained in $\mathrm{range}(x) \setminus B(x_0, R)$ (and $\mathrm{range}(x)$ is
$(\alpha, K)$-connected), and $x$ is the image $x_n = \varphi(a_n)$ of some real
$(\alpha, K')$-ray $(a_n) = \mathbb{R}_{(\alpha, K')}$ ($K' > 0$) under a quasi-isometric
embedding (`sparse.tex`, lines 874–880). -/
def IsAlphaKQuasiRay (x₀ : X) (α K : ℝ) (S : Set X) (x : ℕ → X) : Prop :=
  0 < K ∧
  range x ⊆ S ∧
  IsAlphaKConnected x₀ α K (range x) ∧
  (∀ R > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, x n ∉ Metric.ball x₀ R ∧
    IsAlphaKChained x₀ α K (range x \ Metric.ball x₀ R) (x N) (x n)) ∧
  ∃ (K' L C : ℝ), 0 < K' ∧ 1 ≤ L ∧ 0 ≤ C ∧
    ∀ m n : ℕ,
      L⁻¹ * dist (realAlphaKRay α K' m) (realAlphaKRay α K' n) - C ≤ dist (x m) (x n) ∧
        dist (x m) (x n) ≤ L * dist (realAlphaKRay α K' m) (realAlphaKRay α K' n) + C

theorem isAlphaKQuasiRay_def (x₀ : X) (α K : ℝ) (S : Set X) (x : ℕ → X) :
    IsAlphaKQuasiRay x₀ α K S x =
      (0 < K ∧
      range x ⊆ S ∧
      IsAlphaKConnected x₀ α K (range x) ∧
      (∀ R > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, x n ∉ Metric.ball x₀ R ∧
        IsAlphaKChained x₀ α K (range x \ Metric.ball x₀ R) (x N) (x n)) ∧
      ∃ (K' L C : ℝ), 0 < K' ∧ 1 ≤ L ∧ 0 ≤ C ∧
        ∀ m n : ℕ,
          L⁻¹ * dist (realAlphaKRay α K' m) (realAlphaKRay α K' n) - C ≤ dist (x m) (x n) ∧
            dist (x m) (x n) ≤ L * dist (realAlphaKRay α K' m) (realAlphaKRay α K' n) + C) := by
  rfl

/-- The subtype of $(\alpha, K)$-quasi-rays in $S \subseteq X$ relative to $x_0$. -/
abbrev AlphaKQuasiRay (x₀ : X) (α K : ℝ) (S : Set X) : Type _ :=
  {x : ℕ → X // IsAlphaKQuasiRay x₀ α K S x}

/-- Two sequences $x, y : \mathbb{N} \to X$ in $S$ have their unbounded $(\alpha, K)$-components
outside $B(x_0, R)$ in the same $(\alpha, K)$-component of $S \setminus B(x_0, R)$ if their tails
are eventually $(\alpha, K)$-chained in $S \setminus B(x_0, R)$ (`sparse.tex`, lines 882–885). -/
def AlphaKQuasiRaySameComponentAt (x₀ : X) (α K : ℝ) (S : Set X) (R : ℝ) (x y : ℕ → X) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, IsAlphaKChained x₀ α K (S \ Metric.ball x₀ R) (x n) (y n)

theorem alphaKQuasiRaySameComponentAt_def
    (x₀ : X) (α K : ℝ) (S : Set X) (R : ℝ) (x y : ℕ → X) :
    AlphaKQuasiRaySameComponentAt x₀ α K S R x y =
      (∃ N : ℕ, ∀ n ≥ N, IsAlphaKChained x₀ α K (S \ Metric.ball x₀ R) (x n) (y n)) := by
  rfl

@[simp]
theorem alphaKQuasiRaySameComponentAt_iff
    {x₀ : X} {α K : ℝ} {S : Set X} {R : ℝ} {x y : ℕ → X} :
    AlphaKQuasiRaySameComponentAt x₀ α K S R x y ↔
      ∃ N : ℕ, ∀ n ≥ N, IsAlphaKChained x₀ α K (S \ Metric.ball x₀ R) (x n) (y n) := by
  rfl

/-- Equivalence relation $(x_n) \sim (y_n)$ on $(\alpha, K)$-quasi-rays in $S$: for every $R > 0$,
the unbounded $(\alpha, K)$-components of $(x_n) \setminus B(x_0, R)$ and
$(y_n) \setminus B(x_0, R)$ lie in the same $(\alpha, K)$-component of $S \setminus B(x_0, R)$
(`sparse.tex`, lines 882–885). -/
def AlphaKQuasiRayEquiv (x₀ : X) (α K : ℝ) (S : Set X) (x y : ℕ → X) : Prop :=
  ∀ R > (0 : ℝ), AlphaKQuasiRaySameComponentAt x₀ α K S R x y

theorem alphaKQuasiRayEquiv_def (x₀ : X) (α K : ℝ) (S : Set X) (x y : ℕ → X) :
    AlphaKQuasiRayEquiv x₀ α K S x y =
      (∀ R > (0 : ℝ), AlphaKQuasiRaySameComponentAt x₀ α K S R x y) := by
  rfl

@[simp]
theorem alphaKQuasiRayEquiv_iff {x₀ : X} {α K : ℝ} {S : Set X} {x y : ℕ → X} :
    AlphaKQuasiRayEquiv x₀ α K S x y ↔
      ∀ R > (0 : ℝ), AlphaKQuasiRaySameComponentAt x₀ α K S R x y := by
  rfl

theorem IsAlphaKClose.symm {x₀ : X} {α K : ℝ} {x y : X} (h : IsAlphaKClose x₀ α K x y) :
    IsAlphaKClose x₀ α K y x := by
  rw [isAlphaKClose_iff] at h ⊢
  rwa [dist_comm y x, min_comm (dist y x₀) (dist x x₀)]

theorem IsAlphaKClose.mono_K {x₀ : X} {α K K' : ℝ} {x y : X}
    (h : IsAlphaKClose x₀ α K x y) (hKK' : K ≤ K') :
    IsAlphaKClose x₀ α K' x y := by
  rw [isAlphaKClose_iff] at h ⊢
  have hpow : 0 ≤ (min (dist x x₀) (dist y x₀)) ^ α :=
    Real.rpow_nonneg (le_min dist_nonneg dist_nonneg) α
  calc
    dist x y ≤ K * (min (dist x x₀) (dist y x₀)) ^ α + K := h
    _ ≤ K' * (min (dist x x₀) (dist y x₀)) ^ α + K' :=
      add_le_add (mul_le_mul_of_nonneg_right hKK' hpow) hKK'

theorem IsAlphaKChained.refl {x₀ : X} {α K : ℝ} {S : Set X} {x : X} (hx : x ∈ S) :
    IsAlphaKChained x₀ α K S x x :=
  ⟨hx, hx, Relation.ReflTransGen.refl⟩

theorem IsAlphaKChained.symm {x₀ : X} {α K : ℝ} {S : Set X} {x y : X}
    (h : IsAlphaKChained x₀ α K S x y) :
    IsAlphaKChained x₀ α K S y x := by
  rcases h with ⟨hx, hy, hrel⟩
  refine ⟨hy, hx, ?_⟩
  clear hx hy
  induction hrel with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    exact (Relation.ReflTransGen.single ⟨hbc.2.1, hbc.1, hbc.2.2.symm⟩).trans ih

theorem IsAlphaKChained.trans {x₀ : X} {α K : ℝ} {S : Set X} {x y z : X}
    (hxy : IsAlphaKChained x₀ α K S x y) (hyz : IsAlphaKChained x₀ α K S y z) :
    IsAlphaKChained x₀ α K S x z :=
  ⟨hxy.1, hyz.2.1, hxy.2.2.trans hyz.2.2⟩

theorem IsAlphaKChained.mono_K {x₀ : X} {α K K' : ℝ} {S : Set X} {x y : X}
    (h : IsAlphaKChained x₀ α K S x y) (hKK' : K ≤ K') :
    IsAlphaKChained x₀ α K' S x y := by
  rcases h with ⟨hx, hy, hrel⟩
  refine ⟨hx, hy, ?_⟩
  clear hx hy
  induction hrel with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    exact ih.tail ⟨hbc.1, hbc.2.1, hbc.2.2.mono_K hKK'⟩

theorem IsAlphaKChained.mono_set {x₀ : X} {α K : ℝ} {S T : Set X} {x y : X}
    (h : IsAlphaKChained x₀ α K S x y) (hST : S ⊆ T) :
    IsAlphaKChained x₀ α K T x y := by
  rcases h with ⟨hx, hy, hrel⟩
  refine ⟨hST hx, hST hy, ?_⟩
  clear hx hy
  induction hrel with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    exact ih.tail ⟨hST hbc.1, hST hbc.2.1, hbc.2.2⟩

theorem AlphaKQuasiRaySameComponentAt.refl {x₀ : X} {α K : ℝ} {S : Set X} {R : ℝ}
    (hR : 0 < R) (x : AlphaKQuasiRay x₀ α K S) :
    AlphaKQuasiRaySameComponentAt x₀ α K S R x.1 x.1 := by
  obtain ⟨N, hN⟩ := x.2.2.2.2.1 R hR
  refine ⟨N, fun n hn ↦ ?_⟩
  have hmem : x.1 n ∈ S \ Metric.ball x₀ R :=
    ⟨x.2.2.1 (mem_range_self n), (hN n hn).1⟩
  exact IsAlphaKChained.refl hmem

theorem AlphaKQuasiRaySameComponentAt.symm {x₀ : X} {α K : ℝ} {S : Set X} {R : ℝ}
    {x y : ℕ → X} (h : AlphaKQuasiRaySameComponentAt x₀ α K S R x y) :
    AlphaKQuasiRaySameComponentAt x₀ α K S R y x := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun n hn ↦ (hN n hn).symm⟩

theorem AlphaKQuasiRaySameComponentAt.trans {x₀ : X} {α K : ℝ} {S : Set X} {R : ℝ}
    {x y z : ℕ → X}
    (hxy : AlphaKQuasiRaySameComponentAt x₀ α K S R x y)
    (hyz : AlphaKQuasiRaySameComponentAt x₀ α K S R y z) :
    AlphaKQuasiRaySameComponentAt x₀ α K S R x z := by
  obtain ⟨N₁, hN₁⟩ := hxy
  obtain ⟨N₂, hN₂⟩ := hyz
  exact ⟨max N₁ N₂, fun n hn ↦
    (hN₁ n (le_of_max_le_left hn)).trans (hN₂ n (le_of_max_le_right hn))⟩

theorem AlphaKQuasiRaySameComponentAt.mono_K {x₀ : X} {α K K' : ℝ} {S : Set X} {R : ℝ}
    {x y : ℕ → X} (h : AlphaKQuasiRaySameComponentAt x₀ α K S R x y) (hKK' : K ≤ K') :
    AlphaKQuasiRaySameComponentAt x₀ α K' S R x y := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun n hn ↦ (hN n hn).mono_K hKK'⟩

/-- Setoid of $(\alpha, K)$-quasi-rays in $S$ under `AlphaKQuasiRayEquiv` (`sparse.tex`,
lines 882–888). -/
instance alphaKQuasiRaySetoid (x₀ : X) (α K : ℝ) (S : Set X) :
    Setoid (AlphaKQuasiRay x₀ α K S) where
  r x y := AlphaKQuasiRayEquiv x₀ α K S x.1 y.1
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro x R hR
      exact AlphaKQuasiRaySameComponentAt.refl hR x
    · intro x y h R hR
      exact (h R hR).symm
    · intro x y z h₁ h₂ R hR
      exact (h₁ R hR).trans (h₂ R hR)

/-- The type $\mathcal{E}^\alpha_K(S)$ of **$(\alpha, K)$-ends** of $S \subseteq X$ (relative to
$x_0$), defined as the quotient of $(\alpha, K)$-quasi-rays in $S$ by `AlphaKQuasiRayEquiv`
(`sparse.tex`, lines 887–888, 913). -/
abbrev AlphaKEnd (x₀ : X) (α K : ℝ) (S : Set X) : Type _ :=
  Quotient (alphaKQuasiRaySetoid x₀ α K S)

/-- Two $(\alpha, K)$-ends $e_1, e_2 \in \mathcal{E}^\alpha_K(S)$ lie in the same unbounded
$(\alpha, K)$-component of $S \setminus B(x_0, R)$ at radius $R > 0$ (`sparse.tex`,
lines 890–893). -/
def AlphaKEndSameComponentAt (x₀ : X) (α K : ℝ) (S : Set X) (R : ℝ)
    (e₁ e₂ : AlphaKEnd x₀ α K S) : Prop :=
  Quotient.liftOn₂ e₁ e₂
    (fun x y ↦ 0 < R → AlphaKQuasiRaySameComponentAt x₀ α K S R x.1 y.1)
    (by
      intro x₁ y₁ x₂ y₂ hx hy
      exact propext
        ⟨fun h hR ↦ ((hx R hR).symm.trans (h hR)).trans (hy R hR),
         fun h hR ↦ ((hx R hR).trans (h hR)).trans (hy R hR).symm⟩)

/-- Basic open neighborhood of an $(\alpha, K)$-end $e_0 \in \mathcal{E}^\alpha_K(S)$ at radius
$R > 0$ (`sparse.tex`, lines 890–893). -/
def alphaKEndBasicOpen (x₀ : X) (α K : ℝ) (S : Set X) (R : ℝ)
    (e₀ : AlphaKEnd x₀ α K S) : Set (AlphaKEnd x₀ α K S) :=
  {e | AlphaKEndSameComponentAt x₀ α K S R e₀ e}

theorem alphaKEndBasicOpen_def (x₀ : X) (α K : ℝ) (S : Set X) (R : ℝ)
    (e₀ : AlphaKEnd x₀ α K S) :
    alphaKEndBasicOpen x₀ α K S R e₀ =
      {e | AlphaKEndSameComponentAt x₀ α K S R e₀ e} := by
  rfl

@[simp]
theorem mem_alphaKEndBasicOpen_iff {x₀ : X} {α K : ℝ} {S : Set X} {R : ℝ}
    {e₀ e : AlphaKEnd x₀ α K S} :
    e ∈ alphaKEndBasicOpen x₀ α K S R e₀ ↔
      AlphaKEndSameComponentAt x₀ α K S R e₀ e := by
  rfl

/-- Topology on the space $\mathcal{E}^\alpha_K(S)$ of $(\alpha, K)$-ends generated by the basic
open sets `alphaKEndBasicOpen x₀ α K S R e₀` for $R > 0$ (`sparse.tex`, lines 890–893). -/
instance instTopologicalSpaceAlphaKEnd (x₀ : X) (α K : ℝ) (S : Set X) :
    TopologicalSpace (AlphaKEnd x₀ α K S) :=
  TopologicalSpace.generateFrom
    {U : Set (AlphaKEnd x₀ α K S) |
      ∃ (R : ℝ) (_ : 0 < R) (e₀ : AlphaKEnd x₀ α K S),
        U = alphaKEndBasicOpen x₀ α K S R e₀}

/-- The disjoint union $\bigsqcup_{K > 0} \mathcal{E}^\alpha_K(S)$ of $(\alpha, K)$-ends over all
$K > 0$ (`sparse.tex`, lines 913–915). -/
abbrev SigmaAlphaKEnd (x₀ : X) (α : ℝ) (S : Set X) : Type _ :=
  Σ K : {K : ℝ // 0 < K}, AlphaKEnd x₀ α K.1 S

/-- Equivalence relation on $\bigsqcup_{K > 0} \mathcal{E}^\alpha_K(S)$:
$(K_1, E_1) \sim (K_2, E_2)$ if there exists $L \ge \max(K_1, K_2)$ such that $E_1$ and $E_2$ are
contained in the same $(\alpha, L)$-end $F \in \mathcal{E}^\alpha_L(S)$ (`sparse.tex`,
lines 914–917). -/
def SigmaAlphaKEndRel (x₀ : X) (α : ℝ) (S : Set X)
    (p q : SigmaAlphaKEnd x₀ α S) : Prop :=
  Quotient.liftOn₂ p.2 q.2
    (fun x y ↦ ∃ L : ℝ, p.1.1 ≤ L ∧ q.1.1 ≤ L ∧ AlphaKQuasiRayEquiv x₀ α L S x.1 y.1)
    (by
      intro x₁ y₁ x₂ y₂ hx hy
      refine propext ⟨fun ⟨L, hLp, hLq, hxy⟩ ↦ ⟨L, hLp, hLq, fun R hR ↦ ?_⟩,
        fun ⟨L, hLp, hLq, hxy⟩ ↦ ⟨L, hLp, hLq, fun R hR ↦ ?_⟩⟩
      · exact (((hx R hR).mono_K hLp).symm.trans (hxy R hR)).trans ((hy R hR).mono_K hLq)
      · exact (((hx R hR).mono_K hLp).trans (hxy R hR)).trans ((hy R hR).mono_K hLq).symm)

/-- Setoid on $\bigsqcup_{K > 0} \mathcal{E}^\alpha_K(S)$ defining the direct limit space
$\mathcal{E}^\alpha_\infty(S)$ of $\alpha$-ends (`sparse.tex`, lines 914–924). -/
instance sigmaAlphaKEndSetoid (x₀ : X) (α : ℝ) (S : Set X) :
    Setoid (SigmaAlphaKEnd x₀ α S) where
  r := SigmaAlphaKEndRel x₀ α S
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨K, e⟩
      refine Quotient.inductionOn e fun x ↦ ?_
      exact ⟨K.1, le_rfl, le_rfl, fun R hR ↦ AlphaKQuasiRaySameComponentAt.refl hR x⟩
    · rintro ⟨K₁, e₁⟩ ⟨K₂, e₂⟩
      refine Quotient.inductionOn₂ e₁ e₂ fun _ _ h ↦ ?_
      rcases h with ⟨L, hLp, hLq, hxy⟩
      exact ⟨L, hLq, hLp, fun R hR ↦ (hxy R hR).symm⟩
    · rintro ⟨K₁, e₁⟩ ⟨K₂, e₂⟩ ⟨K₃, e₃⟩
      refine Quotient.inductionOn₃ e₁ e₂ e₃ fun _ _ _ h₁ h₂ ↦ ?_
      rcases h₁ with ⟨L₁, hL₁p, _, hxy⟩
      rcases h₂ with ⟨L₂, _, hL₂r, hyz⟩
      exact ⟨max L₁ L₂, hL₁p.trans (le_max_left L₁ L₂), hL₂r.trans (le_max_right L₁ L₂),
        fun R hR ↦ ((hxy R hR).mono_K (le_max_left L₁ L₂)).trans
          ((hyz R hR).mono_K (le_max_right L₁ L₂))⟩

/-- The space $\mathcal{E}^\alpha_\infty(S) = \bigsqcup_{K > 0} \mathcal{E}^\alpha_K(S) / \sim$ of
**$\alpha$-ends** of $S \subseteq X$ relative to $x_0$ (`sparse.tex`, lines 919–924). -/
abbrev AlphaEnd (x₀ : X) (α : ℝ) (S : Set X) : Type _ :=
  Quotient (sigmaAlphaKEndSetoid x₀ α S)

/-- Canonical inclusion map $E \mapsto [E]$ from $\mathcal{E}^\alpha_K(S)$ into the direct limit
$\mathcal{E}^\alpha_\infty(S)$ (`sparse.tex`, lines 926–927). -/
def alphaKEndToAlphaEnd (x₀ : X) (α : ℝ) (S : Set X)
    (K : {K : ℝ // 0 < K}) (e : AlphaKEnd x₀ α K.1 S) : AlphaEnd x₀ α S :=
  Quotient.mk (sigmaAlphaKEndSetoid x₀ α S) ⟨K, e⟩

theorem alphaKEndToAlphaEnd_def (x₀ : X) (α : ℝ) (S : Set X)
    (K : {K : ℝ // 0 < K}) (e : AlphaKEnd x₀ α K.1 S) :
    alphaKEndToAlphaEnd x₀ α S K e =
      Quotient.mk (sigmaAlphaKEndSetoid x₀ α S) ⟨K, e⟩ := by
  rfl

/-- Direct limit (coinduced) topology on the space $\mathcal{E}^\alpha_\infty(S)$ of $\alpha$-ends:
a set of $\alpha$-ends is open if and only if for every $K > 0$, its preimage in
$\mathcal{E}^\alpha_K(S)$ is open (`sparse.tex`, lines 929–931). -/
instance instTopologicalSpaceAlphaEnd (x₀ : X) (α : ℝ) (S : Set X) :
    TopologicalSpace (AlphaEnd x₀ α S) :=
  ⨆ K : {K : ℝ // 0 < K},
    TopologicalSpace.coinduced (alphaKEndToAlphaEnd x₀ α S K)
      (instTopologicalSpaceAlphaKEnd x₀ α K.1 S)

end Section4

end Papers.arxiv_2606_12202
