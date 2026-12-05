module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Philipp Neumann, "A Multi-Body
   Dobrushin-Sokal Criterion -- Part II", arXiv:2606.29404 (v1),
   https://arxiv.org/abs/2606.29404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Lattice Configurations, Poisson Convolution, and Hypergraph Families

This module defines the lattice-gas configuration space $\mathbf N(\mathbb X)$, simple and
conditionally simple configurations, multivariate factorials and multinomials, Poisson convolution
and formal series operations ($\exp_\ast$, $\log_\ast$, $\bullet^{\ast -1}$, shift derivations,
and multivariate Poisson evaluation $\pi^z$ / $\Pi^z$), and finite hypergraph, cluster hypergraph,
and conditional spanning hypergraph families from `arXiv:2606.29404v1`.

## Main declarations

* `Papers.«arxiv-2606.29404».configCard`, `configCountOn`, `diracConfig`, `IsSupportedOn`,
  `IsSimpleConfig`, `IsCondSimpleConfig`, `finsetConfig`, `tupleConfig`, `tupleSubConfig`:
  multi-index configurations, simple subset configurations, and tuple projections.
* `Papers.«arxiv-2606.29404».configFactorial`, `configPow`, `finsetPow`, `multiChoose`,
  `multiMultinomial`: multivariate factorials, monomials, and multinomial coefficients.
* `Papers.«arxiv-2606.29404».convOne`, `poissonConv`, `poissonFinConv`, `poissonConvPow`,
  `genPoissonConv`, `convExp`, `convLog`, `convInv`, `shiftDeriv`, `poissonEval`,
  `poissonEvalENNReal`, `poissonShift`, `poissonShiftENNReal`, `restrictActivity`:
  Poisson convolution algebra and multivariate series evaluation.
* `Papers.«arxiv-2606.29404».primalSimpleGraph`, `hypergraphs`, `clusterHypergraphs`,
  `standardGraphs`, `connectedGraphs`, `hypergraphSpan`, `condHypergraphs`,
  `condSpanningHypergraphs`: hypergraphs, cluster hypergraphs, standard graphs, and conditional
  spanning hypergraphs.

## Source correspondence

* `arXiv:2606.29404v1`, Subsections 2.1--2.3, Section 3 (`\label{sec:prelims-convolution-poisson}`),
  and Subsection 4.4.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_29404

open scoped ENNReal NNReal

/-! ### 1. Configurations on a Lattice -/

/-- Total particle count $|\mathbf n| = \sum_{x \in \mathbb X} n_x$ of a configuration. -/
def configCard {X : Type*} (n : X →₀ ℕ) : ℕ :=
  n.sum fun _ k ↦ k

lemma configCard_def {X : Type*} (n : X →₀ ℕ) : configCard n = n.sum fun _ k ↦ k := by
  unfold configCard; rfl

@[simp]
lemma configCard_zero {X : Type*} : configCard (0 : X →₀ ℕ) = 0 := by
  simp [configCard]

@[simp]
lemma configCard_add {X : Type*} (m n : X →₀ ℕ) :
    configCard (m + n) = configCard m + configCard n := by
  unfold configCard
  exact Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- Particle count $\mathbf n[S] = \sum_{x \in S} n_x$ inside an arbitrary subset $S$. -/
noncomputable def configCountOn {X : Type*} (n : X →₀ ℕ) (S : Set X) : ℕ :=
  ∑ x ∈ @Finset.filter X (· ∈ S) (Classical.decPred _) n.support, n x

lemma configCountOn_def {X : Type*} (n : X →₀ ℕ) (S : Set X) :
    configCountOn n S = ∑ x ∈ @Finset.filter X (· ∈ S) (Classical.decPred _) n.support, n x := by
  unfold configCountOn; rfl

@[simp]
lemma configCountOn_univ {X : Type*} (n : X →₀ ℕ) : configCountOn n Set.univ = configCard n := by
  simp [configCountOn, configCard, Finsupp.sum]

@[simp]
lemma configCountOn_zero {X : Type*} (S : Set X) : configCountOn (0 : X →₀ ℕ) S = 0 := by
  simp [configCountOn]

/-- Single-particle Dirac configuration $\delta_x$ at site $x$. -/
noncomputable def diracConfig {X : Type*} (x : X) : X →₀ ℕ :=
  Finsupp.single x 1

lemma diracConfig_def {X : Type*} (x : X) : diracConfig x = Finsupp.single x 1 := by
  unfold diracConfig; rfl

@[simp]
lemma diracConfig_apply_self {X : Type*} (x : X) : diracConfig x x = 1 := by
  unfold diracConfig; exact Finsupp.single_eq_same

lemma diracConfig_apply_of_ne {X : Type*} {x y : X} (h : x ≠ y) : diracConfig x y = 0 := by
  unfold diracConfig; exact Finsupp.single_eq_of_ne h.symm

@[simp]
lemma configCard_diracConfig {X : Type*} (x : X) : configCard (diracConfig x) = 1 := by
  simp [configCard, diracConfig]

@[simp]
lemma diracConfig_ne_zero {X : Type*} (x : X) : diracConfig x ≠ 0 := by
  simp [diracConfig]

/-- Predicate that a configuration $\mathbf n$ is supported inside $\Lambda$, i.e.,
$\mathbf n \in \mathbf N(\Lambda)$. -/
def IsSupportedOn {X : Type*} (n : X →₀ ℕ) (Λ : Set X) : Prop :=
  (n.support : Set X) ⊆ Λ

lemma isSupportedOn_def {X : Type*} (n : X →₀ ℕ) (Λ : Set X) :
    IsSupportedOn n Λ = ((n.support : Set X) ⊆ Λ) := by
  unfold IsSupportedOn; rfl

lemma isSupportedOn_iff {X : Type*} {n : X →₀ ℕ} {Λ : Set X} :
    IsSupportedOn n Λ ↔ ∀ x, n x ≠ 0 → x ∈ Λ := by
  simp [IsSupportedOn, Set.subset_def]

@[simp]
lemma isSupportedOn_zero {X : Type*} (Λ : Set X) : IsSupportedOn (0 : X →₀ ℕ) Λ := by
  simp [isSupportedOn_iff]

@[simp]
lemma isSupportedOn_univ {X : Type*} (n : X →₀ ℕ) : IsSupportedOn n Set.univ := by
  simp [isSupportedOn_iff]

/-- Predicate that a configuration has at most one particle per site ($\mathbf n \in \mathbf F$). -/
def IsSimpleConfig {X : Type*} (n : X →₀ ℕ) : Prop :=
  ∀ x, n x ≤ 1

lemma isSimpleConfig_def {X : Type*} (n : X →₀ ℕ) : IsSimpleConfig n = ∀ x, n x ≤ 1 := by
  unfold IsSimpleConfig; rfl

lemma isSimpleConfig_iff {X : Type*} {n : X →₀ ℕ} : IsSimpleConfig n ↔ ∀ x, n x ≤ 1 := by
  unfold IsSimpleConfig; exact Iff.rfl

@[simp]
lemma isSimpleConfig_zero {X : Type*} : IsSimpleConfig (0 : X →₀ ℕ) := by
  simp [isSimpleConfig_iff]

@[simp]
lemma isSimpleConfig_diracConfig {X : Type*} (x : X) : IsSimpleConfig (diracConfig x) := by
  rw [isSimpleConfig_iff]
  intro y
  by_cases h : x = y
  · subst h; simp
  · simp [diracConfig_apply_of_ne h]

/-- Conditional simplicity $\mathbf n \in \mathbf F_{\mid \mathbf b}$: $\mathbf n$ is simple and
disjoint from the support of $\mathbf b$. -/
def IsCondSimpleConfig {X : Type*} (n b : X →₀ ℕ) : Prop :=
  IsSimpleConfig n ∧ ∀ x, n x ≠ 0 → b x = 0

lemma isCondSimpleConfig_def {X : Type*} (n b : X →₀ ℕ) :
    IsCondSimpleConfig n b = (IsSimpleConfig n ∧ ∀ x, n x ≠ 0 → b x = 0) := by
  unfold IsCondSimpleConfig; rfl

lemma isCondSimpleConfig_iff {X : Type*} {n b : X →₀ ℕ} :
    IsCondSimpleConfig n b ↔ IsSimpleConfig n ∧ ∀ x, n x ≠ 0 → b x = 0 := by
  unfold IsCondSimpleConfig; exact Iff.rfl

@[simp]
lemma isCondSimpleConfig_zero_right {X : Type*} (n : X →₀ ℕ) :
    IsCondSimpleConfig n 0 ↔ IsSimpleConfig n := by
  simp [isCondSimpleConfig_iff]

@[simp]
lemma isCondSimpleConfig_zero_left {X : Type*} (b : X →₀ ℕ) :
    IsCondSimpleConfig 0 b := by
  simp [isCondSimpleConfig_iff]

/-- Simple configuration $\mathbf 1_S = \sum_{x \in S} \delta_x$ associated to a finite subset
$S \Subset \mathbb X$. -/
noncomputable def finsetConfig {X : Type*} (S : Finset X) : X →₀ ℕ :=
  ∑ x ∈ S, diracConfig x

lemma finsetConfig_def {X : Type*} (S : Finset X) :
    finsetConfig S = ∑ x ∈ S, diracConfig x := by
  unfold finsetConfig; rfl

@[simp]
lemma finsetConfig_empty {X : Type*} : finsetConfig (∅ : Finset X) = 0 := by
  unfold finsetConfig; exact Finset.sum_empty

@[simp]
lemma finsetConfig_singleton {X : Type*} (x : X) : finsetConfig ({x} : Finset X) = diracConfig x :=
  by unfold finsetConfig; exact Finset.sum_singleton diracConfig x

lemma finsetConfig_apply {X : Type*} (S : Finset X) (x : X) :
    finsetConfig S x = @ite _ (x ∈ S) (Classical.propDecidable _) 1 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [finsetConfig_def, Finset.sum_insert ha, ← finsetConfig_def, Finsupp.add_apply, ih]
    by_cases hax : a = x
    · subst hax; simp [ha]
    · simp [diracConfig_apply_of_ne hax, Ne.symm hax]

@[simp]
lemma isSimpleConfig_finsetConfig {X : Type*} (S : Finset X) :
    IsSimpleConfig (finsetConfig S) := by
  rw [isSimpleConfig_iff]
  intro x
  rw [finsetConfig_apply]
  split_ifs <;> lia

@[simp]
lemma configCard_finsetConfig {X : Type*} (S : Finset X) :
    configCard (finsetConfig S) = S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [finsetConfig_def, Finset.sum_insert ha, ← finsetConfig_def, configCard_add,
      configCard_diracConfig, ih, Finset.card_insert_of_notMem ha, Nat.add_comm]

/-- Symmetrized configuration $\sum_{j \in J} \delta_{x_j}$ of a finite particle tuple
$\mathbf x \in \mathbb X^J$. -/
noncomputable def tupleConfig {J X : Type*} [Fintype J] (xs : J → X) : X →₀ ℕ :=
  ∑ j : J, diracConfig (xs j)

lemma tupleConfig_def {J X : Type*} [Fintype J] (xs : J → X) :
    tupleConfig xs = ∑ j : J, diracConfig (xs j) := by
  unfold tupleConfig; rfl

/-- Symmetrized sub-configuration $\mathbf x_S = \sum_{j \in S} \delta_{x_j}$ restricted to an
index subset $S \subseteq J$. -/
noncomputable def tupleSubConfig {J X : Type*} (xs : J → X) (S : Finset J) : X →₀ ℕ :=
  ∑ j ∈ S, diracConfig (xs j)

lemma tupleSubConfig_def {J X : Type*} (xs : J → X) (S : Finset J) :
    tupleSubConfig xs S = ∑ j ∈ S, diracConfig (xs j) := by
  unfold tupleSubConfig; rfl

@[simp]
lemma tupleSubConfig_empty {J X : Type*} (xs : J → X) : tupleSubConfig xs ∅ = 0 := by
  unfold tupleSubConfig; exact Finset.sum_empty

@[simp]
lemma tupleSubConfig_univ {J X : Type*} [Fintype J] (xs : J → X) :
    tupleSubConfig xs Finset.univ = tupleConfig xs := by
  unfold tupleSubConfig tupleConfig; rfl

/-- Multivariate factorial $\mathbf n! = \prod_{x \in \mathbb X} n_x!$. -/
def configFactorial {X : Type*} (n : X →₀ ℕ) : ℕ :=
  n.prod fun _ k ↦ k.factorial

lemma configFactorial_def {X : Type*} (n : X →₀ ℕ) :
    configFactorial n = n.prod fun _ k ↦ k.factorial := by
  unfold configFactorial; rfl

@[simp]
lemma configFactorial_zero {X : Type*} : configFactorial (0 : X →₀ ℕ) = 1 := by
  unfold configFactorial; exact Finsupp.prod_zero_index

lemma configFactorial_pos {X : Type*} (n : X →₀ ℕ) : 0 < configFactorial n := by
  classical
  unfold configFactorial
  exact Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _

lemma configFactorial_ne_zero {X : Type*} (n : X →₀ ℕ) : configFactorial n ≠ 0 :=
  (configFactorial_pos n).ne'

@[simp]
lemma configFactorial_diracConfig {X : Type*} (x : X) : configFactorial (diracConfig x) = 1 := by
  unfold configFactorial diracConfig
  rw [Finsupp.prod_single_index] <;> rfl

lemma configFactorial_eq_one_of_isSimpleConfig {X : Type*} {n : X →₀ ℕ} (hn : IsSimpleConfig n) :
    configFactorial n = 1 := by
  unfold configFactorial Finsupp.prod
  refine Finset.prod_eq_one fun x _ ↦ ?_
  have hx : n x ≤ 1 := isSimpleConfig_iff.mp hn x
  obtain h0 | h1 : n x = 0 ∨ n x = 1 := by lia
  · simp [h0]
  · simp [h1]

/-- Multivariate activity monomial $z^{\mathbf n} = \prod_{x \in \mathbb X} z(x)^{n_x}$. -/
def configPow {X M : Type*} [CommMonoid M] (z : X → M) (n : X →₀ ℕ) : M :=
  n.prod fun x k ↦ z x ^ k

lemma configPow_def {X M : Type*} [CommMonoid M] (z : X → M) (n : X →₀ ℕ) :
    configPow z n = n.prod fun x k ↦ z x ^ k := by
  unfold configPow; rfl

@[simp]
lemma configPow_zero {X M : Type*} [CommMonoid M] (z : X → M) :
    configPow z 0 = 1 := by
  unfold configPow; exact Finsupp.prod_zero_index

lemma configPow_add {X M : Type*} [CommMonoid M] (z : X → M) (m n : X →₀ ℕ) :
    configPow z (m + n) = configPow z m * configPow z n := by
  unfold configPow
  exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)

@[simp]
lemma configPow_diracConfig {X M : Type*} [CommMonoid M] (z : X → M) (x : X) :
    configPow z (diracConfig x) = z x := by
  unfold configPow diracConfig
  rw [Finsupp.prod_single_index]
  · exact pow_one _
  · exact pow_zero _

/-- Finite-subset product $z^S = \prod_{x \in S} z(x)$. -/
def finsetPow {X M : Type*} [CommMonoid M] (z : X → M) (S : Finset X) : M :=
  ∏ x ∈ S, z x

lemma finsetPow_def {X M : Type*} [CommMonoid M] (z : X → M) (S : Finset X) :
    finsetPow z S = ∏ x ∈ S, z x := by
  unfold finsetPow; rfl

@[simp]
lemma finsetPow_empty {X M : Type*} [CommMonoid M] (z : X → M) : finsetPow z ∅ = 1 := by
  unfold finsetPow; exact Finset.prod_empty

@[simp]
lemma finsetPow_singleton {X M : Type*} [CommMonoid M] (z : X → M) (x : X) :
    finsetPow z {x} = z x := by
  unfold finsetPow; exact Finset.prod_singleton z x

@[simp]
lemma configPow_finsetConfig {X M : Type*} [CommMonoid M] (z : X → M) (S : Finset X) :
    configPow z (finsetConfig S) = finsetPow z S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [finsetConfig_def, Finset.sum_insert ha, ← finsetConfig_def, configPow_add,
      configPow_diracConfig, ih, finsetPow_def z (insert a s), Finset.prod_insert ha,
      ← finsetPow_def]

/-- Multivariate binomial coefficient $\binom{\mathbf n}{\mathbf k} =
\prod_{x \in \mathbb X} \binom{n_x}{k_x}$. -/
noncomputable def multiChoose {X : Type*} (n k : X →₀ ℕ) : ℕ :=
  @ite _ (k ≤ n) (Classical.propDecidable _) (n.prod fun x m ↦ m.choose (k x)) 0

lemma multiChoose_def {X : Type*} (n k : X →₀ ℕ) :
    multiChoose n k =
      @ite _ (k ≤ n) (Classical.propDecidable _) (n.prod fun x m ↦ m.choose (k x)) 0 := by
  unfold multiChoose; rfl

lemma multiChoose_of_not_le {X : Type*} {n k : X →₀ ℕ} (h : ¬ k ≤ n) :
    multiChoose n k = 0 := by
  simp [multiChoose, h]

@[simp]
lemma multiChoose_zero_right {X : Type*} (n : X →₀ ℕ) : multiChoose n 0 = 1 := by
  simp [multiChoose, Finsupp.prod]

@[simp]
lemma multiChoose_self {X : Type*} (n : X →₀ ℕ) : multiChoose n n = 1 := by
  simp [multiChoose, Finsupp.prod]

/-- Multivariate multinomial coefficient $\binom{\mathbf n}{(\mathbf k^{(l)})_{l \in L}}$. -/
noncomputable def multiMultinomial {L X : Type*} [Fintype L] (n : X →₀ ℕ)
    (ks : L → (X →₀ ℕ)) : ℕ :=
  @ite _ (∑ l : L, ks l = n) (Classical.propDecidable _)
    (configFactorial n / ∏ l : L, configFactorial (ks l)) 0

lemma multiMultinomial_def {L X : Type*} [Fintype L] (n : X →₀ ℕ) (ks : L → (X →₀ ℕ)) :
    multiMultinomial n ks =
      @ite _ (∑ l : L, ks l = n) (Classical.propDecidable _)
        (configFactorial n / ∏ l : L, configFactorial (ks l)) 0 := by
  unfold multiMultinomial; rfl

lemma multiMultinomial_of_sum_ne {L X : Type*} [Fintype L] {n : X →₀ ℕ} {ks : L → (X →₀ ℕ)}
    (h : ∑ l : L, ks l ≠ n) : multiMultinomial n ks = 0 := by
  simp [multiMultinomial, h]

/-! ### 2. Poisson Convolution, Formal Series Operations, and Shift Derivation -/

/-- Binary antidiagonal $\{(\mathbf k, \mathbf l) \in \mathbf N^2 \mid \mathbf k + \mathbf l =
\mathbf n\}$. -/
noncomputable def poissonAntidiag {X : Type*} (n : X →₀ ℕ) : Finset ((X →₀ ℕ) × (X →₀ ℕ)) :=
  @Finset.antidiagonal (X →₀ ℕ) _ (@Finsupp.instHasAntidiagonal X (Classical.decEq X)) n

@[simp]
lemma mem_poissonAntidiag {X : Type*} {n : X →₀ ℕ} {p : (X →₀ ℕ) × (X →₀ ℕ)} :
    p ∈ poissonAntidiag n ↔ p.1 + p.2 = n := by
  unfold poissonAntidiag
  exact @Finset.mem_antidiagonal (X →₀ ℕ) _ (@Finsupp.instHasAntidiagonal X (Classical.decEq X)) n p

@[simp]
lemma poissonAntidiag_zero {X : Type*} :
    poissonAntidiag (0 : X →₀ ℕ) = {(0, 0)} := by
  ext ⟨a, b⟩
  simp

/-- Finite $L$-indexed antidiagonal $\{(\mathbf k^{(l)})_{l \in L} \in \mathbf N^L \mid
\sum_{l \in L} \mathbf k^{(l)} = \mathbf n\}$. -/
noncomputable def poissonFinAntidiag (L : Type*) [Fintype L] {X : Type*} (n : X →₀ ℕ) :
    Finset (L → (X →₀ ℕ)) :=
  (@Finset.finsuppAntidiag L (X →₀ ℕ) (Classical.decEq L) _
    (@Finsupp.instHasAntidiagonal X (Classical.decEq X)) (Classical.decEq _) Finset.univ n).map
    Finsupp.equivFunOnFinite.toEmbedding

@[simp]
lemma mem_poissonFinAntidiag {L X : Type*} [Fintype L] {n : X →₀ ℕ} {ks : L → (X →₀ ℕ)} :
    ks ∈ poissonFinAntidiag L n ↔ ∑ l : L, ks l = n := by
  classical
  simp only [poissonFinAntidiag, Finset.mem_map_equiv]
  have hmem := @Finset.mem_finsuppAntidiag L (X →₀ ℕ) (Classical.decEq L) _
    (@Finsupp.instHasAntidiagonal X (Classical.decEq X)) (Classical.decEq _) Finset.univ n
    (Finsupp.equivFunOnFinite.symm ks)
  rw [hmem]
  simp

/-- Convolution identity element $1_\ast = \mathbf 1_{\{0\}}$. -/
noncomputable def convOne {X R : Type*} [Zero R] [One R] (n : X →₀ ℕ) : R :=
  @ite _ (n = 0) (Classical.propDecidable _) 1 0

lemma convOne_def {X R : Type*} [Zero R] [One R] (n : X →₀ ℕ) :
    (convOne n : R) = @ite R (n = 0) (Classical.propDecidable _) 1 0 := by
  unfold convOne; rfl

@[simp]
lemma convOne_zero {X R : Type*} [Zero R] [One R] : convOne (0 : X →₀ ℕ) = (1 : R) := by
  simp [convOne]

lemma convOne_of_ne_zero {X R : Type*} [Zero R] [One R] {n : X →₀ ℕ} (hn : n ≠ 0) :
    convOne n = (0 : R) := by
  simp [convOne, hn]

/-- Binary Poisson convolution $(g \ast h)(\mathbf n) = \sum_{\mathbf k + \mathbf l = \mathbf n}
\binom{\mathbf n}{\mathbf k} g(\mathbf k) h(\mathbf l)$. -/
noncomputable def poissonConv {X R : Type*} [Semiring R] (g h : (X →₀ ℕ) → R)
    (n : X →₀ ℕ) : R :=
  ∑ kl ∈ poissonAntidiag n, (multiChoose n kl.1 : R) * g kl.1 * h kl.2

lemma poissonConv_apply {X R : Type*} [Semiring R] (g h : (X →₀ ℕ) → R) (n : X →₀ ℕ) :
    poissonConv g h n = ∑ kl ∈ poissonAntidiag n, (multiChoose n kl.1 : R) * g kl.1 * h kl.2 := by
  unfold poissonConv; rfl

/-- Finite $L$-fold Poisson convolution $\big(\Conv_{l \in L} g_l\big)(\mathbf n)$. -/
noncomputable def poissonFinConv {L X R : Type*} [Fintype L] [CommSemiring R]
    (gs : L → (X →₀ ℕ) → R) (n : X →₀ ℕ) : R :=
  ∑ ks ∈ poissonFinAntidiag L n, (multiMultinomial n ks : R) * ∏ l : L, gs l (ks l)

lemma poissonFinConv_apply {L X R : Type*} [Fintype L] [CommSemiring R]
    (gs : L → (X →₀ ℕ) → R) (n : X →₀ ℕ) :
    poissonFinConv gs n =
      ∑ ks ∈ poissonFinAntidiag L n, (multiMultinomial n ks : R) * ∏ l : L, gs l (ks l) := by
  unfold poissonFinConv; rfl

/-- Iterated convolution power $g^{\ast m}$. -/
noncomputable def poissonConvPow {X R : Type*} [Semiring R] (g : (X →₀ ℕ) → R) :
    ℕ → (X →₀ ℕ) → R
  | 0 => convOne
  | m + 1 => poissonConv (poissonConvPow g m) g

@[simp]
lemma poissonConvPow_zero {X R : Type*} [Semiring R] (g : (X →₀ ℕ) → R) :
    poissonConvPow g 0 = convOne := by
  rw [poissonConvPow]

@[simp]
lemma poissonConvPow_succ {X R : Type*} [Semiring R] (g : (X →₀ ℕ) → R) (m : ℕ) :
    poissonConvPow g (m + 1) = poissonConv (poissonConvPow g m) g := by
  rw [poissonConvPow]

/-- Generalized $L$-fold convolution coefficient operation
$G(\mathbf n) = \sum_{\mathbf k \in \mathbf N^L} \binom{\mathbf n}{\mathbf k} g(\mathbf k)$. -/
noncomputable def genPoissonConv {L X R : Type*} [Fintype L] [Semiring R]
    (g : (L → (X →₀ ℕ)) → R) (n : X →₀ ℕ) : R :=
  ∑ ks ∈ poissonFinAntidiag L n, (multiMultinomial n ks : R) * g ks

lemma genPoissonConv_apply {L X R : Type*} [Fintype L] [Semiring R]
    (g : (L → (X →₀ ℕ)) → R) (n : X →₀ ℕ) :
    genPoissonConv g n = ∑ ks ∈ poissonFinAntidiag L n, (multiMultinomial n ks : R) * g ks := by
  unfold genPoissonConv; rfl

/-- Convolution exponential $\exp_\ast g = \sum_{m \ge 0} g^{\ast m} / m!$. -/
noncomputable def convExp {X : Type*} (g : (X →₀ ℕ) → ℂ) (n : X →₀ ℕ) : ℂ :=
  ∑' m : ℕ, poissonConvPow g m n / (m.factorial : ℂ)

lemma convExp_apply {X : Type*} (g : (X →₀ ℕ) → ℂ) (n : X →₀ ℕ) :
    convExp g n = ∑' m : ℕ, poissonConvPow g m n / (m.factorial : ℂ) := by
  unfold convExp; rfl

/-- Convolution logarithm $\log_\ast h = \sum_{m \ge 1} (-1)^{m-1} (h - 1_\ast)^{\ast m} / m$. -/
noncomputable def convLog {X : Type*} (h : (X →₀ ℕ) → ℂ) (n : X →₀ ℕ) : ℂ :=
  ∑' m : ℕ, if m = 0 then 0 else (-1 : ℂ) ^ (m - 1) * poissonConvPow (h - convOne) m n / (m : ℂ)

lemma convLog_apply {X : Type*} (h : (X →₀ ℕ) → ℂ) (n : X →₀ ℕ) :
    convLog h n = ∑' m : ℕ,
      if m = 0 then 0 else (-1 : ℂ) ^ (m - 1) * poissonConvPow (h - convOne) m n / (m : ℂ) := by
  unfold convLog; rfl

/-- Convolution reciprocal $h^{\ast -1} = \sum_{m \ge 0} (-1)^m (h - 1_\ast)^{\ast m}$. -/
noncomputable def convInv {X : Type*} (h : (X →₀ ℕ) → ℂ) (n : X →₀ ℕ) : ℂ :=
  ∑' m : ℕ, (-1 : ℂ) ^ m * poissonConvPow (h - convOne) m n

lemma convInv_apply {X : Type*} (h : (X →₀ ℕ) → ℂ) (n : X →₀ ℕ) :
    convInv h n = ∑' m : ℕ, (-1 : ℂ) ^ m * poissonConvPow (h - convOne) m n := by
  unfold convInv; rfl

/-- Shift derivation $(D^{\mathbf m} g)(\mathbf n) = g(\mathbf m + \mathbf n)$. -/
noncomputable def shiftDeriv {X α : Type*} (m : X →₀ ℕ) (g : (X →₀ ℕ) → α) (n : X →₀ ℕ) : α :=
  g (m + n)

@[simp]
lemma shiftDeriv_apply {X α : Type*} (m : X →₀ ℕ) (g : (X →₀ ℕ) → α) (n : X →₀ ℕ) :
    shiftDeriv m g n = g (m + n) := by
  unfold shiftDeriv; rfl

@[simp]
lemma shiftDeriv_zero {X α : Type*} (g : (X →₀ ℕ) → α) : shiftDeriv 0 g = g := by
  ext n; simp

lemma shiftDeriv_add {X α : Type*} (m₁ m₂ : X →₀ ℕ) (g : (X →₀ ℕ) → α) :
    shiftDeriv (m₁ + m₂) g = shiftDeriv m₁ (shiftDeriv m₂ g) := by
  ext n; simp [add_assoc, add_left_comm]

/-- Non-negative extended-real Poisson series evaluation
$\pi^z[g] = \sum_{\mathbf n \in \mathbf N} \frac{z^{\mathbf n}}{\mathbf n!} g(\mathbf n)$ in
$\overline{\mathbb R}_+$. -/
noncomputable def poissonEvalENNReal {X : Type*} (z : X → ℝ≥0∞)
    (g : (X →₀ ℕ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n : X →₀ ℕ, configPow z n / (configFactorial n : ℝ≥0∞) * g n

lemma poissonEvalENNReal_def {X : Type*} (z : X → ℝ≥0∞) (g : (X →₀ ℕ) → ℝ≥0∞) :
    poissonEvalENNReal z g =
      ∑' n : X →₀ ℕ, configPow z n / (configFactorial n : ℝ≥0∞) * g n := by
  unfold poissonEvalENNReal; rfl

/-- Complex Poisson series evaluation
$\pi^z[g] = \sum_{\mathbf n \in \mathbf N} \frac{z^{\mathbf n}}{\mathbf n!} g(\mathbf n)$. -/
noncomputable def poissonEval {X : Type*} (z : X → ℂ) (g : (X →₀ ℕ) → ℂ) : ℂ :=
  ∑' n : X →₀ ℕ, configPow z n / (configFactorial n : ℂ) * g n

lemma poissonEval_def {X : Type*} (z : X → ℂ) (g : (X →₀ ℕ) → ℂ) :
    poissonEval z g = ∑' n : X →₀ ℕ, configPow z n / (configFactorial n : ℂ) * g n := by
  unfold poissonEval; rfl

/-- Shifted Poisson operator $\Pi^z[g](\mathbf m) = \pi^z[D^{\mathbf m} g]$ over
$\overline{\mathbb R}_+$. -/
noncomputable def poissonShiftENNReal {X : Type*} (z : X → ℝ≥0∞)
    (g : (X →₀ ℕ) → ℝ≥0∞) (m : X →₀ ℕ) : ℝ≥0∞ :=
  poissonEvalENNReal z (shiftDeriv m g)

@[simp]
lemma poissonShiftENNReal_apply {X : Type*} (z : X → ℝ≥0∞) (g : (X →₀ ℕ) → ℝ≥0∞)
    (m : X →₀ ℕ) :
    poissonShiftENNReal z g m = poissonEvalENNReal z (shiftDeriv m g) := by
  unfold poissonShiftENNReal; rfl

/-- Shifted Poisson operator $\Pi^z[g](\mathbf m) = \pi^z[D^{\mathbf m} g]$ over $\mathbb C$. -/
noncomputable def poissonShift {X : Type*} (z : X → ℂ) (g : (X →₀ ℕ) → ℂ)
    (m : X →₀ ℕ) : ℂ :=
  poissonEval z (shiftDeriv m g)

@[simp]
lemma poissonShift_apply {X : Type*} (z : X → ℂ) (g : (X →₀ ℕ) → ℂ) (m : X →₀ ℕ) :
    poissonShift z g m = poissonEval z (shiftDeriv m g) := by
  unfold poissonShift; rfl

/-- Activity restricted to a reference volume $z \mathbf 1_\Lambda$. -/
noncomputable def restrictActivity {X α : Type*} [Zero α] (Λ : Set X) (z : X → α) (x : X) : α :=
  @ite _ (x ∈ Λ) (Classical.propDecidable _) (z x) 0

lemma restrictActivity_apply {X α : Type*} [Zero α] (Λ : Set X) (z : X → α) (x : X) :
    restrictActivity Λ z x = @ite _ (x ∈ Λ) (Classical.propDecidable _) (z x) 0 := by
  unfold restrictActivity; rfl

@[simp]
lemma restrictActivity_of_mem {X α : Type*} [Zero α] {Λ : Set X} (z : X → α) {x : X}
    (hx : x ∈ Λ) : restrictActivity Λ z x = z x := by
  simp [restrictActivity, hx]

@[simp]
lemma restrictActivity_of_notMem {X α : Type*} [Zero α] {Λ : Set X} (z : X → α) {x : X}
    (hx : x ∉ Λ) : restrictActivity Λ z x = 0 := by
  simp [restrictActivity, hx]

@[simp]
lemma restrictActivity_univ {X α : Type*} [Zero α] (z : X → α) :
    restrictActivity Set.univ z = z := by
  ext x; simp

@[simp]
lemma restrictActivity_empty {X α : Type*} [Zero α] (z : X → α) :
    restrictActivity ∅ z = 0 := by
  ext x; simp

/-! ### 3. Hypergraphs, Cluster Hypergraphs, and Conditional Spanning Hypergraphs -/

/-- Primal simple graph of a finite edge family $\mathfrak h$, joining distinct vertices $u \ne v$
that lie in a common hyperedge $e \in \mathfrak h$. -/
def primalSimpleGraph {V : Type*} (h : Finset (Finset V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e ∈ h, u ∈ e ∧ v ∈ e
  symm := ⟨fun _ _ ⟨hne, e, he, hu, hv⟩ ↦ ⟨hne.symm, e, he, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp]
lemma primalSimpleGraph_adj {V : Type*} {h : Finset (Finset V)} {u v : V} :
    (primalSimpleGraph h).Adj u v ↔ u ≠ v ∧ ∃ e ∈ h, u ∈ e ∧ v ∈ e := by
  unfold primalSimpleGraph; exact Iff.rfl

/-- Set $\mathfrak H_V$ of hypergraphs (families of non-empty subsets) on a finite vertex type
$V$. -/
def hypergraphs (V : Type*) [Fintype V] : Finset (Finset (Finset V)) :=
  ((Finset.univ : Finset V).powerset.filter Finset.Nonempty).powerset

@[simp]
lemma mem_hypergraphs {V : Type*} [Fintype V] {h : Finset (Finset V)} :
    h ∈ hypergraphs V ↔ ∀ e ∈ h, e.Nonempty := by
  simp [hypergraphs, Finset.subset_iff]

/-- Set $\mathfrak C_V \subseteq \mathfrak H_V$ of cluster hypergraphs on $V$ (connected when
$V \ne \varnothing$, and empty when $V = \varnothing$). -/
noncomputable def clusterHypergraphs (V : Type*) [Fintype V] : Finset (Finset (Finset V)) :=
  @Finset.filter _ (fun h ↦ (primalSimpleGraph h).Connected) (Classical.decPred _) (hypergraphs V)

@[simp]
lemma mem_clusterHypergraphs {V : Type*} [Fintype V] {h : Finset (Finset V)} :
    h ∈ clusterHypergraphs V ↔ (∀ e ∈ h, e.Nonempty) ∧ (primalSimpleGraph h).Connected := by
  simp [clusterHypergraphs]

/-- Set $\mathfrak G_V \subseteq \mathfrak H_V$ of standard (2-uniform) graphs on $V$. -/
def standardGraphs (V : Type*) [Fintype V] : Finset (Finset (Finset V)) :=
  ((Finset.univ : Finset V).powerset.filter fun e ↦ e.card = 2).powerset

@[simp]
lemma mem_standardGraphs {V : Type*} [Fintype V] {g : Finset (Finset V)} :
    g ∈ standardGraphs V ↔ ∀ e ∈ g, e.card = 2 := by
  simp [standardGraphs, Finset.subset_iff]

/-- Set $\mathfrak{CG}_V = \mathfrak G_V \cap \mathfrak C_V$ of connected standard graphs on $V$. -/
noncomputable def connectedGraphs (V : Type*) [Fintype V] : Finset (Finset (Finset V)) :=
  @Finset.filter _ (fun g ↦ (primalSimpleGraph g).Connected) (Classical.decPred _)
    (standardGraphs V)

@[simp]
lemma mem_connectedGraphs {V : Type*} [Fintype V] {g : Finset (Finset V)} :
    g ∈ connectedGraphs V ↔ (∀ e ∈ g, e.card = 2) ∧ (primalSimpleGraph g).Connected := by
  simp [connectedGraphs]

/-- Vertex span $\mathrm{span}(\mathfrak h) = \bigcup_{e \in \mathfrak h} e$ of a hypergraph. -/
noncomputable def hypergraphSpan {V : Type*} (h : Finset (Finset V)) : Finset V :=
  @Finset.biUnion _ _ (Classical.decEq V) h id

@[simp]
lemma mem_hypergraphSpan {V : Type*} {h : Finset (Finset V)} {v : V} :
    v ∈ hypergraphSpan h ↔ ∃ e ∈ h, v ∈ e := by
  classical
  simp [hypergraphSpan]

/-- Conditional hypergraphs $\mathfrak H_{U \mid V} = \{\mathfrak h \subseteq \{e \subseteq
U \sqcup V \mid e \cap U \ne \varnothing\}\}$ on finite vertex types $U$ and $V$. -/
noncomputable def condHypergraphs (U V : Type*) [Fintype U] [Fintype V] :
    Finset (Finset (Finset (U ⊕ V))) :=
  (@Finset.filter _ (fun e : Finset (U ⊕ V) ↦ ∃ u : U, Sum.inl u ∈ e) (Classical.decPred _)
    (Finset.univ : Finset (U ⊕ V)).powerset).powerset

@[simp]
lemma mem_condHypergraphs {U V : Type*} [Fintype U] [Fintype V]
    {h : Finset (Finset (U ⊕ V))} :
    h ∈ condHypergraphs U V ↔ ∀ e ∈ h, ∃ u : U, Sum.inl u ∈ e := by
  simp [condHypergraphs, Finset.subset_iff]

/-- Conditional spanning hypergraphs $\mathfrak S_{U \mid V} = \{\mathfrak h \in
\mathfrak H_{U \mid V} \mid U \subseteq \mathrm{span}(\mathfrak h)\}$. -/
noncomputable def condSpanningHypergraphs (U V : Type*) [Fintype U] [Fintype V] :
    Finset (Finset (Finset (U ⊕ V))) :=
  @Finset.filter _ (fun h ↦ ∀ u : U, Sum.inl u ∈ hypergraphSpan h) (Classical.decPred _)
    (condHypergraphs U V)

@[simp]
lemma mem_condSpanningHypergraphs {U V : Type*} [Fintype U] [Fintype V]
    {h : Finset (Finset (U ⊕ V))} :
    h ∈ condSpanningHypergraphs U V ↔
      (∀ e ∈ h, ∃ u : U, Sum.inl u ∈ e) ∧ ∀ u : U, ∃ e ∈ h, Sum.inl u ∈ e := by
  simp [condSpanningHypergraphs]

end Papers.arxiv_2606_29404
