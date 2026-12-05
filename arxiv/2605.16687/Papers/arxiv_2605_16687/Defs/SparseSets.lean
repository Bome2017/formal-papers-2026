module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Pan, Huilin Xie, Xianchao Xiu, Jiyuan
   Tao, "New Bounds for Exact Penalized Cardinality-Constrained Optimization with
   Pseudonormality Conditions", arXiv:2605.16687, https://arxiv.org/abs/2605.16687. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BestApproximation
public import PaperLib.Optimization.SparseSphere.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Sparsity Sets, Coordinate Restrictions, and Metric Projections

Canonical definitions on `EuclideanSpace ℝ (Fin n)`, `EuclideanSpace.l0Norm`, and
`NormedSpace.metricProjSet` for Section 2.1 of `arXiv:2605.16687`: support sets $\Gamma(x)$,
coordinate restrictions $x_J$, coordinate gradients $\nabla_J f(x)$, sparsity set
$S(n, s) = \{x \mid \|x\|_0 \le s\}$, support subspaces $S_J$, super-support families
$\mathcal{J}(x)$ (both $|J| \le s$ and maximal $|J| = s$), and metric projection $\Pi_S(z)$ onto
$S(n, s)$.

## Main declarations

- `supportSet`, `restrictSupport`, `gradSupport`: support set $\Gamma(x)$, coordinate restriction
  $x_J$, and coordinate gradient $\nabla_J f(x)$.
- `sparseSet`, `sparseIndexFamily`, `subspaceOfSupport`, `superSupportFamily`,
  `maximalSuperSupportFamily`: sparsity set $S(n, s)$ and super-support index families.
- `exists_superset_finset_card_eq`: existence of a cardinality-$s$ superset whenever
  $|J| \le s \le n$.
- `IsSparseProj`, `exists_isSparseProj`, `IsSparseProj.apply_eq_of_mem_supportSet`,
  `IsSparseProj.abs_le_of_mem_of_notMem`, `IsSparseProj.inner_sub_self_eq_zero`,
  `IsSparseProj.inner_sub_right_eq_neg_norm_sq`: sparse metric projection existence, top-$s$
  magnitude characterization (`main.tex:534`), and orthogonality identities (`\eqref{projS1}`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.16687`), Section 2.1
(`main.tex:530-535`) and Section 4.1 (`\eqref{projS1}`, `main.tex:834-842`).
-/

public section

open Filter Set Finset
open scoped Topology BigOperators Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2605_16687

/-! ### 1. Supports, Coordinate Restrictions, and Sparsity Sets -/

section SparseSets

/-- Support set $\Gamma(x) = \{i \in \mathrm{Fin}\,n \mid x_i \ne 0\}$ of a vector in
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def supportSet {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) :=
  by classical exact Finset.univ.filter fun i ↦ x i ≠ 0

theorem supportSet_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    [DecidablePred fun i : Fin n ↦ x i ≠ 0] :
    supportSet x = Finset.univ.filter fun i ↦ x i ≠ 0 := by
  unfold supportSet; congr

@[simp, grind =] theorem mem_supportSet_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ supportSet x ↔ x i ≠ 0 := by
  classical simp [supportSet]

@[simp] theorem card_supportSet_eq_l0Norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (supportSet x).card = EuclideanSpace.l0Norm x := by
  classical rw [supportSet_def, EuclideanSpace.l0Norm_def]

@[simp] theorem supportSet_zero (n : ℕ) : supportSet (0 : EuclideanSpace ℝ (Fin n)) = ∅ := by
  ext i; simp

/-- Coordinate restriction $x_J$ retaining entries in $J \subseteq \mathrm{Fin}\,n$ and zeroing
entries outside $J$. -/
def restrictSupport {n : ℕ} (J : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ if i ∈ J then x i else 0

theorem restrictSupport_def {n : ℕ} (J : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    restrictSupport J x = WithLp.toLp 2 fun i ↦ if i ∈ J then x i else 0 := by
  unfold restrictSupport; rfl

@[simp, grind =] theorem restrictSupport_apply {n : ℕ} (J : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    restrictSupport J x i = if i ∈ J then x i else 0 := by
  unfold restrictSupport; rfl

@[simp] theorem restrictSupport_zero {n : ℕ} (J : Finset (Fin n)) :
    restrictSupport J (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext i; simp [restrictSupport_def]

@[simp] theorem restrictSupport_add {n : ℕ} (J : Finset (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    restrictSupport J (x + y) = restrictSupport J x + restrictSupport J y := by
  ext i; simp only [PiLp.add_apply, restrictSupport_apply]; split_ifs <;> simp

@[simp] theorem restrictSupport_smul {n : ℕ} (J : Finset (Fin n)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    restrictSupport J (c • x) = c • restrictSupport J x := by
  ext i; simp only [PiLp.smul_apply, restrictSupport_apply, smul_eq_mul]; split_ifs <;> simp

@[simp] theorem restrictSupport_idem {n : ℕ} (J : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    restrictSupport J (restrictSupport J x) = restrictSupport J x := by
  ext i; simp only [restrictSupport_apply]; split_ifs <;> rfl

@[simp] theorem restrictSupport_univ {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    restrictSupport Finset.univ x = x := by
  ext i; simp [restrictSupport_def]

theorem supportSet_restrictSupport_subset {n : ℕ} (J : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    supportSet (restrictSupport J x) ⊆ J := by
  intro i hi
  rw [mem_supportSet_iff, restrictSupport_apply] at hi
  by_contra hnot
  simp [hnot] at hi

theorem restrictSupport_eq_self_of_supportSet_subset {n : ℕ} {J : Finset (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hJ : supportSet x ⊆ J) :
    restrictSupport J x = x := by
  ext i
  rw [restrictSupport_apply]
  split_ifs with hi
  · rfl
  · by_contra hne
    exact hi (hJ (mem_supportSet_iff.mpr (Ne.symm hne)))

theorem inner_restrictSupport_left {n : ℕ} (J : Finset (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪restrictSupport J x, y⟫_ℝ = ⟪restrictSupport J x, restrictSupport J y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, restrictSupport_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

theorem inner_restrictSupport_right {n : ℕ} (J : Finset (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, restrictSupport J y⟫_ℝ = ⟪restrictSupport J x, restrictSupport J y⟫_ℝ := by
  rw [real_inner_comm, inner_restrictSupport_left, real_inner_comm]

theorem inner_restrictSupport_compl_eq_zero {n : ℕ} (J : Finset (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪restrictSupport J x, restrictSupport Jᶜ y⟫_ℝ = 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, restrictSupport_apply,
    Finset.mem_compl]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  split_ifs <;> ring

/-- Coordinate gradient $\nabla_J f(x) = (\nabla f(x))_J$. -/
noncomputable def gradSupport {n : ℕ} (J : Finset (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  restrictSupport J (∇ f x)

theorem gradSupport_def {n : ℕ} (J : Finset (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradSupport J f x = restrictSupport J (∇ f x) := by
  unfold gradSupport; rfl

@[simp, grind =] theorem gradSupport_apply {n : ℕ} (J : Finset (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gradSupport J f x i = if i ∈ J then (∇ f x) i else 0 := by
  unfold gradSupport; rw [restrictSupport_apply]

/-- Sparsity set $S = \{x \in \mathbb{R}^n \mid \|x\|_0 \le s\}$. -/
def sparseSet (n s : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | EuclideanSpace.l0Norm x ≤ s}

theorem sparseSet_def (n s : ℕ) :
    sparseSet n s = {x | EuclideanSpace.l0Norm x ≤ s} := by
  unfold sparseSet; rfl

@[simp, grind =] theorem mem_sparseSet_iff {n s : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ sparseSet n s ↔ EuclideanSpace.l0Norm x ≤ s := by
  unfold sparseSet; rfl

theorem zero_mem_sparseSet (n s : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ sparseSet n s := by
  simp [sparseSet_def]

/-- Family $\mathcal{J}_s = \{J \subseteq \mathrm{Fin}\,n \mid |J| \le s\}$ of index subsets
of size at most $s$. -/
def sparseIndexFamily (n s : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun J ↦ J.card ≤ s

theorem sparseIndexFamily_def (n s : ℕ) :
    sparseIndexFamily n s = Finset.univ.filter fun J ↦ J.card ≤ s := by
  unfold sparseIndexFamily; rfl

@[simp, grind =] theorem mem_sparseIndexFamily_iff {n s : ℕ} {J : Finset (Fin n)} :
    J ∈ sparseIndexFamily n s ↔ J.card ≤ s := by
  simp [sparseIndexFamily_def]

/-- Support subspace $S_J = \{x \in \mathbb{R}^n \mid \Gamma(x) \subseteq J\}$. -/
def subspaceOfSupport {n : ℕ} (J : Finset (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | supportSet x ⊆ J}

theorem subspaceOfSupport_def {n : ℕ} (J : Finset (Fin n)) :
    subspaceOfSupport J = {x | supportSet x ⊆ J} := by
  unfold subspaceOfSupport; rfl

@[simp, grind =] theorem mem_subspaceOfSupport_iff {n : ℕ} {J : Finset (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ subspaceOfSupport J ↔ supportSet x ⊆ J := by
  unfold subspaceOfSupport; rfl

theorem restrictSupport_mem_subspaceOfSupport {n : ℕ} (J : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    restrictSupport J x ∈ subspaceOfSupport J :=
  supportSet_restrictSupport_subset J x

theorem isClosed_subspaceOfSupport {n : ℕ} (J : Finset (Fin n)) :
    IsClosed (subspaceOfSupport J) := by
  have heq : subspaceOfSupport J = ⋂ i ∈ Jᶜ, {x : EuclideanSpace ℝ (Fin n) | x i = 0} := by
    ext x
    simp only [mem_subspaceOfSupport_iff, Finset.subset_iff, mem_supportSet_iff, Set.mem_iInter,
      Finset.mem_compl, Set.mem_ofPred_eq]
    refine ⟨fun h i hi ↦ ?_, fun h i hxi ↦ ?_⟩
    · by_contra hxi; exact hi (h hxi)
    · by_contra hi; exact hxi (h i hi)
  rw [heq]
  exact isClosed_biInter fun i _ ↦
    isClosed_eq ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)) continuous_const

theorem sparseSet_eq_iUnion_subspaceOfSupport (n s : ℕ) :
    sparseSet n s = ⋃ J ∈ sparseIndexFamily n s, subspaceOfSupport J := by
  ext x
  simp only [mem_sparseSet_iff, Set.mem_iUnion, mem_sparseIndexFamily_iff,
    mem_subspaceOfSupport_iff, exists_prop]
  refine ⟨fun h ↦ ⟨supportSet x, by simpa using h, Finset.Subset.rfl⟩, ?_⟩
  rintro ⟨J, hJ, hxJ⟩
  rw [← card_supportSet_eq_l0Norm]
  exact (Finset.card_le_card hxJ).trans hJ

theorem isClosed_sparseSet (n s : ℕ) : IsClosed (sparseSet n s) := by
  rw [sparseSet_eq_iUnion_subspaceOfSupport]
  exact isClosed_biUnion_finset fun J _ ↦ isClosed_subspaceOfSupport J

/-- Every index set $J \subseteq \mathrm{Fin}\,n$ with $|J| \le s \le n$ extends to a subset
$J' \supseteq J$ with $|J'| = s$. -/
theorem exists_superset_finset_card_eq {n s : ℕ} (hs : s ≤ n)
    {J : Finset (Fin n)} (hJ : J.card ≤ s) :
    ∃ J' : Finset (Fin n), J ⊆ J' ∧ J'.card = s := by
  have hcompl_card : s - J.card ≤ Jᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨K, hKJc, hKcard⟩ := Finset.exists_subset_card_eq hcompl_card
  have hdisj : Disjoint J K := Finset.disjoint_left.mpr fun i hiJ hiK ↦
    Finset.mem_compl.mp (hKJc hiK) hiJ
  refine ⟨J ∪ K, Finset.subset_union_left, ?_⟩
  rw [Finset.card_union_of_disjoint hdisj, hKcard]
  omega

/-- Super-support family of index sets $J \subseteq \mathrm{Fin}\,n$ containing $\Gamma(x^*)$
with $|J| \le s$. -/
noncomputable def superSupportFamily {n : ℕ} (s : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Finset (Finset (Fin n)) :=
  by classical exact (sparseIndexFamily n s).filter fun J ↦ supportSet x ⊆ J

theorem superSupportFamily_def {n : ℕ} (s : ℕ) (x : EuclideanSpace ℝ (Fin n))
    [DecidablePred fun J : Finset (Fin n) ↦ supportSet x ⊆ J] :
    superSupportFamily s x = (sparseIndexFamily n s).filter fun J ↦ supportSet x ⊆ J := by
  unfold superSupportFamily; congr

@[simp, grind =] theorem mem_superSupportFamily_iff {n : ℕ} {s : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} {J : Finset (Fin n)} :
    J ∈ superSupportFamily s x ↔ supportSet x ⊆ J ∧ J.card ≤ s := by
  classical simp [superSupportFamily_def, and_comm]

theorem superSupportFamily_nonempty {n s : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ sparseSet n s) :
    (superSupportFamily s x).Nonempty :=
  ⟨supportSet x, mem_superSupportFamily_iff.mpr ⟨Finset.Subset.rfl, by simpa using hx⟩⟩

/-- Maximal super-support family $\mathcal{J}_{\max}(x) = \{J \subseteq \mathrm{Fin}\,n \mid
\Gamma(x) \subseteq J,\, |J| = s\}$ (`main.tex:566`, `669`). -/
noncomputable def maximalSuperSupportFamily {n : ℕ} (s : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Finset (Finset (Fin n)) :=
  by classical exact Finset.univ.filter fun J ↦ supportSet x ⊆ J ∧ J.card = s

theorem maximalSuperSupportFamily_def {n : ℕ} (s : ℕ) (x : EuclideanSpace ℝ (Fin n))
    [DecidablePred fun J : Finset (Fin n) ↦ supportSet x ⊆ J ∧ J.card = s] :
    maximalSuperSupportFamily s x =
      Finset.univ.filter fun J ↦ supportSet x ⊆ J ∧ J.card = s := by
  unfold maximalSuperSupportFamily; congr

@[simp, grind =] theorem mem_maximalSuperSupportFamily_iff {n : ℕ} {s : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} {J : Finset (Fin n)} :
    J ∈ maximalSuperSupportFamily s x ↔ supportSet x ⊆ J ∧ J.card = s := by
  classical simp [maximalSuperSupportFamily_def]

theorem maximalSuperSupportFamily_subset_superSupportFamily {n : ℕ} (s : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    maximalSuperSupportFamily s x ⊆ superSupportFamily s x := by
  intro J hJ
  rw [mem_maximalSuperSupportFamily_iff] at hJ
  exact mem_superSupportFamily_iff.mpr ⟨hJ.1, hJ.2.le⟩

theorem maximalSuperSupportFamily_nonempty {n s : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hs : s ≤ n) (hx : x ∈ sparseSet n s) :
    (maximalSuperSupportFamily s x).Nonempty := by
  have hxcard : (supportSet x).card ≤ s := by
    rw [card_supportSet_eq_l0Norm]; exact mem_sparseSet_iff.mp hx
  obtain ⟨J, hxJ, hJcard⟩ := exists_superset_finset_card_eq hs hxcard
  exact ⟨J, mem_maximalSuperSupportFamily_iff.mpr ⟨hxJ, hJcard⟩⟩

end SparseSets

/-! ### 2. Sparse Metric Projection $\Pi_S(z)$ -/

section SparseProjection

/-- Metric projection relation $y \in \Pi_S(z)$ onto $S(n, s)$, defined via
`NormedSpace.metricProjSet`. -/
def IsSparseProj {n : ℕ} (s : ℕ) (z y : EuclideanSpace ℝ (Fin n)) : Prop :=
  y ∈ NormedSpace.metricProjSet (sparseSet n s) z

theorem isSparseProj_def {n : ℕ} (s : ℕ) (z y : EuclideanSpace ℝ (Fin n)) :
    IsSparseProj s z y = (y ∈ NormedSpace.metricProjSet (sparseSet n s) z) := by
  unfold IsSparseProj; rfl

theorem isSparseProj_iff_mem_metricProjSet {n : ℕ} {s : ℕ} {z y : EuclideanSpace ℝ (Fin n)} :
    IsSparseProj s z y ↔ y ∈ NormedSpace.metricProjSet (sparseSet n s) z := by
  unfold IsSparseProj; rfl

@[simp, grind =] theorem isSparseProj_iff {n : ℕ} {s : ℕ} {z y : EuclideanSpace ℝ (Fin n)} :
    IsSparseProj s z y ↔ y ∈ sparseSet n s ∧ ∀ w ∈ sparseSet n s, ‖y - z‖ ≤ ‖w - z‖ := by
  rw [isSparseProj_iff_mem_metricProjSet,
    NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, zero_mem_sparseSet n s⟩]
  simp_rw [norm_sub_rev z]

/-- Every vector $z \in \mathbb{R}^n$ admits a metric projection onto the closed sparsity set
$S(n, s)$, deduced from `IsClosed.isProximinal`. -/
theorem exists_isSparseProj {n : ℕ} (s : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    ∃ y : EuclideanSpace ℝ (Fin n), IsSparseProj s z y :=
  (NormedSpace.isProximinal_def _).mp
    ((isClosed_sparseSet n s).isProximinal ⟨0, zero_mem_sparseSet n s⟩) z

theorem IsSparseProj.sub_mem_compl_supportSet {n s : ℕ} {z y : EuclideanSpace ℝ (Fin n)}
    (hy : IsSparseProj s z y) :
    y - z ∈ subspaceOfSupport (supportSet y)ᶜ := by
  rw [isSparseProj_iff] at hy
  rw [mem_subspaceOfSupport_iff]
  intro i hi
  rw [mem_supportSet_iff, PiLp.sub_apply, sub_ne_zero] at hi
  rw [Finset.mem_compl, mem_supportSet_iff]
  intro hyi
  have hw_mem : restrictSupport (supportSet y) z ∈ sparseSet n s := by
    rw [mem_sparseSet_iff, ← card_supportSet_eq_l0Norm]
    exact (Finset.card_le_card (supportSet_restrictSupport_subset _ _)).trans
      (by simpa using hy.1)
  have hle := hy.2 (restrictSupport (supportSet y) z) hw_mem
  have hsq : ‖y - z‖ ^ 2 ≤ ‖restrictSupport (supportSet y) z - z‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
  have hdiff : ∑ j : Fin n, (‖(y - z) j‖ ^ 2 -
      ‖(restrictSupport (supportSet y) z - z) j‖ ^ 2) ≤ 0 := by
    rw [Finset.sum_sub_distrib]; linarith
  have hterm_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ ‖(y - z) j‖ ^ 2 - ‖(restrictSupport (supportSet y) z - z) j‖ ^ 2 := by
    intro j _
    simp only [PiLp.sub_apply, restrictSupport_apply, Real.norm_eq_abs, sq_abs]
    split_ifs with hj
    · rw [sub_self, zero_pow two_ne_zero, sub_zero]; positivity
    · have hyj : y j = 0 := by
        by_contra hne; exact hj (mem_supportSet_iff.mpr hne)
      simp [hyj]
  have hi_zero := Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg |>.mp
    (le_antisymm hdiff (Finset.sum_nonneg hterm_nonneg)) i (Finset.mem_univ i)
  simp only [PiLp.sub_apply, restrictSupport_apply, mem_supportSet_iff, Real.norm_eq_abs,
    sq_abs, hyi, ↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] at hi_zero
  exact hi (sub_eq_zero.mp (sq_eq_zero_iff.mp hi_zero))

theorem IsSparseProj.apply_eq_of_mem_supportSet {n s : ℕ} {z y : EuclideanSpace ℝ (Fin n)}
    (hy : IsSparseProj s z y) {i : Fin n} (hi : i ∈ supportSet y) :
    y i = z i := by
  by_contra hne
  have hmem := hy.sub_mem_compl_supportSet (mem_supportSet_iff.mpr (sub_ne_zero.mpr hne))
  exact Finset.mem_compl.mp hmem hi

theorem eq_zero_of_notMem_supportSet {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hi : i ∉ supportSet y) :
    y i = 0 := by
  by_contra hne; exact hi (mem_supportSet_iff.mpr hne)

theorem IsSparseProj.eq_restrictSupport {n s : ℕ} {z y : EuclideanSpace ℝ (Fin n)}
    (hy : IsSparseProj s z y) :
    y = restrictSupport (supportSet y) z := by
  ext i
  rw [restrictSupport_apply]
  split_ifs with hi
  · exact hy.apply_eq_of_mem_supportSet hi
  · exact eq_zero_of_notMem_supportSet hi

/-- Tail-energy comparison for `IsSparseProj s z y`: the sum of squared entries outside
`supportSet y` is bounded above by that outside any index set `J'` of cardinality at most `s`. -/
theorem IsSparseProj.sum_compl_sq_le {n s : ℕ} {z y : EuclideanSpace ℝ (Fin n)}
    (hy : IsSparseProj s z y) {J' : Finset (Fin n)} (hJ' : J'.card ≤ s) :
    ∑ i : Fin n, (if i ∈ supportSet y then (0 : ℝ) else z i ^ 2) ≤
      ∑ i : Fin n, (if i ∈ J' then (0 : ℝ) else z i ^ 2) := by
  have hw : restrictSupport J' z ∈ sparseSet n s := by
    rw [mem_sparseSet_iff, ← card_supportSet_eq_l0Norm]
    exact (Finset.card_le_card (supportSet_restrictSupport_subset _ _)).trans hJ'
  have hnorm := pow_le_pow_left₀ (norm_nonneg _) ((isSparseProj_iff.mp hy).2 _ hw) 2
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hnorm
  have hL : ∑ i : Fin n, ‖(y - z) i‖ ^ 2 =
      ∑ i : Fin n, (if i ∈ supportSet y then (0 : ℝ) else z i ^ 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    split_ifs with hi
    · rw [hy.apply_eq_of_mem_supportSet hi, sub_self, zero_pow two_ne_zero]
    · rw [eq_zero_of_notMem_supportSet hi, zero_sub, neg_sq]
  have hR : ∑ i : Fin n, ‖(restrictSupport J' z - z) i‖ ^ 2 =
      ∑ i : Fin n, (if i ∈ J' then (0 : ℝ) else z i ^ 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.sub_apply, restrictSupport_apply, Real.norm_eq_abs, sq_abs]
    split_ifs <;> simp
  linarith

/-- If $|\Gamma(y)| < s$ for $y \in \Pi_S(z)$, then $z$ already vanishes outside $\Gamma(y)$. -/
theorem IsSparseProj.apply_eq_zero_of_notMem_of_card_lt {n s : ℕ}
    {z y : EuclideanSpace ℝ (Fin n)} (hy : IsSparseProj s z y)
    (hlt : (supportSet y).card < s) {j : Fin n} (hj : j ∉ supportSet y) :
    z j = 0 := by
  have hJ' : (insert j (supportSet y)).card ≤ s :=
    (Finset.card_insert_le j (supportSet y)).trans (by omega)
  have hsum := hy.sum_compl_sq_le hJ'
  have hsplit : ∑ i : Fin n, (if i ∈ supportSet y then (0 : ℝ) else z i ^ 2) =
      z j ^ 2 + ∑ i : Fin n, (if i ∈ insert j (supportSet y) then (0 : ℝ) else z i ^ 2) := by
    have hid : z j ^ 2 = ∑ i : Fin n, (if i = j then z i ^ 2 else 0) := by
      simp [Finset.sum_ite_eq']
    rw [hid, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = j <;> simp [hi, hj]
  have hzsq : z j ^ 2 ≤ 0 := by linarith
  exact sq_eq_zero_iff.mp (le_antisymm hzsq (sq_nonneg _))

/-- Top-$s$ magnitude characterization (`main.tex:534`): for $y \in \Pi_S(z)$, every coordinate in
$\Gamma(y)$ has magnitude at least every coordinate of $z$ outside $\Gamma(y)$. -/
theorem IsSparseProj.abs_le_of_mem_of_notMem {n s : ℕ} {z y : EuclideanSpace ℝ (Fin n)}
    (hy : IsSparseProj s z y) {i j : Fin n} (hi : i ∈ supportSet y) (hj : j ∉ supportSet y) :
    |z j| ≤ |z i| := by
  have hcard : (supportSet y).card ≤ s := by
    simpa [card_supportSet_eq_l0Norm] using (isSparseProj_iff.mp hy).1
  rcases lt_or_eq_of_le hcard with hlt | _
  · rw [hy.apply_eq_zero_of_notMem_of_card_lt hlt hj, abs_zero]
    exact abs_nonneg _
  · have hne : j ≠ i := fun heq ↦ hj (heq ▸ hi)
    let J' : Finset (Fin n) := insert j ((supportSet y).erase i)
    have hJ' : J'.card ≤ s := by
      have her := Finset.card_erase_of_mem hi
      have hpos : 0 < (supportSet y).card := Finset.card_pos.mpr ⟨i, hi⟩
      exact (Finset.card_insert_le j _).trans (by omega)
    have hsum := hy.sum_compl_sq_le hJ'
    have hbal : (∑ k : Fin n, (if k ∈ supportSet y then (0 : ℝ) else z k ^ 2)) + z i ^ 2 =
        (∑ k : Fin n, (if k ∈ J' then (0 : ℝ) else z k ^ 2)) + z j ^ 2 := by
      have hidi : z i ^ 2 = ∑ k : Fin n, (if k = i then z k ^ 2 else 0) := by
        simp [Finset.sum_ite_eq']
      have hidj : z j ^ 2 = ∑ k : Fin n, (if k = j then z k ^ 2 else 0) := by
        simp [Finset.sum_ite_eq']
      rw [hidi, hidj, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hki : k = i <;> by_cases hkj : k = j <;>
        simp [J', hki, hkj, hi, hj, hne, hne.symm]
    have hsq : z j ^ 2 ≤ z i ^ 2 := by linarith
    exact sq_le_sq.mp hsq

/-- Orthogonal projection identity `\eqref{projS1}`: if $y \in \Pi_S(z)$, then
$\langle y - z, y \rangle = 0$ and $\langle y - z, z \rangle = -\|y - z\|^2$. -/
theorem IsSparseProj.inner_sub_self_eq_zero {n s : ℕ} {z y : EuclideanSpace ℝ (Fin n)}
    (hy : IsSparseProj s z y) :
    ⟪y - z, y⟫_ℝ = 0 := by
  have hy_sub : y - z ∈ subspaceOfSupport (supportSet y)ᶜ := hy.sub_mem_compl_supportSet
  have hy_mem : y ∈ subspaceOfSupport (supportSet y) := Finset.Subset.rfl
  calc ⟪y - z, y⟫_ℝ
      = ⟪restrictSupport (supportSet y)ᶜ (y - z), restrictSupport (supportSet y) y⟫_ℝ := by
        rw [restrictSupport_eq_self_of_supportSet_subset hy_sub,
          restrictSupport_eq_self_of_supportSet_subset hy_mem]
    _ = ⟪restrictSupport (supportSet y) y, restrictSupport (supportSet y)ᶜ (y - z)⟫_ℝ :=
        real_inner_comm _ _
    _ = 0 := inner_restrictSupport_compl_eq_zero (supportSet y) y (y - z)

theorem IsSparseProj.inner_sub_right_eq_neg_norm_sq {n s : ℕ}
    {z y : EuclideanSpace ℝ (Fin n)} (hy : IsSparseProj s z y) :
    ⟪y - z, z⟫_ℝ = -‖y - z‖ ^ 2 := by
  have h1 : ⟪y - z, y⟫_ℝ = 0 := hy.inner_sub_self_eq_zero
  have h2 : ⟪y - z, y - z⟫_ℝ = ‖y - z‖ ^ 2 := real_inner_self_eq_norm_sq (y - z)
  have h3 : ⟪y - z, z⟫_ℝ = ⟪y - z, y⟫_ℝ - ⟪y - z, y - z⟫_ℝ := by
    rw [← inner_sub_right, sub_sub_self]
  linarith

end SparseProjection

end Papers.arxiv_2605_16687
