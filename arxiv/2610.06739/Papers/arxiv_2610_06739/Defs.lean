module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Gharahi, Diego Ponterio, "Symmetric
   Grassmann Formulas: Monotone Dimension-Defect Hierarchies", arXiv:2610.06739,
   https://arxiv.org/abs/2610.06739v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Core Definitions for Symmetric Grassmann Formulas

This module defines the core subspace-lattice constructions, ordering combinatorics, polymatroid
rank functions, graded dimension-defect and dual codimension-defect invariants, average rank
profiles, Kinser slacks, and the shared planar three-line benchmark arrangement for finite
subspace families over an arbitrary field. All results hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_06739.subspaceSum`, `Papers.arxiv_2610_06739.subspaceInter`: indexed
  partial sums and intersections of a subspace family over finite index subsets.
- `Papers.arxiv_2610_06739.predSet`, `Papers.arxiv_2610_06739.grassmannCoeff`,
  `Papers.arxiv_2610_06739.predProb`: predecessor index sets, symmetric Grassmann weights, and
  random-ordering predecessor probabilities.
- `Papers.arxiv_2610_06739.properSum`, `Papers.arxiv_2610_06739.commonProperSum`,
  `Papers.arxiv_2610_06739.commonCore`: maximal proper subspace sums, their intersection, and
  the global intersection core.
- `Papers.arxiv_2610_06739.subspaceRank`, `Papers.arxiv_2610_06739.subspaceRankReal`,
  `Papers.arxiv_2610_06739.avgRankProfile`, `Papers.arxiv_2610_06739.avgRankIncrement`:
  linearly representable polymatroid rank functions and cardinality-averaged rank profiles.
- `Papers.arxiv_2610_06739.dimDefect`, `Papers.arxiv_2610_06739.gradedDefect`,
  `Papers.arxiv_2610_06739.defectGap`, `Papers.arxiv_2610_06739.quotientSubspace`: total and
  graded dimension-defect invariants, successive defect curvatures, and contracted subspaces.
- `Papers.arxiv_2610_06739.subspaceCodim`, `Papers.arxiv_2610_06739.dualDimDefect`,
  `Papers.arxiv_2610_06739.dualGradedDefect`, `Papers.arxiv_2610_06739.dualDefectGap`:
  ambient codimension and dual intersection-defect hierarchy invariants.
- `Papers.arxiv_2610_06739.relDim`, `Papers.arxiv_2610_06739.kinserCore`,
  `Papers.arxiv_2610_06739.kinserSlack`, `Papers.arxiv_2610_06739.permutedKinserSlack`,
  `Papers.arxiv_2610_06739.contractedKinserSlack`: relative subspace dimensions and ordered,
  permuted, and quotient-contracted Kinser slacks.
- `Papers.arxiv_2610_06739.threeLines`: canonical planar arrangement of three distinct lines
  through the origin.

## Source correspondence

- Source: Masoud Gharahi, Diego Ponterio, *Symmetric Grassmann Formulas: Monotone
  Dimension-Defect Hierarchies*, `arXiv:2610.06739v1`
  (`Sym-Grassmann.tex`).
- Predecessor sets, Grassmann coefficients, predecessor probabilities, and proper sums:
  `\label{precede}`, `\label{ex:three-lines}`.
- Polymatroid rank, graded dimension defects, quotient subspaces, common core, and average rank:
  `\label{rank-function-S}`, `\label{def:average-rank}`.
- Dual dimension-defect hierarchy and Kinser slacks: `\label{def:dual-defect}`,
  `\label{Kinser-slack}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_06739

universe u v

section SubspaceLattice

variable {𝔽 : Type u} {V : Type v} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]

/-- The sum $\sum_{i \in S} V_i$ of the subspaces in `Vfam` indexed by `S`. -/
def subspaceSum {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (S : Finset (Fin n)) : Submodule 𝔽 V :=
  ⨆ i ∈ S, Vfam i

theorem subspaceSum_def {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    subspaceSum Vfam = fun S ↦ ⨆ i ∈ S, Vfam i := by rfl

theorem subspaceSum_eq_biSup {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (S : Finset (Fin n)) :
    subspaceSum Vfam S = ⨆ i ∈ S, Vfam i := by rfl

@[simp, grind =]
theorem subspaceSum_empty {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    subspaceSum Vfam ∅ = ⊥ := by simp [subspaceSum_eq_biSup]

@[simp, grind =]
theorem subspaceSum_singleton {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (i : Fin n) :
    subspaceSum Vfam {i} = Vfam i := by simp [subspaceSum_eq_biSup]

@[simp, grind =]
theorem subspaceSum_insert {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (i : Fin n)
    (S : Finset (Fin n)) :
    subspaceSum Vfam (insert i S) = Vfam i ⊔ subspaceSum Vfam S := by
  rw [subspaceSum_eq_biSup, subspaceSum_eq_biSup, Finset.iSup_insert]

@[simp, grind =]
theorem subspaceSum_union {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (S T : Finset (Fin n)) :
    subspaceSum Vfam (S ∪ T) = subspaceSum Vfam S ⊔ subspaceSum Vfam T := by
  rw [subspaceSum_eq_biSup, subspaceSum_eq_biSup, subspaceSum_eq_biSup, Finset.iSup_union]

@[simp, grind =]
theorem subspaceSum_univ {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    subspaceSum Vfam Finset.univ = ⨆ i : Fin n, Vfam i := by simp [subspaceSum_eq_biSup]

/-- Monotonicity of `subspaceSum` with respect to index subset inclusion. -/
theorem subspaceSum_mono {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) {S T : Finset (Fin n)}
    (hST : S ⊆ T) : subspaceSum Vfam S ≤ subspaceSum Vfam T := by
  rw [subspaceSum_eq_biSup, subspaceSum_eq_biSup]
  exact biSup_mono hST

/-- Each member subspace $V_i$ for $i \in S$ is contained in `subspaceSum Vfam S`. -/
theorem le_subspaceSum_of_mem {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) {S : Finset (Fin n)}
    {i : Fin n} (hi : i ∈ S) : Vfam i ≤ subspaceSum Vfam S := by
  rw [subspaceSum_eq_biSup]
  exact le_biSup Vfam hi

/-- The intersection $\bigcap_{i \in S} V_i$ of the subspaces in `Vfam` indexed by `S`, equal to
`⊤` when `S` is empty. -/
def subspaceInter {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (S : Finset (Fin n)) : Submodule 𝔽 V :=
  ⨅ i ∈ S, Vfam i

theorem subspaceInter_def {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    subspaceInter Vfam = fun S ↦ ⨅ i ∈ S, Vfam i := by rfl

theorem subspaceInter_eq_biInf {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (S : Finset (Fin n)) :
    subspaceInter Vfam S = ⨅ i ∈ S, Vfam i := by rfl

@[simp, grind =]
theorem subspaceInter_empty {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    subspaceInter Vfam ∅ = ⊤ := by simp [subspaceInter_eq_biInf]

@[simp, grind =]
theorem subspaceInter_singleton {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (i : Fin n) :
    subspaceInter Vfam {i} = Vfam i := by simp [subspaceInter_eq_biInf]

@[simp, grind =]
theorem subspaceInter_insert {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (i : Fin n)
    (S : Finset (Fin n)) :
    subspaceInter Vfam (insert i S) = Vfam i ⊓ subspaceInter Vfam S := by
  rw [subspaceInter_eq_biInf, subspaceInter_eq_biInf, Finset.iInf_insert]

@[simp, grind =]
theorem subspaceInter_union {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (S T : Finset (Fin n)) :
    subspaceInter Vfam (S ∪ T) = subspaceInter Vfam S ⊓ subspaceInter Vfam T := by
  rw [subspaceInter_eq_biInf, subspaceInter_eq_biInf, subspaceInter_eq_biInf, Finset.iInf_union]

@[simp, grind =]
theorem subspaceInter_univ {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    subspaceInter Vfam Finset.univ = ⨅ i : Fin n, Vfam i := by simp [subspaceInter_eq_biInf]

/-- Antitonicity of `subspaceInter` with respect to index subset inclusion. -/
theorem subspaceInter_anti {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) {S T : Finset (Fin n)}
    (hST : S ⊆ T) : subspaceInter Vfam T ≤ subspaceInter Vfam S := by
  rw [subspaceInter_eq_biInf, subspaceInter_eq_biInf]
  exact biInf_mono hST

/-- The intersection `subspaceInter Vfam S` is contained in $V_i$ whenever $i \in S$. -/
theorem subspaceInter_le_of_mem {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) {S : Finset (Fin n)}
    {i : Fin n} (hi : i ∈ S) : subspaceInter Vfam S ≤ Vfam i := by
  rw [subspaceInter_eq_biInf]
  exact biInf_le Vfam hi

end SubspaceLattice

section OrderingCombinatorics

/-- The predecessor set $\mathrm{Pred}_\pi(i) = \{j \neq i \mid \pi^{-1}(j) < \pi^{-1}(i)\}$ of
indices appearing strictly before `i` under the permutation `π`. -/
def predSet {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  (Finset.univ.erase i).filter fun j ↦ π.symm j < π.symm i

theorem predSet_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    predSet π = fun i ↦ (Finset.univ.erase i).filter fun j ↦ π.symm j < π.symm i := by rfl

theorem predSet_eq {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    predSet π i = (Finset.univ.erase i).filter fun j ↦ π.symm j < π.symm i := by rfl

@[simp, grind =]
theorem mem_predSet_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {i j : Fin n} :
    j ∈ predSet π i ↔ π.symm j < π.symm i := by
  rw [predSet_eq, Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨fun hji ↦ lt_irrefl _ (hji ▸ h), Finset.mem_univ j⟩, h⟩⟩

/-- An index `i` never belongs to its own predecessor set under `π`. -/
theorem notMem_predSet_self {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    i ∉ predSet π i := by simp

/-- Every predecessor set of `i` is a subset of `Finset.univ.erase i`. -/
theorem predSet_subset_erase {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    predSet π i ⊆ Finset.univ.erase i := by
  rw [predSet_eq]
  exact Finset.filter_subset _ _

@[simp, grind =]
theorem predSet_apply_eq_image_Iio {n : ℕ} (π : Equiv.Perm (Fin n)) (k : Fin n) :
    predSet π (π k) = (Finset.Iio k).image π := by
  ext j
  simp only [mem_predSet_iff, Equiv.symm_apply_apply, Finset.mem_image, Finset.mem_Iio]
  exact ⟨fun h ↦ ⟨π.symm j, h, π.apply_symm_apply j⟩, by rintro ⟨a, ha, rfl⟩; simpa using ha⟩

@[simp, grind =]
theorem card_predSet {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (predSet π i).card = (π.symm i : ℕ) := by
  conv_lhs => rw [← π.apply_symm_apply i]
  rw [predSet_apply_eq_image_Iio, Finset.card_image_of_injective _ π.injective, Fin.card_Iio]

/-- The symmetric Grassmann coefficient $c_{n,k} = (k \binom{n}{k})^{-1}$. -/
noncomputable def grassmannCoeff (n k : ℕ) : ℝ :=
  ((k : ℝ) * (n.choose k : ℝ))⁻¹

theorem grassmannCoeff_def : grassmannCoeff = fun n k : ℕ ↦ ((k : ℝ) * (n.choose k : ℝ))⁻¹ := by
  rfl

theorem grassmannCoeff_eq (n k : ℕ) : grassmannCoeff n k = ((k : ℝ) * (n.choose k : ℝ))⁻¹ := by
  rfl

@[simp, grind =]
theorem grassmannCoeff_zero_right (n : ℕ) : grassmannCoeff n 0 = 0 := by simp [grassmannCoeff_eq]

/-- Strict positivity of $c_{n,k}$ for $1 \le k \le n$. -/
theorem grassmannCoeff_pos {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : 0 < grassmannCoeff n k := by
  rw [grassmannCoeff_eq, inv_pos]
  exact mul_pos (Nat.cast_pos.mpr hk1) (Nat.cast_pos.mpr (Nat.choose_pos hkn))

/-- Nonnegativity of $c_{n,k}$ for all natural numbers `n` and `k`. -/
theorem grassmannCoeff_nonneg (n k : ℕ) : 0 ≤ grassmannCoeff n k := by
  rw [grassmannCoeff_eq, inv_nonneg]
  positivity

/-- Absorption identity $c_{n,k} = (n \binom{n-1}{k-1})^{-1}$ for $k \ge 1$. -/
theorem grassmannCoeff_eq_inv_mul_choose_pred {n k : ℕ} (hk1 : 1 ≤ k) :
    grassmannCoeff n k = ((n : ℝ) * ((n - 1).choose (k - 1) : ℝ))⁻¹ := by
  rw [grassmannCoeff_eq]
  congr 1
  rcases n with _ | m
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    simp
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    have h := Nat.add_one_mul_choose_eq m s
    exact_mod_cast (by linarith : (s + 1) * (m + 1).choose (s + 1) = (m + 1) * m.choose s)

/-- Evaluation $c_{2,2} = 1/2$. -/
theorem grassmannCoeff_two_two : grassmannCoeff 2 2 = 1 / 2 := by
  rw [grassmannCoeff_eq]; norm_num

/-- Evaluation $c_{3,2} = 1/6$. -/
theorem grassmannCoeff_three_two : grassmannCoeff 3 2 = 1 / 6 := by
  rw [grassmannCoeff_eq]; norm_num

/-- Evaluation $c_{3,3} = 1/3$. -/
theorem grassmannCoeff_three_three : grassmannCoeff 3 3 = 1 / 3 := by
  rw [grassmannCoeff_eq]; norm_num

/-- The probability $\mathrm{p}_\mu(i, S) = \mu(\{\pi \mid \mathrm{Pred}_\pi(i) = S\})$ that
exactly the index set `S` precedes `i` under a permutation drawn from `μ`. -/
noncomputable def predProb {n : ℕ} (μ : PMF (Equiv.Perm (Fin n))) (i : Fin n)
    (S : Finset (Fin n)) : ℝ :=
  ∑ π : Equiv.Perm (Fin n) with predSet π i = S, (μ π).toReal

theorem predProb_def {n : ℕ} (μ : PMF (Equiv.Perm (Fin n))) :
    predProb μ = fun i S ↦ ∑ π : Equiv.Perm (Fin n) with predSet π i = S, (μ π).toReal := by rfl

theorem predProb_eq {n : ℕ} (μ : PMF (Equiv.Perm (Fin n))) (i : Fin n) (S : Finset (Fin n)) :
    predProb μ i S = ∑ π : Equiv.Perm (Fin n) with predSet π i = S, (μ π).toReal := by rfl

/-- Predecessor probabilities are nonnegative. -/
theorem predProb_nonneg {n : ℕ} (μ : PMF (Equiv.Perm (Fin n))) (i : Fin n)
    (S : Finset (Fin n)) : 0 ≤ predProb μ i S := by
  rw [predProb_eq]
  exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- For every fixed index `i`, the predecessor probabilities `predProb μ i S` sum to `1` over
all subsets `S` of `Finset.univ.erase i`. -/
theorem sum_predProb_powerset_erase {n : ℕ} (μ : PMF (Equiv.Perm (Fin n))) (i : Fin n) :
    ∑ S ∈ (Finset.univ.erase i).powerset, predProb μ i S = 1 := by
  simp only [predProb_eq]
  rw [Finset.sum_fiberwise_of_maps_to
    (fun π _ ↦ Finset.mem_powerset.mpr (predSet_subset_erase π i))]
  rw [← ENNReal.toReal_sum (fun π _ ↦ μ.apply_ne_top π)]
  have htsum : ∑ π : Equiv.Perm (Fin n), μ π = 1 := by simpa [tsum_fintype] using μ.tsum_coe
  simp [htsum]

end OrderingCombinatorics

section Invariants

variable {𝔽 : Type u} {V : Type v} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]

/-- The maximal proper sum $W_i = \sum_{j \neq i} V_j$ omitting the `i`-th subspace. -/
def properSum {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (i : Fin n) : Submodule 𝔽 V :=
  subspaceSum Vfam (Finset.univ.erase i)

theorem properSum_def {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    properSum Vfam = fun i ↦ subspaceSum Vfam (Finset.univ.erase i) := by rfl

theorem properSum_eq {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (i : Fin n) :
    properSum Vfam i = subspaceSum Vfam (Finset.univ.erase i) := by rfl

/-- The intersection $Y = \bigcap_i W_i$ of all maximal proper subspace sums. -/
def commonProperSum {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) : Submodule 𝔽 V :=
  ⨅ i : Fin n, properSum Vfam i

theorem commonProperSum_def {n : ℕ} :
    commonProperSum (𝔽 := 𝔽) (V := V) (n := n) = fun Vfam ↦ ⨅ i : Fin n, properSum Vfam i := by
  rfl

theorem commonProperSum_eq {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    commonProperSum Vfam = ⨅ i : Fin n, properSum Vfam i := by rfl

/-- Natural-number polymatroid rank $\dim(\sum_{i \in S} V_i)$ of the subset `S`. -/
noncomputable def subspaceRank {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (S : Finset (Fin n)) : ℕ :=
  Module.finrank 𝔽 ↥(subspaceSum Vfam S)

theorem subspaceRank_def {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    subspaceRank Vfam = fun S ↦ Module.finrank 𝔽 ↥(subspaceSum Vfam S) := by rfl

theorem subspaceRank_eq {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (S : Finset (Fin n)) :
    subspaceRank Vfam S = Module.finrank 𝔽 ↥(subspaceSum Vfam S) := by rfl

@[simp, grind =]
theorem subspaceRank_empty {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) : subspaceRank Vfam ∅ = 0 := by
  rw [subspaceRank_eq, subspaceSum_empty, finrank_bot]

@[simp, grind =]
theorem subspaceRank_singleton {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (i : Fin n) :
    subspaceRank Vfam {i} = Module.finrank 𝔽 ↥(Vfam i) := by
  rw [subspaceRank_eq, subspaceSum_singleton]

@[simp, grind =]
theorem subspaceRank_univ {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    subspaceRank Vfam Finset.univ = Module.finrank 𝔽 ↥(⨆ i : Fin n, Vfam i) := by
  rw [subspaceRank_eq, subspaceSum_univ]

/-- Real-valued polymatroid rank function $\mathfrak{r}(S) = \dim(\sum_{i \in S} V_i)$. -/
noncomputable def subspaceRankReal {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V)
    (S : Finset (Fin n)) : ℝ :=
  (subspaceRank Vfam S : ℝ)

theorem subspaceRankReal_def {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    subspaceRankReal Vfam = fun S ↦ (subspaceRank Vfam S : ℝ) := by rfl

theorem subspaceRankReal_eq {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (S : Finset (Fin n)) :
    subspaceRankReal Vfam S = (subspaceRank Vfam S : ℝ) := by rfl

@[simp, grind =]
theorem subspaceRankReal_empty {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    subspaceRankReal Vfam ∅ = 0 := by simp [subspaceRankReal_eq]

@[simp, grind =]
theorem subspaceRankReal_singleton {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (i : Fin n) :
    subspaceRankReal Vfam {i} = (Module.finrank 𝔽 ↥(Vfam i) : ℝ) := by simp [subspaceRankReal_eq]

@[simp, grind =]
theorem subspaceRankReal_univ {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    subspaceRankReal Vfam Finset.univ = (Module.finrank 𝔽 ↥(⨆ i : Fin n, Vfam i) : ℝ) := by
  simp [subspaceRankReal_eq]

/-- The total dimension defect
$\mathrm{def}(V_1,\ldots,V_n) = \sum_i \dim(V_i) - \dim(\sum_i V_i)$ measuring total overlap
redundancy in `Vfam`. -/
noncomputable def dimDefect {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) : ℝ :=
  (∑ i : Fin n, (Module.finrank 𝔽 ↥(Vfam i) : ℝ)) -
    (Module.finrank 𝔽 ↥(⨆ i : Fin n, Vfam i) : ℝ)

theorem dimDefect_def {n : ℕ} :
    dimDefect (𝔽 := 𝔽) (V := V) (n := n) = fun (Vfam : Fin n → Submodule 𝔽 V) ↦
      (∑ i : Fin n, (Module.finrank 𝔽 ↥(Vfam i) : ℝ)) -
        (Module.finrank 𝔽 ↥(⨆ i : Fin n, Vfam i) : ℝ) := by rfl

theorem dimDefect_eq {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    dimDefect Vfam =
      (∑ i : Fin n, (Module.finrank 𝔽 ↥(Vfam i) : ℝ)) -
        (Module.finrank 𝔽 ↥(⨆ i : Fin n, Vfam i) : ℝ) := by rfl

/-- The `k`-th graded interaction defect $A_k(V_1,\ldots,V_n)$ averaging the overlap of a
distinguished subspace in a `k`-subset with the sum of the remaining `k - 1` subspaces. -/
noncomputable def gradedDefect {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (k : ℕ) : ℝ :=
  grassmannCoeff n k *
    ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ∑ i ∈ T, (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam (T.erase i)) : ℝ)

theorem gradedDefect_def {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    gradedDefect Vfam = fun k ↦
      grassmannCoeff n k *
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ∑ i ∈ T, (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam (T.erase i)) : ℝ) := by rfl

theorem gradedDefect_eq {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (k : ℕ) :
    gradedDefect Vfam k =
      grassmannCoeff n k *
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ∑ i ∈ T, (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam (T.erase i)) : ℝ) := by rfl

/-- Average pairwise intersection dimension
$p = \binom{n}{2}^{-1} \sum_{i < j} \dim(V_i \cap V_j)$. -/
noncomputable def avgPairwiseInter {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) : ℝ :=
  ((n.choose 2 : ℝ))⁻¹ *
    ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (Module.finrank 𝔽 ↥(Vfam i ⊓ Vfam j) : ℝ)

theorem avgPairwiseInter_def {n : ℕ} :
    avgPairwiseInter (𝔽 := 𝔽) (V := V) (n := n) = fun (Vfam : Fin n → Submodule 𝔽 V) ↦
      ((n.choose 2 : ℝ))⁻¹ *
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (Module.finrank 𝔽 ↥(Vfam i ⊓ Vfam j) : ℝ) := by rfl

theorem avgPairwiseInter_eq {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    avgPairwiseInter Vfam =
      ((n.choose 2 : ℝ))⁻¹ *
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (Module.finrank 𝔽 ↥(Vfam i ⊓ Vfam j) : ℝ) := by rfl

/-- Average intersection dimension $q = n^{-1} \sum_i \dim(V_i \cap \sum_{j \neq i} V_j)$ of each
subspace with the sum of all remaining subspaces. -/
noncomputable def avgAllOthersInter {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (Module.finrank 𝔽 ↥(Vfam i ⊓ properSum Vfam i) : ℝ)

theorem avgAllOthersInter_def {n : ℕ} :
    avgAllOthersInter (𝔽 := 𝔽) (V := V) (n := n) = fun (Vfam : Fin n → Submodule 𝔽 V) ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, (Module.finrank 𝔽 ↥(Vfam i ⊓ properSum Vfam i) : ℝ) := by rfl

theorem avgAllOthersInter_eq {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    avgAllOthersInter Vfam =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (Module.finrank 𝔽 ↥(Vfam i ⊓ properSum Vfam i) : ℝ) := by rfl

/-- Successive graded defect gap $B_k = A_{k+1} - A_k$. -/
noncomputable def defectGap {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (k : ℕ) : ℝ :=
  gradedDefect Vfam (k + 1) - gradedDefect Vfam k

theorem defectGap_def {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    defectGap Vfam = fun k ↦ gradedDefect Vfam (k + 1) - gradedDefect Vfam k := by rfl

theorem defectGap_eq {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (k : ℕ) :
    defectGap Vfam k = gradedDefect Vfam (k + 1) - gradedDefect Vfam k := by rfl

/-- The quotient subspace $\overline{V}_j^S = (V_j + U_S) / U_S \subseteq V / U_S$ obtained by
contracting `U_S = subspaceSum Vfam S`. -/
def quotientSubspace {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (S : Finset (Fin n))
    (j : Fin n) : Submodule 𝔽 (V ⧸ subspaceSum Vfam S) :=
  (Vfam j ⊔ subspaceSum Vfam S).map (subspaceSum Vfam S).mkQ

theorem quotientSubspace_def {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (S : Finset (Fin n)) :
    quotientSubspace Vfam S =
      fun j ↦ (Vfam j ⊔ subspaceSum Vfam S).map (subspaceSum Vfam S).mkQ := by rfl

theorem quotientSubspace_eq {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (S : Finset (Fin n))
    (j : Fin n) :
    quotientSubspace Vfam S j =
      (Vfam j ⊔ subspaceSum Vfam S).map (subspaceSum Vfam S).mkQ := by rfl

/-- Contracting $V_j + U_S$ modulo $U_S$ coincides with the direct quotient image of $V_j$. -/
theorem quotientSubspace_eq_map_mkQ {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V)
    (S : Finset (Fin n)) (j : Fin n) :
    quotientSubspace Vfam S j = (Vfam j).map (subspaceSum Vfam S).mkQ := by
  rw [quotientSubspace_eq, Submodule.map_sup, Submodule.mkQ_map_self, sup_bot_eq]

/-- The common intersection core $D = \bigcap_i V_i$ of a finite subspace arrangement. -/
def commonCore {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) : Submodule 𝔽 V :=
  ⨅ i : Fin n, Vfam i

theorem commonCore_def {n : ℕ} :
    commonCore (𝔽 := 𝔽) (V := V) (n := n) = fun (Vfam : Fin n → Submodule 𝔽 V) ↦
      ⨅ i : Fin n, Vfam i := by rfl

theorem commonCore_eq {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    commonCore Vfam = ⨅ i : Fin n, Vfam i := by rfl

/-- Average rank profile $R_k = \binom{n}{k}^{-1} \sum_{|S| = k} \dim(\sum_{i \in S} V_i)$. -/
noncomputable def avgRankProfile {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (k : ℕ) : ℝ :=
  ((n.choose k : ℝ))⁻¹ *
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (Module.finrank 𝔽 ↥(subspaceSum Vfam S) : ℝ)

theorem avgRankProfile_def {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    avgRankProfile Vfam = fun k ↦
      ((n.choose k : ℝ))⁻¹ *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          (Module.finrank 𝔽 ↥(subspaceSum Vfam S) : ℝ) := by rfl

theorem avgRankProfile_eq {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (k : ℕ) :
    avgRankProfile Vfam k =
      ((n.choose k : ℝ))⁻¹ *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          (Module.finrank 𝔽 ↥(subspaceSum Vfam S) : ℝ) := by rfl

@[simp, grind =]
theorem avgRankProfile_zero {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    avgRankProfile Vfam 0 = 0 := by
  rw [avgRankProfile_eq, Finset.powersetCard_zero, Finset.sum_singleton, subspaceSum_empty,
    finrank_bot]
  simp

/-- Average marginal rank increment $\Delta_k = R_k - R_{k-1}$. -/
noncomputable def avgRankIncrement {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (k : ℕ) : ℝ :=
  avgRankProfile Vfam k - avgRankProfile Vfam (k - 1)

theorem avgRankIncrement_def {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    avgRankIncrement Vfam = fun k ↦ avgRankProfile Vfam k - avgRankProfile Vfam (k - 1) := by rfl

theorem avgRankIncrement_eq {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (k : ℕ) :
    avgRankIncrement Vfam k = avgRankProfile Vfam k - avgRankProfile Vfam (k - 1) := by rfl

/-- Ambient codimension $\mathrm{codim}(U) = \dim(V) - \dim(U)$ of a subspace $U \subseteq V$. -/
noncomputable def subspaceCodim (U : Submodule 𝔽 V) : ℝ :=
  (Module.finrank 𝔽 V : ℝ) - (Module.finrank 𝔽 ↥U : ℝ)

theorem subspaceCodim_def :
    subspaceCodim (𝔽 := 𝔽) (V := V) =
      fun (U : Submodule 𝔽 V) ↦ (Module.finrank 𝔽 V : ℝ) - (Module.finrank 𝔽 ↥U : ℝ) := by rfl

theorem subspaceCodim_eq (U : Submodule 𝔽 V) :
    subspaceCodim U = (Module.finrank 𝔽 V : ℝ) - (Module.finrank 𝔽 ↥U : ℝ) := by rfl

@[simp, grind =]
theorem subspaceCodim_top : subspaceCodim (⊤ : Submodule 𝔽 V) = 0 := by
  simp [subspaceCodim_eq, finrank_top]

@[simp, grind =]
theorem subspaceCodim_bot :
    subspaceCodim (⊥ : Submodule 𝔽 V) = (Module.finrank 𝔽 V : ℝ) := by
  simp [subspaceCodim_eq, finrank_bot]

/-- Dual dimension defect $\mathrm{def}^\vee(V_1,\ldots,V_n) =
\sum_i \mathrm{codim}(V_i) - \mathrm{codim}(\bigcap_i V_i)$. -/
noncomputable def dualDimDefect {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) : ℝ :=
  (∑ i : Fin n, subspaceCodim (Vfam i)) - subspaceCodim (⨅ i : Fin n, Vfam i)

theorem dualDimDefect_def {n : ℕ} :
    dualDimDefect (𝔽 := 𝔽) (V := V) (n := n) = fun (Vfam : Fin n → Submodule 𝔽 V) ↦
      (∑ i : Fin n, subspaceCodim (Vfam i)) - subspaceCodim (⨅ i : Fin n, Vfam i) := by rfl

theorem dualDimDefect_eq {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    dualDimDefect Vfam =
      (∑ i : Fin n, subspaceCodim (Vfam i)) - subspaceCodim (⨅ i : Fin n, Vfam i) := by rfl

/-- The `k`-th dual graded interaction defect $A_k^\vee$ averaging $\mathrm{codim}(V_i +
\bigcap_{j \in T \setminus \{i\}} V_j)$ over `k`-subsets `T` and $i \in T$. -/
noncomputable def dualGradedDefect {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (k : ℕ) : ℝ :=
  grassmannCoeff n k *
    ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ∑ i ∈ T, subspaceCodim (Vfam i ⊔ subspaceInter Vfam (T.erase i))

theorem dualGradedDefect_def {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    dualGradedDefect Vfam = fun k ↦
      grassmannCoeff n k *
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ∑ i ∈ T, subspaceCodim (Vfam i ⊔ subspaceInter Vfam (T.erase i)) := by rfl

theorem dualGradedDefect_eq {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (k : ℕ) :
    dualGradedDefect Vfam k =
      grassmannCoeff n k *
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ∑ i ∈ T, subspaceCodim (Vfam i ⊔ subspaceInter Vfam (T.erase i)) := by rfl

/-- Dual average pairwise sum codimension
$p^\vee = \binom{n}{2}^{-1} \sum_{i < j} \mathrm{codim}(V_i + V_j)$. -/
noncomputable def dualAvgPairwiseCodim {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) : ℝ :=
  ((n.choose 2 : ℝ))⁻¹ *
    ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, subspaceCodim (Vfam i ⊔ Vfam j)

theorem dualAvgPairwiseCodim_def {n : ℕ} :
    dualAvgPairwiseCodim (𝔽 := 𝔽) (V := V) (n := n) = fun (Vfam : Fin n → Submodule 𝔽 V) ↦
      ((n.choose 2 : ℝ))⁻¹ *
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, subspaceCodim (Vfam i ⊔ Vfam j) := by rfl

theorem dualAvgPairwiseCodim_eq {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    dualAvgPairwiseCodim Vfam =
      ((n.choose 2 : ℝ))⁻¹ *
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, subspaceCodim (Vfam i ⊔ Vfam j) := by rfl

/-- Dual one-versus-all-others codimension average
$q^\vee = n^{-1} \sum_i \mathrm{codim}(V_i + \bigcap_{j \neq i} V_j)$. -/
noncomputable def dualAvgAllOthersCodim {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, subspaceCodim (Vfam i ⊔ subspaceInter Vfam (Finset.univ.erase i))

theorem dualAvgAllOthersCodim_def {n : ℕ} :
    dualAvgAllOthersCodim (𝔽 := 𝔽) (V := V) (n := n) = fun (Vfam : Fin n → Submodule 𝔽 V) ↦
      (n : ℝ)⁻¹ *
        ∑ i : Fin n, subspaceCodim (Vfam i ⊔ subspaceInter Vfam (Finset.univ.erase i)) := by rfl

theorem dualAvgAllOthersCodim_eq {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    dualAvgAllOthersCodim Vfam =
      (n : ℝ)⁻¹ *
        ∑ i : Fin n, subspaceCodim (Vfam i ⊔ subspaceInter Vfam (Finset.univ.erase i)) := by rfl

/-- Successive dual graded defect gap $B_k^\vee = A_{k+1}^\vee - A_k^\vee$. -/
noncomputable def dualDefectGap {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (k : ℕ) : ℝ :=
  dualGradedDefect Vfam (k + 1) - dualGradedDefect Vfam k

theorem dualDefectGap_def {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    dualDefectGap Vfam = fun k ↦ dualGradedDefect Vfam (k + 1) - dualGradedDefect Vfam k := by
  rfl

theorem dualDefectGap_eq {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (k : ℕ) :
    dualDefectGap Vfam k = dualGradedDefect Vfam (k + 1) - dualGradedDefect Vfam k := by rfl

/-- Relative dimension $[Z : X] = \dim(Z) - \dim(X)$ between two subspaces of `V`. -/
noncomputable def relDim (Z X : Submodule 𝔽 V) : ℝ :=
  (Module.finrank 𝔽 ↥Z : ℝ) - (Module.finrank 𝔽 ↥X : ℝ)

theorem relDim_def :
    relDim (𝔽 := 𝔽) (V := V) =
      fun (Z X : Submodule 𝔽 V) ↦ (Module.finrank 𝔽 ↥Z : ℝ) - (Module.finrank 𝔽 ↥X : ℝ) := by rfl

theorem relDim_eq (Z X : Submodule 𝔽 V) :
    relDim Z X = (Module.finrank 𝔽 ↥Z : ℝ) - (Module.finrank 𝔽 ↥X : ℝ) := by rfl

@[simp, grind =]
theorem relDim_self (X : Submodule 𝔽 V) : relDim X X = 0 := by
  rw [relDim_eq, sub_self]

/-- Nonnegativity of $[Z : X]$ when $X \subseteq Z$ in a finite-dimensional ambient space. -/
theorem relDim_nonneg [FiniteDimensional 𝔽 V] {Z X : Submodule 𝔽 V} (h : X ≤ Z) :
    0 ≤ relDim Z X := by
  rw [relDim_eq, sub_nonneg, Nat.cast_le]
  exact Submodule.finrank_mono h

/-- For $X \subseteq Z$ in a finite-dimensional space, $[Z : X] = 0$ holds iff $Z = X$. -/
theorem relDim_eq_zero_iff_eq [FiniteDimensional 𝔽 V] {Z X : Submodule 𝔽 V} (h : X ≤ Z) :
    relDim Z X = 0 ↔ Z = X := by
  rw [relDim_eq, sub_eq_zero, Nat.cast_inj]
  exact ⟨fun hdim ↦ (Submodule.eq_of_le_of_finrank_eq h hdim.symm).symm, fun hZX ↦ by rw [hZX]⟩

/-- The Kinser tail intersection $K = \bigcap_{i \ge 2} V_i$ (corresponding to
$\bigcap_{i=3}^n V_i$ in 1-indexed notation). -/
def kinserCore {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) : Submodule 𝔽 V :=
  ⨅ (i : Fin n) (_ : 2 ≤ i.1), Vfam i

theorem kinserCore_def {n : ℕ} :
    kinserCore (𝔽 := 𝔽) (V := V) (n := n) =
      fun (Vfam : Fin n → Submodule 𝔽 V) ↦ ⨅ (i : Fin n) (_ : 2 ≤ i.1), Vfam i := by rfl

theorem kinserCore_eq {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    kinserCore Vfam = ⨅ (i : Fin n) (_ : 2 ≤ i.1), Vfam i := by rfl

/-- The ordered Kinser slack $\mathcal{K}_n(V_0,\ldots,V_{n-1})$ for $n \ge 4$, guarded to `0`
when $n < 4$. -/
noncomputable def kinserSlack {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) : ℝ :=
  if h : 4 ≤ n then
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let i₂ : Fin n := ⟨2, by omega⟩
    let iLast : Fin n := ⟨n - 1, by omega⟩
    let tail : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 3 ≤ i.1
    (Module.finrank 𝔽 ↥(Vfam i₀ ⊔ Vfam i₂) : ℝ) +
      (Module.finrank 𝔽 ↥(Vfam i₀ ⊔ Vfam iLast) : ℝ) +
      (Module.finrank 𝔽 ↥(Vfam i₁ ⊔ Vfam i₂) : ℝ) +
      (∑ i ∈ tail, ((Module.finrank 𝔽 ↥(Vfam i₁ ⊔ Vfam i) : ℝ) +
        (Module.finrank 𝔽 ↥(Vfam ⟨i.1 - 1, by omega⟩ ⊔ Vfam i) : ℝ))) -
      (Module.finrank 𝔽 ↥(Vfam i₀ ⊔ Vfam i₁) : ℝ) -
      (Module.finrank 𝔽 ↥(Vfam i₀ ⊔ Vfam i₂ ⊔ Vfam iLast) : ℝ) -
      (Module.finrank 𝔽 ↥(Vfam i₂) : ℝ) -
      (∑ i ∈ tail, ((Module.finrank 𝔽 ↥(Vfam i) : ℝ) +
        (Module.finrank 𝔽 ↥(Vfam i₁ ⊔ Vfam ⟨i.1 - 1, by omega⟩ ⊔ Vfam i) : ℝ)))
  else 0

theorem kinserSlack_def {n : ℕ} :
    kinserSlack (𝔽 := 𝔽) (V := V) (n := n) = fun (Vfam : Fin n → Submodule 𝔽 V) ↦
      if h : 4 ≤ n then
        (Module.finrank 𝔽 ↥(Vfam ⟨0, by omega⟩ ⊔ Vfam ⟨2, by omega⟩) : ℝ) +
          (Module.finrank 𝔽 ↥(Vfam ⟨0, by omega⟩ ⊔ Vfam ⟨n - 1, by omega⟩) : ℝ) +
          (Module.finrank 𝔽 ↥(Vfam ⟨1, by omega⟩ ⊔ Vfam ⟨2, by omega⟩) : ℝ) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 3 ≤ i.1),
            ((Module.finrank 𝔽 ↥(Vfam ⟨1, by omega⟩ ⊔ Vfam i) : ℝ) +
              (Module.finrank 𝔽 ↥(Vfam ⟨i.1 - 1, by omega⟩ ⊔ Vfam i) : ℝ))) -
          (Module.finrank 𝔽 ↥(Vfam ⟨0, by omega⟩ ⊔ Vfam ⟨1, by omega⟩) : ℝ) -
          (Module.finrank 𝔽
            ↥(Vfam ⟨0, by omega⟩ ⊔ Vfam ⟨2, by omega⟩ ⊔ Vfam ⟨n - 1, by omega⟩) : ℝ) -
          (Module.finrank 𝔽 ↥(Vfam ⟨2, by omega⟩) : ℝ) -
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 3 ≤ i.1),
            ((Module.finrank 𝔽 ↥(Vfam i) : ℝ) +
              (Module.finrank 𝔽
                ↥(Vfam ⟨1, by omega⟩ ⊔ Vfam ⟨i.1 - 1, by omega⟩ ⊔ Vfam i) : ℝ)))
      else 0 := by rfl

/-- Explicit expansion of `kinserSlack Vfam` whenever $n \ge 4$. -/
theorem kinserSlack_eq_of_four_le {n : ℕ} (hn : 4 ≤ n) (Vfam : Fin n → Submodule 𝔽 V) :
    kinserSlack Vfam =
      (Module.finrank 𝔽 ↥(Vfam ⟨0, by omega⟩ ⊔ Vfam ⟨2, by omega⟩) : ℝ) +
        (Module.finrank 𝔽 ↥(Vfam ⟨0, by omega⟩ ⊔ Vfam ⟨n - 1, by omega⟩) : ℝ) +
        (Module.finrank 𝔽 ↥(Vfam ⟨1, by omega⟩ ⊔ Vfam ⟨2, by omega⟩) : ℝ) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 3 ≤ i.1),
          ((Module.finrank 𝔽 ↥(Vfam ⟨1, by omega⟩ ⊔ Vfam i) : ℝ) +
            (Module.finrank 𝔽 ↥(Vfam ⟨i.1 - 1, by omega⟩ ⊔ Vfam i) : ℝ))) -
        (Module.finrank 𝔽 ↥(Vfam ⟨0, by omega⟩ ⊔ Vfam ⟨1, by omega⟩) : ℝ) -
        (Module.finrank 𝔽
          ↥(Vfam ⟨0, by omega⟩ ⊔ Vfam ⟨2, by omega⟩ ⊔ Vfam ⟨n - 1, by omega⟩) : ℝ) -
        (Module.finrank 𝔽 ↥(Vfam ⟨2, by omega⟩) : ℝ) -
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 3 ≤ i.1),
          ((Module.finrank 𝔽 ↥(Vfam i) : ℝ) +
            (Module.finrank 𝔽
              ↥(Vfam ⟨1, by omega⟩ ⊔ Vfam ⟨i.1 - 1, by omega⟩ ⊔ Vfam i) : ℝ))) := by
  have hdef := congr_fun (kinserSlack_def (𝔽 := 𝔽) (V := V) (n := n)) Vfam
  rw [hdef]
  split_ifs
  rfl

/-- Vanishing of `kinserSlack` below the four-subspace threshold $n < 4$. -/
theorem kinserSlack_of_lt_four {n : ℕ} (hn : n < 4) (Vfam : Fin n → Submodule 𝔽 V) :
    kinserSlack Vfam = 0 := by
  have hdef := congr_fun (kinserSlack_def (𝔽 := 𝔽) (V := V) (n := n)) Vfam
  rw [hdef]
  split_ifs with h
  · omega
  · rfl

/-- Permuted Kinser slack $\mathcal{K}_n^\pi = \mathcal{K}_n(V_{\pi(0)},\ldots,V_{\pi(n-1)})$. -/
noncomputable def permutedKinserSlack {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V)
    (π : Equiv.Perm (Fin n)) : ℝ :=
  kinserSlack (fun i ↦ Vfam (π i))

theorem permutedKinserSlack_def {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    permutedKinserSlack Vfam = fun π ↦ kinserSlack (fun i ↦ Vfam (π i)) := by rfl

theorem permutedKinserSlack_eq {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V)
    (π : Equiv.Perm (Fin n)) :
    permutedKinserSlack Vfam π = kinserSlack (fun i ↦ Vfam (π i)) := by rfl

/-- Quotient-contracted Kinser slack $\mathcal{K}_{n-|S|}^{S,\pi}$ of the remaining quotient
subspaces $(\overline{V}_{\pi(r)}^S)$ ordered by `π`. -/
noncomputable def contractedKinserSlack {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V)
    (S : Finset (Fin n)) (π : Fin (Finset.univ \ S).card ≃ ↥(Finset.univ \ S)) : ℝ :=
  kinserSlack (fun r ↦ quotientSubspace Vfam S (π r).1)

theorem contractedKinserSlack_def {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V)
    (S : Finset (Fin n)) :
    contractedKinserSlack Vfam S =
      fun π ↦ kinserSlack (fun r ↦ quotientSubspace Vfam S (π r).1) := by rfl

theorem contractedKinserSlack_eq {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V)
    (S : Finset (Fin n)) (π : Fin (Finset.univ \ S).card ≃ ↥(Finset.univ \ S)) :
    contractedKinserSlack Vfam S π = kinserSlack (fun r ↦ quotientSubspace Vfam S (π r).1) := by
  rfl

end Invariants

/-- Canonical arrangement of three distinct lines through the origin in $\mathbb{F}^2$ spanned by
$e_0$, $e_1$, and $e_0 + e_1$. -/
def threeLines (𝔽 : Type u) [Field 𝔽] (i : Fin 3) : Submodule 𝔽 (Fin 2 → 𝔽) :=
  match i with
  | ⟨0, _⟩ => Submodule.span 𝔽 {Pi.single 0 1}
  | ⟨1, _⟩ => Submodule.span 𝔽 {Pi.single 1 1}
  | ⟨2, _⟩ => Submodule.span 𝔽 {Pi.single 0 1 + Pi.single 1 1}

theorem threeLines_def (𝔽 : Type u) [Field 𝔽] :
    threeLines 𝔽 = fun i : Fin 3 ↦
      match i with
      | ⟨0, _⟩ => Submodule.span 𝔽 {Pi.single 0 1}
      | ⟨1, _⟩ => Submodule.span 𝔽 {Pi.single 1 1}
      | ⟨2, _⟩ => Submodule.span 𝔽 {Pi.single 0 1 + Pi.single 1 1} := by rfl

@[simp, grind =]
theorem threeLines_zero (𝔽 : Type u) [Field 𝔽] :
    threeLines 𝔽 0 = Submodule.span 𝔽 {Pi.single 0 1} := by rfl

@[simp, grind =]
theorem threeLines_one (𝔽 : Type u) [Field 𝔽] :
    threeLines 𝔽 1 = Submodule.span 𝔽 {Pi.single 1 1} := by rfl

@[simp, grind =]
theorem threeLines_two (𝔽 : Type u) [Field 𝔽] :
    threeLines 𝔽 2 = Submodule.span 𝔽 {Pi.single 0 1 + Pi.single 1 1} := by rfl

end Papers.arxiv_2610_06739
