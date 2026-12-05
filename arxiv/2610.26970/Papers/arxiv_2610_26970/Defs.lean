module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijie Gu, "Gaussian Lower Bounds for
   Distinct Subset Sums in Higher Dimensions", arXiv:2610.26970,
   https://arxiv.org/abs/2610.26970v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Definitions, Subset-Sum Model, and Optimal Quadratic Form for Distinct Subset Sums

Core definitions, constructive upper bounds, centred and normalised subset-sum models, general
positive-definite quadratic-form constants, and evaluation of the optimal permutation-invariant
matrix $H = I_k - \frac{1}{k+1}\mathbf{1}\mathbf{1}^{\mathsf T}$ for sequences of nonnegative
integer vectors in $\mathbb Z_{\ge 0}^k$ with distinct subset sums (`arXiv:2610.26970v1`),
proved under standard Lean axioms.

## Main declarations

In namespace `Papers.arxiv_2610_26970`:
* **Admissible sequences and extremal largest coordinate**: `IsAdmissible`, `IsAdmissibleInt`,
  `isAdmissible_iff_intCast`, `maxCoord`, `coord_le_maxCoord`, `exists_coord_eq_maxCoord`,
  `one_le_maxCoord`, `axisBinarySeq`, `isAdmissible_axisBinarySeq`, `maxCoord_axisBinarySeq`,
  `minMaxCoord`, `nonempty_isAdmissible`, `exists_isAdmissible_maxCoord_eq_minMaxCoord`,
  `minMaxCoord_le_maxCoord`, `one_le_minMaxCoord`, `minMaxCoord_le_two_pow`,
  `minMaxCoord_le_two_rpow_ceil`, `minMaxCoord_one_eq_sInf_strictMono`.
* **Asymptotic constants $D_{k,2}$ and $C_k$**: `varianceBenchmarkConst`,
  `varianceBenchmarkConst_pos`, `varianceBenchmarkConst_one`, `gaussianBoundConst`,
  `natCast_sq_add_one_div_four_eq_floor`, `gaussianBoundConst_eq_floor`,
  `gaussianBoundConst_pos`, `gaussianBoundConst_one`, `gaussianBoundConst_two`.
* **Centred and normalised subset-sum model**: `toEuclidean`, `signIndicator`,
  `centeredSubsetSum`, `centeredSubsetSum_eq_sub_half_sum`, `centeredSubsetSum_injective`,
  `exists_int_centeredSubsetSum_apply`, `normalisedVec`, `normalisedSubsetSum`,
  `normalisedSubsetSum_eq_two_mul_div`, `latticeSpacing`, `latticeSpacing_pos`,
  `normalisedSubsetSum_eq_latticeSpacing_smul`, `exists_theta_normalisedSubsetSum_mem_lattice`,
  `normalisedSubsetSum_injective`, `gaussianKernelExpectation`, `gaussianKernelExpectation_pos`.
* **General quadratic-form constants and optimal matrix $H$**: `unitCube`,
  `normalisedVec_mem_unitCube`, `isCompact_unitCube`, `nonempty_unitCube`, `cubeQuadMax`,
  `bddAbove_quadForm_unitCube`, `exists_mem_unitCube_eq_cubeQuadMax`, `quadForm_le_cubeQuadMax`,
  `cubeQuadMax_pos`, `cubeQuadMax_one`, `quadFormConst`, `quadFormConst_pos`,
  `quadFormConst_one`, `optimalMatrix`, `optimalMatrix_isSymm`, `optimalMatrix_isHermitian`,
  `optimalMatrix_posDef`, `det_optimalMatrix`, `cubeQuadMax_optimalMatrix`,
  `quadFormConst_optimalMatrix`.

## Source correspondence

Corresponds to `Erdos_Distinct_Sum_Problem.tex`:
* `\label{sec:introduction}`, `\label{def:setting}`: `IsAdmissible`, `IsAdmissibleInt`,
  `isAdmissible_iff_intCast`, `maxCoord`, `one_le_maxCoord`, `axisBinarySeq`,
  `isAdmissible_axisBinarySeq`, `maxCoord_axisBinarySeq`, `minMaxCoord`,
  `exists_isAdmissible_maxCoord_eq_minMaxCoord`, `minMaxCoord_le_two_pow`,
  `minMaxCoord_le_two_rpow_ceil`, `minMaxCoord_one_eq_sInf_strictMono`.
* `\label{eq:variance-bound}`: `varianceBenchmarkConst`, `varianceBenchmarkConst_pos`,
  `varianceBenchmarkConst_one`.
* `\label{eq:main-bound}`: `gaussianBoundConst`, `gaussianBoundConst_eq_floor`,
  `gaussianBoundConst_pos`, `gaussianBoundConst_one`, `gaussianBoundConst_two`.
* `\label{sec:model}`,
  `\label{eq:lattice-spacing}`: `toEuclidean`, `signIndicator`, `centeredSubsetSum`,
  `centeredSubsetSum_eq_sub_half_sum`, `centeredSubsetSum_injective`,
  `exists_int_centeredSubsetSum_apply`, `normalisedVec`, `normalisedSubsetSum`,
  `normalisedSubsetSum_eq_two_mul_div`, `latticeSpacing`,
  `exists_theta_normalisedSubsetSum_mem_lattice`, `gaussianKernelExpectation`.
* `\label{sec:main}`, `\label{prop:H}`: `unitCube`, `cubeQuadMax`,
  `quadFormConst`, `optimalMatrix`, `optimalMatrix_isSymm`, `optimalMatrix_isHermitian`,
  `optimalMatrix_posDef`, `det_optimalMatrix`, `cubeQuadMax_optimalMatrix`,
  `quadFormConst_optimalMatrix`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_26970

open scoped Matrix

/-! ### 1. Admissible sequences and extremal largest coordinate -/

/-- A sequence `a : Fin n → Fin k → ℕ` of `n` vectors in `ℕ^k` is admissible if all `2^n` subset
sums `∑ i ∈ S, a i` (`S : Finset (Fin n)`) are distinct. -/
def IsAdmissible {n k : ℕ} (a : Fin n → Fin k → ℕ) : Prop :=
  Function.Injective (fun S : Finset (Fin n) ↦ ∑ i ∈ S, a i)

/-- Definitional equation for `IsAdmissible`. -/
theorem isAdmissible_def {n k : ℕ} (a : Fin n → Fin k → ℕ) :
    IsAdmissible a = Function.Injective (fun S : Finset (Fin n) ↦ ∑ i ∈ S, a i) := by
  rw [IsAdmissible]

/-- Unfolding equivalence for `IsAdmissible`. -/
@[simp, grind =] theorem isAdmissible_iff {n k : ℕ} {a : Fin n → Fin k → ℕ} :
    IsAdmissible a ↔ Function.Injective (fun S : Finset (Fin n) ↦ ∑ i ∈ S, a i) := by
  rw [IsAdmissible]

/-- Every vector in an admissible sequence is nonzero. -/
theorem IsAdmissible.ne_zero {n k : ℕ} {a : Fin n → Fin k → ℕ} (ha : IsAdmissible a)
    (i : Fin n) : a i ≠ 0 := fun hi ↦
  Finset.singleton_ne_empty i
    (ha (show ∑ m ∈ ({i} : Finset (Fin n)), a m = ∑ m ∈ (∅ : Finset (Fin n)), a m by simp [hi]))

/-- The vectors in an admissible sequence are pairwise distinct. -/
theorem IsAdmissible.injective {n k : ℕ} {a : Fin n → Fin k → ℕ} (ha : IsAdmissible a) :
    Function.Injective a := fun i j hij ↦
  Finset.singleton_injective
    (ha (show ∑ m ∈ ({i} : Finset (Fin n)), a m = ∑ m ∈ ({j} : Finset (Fin n)), a m by simp [hij]))

/-- Permuting the index order of an admissible sequence preserves admissibility. -/
theorem IsAdmissible.comp_equiv {n k : ℕ} {a : Fin n → Fin k → ℕ} (ha : IsAdmissible a)
    (σ : Fin n ≃ Fin n) : IsAdmissible (a ∘ σ) := fun S T hST ↦
  Finset.map_injective σ.toEmbedding (ha (by simpa [Finset.sum_map] using hST))

/-- Integer-coordinate formulation of admissibility: `a : Fin n → Fin k → ℤ` has nonnegative
coordinates and injective subset-sum map `S ↦ ∑ i ∈ S, a i`. -/
def IsAdmissibleInt {n k : ℕ} (a : Fin n → Fin k → ℤ) : Prop :=
  (∀ i j, 0 ≤ a i j) ∧ Function.Injective (fun S : Finset (Fin n) ↦ ∑ i ∈ S, a i)

/-- Definitional equation for `IsAdmissibleInt`. -/
theorem isAdmissibleInt_def {n k : ℕ} (a : Fin n → Fin k → ℤ) :
    IsAdmissibleInt a =
      ((∀ i j, 0 ≤ a i j) ∧ Function.Injective (fun S : Finset (Fin n) ↦ ∑ i ∈ S, a i)) := by
  rw [IsAdmissibleInt]

/-- Unfolding equivalence for `IsAdmissibleInt`. -/
@[simp, grind =] theorem isAdmissibleInt_iff {n k : ℕ} {a : Fin n → Fin k → ℤ} :
    IsAdmissibleInt a ↔
      (∀ i j, 0 ≤ a i j) ∧ Function.Injective (fun S : Finset (Fin n) ↦ ∑ i ∈ S, a i) := by
  rw [IsAdmissibleInt]

/-- Equivalence between `IsAdmissible` on `Fin n → Fin k → ℕ` and `IsAdmissibleInt` on the cast
sequence in `Fin n → Fin k → ℤ`. -/
theorem isAdmissible_iff_intCast {n k : ℕ} (a : Fin n → Fin k → ℕ) :
    IsAdmissible a ↔ IsAdmissibleInt (fun i j ↦ (a i j : ℤ)) := by
  rw [isAdmissible_iff, isAdmissibleInt_iff]
  refine ⟨fun ha ↦ ⟨fun _ _ ↦ Nat.cast_nonneg _, fun S T hST ↦ ha ?_⟩, fun ⟨_, ha⟩ S T hST ↦ ha ?_⟩
  · ext j; have hj := congrFun hST j
    simp only [Finset.sum_apply, ← Nat.cast_sum] at hj ⊢; exact Int.ofNat.inj hj
  · ext j; have hj := congrFun hST j
    simp only [Finset.sum_apply, ← Nat.cast_sum] at hj ⊢; exact congrArg Nat.cast hj

/-- Maximum coordinate $M(\Sigma) = \max_{i, j} (a_i)_j$ of `a : Fin n → Fin k → ℕ` (equal to `0`
when `n = 0` or `k = 0`). -/
def maxCoord {n k : ℕ} (a : Fin n → Fin k → ℕ) : ℕ :=
  Finset.univ.sup (fun p : Fin n × Fin k ↦ a p.1 p.2)

/-- Definitional equation for `maxCoord`. -/
theorem maxCoord_def {n k : ℕ} (a : Fin n → Fin k → ℕ) :
    maxCoord a = Finset.univ.sup (fun p : Fin n × Fin k ↦ a p.1 p.2) := by
  rw [maxCoord]

/-- Every coordinate `a i j` is bounded above by `maxCoord a`. -/
theorem coord_le_maxCoord {n k : ℕ} (a : Fin n → Fin k → ℕ) (i : Fin n) (j : Fin k) :
    a i j ≤ maxCoord a := by
  rw [maxCoord_def]
  exact Finset.le_sup (f := fun p : Fin n × Fin k ↦ a p.1 p.2) (Finset.mem_univ (i, j))

/-- Upper-bound characterization of `maxCoord a`. -/
@[simp, grind =] theorem maxCoord_le_iff {n k : ℕ} {a : Fin n → Fin k → ℕ} {m : ℕ} :
    maxCoord a ≤ m ↔ ∀ i j, a i j ≤ m := by simp [maxCoord_def, Prod.forall]

/-- When `1 ≤ n` and `1 ≤ k`, `maxCoord a` is attained at some pair of indices `(i, j)`. -/
theorem exists_coord_eq_maxCoord {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (a : Fin n → Fin k → ℕ) : ∃ i j, a i j = maxCoord a := by
  have hne : (Finset.univ : Finset (Fin n × Fin k)).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  obtain ⟨⟨i, j⟩, _, hij⟩ :=
    Finset.exists_mem_eq_sup Finset.univ hne (fun p : Fin n × Fin k ↦ a p.1 p.2)
  exact ⟨i, j, hij.symm.trans (maxCoord_def a).symm⟩

/-- Every admissible sequence of positive length in positive dimension has `1 ≤ maxCoord a`. -/
theorem one_le_maxCoord {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {a : Fin n → Fin k → ℕ}
    (ha : IsAdmissible a) : 1 ≤ maxCoord a := by
  obtain ⟨i, j, hij⟩ := exists_coord_eq_maxCoord hn hk a
  by_contra hlt
  have hzero : a i j = 0 := by omega
  refine ha.ne_zero i (funext fun j' ↦ ?_)
  have hle : a i j' ≤ a i j := (coord_le_maxCoord a i j').trans_eq hij.symm
  simp only [Pi.zero_apply]; omega

/-- Constructive admissible sequence distributing powers of `2` cyclically across the `k`
coordinate axes: for `1 ≤ k`, the `m`-th vector is `2 ^ (m / k)` on coordinate `m % k`. -/
def axisBinarySeq (k n : ℕ) : Fin n → Fin k → ℕ :=
  if hk : 1 ≤ k then fun m ↦ Pi.single ⟨m.val % k, Nat.mod_lt _ hk⟩ (2 ^ (m.val / k)) else 0

/-- Definitional equation for `axisBinarySeq`. -/
theorem axisBinarySeq_def (k n : ℕ) :
    axisBinarySeq k n =
      if hk : 1 ≤ k then fun m ↦ Pi.single ⟨m.val % k, Nat.mod_lt _ hk⟩ (2 ^ (m.val / k))
      else (0 : Fin n → Fin k → ℕ) := by
  rw [axisBinarySeq]

/-- Evaluation of `axisBinarySeq k n m` when `1 ≤ k`. -/
@[simp, grind =] theorem axisBinarySeq_of_one_le {k n : ℕ} (hk : 1 ≤ k) (m : Fin n) :
    axisBinarySeq k n m = Pi.single ⟨m.val % k, Nat.mod_lt _ hk⟩ (2 ^ (m.val / k)) := by
  simp [axisBinarySeq_def, hk]

/-- Coordinate evaluation of `axisBinarySeq k n` when `1 ≤ k`. -/
theorem axisBinarySeq_apply {k n : ℕ} (hk : 1 ≤ k) (m : Fin n) (j : Fin k) :
    axisBinarySeq k n m j = if m.val % k = j.val then 2 ^ (m.val / k) else 0 := by
  rw [axisBinarySeq_of_one_le hk, Pi.single_apply]; congr 1
  exact propext ⟨fun h ↦ by simp [h], fun h ↦ Fin.ext h.symm⟩

private lemma testBit_sum_two_pow (E : Finset ℕ) (q : ℕ) :
    (∑ x ∈ E, 2 ^ x).testBit q = decide (q ∈ E) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ← Nat.mem_bitIndices, ← List.mem_toFinset,
    Finset.toFinset_bitIndices_sum_two_pow]

private lemma testBit_sum_axisBinarySeq {k n : ℕ} (hk : 1 ≤ k) (S : Finset (Fin n))
    (m₀ : Fin n) :
    (∑ m ∈ S, axisBinarySeq k n m ⟨m₀.val % k, Nat.mod_lt _ hk⟩).testBit (m₀.val / k) =
      decide (m₀ ∈ S) := by
  let S₀ : Finset (Fin n) := S.filter (fun m ↦ m.val % k = m₀.val % k)
  have hinj : Set.InjOn (fun m : Fin n ↦ m.val / k) S₀ := by
    intro m₁ hm₁ m₂ hm₂ hdiv
    simp only [S₀, Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
    apply Fin.ext; dsimp only at hdiv
    rw [← Nat.div_add_mod m₁.val k, ← Nat.div_add_mod m₂.val k, hdiv, hm₁.2, hm₂.2]
  have hsum :
      ∑ m ∈ S, axisBinarySeq k n m ⟨m₀.val % k, Nat.mod_lt _ hk⟩ =
        ∑ q ∈ S₀.image (fun m ↦ m.val / k), 2 ^ q := by
    calc ∑ m ∈ S, axisBinarySeq k n m ⟨m₀.val % k, Nat.mod_lt _ hk⟩
        = ∑ m ∈ S, if m.val % k = m₀.val % k then 2 ^ (m.val / k) else 0 :=
          Finset.sum_congr rfl fun m _ ↦ by
            simpa using axisBinarySeq_apply hk m ⟨m₀.val % k, Nat.mod_lt _ hk⟩
      _ = ∑ m ∈ S₀, 2 ^ (m.val / k) := by rw [Finset.sum_filter]
      _ = ∑ q ∈ S₀.image (fun m ↦ m.val / k), 2 ^ q :=
          (Finset.sum_image (fun m₁ hm₁ m₂ hm₂ h ↦ hinj hm₁ hm₂ h)).symm
  rw [hsum, testBit_sum_two_pow, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff,
    Finset.mem_image]
  refine ⟨?_, fun hm₀ ↦ ⟨m₀, Finset.mem_filter.mpr ⟨hm₀, rfl⟩, rfl⟩⟩
  rintro ⟨m, hm, hdiv⟩
  obtain ⟨hmS, hmod⟩ := Finset.mem_filter.mp hm
  have hmeq : m = m₀ := Fin.ext (by
    rw [← Nat.div_add_mod m.val k, ← Nat.div_add_mod m₀.val k, hdiv, hmod])
  exact hmeq ▸ hmS

/-- For `1 ≤ k`, `axisBinarySeq k n` has all `2^n` subset sums distinct by uniqueness of binary
expansions along each coordinate axis. -/
theorem isAdmissible_axisBinarySeq {k n : ℕ} (hk : 1 ≤ k) :
    IsAdmissible (axisBinarySeq k n) := by
  intro S T hST
  ext m₀
  have hcoord :
      ∑ m ∈ S, axisBinarySeq k n m ⟨m₀.val % k, Nat.mod_lt _ hk⟩ =
        ∑ m ∈ T, axisBinarySeq k n m ⟨m₀.val % k, Nat.mod_lt _ hk⟩ := by
    simpa only [Finset.sum_apply] using congrFun hST ⟨m₀.val % k, Nat.mod_lt _ hk⟩
  have hbit := congrArg (fun x : ℕ ↦ x.testBit (m₀.val / k)) hcoord
  rw [testBit_sum_axisBinarySeq hk S m₀, testBit_sum_axisBinarySeq hk T m₀] at hbit
  simpa using hbit

/-- For `1 ≤ k` and `1 ≤ n`, the largest coordinate of `axisBinarySeq k n` is
`2 ^ ((n - 1) / k)`. -/
theorem maxCoord_axisBinarySeq {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    maxCoord (axisBinarySeq k n) = 2 ^ ((n - 1) / k) := by
  apply le_antisymm
  · rw [maxCoord_le_iff]; intro m j; rw [axisBinarySeq_apply hk]; split_ifs
    · exact Nat.pow_le_pow_right (by omega) (Nat.div_le_div_right (by omega))
    · exact Nat.zero_le _
  · let m₀ : Fin n := ⟨n - 1, by omega⟩
    let j₀ : Fin k := ⟨(n - 1) % k, Nat.mod_lt _ hk⟩
    have hval : axisBinarySeq k n m₀ j₀ = 2 ^ ((n - 1) / k) := by
      simp [axisBinarySeq_apply hk, m₀, j₀]
    exact hval ▸ coord_le_maxCoord (axisBinarySeq k n) m₀ j₀

/-- Minimum attainable largest coordinate $m_k(n) = \min_{\Sigma} M(\Sigma)$ over all admissible
sequences of length `n` in `ℕ^k`. -/
noncomputable def minMaxCoord (k n : ℕ) : ℕ :=
  sInf (maxCoord '' {a : Fin n → Fin k → ℕ | IsAdmissible a})

/-- Definitional equation for `minMaxCoord`. -/
theorem minMaxCoord_def (k n : ℕ) :
    minMaxCoord k n = sInf (maxCoord '' {a : Fin n → Fin k → ℕ | IsAdmissible a}) := by
  rw [minMaxCoord]

/-- For `1 ≤ k` and every `n`, the set of admissible sequences of length `n` in `ℕ^k` is
nonempty. -/
theorem nonempty_isAdmissible {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    {a : Fin n → Fin k → ℕ | IsAdmissible a}.Nonempty :=
  ⟨axisBinarySeq k n, isAdmissible_axisBinarySeq hk⟩

/-- For `1 ≤ k` and every `n`, there exists an admissible sequence attaining `minMaxCoord k n`. -/
theorem exists_isAdmissible_maxCoord_eq_minMaxCoord {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∃ a : Fin n → Fin k → ℕ, IsAdmissible a ∧ maxCoord a = minMaxCoord k n :=
  by simpa [minMaxCoord_def] using Nat.sInf_mem ((nonempty_isAdmissible hk n).image maxCoord)

/-- `minMaxCoord k n` is a lower bound on `maxCoord a` for every admissible sequence `a`. -/
theorem minMaxCoord_le_maxCoord {n k : ℕ} {a : Fin n → Fin k → ℕ} (ha : IsAdmissible a) :
    minMaxCoord k n ≤ maxCoord a := by
  rw [minMaxCoord_def]
  exact Nat.sInf_le ⟨a, ha, rfl⟩

/-- For `1 ≤ k` and `1 ≤ n`, `1 ≤ minMaxCoord k n`. -/
theorem one_le_minMaxCoord {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    1 ≤ minMaxCoord k n := by
  obtain ⟨a, ha, h_eq⟩ := exists_isAdmissible_maxCoord_eq_minMaxCoord hk n
  exact h_eq ▸ one_le_maxCoord hk hn ha

/-- Constructive integer upper bound `minMaxCoord k n ≤ 2 ^ ((n - 1) / k)` for `1 ≤ k` and
`1 ≤ n`. -/
theorem minMaxCoord_le_two_pow {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    minMaxCoord k n ≤ 2 ^ ((n - 1) / k) :=
  (minMaxCoord_le_maxCoord (isAdmissible_axisBinarySeq hk)).trans_eq
    (maxCoord_axisBinarySeq hk hn)

/-- Real-exponent ceiling form of the constructive upper bound:
`m_k(n) ≤ 2 ^ (⌈n / k⌉₊ - 1)` for `1 ≤ k` and `1 ≤ n`. -/
theorem minMaxCoord_le_two_rpow_ceil {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (minMaxCoord k n : ℝ) ≤ (2 : ℝ) ^ ((⌈(n : ℝ) / (k : ℝ)⌉₊ : ℝ) - 1) := by
  let q : ℕ := (n - 1) / k
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hkq_lt : k * q < n := by
    have hle : k * q ≤ n - 1 := Nat.mul_div_le (n - 1) k
    omega
  have hn_le : n ≤ k * (q + 1) := by
    have hlt : n - 1 < k * (q + 1) := by
      rw [mul_add, mul_one]
      have hdiv := Nat.div_add_mod (n - 1) k
      have hmod : (n - 1) % k < k := Nat.mod_lt _ hk
      dsimp only [q]; omega
    omega
  have hceil : ⌈(n : ℝ) / (k : ℝ)⌉₊ = q + 1 := by
    apply le_antisymm
    · rw [Nat.ceil_le, div_le_iff₀ hk_pos]
      simpa [Nat.cast_mul, Nat.cast_add, mul_comm] using
        (Nat.cast_le (α := ℝ)).mpr hn_le
    · refine Nat.lt_ceil.mpr ((lt_div_iff₀ hk_pos).mpr ?_)
      simpa [Nat.cast_mul, mul_comm] using (Nat.cast_lt (α := ℝ)).mpr hkq_lt
  have hrpow : (2 : ℝ) ^ ((⌈(n : ℝ) / (k : ℝ)⌉₊ : ℝ) - 1) = ((2 ^ q : ℕ) : ℝ) := by
    rw [hceil, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast, Nat.cast_pow,
      Nat.cast_ofNat]
  exact hrpow ▸ Nat.cast_le.mpr (minMaxCoord_le_two_pow hk hn)

/-- Scalar `k = 1` bridge: for `1 ≤ n`, `minMaxCoord 1 n` coincides with the minimum final entry
`s (n - 1)` over all strictly increasing positive integer sequences `s : Fin n → ℕ` with distinct
subset sums. -/
theorem minMaxCoord_one_eq_sInf_strictMono {n : ℕ} (hn : 1 ≤ n) :
    minMaxCoord 1 n =
      sInf ((fun s : Fin n → ℕ ↦ s ⟨n - 1, by omega⟩) ''
        {s : Fin n → ℕ | (∀ i, 0 < s i) ∧ StrictMono s ∧
          Function.Injective (fun S : Finset (Fin n) ↦ ∑ i ∈ S, s i)}) := by
  rw [minMaxCoord_def]
  congr 1; ext m; constructor
  · rintro ⟨a, ha, rfl⟩
    let f : Fin n → ℕ := fun i ↦ a i 0
    have hf_pos : ∀ i, 0 < f i := fun i ↦
      Nat.pos_of_ne_zero fun h0 ↦ ha.ne_zero i (funext fun j ↦ Subsingleton.elim j 0 ▸ h0)
    have hf_inj : Function.Injective f := fun i₁ i₂ h12 ↦
      ha.injective (funext fun j ↦ Subsingleton.elim j 0 ▸ h12)
    let σ : Equiv.Perm (Fin n) := Tuple.sort f
    let s : Fin n → ℕ := f ∘ σ
    have hs_mono : Monotone s := Tuple.monotone_sort f
    have hs_strict : StrictMono s := hs_mono.strictMono_of_injective (hf_inj.comp σ.injective)
    have hs_adm : Function.Injective (fun S : Finset (Fin n) ↦ ∑ i ∈ S, s i) := fun S T hST ↦ by
      refine Finset.map_injective σ.toEmbedding (ha ?_)
      ext j; rw [Subsingleton.elim j 0]
      simpa [s, f, Finset.sum_apply, Finset.sum_map] using hST
    refine ⟨s, ⟨fun i ↦ hf_pos (σ i), hs_strict, hs_adm⟩, le_antisymm ?_ ?_⟩
    · exact coord_le_maxCoord a (σ ⟨n - 1, by omega⟩) 0
    · rw [maxCoord_le_iff]; intro i j; rw [Subsingleton.elim j 0]
      have hval : a i 0 = s (σ.symm i) := by simp [s, f]
      exact hval ▸ hs_mono (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt (σ.symm i).isLt))
  · rintro ⟨s, ⟨_, hs_strict, hs_inj⟩, rfl⟩
    let a : Fin n → Fin 1 → ℕ := fun i _ ↦ s i
    have ha : IsAdmissible a := fun S T hST ↦
      hs_inj (by simpa [a, Finset.sum_apply] using congrFun hST 0)
    refine ⟨a, ha, le_antisymm ?_ (coord_le_maxCoord a ⟨n - 1, by omega⟩ 0)⟩
    rw [maxCoord_le_iff]; intro i _
    exact hs_strict.monotone (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt i.isLt))

/-! ### 2. Variance benchmark constant $D_{k,2}$ and Gaussian bound constant $C_k$ -/

/-- Asymptotic Euclidean variance-method constant
$D_{k,2} = \frac{2\Gamma(k/2 + 1)^{1/k}}{\sqrt{\pi(k+2)}}$. -/
noncomputable def varianceBenchmarkConst (k : ℕ) : ℝ :=
  2 * (Real.Gamma ((k : ℝ) / 2 + 1)) ^ (1 / (k : ℝ)) / Real.sqrt (Real.pi * ((k : ℝ) + 2))

/-- Definitional equation for `varianceBenchmarkConst`. -/
theorem varianceBenchmarkConst_def (k : ℕ) :
    varianceBenchmarkConst k =
      2 * (Real.Gamma ((k : ℝ) / 2 + 1)) ^ (1 / (k : ℝ)) /
        Real.sqrt (Real.pi * ((k : ℝ) + 2)) := by
  rw [varianceBenchmarkConst]

/-- For `1 ≤ k`, `varianceBenchmarkConst k` is strictly positive. -/
theorem varianceBenchmarkConst_pos {k : ℕ} (hk : 1 ≤ k) : 0 < varianceBenchmarkConst k := by
  rw [varianceBenchmarkConst_def]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have harg : 0 < (k : ℝ) / 2 + 1 := add_pos (half_pos hk_pos) zero_lt_one
  exact div_pos
    (mul_pos zero_lt_two (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos harg) _))
    (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (add_pos hk_pos zero_lt_two)))

/-- In dimension `k = 1`, the variance benchmark constant equals $1 / \sqrt{3}$. -/
theorem varianceBenchmarkConst_one : varianceBenchmarkConst 1 = 1 / Real.sqrt 3 := by
  rw [varianceBenchmarkConst_def]
  have h1 : ((1 : ℕ) : ℝ) / 2 + 1 = (1 : ℝ) / 2 + 1 := by norm_num
  have hgamma : Real.Gamma ((1 : ℝ) / 2 + 1) = Real.sqrt Real.pi / 2 := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  have hsqrt : Real.sqrt (Real.pi * (((1 : ℕ) : ℝ) + 2)) = Real.sqrt Real.pi * Real.sqrt 3 := by
    rw [show Real.pi * (((1 : ℕ) : ℝ) + 2) = Real.pi * 3 by norm_num,
      Real.sqrt_mul Real.pi_nonneg]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [h1, hgamma, hsqrt]
  simp only [Nat.cast_one, div_one, Real.rpow_one]
  field_simp [hpi_ne]

/-- Asymptotic Gaussian-comparison leading constant
$C_k = \sqrt{\frac{2k}{\pi}}\,\frac{(k+1)^{(k-1)/(2k)}}{\sqrt{\lfloor (k+1)^2/4\rfloor}}$. -/
noncomputable def gaussianBoundConst (k : ℕ) : ℝ :=
  Real.sqrt (2 * (k : ℝ) / Real.pi) * ((k : ℝ) + 1) ^ (((k : ℝ) - 1) / (2 * (k : ℝ))) /
    Real.sqrt (((k + 1) ^ 2 / 4 : ℕ) : ℝ)

/-- Definitional equation for `gaussianBoundConst`. -/
theorem gaussianBoundConst_def (k : ℕ) :
    gaussianBoundConst k =
      Real.sqrt (2 * (k : ℝ) / Real.pi) * ((k : ℝ) + 1) ^ (((k : ℝ) - 1) / (2 * (k : ℝ))) /
        Real.sqrt (((k + 1) ^ 2 / 4 : ℕ) : ℝ) := by
  rw [gaussianBoundConst]

/-- Natural-number division `(k + 1) ^ 2 / 4` cast to `ℝ` coincides with `⌊((k : ℝ) + 1) ^ 2 / 4⌋₊`
and `⌊((k : ℝ) + 1) ^ 2 / 4⌋` cast to `ℝ`. -/
theorem natCast_sq_add_one_div_four_eq_floor (k : ℕ) :
    (((k + 1) ^ 2 / 4 : ℕ) : ℝ) = (⌊((k : ℝ) + 1) ^ 2 / 4⌋₊ : ℝ) ∧
      (((k + 1) ^ 2 / 4 : ℕ) : ℝ) = (⌊((k : ℝ) + 1) ^ 2 / 4⌋ : ℝ) := by
  have hcast : ((k : ℝ) + 1) ^ 2 = (((k + 1) ^ 2 : ℕ) : ℝ) := by push_cast; ring
  have h4 : (((k + 1) ^ 2 : ℕ) : ℝ) / (4 : ℝ) = (((k + 1) ^ 2 : ℕ) : ℝ) / (4 : ℕ) := by norm_num
  refine ⟨?_, ?_⟩
  · rw [hcast, h4, Nat.floor_div_eq_div ((k + 1) ^ 2) 4]
  · have hint : ⌊(((k + 1) ^ 2 : ℕ) : ℝ) / (4 : ℕ)⌋ = (((k + 1) ^ 2 / 4 : ℕ) : ℤ) := by
      rw [Int.floor_div_natCast, Int.floor_natCast, Int.natCast_div]
    rw [hcast, h4, hint, Int.cast_natCast]

/-- Representation of `gaussianBoundConst k` using `⌊((k : ℝ) + 1) ^ 2 / 4⌋₊` and
`⌊((k : ℝ) + 1) ^ 2 / 4⌋`. -/
theorem gaussianBoundConst_eq_floor (k : ℕ) :
    gaussianBoundConst k =
      Real.sqrt (2 * (k : ℝ) / Real.pi) * ((k : ℝ) + 1) ^ (((k : ℝ) - 1) / (2 * (k : ℝ))) /
        Real.sqrt (⌊((k : ℝ) + 1) ^ 2 / 4⌋₊ : ℝ) ∧
    gaussianBoundConst k =
      Real.sqrt (2 * (k : ℝ) / Real.pi) * ((k : ℝ) + 1) ^ (((k : ℝ) - 1) / (2 * (k : ℝ))) /
        Real.sqrt (⌊((k : ℝ) + 1) ^ 2 / 4⌋ : ℝ) := by
  obtain ⟨h1, h2⟩ := natCast_sq_add_one_div_four_eq_floor k
  exact ⟨by rw [gaussianBoundConst_def, h1], by rw [gaussianBoundConst_def, h2]⟩

/-- For `1 ≤ k`, `gaussianBoundConst k` is strictly positive. -/
theorem gaussianBoundConst_pos {k : ℕ} (hk : 1 ≤ k) : 0 < gaussianBoundConst k := by
  rw [gaussianBoundConst_def]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hdiv : 1 ≤ (k + 1) ^ 2 / 4 := Nat.div_pos (by nlinarith) (by omega)
  exact div_pos
    (mul_pos (Real.sqrt_pos.mpr (div_pos (mul_pos zero_lt_two hk_pos) Real.pi_pos))
      (Real.rpow_pos_of_pos (add_pos hk_pos zero_lt_one) _))
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hdiv))

/-- In dimension `k = 1`, `gaussianBoundConst 1 = √(2 / π)`. -/
theorem gaussianBoundConst_one : gaussianBoundConst 1 = Real.sqrt (2 / Real.pi) := by
  rw [gaussianBoundConst_def]; norm_num

/-- In dimension `k = 2`, `gaussianBoundConst 2 = √(2 * √3 / π)`. -/
theorem gaussianBoundConst_two :
    gaussianBoundConst 2 = Real.sqrt (2 * Real.sqrt 3 / Real.pi) := by
  refine (sq_eq_sq₀ (gaussianBoundConst_pos (by omega)).le (Real.sqrt_nonneg _)).mp ?_
  rw [Real.sq_sqrt (by positivity), gaussianBoundConst_def, div_pow, mul_pow]
  have hrpow :
      ((((2 : ℕ) : ℝ) + 1) ^ ((((2 : ℕ) : ℝ) - 1) / (2 * ((2 : ℕ) : ℝ)))) ^ 2 = Real.sqrt 3 := by
    rw [show (((2 : ℕ) : ℝ) - 1) / (2 * ((2 : ℕ) : ℝ)) = (1 : ℝ) / 4 by norm_num,
      show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
    norm_num
  rw [Real.sq_sqrt (by positivity), show (((2 + 1) ^ 2 / 4 : ℕ) : ℝ) = 2 by norm_num,
    Real.sq_sqrt (by positivity), hrpow]
  push_cast; ring

/-! ### 3. Centred and normalised subset-sum model -/

/-- Canonical embedding of an integer vector `v : Fin k → ℕ` into `EuclideanSpace ℝ (Fin k)`. -/
noncomputable def toEuclidean {k : ℕ} (v : Fin k → ℕ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun j ↦ (v j : ℝ))

/-- Definitional equation for `toEuclidean`. -/
theorem toEuclidean_def {k : ℕ} (v : Fin k → ℕ) :
    toEuclidean v = WithLp.toLp 2 (fun j ↦ (v j : ℝ)) := by
  rw [toEuclidean]

/-- Coordinate evaluation of `toEuclidean v`. -/
@[simp, grind =] theorem toEuclidean_apply {k : ℕ} (v : Fin k → ℕ) (j : Fin k) :
    (toEuclidean v) j = (v j : ℝ) := by
  rw [toEuclidean]

/-- Underlying function `(toEuclidean v).ofLp` of `toEuclidean v`. -/
@[simp, grind =] theorem ofLp_toEuclidean {k : ℕ} (v : Fin k → ℕ) :
    (toEuclidean v).ofLp = fun j ↦ (v j : ℝ) := by
  rw [toEuclidean]

/-- `toEuclidean` maps `0` to `0`. -/
@[simp, grind =] theorem toEuclidean_zero {k : ℕ} : toEuclidean (0 : Fin k → ℕ) = 0 := by
  ext j; simp

/-- `toEuclidean` preserves pointwise addition of vectors in `ℕ^k`. -/
theorem toEuclidean_add {k : ℕ} (u v : Fin k → ℕ) :
    toEuclidean (u + v) = toEuclidean u + toEuclidean v := by ext j; simp

/-- `toEuclidean` commutes with finite sums over `Finset (Fin n)`. -/
theorem toEuclidean_sum {n k : ℕ} (S : Finset (Fin n)) (a : Fin n → Fin k → ℕ) :
    toEuclidean (∑ i ∈ S, a i) = ∑ i ∈ S, toEuclidean (a i) := by ext j; simp [Finset.sum_apply]

/-- `toEuclidean` is injective on `Fin k → ℕ`. -/
theorem toEuclidean_injective {k : ℕ} : Function.Injective (@toEuclidean k) := fun _ _ huv ↦
  funext fun j ↦ by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin k) ↦ x j) huv

/-- Signed subset-membership indicator `r_i(S) ∈ {-1, 1}`, equal to `1` if `i ∈ S` and `-1`
otherwise. -/
def signIndicator {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ S then 1 else -1

/-- Definitional equation for `signIndicator`. -/
theorem signIndicator_def {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    signIndicator S i = if i ∈ S then 1 else -1 := by
  rw [signIndicator]

/-- `signIndicator S i = 1` when `i ∈ S`. -/
@[simp, grind =] theorem signIndicator_of_mem {n : ℕ} {S : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ S) : signIndicator S i = 1 := by simp [signIndicator_def, hi]

/-- `signIndicator S i = -1` when `i ∉ S`. -/
@[simp, grind =] theorem signIndicator_of_notMem {n : ℕ} {S : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ S) : signIndicator S i = -1 := by simp [signIndicator_def, hi]

/-- Every signed subset indicator squares to `1`. -/
@[simp, grind =] theorem signIndicator_sq {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    signIndicator S i ^ 2 = 1 := by by_cases hi : i ∈ S <;> simp [hi]

/-- Centred subset sum $X(S) = \frac{1}{2}\sum_{i=1}^n r_i(S) a_i$ in `EuclideanSpace ℝ (Fin k)`. -/
noncomputable def centeredSubsetSum {n k : ℕ} (a : Fin n → Fin k → ℕ) (S : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin k) :=
  (1 / 2 : ℝ) • ∑ i : Fin n, signIndicator S i • toEuclidean (a i)

/-- Definitional equation for `centeredSubsetSum`. -/
theorem centeredSubsetSum_def {n k : ℕ} (a : Fin n → Fin k → ℕ) (S : Finset (Fin n)) :
    centeredSubsetSum a S = (1 / 2 : ℝ) • ∑ i : Fin n, signIndicator S i • toEuclidean (a i) := by
  rw [centeredSubsetSum]

/-- Coordinate evaluation of `centeredSubsetSum a S`. -/
@[simp, grind =] theorem centeredSubsetSum_apply {n k : ℕ} (a : Fin n → Fin k → ℕ)
    (S : Finset (Fin n)) (j : Fin k) :
    (centeredSubsetSum a S) j = (1 / 2 : ℝ) * ∑ i : Fin n, signIndicator S i * (a i j : ℝ) := by
  simp [centeredSubsetSum_def, PiLp.smul_apply]

/-- Subset-sum shifting identity $X(S) = \sum_{i \in S} a_i - \frac{1}{2}\sum_{i=1}^n a_i$. -/
theorem centeredSubsetSum_eq_sub_half_sum {n k : ℕ} (a : Fin n → Fin k → ℕ)
    (S : Finset (Fin n)) :
    centeredSubsetSum a S =
      (∑ i ∈ S, toEuclidean (a i)) - (1 / 2 : ℝ) • ∑ i : Fin n, toEuclidean (a i) := by
  ext j; simp only [centeredSubsetSum_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have hsum :
      (1 / 2 : ℝ) * ∑ i : Fin n, signIndicator S i * (a i j : ℝ) =
        ∑ i : Fin n, ((if i ∈ S then (a i j : ℝ) else 0) - (1 / 2 : ℝ) * (a i j : ℝ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ S
    · simp only [signIndicator_of_mem hi, hi, ↓reduceIte]; ring
    · simp [hi]
  have hfilter : ∑ i : Fin n, (if i ∈ S then (a i j : ℝ) else 0) = ∑ i ∈ S, (a i j : ℝ) := by
    rw [← Finset.sum_filter]; congr 1; ext i; simp
  rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum, hfilter]; simp

/-- For an admissible sequence `a`, all `2^n` centred subset sums `centeredSubsetSum a S` are
distinct. -/
theorem centeredSubsetSum_injective {n k : ℕ} {a : Fin n → Fin k → ℕ} (ha : IsAdmissible a) :
    Function.Injective (centeredSubsetSum a) := fun _ _ hST ↦ by
  rw [centeredSubsetSum_eq_sub_half_sum, centeredSubsetSum_eq_sub_half_sum, sub_left_inj,
    ← toEuclidean_sum, ← toEuclidean_sum] at hST
  exact ha (toEuclidean_injective hST)

/-- Every centred subset sum `centeredSubsetSum a S` lies in the sequence-dependent lattice
translate $\mathbb Z^k - \frac{1}{2}\sum_{i=1}^n a_i$. -/
theorem exists_int_centeredSubsetSum_apply {n k : ℕ} (a : Fin n → Fin k → ℕ)
    (S : Finset (Fin n)) :
    ∃ z : Fin k → ℤ, ∀ j,
      (centeredSubsetSum a S) j = (z j : ℝ) + (-(1 / 2 : ℝ) * ∑ i : Fin n, (a i j : ℝ)) := by
  refine ⟨fun j ↦ ∑ i ∈ S, (a i j : ℤ), fun j ↦ ?_⟩
  have hj :=
    congrArg (fun x : EuclideanSpace ℝ (Fin k) ↦ x j) (centeredSubsetSum_eq_sub_half_sum a S)
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ← toEuclidean_sum, toEuclidean_apply,
    Finset.sum_apply, Nat.cast_sum] at hj
  rw [hj, Int.cast_sum]; simp only [Int.cast_natCast]; ring

/-- Unit-cube rescaled vector $u_i = a_i / M(\Sigma)$ in `EuclideanSpace ℝ (Fin k)`. -/
noncomputable def normalisedVec {n k : ℕ} (a : Fin n → Fin k → ℕ) (i : Fin n) :
    EuclideanSpace ℝ (Fin k) := ((maxCoord a : ℝ)⁻¹) • toEuclidean (a i)

/-- Definitional equation for `normalisedVec`. -/
theorem normalisedVec_def {n k : ℕ} (a : Fin n → Fin k → ℕ) (i : Fin n) :
    normalisedVec a i = ((maxCoord a : ℝ)⁻¹) • toEuclidean (a i) := by
  rw [normalisedVec]

/-- Coordinate evaluation of `normalisedVec a i`. -/
@[simp, grind =] theorem normalisedVec_apply {n k : ℕ} (a : Fin n → Fin k → ℕ) (i : Fin n)
    (j : Fin k) : (normalisedVec a i) j = (maxCoord a : ℝ)⁻¹ * (a i j : ℝ) := by
  simp [normalisedVec_def, PiLp.smul_apply]

/-- Normalised signed subset sum $Y(S) = \frac{1}{\sqrt{n}}\sum_{i=1}^n r_i(S) u_i$. -/
noncomputable def normalisedSubsetSum {n k : ℕ} (a : Fin n → Fin k → ℕ) (S : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin k) :=
  ((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n, signIndicator S i • normalisedVec a i

/-- Definitional equation for `normalisedSubsetSum`. -/
theorem normalisedSubsetSum_def {n k : ℕ} (a : Fin n → Fin k → ℕ) (S : Finset (Fin n)) :
    normalisedSubsetSum a S =
      ((Real.sqrt (n : ℝ))⁻¹) • ∑ i : Fin n, signIndicator S i • normalisedVec a i := by
  rw [normalisedSubsetSum]

/-- Coordinate evaluation of `normalisedSubsetSum a S`. -/
@[simp, grind =] theorem normalisedSubsetSum_apply {n k : ℕ} (a : Fin n → Fin k → ℕ)
    (S : Finset (Fin n)) (j : Fin k) :
    (normalisedSubsetSum a S) j =
      (Real.sqrt (n : ℝ))⁻¹ *
        ∑ i : Fin n, signIndicator S i * ((maxCoord a : ℝ)⁻¹ * (a i j : ℝ)) := by
  simp [normalisedSubsetSum_def, PiLp.smul_apply]

/-- Relation $Y(S) = \frac{2}{M(\Sigma)\sqrt{n}} X(S)$ between the normalised and centred subset
sums when `1 ≤ maxCoord a` and `1 ≤ n`. -/
theorem normalisedSubsetSum_eq_two_mul_div {n k : ℕ} {a : Fin n → Fin k → ℕ}
    (hM : 1 ≤ maxCoord a) (hn : 1 ≤ n) (S : Finset (Fin n)) :
    normalisedSubsetSum a S =
      (2 / ((maxCoord a : ℝ) * Real.sqrt (n : ℝ))) • centeredSubsetSum a S := by
  have hM_ne : (maxCoord a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  have hscalar : (Real.sqrt (n : ℝ))⁻¹ * (maxCoord a : ℝ)⁻¹ =
      (2 / ((maxCoord a : ℝ) * Real.sqrt (n : ℝ))) * (1 / 2) := by
    rw [eq_comm, mul_comm (2 / _), ← mul_div_assoc, eq_comm,
      eq_div_iff (mul_ne_zero hM_ne hs_ne)]
    calc (Real.sqrt (n : ℝ))⁻¹ * (maxCoord a : ℝ)⁻¹ * ((maxCoord a : ℝ) * Real.sqrt (n : ℝ))
        = ((maxCoord a : ℝ)⁻¹ * (maxCoord a : ℝ)) *
            ((Real.sqrt (n : ℝ))⁻¹ * Real.sqrt (n : ℝ)) := by ring
      _ = 1 * 1 := by rw [inv_mul_cancel₀ hM_ne, inv_mul_cancel₀ hs_ne]
      _ = (1 / 2 : ℝ) * 2 := by norm_num
  ext j
  simp only [normalisedSubsetSum_apply, PiLp.smul_apply, centeredSubsetSum_apply, smul_eq_mul]
  calc (Real.sqrt (n : ℝ))⁻¹ *
        ∑ i : Fin n, signIndicator S i * ((maxCoord a : ℝ)⁻¹ * (a i j : ℝ))
      = (Real.sqrt (n : ℝ))⁻¹ * (maxCoord a : ℝ)⁻¹ *
          ∑ i : Fin n, signIndicator S i * (a i j : ℝ) := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 2 / ((maxCoord a : ℝ) * Real.sqrt (n : ℝ)) *
          (1 / 2 * ∑ i : Fin n, signIndicator S i * (a i j : ℝ)) := by rw [hscalar, mul_assoc]

/-- Lattice spacing parameter $h = \frac{2}{M(\Sigma)\sqrt{n}}$ of the normalised subset sums. -/
noncomputable def latticeSpacing {n k : ℕ} (a : Fin n → Fin k → ℕ) : ℝ :=
  2 / ((maxCoord a : ℝ) * Real.sqrt (n : ℝ))

/-- Definitional equation for `latticeSpacing`. -/
theorem latticeSpacing_def {n k : ℕ} (a : Fin n → Fin k → ℕ) :
    latticeSpacing a = 2 / ((maxCoord a : ℝ) * Real.sqrt (n : ℝ)) := by
  rw [latticeSpacing]

/-- When `1 ≤ maxCoord a` and `1 ≤ n`, `latticeSpacing a` is strictly positive. -/
theorem latticeSpacing_pos {n k : ℕ} {a : Fin n → Fin k → ℕ} (hM : 1 ≤ maxCoord a)
    (hn : 1 ≤ n) : 0 < latticeSpacing a := by
  rw [latticeSpacing_def]
  exact div_pos zero_lt_two
    (mul_pos (Nat.cast_pos.mpr hM) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)))

/-- Scaling identity `normalisedSubsetSum a S = latticeSpacing a • centeredSubsetSum a S`. -/
theorem normalisedSubsetSum_eq_latticeSpacing_smul {n k : ℕ} {a : Fin n → Fin k → ℕ}
    (hM : 1 ≤ maxCoord a) (hn : 1 ≤ n) (S : Finset (Fin n)) :
    normalisedSubsetSum a S = latticeSpacing a • centeredSubsetSum a S := by
  rw [latticeSpacing_def]
  exact normalisedSubsetSum_eq_two_mul_div hM hn S

/-- All normalised subset sums lie in a single scaled lattice translate $h(\mathbb Z^k + \theta)$
with $h = \mathrm{latticeSpacing}(a)$. -/
theorem exists_theta_normalisedSubsetSum_mem_lattice {n k : ℕ} {a : Fin n → Fin k → ℕ}
    (hM : 1 ≤ maxCoord a) (hn : 1 ≤ n) :
    ∃ θ : Fin k → ℝ, ∀ S : Finset (Fin n), ∃ z : Fin k → ℤ, ∀ j : Fin k,
      (normalisedSubsetSum a S) j = latticeSpacing a * ((z j : ℝ) + θ j) := by
  refine ⟨fun j ↦ -(1 / 2 : ℝ) * ∑ i : Fin n, (a i j : ℝ), fun S ↦ ?_⟩
  obtain ⟨z, hz⟩ := exists_int_centeredSubsetSum_apply a S
  exact ⟨z, fun j ↦ by
    rw [normalisedSubsetSum_eq_latticeSpacing_smul hM hn S, PiLp.smul_apply, smul_eq_mul, hz j]⟩

/-- For an admissible sequence with `1 ≤ k` and `1 ≤ n`, all `2^n` normalised subset sums
`normalisedSubsetSum a S` are distinct. -/
theorem normalisedSubsetSum_injective {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {a : Fin n → Fin k → ℕ} (ha : IsAdmissible a) :
    Function.Injective (normalisedSubsetSum a) := by
  have hM : 1 ≤ maxCoord a := one_le_maxCoord hk hn ha
  have hh : latticeSpacing a ≠ 0 := (latticeSpacing_pos hM hn).ne'
  intro S T hST
  rw [normalisedSubsetSum_eq_latticeSpacing_smul hM hn S,
    normalisedSubsetSum_eq_latticeSpacing_smul hM hn T] at hST
  exact centeredSubsetSum_injective ha (smul_right_injective _ hh hST)

/-- Gaussian-kernel expectation $Q_t = \mathbb E e^{-t Y^{\mathsf T} A Y}$ under uniform random
subsets $S \subseteq \{0, \dots, n-1\}$. -/
noncomputable def gaussianKernelExpectation {n k : ℕ} (a : Fin n → Fin k → ℕ)
    (A : Matrix (Fin k) (Fin k) ℝ) (t : ℝ) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ S : Finset (Fin n),
    Real.exp (-t * ((normalisedSubsetSum a S).ofLp ⬝ᵥ (A *ᵥ (normalisedSubsetSum a S).ofLp)))

/-- Definitional equation for `gaussianKernelExpectation`. -/
theorem gaussianKernelExpectation_def {n k : ℕ} (a : Fin n → Fin k → ℕ)
    (A : Matrix (Fin k) (Fin k) ℝ) (t : ℝ) :
    gaussianKernelExpectation a A t = ((2 : ℝ) ^ n)⁻¹ * ∑ S : Finset (Fin n),
      Real.exp (-t * ((normalisedSubsetSum a S).ofLp ⬝ᵥ
        (A *ᵥ (normalisedSubsetSum a S).ofLp))) := by
  rw [gaussianKernelExpectation]

/-- `gaussianKernelExpectation a A t` is strictly positive for all `a`, `A`, and `t`. -/
theorem gaussianKernelExpectation_pos {n k : ℕ} (a : Fin n → Fin k → ℕ)
    (A : Matrix (Fin k) (Fin k) ℝ) (t : ℝ) : 0 < gaussianKernelExpectation a A t := by
  rw [gaussianKernelExpectation_def]
  exact mul_pos (inv_pos.mpr (pow_pos zero_lt_two n))
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)

/-! ### 4. General quadratic-form constants and optimal matrix $H$ -/

/-- The standard unit cube $[0, 1]^k$ inside `EuclideanSpace ℝ (Fin k)`. -/
def unitCube (k : ℕ) : Set (EuclideanSpace ℝ (Fin k)) := {u | ∀ j, u j ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional equation for `unitCube`. -/
theorem unitCube_def (k : ℕ) : unitCube k = {u | ∀ j, u j ∈ Set.Icc (0 : ℝ) 1} := by
  rw [unitCube]

/-- Membership characterization for `unitCube k`. -/
@[simp, grind =] theorem mem_unitCube {k : ℕ} {u : EuclideanSpace ℝ (Fin k)} :
    u ∈ unitCube k ↔ ∀ j, u j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [unitCube_def]; rfl

/-- When `1 ≤ maxCoord a`, every normalised vector `normalisedVec a i` lies in `unitCube k`. -/
theorem normalisedVec_mem_unitCube {n k : ℕ} {a : Fin n → Fin k → ℕ} (hM : 1 ≤ maxCoord a)
    (i : Fin n) : normalisedVec a i ∈ unitCube k := by
  rw [mem_unitCube]
  intro j
  have hM_pos : 0 < (maxCoord a : ℝ) := Nat.cast_pos.mpr hM
  refine ⟨mul_nonneg (inv_nonneg.mpr hM_pos.le) (Nat.cast_nonneg _), ?_⟩
  rw [normalisedVec_apply, inv_mul_le_iff₀ hM_pos, mul_one]
  exact Nat.cast_le.mpr (coord_le_maxCoord a i j)

/-- `unitCube k` is compact in `EuclideanSpace ℝ (Fin k)`. -/
theorem isCompact_unitCube (k : ℕ) : IsCompact (unitCube k) := by
  have heq : unitCube k = (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm ''
      (Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1) := by
    ext u; rw [mem_unitCube]
    exact ⟨fun hu ↦ ⟨u.ofLp, fun j _ ↦ hu j, rfl⟩, fun ⟨_, hv, h⟩ j ↦ h ▸ hv j (Set.mem_univ j)⟩
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm.continuous

/-- `unitCube k` is nonempty (`0 ∈ unitCube k`). -/
theorem nonempty_unitCube (k : ℕ) : (unitCube k).Nonempty :=
  ⟨0, (mem_unitCube).mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩

/-- Maximum value $b_A = \sup_{u \in [0, 1]^k} u^{\mathsf T} A u$ of the quadratic form associated
to `A` over `unitCube k`. -/
noncomputable def cubeQuadMax {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  sSup ((fun u : EuclideanSpace ℝ (Fin k) ↦ u.ofLp ⬝ᵥ (A *ᵥ u.ofLp)) '' unitCube k)

/-- Definitional equation for `cubeQuadMax`. -/
theorem cubeQuadMax_def {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    cubeQuadMax A =
      sSup ((fun u : EuclideanSpace ℝ (Fin k) ↦ u.ofLp ⬝ᵥ (A *ᵥ u.ofLp)) '' unitCube k) := by
  rw [cubeQuadMax]

private lemma continuous_quadForm_euclidean {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    Continuous (fun u : EuclideanSpace ℝ (Fin k) ↦ u.ofLp ⬝ᵥ (A *ᵥ u.ofLp)) := by
  rw [show (fun u : EuclideanSpace ℝ (Fin k) ↦ u.ofLp ⬝ᵥ (A *ᵥ u.ofLp)) =
      fun u ↦ ∑ i : Fin k, u i * ∑ j : Fin k, A i j * u j by
    ext u; simp [dotProduct, Matrix.mulVec]]
  fun_prop

/-- The image of `unitCube k` under `u ↦ u^{\mathsf T} A u` is bounded above. -/
theorem bddAbove_quadForm_unitCube {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    BddAbove ((fun u : EuclideanSpace ℝ (Fin k) ↦ u.ofLp ⬝ᵥ (A *ᵥ u.ofLp)) '' unitCube k) :=
  ((isCompact_unitCube k).image (continuous_quadForm_euclidean A)).bddAbove

/-- `cubeQuadMax A` is attained at some point `u ∈ unitCube k`. -/
theorem exists_mem_unitCube_eq_cubeQuadMax {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    ∃ u ∈ unitCube k, u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) = cubeQuadMax A := by
  have hcomp := (isCompact_unitCube k).image (continuous_quadForm_euclidean A)
  have hne :=
    (nonempty_unitCube k).image (fun u : EuclideanSpace ℝ (Fin k) ↦ u.ofLp ⬝ᵥ (A *ᵥ u.ofLp))
  simpa [cubeQuadMax_def] using hcomp.sSup_mem hne

/-- Pointwise bound `u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) ≤ cubeQuadMax A` for every `u ∈ unitCube k`. -/
theorem quadForm_le_cubeQuadMax {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    {u : EuclideanSpace ℝ (Fin k)} (hu : u ∈ unitCube k) :
    u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) ≤ cubeQuadMax A := by
  rw [cubeQuadMax_def]
  exact le_csSup (bddAbove_quadForm_unitCube A) ⟨u, hu, rfl⟩

/-- Upper-bound characterization of `cubeQuadMax A` over `unitCube k`. -/
theorem cubeQuadMax_le_iff {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} {c : ℝ} :
    cubeQuadMax A ≤ c ↔ ∀ u ∈ unitCube k, u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) ≤ c := by
  rw [cubeQuadMax_def, csSup_le_iff (bddAbove_quadForm_unitCube A) ((nonempty_unitCube k).image _),
    Set.forall_mem_image]

/-- For `1 ≤ k` and positive definite `A`, `cubeQuadMax A` is strictly positive. -/
theorem cubeQuadMax_pos {k : ℕ} (hk : 1 ≤ k) {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) :
    0 < cubeQuadMax A := by
  let j₀ : Fin k := ⟨0, hk⟩
  let e₀ : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (Pi.single j₀ 1)
  have he₀_mem : e₀ ∈ unitCube k := by
    rw [mem_unitCube]; intro j; by_cases hj : j = j₀ <;> simp [e₀, hj]
  have he₀_ne : e₀.ofLp ≠ 0 := fun h0 ↦ by simpa [e₀] using congrFun h0 j₀
  have hpos : 0 < e₀.ofLp ⬝ᵥ (A *ᵥ e₀.ofLp) := by simpa using hA.dotProduct_mulVec_pos he₀_ne
  exact hpos.trans_le (quadForm_le_cubeQuadMax A he₀_mem)

/-- For the identity matrix `1 : Matrix (Fin k) (Fin k) ℝ`, `cubeQuadMax 1 = k`. -/
@[simp, grind =] theorem cubeQuadMax_one (k : ℕ) :
    cubeQuadMax (1 : Matrix (Fin k) (Fin k) ℝ) = (k : ℝ) := by
  apply le_antisymm
  · rw [cubeQuadMax_le_iff]; intro u hu; rw [mem_unitCube] at hu; rw [Matrix.one_mulVec, dotProduct]
    calc ∑ j : Fin k, u j * u j
        ≤ ∑ _j : Fin k, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ by obtain ⟨h0, h1⟩ := hu j; nlinarith
      _ = (k : ℝ) := by simp
  · let ones : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun _ : Fin k ↦ (1 : ℝ))
    have hval : ones.ofLp ⬝ᵥ ((1 : Matrix (Fin k) (Fin k) ℝ) *ᵥ ones.ofLp) = (k : ℝ) := by
      simp [ones, dotProduct]
    exact hval ▸ quadForm_le_cubeQuadMax (1 : Matrix (Fin k) (Fin k) ℝ)
      ((mem_unitCube).mpr fun _ ↦ ⟨zero_le_one, le_rfl⟩)

/-- General quadratic-form constant
$C(A) = \sqrt{\frac{2k}{\pi}}\,\frac{(\det A)^{1/(2k)}}{\sqrt{b_A}}$. -/
noncomputable def quadFormConst {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  Real.sqrt (2 * (k : ℝ) / Real.pi) * A.det ^ (1 / (2 * (k : ℝ))) / Real.sqrt (cubeQuadMax A)

/-- Definitional equation for `quadFormConst`. -/
theorem quadFormConst_def {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    quadFormConst A =
      Real.sqrt (2 * (k : ℝ) / Real.pi) * A.det ^ (1 / (2 * (k : ℝ))) /
        Real.sqrt (cubeQuadMax A) := by
  rw [quadFormConst]

/-- For `1 ≤ k` and positive definite `A`, `quadFormConst A` is strictly positive. -/
theorem quadFormConst_pos {k : ℕ} (hk : 1 ≤ k) {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) :
    0 < quadFormConst A := by
  rw [quadFormConst_def]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  exact div_pos
    (mul_pos (Real.sqrt_pos.mpr (div_pos (mul_pos zero_lt_two hk_pos) Real.pi_pos))
      (Real.rpow_pos_of_pos hA.det_pos _))
    (Real.sqrt_pos.mpr (cubeQuadMax_pos hk hA))

/-- For `1 ≤ k`, evaluating `quadFormConst` at the identity matrix `I_k` yields the scalar
Gaussian constant `gaussianBoundConst 1 = √(2 / π)`. -/
theorem quadFormConst_one {k : ℕ} (hk : 1 ≤ k) :
    quadFormConst (1 : Matrix (Fin k) (Fin k) ℝ) = gaussianBoundConst 1 := by
  rw [quadFormConst_def, Matrix.det_one, Real.one_rpow, mul_one, cubeQuadMax_one,
    gaussianBoundConst_one, show 2 * (k : ℝ) / Real.pi = (2 / Real.pi) * (k : ℝ) by ring,
    Real.sqrt_mul (by positivity),
    mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)).ne']

/-- Optimal permutation-invariant matrix
$H = I_k - \frac{1}{k+1}\mathbf{1}\mathbf{1}^{\mathsf T}$. -/
noncomputable def optimalMatrix (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  1 - (((k : ℝ) + 1)⁻¹) • Matrix.of (fun _ _ ↦ (1 : ℝ))

/-- Definitional equation for `optimalMatrix`. -/
theorem optimalMatrix_def (k : ℕ) :
    optimalMatrix k = 1 - (((k : ℝ) + 1)⁻¹) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  rw [optimalMatrix]

/-- Entrywise evaluation of `optimalMatrix k`. -/
@[simp, grind =] theorem optimalMatrix_apply (k : ℕ) (i j : Fin k) :
    optimalMatrix k i j = (if i = j then 1 else 0) - ((k : ℝ) + 1)⁻¹ := by
  simp [optimalMatrix_def, Matrix.one_apply]

/-- Explicit quadratic-form identity
$x^{\mathsf T} H x = \sum_{j=1}^k x_j^2 - \frac{1}{k+1}\left(\sum_{j=1}^k x_j\right)^2$. -/
theorem quadForm_optimalMatrix {k : ℕ} (x : Fin k → ℝ) :
    x ⬝ᵥ (optimalMatrix k *ᵥ x) =
      (∑ j : Fin k, x j ^ 2) - ((k : ℝ) + 1)⁻¹ * (∑ j : Fin k, x j) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, optimalMatrix_apply, sub_mul, Finset.sum_sub_distrib,
    mul_sub]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [ite_mul, sq]
  · simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]; ring

/-- `optimalMatrix k` is symmetric. -/
theorem optimalMatrix_isSymm (k : ℕ) : (optimalMatrix k).IsSymm := by
  ext i j; simp [optimalMatrix_apply, eq_comm]

/-- `optimalMatrix k` is Hermitian. -/
theorem optimalMatrix_isHermitian (k : ℕ) : (optimalMatrix k).IsHermitian := by
  simpa [Matrix.isHermitian_iff_isSymm] using optimalMatrix_isSymm k

/-- `optimalMatrix k` is positive definite for every `k : ℕ`. -/
theorem optimalMatrix_posDef (k : ℕ) : (optimalMatrix k).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (optimalMatrix_isHermitian k) fun x hx ↦ ?_
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx
  have hsq_pos : 0 < ∑ j : Fin k, x j ^ 2 :=
    Finset.sum_pos' (fun j _ ↦ sq_nonneg (x j)) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩
  have hcs : (∑ j : Fin k, x j) ^ 2 ≤ (k : ℝ) * ∑ j : Fin k, x j ^ 2 := by
    simpa [mul_comm] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k)) x (fun _ ↦ (1 : ℝ))
  have hdiv : ((k : ℝ) + 1)⁻¹ * (∑ j : Fin k, x j) ^ 2 < ∑ j : Fin k, x j ^ 2 :=
    (inv_mul_lt_iff₀ (by positivity)).mpr (by nlinarith)
  change 0 < x ⬝ᵥ (optimalMatrix k *ᵥ x)
  rw [quadForm_optimalMatrix]; linarith

/-- Determinant formula $\det H = \frac{1}{k+1}$. -/
theorem det_optimalMatrix (k : ℕ) : (optimalMatrix k).det = 1 / ((k : ℝ) + 1) := by
  let u : Fin k → ℝ := fun _ ↦ -(((k : ℝ) + 1)⁻¹)
  let v : Fin k → ℝ := fun _ ↦ 1
  have hmat : optimalMatrix k = (1 : Matrix (Fin k) (Fin k) ℝ) + Matrix.vecMulVec u v := by
    ext i j; simp [optimalMatrix_apply, Matrix.one_apply, Matrix.vecMulVec_apply, u, v,
      sub_eq_add_neg]
  rw [hmat, Matrix.det_add_vecMulVec isUnit_one u v]
  simp only [Matrix.det_one, inv_one, Matrix.one_mulVec, one_mul, dotProduct, u, v,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk1_ne]; ring

private lemma sum_comp_update_erase {k : ℕ} (f : ℝ → ℝ) (u : Fin k → ℝ) (i : Fin k) (b : ℝ) :
    ∑ j : Fin k, f (Function.update u i b j) = f b + ∑ j ∈ Finset.univ.erase i, f (u j) := by
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ f (Function.update u i b j)) (Finset.mem_univ i)]
  simp only [Function.update_self, add_right_inj]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private lemma quadForm_optimalMatrix_round_coord {k : ℕ} (hk : 1 ≤ k) {u : Fin k → ℝ}
    (hu : ∀ j, u j ∈ Set.Icc (0 : ℝ) 1) (i : Fin k) :
    ∃ b : ℝ, (b = 0 ∨ b = 1) ∧ u ⬝ᵥ (optimalMatrix k *ᵥ u) ≤
      (Function.update u i b) ⬝ᵥ (optimalMatrix k *ᵥ Function.update u i b) := by
  let u₀ : Fin k → ℝ := Function.update u i 0
  let u₁ : Fin k → ℝ := Function.update u i 1
  let s : ℝ := ∑ j ∈ Finset.univ.erase i, u j
  let ssq : ℝ := ∑ j ∈ Finset.univ.erase i, u j ^ 2
  let c : ℝ := ((k : ℝ) + 1)⁻¹
  have hident : (1 - u i) * (u₀ ⬝ᵥ (optimalMatrix k *ᵥ u₀)) +
      u i * (u₁ ⬝ᵥ (optimalMatrix k *ᵥ u₁)) - u ⬝ᵥ (optimalMatrix k *ᵥ u) =
      (1 - c) * u i * (1 - u i) := by
    rw [quadForm_optimalMatrix u₀, quadForm_optimalMatrix u₁, quadForm_optimalMatrix u,
      (Finset.add_sum_erase Finset.univ u (Finset.mem_univ i)).symm,
      (Finset.add_sum_erase Finset.univ (fun j ↦ u j ^ 2) (Finset.mem_univ i)).symm]
    dsimp only [u₀, u₁]
    rw [sum_comp_update_erase (fun x ↦ x) u i 0, sum_comp_update_erase (· ^ 2) u i 0,
      sum_comp_update_erase (fun x ↦ x) u i 1, sum_comp_update_erase (· ^ 2) u i 1]
    change (1 - u i) * ((0 ^ 2 + ssq) - c * (0 + s) ^ 2) +
      u i * ((1 ^ 2 + ssq) - c * (1 + s) ^ 2) - (u i ^ 2 + ssq - c * (u i + s) ^ 2) =
      (1 - c) * u i * (1 - u i)
    ring
  have hc_lt : c < 1 := inv_lt_one_of_one_lt₀ (lt_add_of_pos_left 1 (Nat.cast_pos.mpr hk))
  obtain ⟨hu0, hu1⟩ := hu i
  have hnonneg : 0 ≤ (1 - c) * u i * (1 - u i) :=
    mul_nonneg (mul_nonneg (sub_pos.mpr hc_lt).le hu0) (sub_nonneg.mpr hu1)
  have hconv : u ⬝ᵥ (optimalMatrix k *ᵥ u) ≤
      (1 - u i) * (u₀ ⬝ᵥ (optimalMatrix k *ᵥ u₀)) + u i * (u₁ ⬝ᵥ (optimalMatrix k *ᵥ u₁)) := by
    linarith
  by_cases hcmp : u₀ ⬝ᵥ (optimalMatrix k *ᵥ u₀) ≤ u₁ ⬝ᵥ (optimalMatrix k *ᵥ u₁)
  · exact ⟨1, Or.inr rfl, hconv.trans (by nlinarith [sub_nonneg.mpr hu1])⟩
  · exact ⟨0, Or.inl rfl, hconv.trans (by nlinarith [le_of_not_ge hcmp])⟩

private lemma exists_vertex_le_quadForm_optimalMatrix {k : ℕ} (hk : 1 ≤ k) {u : Fin k → ℝ}
    (hu : ∀ j, u j ∈ Set.Icc (0 : ℝ) 1) :
    ∃ v : Fin k → ℝ, (∀ j, v j = 0 ∨ v j = 1) ∧
      u ⬝ᵥ (optimalMatrix k *ᵥ u) ≤ v ⬝ᵥ (optimalMatrix k *ᵥ v) := by
  suffices ∀ S : Finset (Fin k), ∃ v : Fin k → ℝ,
      (∀ j, v j ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ j ∈ S, v j = 0 ∨ v j = 1) ∧
      u ⬝ᵥ (optimalMatrix k *ᵥ u) ≤ v ⬝ᵥ (optimalMatrix k *ᵥ v) by
    obtain ⟨v, _, hv01, hle⟩ := this Finset.univ
    exact ⟨v, fun j ↦ hv01 j (Finset.mem_univ j), hle⟩
  intro S; classical
  induction S using Finset.induction_on with
  | empty => exact ⟨u, hu, by simp, le_rfl⟩
  | @insert i S hi ih =>
    obtain ⟨v', hv'_cube, hv'_S, hle'⟩ := ih
    obtain ⟨b, hb01, hle_b⟩ := quadForm_optimalMatrix_round_coord hk hv'_cube i
    refine ⟨Function.update v' i b, fun j ↦ ?_, fun j hj ↦ ?_, hle'.trans hle_b⟩
    · by_cases hij : j = i
      · subst hij; rcases hb01 with rfl | rfl <;> simp
      · simpa [hij] using hv'_cube j
    · rcases Finset.mem_insert.mp hj with rfl | hjS
      · simpa using hb01
      · simpa [show j ≠ i from fun h ↦ hi (h ▸ hjS)] using hv'_S j hjS

private lemma quadForm_optimalMatrix_of_zero_or_one {k : ℕ} {v : Fin k → ℝ}
    (hv : ∀ j, v j = 0 ∨ v j = 1) :
    ∃ r : ℕ, r ≤ k ∧
      v ⬝ᵥ (optimalMatrix k *ᵥ v) = (((r * (k + 1 - r) : ℕ) : ℝ)) / ((k : ℝ) + 1) := by
  classical
  let A_ones : Finset (Fin k) := Finset.univ.filter (fun j ↦ v j = 1)
  let r : ℕ := A_ones.card
  have hr : r ≤ k := by simpa [r] using Finset.card_le_univ A_ones
  have hsum : ∑ j : Fin k, v j = (r : ℝ) := by
    calc ∑ j : Fin k, v j
        = ∑ j : Fin k, (if j ∈ A_ones then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun j _ ↦
            (hv j).elim (fun h0 ↦ by simp [A_ones, h0]) (fun h1 ↦ by simp [A_ones, h1])
      _ = (r : ℝ) := by simp [A_ones, r]
  have hsq : ∑ j : Fin k, v j ^ 2 = (r : ℝ) := by
    rw [Finset.sum_congr rfl fun j _ ↦ show v j ^ 2 = v j from
      (hv j).elim (fun h0 ↦ by simp [h0]) (fun h1 ↦ by simp [h1]), hsum]
  refine ⟨r, hr, ?_⟩
  rw [quadForm_optimalMatrix, hsq, hsum]
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [show (((r * (k + 1 - r) : ℕ) : ℝ)) = (r : ℝ) * ((k : ℝ) + 1 - (r : ℝ)) by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring]
  field_simp [hk1_ne]

/-- Maximum of $u^{\mathsf T} H u$ on $[0, 1]^k$ is $\frac{\lfloor(k+1)^2 / 4\rfloor}{k+1}$. -/
theorem cubeQuadMax_optimalMatrix {k : ℕ} (hk : 1 ≤ k) :
    cubeQuadMax (optimalMatrix k) = (((k + 1) ^ 2 / 4 : ℕ) : ℝ) / ((k : ℝ) + 1) := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  apply le_antisymm
  · rw [cubeQuadMax_le_iff]; intro u hu
    obtain ⟨v, hv01, huv⟩ := exists_vertex_le_quadForm_optimalMatrix hk hu
    obtain ⟨r, hr, hval⟩ := quadForm_optimalMatrix_of_zero_or_one hv01
    refine huv.trans ?_
    rw [hval, div_le_div_iff_of_pos_right hk1_pos, Nat.cast_le]
    refine (Nat.le_div_iff_mul_le (by omega)).mpr (Int.ofNat_le.mp ?_)
    have hsq : 0 ≤ (2 * (r : ℤ) - ((k : ℤ) + 1)) ^ 2 := sq_nonneg _
    have hlhs : ((r * (k + 1 - r) * 4 : ℕ) : ℤ) = 4 * (r : ℤ) * ((k : ℤ) + 1 - (r : ℤ)) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
    have hrhs : (((k + 1) ^ 2 : ℕ) : ℤ) = ((k : ℤ) + 1) ^ 2 := by push_cast; ring
    linarith
  · let r₀ : ℕ := (k + 1) / 2
    have hr₀_le : r₀ ≤ k := by omega
    let v₀ : EuclideanSpace ℝ (Fin k) :=
      WithLp.toLp 2 (fun j : Fin k ↦ if j.val < r₀ then (1 : ℝ) else 0)
    have hv₀_mem : v₀ ∈ unitCube k := fun j ↦ by by_cases hj : j.val < r₀ <;> simp [v₀, hj]
    have hcard : (Finset.univ.filter (fun j : Fin k ↦ j.val < r₀)).card = r₀ := by
      by_cases hlt : r₀ < k
      · rw [show Finset.univ.filter (fun j : Fin k ↦ j.val < r₀) = Finset.Iio ⟨r₀, hlt⟩ by
          ext j; simp [Fin.lt_def], Fin.card_Iio]
      · have heq : r₀ = k := by omega
        rw [show Finset.univ.filter (fun j : Fin k ↦ j.val < r₀) = Finset.univ by
          ext j; simp [heq], Finset.card_univ, Fintype.card_fin, heq]
    have hsum : ∑ j : Fin k, v₀.ofLp j = (r₀ : ℝ) := by rw [← hcard]; simp [v₀]
    have hsq : ∑ j : Fin k, v₀.ofLp j ^ 2 = (r₀ : ℝ) := by
      rw [Finset.sum_congr rfl fun j _ ↦ show v₀.ofLp j ^ 2 = v₀.ofLp j by
        by_cases hj : j.val < r₀ <;> simp [v₀, hj], hsum]
    have hopt_nat : r₀ * (k + 1 - r₀) = (k + 1) ^ 2 / 4 := by
      have hdiv := Nat.div_add_mod (k + 1) 2
      rcases Nat.mod_two_eq_zero_or_one (k + 1) with h0 | h1
      · have hk1 : k + 1 = 2 * r₀ := by dsimp only [r₀]; omega
        rw [show k + 1 - r₀ = r₀ by omega, show (k + 1) ^ 2 = 4 * (r₀ * r₀) by rw [hk1]; ring,
          Nat.mul_div_right _ (by omega)]
      · have hk1 : k + 1 = 2 * r₀ + 1 := by dsimp only [r₀]; omega
        rw [show k + 1 - r₀ = r₀ + 1 by omega,
          show (k + 1) ^ 2 = 1 + 4 * (r₀ * (r₀ + 1)) by rw [hk1]; ring,
          Nat.add_mul_div_left _ _ (by omega)]; simp
    have hval : v₀.ofLp ⬝ᵥ (optimalMatrix k *ᵥ v₀.ofLp) =
        (((k + 1) ^ 2 / 4 : ℕ) : ℝ) / ((k : ℝ) + 1) := by
      rw [quadForm_optimalMatrix, hsq, hsum, ← hopt_nat, Nat.cast_mul, Nat.cast_sub (by omega)]
      push_cast; field_simp [hk1_pos.ne']
    exact hval ▸ quadForm_le_cubeQuadMax (optimalMatrix k) hv₀_mem

/-- Evaluation $C(H) = C_k$ of the general quadratic-form constant at `optimalMatrix k` for every
`1 ≤ k`. -/
theorem quadFormConst_optimalMatrix {k : ℕ} (hk : 1 ≤ k) :
    quadFormConst (optimalMatrix k) = gaussianBoundConst k := by
  rw [quadFormConst_def, det_optimalMatrix, cubeQuadMax_optimalMatrix hk, gaussianBoundConst_def]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [one_div, Real.inv_rpow hk1_pos.le, ← Real.rpow_neg hk1_pos.le,
    Real.sqrt_div (Nat.cast_nonneg _) _, div_div_eq_mul_div, mul_assoc]
  congr 2
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hk1_pos]; congr 1; field_simp [hk_ne]; ring

end Papers.arxiv_2610_26970
