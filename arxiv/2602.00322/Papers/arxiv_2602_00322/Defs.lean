module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Alejandro Villegas Acuña,
   "Bourgain-Morrey sequence spaces: structural properties, relations to classical $\ell^{p}$
   spaces and duality", arXiv:2602.00322, https://arxiv.org/abs/2602.00322. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Data.Int.Interval

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Discrete Bourgain–Morrey Sequence Spaces: Intervals, Definitions, and Canonical Vectors

This module formalizes the foundational interval families, sequence spaces, dyadic Bourgain–Morrey
norm, Banach-space structure, coordinate evaluation and truncation operators, and canonical unit
vector norm formulas under standard Lean axioms.

## Main declarations

* **Discrete intervals on $\mathbb{Z}$**:
  - `Papers.arxiv_2602_00322.centeredInterval`: centered discrete intervals
    $S_{m, N} = [m - N, m + N] \cap \mathbb{Z}$ with cardinality $2N + 1$.
  - `Papers.arxiv_2602_00322.dyadicInterval`: dyadic intervals
    $I(j, k) = [2^j k, 2^j (k + 1)) \cap \mathbb{Z}$ with cardinality $2^j$.
  - `Papers.arxiv_2602_00322.dyadicIndex`: the unique cell index $\lfloor l / 2^j \rfloor$ at
    scale $j$, together with partition disjointness and infinite-sum decomposition identities over
    $\mathbb{R}$ and $\mathbb{R}_{\ge 0}^\infty$.
* **Finitely supported sequences and canonical unit sequences**:
  - `Papers.arxiv_2602_00322.finitelySupportedSeq`: the space $c_{00}(\mathbb{Z})$ of sequences
    vanishing outside $[-N, N]$.
  - `Papers.arxiv_2602_00322.unitSeq`: the canonical unit sequence $e^j = (\delta_{j, k})_{k}$
    and its linear-span identification with $c_{00}(\mathbb{Z})$.
* **Discrete Bourgain–Morrey spaces $\ell^p_{q, r}(\mathbb{Z})$**:
  - `Papers.arxiv_2602_00322.dyadicWeight`: the dyadic scale factor $2^{j(1/q - 1/p)}$ (with
    $1/\infty = 0$).
  - `Papers.arxiv_2602_00322.dyadicSlice`: weighted local $\ell^p(I(j, k))$ slices.
  - `Papers.arxiv_2602_00322.MemBourgainMorrey`: membership predicate for
    $\ell^p_{q, r}(\mathbb{Z})$ with respect to the dyadic norm, allowing $q = \infty$ and
    $r = \infty$.
  - `Papers.arxiv_2602_00322.BourgainMorreySeq`: bundled Banach sequence space
    $\ell^p_{q, r}(\mathbb{Z})$ with `NormedAddCommGroup`, `NormedSpace ℝ`, `CompleteSpace`,
    isometric dyadic embedding `toDyadicLp`, explicit series norm formulas, lattice monotonicity,
    coordinate evaluation `evalCLM`, indicator restriction `indicatorRestr`, and finite-set
    coordinate projection `finsetProj`.
* **Point masses, canonical unit vectors, and inclusion of $c_{00}(\mathbb{Z})$**:
  - `Papers.arxiv_2602_00322.BourgainMorreySeq.single`,
    `Papers.arxiv_2602_00322.BourgainMorreySeq.unitVec`: point-mass and canonical unit elements
    for $1 \le p < q$, with exact geometric-series norm evaluation and translation-invariant unit
    norms.
  - `Papers.arxiv_2602_00322.BourgainMorreySeq.ofFinitelySupported`: linear embedding
    $c_{00}(\mathbb{Z}) \hookrightarrow \ell^p_{q, r}(\mathbb{Z})$.

## Source correspondence

* Section 3.1:
  - Definition 3.1 ($c_{00}(\mathbb{Z})$): `finitelySupportedSeq`, `mem_finitelySupportedSeq_iff`,
    `mem_finitelySupportedSeq_iff_support_finite`.
  - Definition 3.3: `unitSeq`, `span_range_unitSeq`.
* Section 3.2:
  - Definition 3.4 & Definition 3.5: `centeredInterval`, `dyadicInterval`, `dyadicWeight`,
    `dyadicSlice`, `MemBourgainMorrey`, `BourgainMorreySeq`, `BourgainMorreySeq.norm_eq_tsum_rpow`.
  - Example 3.8: `BourgainMorreySeq.unitVec`, `BourgainMorreySeq.norm_unitVec_zero_eq_tsum`,
    `BourgainMorreySeq.norm_unitVec_zero_eq`, `BourgainMorreySeq.norm_unitVec_eq`.
-/

@[expose] public noncomputable section

open Filter Function Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2602_00322

/-! ### Section 1: Centered and dyadic intervals on `ℤ` -/

/-- The centered discrete interval $S_{m, N} = \{m - N, \dots, m + N\} \subset \mathbb{Z}$. -/
def centeredInterval (m : ℤ) (N : ℕ) : Finset ℤ :=
  Finset.Icc (m - (N : ℤ)) (m + (N : ℤ))

/-- Explicit unfolding of `centeredInterval m N` as `Finset.Icc (m - N) (m + N)`. -/
theorem centeredInterval_def (m : ℤ) (N : ℕ) :
    centeredInterval m N = Finset.Icc (m - (N : ℤ)) (m + (N : ℤ)) := rfl

/-- Membership characterization for `centeredInterval m N`. -/
@[simp, grind =]
theorem mem_centeredInterval {m l : ℤ} {N : ℕ} :
    l ∈ centeredInterval m N ↔ m - (N : ℤ) ≤ l ∧ l ≤ m + (N : ℤ) := Finset.mem_Icc

/-- The centered discrete interval $S_{m, N}$ has cardinality $2N + 1$. -/
@[simp]
theorem card_centeredInterval (m : ℤ) (N : ℕ) :
    (centeredInterval m N).card = 2 * N + 1 := by
  rw [centeredInterval, Int.card_Icc]; omega

/-- At radius $N = 0$, the centered discrete interval $S_{m, 0}$ is the singleton $\{m\}$. -/
@[simp]
theorem centeredInterval_zero (m : ℤ) : centeredInterval m 0 = {m} := by simp [centeredInterval]

/-- The center $m$ belongs to $S_{m, N}$ for every $N \in \mathbb{N}$. -/
theorem self_mem_centeredInterval (m : ℤ) (N : ℕ) : m ∈ centeredInterval m N := by
  rw [mem_centeredInterval]; omega

/-- Symmetry of membership in centered discrete intervals: $l \in S_{m, N} \iff m \in S_{l, N}$. -/
theorem mem_centeredInterval_comm {m l : ℤ} {N : ℕ} :
    l ∈ centeredInterval m N ↔ m ∈ centeredInterval l N := by
  simp only [mem_centeredInterval]; omega

/-- Every centered discrete interval $S_{m, N}$ is nonempty. -/
theorem centeredInterval_nonempty (m : ℤ) (N : ℕ) : (centeredInterval m N).Nonempty :=
  ⟨m, self_mem_centeredInterval m N⟩

/-- The discrete dyadic interval $I(j, k) = [2^j k, 2^j (k + 1)) \cap \mathbb{Z}$. -/
def dyadicInterval (j : ℕ) (k : ℤ) : Finset ℤ :=
  Finset.Ico ((2 : ℤ) ^ j * k) ((2 : ℤ) ^ j * (k + 1))

/-- Explicit unfolding of `dyadicInterval j k` as `Finset.Ico (2 ^ j * k) (2 ^ j * (k + 1))`. -/
theorem dyadicInterval_def (j : ℕ) (k : ℤ) :
    dyadicInterval j k = Finset.Ico ((2 : ℤ) ^ j * k) ((2 : ℤ) ^ j * (k + 1)) := rfl

/-- Membership characterization for `dyadicInterval j k`. -/
@[simp, grind =]
theorem mem_dyadicInterval {j : ℕ} {k l : ℤ} :
    l ∈ dyadicInterval j k ↔ (2 : ℤ) ^ j * k ≤ l ∧ l < (2 : ℤ) ^ j * (k + 1) := Finset.mem_Ico

/-- Every discrete dyadic interval $I(j, k)$ at scale $j$ has cardinality $2^j$. -/
@[simp]
theorem card_dyadicInterval (j : ℕ) (k : ℤ) : (dyadicInterval j k).card = 2 ^ j := by
  rw [dyadicInterval, Int.card_Ico]
  have hsub : (2 : ℤ) ^ j * (k + 1) - (2 : ℤ) ^ j * k = ((2 ^ j : ℕ) : ℤ) := by push_cast; ring
  rw [hsub, Int.toNat_natCast]

/-- At scale $j = 0$, the dyadic interval $I(0, k)$ is the singleton $\{k\}$. -/
@[simp]
theorem dyadicInterval_zero (k : ℤ) : dyadicInterval 0 k = {k} := by
  ext l; simp only [mem_dyadicInterval, pow_zero, one_mul, Finset.mem_singleton]; omega

/-- Left endpoint membership: $2^j k \in I(j, k)$. -/
theorem left_mem_dyadicInterval (j : ℕ) (k : ℤ) : (2 : ℤ) ^ j * k ∈ dyadicInterval j k := by
  rw [mem_dyadicInterval]
  have hpos : (0 : ℤ) < (2 : ℤ) ^ j := by positivity
  exact ⟨le_rfl, by linarith⟩

/-- Every discrete dyadic interval $I(j, k)$ is nonempty. -/
theorem dyadicInterval_nonempty (j : ℕ) (k : ℤ) : (dyadicInterval j k).Nonempty :=
  ⟨(2 : ℤ) ^ j * k, left_mem_dyadicInterval j k⟩

/-- The unique dyadic cell index $\lfloor l / 2^j \rfloor$ containing $l \in \mathbb{Z}$ at scale
$j \in \mathbb{N}$. -/
def dyadicIndex (j : ℕ) (l : ℤ) : ℤ := l / (2 : ℤ) ^ j

/-- Explicit unfolding of `dyadicIndex j l`. -/
theorem dyadicIndex_def (j : ℕ) (l : ℤ) : dyadicIndex j l = l / (2 : ℤ) ^ j := rfl

/-- At scale $j = 0$, `dyadicIndex 0 l = l`. -/
@[simp]
theorem dyadicIndex_zero (l : ℤ) : dyadicIndex 0 l = l := by simp [dyadicIndex]

/-- An integer $l$ belongs to $I(j, k)$ if and only if its dyadic cell index at scale $j$ is $k$. -/
theorem mem_dyadicInterval_iff_dyadicIndex {j : ℕ} {k l : ℤ} :
    l ∈ dyadicInterval j k ↔ dyadicIndex j l = k := by
  rw [mem_dyadicInterval, dyadicIndex]
  have hpos : (0 : ℤ) < (2 : ℤ) ^ j := by positivity
  have hmod := Int.emod_nonneg l hpos.ne'
  have hlt := Int.emod_lt_of_pos l hpos
  have hdiv := Int.mul_ediv_add_emod l ((2 : ℤ) ^ j)
  constructor
  · rintro ⟨hle, hlt'⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · have hmul : (2 : ℤ) ^ j * (l / (2 : ℤ) ^ j + 1) ≤ (2 : ℤ) ^ j * k :=
        Int.mul_le_mul_of_nonneg_left (Int.add_one_le_iff.mpr h1) hpos.le
      linarith
    · have hmul : (2 : ℤ) ^ j * (k + 1) ≤ (2 : ℤ) ^ j * (l / (2 : ℤ) ^ j) :=
        Int.mul_le_mul_of_nonneg_left (Int.add_one_le_iff.mpr h1) hpos.le
      linarith
  · rintro rfl
    refine ⟨by linarith, ?_⟩
    calc l = (2 : ℤ) ^ j * (l / (2 : ℤ) ^ j) + l % (2 : ℤ) ^ j := hdiv.symm
      _ < (2 : ℤ) ^ j * (l / (2 : ℤ) ^ j) + (2 : ℤ) ^ j := by linarith
      _ = (2 : ℤ) ^ j * (l / (2 : ℤ) ^ j + 1) := by ring

/-- Every integer $l$ belongs to the dyadic interval $I(j, \mathrm{dyadicIndex}(j, l))$. -/
theorem mem_dyadicInterval_dyadicIndex (j : ℕ) (l : ℤ) :
    l ∈ dyadicInterval j (dyadicIndex j l) := mem_dyadicInterval_iff_dyadicIndex.mpr rfl

/-- Distinct dyadic intervals at the same scale $j$ are pairwise disjoint. -/
theorem disjoint_dyadicInterval {j : ℕ} {k₁ k₂ : ℤ} (h : k₁ ≠ k₂) :
    Disjoint (dyadicInterval j k₁) (dyadicInterval j k₂) := by
  rw [Finset.disjoint_left]
  intro l hl₁ hl₂
  exact h ((mem_dyadicInterval_iff_dyadicIndex.mp hl₁).symm.trans
    (mem_dyadicInterval_iff_dyadicIndex.mp hl₂))

private def dyadicPartitionEquiv (j : ℕ) : (Σ k : ℤ, dyadicInterval j k) ≃ ℤ where
  toFun p := p.2.1
  invFun l := ⟨dyadicIndex j l, ⟨l, mem_dyadicInterval_dyadicIndex j l⟩⟩
  left_inv := by
    rintro ⟨k, ⟨l, hl⟩⟩
    have hk : dyadicIndex j l = k := mem_dyadicInterval_iff_dyadicIndex.mp hl
    subst hk; rfl
  right_inv _ := rfl

/-- Partition summability characterization on $\mathbb{Z}$ at scale $j$: a nonnegative sequence
$f : \mathbb{Z} \to \mathbb{R}$ is summable if and only if its block sums over $I(j, k)$ are
summable in $k \in \mathbb{Z}$. -/
theorem summable_sum_dyadicInterval_iff {f : ℤ → ℝ} (hf : ∀ l, 0 ≤ f l) (j : ℕ) :
    Summable (fun k : ℤ ↦ ∑ l ∈ dyadicInterval j k, f l) ↔ Summable f := by
  have heq : Summable f ↔ Summable (fun p : Σ k : ℤ, dyadicInterval j k ↦ f p.2.1) :=
    (dyadicPartitionEquiv j).summable_iff.symm
  rw [heq]
  have hsig := summable_sigma_of_nonneg (f := fun p : Σ k : ℤ, dyadicInterval j k ↦ f p.2.1)
    (fun p ↦ hf p.2.1)
  have hfin : ∀ k : ℤ, Summable (fun l : dyadicInterval j k ↦ f l.1) :=
    fun _ ↦ ⟨_, hasSum_fintype _⟩
  have htsum : ∀ k : ℤ, (∑' l : dyadicInterval j k, f l.1) = ∑ l ∈ dyadicInterval j k, f l := by
    intro k; rw [tsum_fintype, Finset.univ_eq_attach, Finset.sum_attach]
  simp only [hfin, forall_const, true_and, htsum] at hsig
  exact hsig.symm

/-- Partition summation identity on $\mathbb{Z}$ at scale $j$ for nonnegative real sequences:
$\sum_{k \in \mathbb{Z}} \sum_{l \in I(j, k)} f(l) = \sum_{l \in \mathbb{Z}} f(l)$. -/
theorem tsum_sum_dyadicInterval {f : ℤ → ℝ} (hf : ∀ l, 0 ≤ f l) (j : ℕ) :
    (∑' k : ℤ, ∑ l ∈ dyadicInterval j k, f l) = ∑' l : ℤ, f l := by
  by_cases hsum : Summable f
  · have hsig : Summable (fun p : Σ k : ℤ, dyadicInterval j k ↦ f p.2.1) :=
      (dyadicPartitionEquiv j).summable_iff.mpr hsum
    rw [← (dyadicPartitionEquiv j).tsum_eq f]
    change (∑' k : ℤ, ∑ l ∈ dyadicInterval j k, f l) =
      ∑' p : Σ k : ℤ, dyadicInterval j k, f p.2.1
    rw [hsig.tsum_sigma' (fun _ ↦ ⟨_, hasSum_fintype _⟩)]
    congr 1 with k
    rw [tsum_fintype, Finset.univ_eq_attach, Finset.sum_attach]
  · rw [tsum_eq_zero_of_not_summable (mt (summable_sum_dyadicInterval_iff hf j).mp hsum),
      tsum_eq_zero_of_not_summable hsum]

/-- Partition summation identity on $\mathbb{Z}$ at scale $j$ in $\mathbb{R}_{\ge 0}^\infty$:
$\sum_{k \in \mathbb{Z}} \sum_{l \in I(j, k)} g(l) = \sum_{l \in \mathbb{Z}} g(l)$. -/
theorem tsum_sum_dyadicInterval_ennreal (g : ℤ → ℝ≥0∞) (j : ℕ) :
    (∑' k : ℤ, ∑ l ∈ dyadicInterval j k, g l) = ∑' l : ℤ, g l := by
  rw [← (dyadicPartitionEquiv j).tsum_eq g]
  change (∑' k : ℤ, ∑ l ∈ dyadicInterval j k, g l) =
    ∑' p : Σ k : ℤ, dyadicInterval j k, (fun k (l : dyadicInterval j k) ↦ g l.1) p.1 p.2
  rw [tsum_sigma (fun k (l : dyadicInterval j k) ↦ g l.1)]
  congr 1 with k
  rw [tsum_fintype, Finset.univ_eq_attach, Finset.sum_attach]

/-! ### Section 2: Finitely supported sequences `c₀₀(ℤ)` and canonical unit sequences -/

/-- The subspace $c_{00}(\mathbb{Z}) \subset \mathbb{R}^{\mathbb{Z}}$ of real-valued sequences
vanishing outside $[-N, N]$ for some $N \in \mathbb{N}$. -/
def finitelySupportedSeq : Submodule ℝ (ℤ → ℝ) where
  carrier := {x : ℤ → ℝ | ∃ N : ℕ, ∀ k : ℤ, (N : ℤ) < |k| → x k = 0}
  zero_mem' := by exact ⟨0, fun _ _ ↦ rfl⟩
  add_mem' := by
    rintro x y ⟨Nx, hNx⟩ ⟨Ny, hNy⟩
    refine ⟨max Nx Ny, fun k hk ↦ ?_⟩
    simp [hNx k (lt_of_le_of_lt (Nat.cast_le.mpr (le_max_left Nx Ny)) hk),
      hNy k (lt_of_le_of_lt (Nat.cast_le.mpr (le_max_right Nx Ny)) hk)]
  smul_mem' := by rintro c x ⟨N, hN⟩; exact ⟨N, fun k hk ↦ by simp [hN k hk]⟩

/-- Literal membership criterion for `finitelySupportedSeq`. -/
@[simp, grind =]
theorem mem_finitelySupportedSeq_iff {x : ℤ → ℝ} :
    x ∈ finitelySupportedSeq ↔ ∃ N : ℕ, ∀ k : ℤ, (N : ℤ) < |k| → x k = 0 := Iff.rfl

/-- A sequence belongs to $c_{00}(\mathbb{Z})$ if and only if its support is finite. -/
theorem mem_finitelySupportedSeq_iff_support_finite {x : ℤ → ℝ} :
    x ∈ finitelySupportedSeq ↔ (Function.support x).Finite := by
  rw [mem_finitelySupportedSeq_iff]
  constructor
  · rintro ⟨N, hN⟩
    refine (centeredInterval 0 N).finite_toSet.subset fun k hk ↦ ?_
    rw [Finset.mem_coe, mem_centeredInterval, zero_sub, zero_add]
    by_contra hnot
    exact hk (hN k (by rw [lt_abs]; omega))
  · intro hfin
    classical
    let s := hfin.toFinset
    refine ⟨s.sup Int.natAbs, fun k hk ↦ ?_⟩
    by_contra hne
    have hcast : |k| ≤ ((s.sup Int.natAbs : ℕ) : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact Nat.cast_le.mpr (Finset.le_sup (hfin.mem_toFinset.mpr hne))
    exact not_lt_of_ge hcast hk

/-- The canonical unit sequence $e^j = (\delta_{j, k})_{k \in \mathbb{Z}}$ in
$\mathbb{R}^{\mathbb{Z}}$. -/
def unitSeq (j : ℤ) : ℤ → ℝ := Pi.single j 1

/-- Explicit unfolding of `unitSeq j` as `Pi.single j 1`. -/
theorem unitSeq_def (j : ℤ) : unitSeq j = Pi.single j 1 := rfl

/-- Coordinate formula for the canonical unit sequence `unitSeq j`. -/
theorem unitSeq_apply (j k : ℤ) : unitSeq j k = if k = j then 1 else 0 := by
  simp [unitSeq, Pi.single_apply]

/-- Diagonal evaluation `unitSeq j j = 1`. -/
@[simp]
theorem unitSeq_self (j : ℤ) : unitSeq j j = 1 := Pi.single_eq_same j 1

/-- Off-diagonal evaluation `unitSeq j k = 0` for `k ≠ j`. -/
theorem unitSeq_of_ne {j k : ℤ} (h : k ≠ j) : unitSeq j k = 0 := Pi.single_eq_of_ne h 1

/-- Every canonical unit sequence $e^j$ belongs to $c_{00}(\mathbb{Z})$. -/
theorem unitSeq_mem_finitelySupportedSeq (j : ℤ) : unitSeq j ∈ finitelySupportedSeq := by
  rw [mem_finitelySupportedSeq_iff]
  refine ⟨j.natAbs, fun k hk ↦ unitSeq_of_ne ?_⟩
  rintro rfl; rw [Int.natCast_natAbs] at hk; exact lt_irrefl _ hk

/-- Finite expansion of any sequence on a finite set of coordinates containing its support. -/
theorem eq_sum_smul_unitSeq_of_support_subset {x : ℤ → ℝ} {A : Finset ℤ}
    (hA : Function.support x ⊆ (A : Set ℤ)) :
    x = ∑ j ∈ A, x j • unitSeq j := by
  ext k; rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, unitSeq_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · by_contra hne; exact hk (hA hne)

/-- The $\mathbb{R}$-linear span of the canonical unit sequences $\{e^j : j \in \mathbb{Z}\}$ is
$c_{00}(\mathbb{Z})$. -/
theorem span_range_unitSeq :
    Submodule.span ℝ (Set.range unitSeq) = finitelySupportedSeq := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun x hx ↦ ?_
  · rintro _ ⟨j, rfl⟩; exact unitSeq_mem_finitelySupportedSeq j
  · have hfin : (Function.support x).Finite := mem_finitelySupportedSeq_iff_support_finite.mp hx
    rw [eq_sum_smul_unitSeq_of_support_subset (x := x) (A := hfin.toFinset) (by simp)]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ (x j) (Submodule.subset_span ⟨j, rfl⟩)

/-! ### Section 3: Dyadic weights, local slices, and `MemBourgainMorrey` -/

/-- The dyadic Bourgain–Morrey scale weight $2^{j(1/q - 1/p)}$, using `q⁻¹.toReal` so that
$q = \infty$ naturally satisfies $1/\infty = 0$. -/
def dyadicWeight (p q : ℝ≥0∞) (j : ℕ) : ℝ :=
  ((2 : ℝ) ^ j) ^ (q⁻¹.toReal - p⁻¹.toReal)

/-- Explicit unfolding of `dyadicWeight p q j`. -/
theorem dyadicWeight_def (p q : ℝ≥0∞) (j : ℕ) :
    dyadicWeight p q j = ((2 : ℝ) ^ j) ^ (q⁻¹.toReal - p⁻¹.toReal) := rfl

/-- Strict positivity of `dyadicWeight p q j`. -/
theorem dyadicWeight_pos (p q : ℝ≥0∞) (j : ℕ) : 0 < dyadicWeight p q j :=
  Real.rpow_pos_of_pos (by positivity) _

/-- Nonnegativity of `dyadicWeight p q j`. -/
theorem dyadicWeight_nonneg (p q : ℝ≥0∞) (j : ℕ) : 0 ≤ dyadicWeight p q j :=
  (dyadicWeight_pos p q j).le

/-- At scale $j = 0$, the dyadic weight equals $1$. -/
@[simp]
theorem dyadicWeight_zero (p q : ℝ≥0∞) : dyadicWeight p q 0 = 1 := by simp [dyadicWeight]

/-- Expressing `dyadicWeight p q j` as $|I(j, k)|^{1/q - 1/p}$. -/
theorem dyadicWeight_eq_card_rpow (p q : ℝ≥0∞) (j : ℕ) (k : ℤ) :
    dyadicWeight p q j = ((dyadicInterval j k).card : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) := by
  simp [dyadicWeight]

/-- Identity $((2 : ℝ) ^ j) ^ a = ((2 : ℝ) ^ a) ^ j$ for arbitrary real exponents $a$. -/
theorem two_pow_rpow_eq (a : ℝ) (j : ℕ) :
    ((2 : ℝ) ^ j) ^ a = ((2 : ℝ) ^ a) ^ j := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm,
    Real.rpow_mul (by positivity), Real.rpow_natCast]

/-- Rewriting `dyadicWeight p q j` as $(2^{1/q - 1/p})^j$. -/
theorem dyadicWeight_eq_rpow_pow (p q : ℝ≥0∞) (j : ℕ) :
    dyadicWeight p q j = ((2 : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal)) ^ j := two_pow_rpow_eq _ j

/-- Whenever $1 \le p$ and $p < q \le \infty$, the exponent $1/q - 1/p$ is strictly negative. -/
theorem inv_toReal_sub_inv_toReal_neg {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hpq : p < q) :
    q⁻¹.toReal - p⁻¹.toReal < 0 := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  rw [sub_neg]
  rcases eq_or_ne q ∞ with rfl | _
  · simp only [ENNReal.inv_top, ENNReal.toReal_zero]
    exact ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hpq.ne_top) (ENNReal.inv_ne_top.mpr hp0)
  · have hq0 : q ≠ 0 := (zero_lt_one.trans_le (hp1.trans hpq.le)).ne'
    exact (ENNReal.toReal_lt_toReal (ENNReal.inv_ne_top.mpr hq0)
      (ENNReal.inv_ne_top.mpr hp0)).mpr (ENNReal.inv_lt_inv.mpr hpq)

/-- The weighted local slice of $x : \mathbb{Z} \to \mathbb{R}$ on $I(j, k)$, viewed as an element
of $\ell^p(I(j, k))$ with entries $2^{j(1/q - 1/p)} x(l)$. -/
def dyadicSlice (p q : ℝ≥0∞) (x : ℤ → ℝ) (jk : ℕ × ℤ) :
    lp (fun _ : dyadicInterval jk.1 jk.2 ↦ ℝ) p :=
  ⟨fun l ↦ dyadicWeight p q jk.1 * x l.1, by exact Memℓp.all _⟩

/-- Coordinate evaluation of `dyadicSlice p q x jk`. -/
@[simp, grind =]
theorem dyadicSlice_apply (p q : ℝ≥0∞) (x : ℤ → ℝ) (jk : ℕ × ℤ)
    (l : dyadicInterval jk.1 jk.2) :
    dyadicSlice p q x jk l = dyadicWeight p q jk.1 * x l.1 := rfl

/-- `dyadicSlice` maps the zero sequence to $0$. -/
@[simp]
theorem dyadicSlice_zero (p q : ℝ≥0∞) (jk : ℕ × ℤ) : dyadicSlice p q 0 jk = 0 := by ext l; simp

/-- `dyadicSlice` preserves addition. -/
@[simp]
theorem dyadicSlice_add (p q : ℝ≥0∞) (x y : ℤ → ℝ) (jk : ℕ × ℤ) :
    dyadicSlice p q (x + y) jk = dyadicSlice p q x jk + dyadicSlice p q y jk := by
  ext l; simp [mul_add]

/-- `dyadicSlice` preserves negation. -/
@[simp]
theorem dyadicSlice_neg (p q : ℝ≥0∞) (x : ℤ → ℝ) (jk : ℕ × ℤ) :
    dyadicSlice p q (-x) jk = -dyadicSlice p q x jk := by ext l; simp

/-- `dyadicSlice` preserves subtraction. -/
@[simp]
theorem dyadicSlice_sub (p q : ℝ≥0∞) (x y : ℤ → ℝ) (jk : ℕ × ℤ) :
    dyadicSlice p q (x - y) jk = dyadicSlice p q x jk - dyadicSlice p q y jk := by
  ext l; simp [mul_sub]

/-- `dyadicSlice` commutes with real scalar multiplication. -/
@[simp]
theorem dyadicSlice_smul (p q : ℝ≥0∞) (c : ℝ) (x : ℤ → ℝ) (jk : ℕ × ℤ) :
    dyadicSlice p q (c • x) jk = c • dyadicSlice p q x jk := by
  ext l; simp only [dyadicSlice_apply, Pi.smul_apply, lp.coeFn_smul, smul_eq_mul]; ring

/-- Pointwise domination $|x(l)| \le |y(l)|$ implies norm domination of every `dyadicSlice`. -/
theorem norm_dyadicSlice_le_of_abs_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] {x y : ℤ → ℝ}
    (h : ∀ l : ℤ, |x l| ≤ |y l|) (jk : ℕ × ℤ) :
    ‖dyadicSlice p q x jk‖ ≤ ‖dyadicSlice p q y jk‖ := by
  refine lp.norm_mono (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' fun l ↦ ?_
  simp only [dyadicSlice_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (dyadicWeight_pos p q jk.1)]
  exact mul_le_mul_of_nonneg_left (h l.1) (dyadicWeight_nonneg p q jk.1)

/-- Explicit finite-sum formula for `‖dyadicSlice p q x jk‖` when $1 \le p < \infty$. -/
theorem norm_dyadicSlice_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (x : ℤ → ℝ) (jk : ℕ × ℤ) :
    ‖dyadicSlice p q x jk‖ =
      dyadicWeight p q jk.1 *
        (∑ l ∈ dyadicInterval jk.1 jk.2, |x l| ^ p.toReal) ^ (1 / p.toReal) := by
  have hpos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  rw [lp.norm_eq_tsum_rpow hpos, tsum_fintype, Finset.univ_eq_attach]
  have hw := dyadicWeight_nonneg p q jk.1
  have hsum :
      (∑ l ∈ (dyadicInterval jk.1 jk.2).attach, ‖dyadicSlice p q x jk l‖ ^ p.toReal) =
        dyadicWeight p q jk.1 ^ p.toReal * ∑ l ∈ dyadicInterval jk.1 jk.2, |x l| ^ p.toReal := by
    rw [Finset.mul_sum, ← Finset.sum_attach (s := dyadicInterval jk.1 jk.2)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [dyadicSlice_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw,
      Real.mul_rpow hw (abs_nonneg _)]
  rw [hsum, Real.mul_rpow (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul hw, mul_one_div_cancel hpos.ne', Real.rpow_one]

/-- At scale $j = 0$, the local slice norm `‖dyadicSlice p q x (0, k)‖` equals $|x(k)|$ for all
$1 \le p \le \infty$. -/
@[simp]
theorem norm_dyadicSlice_zero_scale {p q : ℝ≥0∞} [Fact (1 ≤ p)] (x : ℤ → ℝ) (k : ℤ) :
    ‖dyadicSlice p q x (0, k)‖ = |x k| := by
  have hmem : k ∈ dyadicInterval 0 k := by simp
  have hsingle : dyadicSlice p q x (0, k) =
      lp.single p (⟨k, hmem⟩ : dyadicInterval 0 k) (x k) := by
    ext ⟨l, hl⟩; obtain rfl : l = k := by simpa using hl
    simp [lp.single_apply]
  rw [hsingle, lp.norm_single (zero_lt_one.trans_le (Fact.out : 1 ≤ p)), Real.norm_eq_abs]

/-- Membership predicate for the discrete Bourgain–Morrey sequence space
$\ell^p_{q, r}(\mathbb{Z})$ defined via the dyadic family $\mathcal{D} = \{I(j, k)\}$. -/
def MemBourgainMorrey (p q r : ℝ≥0∞) [Fact (1 ≤ p)] (x : ℤ → ℝ) : Prop :=
  Memℓp (dyadicSlice p q x) r

/-- Explicit unfolding of `MemBourgainMorrey p q r x`. -/
theorem memBourgainMorrey_def (p q r : ℝ≥0∞) [Fact (1 ≤ p)] (x : ℤ → ℝ) :
    MemBourgainMorrey p q r x ↔ Memℓp (dyadicSlice p q x) r := Iff.rfl

namespace MemBourgainMorrey

/-- The zero sequence belongs to $\ell^p_{q, r}(\mathbb{Z})$. -/
theorem zero (p q r : ℝ≥0∞) [Fact (1 ≤ p)] : MemBourgainMorrey p q r 0 := by
  rw [memBourgainMorrey_def, (funext (dyadicSlice_zero p q) : dyadicSlice p q 0 = 0)]
  exact zero_memℓp

variable {p q r : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Closure of `MemBourgainMorrey` under addition. -/
theorem add {x y : ℤ → ℝ}
    (hx : MemBourgainMorrey p q r x) (hy : MemBourgainMorrey p q r y) :
    MemBourgainMorrey p q r (x + y) := by
  rw [memBourgainMorrey_def] at hx hy ⊢
  rw [(funext (dyadicSlice_add p q x y) :
    dyadicSlice p q (x + y) = dyadicSlice p q x + dyadicSlice p q y)]
  exact hx.add hy

/-- Closure of `MemBourgainMorrey` under negation. -/
theorem neg {x : ℤ → ℝ} (hx : MemBourgainMorrey p q r x) :
    MemBourgainMorrey p q r (-x) := by
  rw [memBourgainMorrey_def] at hx ⊢
  rw [(funext (dyadicSlice_neg p q x) : dyadicSlice p q (-x) = -dyadicSlice p q x)]
  exact hx.neg

/-- Closure of `MemBourgainMorrey` under subtraction. -/
theorem sub {x y : ℤ → ℝ}
    (hx : MemBourgainMorrey p q r x) (hy : MemBourgainMorrey p q r y) :
    MemBourgainMorrey p q r (x - y) := by rw [sub_eq_add_neg]; exact hx.add hy.neg

/-- Closure of `MemBourgainMorrey` under real scalar multiplication. -/
theorem smul (c : ℝ) {x : ℤ → ℝ} (hx : MemBourgainMorrey p q r x) :
    MemBourgainMorrey p q r (c • x) := by
  rw [memBourgainMorrey_def] at hx ⊢
  rw [(funext (dyadicSlice_smul p q c x) : dyadicSlice p q (c • x) = c • dyadicSlice p q x)]
  exact hx.const_smul c

/-- Lattice solidity of `MemBourgainMorrey`: if $|x(l)| \le |y(l)|$ for all $l \in \mathbb{Z}$
and $y \in \ell^p_{q, r}(\mathbb{Z})$, then $x \in \ell^p_{q, r}(\mathbb{Z})$. -/
theorem of_abs_le {x y : ℤ → ℝ}
    (h : ∀ l : ℤ, |x l| ≤ |y l|) (hy : MemBourgainMorrey p q r y) :
    MemBourgainMorrey p q r x := by
  rw [memBourgainMorrey_def] at hy ⊢; exact hy.mono' (norm_dyadicSlice_le_of_abs_le h)

end MemBourgainMorrey

/-- Helper rewriting `‖dyadicSlice p q x jk‖ ^ r.toReal` as the explicit dyadic term when
$1 \le p < \infty$. -/
theorem norm_dyadicSlice_rpow_eq {p q r : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (x : ℤ → ℝ) (jk : ℕ × ℤ) :
    ‖dyadicSlice p q x jk‖ ^ r.toReal =
      ((dyadicInterval jk.1 jk.2).card : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) *
        (∑ l ∈ dyadicInterval jk.1 jk.2, |x l| ^ p.toReal) ^ (r.toReal / p.toReal) := by
  rw [norm_dyadicSlice_eq hp, dyadicWeight_eq_card_rpow p q jk.1 jk.2]
  have hcard : 0 ≤ ((dyadicInterval jk.1 jk.2).card : ℝ) := Nat.cast_nonneg _
  have hsum : 0 ≤ ∑ l ∈ dyadicInterval jk.1 jk.2, |x l| ^ p.toReal :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [Real.mul_rpow (Real.rpow_nonneg hcard _) (Real.rpow_nonneg hsum _),
    ← Real.rpow_mul hcard, mul_comm (q⁻¹.toReal - p⁻¹.toReal),
    ← Real.rpow_mul hsum, one_div_mul_eq_div]

/-- Explicit dyadic series characterization of `MemBourgainMorrey p q r x` for finite exponents
$1 \le p < \infty$ and $1 \le r < \infty$. -/
theorem memBourgainMorrey_iff_summable {p q r : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    [Fact (1 ≤ r)] (hr : r ≠ ∞) {x : ℤ → ℝ} :
    MemBourgainMorrey p q r x ↔
      Summable fun jk : ℕ × ℤ ↦
        ((dyadicInterval jk.1 jk.2).card : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) *
          (∑ l ∈ dyadicInterval jk.1 jk.2, |x l| ^ p.toReal) ^ (r.toReal / p.toReal) := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  rw [memBourgainMorrey_def, memℓp_gen_iff (ENNReal.toReal_pos hr0 hr)]
  exact summable_congr fun jk ↦ norm_dyadicSlice_rpow_eq hp x jk

/-! ### Section 4: Bundled Banach space `BourgainMorreySeq p q r` -/

/-- The discrete Bourgain–Morrey sequence space $\ell^p_{q, r}(\mathbb{Z})$, consisting of
real-valued sequences $x : \mathbb{Z} \to \mathbb{R}$ satisfying `MemBourgainMorrey p q r x`. -/
@[ext]
structure BourgainMorreySeq (p q r : ℝ≥0∞) [Fact (1 ≤ p)] : Type where
  /-- Underlying real-valued sequence on $\mathbb{Z}$. -/
  toFun : ℤ → ℝ
  /-- Proof that the weighted dyadic local slices belong to
  $\ell^r(\mathbb{N}_0 \times \mathbb{Z})$. -/
  mem' : MemBourgainMorrey p q r toFun

namespace BourgainMorreySeq

section Algebra

variable {p q r : ℝ≥0∞} [Fact (1 ≤ p)]

instance instFunLike : FunLike (BourgainMorreySeq p q r) ℤ ℝ where
  coe := BourgainMorreySeq.toFun
  coe_injective x y h := by cases x; cases y; congr

/-- Coercion of `x : BourgainMorreySeq p q r` to `ℤ → ℝ`. -/
@[simp] theorem toFun_eq_coe (x : BourgainMorreySeq p q r) : x.toFun = ⇑x := rfl

/-- Constructor application lemma for `BourgainMorreySeq`. -/
@[simp, grind =]
theorem mk_apply (x : ℤ → ℝ) (hx : MemBourgainMorrey p q r x) (k : ℤ) :
    (⟨x, hx⟩ : BourgainMorreySeq p q r) k = x k := rfl

/-- Every element `x : BourgainMorreySeq p q r` satisfies `MemBourgainMorrey p q r x`. -/
theorem mem (x : BourgainMorreySeq p q r) : MemBourgainMorrey p q r x := x.mem'

instance instAddCommGroup : AddCommGroup (BourgainMorreySeq p q r) where
  zero := ⟨0, by exact MemBourgainMorrey.zero p q r⟩
  add x y := ⟨⇑x + ⇑y, by exact x.mem.add y.mem⟩
  neg x := ⟨-⇑x, by exact x.mem.neg⟩
  sub x y := ⟨⇑x - ⇑y, by exact x.mem.sub y.mem⟩
  nsmul n x := ⟨n • ⇑x, by
    have heq : n • ⇑x = (n : ℝ) • ⇑x := by ext k; simp [nsmul_eq_mul]
    exact heq ▸ x.mem.smul (n : ℝ)⟩
  zsmul n x := ⟨n • ⇑x, by
    have heq : n • ⇑x = (n : ℝ) • ⇑x := by ext k; simp [zsmul_eq_mul]
    exact heq ▸ x.mem.smul (n : ℝ)⟩
  add_assoc x y z := by ext k; exact add_assoc (x k) (y k) (z k)
  zero_add x := by ext k; exact zero_add (x k)
  add_zero x := by ext k; exact add_zero (x k)
  nsmul_zero x := by ext k; exact zero_nsmul (x k)
  nsmul_succ n x := by ext k; exact succ_nsmul (x k) n
  zsmul_zero' x := by ext k; exact zero_zsmul (x k)
  zsmul_succ' n x := by
    ext k; change (((n + 1 : ℕ) : ℤ) • x k) = (n : ℤ) • x k + x k
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
  zsmul_neg' n x := by
    ext k; change Int.negSucc n • x k = -((n.succ : ℤ) • x k)
    rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel x := by ext k; exact neg_add_cancel (x k)
  add_comm x y := by ext k; exact add_comm (x k) (y k)
  sub_eq_add_neg x y := by ext k; exact sub_eq_add_neg (x k) (y k)

instance instModule : Module ℝ (BourgainMorreySeq p q r) where
  smul c x := ⟨c • ⇑x, by exact x.mem.smul c⟩
  one_smul x := by ext k; exact one_smul ℝ (x k)
  mul_smul a b x := by ext k; exact mul_smul a b (x k)
  smul_zero a := by ext k; exact smul_zero (M := ℝ) a
  smul_add a x y := by ext k; exact mul_add a (x k) (y k)
  add_smul a b x := by ext k; exact add_mul a b (x k)
  zero_smul x := by ext k; exact zero_mul (x k)

/-- Coercion of `0` to `ℤ → ℝ`. -/
@[simp, grind =] theorem coe_zero : ⇑(0 : BourgainMorreySeq p q r) = 0 := rfl
/-- Coercion of `x + y` to `ℤ → ℝ`. -/
@[simp, grind =] theorem coe_add (x y : BourgainMorreySeq p q r) : ⇑(x + y) = ⇑x + ⇑y := rfl
/-- Coercion of `-x` to `ℤ → ℝ`. -/
@[simp, grind =] theorem coe_neg (x : BourgainMorreySeq p q r) : ⇑(-x) = -⇑x := rfl
/-- Coercion of `x - y` to `ℤ → ℝ`. -/
@[simp, grind =] theorem coe_sub (x y : BourgainMorreySeq p q r) : ⇑(x - y) = ⇑x - ⇑y := rfl
/-- Coercion of `c • x` to `ℤ → ℝ`. -/
@[simp, grind =] theorem coe_smul (c : ℝ) (x : BourgainMorreySeq p q r) : ⇑(c • x) = c • ⇑x := rfl

/-- Evaluation of `0` at `k`. -/
@[simp, grind =] theorem zero_apply (k : ℤ) : (0 : BourgainMorreySeq p q r) k = 0 := rfl
/-- Evaluation of `x + y` at `k`. -/
@[simp, grind =]
theorem add_apply (x y : BourgainMorreySeq p q r) (k : ℤ) : (x + y) k = x k + y k := rfl
/-- Evaluation of `-x` at `k`. -/
@[simp, grind =] theorem neg_apply (x : BourgainMorreySeq p q r) (k : ℤ) : (-x) k = -x k := rfl
/-- Evaluation of `x - y` at `k`. -/
@[simp, grind =]
theorem sub_apply (x y : BourgainMorreySeq p q r) (k : ℤ) : (x - y) k = x k - y k := rfl
/-- Evaluation of `c • x` at `k`. -/
@[simp, grind =]
theorem smul_apply (c : ℝ) (x : BourgainMorreySeq p q r) (k : ℤ) : (c • x) k = c * x k := rfl

/-- Coercion of a finite sum in `BourgainMorreySeq p q r` to `ℤ → ℝ`. -/
@[simp, grind =]
theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → BourgainMorreySeq p q r) :
    ⇑(∑ i ∈ s, f i) = ∑ i ∈ s, ⇑(f i) :=
  map_sum ({ toFun := DFunLike.coe, map_zero' := coe_zero, map_add' := coe_add } :
    BourgainMorreySeq p q r →+ (ℤ → ℝ)) f s

/-- Coordinate evaluation of a finite sum in `BourgainMorreySeq p q r`. -/
@[simp, grind =]
theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → BourgainMorreySeq p q r) (k : ℤ) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by rw [coe_sum, Finset.sum_apply]

/-- Indicator restriction $x \cdot \mathbf{1}_U$ of $x \in \ell^p_{q, r}(\mathbb{Z})$ to an
arbitrary subset $U \subseteq \mathbb{Z}$. -/
def indicatorRestr (U : Set ℤ) [DecidablePred (· ∈ U)]
    (x : BourgainMorreySeq p q r) : BourgainMorreySeq p q r where
  toFun l := if l ∈ U then x l else 0
  mem' := by exact x.mem.of_abs_le fun l ↦ by split_ifs <;> simp

/-- Coordinate formula for `indicatorRestr U x`. -/
@[simp, grind =]
theorem indicatorRestr_apply (U : Set ℤ) [DecidablePred (· ∈ U)]
    (x : BourgainMorreySeq p q r) (l : ℤ) :
    indicatorRestr U x l = if l ∈ U then x l else 0 := rfl

/-- Underlying element of the ambient dyadic $\ell^r(\ell^p)$ sequence space associated to
`x : BourgainMorreySeq p q r`. -/
def toDyadicLpElem (x : BourgainMorreySeq p q r) :
    lp (fun jk : ℕ × ℤ ↦ lp (fun _ : dyadicInterval jk.1 jk.2 ↦ ℝ) p) r :=
  ⟨dyadicSlice p q ⇑x, by exact x.mem⟩

private theorem toDyadicLpElem_add (x y : BourgainMorreySeq p q r) :
    toDyadicLpElem (x + y) = toDyadicLpElem x + toDyadicLpElem y := by
  ext jk l; simp only [toDyadicLpElem, coe_add, dyadicSlice_add, lp.coeFn_add, Pi.add_apply]

private theorem toDyadicLpElem_neg (x : BourgainMorreySeq p q r) :
    toDyadicLpElem (-x) = -toDyadicLpElem x := by
  ext jk l; simp only [toDyadicLpElem, coe_neg, dyadicSlice_neg, lp.coeFn_neg, Pi.neg_apply]

private theorem toDyadicLpElem_smul (c : ℝ) (x : BourgainMorreySeq p q r) :
    toDyadicLpElem (c • x) = c • toDyadicLpElem x := by
  ext jk l; simp only [toDyadicLpElem, coe_smul, dyadicSlice_smul, lp.coeFn_smul, Pi.smul_apply]

private theorem toDyadicLpElem_injective :
    Function.Injective (toDyadicLpElem (p := p) (q := q) (r := r)) := by
  intro x y hxy; ext k
  have hmem : k ∈ dyadicInterval 0 k := by simp
  have h := congr_arg (fun z :
      lp (fun jk : ℕ × ℤ ↦ lp (fun _ : dyadicInterval jk.1 jk.2 ↦ ℝ) p) r ↦
    (z (0, k) : dyadicInterval 0 k → ℝ) ⟨k, hmem⟩) hxy
  simpa [toDyadicLpElem] using h

end Algebra

section BanachStructure

variable {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]

instance instNorm : Norm (BourgainMorreySeq p q r) where norm x := ‖toDyadicLpElem x‖

instance instNormedAddCommGroup : NormedAddCommGroup (BourgainMorreySeq p q r) where
  dist x y := dist (toDyadicLpElem x) (toDyadicLpElem y)
  edist x y := edist (toDyadicLpElem x) (toDyadicLpElem y)
  dist_self x := by exact dist_self (toDyadicLpElem x)
  dist_comm x y := by exact dist_comm (toDyadicLpElem x) (toDyadicLpElem y)
  dist_triangle x y z := by
    exact dist_triangle (toDyadicLpElem x) (toDyadicLpElem y) (toDyadicLpElem z)
  edist_dist x y := by exact edist_dist (toDyadicLpElem x) (toDyadicLpElem y)
  eq_of_dist_eq_zero h := by exact toDyadicLpElem_injective (eq_of_dist_eq_zero h)
  dist_eq x y := by
    change dist (toDyadicLpElem x) (toDyadicLpElem y) = ‖toDyadicLpElem (-x + y)‖
    rw [toDyadicLpElem_add, toDyadicLpElem_neg, dist_eq_norm_neg_add]

instance instNormedSpace : NormedSpace ℝ (BourgainMorreySeq p q r) where
  norm_smul_le c x := by
    change ‖toDyadicLpElem (c • x)‖ ≤ ‖c‖ * ‖toDyadicLpElem x‖
    rw [toDyadicLpElem_smul]; exact norm_smul_le c (toDyadicLpElem x)

/-- Linear isometric embedding of $\ell^p_{q, r}(\mathbb{Z})$ into the dyadic $\ell^r(\ell^p)$
sequence space $\ell^r(\mathbb{N}_0 \times \mathbb{Z}; \ell^p(I(j, k)))$. -/
def toDyadicLp :
    BourgainMorreySeq p q r →ₗᵢ[ℝ]
      lp (fun jk : ℕ × ℤ ↦ lp (fun _ : dyadicInterval jk.1 jk.2 ↦ ℝ) p) r where
  toFun := toDyadicLpElem
  map_add' := by exact toDyadicLpElem_add
  map_smul' c x := by exact toDyadicLpElem_smul c x
  norm_map' _ := by rfl

/-- Evaluation of `toDyadicLp x` at `jk` is `dyadicSlice p q x jk`. -/
@[simp, grind =]
theorem toDyadicLp_apply (x : BourgainMorreySeq p q r) (jk : ℕ × ℤ) :
    toDyadicLp x jk = dyadicSlice p q ⇑x jk := rfl

/-- `toDyadicLp` preserves norms identically. -/
@[simp]
theorem norm_toDyadicLp (x : BourgainMorreySeq p q r) : ‖toDyadicLp x‖ = ‖x‖ := rfl

/-- The range of `toDyadicLp` is closed in the ambient dyadic $\ell^r(\ell^p)$ space, cut out by
compatibility of rescaled slices across scales. -/
theorem isClosed_range_toDyadicLp :
    IsClosed (Set.range (toDyadicLp (p := p) (q := q) (r := r))) := by
  have hmem0 : ∀ k : ℤ, k ∈ dyadicInterval 0 k := fun k ↦ by simp
  let S : Set (lp (fun jk : ℕ × ℤ ↦ lp (fun _ : dyadicInterval jk.1 jk.2 ↦ ℝ) p) r) :=
    ⋂ (jk : ℕ × ℤ) (l : dyadicInterval jk.1 jk.2),
      {z | z jk l = dyadicWeight p q jk.1 * z (0, l.1) ⟨l.1, hmem0 l.1⟩}
  have hrange : Set.range (toDyadicLp (p := p) (q := q) (r := r)) = S := by
    ext z
    simp only [Set.mem_range, S, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, rfl⟩ jk l; simp
    · intro hz
      let x : ℤ → ℝ := fun k ↦ z (0, k) ⟨k, hmem0 k⟩
      have hslice : (z : ∀ jk : ℕ × ℤ, lp (fun _ : dyadicInterval jk.1 jk.2 ↦ ℝ) p) =
          dyadicSlice p q x := by ext jk l; exact hz jk l
      have hx : MemBourgainMorrey p q r x := by
        rw [memBourgainMorrey_def, ← hslice]; exact lp.memℓp z
      refine ⟨⟨x, hx⟩, ?_⟩
      ext jk l; simpa [x] using (hz jk l).symm
  rw [hrange]
  refine isClosed_iInter fun jk ↦ isClosed_iInter fun l ↦ isClosed_eq ?_ ?_
  · exact (lp.evalCLM ℝ _ p l).continuous.comp (lp.evalCLM ℝ _ r jk).continuous
  · exact continuous_const.mul
      ((lp.evalCLM ℝ _ p (⟨l.1, hmem0 l.1⟩ : dyadicInterval 0 l.1)).continuous.comp
        (lp.evalCLM ℝ _ r (0, l.1)).continuous)

/-- Completeness of the discrete Bourgain–Morrey sequence space $\ell^p_{q, r}(\mathbb{Z})$ for
all $1 \le p \le \infty$, $0 \le q \le \infty$, and $1 \le r \le \infty$. -/
instance instCompleteSpace : CompleteSpace (BourgainMorreySeq p q r) := by
  rw [completeSpace_iff_isComplete_univ,
    ← LinearIsometry.isComplete_image_iff (toDyadicLp (p := p) (q := q) (r := r)), Set.image_univ]
  exact isClosed_range_toDyadicLp.isComplete

/-! ### Section 5: Explicit norm formulas, lattice monotonicity, and operators -/

/-- Explicit uncurried dyadic series formula for `‖x‖ ^ r.toReal` when $1 \le p < \infty$ and
$1 \le r < \infty$. -/
theorem norm_rpow_eq_tsum (hp : p ≠ ∞) (hr : r ≠ ∞) (x : BourgainMorreySeq p q r) :
    ‖x‖ ^ r.toReal =
      ∑' jk : ℕ × ℤ,
        ((dyadicInterval jk.1 jk.2).card : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) *
          (∑ l ∈ dyadicInterval jk.1 jk.2, |x l| ^ p.toReal) ^ (r.toReal / p.toReal) := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  rw [← norm_toDyadicLp, lp.norm_rpow_eq_tsum (ENNReal.toReal_pos hr0 hr)]
  exact tsum_congr fun jk ↦ norm_dyadicSlice_rpow_eq hp ⇑x jk

/-- Explicit iterated dyadic series formula for the norm on $\ell^p_{q, r}(\mathbb{Z})$ when
$1 \le p < \infty$ and $1 \le r < \infty$:
$\|x\|_{\ell^p_{q, r}} = \left(\sum_{j=0}^\infty \sum_{k \in \mathbb{Z}} (2^j)^{r(1/q - 1/p)}
\left(\sum_{l \in I(j, k)} |x(l)|^p\right)^{r/p}\right)^{1/r}$. -/
theorem norm_eq_tsum_rpow (hp : p ≠ ∞) (hr : r ≠ ∞) (x : BourgainMorreySeq p q r) :
    ‖x‖ =
      (∑' j : ℕ, ∑' k : ℤ,
        ((2 : ℝ) ^ j) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) *
          (∑ l ∈ dyadicInterval j k, |x l| ^ p.toReal) ^ (r.toReal / p.toReal)) ^
        (1 / r.toReal) := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hsum : Summable fun jk : ℕ × ℤ ↦
      ((dyadicInterval jk.1 jk.2).card : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) *
        (∑ l ∈ dyadicInterval jk.1 jk.2, |x l| ^ p.toReal) ^ (r.toReal / p.toReal) :=
    (memBourgainMorrey_iff_summable hp hr).mp x.mem
  rw [← norm_toDyadicLp, lp.norm_eq_tsum_rpow (ENNReal.toReal_pos hr0 hr)]
  congr 1
  have heq : (∑' jk : ℕ × ℤ, ‖toDyadicLp x jk‖ ^ r.toReal) =
      ∑' jk : ℕ × ℤ,
        ((dyadicInterval jk.1 jk.2).card : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) *
          (∑ l ∈ dyadicInterval jk.1 jk.2, |x l| ^ p.toReal) ^ (r.toReal / p.toReal) :=
    tsum_congr fun jk ↦ norm_dyadicSlice_rpow_eq hp ⇑x jk
  rw [heq, hsum.tsum_prod' fun j ↦ hsum.prod_factor j]
  exact tsum_congr fun j ↦ tsum_congr fun k ↦ by simp [card_dyadicInterval]

/-- Partial-sum upper bound criterion for the norm on $\ell^p_{q, r}(\mathbb{Z})$ when
$r \ne \infty$: if every finite dyadic partial sum is at most $C^r$ ($C \ge 0$), then
$\|x\| \le C$. -/
theorem norm_le_of_forall_finset_sum_le (hp : p ≠ ∞) (hr : r ≠ ∞)
    {C : ℝ} (hC : 0 ≤ C) {x : BourgainMorreySeq p q r}
    (h : ∀ s : Finset (ℕ × ℤ),
      ∑ jk ∈ s,
        ((dyadicInterval jk.1 jk.2).card : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) *
          (∑ l ∈ dyadicInterval jk.1 jk.2, |x l| ^ p.toReal) ^ (r.toReal / p.toReal) ≤
        C ^ r.toReal) :
    ‖x‖ ≤ C := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  rw [← norm_toDyadicLp]
  refine lp.norm_le_of_forall_sum_le (ENNReal.toReal_pos hr0 hr) hC fun s ↦ ?_
  have hs : (∑ jk ∈ s, ‖toDyadicLp x jk‖ ^ r.toReal) =
      ∑ jk ∈ s,
        ((dyadicInterval jk.1 jk.2).card : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) *
          (∑ l ∈ dyadicInterval jk.1 jk.2, |x l| ^ p.toReal) ^ (r.toReal / p.toReal) :=
    Finset.sum_congr rfl fun jk _ ↦ norm_dyadicSlice_rpow_eq hp ⇑x jk
  rw [hs]; exact h s

/-- Lattice monotonicity of the Bourgain–Morrey norm: $|x(l)| \le |y(l)|$ everywhere implies
$\|x\| \le \|y\|$. -/
theorem norm_le_of_abs_le {x y : BourgainMorreySeq p q r}
    (h : ∀ l : ℤ, |x l| ≤ |y l|) : ‖x‖ ≤ ‖y‖ := by
  rw [← norm_toDyadicLp x, ← norm_toDyadicLp y]
  exact lp.norm_mono (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' (norm_dyadicSlice_le_of_abs_le h)

/-- Coordinate bound $|x(k)| \le \|x\|_{\ell^p_{q, r}}$ for every $k \in \mathbb{Z}$, obtained
from scale $j = 0$. -/
theorem norm_apply_le_norm (x : BourgainMorreySeq p q r) (k : ℤ) : |x k| ≤ ‖x‖ := by
  calc |x k| = ‖toDyadicLp x (0, k)‖ := (norm_dyadicSlice_zero_scale ⇑x k).symm
    _ ≤ ‖toDyadicLp x‖ :=
        lp.norm_apply_le_norm (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' (toDyadicLp x) (0, k)
    _ = ‖x‖ := rfl

/-- Coordinate evaluation functional $x \mapsto x(k)$ as a continuous linear map on
$\ell^p_{q, r}(\mathbb{Z})$. -/
def evalCLM (k : ℤ) : BourgainMorreySeq p q r →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x : BourgainMorreySeq p q r ↦ x k
      map_add' := by intro _ _; rfl
      map_smul' := by intro _ _; rfl }
    1 (by intro x; change |x k| ≤ 1 * ‖x‖; rw [one_mul]; exact norm_apply_le_norm x k)

/-- Coordinate evaluation `evalCLM k x = x k`. -/
@[simp, grind =]
theorem evalCLM_apply (k : ℤ) (x : BourgainMorreySeq p q r) : evalCLM k x = x k := rfl

/-- Operator norm bound `‖evalCLM k‖ ≤ 1`. -/
theorem norm_evalCLM_le (k : ℤ) : ‖evalCLM (p := p) (q := q) (r := r) k‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Indicator restriction is norm-contractive: `‖indicatorRestr U x‖ ≤ ‖x‖`. -/
theorem norm_indicatorRestr_le (U : Set ℤ) [DecidablePred (· ∈ U)]
    (x : BourgainMorreySeq p q r) : ‖indicatorRestr U x‖ ≤ ‖x‖ :=
  norm_le_of_abs_le fun l ↦ by rw [indicatorRestr_apply]; split_ifs <;> simp

/-- Continuous linear coordinate projection retaining coordinates in a finite set
$A \subset \mathbb{Z}$ and zeroing all coordinates outside $A$. -/
def finsetProj (A : Finset ℤ) : BourgainMorreySeq p q r →L[ℝ] BourgainMorreySeq p q r :=
  LinearMap.mkContinuous
    { toFun := fun x : BourgainMorreySeq p q r ↦ indicatorRestr (A : Set ℤ) x
      map_add' := by
        intro x y; apply DFunLike.coe_injective; ext l
        simp only [coe_add, Pi.add_apply, indicatorRestr_apply, Finset.mem_coe]
        split_ifs <;> ring
      map_smul' := by
        intro c x; apply DFunLike.coe_injective; ext l
        simp only [RingHom.id_apply, coe_smul, Pi.smul_apply, smul_eq_mul,
          indicatorRestr_apply, Finset.mem_coe]
        split_ifs <;> ring }
    1 (by intro x; rw [one_mul]; exact norm_indicatorRestr_le (A : Set ℤ) x)

/-- Coordinate formula for `finsetProj A x`. -/
@[simp, grind =]
theorem finsetProj_apply (A : Finset ℤ) (x : BourgainMorreySeq p q r) (l : ℤ) :
    finsetProj A x l = if l ∈ A then x l else 0 := rfl

/-- Operator norm bound `‖finsetProj A‖ ≤ 1`. -/
theorem norm_finsetProj_le (A : Finset ℤ) :
    ‖finsetProj (p := p) (q := q) (r := r) A‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Idempotence of `finsetProj A`. -/
@[simp]
theorem finsetProj_idem (A : Finset ℤ) (x : BourgainMorreySeq p q r) :
    finsetProj A (finsetProj A x) = finsetProj A x := by
  apply DFunLike.coe_injective; ext l; simp only [finsetProj_apply]; split_ifs <;> rfl

end BanachStructure

/-! ### Section 6: Point masses, canonical unit vectors, and Example 3.7 -/

section UnitVectors

variable {p q r : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Norm of a dyadic slice of a point mass `Pi.single m c`: at each scale $j$, only the unique
cell $k = \mathrm{dyadicIndex}(j, m)$ contributes, with norm $|c| \cdot 2^{j(1/q - 1/p)}$. -/
theorem norm_dyadicSlice_single (m : ℤ) (c : ℝ) (jk : ℕ × ℤ) :
    ‖dyadicSlice p q (Pi.single m c) jk‖ =
      if jk.2 = dyadicIndex jk.1 m then |c| * dyadicWeight p q jk.1 else 0 := by
  have hp0 : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  rcases jk with ⟨j, k⟩; dsimp only
  split_ifs with hk
  · have hm : m ∈ dyadicInterval j k := mem_dyadicInterval_iff_dyadicIndex.mpr hk.symm
    have hsingle : dyadicSlice p q (Pi.single m c) (j, k) =
        lp.single p (⟨m, hm⟩ : dyadicInterval j k) (dyadicWeight p q j * c) := by
      ext ⟨l, hl⟩; simp only [dyadicSlice_apply, lp.single_apply]
      by_cases hlm : l = m
      · subst hlm; simp
      · rw [Pi.single_eq_of_ne hlm, mul_zero,
          Pi.single_eq_of_ne (fun h : (⟨l, hl⟩ : dyadicInterval j k) = ⟨m, hm⟩ ↦
            hlm (congr_arg Subtype.val h))]
    rw [hsingle, lp.norm_single hp0, Real.norm_eq_abs, abs_mul,
      abs_of_pos (dyadicWeight_pos p q j), mul_comm]
  · have hzero : dyadicSlice p q (Pi.single m c) (j, k) = 0 := by
      ext ⟨l, hl⟩
      simp [Pi.single_eq_of_ne (fun h : l = m ↦
        hk (h ▸ mem_dyadicInterval_iff_dyadicIndex.mp hl).symm)]
    rw [hzero, lp.norm_zero]

end UnitVectors
end BourgainMorreySeq

section
variable {p q r : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Point masses `Pi.single m c` belong to $\ell^p_{q, r}(\mathbb{Z})$ whenever
$1 \le p < q \le \infty$ and $1 \le r \le \infty$. -/
theorem memBourgainMorrey_single
    (hpq : p < q) [Fact (1 ≤ r)] (m : ℤ) (c : ℝ) :
    MemBourgainMorrey p q r (Pi.single m c) := by
  have hexp : q⁻¹.toReal - p⁻¹.toReal < 0 := inv_toReal_sub_inv_toReal_neg hpq
  have hbase_lt : (2 : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hexp
  rw [memBourgainMorrey_def]
  rcases eq_or_ne r ∞ with rfl | hr
  · rw [memℓp_infty_iff]
    refine ⟨|c|, ?_⟩
    rintro _ ⟨jk, rfl⟩; dsimp only; rw [BourgainMorreySeq.norm_dyadicSlice_single]
    split_ifs
    · have hwle : dyadicWeight p q jk.1 ≤ 1 := by
        rw [dyadicWeight_eq_rpow_pow]; exact pow_le_one₀ (by positivity) hbase_lt.le
      exact (mul_le_mul_of_nonneg_left hwle (abs_nonneg c)).trans_eq (mul_one _)
    · exact abs_nonneg c
  · have hrpos : 0 < r.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' hr
    rw [memℓp_gen_iff hrpos]
    let f : ℕ × ℤ → ℝ := fun jk ↦ ‖dyadicSlice p q (Pi.single m c) jk‖ ^ r.toReal
    change Summable f
    let g : ℕ → ℕ × ℤ := fun j ↦ (j, dyadicIndex j m)
    have hg : Function.Injective g := fun _ _ h ↦ congr_arg Prod.fst h
    have hsupp : ∀ jk ∉ Set.range g, f jk = 0 := by
      rintro ⟨j, k⟩ hnot
      have hk : k ≠ dyadicIndex j m := fun h ↦ hnot ⟨j, Prod.ext rfl h.symm⟩
      dsimp [f]
      rw [BourgainMorreySeq.norm_dyadicSlice_single, ite_eq_right hk, Real.zero_rpow hrpos.ne']
    rw [← hg.summable_iff hsupp]
    have hratio_lt : (2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (mul_neg_of_pos_of_neg hrpos hexp)
    refine ((summable_geometric_of_lt_one (by positivity) hratio_lt).mul_left
      (|c| ^ r.toReal)).congr fun j ↦ ?_
    dsimp [Function.comp_def, f, g]
    rw [BourgainMorreySeq.norm_dyadicSlice_single, ite_eq_left rfl,
      Real.mul_rpow (abs_nonneg c) (dyadicWeight_nonneg p q j), dyadicWeight,
      ← Real.rpow_mul (by positivity), mul_comm (q⁻¹.toReal - p⁻¹.toReal), two_pow_rpow_eq]

end

namespace BourgainMorreySeq
section UnitVectors
variable {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]

/-- Point-mass element $c e^m \in \ell^p_{q, r}(\mathbb{Z})$ for $1 \le p < q \le \infty$ and
$1 \le r \le \infty$. -/
def single (hpq : p < q) (m : ℤ) (c : ℝ) : BourgainMorreySeq p q r :=
  ⟨Pi.single m c, by exact memBourgainMorrey_single hpq m c⟩

/-- Canonical unit vector $e^m \in \ell^p_{q, r}(\mathbb{Z})$ for $1 \le p < q \le \infty$ and
$1 \le r \le \infty$. -/
def unitVec (hpq : p < q) (m : ℤ) : BourgainMorreySeq p q r := single hpq m 1

/-- Coercion of `single hpq m c` to `ℤ → ℝ`. -/
@[simp, grind =]
theorem coe_single (hpq : p < q) (m : ℤ) (c : ℝ) :
    ⇑(single (r := r) hpq m c) = Pi.single m c := rfl

/-- Coordinate evaluation of `single hpq m c`. -/
@[simp, grind =]
theorem single_apply (hpq : p < q) (m : ℤ) (c : ℝ) (k : ℤ) :
    single (r := r) hpq m c k = (Pi.single m c : ℤ → ℝ) k := rfl

/-- Diagonal evaluation `single hpq m c m = c`. -/
theorem single_self (hpq : p < q) (m : ℤ) (c : ℝ) :
    single (r := r) hpq m c m = c := by rw [single_apply, Pi.single_eq_same]

/-- Off-diagonal evaluation `single hpq m c k = 0` for `k ≠ m`. -/
theorem single_of_ne (hpq : p < q) (m : ℤ) (c : ℝ) {k : ℤ} (h : k ≠ m) :
    single (r := r) hpq m c k = 0 := by rw [single_apply, Pi.single_eq_of_ne h]

/-- `single hpq m 0 = 0`. -/
@[simp]
theorem single_zero (hpq : p < q) (m : ℤ) : single (r := r) hpq m 0 = 0 := by ext k; simp

/-- `single` is additive in the scalar amplitude. -/
@[simp]
theorem single_add (hpq : p < q) (m : ℤ) (a b : ℝ) :
    single (r := r) hpq m (a + b) = single hpq m a + single hpq m b := by
  ext k; simp [Pi.single_add]

/-- `single` commutes with real scalar multiplication. -/
@[simp]
theorem single_smul (hpq : p < q) (m : ℤ) (a c : ℝ) :
    single (r := r) hpq m (a * c) = a • single hpq m c := by ext k; simp [Pi.single_apply, mul_ite]

/-- Coercion of `unitVec hpq m` to `ℤ → ℝ` is `unitSeq m`. -/
@[simp, grind =]
theorem coe_unitVec (hpq : p < q) (m : ℤ) : ⇑(unitVec (r := r) hpq m) = unitSeq m := rfl

/-- Coordinate evaluation of `unitVec hpq m`. -/
@[simp, grind =]
theorem unitVec_apply (hpq : p < q) (m k : ℤ) :
    unitVec (r := r) hpq m k = if k = m then 1 else 0 := by simp [unitVec, Pi.single_apply]

/-- Diagonal evaluation `unitVec hpq m m = 1`. -/
theorem unitVec_self (hpq : p < q) (m : ℤ) : unitVec (r := r) hpq m m = 1 := by
  rw [unitVec_apply, ite_eq_left rfl]

/-- Off-diagonal evaluation `unitVec hpq m k = 0` for `k ≠ m`. -/
theorem unitVec_of_ne (hpq : p < q) {m k : ℤ} (h : k ≠ m) :
    unitVec (r := r) hpq m k = 0 := by rw [unitVec_apply, ite_eq_right h]

/-- Every point mass `single hpq m c` equals `c • unitVec hpq m`. -/
theorem single_eq_smul_unitVec (hpq : p < q) (m : ℤ) (c : ℝ) :
    single (r := r) hpq m c = c • unitVec hpq m := by
  ext k; simp [unitVec, Pi.single_apply, mul_ite]

private def cellShiftEquiv (m : ℤ) : ℕ × ℤ ≃ ℕ × ℤ where
  toFun jk := (jk.1, jk.2 + dyadicIndex jk.1 m)
  invFun jk := (jk.1, jk.2 - dyadicIndex jk.1 m)
  left_inv jk := by simp
  right_inv jk := by simp

/-- Every canonical unit vector $e^k$ has the same $\ell^p_{q, r}$-norm as $e^0$, for all
$1 \le p < q \le \infty$ and $1 \le r \le \infty$. -/
theorem norm_unitVec_eq (hpq : p < q) (k : ℤ) :
    ‖unitVec (r := r) hpq k‖ = ‖unitVec (r := r) hpq 0‖ := by
  have hnorm_eq : ∀ jk : ℕ × ℤ,
      ‖toDyadicLp (unitVec (r := r) hpq k) (cellShiftEquiv k jk)‖ =
        ‖toDyadicLp (unitVec (r := r) hpq 0) jk‖ := by
    rintro ⟨j, n⟩
    rw [toDyadicLp_apply, toDyadicLp_apply, coe_unitVec, coe_unitVec, unitSeq_def, unitSeq_def,
      norm_dyadicSlice_single, norm_dyadicSlice_single]
    have hidx0 : dyadicIndex j 0 = 0 := by simp [dyadicIndex]
    have heq : (n + dyadicIndex j k = dyadicIndex j k) ↔ (n = 0) := by omega
    simp [cellShiftEquiv, hidx0, heq]
  rcases eq_or_ne r ∞ with rfl | hr
  · rw [← norm_toDyadicLp (unitVec hpq k), ← norm_toDyadicLp (unitVec hpq 0),
      lp.norm_eq_ciSup, lp.norm_eq_ciSup, ← (cellShiftEquiv k).iSup_comp]
    exact iSup_congr hnorm_eq
  · have hrpos : 0 < r.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' hr
    rw [← norm_toDyadicLp (unitVec hpq k), ← norm_toDyadicLp (unitVec hpq 0),
      lp.norm_eq_tsum_rpow hrpos, lp.norm_eq_tsum_rpow hrpos]
    congr 1; rw [← (cellShiftEquiv k).tsum_eq]
    exact tsum_congr fun jk ↦ by rw [hnorm_eq jk]

/-- Norm of any point mass `single hpq k c` in terms of `‖unitVec hpq 0‖`. -/
theorem norm_single (hpq : p < q) (k : ℤ) (c : ℝ) :
    ‖single (r := r) hpq k c‖ = |c| * ‖unitVec (r := r) hpq 0‖ := by
  rw [single_eq_smul_unitVec, norm_smul, Real.norm_eq_abs, norm_unitVec_eq hpq k]

/-- Lower bound `1 ≤ ‖unitVec hpq k‖` for every canonical unit vector. -/
theorem one_le_norm_unitVec (hpq : p < q) (k : ℤ) :
    1 ≤ ‖unitVec (r := r) hpq k‖ := by simpa using norm_apply_le_norm (unitVec (r := r) hpq k) k

/-- Strict positivity of `‖unitVec hpq k‖`. -/
theorem norm_unitVec_pos (hpq : p < q) (k : ℤ) : 0 < ‖unitVec (r := r) hpq k‖ :=
  zero_lt_one.trans_le (one_le_norm_unitVec hpq k)

/-- Geometric series formula for the dyadic norm of the canonical unit vector $e^0$:
$\|e^0\|_{\ell^p_{q, r}} = \left(\sum_{j=0}^\infty (2^{r(1/q - 1/p)})^j\right)^{1/r}$ for
$1 \le p < q \le \infty$ and $1 \le r < \infty$. -/
theorem norm_unitVec_zero_eq_tsum (hpq : p < q) (hr : r ≠ ∞) :
    ‖unitVec (r := r) hpq 0‖ =
      (∑' j : ℕ, ((2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal))) ^ j) ^ (1 / r.toReal) := by
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' hr
  rw [← norm_toDyadicLp, lp.norm_eq_tsum_rpow hrpos]
  congr 1
  let f : ℕ × ℤ → ℝ := fun jk ↦ ‖dyadicSlice p q (Pi.single 0 1) jk‖ ^ r.toReal
  change (∑' jk : ℕ × ℤ, f jk) = _
  let g : ℕ → ℕ × ℤ := fun j ↦ (j, 0)
  have hg : Function.Injective g := fun _ _ h ↦ congr_arg Prod.fst h
  have hsupp : Function.support f ⊆ Set.range g := by
    rintro ⟨j, k⟩ hmem
    rw [Function.mem_support] at hmem
    by_contra hnot
    have hk : k ≠ 0 := fun h ↦ hnot ⟨j, Prod.ext rfl h.symm⟩
    have hidx : dyadicIndex j 0 = 0 := by simp [dyadicIndex]
    exact hmem (by dsimp [f]; rw [norm_dyadicSlice_single, hidx, ite_eq_right hk,
      Real.zero_rpow hrpos.ne'])
  rw [← hg.tsum_eq hsupp]
  refine tsum_congr fun j ↦ ?_
  dsimp [f, g]
  have hidx : dyadicIndex j 0 = 0 := by simp [dyadicIndex]
  rw [norm_dyadicSlice_single, ite_eq_left hidx.symm, abs_one, one_mul, dyadicWeight,
    ← Real.rpow_mul (by positivity), mul_comm (q⁻¹.toReal - p⁻¹.toReal), two_pow_rpow_eq]

/-- Closed-form evaluation of `‖unitVec hpq 0‖` via summing the convergent geometric series:
$\|e^0\|_{\ell^p_{q, r}} = (1 - 2^{r(1/q - 1/p)})^{-1/r}$ for $1 \le p < q \le \infty$ and
$1 \le r < \infty$. -/
theorem norm_unitVec_zero_eq (hpq : p < q) (hr : r ≠ ∞) :
    ‖unitVec (r := r) hpq 0‖ =
      (1 - (2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal))) ^ (-1 / r.toReal) := by
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' hr
  have hexp : q⁻¹.toReal - p⁻¹.toReal < 0 := inv_toReal_sub_inv_toReal_neg hpq
  have hlt : (2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (mul_neg_of_pos_of_neg hrpos hexp)
  have hsub_pos : 0 < 1 - (2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) := sub_pos.mpr hlt
  rw [norm_unitVec_zero_eq_tsum hpq hr, tsum_geometric_of_lt_one (by positivity) hlt,
    Real.inv_rpow hsub_pos.le, ← Real.rpow_neg hsub_pos.le, neg_div]

/-! ### Section 7: Inclusion of finitely supported sequences `c₀₀(ℤ)` -/

end UnitVectors
end BourgainMorreySeq

section
variable {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]

/-- Every finitely supported sequence $x \in c_{00}(\mathbb{Z})$ belongs to
$\ell^p_{q, r}(\mathbb{Z})$ whenever $1 \le p < q \le \infty$ and $1 \le r \le \infty$. -/
theorem memBourgainMorrey_of_mem_finitelySupportedSeq
    (hpq : p < q) {x : ℤ → ℝ} (hx : x ∈ finitelySupportedSeq) :
    MemBourgainMorrey p q r x := by
  have hfin : (Function.support x).Finite := mem_finitelySupportedSeq_iff_support_finite.mp hx
  let y : BourgainMorreySeq p q r :=
    ∑ j ∈ hfin.toFinset, x j • BourgainMorreySeq.unitVec hpq j
  have hxy : ⇑y = x := by
    rw [BourgainMorreySeq.coe_sum]
    simpa [y] using (eq_sum_smul_unitSeq_of_support_subset (x := x) (A := hfin.toFinset)
      (by simp)).symm
  exact hxy ▸ y.mem

end

namespace BourgainMorreySeq
section UnitVectors
variable {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]

/-- Canonical $\mathbb{R}$-linear inclusion
$c_{00}(\mathbb{Z}) \hookrightarrow \ell^p_{q, r}(\mathbb{Z})$ for $1 \le p < q \le \infty$ and
$1 \le r \le \infty$. -/
def ofFinitelySupported (hpq : p < q) :
    finitelySupportedSeq →ₗ[ℝ] BourgainMorreySeq p q r where
  toFun x := ⟨x.1, by exact memBourgainMorrey_of_mem_finitelySupportedSeq hpq x.2⟩
  map_add' _ _ := by ext k; rfl
  map_smul' _ _ := by ext k; rfl

/-- Coordinate evaluation of `ofFinitelySupported hpq x`. -/
@[simp, grind =]
theorem ofFinitelySupported_apply (hpq : p < q) (x : finitelySupportedSeq) (k : ℤ) :
    ofFinitelySupported (r := r) hpq x k = x.1 k := rfl

/-- Coercion of `ofFinitelySupported hpq x` to `ℤ → ℝ`. -/
@[simp]
theorem coe_ofFinitelySupported (hpq : p < q) (x : finitelySupportedSeq) :
    ⇑(ofFinitelySupported (r := r) hpq x) = x.1 := rfl

/-- Injectivity of `ofFinitelySupported hpq`. -/
theorem ofFinitelySupported_injective (hpq : p < q) :
    Function.Injective (ofFinitelySupported (r := r) hpq) := by
  intro x y hxy; ext k; exact congr_arg (fun z : BourgainMorreySeq p q r ↦ z k) hxy

/-- Mapping a canonical unit sequence through `ofFinitelySupported hpq` yields `unitVec hpq j`. -/
@[simp]
theorem ofFinitelySupported_unitSeq (hpq : p < q) (j : ℤ) :
    ofFinitelySupported (r := r) hpq ⟨unitSeq j, unitSeq_mem_finitelySupportedSeq j⟩ =
      unitVec hpq j := by ext k; simp [unitSeq_apply]

/-- For every finite set $A \subset \mathbb{Z}$, the coordinate projection `finsetProj A x`
expands as the finite linear combination $\sum_{j \in A} x(j) e^j$. -/
theorem finsetProj_eq_sum_unitVec (hpq : p < q) (A : Finset ℤ) (x : BourgainMorreySeq p q r) :
    finsetProj A x = ∑ j ∈ A, x j • unitVec hpq j := by
  apply DFunLike.coe_injective; ext k
  rw [finsetProj_apply, sum_apply]
  simp only [smul_apply, unitVec_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]

/-- Every finite-set coordinate projection `finsetProj A x` lies in the range of
`ofFinitelySupported hpq`. -/
theorem finsetProj_mem_range_ofFinitelySupported (hpq : p < q) (A : Finset ℤ)
    (x : BourgainMorreySeq p q r) :
    finsetProj A x ∈ LinearMap.range (ofFinitelySupported (r := r) hpq) := by
  have hfin : (Function.support ⇑(finsetProj A x)).Finite := by
    refine A.finite_toSet.subset fun l hl ↦ ?_
    rw [Function.mem_support, finsetProj_apply] at hl
    rw [Finset.mem_coe]
    by_contra hnot
    rw [ite_eq_right hnot] at hl
    exact hl rfl
  refine ⟨⟨⇑(finsetProj A x), mem_finitelySupportedSeq_iff_support_finite.mpr hfin⟩, ?_⟩
  ext k; rfl

end UnitVectors

end BourgainMorreySeq

end Papers.arxiv_2602_00322
