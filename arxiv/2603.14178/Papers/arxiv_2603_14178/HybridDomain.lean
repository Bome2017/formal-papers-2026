module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hafida Abbas, Abdelhalim Azzouz, Gauhar
   Rahman, Khidir Shaib Mohamed, "A fractional variational problem on a continuous-discrete time
   scale: coercivity and weak solvability", arXiv:2603.14178v2, https://arxiv.org/abs/2603.14178.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Hybrid Continuous-Discrete Domain and Borel Measure

This module formalizes the hybrid continuous-discrete domain
$\mathbb{T} = [0, 1] \cup \{2, 3, \dots, N + 1\}$, phase separation bounds, and the positive finite
Borel measure $\mu = \mathbf{1}_{[0, 1]}(x)\,dx + \sum_{k=2}^{N+1} \delta_k$ from Section 2.1 of
Hafida Abbas, Abdelhalim Azzouz, Gauhar Rahman, and Khidir Shaib Mohamed, *A fractional variational
problem on a continuous-discrete time scale: coercivity and weak solvability*
(`arXiv:2603.14178v2`).

## Main declarations

- **Hybrid domain, discrete nodes, and phase separation**:
  - `Papers.«arxiv-2603.14178».hybridDiscreteNodes`,
    `Papers.«arxiv-2603.14178».card_hybridDiscreteNodes`,
    `Papers.«arxiv-2603.14178».hybridNodeNat`, `Papers.«arxiv-2603.14178».hybridNode`,
    `Papers.«arxiv-2603.14178».hybridNodeEquiv`,
    `Papers.«arxiv-2603.14178».sum_hybridDiscreteNodes_eq_sum_fin`,
    `Papers.«arxiv-2603.14178».sum_hybridDiscreteNodes_real_eq_sum_fin`,
    `Papers.«arxiv-2603.14178».sum_offDiag_hybridDiscreteNodes_eq_sum_fin`.
  - `Papers.«arxiv-2603.14178».hybridDiscretePhase`, `Papers.«arxiv-2603.14178».hybridDomain`,
    `Papers.«arxiv-2603.14178».disjoint_Icc_hybridDiscretePhase`,
    `Papers.«arxiv-2603.14178».disjoint_Ioo_hybridDiscretePhase`,
    `Papers.«arxiv-2603.14178».natCast_sub_bounds_of_mem_hybridDiscreteNodes`,
    `Papers.«arxiv-2603.14178».one_le_abs_natCast_sub_of_mem_hybridDiscreteNodes`,
    `Papers.«arxiv-2603.14178».abs_natCast_sub_le_of_mem_hybridDiscreteNodes`,
    `Papers.«arxiv-2603.14178».hybridNode_sub_bounds`,
    `Papers.«arxiv-2603.14178».one_le_abs_hybridNode_sub`,
    `Papers.«arxiv-2603.14178».abs_hybridNode_sub_le`.
- **Hybrid Borel measure, measurability, integrability, and single-variable integrals**:
  - `Papers.«arxiv-2603.14178».hybridMeasure`, `Papers.«arxiv-2603.14178».hybridMeasure_apply`,
    `Papers.«arxiv-2603.14178».hybridMeasure_compl_hybridDomain`,
    `Papers.«arxiv-2603.14178».hybridMeasure_univ`,
    `Papers.«arxiv-2603.14178».instIsFiniteMeasureHybridMeasure`.
  - `Papers.«arxiv-2603.14178».ae_eq_hybridMeasure_iff`,
    `Papers.«arxiv-2603.14178».aestronglyMeasurable_hybridMeasure_iff`,
    `Papers.«arxiv-2603.14178».aemeasurable_hybridMeasure_iff`,
    `Papers.«arxiv-2603.14178».integrable_hybridMeasure_iff`,
    `Papers.«arxiv-2603.14178».lintegral_hybridMeasure`,
    `Papers.«arxiv-2603.14178».integral_hybridMeasure`,
    `Papers.«arxiv-2603.14178».integral_hybridMeasure_intervalIntegral`.

## Source correspondence

Formalizes the domain and single-integral measure setup of Hafida Abbas, Abdelhalim Azzouz,
Gauhar Rahman, and Khidir Shaib Mohamed, *A fractional variational problem on a continuous-discrete
time scale: coercivity and weak solvability* (`arXiv:2603.14178v2`):

- Section 2.1 (`\eqref{eq:def-mu}`, lines 105–118): `hybridDiscreteNodes`, `hybridDiscretePhase`,
  `hybridDomain`, `hybridMeasure`, `hybridMeasure_apply`, `integral_hybridMeasure`.
- Sections 2.1–2.2 (`\label{lem:product-norm}`, `\label{lem:interface-estimate}`, lines 165–280):
  `natCast_sub_bounds_of_mem_hybridDiscreteNodes`,
  `one_le_abs_natCast_sub_of_mem_hybridDiscreteNodes`,
  `abs_natCast_sub_le_of_mem_hybridDiscreteNodes`.
- Section 5.1 (`N = 2` hybrid time scale $[0, 1] \cup \{2, 3\}$, lines 774–786):
  `hybridDiscreteNodes_two`.
-/

public section

namespace Papers.arxiv_2603_14178

open MeasureTheory
open scoped ENNReal

/-! ### 1. Hybrid domain, discrete node indexing, and separation bounds -/

/-- The finite set $\{2, 3, \dots, N + 1\}$ of discrete node indices of the hybrid domain. -/
def hybridDiscreteNodes (N : ℕ) : Finset ℕ := Finset.Icc 2 (N + 1)

theorem hybridDiscreteNodes_def (N : ℕ) : hybridDiscreteNodes N = Finset.Icc 2 (N + 1) := by rfl

@[simp, grind =]
theorem mem_hybridDiscreteNodes {N k : ℕ} :
    k ∈ hybridDiscreteNodes N ↔ 2 ≤ k ∧ k ≤ N + 1 := Finset.mem_Icc

/-- The discrete phase `hybridDiscreteNodes N` has cardinality `N` for every `N : ℕ`. -/
@[simp]
theorem card_hybridDiscreteNodes (N : ℕ) : (hybridDiscreteNodes N).card = N := by
  rw [hybridDiscreteNodes_def, Nat.card_Icc]
  omega

@[simp]
theorem hybridDiscreteNodes_zero : hybridDiscreteNodes 0 = ∅ := by
  ext k
  simp only [mem_hybridDiscreteNodes, Finset.notMem_empty, iff_false]
  omega

/-- For $N = 2$, the discrete node index set is $\{2, 3\}$. -/
theorem hybridDiscreteNodes_two : hybridDiscreteNodes 2 = {2, 3} := by
  ext k
  simp only [mem_hybridDiscreteNodes, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- The natural-number discrete node $i + 2$ attached to an index $i \in \mathrm{Fin}\,N$. -/
def hybridNodeNat {N : ℕ} (i : Fin N) : ℕ := (i : ℕ) + 2

theorem hybridNodeNat_def {N : ℕ} (i : Fin N) : hybridNodeNat i = (i : ℕ) + 2 := by rfl

@[simp, grind =]
theorem hybridNodeNat_apply {N : ℕ} (i : Fin N) : hybridNodeNat i = (i : ℕ) + 2 := by rfl

theorem two_le_hybridNodeNat {N : ℕ} (i : Fin N) : 2 ≤ hybridNodeNat i := by simp

theorem hybridNodeNat_le {N : ℕ} (i : Fin N) : hybridNodeNat i ≤ N + 1 := by
  simp only [hybridNodeNat_apply]; omega

/-- Every node `hybridNodeNat i` lies in `hybridDiscreteNodes N`. -/
theorem hybridNodeNat_mem_hybridDiscreteNodes {N : ℕ} (i : Fin N) :
    hybridNodeNat i ∈ hybridDiscreteNodes N :=
  mem_hybridDiscreteNodes.mpr ⟨two_le_hybridNodeNat i, hybridNodeNat_le i⟩

theorem hybridNodeNat_injective (N : ℕ) : Function.Injective (@hybridNodeNat N) := by
  intro i j hij
  ext
  simpa [hybridNodeNat_apply] using hij

/-- The real discrete node $(i : \mathbb{N}) + 2 \in \mathbb{R}$ for $i \in \mathrm{Fin}\,N$. -/
def hybridNode {N : ℕ} (i : Fin N) : ℝ := ((i : ℕ) : ℝ) + 2

theorem hybridNode_def {N : ℕ} (i : Fin N) : hybridNode i = ((i : ℕ) : ℝ) + 2 := by rfl

@[simp, grind =]
theorem hybridNode_apply {N : ℕ} (i : Fin N) : hybridNode i = ((i : ℕ) : ℝ) + 2 := by rfl

/-- Real cast of `hybridNodeNat i`. -/
theorem natCast_hybridNodeNat {N : ℕ} (i : Fin N) :
    (hybridNodeNat i : ℝ) = ((i : ℕ) : ℝ) + 2 := by
  rw [hybridNodeNat_def]; push_cast; rfl

theorem two_le_hybridNode {N : ℕ} (i : Fin N) : (2 : ℝ) ≤ hybridNode i := by
  have hi : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg i
  rw [hybridNode_def]; linarith

theorem hybridNode_le {N : ℕ} (i : Fin N) : hybridNode i ≤ (N : ℝ) + 1 := by
  have hiR : ((i : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast i.isLt
  rw [hybridNode_def]; linarith

theorem hybridNode_injective (N : ℕ) : Function.Injective (@hybridNode N) := by
  intro i j hij
  ext
  have hR : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by rw [hybridNode_def, hybridNode_def] at hij; linarith
  exact_mod_cast hR

/-- Canonical bijection $i \mapsto i + 2$ between `Fin N` and `hybridDiscreteNodes N`. -/
def hybridNodeEquiv (N : ℕ) : Fin N ≃ hybridDiscreteNodes N where
  toFun i := ⟨hybridNodeNat i, hybridNodeNat_mem_hybridDiscreteNodes i⟩
  invFun k := ⟨(k : ℕ) - 2, by have hk := mem_hybridDiscreteNodes.mp k.2; omega⟩
  left_inv i := by ext; simp
  right_inv k := by
    ext
    have hk := mem_hybridDiscreteNodes.mp k.2
    simp only [hybridNodeNat_apply]
    omega

@[simp, grind =]
theorem coe_hybridNodeEquiv_apply {N : ℕ} (i : Fin N) :
    ((hybridNodeEquiv N i : hybridDiscreteNodes N) : ℕ) = (i : ℕ) + 2 := by rfl

@[simp, grind =]
theorem val_hybridNodeEquiv_symm_apply {N : ℕ} (k : hybridDiscreteNodes N) :
    ((hybridNodeEquiv N).symm k : ℕ) = (k : ℕ) - 2 := by rfl

/-- Reindexing a finite sum over $\{2, \dots, N + 1\}$ along `Fin N`. -/
theorem sum_hybridDiscreteNodes_eq_sum_fin {M : Type*} [AddCommMonoid M]
    (N : ℕ) (f : ℕ → M) :
    ∑ k ∈ hybridDiscreteNodes N, f k = ∑ i : Fin N, f (hybridNodeNat i) := by
  rw [← Finset.sum_attach (hybridDiscreteNodes N)]
  refine Fintype.sum_equiv (hybridNodeEquiv N).symm _ _ fun k ↦ ?_
  have hk := mem_hybridDiscreteNodes.mp k.2
  congr 1
  simp only [hybridNodeNat_apply, val_hybridNodeEquiv_symm_apply]
  omega

/-- Reindexing a finite sum over real-cast discrete nodes $k \in \{2, \dots, N + 1\}$ along
`Fin N`. -/
theorem sum_hybridDiscreteNodes_real_eq_sum_fin {M : Type*} [AddCommMonoid M]
    (N : ℕ) (f : ℝ → M) :
    ∑ k ∈ hybridDiscreteNodes N, f (k : ℝ) = ∑ i : Fin N, f (hybridNode i) := by
  rw [sum_hybridDiscreteNodes_eq_sum_fin]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [natCast_hybridNodeNat, hybridNode_def]

/-- Reindexing an off-diagonal double sum over $\{2, \dots, N + 1\}^2$ along `Fin N × Fin N`. -/
theorem sum_offDiag_hybridDiscreteNodes_eq_sum_fin {M : Type*} [AddCommMonoid M]
    (N : ℕ) (F : ℕ → ℕ → M) :
    ∑ p ∈ (hybridDiscreteNodes N ×ˢ hybridDiscreteNodes N).filter (fun p ↦ p.1 ≠ p.2),
        F p.1 p.2 =
      ∑ p ∈ (Finset.univ ×ˢ (Finset.univ : Finset (Fin N))).filter (fun p ↦ p.1 ≠ p.2),
        F (hybridNodeNat p.1) (hybridNodeNat p.2) := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_product, Finset.sum_product,
    sum_hybridDiscreteNodes_eq_sum_fin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_hybridDiscreteNodes_eq_sum_fin]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [(hybridNodeNat_injective N).ne_iff]

/-- The discrete phase $D = \{2, 3, \dots, N + 1\} \subset \mathbb{R}$ of the hybrid domain. -/
def hybridDiscretePhase (N : ℕ) : Set ℝ :=
  ((↑) : ℕ → ℝ) '' (hybridDiscreteNodes N : Set ℕ)

theorem hybridDiscretePhase_def (N : ℕ) :
    hybridDiscretePhase N = ((↑) : ℕ → ℝ) '' (hybridDiscreteNodes N : Set ℕ) := by rfl

@[simp, grind =]
theorem mem_hybridDiscretePhase {N : ℕ} {x : ℝ} :
    x ∈ hybridDiscretePhase N ↔ ∃ k ∈ hybridDiscreteNodes N, (k : ℝ) = x := by
  simp [hybridDiscretePhase_def]

theorem mem_hybridDiscretePhase_iff_fin {N : ℕ} {x : ℝ} :
    x ∈ hybridDiscretePhase N ↔ ∃ i : Fin N, hybridNode i = x := by
  rw [mem_hybridDiscretePhase]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [mem_hybridDiscreteNodes] at hk
    refine ⟨⟨k - 2, by omega⟩, ?_⟩
    simp only [hybridNode_apply]
    exact_mod_cast (by omega : k - 2 + 2 = k)
  · rintro ⟨i, rfl⟩
    exact ⟨hybridNodeNat i, hybridNodeNat_mem_hybridDiscreteNodes i,
      by rw [natCast_hybridNodeNat, hybridNode_def]⟩

/-- A natural cast `(k : ℝ)` lies in `hybridDiscretePhase N` iff `k ∈ hybridDiscreteNodes N`. -/
theorem natCast_mem_hybridDiscretePhase {N k : ℕ} :
    (k : ℝ) ∈ hybridDiscretePhase N ↔ k ∈ hybridDiscreteNodes N := by
  rw [mem_hybridDiscretePhase]
  exact ⟨fun ⟨m, hm, hmk⟩ ↦ (Nat.cast_injective hmk) ▸ hm, fun hk ↦ ⟨k, hk, rfl⟩⟩

theorem hybridNode_mem_hybridDiscretePhase {N : ℕ} (i : Fin N) :
    hybridNode i ∈ hybridDiscretePhase N :=
  mem_hybridDiscretePhase_iff_fin.mpr ⟨i, rfl⟩

/-- Every shifted index `(i : ℝ) + 2` lies in `hybridDiscretePhase N`. -/
theorem natCast_add_two_mem_hybridDiscretePhase {N : ℕ} (i : Fin N) :
    (((i : ℕ) : ℝ) + 2) ∈ hybridDiscretePhase N :=
  hybridNode_mem_hybridDiscretePhase i

theorem finite_hybridDiscretePhase (N : ℕ) : (hybridDiscretePhase N).Finite :=
  (hybridDiscreteNodes N).finite_toSet.image _

theorem measurableSet_hybridDiscretePhase (N : ℕ) : MeasurableSet (hybridDiscretePhase N) :=
  (finite_hybridDiscretePhase N).measurableSet

/-- The hybrid continuous-discrete domain $\mathbb{T} = [0, 1] \cup \{2, 3, \dots, N + 1\}$. -/
def hybridDomain (N : ℕ) : Set ℝ := Set.Icc (0 : ℝ) 1 ∪ hybridDiscretePhase N

theorem hybridDomain_def (N : ℕ) :
    hybridDomain N = Set.Icc (0 : ℝ) 1 ∪ hybridDiscretePhase N := by rfl

@[simp, grind =]
theorem mem_hybridDomain {N : ℕ} {x : ℝ} :
    x ∈ hybridDomain N ↔ x ∈ Set.Icc (0 : ℝ) 1 ∨ x ∈ hybridDiscretePhase N := by rfl

theorem measurableSet_hybridDomain (N : ℕ) : MeasurableSet (hybridDomain N) :=
  measurableSet_Icc.union (measurableSet_hybridDiscretePhase N)

theorem two_le_of_mem_hybridDiscretePhase {N : ℕ} {y : ℝ} (hy : y ∈ hybridDiscretePhase N) :
    (2 : ℝ) ≤ y := by
  rcases mem_hybridDiscretePhase.mp hy with ⟨k, hk, rfl⟩
  exact_mod_cast (mem_hybridDiscreteNodes.mp hk).1

/-- The compact interval $[0, 1]$ and the discrete phase $\{2, \dots, N + 1\}$ are disjoint. -/
theorem disjoint_Icc_hybridDiscretePhase (N : ℕ) :
    Disjoint (Set.Icc (0 : ℝ) 1) (hybridDiscretePhase N) := by
  rw [Set.disjoint_left]
  intro x hx hD
  linarith [hx.2, two_le_of_mem_hybridDiscretePhase hD]

/-- The open interval $(0, 1)$ and the discrete phase $\{2, \dots, N + 1\}$ are disjoint. -/
theorem disjoint_Ioo_hybridDiscretePhase (N : ℕ) :
    Disjoint (Set.Ioo (0 : ℝ) 1) (hybridDiscretePhase N) :=
  (disjoint_Icc_hybridDiscretePhase N).mono_left Set.Ioo_subset_Icc_self

theorem notMem_hybridDiscretePhase_of_mem_Icc {N : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x ∉ hybridDiscretePhase N :=
  Set.disjoint_left.mp (disjoint_Icc_hybridDiscretePhase N) hx

theorem notMem_hybridDiscretePhase_of_mem_Ioo {N : ℕ} {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    x ∉ hybridDiscretePhase N :=
  notMem_hybridDiscretePhase_of_mem_Icc (Set.Ioo_subset_Icc_self hx)

/-- Complete separation chain $1 \le k - 1 \le k - x \le k \le N + 1$ for
$k \in \{2, \dots, N + 1\}$ and $x \in [0, 1]$. -/
theorem natCast_sub_bounds_of_mem_hybridDiscreteNodes {N k : ℕ} {x : ℝ}
    (hk : k ∈ hybridDiscreteNodes N) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ (k : ℝ) - 1 ∧ (k : ℝ) - 1 ≤ (k : ℝ) - x ∧
      (k : ℝ) - x ≤ (k : ℝ) ∧ (k : ℝ) ≤ (N : ℝ) + 1 := by
  rcases mem_hybridDiscreteNodes.mp hk with ⟨hk2, hkN⟩
  have hk2' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hkN' : (k : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hkN
  exact ⟨by linarith, by linarith [hx.2], by linarith [hx.1], hkN'⟩

/-- Complete separation chain $1 \le \mathrm{node}(i) - 1 \le \mathrm{node}(i) - x \le
\mathrm{node}(i) \le N + 1$ for $i \in \mathrm{Fin}\,N$ and $x \in [0, 1]$. -/
theorem hybridNode_sub_bounds {N : ℕ} (i : Fin N) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ hybridNode i - 1 ∧ hybridNode i - 1 ≤ hybridNode i - x ∧
      hybridNode i - x ≤ hybridNode i ∧ hybridNode i ≤ (N : ℝ) + 1 := by
  have h2 := two_le_hybridNode i
  have hN := hybridNode_le i
  exact ⟨by linarith, by linarith [hx.2], by linarith [hx.1], hN⟩

/-- For $k \in \{2, \dots, N + 1\}$ and $x \in [0, 1]$, one has $k - x > 0$. -/
theorem natCast_sub_pos_of_mem_hybridDiscreteNodes {N k : ℕ} {x : ℝ}
    (hk : k ∈ hybridDiscreteNodes N) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < (k : ℝ) - x := by
  have hb := natCast_sub_bounds_of_mem_hybridDiscreteNodes hk hx
  linarith

/-- For $k \in \{2, \dots, N + 1\}$ and $x \in [0, 1]$, one has $|k - x| = k - x$. -/
theorem abs_natCast_sub_of_mem_hybridDiscreteNodes {N k : ℕ} {x : ℝ}
    (hk : k ∈ hybridDiscreteNodes N) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(k : ℝ) - x| = (k : ℝ) - x :=
  abs_of_pos (natCast_sub_pos_of_mem_hybridDiscreteNodes hk hx)

/-- Uniform lower gap bound $1 \le |k - x|$ for $k \in \{2, \dots, N + 1\}$ and $x \in [0, 1]$. -/
theorem one_le_abs_natCast_sub_of_mem_hybridDiscreteNodes {N k : ℕ} {x : ℝ}
    (hk : k ∈ hybridDiscreteNodes N) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ |(k : ℝ) - x| := by
  rw [abs_natCast_sub_of_mem_hybridDiscreteNodes hk hx]
  have hb := natCast_sub_bounds_of_mem_hybridDiscreteNodes hk hx
  linarith

/-- Uniform upper separation bound $|k - x| \le N + 1$ for $k \in \{2, \dots, N + 1\}$ and
$x \in [0, 1]$. -/
theorem abs_natCast_sub_le_of_mem_hybridDiscreteNodes {N k : ℕ} {x : ℝ}
    (hk : k ∈ hybridDiscreteNodes N) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(k : ℝ) - x| ≤ (N : ℝ) + 1 := by
  rw [abs_natCast_sub_of_mem_hybridDiscreteNodes hk hx]
  have hb := natCast_sub_bounds_of_mem_hybridDiscreteNodes hk hx
  linarith

/-- For $i \in \mathrm{Fin}\,N$ and $x \in [0, 1]$, one has $\mathrm{node}(i) - x > 0$. -/
theorem hybridNode_sub_pos {N : ℕ} (i : Fin N) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < hybridNode i - x := by
  have hb := hybridNode_sub_bounds i hx
  linarith

/-- For $i \in \mathrm{Fin}\,N$ and $x \in [0, 1]$, one has
$|\mathrm{node}(i) - x| = \mathrm{node}(i) - x$. -/
theorem abs_hybridNode_sub_eq {N : ℕ} (i : Fin N) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |hybridNode i - x| = hybridNode i - x :=
  abs_of_pos (hybridNode_sub_pos i hx)

/-- Uniform lower gap bound $1 \le |\mathrm{node}(i) - x|$ for $i \in \mathrm{Fin}\,N$ and
$x \in [0, 1]$. -/
theorem one_le_abs_hybridNode_sub {N : ℕ} (i : Fin N) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ |hybridNode i - x| := by
  rw [abs_hybridNode_sub_eq i hx]
  have hb := hybridNode_sub_bounds i hx
  linarith

/-- Uniform upper separation bound $|\mathrm{node}(i) - x| \le N + 1$ for $i \in \mathrm{Fin}\,N$
and $x \in [0, 1]$. -/
theorem abs_hybridNode_sub_le {N : ℕ} (i : Fin N) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |hybridNode i - x| ≤ (N : ℝ) + 1 := by
  rw [abs_hybridNode_sub_eq i hx]
  have hb := hybridNode_sub_bounds i hx
  linarith

/-! ### 2. Hybrid Borel measure and finite-measure structure -/

private lemma volume_restrict_Icc_eq_Ioo :
    (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1) =
      (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1) :=
  Measure.restrict_congr_set Ioo_ae_eq_Icc.symm

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih]

/-- The positive finite Borel measure $\mu = \mathbf{1}_{[0, 1]}(x)\,dx + \sum_{k=2}^{N+1} \delta_k$
on $\mathbb{R}$ supported on $\mathbb{T} = [0, 1] \cup \{2, \dots, N + 1\}$. -/
noncomputable def hybridMeasure (N : ℕ) : Measure ℝ :=
  (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1) +
    ∑ k ∈ hybridDiscreteNodes N, Measure.dirac (k : ℝ)

theorem hybridMeasure_def (N : ℕ) :
    hybridMeasure N =
      (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1) +
        ∑ k ∈ hybridDiscreteNodes N, Measure.dirac (k : ℝ) := by rfl

/-- Because $\{0, 1\}$ has Lebesgue measure zero, `hybridMeasure N` agrees with the sum of
Lebesgue measure restricted to $(0, 1)$ and the discrete Dirac masses. -/
theorem hybridMeasure_eq_restrict_Ioo_add_sum (N : ℕ) :
    hybridMeasure N =
      (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1) +
        ∑ k ∈ hybridDiscreteNodes N, Measure.dirac (k : ℝ) := by
  rw [hybridMeasure_def, volume_restrict_Icc_eq_Ioo]

/-- Representation of `hybridMeasure N` with discrete masses indexed by `Fin N`. -/
theorem hybridMeasure_eq_restrict_Ioo_add_sum_fin (N : ℕ) :
    hybridMeasure N =
      (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1) +
        ∑ i : Fin N, Measure.dirac (hybridNode i) := by
  rw [hybridMeasure_eq_restrict_Ioo_add_sum, sum_hybridDiscreteNodes_real_eq_sum_fin]

/-- Evaluation of `hybridMeasure N` on any subset $A \subseteq \mathbb{R}$. -/
@[grind =]
theorem hybridMeasure_apply (N : ℕ) (A : Set ℝ) :
    hybridMeasure N A =
      volume (A ∩ Set.Icc (0 : ℝ) 1) +
        ∑ k ∈ hybridDiscreteNodes N, Measure.dirac (k : ℝ) A := by
  rw [hybridMeasure_def, FunLike.coe_add, Pi.add_apply,
    Measure.restrict_apply' measurableSet_Icc, finset_sum_measure_apply]

/-- `hybridMeasure N` vanishes outside the hybrid domain $\mathbb{T} = [0, 1] \cup D$. -/
@[simp]
theorem hybridMeasure_compl_hybridDomain (N : ℕ) :
    hybridMeasure N (hybridDomain N)ᶜ = 0 := by
  rw [hybridMeasure_apply]
  have h1 : (hybridDomain N)ᶜ ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, mem_hybridDomain, Set.mem_empty_iff_false,
      iff_false, not_and]
    exact fun hnot hx ↦ hnot (Or.inl hx)
  rw [h1, measure_empty, zero_add]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Measure.dirac_apply' _ (measurableSet_hybridDomain N).compl]
  refine Set.indicator_of_notMem ?_ _
  simp only [Set.mem_compl_iff, mem_hybridDomain, natCast_mem_hybridDiscretePhase, not_not]
  exact Or.inr hk

@[simp]
theorem hybridMeasure_singleton_of_mem_hybridDiscreteNodes {N k : ℕ}
    (hk : k ∈ hybridDiscreteNodes N) :
    hybridMeasure N {(k : ℝ)} = 1 := by
  rw [hybridMeasure_apply]
  have hIcc : ({(k : ℝ)} : Set ℝ) ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_Icc, Set.mem_empty_iff_false,
      iff_false, not_and]
    rintro rfl _ hx1
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (mem_hybridDiscreteNodes.mp hk).1
    linarith
  rw [hIcc, measure_empty, zero_add, Finset.sum_eq_single k]
  · exact Measure.dirac_apply_of_mem (Set.mem_singleton _)
  · intro m _ hmk
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    refine Set.indicator_of_notMem ?_ _
    rw [Set.mem_singleton_iff]
    exact_mod_cast hmk
  · exact fun hk_abs ↦ False.elim (hk_abs hk)

theorem hybridMeasure_singleton_hybridNode {N : ℕ} (i : Fin N) :
    hybridMeasure N {hybridNode i} = 1 := by
  have h := hybridMeasure_singleton_of_mem_hybridDiscreteNodes
    (hybridNodeNat_mem_hybridDiscreteNodes i)
  rwa [natCast_hybridNodeNat, ← hybridNode_def] at h

/-- Total mass $\mu(\mathbb{R}) = 1 + N$ of `hybridMeasure N`. -/
@[simp]
theorem hybridMeasure_univ (N : ℕ) :
    hybridMeasure N Set.univ = 1 + (N : ℝ≥0∞) := by
  rw [hybridMeasure_apply, Set.univ_inter, Real.volume_Icc]
  have h1 : ENNReal.ofReal ((1 : ℝ) - 0) = 1 := by norm_num
  have hdirac : ∀ k ∈ hybridDiscreteNodes N, Measure.dirac (k : ℝ) Set.univ = 1 := fun k _ ↦
    Measure.dirac_apply_of_mem (Set.mem_univ _)
  rw [h1, Finset.sum_congr rfl hdirac, Finset.sum_const, card_hybridDiscreteNodes, nsmul_one]

/-- `hybridMeasure N` is a finite Borel measure on $\mathbb{R}$ (hence automatically $\sigma$-finite
and `SFinite`). -/
instance instIsFiniteMeasureHybridMeasure (N : ℕ) : IsFiniteMeasure (hybridMeasure N) where
  measure_univ_lt_top := by
    rw [hybridMeasure_univ]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.natCast_lt_top N⟩

/-! ### 3. Almost-everywhere equality, measurability, integrability, and integrals -/

private lemma ae_dirac_real_iff (c : ℝ) {p : ℝ → Prop} :
    (∀ᵐ x ∂Measure.dirac c, p x) ↔ p c := by
  simp [Filter.Eventually, ae_dirac_eq]

private lemma ae_finset_sum_dirac_iff {ι : Type*} (s : Finset ι) (g : ι → ℝ) {p : ℝ → Prop} :
    (∀ᵐ x ∂(∑ i ∈ s, Measure.dirac (g i)), p x) ↔ ∀ i ∈ s, p (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, ae_add_measure_iff, ae_dirac_real_iff, ih,
        Finset.forall_mem_insert]

private lemma aestronglyMeasurable_finset_sum_dirac {ι E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] (s : Finset ι) (g : ι → ℝ) (f : ℝ → E) :
    AEStronglyMeasurable f (∑ i ∈ s, Measure.dirac (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact aestronglyMeasurable_dirac.add_measure ih

private lemma aemeasurable_finset_sum_dirac {ι β : Type*} [MeasurableSpace β]
    (s : Finset ι) (g : ι → ℝ) (f : ℝ → β) :
    AEMeasurable f (∑ i ∈ s, Measure.dirac (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have h_eq : (fun _ : ℝ ↦ f (g a)) =ᵐ[Measure.dirac (g a)] f :=
        (ae_dirac_real_iff (g a)).mpr rfl
      exact (measurable_const.aemeasurable.congr h_eq).add_measure ih

private lemma integrable_finset_sum_dirac {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (g : ι → ℝ) (f : ℝ → E) :
    Integrable f (∑ i ∈ s, Measure.dirac (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (integrable_dirac eNorm_lt_top).add_measure ih

private lemma memLp_finset_sum_dirac {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (g : ι → ℝ) (p : ℝ≥0∞) (f : ℝ → E) :
    MemLp f p (∑ i ∈ s, Measure.dirac (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (memLp_dirac eNorm_lt_top).add_measure ih

private lemma lintegral_finset_sum_measure {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫⁻ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, lintegral_add_measure, ih]

private lemma integral_finset_sum_dirac {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (s : Finset ι) (g : ι → ℝ) (f : ℝ → E) :
    ∫ x, f x ∂(∑ i ∈ s, Measure.dirac (g i)) = ∑ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_finset_sum_dirac s g f),
        integral_dirac, ih]

/-- A property holds $\mu$-almost everywhere if and only if it holds Lebesgue-almost everywhere on
$(0, 1)$ and pointwise at every discrete node $k \in \{2, \dots, N + 1\}$. -/
theorem eventually_ae_hybridMeasure_iff {N : ℕ} {p : ℝ → Prop} :
    (∀ᵐ x ∂hybridMeasure N, p x) ↔
      (∀ᵐ x ∂(volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1), p x) ∧
        ∀ k ∈ hybridDiscreteNodes N, p (k : ℝ) := by
  rw [hybridMeasure_eq_restrict_Ioo_add_sum, ae_add_measure_iff, ae_finset_sum_dirac_iff]

/-- `Fin N`-indexed form of `eventually_ae_hybridMeasure_iff`. -/
theorem eventually_ae_hybridMeasure_iff_fin {N : ℕ} {p : ℝ → Prop} :
    (∀ᵐ x ∂hybridMeasure N, p x) ↔
      (∀ᵐ x ∂(volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1), p x) ∧
        ∀ i : Fin N, p (hybridNode i) := by
  rw [hybridMeasure_eq_restrict_Ioo_add_sum_fin, ae_add_measure_iff, ae_finset_sum_dirac_iff]
  simp

/-- Two functions agree $\mu$-almost everywhere if and only if they agree Lebesgue-almost
everywhere on $(0, 1)$ and coincide at every discrete node $(i : \mathbb{N}) + 2$. -/
theorem ae_eq_hybridMeasure_iff {N : ℕ} {α : Type*} {f g : ℝ → α} :
    f =ᵐ[hybridMeasure N] g ↔
      f =ᵐ[(volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)] g ∧
        ∀ i : Fin N, f (hybridNode i) = g (hybridNode i) :=
  eventually_ae_hybridMeasure_iff_fin

/-- Node-set-indexed form of `ae_eq_hybridMeasure_iff`. -/
theorem ae_eq_hybridMeasure_iff_nodes {N : ℕ} {α : Type*} {f g : ℝ → α} :
    f =ᵐ[hybridMeasure N] g ↔
      f =ᵐ[(volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)] g ∧
        ∀ k ∈ hybridDiscreteNodes N, f (k : ℝ) = g (k : ℝ) :=
  eventually_ae_hybridMeasure_iff

/-- Strong $\mu$-measurability depends solely on the continuous phase $(0, 1)$, since every
function is strongly measurable with respect to a finite sum of Dirac measures. -/
@[simp, grind =]
theorem aestronglyMeasurable_hybridMeasure_iff {N : ℕ} {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] {f : ℝ → E} :
    AEStronglyMeasurable f (hybridMeasure N) ↔
      AEStronglyMeasurable f ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) := by
  rw [hybridMeasure_eq_restrict_Ioo_add_sum]
  exact ⟨fun hf ↦ hf.mono_measure (Measure.le_add_right le_rfl),
    fun hf ↦ hf.add_measure (aestronglyMeasurable_finset_sum_dirac _ _ f)⟩

/-- Almost-everywhere measurability under `hybridMeasure N` reduces to Lebesgue restriction on
$(0, 1)$. -/
@[simp, grind =]
theorem aemeasurable_hybridMeasure_iff {N : ℕ} {β : Type*} [MeasurableSpace β] {f : ℝ → β} :
    AEMeasurable f (hybridMeasure N) ↔
      AEMeasurable f ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) := by
  rw [hybridMeasure_eq_restrict_Ioo_add_sum]
  exact ⟨fun hf ↦ hf.mono_measure (Measure.le_add_right le_rfl),
    fun hf ↦ hf.add_measure (aemeasurable_finset_sum_dirac _ _ f)⟩

/-- A function is integrable with respect to `hybridMeasure N` if and only if it is Lebesgue
integrable on $(0, 1)$. -/
@[simp, grind =]
theorem integrable_hybridMeasure_iff {N : ℕ} {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} :
    Integrable f (hybridMeasure N) ↔ IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume := by
  rw [hybridMeasure_eq_restrict_Ioo_add_sum, integrable_add_measure]
  exact and_iff_left (integrable_finset_sum_dirac _ _ f)

/-- Closed-interval form of `integrable_hybridMeasure_iff`. -/
theorem integrable_hybridMeasure_iff_Icc {N : ℕ} {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} :
    Integrable f (hybridMeasure N) ↔ IntegrableOn f (Set.Icc (0 : ℝ) 1) volume := by
  rw [integrable_hybridMeasure_iff, IntegrableOn, ← volume_restrict_Icc_eq_Ioo]; rfl

/-- Lower Lebesgue integral decomposition on $(\mathbb{R}, \mu)$ into continuous and discrete
contributions, valid for every function $f : \mathbb{R} \to [0, \infty]$. -/
theorem lintegral_hybridMeasure (N : ℕ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂hybridMeasure N =
      (∫⁻ x in Set.Ioo (0 : ℝ) 1, f x) + ∑ k ∈ hybridDiscreteNodes N, f (k : ℝ) := by
  rw [hybridMeasure_eq_restrict_Ioo_add_sum, lintegral_add_measure, lintegral_finset_sum_measure]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ lintegral_dirac (k : ℝ) f

/-- `Fin N`-indexed lower Lebesgue integral decomposition for `hybridMeasure N`. -/
theorem lintegral_hybridMeasure_fin (N : ℕ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂hybridMeasure N =
      (∫⁻ x in Set.Ioo (0 : ℝ) 1, f x) + ∑ i : Fin N, f (hybridNode i) := by
  rw [lintegral_hybridMeasure, sum_hybridDiscreteNodes_real_eq_sum_fin]

/-- Bochner integral decomposition $\int_{\mathbb{T}} f\,d\mu = \int_0^1 f(x)\,dx +
\sum_{k=2}^{N+1} f(k)$ for any function Lebesgue integrable on $(0, 1)$. -/
theorem integral_hybridMeasure {N : ℕ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume) :
    ∫ x, f x ∂hybridMeasure N =
      (∫ x in Set.Ioo (0 : ℝ) 1, f x) + ∑ k ∈ hybridDiscreteNodes N, f (k : ℝ) := by
  rw [hybridMeasure_eq_restrict_Ioo_add_sum,
    integral_add_measure hf (integrable_finset_sum_dirac _ _ f),
    integral_finset_sum_dirac]

/-- Bochner integral decomposition under `Integrable f (hybridMeasure N)`. -/
theorem integral_hybridMeasure_of_integrable {N : ℕ} {f : ℝ → ℝ}
    (hf : Integrable f (hybridMeasure N)) :
    ∫ x, f x ∂hybridMeasure N =
      (∫ x in Set.Ioo (0 : ℝ) 1, f x) + ∑ k ∈ hybridDiscreteNodes N, f (k : ℝ) :=
  integral_hybridMeasure (integrable_hybridMeasure_iff.mp hf)

/-- Closed-interval `[0, 1]` form of `integral_hybridMeasure`. -/
theorem integral_hybridMeasure_Icc {N : ℕ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) :
    ∫ x, f x ∂hybridMeasure N =
      (∫ x in Set.Icc (0 : ℝ) 1, f x) + ∑ k ∈ hybridDiscreteNodes N, f (k : ℝ) := by
  have hf_oo : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume := by
    rwa [IntegrableOn, ← volume_restrict_Icc_eq_Ioo]
  rw [integral_hybridMeasure hf_oo, volume_restrict_Icc_eq_Ioo]

/-- Interval-integral `∫ x in 0..1` form of `integral_hybridMeasure`. -/
theorem integral_hybridMeasure_intervalIntegral {N : ℕ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) :
    ∫ x, f x ∂hybridMeasure N =
      (∫ x in (0 : ℝ)..1, f x) + ∑ k ∈ hybridDiscreteNodes N, f (k : ℝ) := by
  rw [integral_hybridMeasure_Icc hf, intervalIntegral.integral_of_le zero_le_one,
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]

/-- `Fin N`-indexed Bochner integral decomposition for `hybridMeasure N`. -/
theorem integral_hybridMeasure_fin {N : ℕ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume) :
    ∫ x, f x ∂hybridMeasure N =
      (∫ x in Set.Ioo (0 : ℝ) 1, f x) + ∑ i : Fin N, f (hybridNode i) := by
  rw [integral_hybridMeasure hf, sum_hybridDiscreteNodes_real_eq_sum_fin]

end Papers.arxiv_2603_14178
