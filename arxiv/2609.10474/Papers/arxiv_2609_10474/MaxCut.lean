module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, "MaxCut for $\mathrm{MTP}_2$
   Covariances", arXiv:2609.10474, https://arxiv.org/abs/2609.10474. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted Graph Cuts, Ising-Spin Identities, and Unweighted Complete-Graph MaxCut

Combinatorial and algebraic foundations for weighted cuts on `{0, ..., n - 1}` (`Fin n`),
Ising-spin representations of symmetric cut weights, and exact unweighted complete-graph
evaluations (`K_n`) used in Gleb Smirnov, *MaxCut for $\mathrm{MTP}_2$ Covariances*
(`main.tex`).

## Main declarations

- **Weighted cuts, upper-triangular total weight, and maximum cut**:
  - `Papers.arxiv_2609_10474.cutWeight`, `Papers.arxiv_2609_10474.cutWeight_def`,
    `Papers.arxiv_2609_10474.cutWeight_empty`, `Papers.arxiv_2609_10474.cutWeight_univ`,
    `Papers.arxiv_2609_10474.cutWeight_zero`, `Papers.arxiv_2609_10474.cutWeight_nonneg`,
    `Papers.arxiv_2609_10474.cutWeight_nonneg_of_nonneg`,
    `Papers.arxiv_2609_10474.cutWeight_compl`.
  - `Papers.arxiv_2609_10474.totalEdgeWeight`, `Papers.arxiv_2609_10474.totalEdgeWeight_def`,
    `Papers.arxiv_2609_10474.totalEdgeWeight_zero`,
    `Papers.arxiv_2609_10474.totalEdgeWeight_nonneg`,
    `Papers.arxiv_2609_10474.totalEdgeWeight_nonneg_of_nonneg`.
  - `Papers.arxiv_2609_10474.maxCut`, `Papers.arxiv_2609_10474.maxCut_def`,
    `Papers.arxiv_2609_10474.maxCut_zero`, `Papers.arxiv_2609_10474.cutWeight_le_maxCut`,
    `Papers.arxiv_2609_10474.exists_cutWeight_eq_maxCut`,
    `Papers.arxiv_2609_10474.maxCut_nonneg`.
- **Undirected Ising-spin cut identity and deterministic MaxCut bound**:
  - `Papers.arxiv_2609_10474.spinCutSet`, `Papers.arxiv_2609_10474.spinCutSet_def`,
    `Papers.arxiv_2609_10474.mem_spinCutSet`.
  - `Papers.arxiv_2609_10474.cutWeight_spinCutSet_eq_sum_upper`,
    `Papers.arxiv_2609_10474.neg_sum_upper_mul_spin_eq_two_mul_cutWeight_sub`,
    `Papers.arxiv_2609_10474.neg_sum_upper_mul_spin_le_two_mul_maxCut_sub`.
- **Unweighted complete graph $K_n$ (`w_{ij} = 1`)**:
  - `Papers.arxiv_2609_10474.unitEdgeWeight`, `Papers.arxiv_2609_10474.unitEdgeWeight_def`,
    `Papers.arxiv_2609_10474.unitEdgeWeight_apply`,
    `Papers.arxiv_2609_10474.isSymm_unitEdgeWeight`,
    `Papers.arxiv_2609_10474.unitEdgeWeight_nonneg`.
  - `Papers.arxiv_2609_10474.totalEdgeWeight_unitEdgeWeight`,
    `Papers.arxiv_2609_10474.cutWeight_unitEdgeWeight`,
    `Papers.arxiv_2609_10474.maxCut_unitEdgeWeight`,
    `Papers.arxiv_2609_10474.two_mul_floor_sq_div_four_sub_choose_le_half`,
    `Papers.arxiv_2609_10474.two_mul_maxCut_unitEdgeWeight_sub_totalEdgeWeight_le`.

## Source correspondence

- Section 1 (`\label{intro}`, `main.tex`, lines 171–187):
  definitions of total upper-triangular edge weight $W = \sum_{i < j} w_{ij}$, cut weight
  $\mathrm{Cut}_w(A) = \sum_{i \in A, j \in A^c} w_{ij}$, and $\mathrm{MaxCut}(G, w)$
  (`totalEdgeWeight`, `cutWeight`, `maxCut`).
- Section 1 (`\label{intro}`, `main.tex`, lines 222–244):
  unweighted complete-graph evaluation $W = \binom{n}{2}$,
  $\mathrm{MaxCut}(K_n) = \lfloor n^2 / 4 \rfloor$, and
  $2 \lfloor n^2 / 4 \rfloor - \binom{n}{2} \le n / 2$
  (`unitEdgeWeight`, `totalEdgeWeight_unitEdgeWeight`, `cutWeight_unitEdgeWeight`,
  `maxCut_unitEdgeWeight`, `two_mul_floor_sq_div_four_sub_choose_le_half`,
  `two_mul_maxCut_unitEdgeWeight_sub_totalEdgeWeight_le`).
- Section 2 (`\label{quantum}`, proof of `\label{thm:quantum}`,
  `main.tex`, lines 545–563):
  Ising-spin cut representation $\mathrm{Cut}_w(s) = \sum_{i < j} w_{ij} \frac{1 - s_i s_j}{2}$,
  identity $-\sum_{i < j} w_{ij} s_i s_j = 2 \mathrm{Cut}_w(s) - W$, and upper bound
  $2 \mathrm{MaxCut}(G, w) - W$ (`spinCutSet`, `cutWeight_spinCutSet_eq_sum_upper`,
  `neg_sum_upper_mul_spin_eq_two_mul_cutWeight_sub`,
  `neg_sum_upper_mul_spin_le_two_mul_maxCut_sub`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_10474

/-! ### Cut weight, total upper-triangular edge weight, and MaxCut -/

/-- Weight $\mathrm{Cut}_w(A) = \sum_{i \in A} \sum_{j \in A^c} w_{ij}$ of the cut determined by a
vertex subset $A \subseteq \{0, \dots, n - 1\}$ under an edge-weight matrix $w$. -/
def cutWeight {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) (A : Finset (Fin n)) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ Aᶜ, w i j

/-- Explicit double-sum formula for `cutWeight`. -/
theorem cutWeight_def {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) (A : Finset (Fin n)) :
    cutWeight w A = ∑ i ∈ A, ∑ j ∈ Aᶜ, w i j :=
  rfl

@[simp, grind =]
theorem cutWeight_empty {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) :
    cutWeight w ∅ = 0 := by
  simp [cutWeight]

@[simp, grind =]
theorem cutWeight_univ {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) :
    cutWeight w Finset.univ = 0 := by
  simp [cutWeight]

@[simp, grind =]
theorem cutWeight_zero {n : ℕ} (A : Finset (Fin n)) :
    cutWeight (0 : Matrix (Fin n) (Fin n) ℝ) A = 0 := by
  simp [cutWeight]

/-- The cut weight of any subset $A$ is nonnegative when all off-diagonal entries of $w$ are
nonnegative. -/
theorem cutWeight_nonneg {n : ℕ} {w : Matrix (Fin n) (Fin n) ℝ}
    (hw : ∀ i j, i ≠ j → 0 ≤ w i j) (A : Finset (Fin n)) :
    0 ≤ cutWeight w A := by
  refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ hw i j ?_
  rintro rfl
  exact (Finset.mem_compl.mp hj) hi

/-- The cut weight of any subset $A$ is nonnegative when all entries of $w$ are nonnegative. -/
theorem cutWeight_nonneg_of_nonneg {n : ℕ} {w : Matrix (Fin n) (Fin n) ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (A : Finset (Fin n)) :
    0 ≤ cutWeight w A :=
  cutWeight_nonneg (fun i j _ ↦ hw i j) A

/-- For a symmetric edge-weight matrix $w$, complementing the vertex subset $A$ preserves the cut
weight. -/
theorem cutWeight_compl {n : ℕ} {w : Matrix (Fin n) (Fin n) ℝ}
    (hw : w.IsSymm) (A : Finset (Fin n)) :
    cutWeight w Aᶜ = cutWeight w A := by
  rw [cutWeight_def, cutWeight_def, compl_compl]
  rw [Finset.sum_comm (f := fun i j ↦ w i j)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact hw.apply i j

/-- Total upper-triangular edge weight $W = \sum_{i < j} w_{ij}$ of an $n$-vertex weighted graph. -/
def totalEdgeWeight {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), w i j

/-- Explicit upper-triangular sum formula for `totalEdgeWeight`. -/
theorem totalEdgeWeight_def {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) :
    totalEdgeWeight w = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), w i j :=
  rfl

@[simp, grind =]
theorem totalEdgeWeight_zero {n : ℕ} :
    totalEdgeWeight (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  simp [totalEdgeWeight]

/-- The total upper-triangular edge weight is nonnegative when $w_{ij} \ge 0$ for all $i < j$. -/
theorem totalEdgeWeight_nonneg {n : ℕ} {w : Matrix (Fin n) (Fin n) ℝ}
    (hw : ∀ i j, i < j → 0 ≤ w i j) :
    0 ≤ totalEdgeWeight w := by
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦ ?_
  exact hw i j (Finset.mem_filter.mp hj).2

/-- The total upper-triangular edge weight is nonnegative when all entries of $w$ are
nonnegative. -/
theorem totalEdgeWeight_nonneg_of_nonneg {n : ℕ} {w : Matrix (Fin n) (Fin n) ℝ}
    (hw : ∀ i j, 0 ≤ w i j) :
    0 ≤ totalEdgeWeight w :=
  totalEdgeWeight_nonneg fun i j _ ↦ hw i j

/-- Maximum cut weight $\mathrm{MaxCut}(G, w) = \max_{A \subseteq \{0, \dots, n - 1\}}
\mathrm{Cut}_w(A)$ over all vertex subsets $A$. -/
def maxCut {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (cutWeight w)

/-- Explicit `Finset.sup'` formula for `maxCut`. -/
theorem maxCut_def {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) :
    maxCut w = Finset.univ.sup' Finset.univ_nonempty (cutWeight w) :=
  rfl

/-- Every vertex subset $A$ has cut weight at most `maxCut w`. -/
theorem cutWeight_le_maxCut {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) (A : Finset (Fin n)) :
    cutWeight w A ≤ maxCut w :=
  Finset.le_sup' (cutWeight w) (Finset.mem_univ A)

/-- There exists a vertex subset $A$ whose cut weight equals `maxCut w`. -/
theorem exists_cutWeight_eq_maxCut {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) :
    ∃ A : Finset (Fin n), cutWeight w A = maxCut w := by
  obtain ⟨A, -, hA⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (cutWeight w)
  exact ⟨A, hA.symm⟩

/-- For every edge-weight matrix $w$, `maxCut w` is nonnegative because the empty cut has weight
$0$. -/
theorem maxCut_nonneg {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ maxCut w := by
  simpa only [cutWeight_empty] using cutWeight_le_maxCut w ∅

@[simp, grind =]
theorem maxCut_zero {n : ℕ} :
    maxCut (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  refine le_antisymm ?_ (maxCut_nonneg 0)
  exact Finset.sup'_le Finset.univ_nonempty _ fun A _ ↦ (cutWeight_zero A).le

/-! ### Undirected Ising-spin cut identity -/

private lemma sum_univ_eq_two_mul_sum_upper {n : ℕ} (g : Fin n → Fin n → ℝ)
    (hdiag : ∀ i, g i i = 0) (hsym : ∀ i j, g i j = g j i) :
    (∑ i : Fin n, ∑ j : Fin n, g i j) =
      2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), g i j := by
  have hlower :
      (∑ i : Fin n, ∑ j : Fin n, if j < i then g i j else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then g i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · exact hsym j i
    · rfl
  have hsplit : ∀ i j : Fin n,
      g i j = (if i < j then g i j else 0) + (if j < i then g i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hnot : ¬ j < i := asymm hij
      simp [hij, hnot]
    · simp [hdiag i]
    · have hnot : ¬ i < j := asymm hji
      simp [hji, hnot]
  calc
    (∑ i : Fin n, ∑ j : Fin n, g i j)
        = ∑ i : Fin n, ∑ j : Fin n,
            ((if i < j then g i j else 0) + (if j < i then g i j else 0)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j
    _ = (∑ i : Fin n, ∑ j : Fin n, if i < j then g i j else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if j < i then g i j else 0) := by
          simp only [Finset.sum_add_distrib]
    _ = 2 * ∑ i : Fin n, ∑ j : Fin n, if i < j then g i j else 0 := by
          rw [hlower, two_mul]
    _ = 2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), g i j := by
          simp only [Finset.sum_filter]

/-- Vertex subset $\{i \mid s_i = 1\}$ cut out by a spin vector $s : \mathrm{Fin}\,n \to
\mathbb{R}$. -/
def spinCutSet {n : ℕ} (s : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ s i = 1)

/-- Explicit filter formula for `spinCutSet`. -/
theorem spinCutSet_def {n : ℕ} (s : Fin n → ℝ) :
    spinCutSet s = Finset.univ.filter (fun i ↦ s i = 1) :=
  rfl

@[simp, grind =]
theorem mem_spinCutSet {n : ℕ} {s : Fin n → ℝ} {i : Fin n} :
    i ∈ spinCutSet s ↔ s i = 1 := by
  simp [spinCutSet]

/-- For a symmetric edge-weight matrix $w$ and an Ising spin vector $s \in \{-1, 1\}^n$, the cut
weight of $\{i \mid s_i = 1\}$ equals $\sum_{i < j} w_{ij} \frac{1 - s_i s_j}{2}$. -/
theorem cutWeight_spinCutSet_eq_sum_upper {n : ℕ} {w : Matrix (Fin n) (Fin n) ℝ}
    {s : Fin n → ℝ} (hw : w.IsSymm) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    cutWeight w (spinCutSet s) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), w i j * ((1 - s i * s j) / 2) := by
  classical
  set A := spinCutSet s
  have hA : ∀ i, i ∈ A ↔ s i = 1 := fun _ ↦ mem_spinCutSet
  have hcutA : cutWeight w A = ∑ i : Fin n, ∑ j : Fin n, if i ∈ A ∧ j ∈ Aᶜ then w i j else 0 := by
    rw [cutWeight]
    calc
      (∑ i ∈ A, ∑ j ∈ Aᶜ, w i j)
          = ∑ i : Fin n, if i ∈ A then (∑ j ∈ Aᶜ, w i j) else 0 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ i : Fin n, ∑ j : Fin n, if i ∈ A ∧ j ∈ Aᶜ then w i j else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs with hi
            · simp only [hi, true_and, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
                Finset.univ_inter]
            · simp [hi]
  have hcutAc :
      cutWeight w Aᶜ = ∑ i : Fin n, ∑ j : Fin n, if i ∈ Aᶜ ∧ j ∈ A then w i j else 0 := by
    rw [cutWeight, compl_compl]
    calc
      (∑ i ∈ Aᶜ, ∑ j ∈ A, w i j)
          = ∑ i : Fin n, if i ∈ Aᶜ then (∑ j ∈ A, w i j) else 0 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ i : Fin n, ∑ j : Fin n, if i ∈ Aᶜ ∧ j ∈ A then w i j else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs with hi
            · simp only [hi, true_and, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
                Finset.univ_inter]
            · simp [hi]
  have hpt : ∀ i j : Fin n,
      (if i ∈ A ∧ j ∈ Aᶜ then w i j else 0) + (if i ∈ Aᶜ ∧ j ∈ A then w i j else 0) =
        w i j * ((1 - s i * s j) / 2) := by
    intro i j
    rcases hs i with hi | hi <;> rcases hs j with hj | hj
    · have hiA : i ∈ A := (hA i).mpr hi
      have hjA : j ∈ A := (hA j).mpr hj
      simp [hiA, hjA, hi, hj]
    · have hiA : i ∈ A := (hA i).mpr hi
      have hjA : j ∉ A := by rw [hA]; linarith
      simp only [Finset.mem_compl, hiA, hjA, not_false_eq_true, not_true_eq_false, and_self,
        ↓reduceIte, add_zero, hi, hj]
      ring
    · have hiA : i ∉ A := by rw [hA]; linarith
      have hjA : j ∈ A := (hA j).mpr hj
      simp only [Finset.mem_compl, hiA, hjA, not_false_eq_true, not_true_eq_false, and_self,
        ↓reduceIte, zero_add, hi, hj]
      ring
    · have hiA : i ∉ A := by rw [hA]; linarith
      have hjA : j ∉ A := by rw [hA]; linarith
      simp [hiA, hjA, hi, hj]
  have hsum_full :
      2 * cutWeight w A = ∑ i : Fin n, ∑ j : Fin n, w i j * ((1 - s i * s j) / 2) := by
    have htwo : 2 * cutWeight w A = cutWeight w A + cutWeight w Aᶜ := by
      rw [cutWeight_compl hw A, two_mul]
    rw [htwo, hcutA, hcutAc]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hpt i j
  have hupper :
      (∑ i : Fin n, ∑ j : Fin n, w i j * ((1 - s i * s j) / 2)) =
        2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), w i j * ((1 - s i * s j) / 2) := by
    refine sum_univ_eq_two_mul_sum_upper (fun i j ↦ w i j * ((1 - s i * s j) / 2)) ?_ ?_
    · intro i
      rcases hs i with hi | hi <;> simp [hi]
    · intro i j
      rw [hw.apply j i, mul_comm (s i) (s j)]
  linarith

/-- For a symmetric edge-weight matrix $w$ and an Ising spin vector $s \in \{-1, 1\}^n$, the
negative upper-triangular spin correlation $-\sum_{i < j} w_{ij} s_i s_j$ equals
$2\,\mathrm{Cut}_w(\{i \mid s_i = 1\}) - W$. -/
theorem neg_sum_upper_mul_spin_eq_two_mul_cutWeight_sub {n : ℕ} {w : Matrix (Fin n) (Fin n) ℝ}
    {s : Fin n → ℝ} (hw : w.IsSymm) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    - (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), w i j * (s i * s j)) =
      2 * cutWeight w (spinCutSet s) - totalEdgeWeight w := by
  rw [cutWeight_spinCutSet_eq_sum_upper hw hs, totalEdgeWeight_def, Finset.mul_sum]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- For a symmetric edge-weight matrix $w$ and an Ising spin vector $s \in \{-1, 1\}^n$, the
negative upper-triangular spin correlation $-\sum_{i < j} w_{ij} s_i s_j$ is at most
$2\,\mathrm{MaxCut}(G, w) - W$. -/
theorem neg_sum_upper_mul_spin_le_two_mul_maxCut_sub {n : ℕ} {w : Matrix (Fin n) (Fin n) ℝ}
    {s : Fin n → ℝ} (hw : w.IsSymm) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    - (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), w i j * (s i * s j)) ≤
      2 * maxCut w - totalEdgeWeight w := by
  rw [neg_sum_upper_mul_spin_eq_two_mul_cutWeight_sub hw hs]
  have hle := cutWeight_le_maxCut w (spinCutSet s)
  linarith

/-! ### Unweighted complete graph $K_n$ -/

/-- All-ones matrix $J_n \in \mathbb{R}^{n \times n}$ representing unit edge weights $w_{ij} = 1$
on the complete graph $K_n$. -/
def unitEdgeWeight (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun _ _ ↦ 1

/-- Explicit constant-function formula for `unitEdgeWeight`. -/
theorem unitEdgeWeight_def (n : ℕ) :
    unitEdgeWeight n = fun _ _ ↦ 1 :=
  rfl

@[simp, grind =]
theorem unitEdgeWeight_apply {n : ℕ} (i j : Fin n) :
    unitEdgeWeight n i j = 1 :=
  rfl

/-- The unit edge-weight matrix is symmetric. -/
theorem isSymm_unitEdgeWeight (n : ℕ) :
    (unitEdgeWeight n).IsSymm :=
  Matrix.IsSymm.ext fun _ _ ↦ rfl

/-- Every entry of the unit edge-weight matrix is nonnegative. -/
theorem unitEdgeWeight_nonneg {n : ℕ} (i j : Fin n) :
    0 ≤ unitEdgeWeight n i j := by
  simp

private lemma two_mul_choose_two_add_eq_sq (n : ℕ) :
    2 * Nat.choose n 2 + n = n ^ 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    calc
      2 * (m + Nat.choose m 2) + (m + 1) = (2 * Nat.choose m 2 + m) + (2 * m + 1) := by ring
      _ = m ^ 2 + (2 * m + 1) := by rw [ih]
      _ = (m + 1) ^ 2 := by ring

/-- Under unit edge weights, the total upper-triangular edge weight of $K_n$ equals
$\binom{n}{2}$. -/
theorem totalEdgeWeight_unitEdgeWeight (n : ℕ) :
    totalEdgeWeight (unitEdgeWeight n) = (Nat.choose n 2 : ℝ) := by
  have hoff :
      (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else 1) =
        2 * totalEdgeWeight (unitEdgeWeight n) := by
    rw [sum_univ_eq_two_mul_sum_upper (fun i j ↦ if i = j then (0 : ℝ) else 1)
      (fun i ↦ by simp) (fun i j ↦ by simp [eq_comm])]
    rw [totalEdgeWeight_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : i ≠ j := (Finset.mem_filter.mp hj).2.ne
    simp [hne]
  have hfull :
      (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else 1) + (n : ℝ) = (n : ℝ) ^ 2 := by
    have hrow : ∀ i : Fin n, (∑ j : Fin n, if i = j then (0 : ℝ) else 1) + 1 = (n : ℝ) := by
      intro i
      calc
        (∑ j : Fin n, if i = j then (0 : ℝ) else 1) + 1
            = (∑ j : Fin n, if i = j then (0 : ℝ) else 1) +
                ∑ j : Fin n, if i = j then (1 : ℝ) else 0 := by simp
        _ = ∑ j : Fin n, ((if i = j then (0 : ℝ) else 1) + (if i = j then 1 else 0)) :=
              Finset.sum_add_distrib.symm
        _ = ∑ _ : Fin n, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              split_ifs <;> ring
        _ = (n : ℝ) := by simp
    have hsum_rows :
        (∑ i : Fin n, ((∑ j : Fin n, if i = j then (0 : ℝ) else 1) + 1)) = (n : ℝ) ^ 2 := by
      calc
        (∑ i : Fin n, ((∑ j : Fin n, if i = j then (0 : ℝ) else 1) + 1))
            = ∑ _ : Fin n, (n : ℝ) := Finset.sum_congr rfl fun i _ ↦ hrow i
        _ = (n : ℝ) ^ 2 := by simp [sq]
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] using hsum_rows
  have hchoose : 2 * (Nat.choose n 2 : ℝ) + (n : ℝ) = (n : ℝ) ^ 2 := by
    exact_mod_cast two_mul_choose_two_add_eq_sq n
  linarith

/-- Under unit edge weights on $K_n$, a vertex subset $A$ has cut weight $|A|\,(n - |A|)$. -/
theorem cutWeight_unitEdgeWeight {n : ℕ} (A : Finset (Fin n)) :
    cutWeight (unitEdgeWeight n) A = (A.card : ℝ) * ((n - A.card : ℕ) : ℝ) := by
  rw [cutWeight]
  simp only [unitEdgeWeight_apply, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_compl,
    Fintype.card_fin]

private lemma mul_sub_le_sq_div_four {n k : ℕ} (hk : k ≤ n) :
    k * (n - k) ≤ n ^ 2 / 4 := by
  set m := n - k
  have hkm : k + m = n := Nat.add_sub_of_le hk
  have hfour_int : (4 * (k * m) : ℤ) ≤ ((k + m : ℕ) : ℤ) ^ 2 := by
    push_cast
    nlinarith [sq_nonneg ((k : ℤ) - (m : ℤ))]
  have hfour : 4 * (k * m) ≤ n ^ 2 := by
    rw [← hkm]
    exact_mod_cast hfour_int
  omega

private lemma half_mul_sub_half_eq_sq_div_four (n : ℕ) :
    (n / 2) * (n - n / 2) = n ^ 2 / 4 := by
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
  have hdiv : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
  set q := n / 2
  rcases hmod with h0 | h1
  · have hn : n = 2 * q := by omega
    have hsub : n - q = q := by omega
    have hsq : n ^ 2 = 4 * (q * q) := by rw [hn]; ring
    rw [hsub, hsq]
    omega
  · have hn : n = 2 * q + 1 := by omega
    have hsub : n - q = q + 1 := by omega
    have hsq : n ^ 2 = 4 * (q * (q + 1)) + 1 := by rw [hn]; ring
    rw [hsub, hsq]
    omega

/-- The maximum cut weight of the unweighted complete graph $K_n$ equals
$\lfloor n^2 / 4 \rfloor$. -/
theorem maxCut_unitEdgeWeight (n : ℕ) :
    maxCut (unitEdgeWeight n) = ((n ^ 2 / 4 : ℕ) : ℝ) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty _ fun A _ ↦ ?_
    rw [cutWeight_unitEdgeWeight, ← Nat.cast_mul, Nat.cast_le]
    have hk : A.card ≤ n := by
      simpa only [Fintype.card_fin] using A.card_le_univ
    exact mul_sub_le_sq_div_four hk
  · have hhalf_le : n / 2 ≤ (Finset.univ : Finset (Fin n)).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨A, -, hAcard⟩ := Finset.exists_subset_card_eq hhalf_le
    calc
      ((n ^ 2 / 4 : ℕ) : ℝ)
          = (((n / 2) * (n - n / 2) : ℕ) : ℝ) := by
            rw [half_mul_sub_half_eq_sq_div_four]
      _ = (A.card : ℝ) * ((n - A.card : ℕ) : ℝ) := by
            rw [← hAcard, Nat.cast_mul]
      _ = cutWeight (unitEdgeWeight n) A := (cutWeight_unitEdgeWeight A).symm
      _ ≤ maxCut (unitEdgeWeight n) := cutWeight_le_maxCut (unitEdgeWeight n) A

/-- For every $n \in \mathbb{N}$, $2 \lfloor n^2 / 4 \rfloor - \binom{n}{2} \le n / 2$. -/
theorem two_mul_floor_sq_div_four_sub_choose_le_half (n : ℕ) :
    2 * ((n ^ 2 / 4 : ℕ) : ℝ) - (Nat.choose n 2 : ℝ) ≤ (n : ℝ) / 2 := by
  have hchoose : 2 * (Nat.choose n 2 : ℝ) + (n : ℝ) = (n : ℝ) ^ 2 := by
    exact_mod_cast two_mul_choose_two_add_eq_sq n
  have hfloor_nat : 4 * (n ^ 2 / 4) ≤ n ^ 2 := Nat.mul_div_le (n ^ 2) 4
  have hfloor : 4 * ((n ^ 2 / 4 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast hfloor_nat
  linarith

/-- For the unweighted complete graph $K_n$, $2\,\mathrm{MaxCut}(K_n) - W \le n / 2$. -/
theorem two_mul_maxCut_unitEdgeWeight_sub_totalEdgeWeight_le (n : ℕ) :
    2 * maxCut (unitEdgeWeight n) - totalEdgeWeight (unitEdgeWeight n) ≤ (n : ℝ) / 2 := by
  rw [maxCut_unitEdgeWeight, totalEdgeWeight_unitEdgeWeight]
  exact two_mul_floor_sq_div_four_sub_choose_le_half n

end Papers.arxiv_2609_10474

end
