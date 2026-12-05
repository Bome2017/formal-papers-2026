module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Martínez, Iker Malaina,
   "Wythoff-Fibonacci Sequences and a Perturbed Greedy Almost-involution",
   arXiv:2607.00814 (v1, 2026-07-01), https://arxiv.org/abs/2607.00814v1. Original paper
   copyright (c) 2026 Luis Martínez, Iker Malaina, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
   of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Beatty.Wythoff
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.Linarith

/-!
# Greedy Array Construction and the Classical Wythoff Swap Row

This module formalizes the infinite greedy array construction of Algorithm 1 and the closed-form
characterization of its third row (row index `2`) from Martínez and Malaina (`arXiv:2607.00814v1`,
Section 1) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_00814.greedyArrayEntry`: the $(i, j)$-entry $q_{i, j}$ defined by
  lexicographic well-founded recursion via the minimum excluded nonnegative integer rule.
* `Papers.arxiv_2607_00814.greedyArrayEntry_eq`,
  `Papers.arxiv_2607_00814.greedyArrayEntry_eq_iff`,
  `Papers.arxiv_2607_00814.greedyArrayEntry_eq_sInf`: exact unfolding equation, membership
  characterization, and guarded `sInf` minimum-excludant formula matching Algorithm 1.
* `Papers.arxiv_2607_00814.greedyArrayMatrix`,
  `Papers.arxiv_2607_00814.greedyArrayMatrix_apply`,
  `Papers.arxiv_2607_00814.greedyArrayMatrix_mono`,
  `Papers.arxiv_2607_00814.greedyArrayMatrix_spec`: finite $(m + 1) \times n$ matrix
  truncations $Q^{[m, n]}$, inclusion compatibility, and row-column greedy specification.
* `Papers.arxiv_2607_00814.greedyArrayEntry_zero`,
  `Papers.arxiv_2607_00814.greedyArrayEntry_one`,
  `Papers.arxiv_2607_00814.greedyArrayEntry_two_eq_mex`: explicit evaluation of rows `0` and
  `1` and specialized mex recurrence for row `2`.
* `Papers.arxiv_2607_00814.greedyArrayEntry_two_eq_wythoffSwap`,
  `Papers.arxiv_2607_00814.greedyArrayEntry_two_formula`,
  `Papers.arxiv_2607_00814.greedyArrayEntry_two_eq_ite_floor`,
  `Papers.arxiv_2607_00814.greedyArrayEntry_two_involutive`,
  `Papers.arxiv_2607_00814.greedyArrayEntry_two_bijective`,
  `Papers.arxiv_2607_00814.greedyArrayEntry_two_sub_self_bijective`,
  `Papers.arxiv_2607_00814.greedyArrayEntry_two_small_values`: identification of row `2` with
  `Beatty.wythoffSwap`, the three-branch floor formula, involution and bijection properties,
  signed displacement bijection, and the initial terms for $j = 0, \dots, 9$.

## Source correspondence

* Algorithm 1 (`\label{alg}`, `paper.tex`, lines 84–99):
  `Papers.arxiv_2607_00814.greedyArrayEntry`, `Papers.arxiv_2607_00814.greedyArrayEntry_eq`,
  `Papers.arxiv_2607_00814.greedyArrayEntry_eq_sInf`,
  `Papers.arxiv_2607_00814.greedyArrayMatrix`,
  `Papers.arxiv_2607_00814.greedyArrayMatrix_apply`,
  `Papers.arxiv_2607_00814.greedyArrayMatrix_mono`,
  `Papers.arxiv_2607_00814.greedyArrayMatrix_spec`.
* Equation (1) (`\label{gvqj}`, `paper.tex`, lines 101–106):
  `Papers.arxiv_2607_00814.greedyArrayEntry_zero`,
  `Papers.arxiv_2607_00814.greedyArrayEntry_one`,
  `Papers.arxiv_2607_00814.greedyArrayEntry_two_eq_mex`,
  `Papers.arxiv_2607_00814.greedyArrayEntry_two_eq_wythoffSwap`,
  `Papers.arxiv_2607_00814.greedyArrayEntry_two_formula`,
  `Papers.arxiv_2607_00814.greedyArrayEntry_two_involutive`,
  `Papers.arxiv_2607_00814.greedyArrayEntry_two_small_values`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_00814

/-!
## Algorithm 1 greedy array construction
-/

section GreedyArray

private lemma mem_image_toNat_filter_nonneg_iff {S : Finset ℤ} {x : ℕ} :
    x ∈ (S.filter (0 ≤ ·)).image Int.toNat ↔ (x : ℤ) ∈ S := by
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
    rwa [Int.toNat_of_nonneg hz0]
  · intro hx
    exact ⟨(x : ℤ), ⟨hx, Int.natCast_nonneg x⟩, Int.toNat_natCast x⟩

/-- The $(i, j)$-entry $q_{i, j}$ of the infinite greedy array, defined by lexicographic
well-founded recursion on $(i, j) \in \mathbb{N} \times \mathbb{N}$ as the minimum excluded
nonnegative integer of
$\{q_{i, k} + q_{l, j} - q_{l, k} \mid 0 \le l < i, \, 0 \le k < j\} \cap \mathbb{Z}_{\ge 0}$. -/
def greedyArrayEntry (i j : ℕ) : ℕ :=
  WellFounded.fix (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf (fun p rec ↦
    let S : Finset ℤ :=
      (Finset.range p.1 ×ˢ Finset.range p.2).attach.image
        (fun (q : {x : ℕ × ℕ // x ∈ Finset.range p.1 ×ˢ Finset.range p.2}) ↦
          have hq1 : q.1.1 < p.1 := Finset.mem_range.1 (Finset.mem_product.1 q.2).1
          have hq2 : q.1.2 < p.2 := Finset.mem_range.1 (Finset.mem_product.1 q.2).2
          (rec (p.1, q.1.2) (Prod.Lex.right p.1 hq2) : ℤ) +
            (rec (q.1.1, p.2) (Prod.Lex.left p.2 p.2 hq1) : ℤ) -
            (rec (q.1.1, q.1.2) (Prod.Lex.left q.1.2 p.2 hq1) : ℤ))
    Nat.mexGap 1 ((S.filter (0 ≤ ·)).image Int.toNat)) (i, j)

/-- Exact unfolding equation for `greedyArrayEntry` via the greedy `mex` recurrence. -/
theorem greedyArrayEntry_eq (i j : ℕ) :
    greedyArrayEntry i j =
      Nat.mexGap 1
        ((((Finset.range i ×ˢ Finset.range j).image fun p ↦
          (greedyArrayEntry i p.2 : ℤ) + (greedyArrayEntry p.1 j : ℤ) -
            (greedyArrayEntry p.1 p.2 : ℤ)).filter (0 ≤ ·)).image Int.toNat) := by
  rw [greedyArrayEntry, WellFounded.fix_eq]
  dsimp only
  refine congrArg (Nat.mexGap 1)
    (congrArg (Finset.image Int.toNat) (congrArg (Finset.filter _) ?_))
  ext z
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, rfl⟩

/-- Exact characterization of `greedyArrayEntry i j = t` via excluded and covered values. -/
theorem greedyArrayEntry_eq_iff (i j t : ℕ) :
    greedyArrayEntry i j = t ↔
      (¬ ∃ l < i, ∃ k < j,
        (greedyArrayEntry i k : ℤ) + (greedyArrayEntry l j : ℤ) -
          (greedyArrayEntry l k : ℤ) = (t : ℤ)) ∧
      ∀ x < t, ∃ l < i, ∃ k < j,
        (greedyArrayEntry i k : ℤ) + (greedyArrayEntry l j : ℤ) -
          (greedyArrayEntry l k : ℤ) = (x : ℤ) := by
  rw [greedyArrayEntry_eq, Nat.mexGap_one_eq_iff]
  simp only [mem_image_toNat_filter_nonneg_iff]
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨hnot, hlt⟩
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rintro ⟨l, hl, k, hk, heq⟩
      exact hnot ⟨l, k, ⟨hl, hk⟩, heq⟩
    · obtain ⟨l, k, ⟨hl, hk⟩, heq⟩ := hlt x hx
      exact ⟨l, hl, k, hk, heq⟩
  · rintro ⟨hnot, hlt⟩
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rintro ⟨l, k, ⟨hl, hk⟩, heq⟩
      exact hnot ⟨l, hl, k, hk, heq⟩
    · obtain ⟨l, hl, k, hk, heq⟩ := hlt x hx
      exact ⟨l, k, ⟨hl, hk⟩, heq⟩

/-- Minimum-excluded-value (`sInf`) characterization of `greedyArrayEntry i j` matching
$\mathrm{mex}(S \cap \mathbb{Z}_{\ge 0}) = \min(\mathbb{Z}_{\ge 0} \setminus S)$, together with
nonemptiness of the complement set. -/
theorem greedyArrayEntry_eq_sInf (i j : ℕ) :
    {x : ℕ | ¬ ∃ l < i, ∃ k < j,
      (greedyArrayEntry i k : ℤ) + (greedyArrayEntry l j : ℤ) -
        (greedyArrayEntry l k : ℤ) = (x : ℤ)}.Nonempty ∧
    greedyArrayEntry i j =
      sInf {x : ℕ | ¬ ∃ l < i, ∃ k < j,
        (greedyArrayEntry i k : ℤ) + (greedyArrayEntry l j : ℤ) -
          (greedyArrayEntry l k : ℤ) = (x : ℤ)} := by
  obtain ⟨hnot, hlt⟩ := (greedyArrayEntry_eq_iff i j (greedyArrayEntry i j)).1 rfl
  refine ⟨⟨greedyArrayEntry i j, hnot⟩, le_antisymm ?_ (Nat.sInf_le hnot)⟩
  exact le_csInf ⟨greedyArrayEntry i j, hnot⟩ fun x hx ↦
    not_lt.1 fun hxl ↦ hx (hlt x hxl)

/-- The $(m + 1) \times n$ greedy array matrix truncation $Q^{[m, n]}$ of `greedyArrayEntry`. -/
def greedyArrayMatrix (m n : ℕ) : Matrix (Fin (m + 1)) (Fin n) ℕ :=
  Matrix.of fun (i : Fin (m + 1)) (j : Fin n) ↦ greedyArrayEntry i j

/-- Definitional unfolding of `greedyArrayMatrix`. -/
theorem greedyArrayMatrix_def (m n : ℕ) :
    greedyArrayMatrix m n = Matrix.of fun (i : Fin (m + 1)) (j : Fin n) ↦ greedyArrayEntry i j := by
  rfl

/-- Entry evaluation of `greedyArrayMatrix`. -/
@[simp, grind =]
theorem greedyArrayMatrix_apply (m n : ℕ) (i : Fin (m + 1)) (j : Fin n) :
    greedyArrayMatrix m n i j = greedyArrayEntry i j := by
  rfl

/-- Inclusion compatibility of the matrices $Q^{[m, n]}$: increasing $m$ or $n$ preserves all
existing entries. -/
theorem greedyArrayMatrix_mono {m m' n n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    {i j : ℕ} (hi : i ≤ m) (hj : j < n) :
    greedyArrayMatrix m' n' ⟨i, by omega⟩ ⟨j, by omega⟩ =
      greedyArrayMatrix m n ⟨i, by omega⟩ ⟨j, by omega⟩ := by
  simp

/-- Matrix-level greedy specification: every entry $Q^{[m, n]}_{i, j}$ is the minimum excluded
nonnegative integer of
$\{Q^{[m, n]}_{i, k} + Q^{[m, n]}_{l, j} - Q^{[m, n]}_{l, k} \mid 0 \le l < i, \,
0 \le k < j\} \cap \mathbb{Z}_{\ge 0}$. -/
theorem greedyArrayMatrix_spec (m n : ℕ) (i : Fin (m + 1)) (j : Fin n) :
    greedyArrayMatrix m n i j =
      Nat.mexGap 1
        ((((Finset.univ.filter (· < i) ×ˢ Finset.univ.filter (· < j)).image fun p ↦
          (greedyArrayMatrix m n i p.2 : ℤ) + (greedyArrayMatrix m n p.1 j : ℤ) -
            (greedyArrayMatrix m n p.1 p.2 : ℤ)).filter (0 ≤ ·)).image Int.toNat) := by
  rw [greedyArrayMatrix_apply, greedyArrayEntry_eq]
  congr 3
  ext z
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_range, greedyArrayMatrix_apply, Prod.exists]
  constructor
  · rintro ⟨l, k, ⟨hl, hk⟩, heq⟩
    exact ⟨⟨l, Nat.lt_trans hl i.isLt⟩, ⟨k, Nat.lt_trans hk j.isLt⟩, ⟨hl, hk⟩, heq⟩
  · rintro ⟨l, k, ⟨hl, hk⟩, heq⟩
    exact ⟨l.1, k.1, ⟨hl, hk⟩, heq⟩

end GreedyArray

/-!
## Explicit rows 0, 1, and 2
-/

section ExplicitRows

/-- Row `0` of the greedy array is identically zero: $q_{0, j} = 0$ for all $j \in \mathbb{N}$. -/
@[simp, grind =]
theorem greedyArrayEntry_zero (j : ℕ) : greedyArrayEntry 0 j = 0 := by
  rw [greedyArrayEntry_eq]
  simp

/-- Row `1` of the greedy array is the identity: $q_{1, j} = j$ for all $j \in \mathbb{N}$. -/
@[simp, grind =]
theorem greedyArrayEntry_one (j : ℕ) : greedyArrayEntry 1 j = j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rw [greedyArrayEntry_eq_iff]
    constructor
    · rintro ⟨l, hl, k, hk, heq⟩
      have hl0 : l = 0 := by omega
      subst hl0
      rw [greedyArrayEntry_zero, greedyArrayEntry_zero, ih k hk] at heq
      omega
    · intro x hx
      refine ⟨0, by omega, x, hx, ?_⟩
      rw [greedyArrayEntry_zero, greedyArrayEntry_zero, ih x hx]
      omega

/-- Specialized mex recurrence for row `2` of the greedy array:
$q_{2, j} = \mathrm{mex}_1(U_j \cup W_j)$, where $U_j = \{q_{2, k} \mid k < j\}$ and
$W_j = \{q_{2, k} - k + j \mid k < j\} \cap \mathbb{Z}_{\ge 0}$. -/
theorem greedyArrayEntry_two_eq_mex (j : ℕ) :
    greedyArrayEntry 2 j =
      Nat.mexGap 1
        (((Finset.range j).image (greedyArrayEntry 2)) ∪
          (((Finset.range j).image (fun k ↦ (greedyArrayEntry 2 k : ℤ) - k + j)).filter
            (0 ≤ ·)).image Int.toNat) := by
  rw [greedyArrayEntry_eq]
  congr 1
  ext x
  rw [Finset.mem_union, mem_image_toNat_filter_nonneg_iff, mem_image_toNat_filter_nonneg_iff]
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨l, k, ⟨hl, hk⟩, heq⟩
    have hl_cases : l = 0 ∨ l = 1 := by omega
    rcases hl_cases with rfl | rfl
    · left
      rw [greedyArrayEntry_zero, greedyArrayEntry_zero] at heq
      exact ⟨k, hk, by omega⟩
    · right
      rw [greedyArrayEntry_one, greedyArrayEntry_one] at heq
      exact ⟨k, hk, by omega⟩
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, heq⟩)
    · refine ⟨0, k, ⟨by omega, hk⟩, ?_⟩
      rw [greedyArrayEntry_zero, greedyArrayEntry_zero]
      omega
    · refine ⟨1, k, ⟨by omega, hk⟩, ?_⟩
      rw [greedyArrayEntry_one, greedyArrayEntry_one]
      omega

end ExplicitRows

/-!
## Equation (1): identification of row 2 with the classical Wythoff swap
-/

section ThirdRow

private lemma natSeq_goldenRatio_le_of_le_sq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (h : Beatty.natSeq Real.goldenRatio n ≤ Beatty.natSeq (Real.goldenRatio ^ 2) m) :
    n ≤ Beatty.natSeq Real.goldenRatio m := by
  have hne : Beatty.natSeq Real.goldenRatio n ≠ Beatty.natSeq (Real.goldenRatio ^ 2) m :=
    fun heq ↦ Set.disjoint_left.1 Beatty.disjoint_natSeq_goldenRatio
      ⟨n, hn, rfl⟩ ⟨m, hm, heq.symm⟩
  have hlt : Beatty.natSeq Real.goldenRatio n < Beatty.natSeq (Real.goldenRatio ^ 2) m :=
    lt_of_le_of_ne h hne
  have hle : Beatty.natSeq Real.goldenRatio n ≤ Beatty.natSeq (Real.goldenRatio ^ 2) m - 1 := by
    omega
  rw [← Beatty.natSeq_goldenRatio_comp_self hm] at hle
  exact (Beatty.natSeq_strictMono Real.one_lt_goldenRatio).le_iff_le.1 hle

private lemma natSeq_goldenRatio_sq_lt_of_lt {n m : ℕ}
    (hm_lt : Beatty.natSeq Real.goldenRatio m < Beatty.natSeq Real.goldenRatio n)
    (hmn : n ≤ Beatty.natSeq Real.goldenRatio m) :
    Beatty.natSeq (Real.goldenRatio ^ 2)
        (Beatty.natSeq Real.goldenRatio n - Beatty.natSeq Real.goldenRatio m) <
      Beatty.natSeq Real.goldenRatio n := by
  set d := Beatty.natSeq Real.goldenRatio n - Beatty.natSeq Real.goldenRatio m
  have hd_pos : 0 < d := by omega
  have hle_an : n ≤ Beatty.natSeq Real.goldenRatio n := Beatty.le_natSeq_goldenRatio n
  have hd_le : d ≤ Beatty.natSeq Real.goldenRatio n - n := by omega
  have han_le : (Beatty.natSeq Real.goldenRatio n : ℝ) ≤ (n : ℝ) * Real.goldenRatio := by
    rw [Beatty.natSeq_def]
    exact Nat.floor_le (mul_nonneg n.cast_nonneg Real.goldenRatio_pos.le)
  have hd_real : (d : ℝ) ≤ (n : ℝ) * (Real.goldenRatio - 1) := by
    have hd_cast : (d : ℝ) ≤ ((Beatty.natSeq Real.goldenRatio n - n : ℕ) : ℝ) := by
      exact_mod_cast hd_le
    rw [Nat.cast_sub hle_an] at hd_cast
    linarith
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hmul_sub : Real.goldenRatio * (Real.goldenRatio - 1) = 1 := by
    have hsq := Real.goldenRatio_sq
    linarith
  have hdφ_le : (d : ℝ) * Real.goldenRatio ≤ (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hd_real hφ_pos.le
    nlinarith
  have hdφ_ne : (d : ℝ) * Real.goldenRatio ≠ (n : ℝ) :=
    (Real.goldenRatio_irrational.natCast_mul hd_pos.ne').ne_nat n
  have hdφ_lt : (d : ℝ) * Real.goldenRatio < (n : ℝ) := lt_of_le_of_ne hdφ_le hdφ_ne
  have had_le : (Beatty.natSeq Real.goldenRatio d : ℝ) ≤ (d : ℝ) * Real.goldenRatio := by
    rw [Beatty.natSeq_def]
    exact Nat.floor_le (mul_nonneg d.cast_nonneg hφ_pos.le)
  have had_lt : Beatty.natSeq Real.goldenRatio d < n := by
    exact_mod_cast lt_of_le_of_lt had_le hdφ_lt
  have hcomp : Beatty.natSeq (Real.goldenRatio ^ 2) d + 1 =
      Beatty.natSeq Real.goldenRatio (Beatty.natSeq Real.goldenRatio d + 1) :=
    (Beatty.natSeq_goldenRatio_comp_self_add_one d).symm
  have hmono : Beatty.natSeq Real.goldenRatio (Beatty.natSeq Real.goldenRatio d + 1) ≤
      Beatty.natSeq Real.goldenRatio n :=
    (Beatty.natSeq_strictMono Real.one_lt_goldenRatio).monotone (by omega)
  omega

/-- Row `2` of the greedy array coincides with `Beatty.wythoffSwap` for all $j \in \mathbb{N}$. -/
theorem greedyArrayEntry_two_eq_wythoffSwap (j : ℕ) :
    greedyArrayEntry 2 j = Beatty.wythoffSwap j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rw [greedyArrayEntry_two_eq_mex, Nat.mexGap_one_eq_iff]
    simp only [Finset.mem_union, mem_image_toNat_filter_nonneg_iff]
    simp only [Finset.mem_image, Finset.mem_range]
    have hq_not_U : ¬ ∃ k < j, greedyArrayEntry 2 k = Beatty.wythoffSwap j := by
      rintro ⟨k, hk, heq⟩
      rw [ih k hk] at heq
      exact hk.ne (Beatty.wythoffSwap_bijective.injective heq)
    have hq_not_W :
        ¬ ∃ k < j, (greedyArrayEntry 2 k : ℤ) - k + j = (Beatty.wythoffSwap j : ℤ) := by
      rintro ⟨k, hk, heq⟩
      rw [ih k hk] at heq
      have hdiff : (Beatty.wythoffSwap k : ℤ) - (k : ℤ) =
          (Beatty.wythoffSwap j : ℤ) - (j : ℤ) := by omega
      exact hk.ne (Beatty.wythoffSwap_sub_self_bijective.injective hdiff)
    refine ⟨not_or.2 ⟨hq_not_U, hq_not_W⟩, fun x hx ↦ ?_⟩
    have hj_pos : 0 < j := by
      by_contra hj0
      have hj_eq : j = 0 := by omega
      subst hj_eq
      simp at hx
    rcases Nat.eq_zero_or_pos x with rfl | hx_pos
    · left
      exact ⟨0, hj_pos, by rw [ih 0 hj_pos, Beatty.wythoffSwap_zero]⟩
    · by_cases hqx_lt : Beatty.wythoffSwap x < j
      · left
        refine ⟨Beatty.wythoffSwap x, hqx_lt, ?_⟩
        rw [ih (Beatty.wythoffSwap x) hqx_lt, Beatty.wythoffSwap_involutive]
      · right
        have hqx_ge : j ≤ Beatty.wythoffSwap x := by omega
        have hj_cov : j ∈ Beatty.natSeq Real.goldenRatio '' Set.Ioi 0 ∪
            Beatty.natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0 := by
          rw [Beatty.natSeq_goldenRatio_union]
          exact hj_pos
        have hx_cov : x ∈ Beatty.natSeq Real.goldenRatio '' Set.Ioi 0 ∪
            Beatty.natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0 := by
          rw [Beatty.natSeq_goldenRatio_union]
          exact hx_pos
        rcases hj_cov with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
        · rw [Beatty.wythoffSwap_natSeq_goldenRatio] at hx
          by_cases hxj : x = Beatty.natSeq Real.goldenRatio n
          · refine ⟨0, hj_pos, ?_⟩
            rw [ih 0 hj_pos, Beatty.wythoffSwap_zero]
            omega
          · by_cases hgt : Beatty.natSeq Real.goldenRatio n < x
            · have hbn := Beatty.natSeq_goldenRatio_sq n
              have hd_lt : x - Beatty.natSeq Real.goldenRatio n < n := by omega
              have hk_lt : Beatty.natSeq Real.goldenRatio (x - Beatty.natSeq Real.goldenRatio n) <
                  Beatty.natSeq Real.goldenRatio n :=
                Beatty.natSeq_strictMono Real.one_lt_goldenRatio hd_lt
              refine ⟨Beatty.natSeq Real.goldenRatio (x - Beatty.natSeq Real.goldenRatio n),
                hk_lt, ?_⟩
              rw [ih _ hk_lt]
              have hdisp :=
                Beatty.wythoffSwap_sub_self_natSeq_goldenRatio
                  (x - Beatty.natSeq Real.goldenRatio n)
              omega
            · have hx_lt_j : x < Beatty.natSeq Real.goldenRatio n := by omega
              rcases hx_cov with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
              · rw [Beatty.wythoffSwap_natSeq_goldenRatio] at hqx_ge
                have hn_le := natSeq_goldenRatio_le_of_le_sq hm hn hqx_ge
                have hk_lt : Beatty.natSeq (Real.goldenRatio ^ 2)
                    (Beatty.natSeq Real.goldenRatio n - Beatty.natSeq Real.goldenRatio m) <
                    Beatty.natSeq Real.goldenRatio n :=
                  natSeq_goldenRatio_sq_lt_of_lt hx_lt_j hn_le
                refine ⟨Beatty.natSeq (Real.goldenRatio ^ 2)
                    (Beatty.natSeq Real.goldenRatio n - Beatty.natSeq Real.goldenRatio m),
                  hk_lt, ?_⟩
                rw [ih _ hk_lt]
                have hdisp :=
                  Beatty.wythoffSwap_sub_self_natSeq_goldenRatio_sq
                    (Beatty.natSeq Real.goldenRatio n - Beatty.natSeq Real.goldenRatio m)
                omega
              · rw [Beatty.wythoffSwap_natSeq_goldenRatio_sq] at hqx_ge
                have hm_lt_n : m < n :=
                  (Beatty.natSeq_strictMono Beatty.holderConjugate_goldenRatio.symm.lt).lt_iff_lt.1
                    hx
                have ham_lt_an :
                    Beatty.natSeq Real.goldenRatio m < Beatty.natSeq Real.goldenRatio n :=
                  Beatty.natSeq_strictMono Real.one_lt_goldenRatio hm_lt_n
                omega
        · rw [Beatty.wythoffSwap_natSeq_goldenRatio_sq] at hx
          exfalso
          rcases hx_cov with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
          · rw [Beatty.wythoffSwap_natSeq_goldenRatio] at hqx_ge
            have hm_lt_n : m < n :=
              (Beatty.natSeq_strictMono Real.one_lt_goldenRatio).lt_iff_lt.1 hx
            have hbm_lt_bn :
                Beatty.natSeq (Real.goldenRatio ^ 2) m <
                  Beatty.natSeq (Real.goldenRatio ^ 2) n :=
              Beatty.natSeq_strictMono Beatty.holderConjugate_goldenRatio.symm.lt hm_lt_n
            omega
          · rw [Beatty.wythoffSwap_natSeq_goldenRatio_sq] at hqx_ge
            have hbn : Beatty.natSeq (Real.goldenRatio ^ 2) n =
                Beatty.natSeq Real.goldenRatio n + n := Beatty.natSeq_goldenRatio_sq n
            have hle : Beatty.natSeq Real.goldenRatio m ≤
                Beatty.natSeq (Real.goldenRatio ^ 2) m := by
              rw [Beatty.natSeq_goldenRatio_sq]
              omega
            omega

/-- Row `2` at column `0` vanishes: $q_{2, 0} = 0$. -/
@[simp, grind =]
theorem greedyArrayEntry_two_zero : greedyArrayEntry 2 0 = 0 := by
  rw [greedyArrayEntry_two_eq_wythoffSwap, Beatty.wythoffSwap_zero]

/-- Second branch of the third-row closed formula: for $j \in a(\mathbb{N}_{>0})$,
$q_{2, j} = \lfloor \varphi j \rfloor_+ + 1$. -/
theorem greedyArrayEntry_two_of_mem_natSeq_goldenRatio {j : ℕ}
    (hj : j ∈ Beatty.natSeq Real.goldenRatio '' Set.Ioi 0) :
    greedyArrayEntry 2 j = ⌊Real.goldenRatio * (j : ℝ)⌋₊ + 1 := by
  rw [greedyArrayEntry_two_eq_wythoffSwap, Beatty.wythoffSwap_eq_of_mem_natSeq_goldenRatio hj,
    Beatty.natSeq_def, mul_comm]

/-- Third branch of the third-row closed formula: for $j \in b(\mathbb{N}_{>0})$,
$q_{2, j} = \lfloor (\varphi - 1) j \rfloor_+$. -/
theorem greedyArrayEntry_two_of_mem_natSeq_goldenRatio_sq {j : ℕ}
    (hj : j ∈ Beatty.natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0) :
    greedyArrayEntry 2 j = ⌊(Real.goldenRatio - 1) * (j : ℝ)⌋₊ := by
  rw [greedyArrayEntry_two_eq_wythoffSwap,
    Beatty.wythoffSwap_eq_of_mem_natSeq_goldenRatio_sq hj, Beatty.natSeq_def, mul_comm]

/-- Closed-form piecewise floor formula for the third row $q_{2, j}$ over the
Rayleigh partition of $\mathbb{N}_{>0}$ into $a(\mathbb{N}_{>0})$ and $b(\mathbb{N}_{>0})$. -/
theorem greedyArrayEntry_two_formula (j : ℕ) :
    (j = 0 → greedyArrayEntry 2 j = 0) ∧
      (j ∈ Beatty.natSeq Real.goldenRatio '' Set.Ioi 0 →
        greedyArrayEntry 2 j = ⌊Real.goldenRatio * (j : ℝ)⌋₊ + 1) ∧
      (j ∈ Beatty.natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0 →
        greedyArrayEntry 2 j = ⌊(Real.goldenRatio - 1) * (j : ℝ)⌋₊) :=
  ⟨fun hj ↦ hj ▸ greedyArrayEntry_two_zero,
    greedyArrayEntry_two_of_mem_natSeq_goldenRatio,
    greedyArrayEntry_two_of_mem_natSeq_goldenRatio_sq⟩

/-- Explicit decidable piecewise floor evaluation for row `2` of the greedy array. -/
theorem greedyArrayEntry_two_eq_ite_floor (j : ℕ) :
    greedyArrayEntry 2 j =
      if j = 0 then 0
      else if Beatty.natSeq Real.goldenRatio ⌈(j : ℝ) / Real.goldenRatio⌉₊ = j then
        ⌊Real.goldenRatio * (j : ℝ)⌋₊ + 1
      else ⌊(Real.goldenRatio - 1) * (j : ℝ)⌋₊ := by
  rw [greedyArrayEntry_two_eq_wythoffSwap, Beatty.wythoffSwap_eq_ite_floor]
  simp only [Beatty.natSeq_def, mul_comm (j : ℝ)]
  rfl

/-- Row `2` of the greedy array is an involution on $\mathbb{N}$:
$q_{2, q_{2, j}} = j$ for all $j \in \mathbb{N}$. -/
theorem greedyArrayEntry_two_involutive : Function.Involutive (greedyArrayEntry 2) := by
  intro j
  rw [greedyArrayEntry_two_eq_wythoffSwap, greedyArrayEntry_two_eq_wythoffSwap]
  exact Beatty.wythoffSwap_involutive j

/-- Row `2` of the greedy array is a bijection $\mathbb{N} \to \mathbb{N}$. -/
theorem greedyArrayEntry_two_bijective : Function.Bijective (greedyArrayEntry 2) :=
  greedyArrayEntry_two_involutive.bijective

/-- The signed difference sequence $j \mapsto (q_{2, j} : \mathbb{Z}) - (j : \mathbb{Z})$ is a
bijection $\mathbb{N} \to \mathbb{Z}$. -/
theorem greedyArrayEntry_two_sub_self_bijective :
    Function.Bijective (fun j : ℕ ↦ (greedyArrayEntry 2 j : ℤ) - (j : ℤ)) := by
  simpa [greedyArrayEntry_two_eq_wythoffSwap] using Beatty.wythoffSwap_sub_self_bijective

end ThirdRow

/-!
## Concrete small values
-/

section Examples

/-- Concrete initial values $0, 2, 1, 5, 7, 3, 10, 4, 13, 15$ of the third row
$j \mapsto q_{2, j}$ for $j = 0, \dots, 9$. -/
theorem greedyArrayEntry_two_small_values :
    greedyArrayEntry 2 0 = 0 ∧ greedyArrayEntry 2 1 = 2 ∧ greedyArrayEntry 2 2 = 1 ∧
      greedyArrayEntry 2 3 = 5 ∧ greedyArrayEntry 2 4 = 7 ∧ greedyArrayEntry 2 5 = 3 ∧
      greedyArrayEntry 2 6 = 10 ∧ greedyArrayEntry 2 7 = 4 ∧ greedyArrayEntry 2 8 = 13 ∧
      greedyArrayEntry 2 9 = 15 := by
  obtain ⟨⟨_, ha1, ha2, ha3, ha4, ha5, ha6⟩, ⟨hb1, hb2, hb3⟩, _,
    ⟨_, hq1, hq2, hq3, hq5⟩⟩ := Beatty.wythoff_small_values
  have hb4 : Beatty.natSeq (Real.goldenRatio ^ 2) 4 = 10 := by
    rw [Beatty.natSeq_goldenRatio_sq, ha4]
  have hb5 : Beatty.natSeq (Real.goldenRatio ^ 2) 5 = 13 := by
    rw [Beatty.natSeq_goldenRatio_sq, ha5]
  have hb6 : Beatty.natSeq (Real.goldenRatio ^ 2) 6 = 15 := by
    rw [Beatty.natSeq_goldenRatio_sq, ha6]
  have h4 : greedyArrayEntry 2 4 = 7 := by
    rw [greedyArrayEntry_two_eq_wythoffSwap, ← ha3, Beatty.wythoffSwap_natSeq_goldenRatio, hb3]
  have h6 : greedyArrayEntry 2 6 = 10 := by
    rw [greedyArrayEntry_two_eq_wythoffSwap, ← ha4, Beatty.wythoffSwap_natSeq_goldenRatio, hb4]
  have h7 : greedyArrayEntry 2 7 = 4 := by
    rw [greedyArrayEntry_two_eq_wythoffSwap, ← hb3, Beatty.wythoffSwap_natSeq_goldenRatio_sq, ha3]
  have h8 : greedyArrayEntry 2 8 = 13 := by
    rw [greedyArrayEntry_two_eq_wythoffSwap, ← ha5, Beatty.wythoffSwap_natSeq_goldenRatio, hb5]
  have h9 : greedyArrayEntry 2 9 = 15 := by
    rw [greedyArrayEntry_two_eq_wythoffSwap, ← ha6, Beatty.wythoffSwap_natSeq_goldenRatio, hb6]
  refine ⟨greedyArrayEntry_two_zero, ?_, ?_, ?_, h4, ?_, h6, h7, h8, h9⟩
  · simpa [greedyArrayEntry_two_eq_wythoffSwap] using hq1
  · simpa [greedyArrayEntry_two_eq_wythoffSwap] using hq2
  · simpa [greedyArrayEntry_two_eq_wythoffSwap] using hq3
  · simpa [greedyArrayEntry_two_eq_wythoffSwap] using hq5

/-- Concrete matrix entries of $Q^{[2, 10]}$ across rows `0`, `1`, and `2`, confirming non-vacuity
on the $(m + 1) \times n$ matrix carrier. -/
theorem greedyArrayMatrix_small_values :
    greedyArrayMatrix 2 10 0 5 = 0 ∧
      greedyArrayMatrix 2 10 1 5 = 5 ∧
      greedyArrayMatrix 2 10 2 0 = 0 ∧
      greedyArrayMatrix 2 10 2 1 = 2 ∧
      greedyArrayMatrix 2 10 2 9 = 15 := by
  obtain ⟨h0, h1, _, _, _, _, _, _, _, h9⟩ := greedyArrayEntry_two_small_values
  simp [h0, h1, h9]

end Examples

end Papers.arxiv_2607_00814
