module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sakshi Jain, Y. M. Borse, R. Barabde, "On
   main eigenvalues of zero-divisor graphs of reduced rings", arXiv:2604.26603,
   https://arxiv.org/abs/2604.26603v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.PseudoCographsPolar.ZeroDivisorGraph
public import Papers.arxiv_2604_26603.GeneralizedFibonacci
public import Papers.arxiv_2604_26603.QuotientWalkRank

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Main Eigenvalues of the Zero-Divisor Graph of $\mathbb{F}_m^n$

This module formalizes the equitable zero-coordinate partition and main-eigenvalue rank
computation for the zero-divisor graph $\Gamma(R_n)$ of $R_n = \mathbb{F}_m^n$ ($m \ge 2$,
$n \ge 2$).

## Main declarations

- `zeroCoordCount` and `zeroCoordPartition`: the equitable partition
  $\mathcal{D} = \{D_1, \dots, D_{n-1}\}$ of $\Gamma(R_n)$ by exact number of zero coordinates,
  fiber sizes $\binom{n}{i}(m-1)^{n-i}$, surjectivity, and total vertex count
  $m^n - (m-1)^n - 1$.
- `quotientP` and `quotientPReal`: the $(n-1) \times (n-1)$ Pascal-type quotient matrix
  $P[m, n]$ and proof of equitability (`isEquitablePartition_zeroCoordPartition`).
- `walkPolyCoeff` and `walkMatrix_quotientP_apply`: closed-form generalized Fibonacci expansion of
  the walk matrix $W(P[m, n])$.
- `det_walkMatrix_quotientP` and `det_walkMatrix_quotientP_ne_zero`: Vandermonde-diagonal-unit
  factorization $W(P) = V D U$ and determinant product formula.
- `ncard_mainEigenvalues_zeroDivisorGraph`: $\Gamma(R_n)$ has exactly $n - 1$ main eigenvalues.
- `mainEigenvalues_zeroDivisorGraph_eq_charpoly_roots`: the main eigenvalues of $\Gamma(R_n)$ are
  precisely the eigenvalues of $P[m, n]$, all of which are nonzero.

## Source correspondence

Corresponds to Section 4 (`\label{thm:P-rank}` and preceding/following items) of
`V2_Arxiv_Main_eigenvalues_of_ZDG_RR.tex` (`arXiv:2604.26603v2`):
- Definition at L349–358: `quotientP`, `quotientPReal`, `quotientP_two_four`,
  `quotientP_three_four`.
- `\label{lem: entry of WP}`: `walkPolyCoeff`, `walkMatrix_quotientPReal_apply`,
  `walkMatrix_quotientP_apply`.
- `\label{thm:P-rank}`: `ncard_mainEigenvalues_zeroDivisorGraph`.
- Corollary at L665–673: `det_walkMatrix_quotientP`.
- `\label{cor:main eigenvalues of ZDG are eigenvalue of P}`:
  `mainEigenvalues_zeroDivisorGraph_eq_charpoly_roots`.

## Formalization Notes

None.

All results are proved under standard Lean axioms.
-/

@[expose] public section

open scoped Polynomial Matrix

namespace Papers.arxiv_2604_26603

/-! ### 1. Zero-Coordinate Partition and Vertex Count of $\Gamma(\mathbb{F}_m^n)$ -/

section ZeroCoordBasic

variable {F : Type*} [Field F]

/-- An element `a : Fin n → F` is a nonzero zero-divisor of `Fin n → F` if and only if it has at
least one nonzero coordinate and at least one zero coordinate. -/
theorem mem_nonZeroZeroDivisors_pi_iff {n : ℕ} {a : Fin n → F} :
    a ∈ Ring.nonZeroZeroDivisors (Fin n → F) ↔
      (∃ p : Fin n, a p ≠ 0) ∧ (∃ q : Fin n, a q = 0) := by
  rw [Ring.mem_nonZeroZeroDivisors_iff]
  refine ⟨fun ⟨ha0, b, hb0, hab⟩ ↦ ?_, fun ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ↦ ?_⟩
  · refine ⟨Function.ne_iff.mp ha0, ?_⟩
    obtain ⟨q, hq⟩ := Function.ne_iff.mp hb0
    have hmul : a q * b q = 0 := congrFun hab q
    exact ⟨q, (mul_eq_zero.mp hmul).resolve_right hq⟩
  · refine ⟨Function.ne_iff.mpr ⟨p, hp⟩, Pi.single q (1 : F), ?_, ?_⟩
    · exact Function.ne_iff.mpr ⟨q, by simp⟩
    · ext r
      by_cases hr : r = q
      · subst hr; simp [hq]
      · simp [hr]

variable [DecidableEq F]

/-- Decidability of membership in `Ring.nonZeroZeroDivisors (Fin n → F)`. -/
scoped instance instDecidableMemNonZeroZeroDivisors (n : ℕ) :
    DecidablePred (· ∈ Ring.nonZeroZeroDivisors (Fin n → F)) :=
  fun _ ↦ decidable_of_iff _ mem_nonZeroZeroDivisors_pi_iff.symm

/-- The number of zero coordinates of a nonzero zero-divisor `a` in `Fin n → F`. -/
def zeroCoordCount {n : ℕ} (a : Ring.nonZeroZeroDivisors (Fin n → F)) : ℕ :=
  (Finset.univ.filter fun p : Fin n ↦ a.1 p = 0).card

/-- Definitional unfolding of `zeroCoordCount`. -/
theorem zeroCoordCount_def {n : ℕ} (a : Ring.nonZeroZeroDivisors (Fin n → F)) :
    zeroCoordCount a = (Finset.univ.filter fun p : Fin n ↦ a.1 p = 0).card := rfl

/-- Every nonzero zero-divisor in `Fin n → F` has at least one zero coordinate. -/
theorem zeroCoordCount_pos {n : ℕ} (a : Ring.nonZeroZeroDivisors (Fin n → F)) :
    1 ≤ zeroCoordCount a := by
  obtain ⟨_, q, hq⟩ := mem_nonZeroZeroDivisors_pi_iff.mp a.2
  exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩⟩

/-- Every nonzero zero-divisor in `Fin n → F` has at most `n - 1` zero coordinates. -/
theorem zeroCoordCount_le {n : ℕ} (a : Ring.nonZeroZeroDivisors (Fin n → F)) :
    zeroCoordCount a ≤ n - 1 := by
  obtain ⟨⟨p, hp⟩, _⟩ := mem_nonZeroZeroDivisors_pi_iff.mp a.2
  have hlt : zeroCoordCount a < (Finset.univ : Finset (Fin n)).card :=
    Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦
      hp (Finset.mem_filter.mp (hsub (Finset.mem_univ p))).2⟩
  rw [Finset.card_univ, Fintype.card_fin] at hlt
  omega

/-- The equitable partition map $\pi : V(\Gamma(\mathbb{F}_m^n)) \to \mathrm{Fin}(n - 1)$ sending
a vertex with $i$ zero coordinates ($1 \le i \le n - 1$) to $i - 1$. -/
def zeroCoordPartition {n : ℕ} (a : Ring.nonZeroZeroDivisors (Fin n → F)) : Fin (n - 1) :=
  ⟨zeroCoordCount a - 1, by
    have h1 := zeroCoordCount_pos a
    have h2 := zeroCoordCount_le a
    omega⟩

@[simp, grind =]
theorem zeroCoordPartition_val {n : ℕ} (a : Ring.nonZeroZeroDivisors (Fin n → F)) :
    (zeroCoordPartition a).1 = zeroCoordCount a - 1 := rfl

theorem zeroCoordCount_eq_iff_zeroCoordPartition_eq {n : ℕ}
    (a : Ring.nonZeroZeroDivisors (Fin n → F)) (i : Fin (n - 1)) :
    zeroCoordCount a = i.1 + 1 ↔ zeroCoordPartition a = i := by
  have hpos := zeroCoordCount_pos a
  rw [Fin.ext_iff, zeroCoordPartition_val]
  omega

end ZeroCoordBasic

section ZeroCoordCard

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The number of vectors `a : Fin n → F` whose exact zero-coordinate set is `S : Finset (Fin n)`
equals `(Fintype.card F - 1) ^ (n - S.card)`. -/
theorem card_pi_zeroSet_eq (n : ℕ) (S : Finset (Fin n)) :
    (Finset.univ.filter fun a : Fin n → F ↦
        (Finset.univ.filter fun p : Fin n ↦ a p = 0) = S).card =
      (Fintype.card F - 1) ^ (n - S.card) := by
  let Dom := {p : Fin n // p ∉ S}
  let Cod := {c : F // c ≠ 0}
  let Fib := {a : Fin n → F // (Finset.univ.filter fun p : Fin n ↦ a p = 0) = S}
  let e : Fib ≃ (Dom → Cod) :=
    { toFun := fun a ⟨p, hp⟩ ↦ ⟨a.1 p, fun h0 ↦
        hp (a.2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ p, h0⟩)⟩
      invFun := fun g ↦ ⟨fun p ↦ if hp : p ∈ S then 0 else (g ⟨p, hp⟩).1, by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hp : p ∈ S
        · simp [hp]
        · simp [hp, (g ⟨p, hp⟩).2]⟩
      left_inv := fun a ↦ by
        ext p
        by_cases hp : p ∈ S
        · have hp' : p ∈ Finset.univ.filter fun q : Fin n ↦ a.1 q = 0 := by rw [a.2]; exact hp
          simp [hp, (Finset.mem_filter.mp hp').2]
        · simp [hp]
      right_inv := fun g ↦ by
        ext ⟨p, hp⟩
        simp [hp] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun]
  have hdom : Fintype.card Dom = n - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have hcod : Fintype.card Cod = Fintype.card F - 1 := by
    rw [Fintype.card_subtype_compl (fun c : F ↦ c = 0), Fintype.card_subtype_eq]
  rw [hdom, hcod]

/-- Each cell $D_{i+1}$ of the zero-coordinate partition of $\Gamma(\mathbb{F}_m^n)$ has size
$\binom{n}{i+1}(m-1)^{n-(i+1)}$. -/
theorem card_zeroCoordPartition_fiber (n : ℕ) (i : Fin (n - 1)) :
    (Finset.univ.filter fun a : Ring.nonZeroZeroDivisors (Fin n → F) ↦
        zeroCoordPartition a = i).card =
      n.choose (i.1 + 1) * (Fintype.card F - 1) ^ (n - (i.1 + 1)) := by
  let Fib := Finset.univ.filter fun a : Ring.nonZeroZeroDivisors (Fin n → F) ↦
    zeroCoordPartition a = i
  let All := ((Finset.univ : Finset (Fin n)).powersetCard (i.1 + 1)).biUnion
    fun S : Finset (Fin n) ↦
      Finset.univ.filter fun a : Fin n → F ↦ (Finset.univ.filter fun p : Fin n ↦ a p = 0) = S
  have hmemAll : ∀ a : Fin n → F, a ∈ All ↔
      (Finset.univ.filter fun p : Fin n ↦ a p = 0).card = i.1 + 1 := fun a ↦ by
    simp only [All, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_filter, Finset.mem_univ]
    exact ⟨fun ⟨S, hSc, hSa⟩ ↦ hSa ▸ hSc,
      fun hc ↦ ⟨Finset.univ.filter fun p ↦ a p = 0, hc, rfl⟩⟩
  have hAll_mem : ∀ a ∈ All, a ∈ Ring.nonZeroZeroDivisors (Fin n → F) := fun a ha ↦ by
    have hc := (hmemAll a).mp ha
    have hlt : i.1 + 1 < n := by have := i.isLt; omega
    rw [mem_nonZeroZeroDivisors_pi_iff]
    refine ⟨?_, ?_⟩
    · by_contra hno
      push Not at hno
      have huniv : Finset.univ.filter (fun p : Fin n ↦ a p = 0) = Finset.univ := by
        ext p; simp [hno p]
      rw [huniv, Finset.card_univ, Fintype.card_fin] at hc
      omega
    · obtain ⟨q, hq⟩ :=
        Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun p ↦ a p = 0).card)
      exact ⟨q, (Finset.mem_filter.mp hq).2⟩
  have hcard_eq : Fib.card = All.card := by
    refine Finset.card_bij (fun a _ ↦ a.1) (fun a ha ↦ ?_)
      (fun a₁ _ a₂ _ h ↦ Subtype.ext h) (fun a ha ↦ ?_)
    · rw [hmemAll]
      exact (zeroCoordCount_eq_iff_zeroCoordPartition_eq a i).mpr (Finset.mem_filter.mp ha).2
    · refine ⟨⟨a, hAll_mem a ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact (zeroCoordCount_eq_iff_zeroCoordPartition_eq ⟨a, hAll_mem a ha⟩ i).mp
        ((hmemAll a).mp ha)
  have hdisj :
      ((Finset.univ : Finset (Fin n)).powersetCard (i.1 + 1) :
          Set (Finset (Fin n))).PairwiseDisjoint
      fun S : Finset (Fin n) ↦
        Finset.univ.filter fun a : Fin n → F ↦
          (Finset.univ.filter fun p : Fin n ↦ a p = 0) = S := by
    intro S₁ _ S₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    exact hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
  rw [hcard_eq, Finset.card_biUnion hdisj]
  simp_rw [card_pi_zeroSet_eq]
  have hconst : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (i.1 + 1),
      (Fintype.card F - 1) ^ (n - S.card) = (Fintype.card F - 1) ^ (n - (i.1 + 1)) :=
    fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- For `1 ≤ n`, the zero-divisor graph $\Gamma(\mathbb{F}_m^n)$ has
$m^n - (m - 1)^n - 1$ vertices. -/
theorem card_nonZeroZeroDivisors_pi {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (Ring.nonZeroZeroDivisors (Fin n → F)) =
      Fintype.card F ^ n - (Fintype.card F - 1) ^ n - 1 := by
  have hm : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hpart : Fintype.card (Ring.nonZeroZeroDivisors (Fin n → F)) =
      ∑ i : Fin (n - 1), (Finset.univ.filter fun a : Ring.nonZeroZeroDivisors (Fin n → F) ↦
        zeroCoordPartition a = i).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise fun a _ ↦ Finset.mem_univ _
  rw [hpart]
  simp_rw [card_zeroCoordPartition_fiber]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ n.choose (k + 1) * (Fintype.card F - 1) ^ (n - (k + 1)))]
  have hbinom := add_pow (1 : ℕ) (Fintype.card F - 1) n
  have h1m : 1 + (Fintype.card F - 1) = Fintype.card F := by omega
  rw [h1m] at hbinom
  simp only [one_pow, one_mul, Nat.cast_id] at hbinom
  rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.sub_zero, mul_one] at hbinom
  have hn_eq : n = (n - 1) + 1 := by omega
  conv_rhs at hbinom =>
    lhs
    rw [hn_eq, Finset.sum_range_succ]
  rw [← hn_eq, Nat.choose_self, Nat.sub_self, pow_zero, mul_one] at hbinom
  have hcomm :
      ∑ i ∈ Finset.range (n - 1), n.choose (i + 1) * (Fintype.card F - 1) ^ (n - (i + 1)) =
        ∑ i ∈ Finset.range (n - 1), (Fintype.card F - 1) ^ (n - (i + 1)) * n.choose (i + 1) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hcomm]
  omega

end ZeroCoordCard

section ZeroCoordSurjective

/-- For `2 ≤ n`, the zero-coordinate partition map `zeroCoordPartition` is surjective onto
`Fin (n - 1)`. -/
theorem surjective_zeroCoordPartition {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (hn : 2 ≤ n) :
    Function.Surjective (zeroCoordPartition (F := F) (n := n)) := by
  intro i
  have hi : i.1 < n - 1 := i.isLt
  let a : Fin n → F := fun idx ↦ if idx.1 < i.1 + 1 then 0 else 1
  have ha_mem : a ∈ Ring.nonZeroZeroDivisors (Fin n → F) := by
    rw [mem_nonZeroZeroDivisors_pi_iff]
    refine ⟨⟨⟨n - 1, by omega⟩, ?_⟩, ⟨⟨0, by omega⟩, ?_⟩⟩
    · dsimp only [a]
      split_ifs
      · omega
      · exact one_ne_zero
    · dsimp only [a]
      split_ifs
      · rfl
      · omega
  have hzero : (Finset.univ.filter fun idx : Fin n ↦ a idx = 0) =
      Finset.univ.filter fun idx : Fin n ↦ idx.1 < i.1 + 1 := by
    ext idx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, a]
    split_ifs with h
    · simp [h]
    · simp [h]
  have hcard : zeroCoordCount ⟨a, ha_mem⟩ = i.1 + 1 := by
    rw [zeroCoordCount_def, hzero]
    have hbij : (Finset.univ.filter fun idx : Fin n ↦ idx.1 < i.1 + 1).card =
        (Finset.range (i.1 + 1)).card :=
      Finset.card_bij (fun idx _ ↦ idx.1)
        (fun idx hidx ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hidx).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
    rw [hbij, Finset.card_range]
  exact ⟨⟨a, ha_mem⟩, (zeroCoordCount_eq_iff_zeroCoordPartition_eq ⟨a, ha_mem⟩ i).mp hcard⟩

end ZeroCoordSurjective

/-! ### 2. The Pascal-Type Quotient Matrix $P[m, n]$ and Equitability -/

section QuotientP

/-- The $(n-1) \times (n-1)$ Pascal-type quotient matrix $P[\alpha, n]$ over $\mathbb{R}$ with
$(i, j)$-entry $\binom{i+1}{n-(j+1)}(\alpha - 1)^{n-(j+1)}$ for $(i+1)+(j+1) \ge n$ and $0$
otherwise (indexed by `i, j : Fin (n - 1)`). -/
def quotientPReal (α : ℝ) (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  Matrix.of fun i j : Fin (n - 1) ↦
    if n ≤ (i.1 + 1) + (j.1 + 1) then
      ((i.1 + 1).choose (n - (j.1 + 1)) : ℝ) * (α - 1) ^ (n - (j.1 + 1))
    else 0

/-- The $(n-1) \times (n-1)$ Pascal-type quotient matrix $P[m, n]$ of $\Gamma(\mathbb{F}_m^n)$. -/
def quotientP (m n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  Matrix.of fun i j : Fin (n - 1) ↦
    if n ≤ (i.1 + 1) + (j.1 + 1) then
      (((i.1 + 1).choose (n - (j.1 + 1)) * (m - 1) ^ (n - (j.1 + 1)) : ℕ) : ℝ)
    else 0

/-- Definitional unfolding of `quotientPReal`. -/
theorem quotientPReal_def (α : ℝ) (n : ℕ) :
    quotientPReal α n = Matrix.of fun i j : Fin (n - 1) ↦
      if n ≤ (i.1 + 1) + (j.1 + 1) then
        ((i.1 + 1).choose (n - (j.1 + 1)) : ℝ) * (α - 1) ^ (n - (j.1 + 1))
      else 0 := rfl

/-- Entrywise evaluation of `quotientPReal`. -/
theorem quotientPReal_apply (α : ℝ) (n : ℕ) (i j : Fin (n - 1)) :
    quotientPReal α n i j =
      if n ≤ (i.1 + 1) + (j.1 + 1) then
        ((i.1 + 1).choose (n - (j.1 + 1)) : ℝ) * (α - 1) ^ (n - (j.1 + 1))
      else 0 := rfl

/-- Definitional unfolding of `quotientP`. -/
theorem quotientP_def (m n : ℕ) :
    quotientP m n = Matrix.of fun i j : Fin (n - 1) ↦
      if n ≤ (i.1 + 1) + (j.1 + 1) then
        (((i.1 + 1).choose (n - (j.1 + 1)) * (m - 1) ^ (n - (j.1 + 1)) : ℕ) : ℝ)
      else 0 := rfl

/-- Entrywise evaluation of `quotientP`. -/
theorem quotientP_apply (m n : ℕ) (i j : Fin (n - 1)) :
    quotientP m n i j =
      if n ≤ (i.1 + 1) + (j.1 + 1) then
        (((i.1 + 1).choose (n - (j.1 + 1)) * (m - 1) ^ (n - (j.1 + 1)) : ℕ) : ℝ)
      else 0 := rfl

theorem quotientP_eq_quotientPReal {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    quotientP m n = quotientPReal (m : ℝ) n := by
  ext i j
  simp only [quotientP, quotientPReal, Matrix.of_apply]
  split_ifs with h
  · push_cast [Nat.cast_sub hm]
    rfl
  · rfl

@[simp]
theorem quotientPReal_apply_eq_choose (α : ℝ) (n : ℕ) (i j : Fin (n - 1)) :
    quotientPReal α n i j =
      ((i.1 + 1).choose (n - (j.1 + 1)) : ℝ) * (α - 1) ^ (n - (j.1 + 1)) := by
  simp only [quotientPReal, Matrix.of_apply]
  split_ifs with h
  · rfl
  · have hlt : i.1 + 1 < n - (j.1 + 1) := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]

/-- Concrete matrix verification for $P[2, 4]$. -/
theorem quotientP_two_four :
    quotientP 2 4 = Matrix.of fun i j : Fin 3 ↦
      match i.1, j.1 with
      | 0, 2 => 1
      | 1, 1 => 1
      | 1, 2 => 2
      | 2, 0 => 1
      | 2, 1 => 3
      | 2, 2 => 3
      | _, _ => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quotientP]

/-- Concrete matrix verification for $P[3, 4]$. -/
theorem quotientP_three_four :
    quotientP 3 4 = Matrix.of fun i j : Fin 3 ↦
      match i.1, j.1 with
      | 0, 2 => 2
      | 1, 1 => 4
      | 1, 2 => 4
      | 2, 0 => 8
      | 2, 1 => 12
      | 2, 2 => 6
      | _, _ => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quotientP] <;> norm_num

/-- **Equitability of $\mathcal{D}$**: the zero-coordinate partition `zeroCoordPartition` is an
equitable partition of $\Gamma(\mathbb{F}_m^n)$ with quotient matrix $P[m, n]$. -/
theorem isEquitablePartition_zeroCoordPartition {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (n : ℕ) :
    Matrix.IsEquitablePartition (zeroCoordPartition (F := F) (n := n))
      (quotientP (Fintype.card F) n)
      ((SimpleGraph.zeroDivisorGraph (Fin n → F)).adjMatrix ℝ) := by
  intro a j
  simp only [SimpleGraph.adjMatrix_apply]
  rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    quotientP_apply]
  let Z : Finset (Fin n) := Finset.univ.filter fun p : Fin n ↦ a.1 p = 0
  have hZ_card : Z.card = (zeroCoordPartition a).1 + 1 := by
    have hpos := zeroCoordCount_pos a
    change zeroCoordCount a = zeroCoordCount a - 1 + 1
    omega
  have hZc_card : Zᶜ.card = n - ((zeroCoordPartition a).1 + 1) := by
    rw [Finset.card_compl, Fintype.card_fin, hZ_card]
  have hadj_iff : ∀ b : Ring.nonZeroZeroDivisors (Fin n → F),
      (SimpleGraph.zeroDivisorGraph (Fin n → F)).Adj a b ↔
        Zᶜ ⊆ Finset.univ.filter fun p : Fin n ↦ b.1 p = 0 := fun b ↦ by
    rw [SimpleGraph.zeroDivisorGraph_adj_iff_val_ne]
    refine ⟨fun ⟨_, hmul⟩ p hp ↦ ?_, fun hsub ↦ ⟨fun heq ↦ ?_, ?_⟩⟩
    · have hp0 : a.1 p ≠ 0 := by simpa [Z] using hp
      have hmul_p : a.1 p * b.1 p = 0 := congrFun hmul p
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, (mul_eq_zero.mp hmul_p).resolve_left hp0⟩
    · have hsub_univ : (Finset.univ : Finset (Fin n)) ⊆
          Finset.univ.filter fun p : Fin n ↦ b.1 p = 0 := fun p _ ↦ by
        by_cases hpZ : p ∈ Z
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ p,
            heq ▸ (Finset.mem_filter.mp hpZ).2⟩
        · exact hsub (Finset.mem_compl.mpr hpZ)
      have hcard_b := zeroCoordCount_le b
      have hcard_u : (Finset.univ : Finset (Fin n)).card ≤ zeroCoordCount b :=
        Finset.card_le_card hsub_univ
      rw [Finset.card_univ, Fintype.card_fin] at hcard_u
      have hpos_b := zeroCoordCount_pos b
      omega
    · ext p
      by_cases hpZ : p ∈ Z
      · simp [(Finset.mem_filter.mp hpZ).2]
      · have hbp : b.1 p = 0 := (Finset.mem_filter.mp (hsub (Finset.mem_compl.mpr hpZ))).2
        simp [hbp]
  split_ifs with hsum
  · let Fam := (Z.powersetCard ((j.1 + 1) - (n - ((zeroCoordPartition a).1 + 1)))).image
      fun T : Finset (Fin n) ↦ Zᶜ ∪ T
    let Target := Fam.biUnion fun S : Finset (Fin n) ↦
      Finset.univ.filter fun b : Fin n → F ↦ (Finset.univ.filter fun p : Fin n ↦ b p = 0) = S
    have hmemTarget : ∀ b : Fin n → F, b ∈ Target ↔
        Zᶜ ⊆ (Finset.univ.filter fun p : Fin n ↦ b p = 0) ∧
          (Finset.univ.filter fun p : Fin n ↦ b p = 0).card = j.1 + 1 := fun b ↦ by
      simp only [Target, Fam, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powersetCard,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨S, ⟨T, ⟨hTZ, hTc⟩, rfl⟩, hSb⟩
        rw [hSb]
        refine ⟨Finset.subset_union_left, ?_⟩
        have hdisj : Disjoint Zᶜ T := Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
          (Finset.mem_compl.mp hp₁) (hTZ hp₂)
        rw [Finset.card_union_of_disjoint hdisj, hZc_card, hTc]
        have ha_lt := (zeroCoordPartition a).isLt
        omega
      · rintro ⟨hsub, hcard⟩
        let S := Finset.univ.filter fun p : Fin n ↦ b p = 0
        refine ⟨S, ⟨S ∩ Z, ⟨Finset.inter_subset_right, ?_⟩, ?_⟩, rfl⟩
        · have hunion : Zᶜ ∪ (S ∩ Z) = S := by
            ext p
            simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_inter]
            by_cases hpZ : p ∈ Z
            · simp [hpZ]
            · simpa [hpZ, S] using hsub (Finset.mem_compl.mpr hpZ)
          have hdisj : Disjoint Zᶜ (S ∩ Z) := Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
            (Finset.mem_compl.mp hp₁) (Finset.mem_inter.mp hp₂).2
          have hc := congrArg Finset.card hunion
          rw [Finset.card_union_of_disjoint hdisj, hZc_card] at hc
          change S.card = j.1 + 1 at hcard
          rw [hcard] at hc
          have ha_lt := (zeroCoordPartition a).isLt
          omega
        · ext p
          simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_inter]
          by_cases hpZ : p ∈ Z
          · simp [hpZ]
          · simpa [hpZ, S] using hsub (Finset.mem_compl.mpr hpZ)
    have hcard_filt :
        (Finset.univ.filter fun b : Ring.nonZeroZeroDivisors (Fin n → F) ↦
            zeroCoordPartition b = j ∧
              (SimpleGraph.zeroDivisorGraph (Fin n → F)).Adj a b).card =
          Target.card := by
      refine Finset.card_bij (fun b _ ↦ b.1) (fun b hb ↦ ?_)
        (fun b₁ _ b₂ _ h ↦ Subtype.ext h) (fun b hb ↦ ?_)
      · obtain ⟨hj, hadj⟩ := (Finset.mem_filter.mp hb).2
        rw [hmemTarget]
        exact ⟨(hadj_iff b).mp hadj,
          (zeroCoordCount_eq_iff_zeroCoordPartition_eq b j).mpr hj⟩
      · obtain ⟨hsub, hcard⟩ := (hmemTarget b).mp hb
        have hmem : b ∈ Ring.nonZeroZeroDivisors (Fin n → F) := by
          rw [mem_nonZeroZeroDivisors_pi_iff]
          have hlt : j.1 + 1 < n := by have := j.isLt; omega
          refine ⟨?_, ?_⟩
          · by_contra hno
            push Not at hno
            have huniv : Finset.univ.filter (fun p : Fin n ↦ b p = 0) = Finset.univ := by
              ext p; simp [hno p]
            rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
            omega
          · obtain ⟨q, hq⟩ :=
              Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun p ↦ b p = 0).card)
            exact ⟨q, (Finset.mem_filter.mp hq).2⟩
        refine ⟨⟨b, hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
        · exact (zeroCoordCount_eq_iff_zeroCoordPartition_eq ⟨b, hmem⟩ j).mp hcard
        · exact (hadj_iff ⟨b, hmem⟩).mpr hsub
    have hdisjT : (Fam : Set (Finset (Fin n))).PairwiseDisjoint fun S : Finset (Fin n) ↦
        Finset.univ.filter fun b : Fin n → F ↦
          (Finset.univ.filter fun p : Fin n ↦ b p = 0) = S := by
      intro S₁ _ S₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro b hb₁ hb₂
      exact hne ((Finset.mem_filter.mp hb₁).2.symm.trans (Finset.mem_filter.mp hb₂).2)
    have hTarget_card : Target.card =
        ((zeroCoordPartition a).1 + 1).choose (n - (j.1 + 1)) *
          (Fintype.card F - 1) ^ (n - (j.1 + 1)) := by
      rw [Finset.card_biUnion hdisjT]
      simp_rw [card_pi_zeroSet_eq]
      have hconst : ∀ S ∈ Fam, (Fintype.card F - 1) ^ (n - S.card) =
          (Fintype.card F - 1) ^ (n - (j.1 + 1)) := fun S hS ↦ by
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
        obtain ⟨hTZ, hTc⟩ := Finset.mem_powersetCard.mp hT
        have hdisjT' : Disjoint Zᶜ T := Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
          (Finset.mem_compl.mp hp₁) (hTZ hp₂)
        have hScard : (Zᶜ ∪ T).card = j.1 + 1 := by
          rw [Finset.card_union_of_disjoint hdisjT', hZc_card, hTc]
          have ha_lt := (zeroCoordPartition a).isLt
          omega
        rw [hScard]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
      have hFam_card : Fam.card =
          (Z.powersetCard ((j.1 + 1) - (n - ((zeroCoordPartition a).1 + 1)))).card := by
        refine Finset.card_image_of_injOn fun T₁ hT₁ T₂ hT₂ heq ↦ ?_
        have h1 := (Finset.mem_powersetCard.mp hT₁).1
        have h2 := (Finset.mem_powersetCard.mp hT₂).1
        ext p
        by_cases hpZ : p ∈ Z
        · have hp_iff : p ∈ Zᶜ ∪ T₁ ↔ p ∈ T₁ := by simp [hpZ]
          have hp_iff2 : p ∈ Zᶜ ∪ T₂ ↔ p ∈ T₂ := by simp [hpZ]
          rw [← hp_iff, ← hp_iff2, heq]
        · exact ⟨fun hp ↦ absurd (h1 hp) hpZ, fun hp ↦ absurd (h2 hp) hpZ⟩
      rw [hFam_card, Finset.card_powersetCard, hZ_card]
      have hle : n - (j.1 + 1) ≤ (zeroCoordPartition a).1 + 1 := by omega
      have hsub : ((zeroCoordPartition a).1 + 1) - (n - (j.1 + 1)) =
          (j.1 + 1) - (n - ((zeroCoordPartition a).1 + 1)) := by omega
      rw [← hsub, Nat.choose_symm hle]
    rw [hcard_filt, hTarget_card]
  · have hempty : (Finset.univ.filter fun b : Ring.nonZeroZeroDivisors (Fin n → F) ↦
        zeroCoordPartition b = j ∧ (SimpleGraph.zeroDivisorGraph (Fin n → F)).Adj a b) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro b _ ⟨hj, hadj⟩
      have hsub : Zᶜ ⊆ Finset.univ.filter fun p : Fin n ↦ b.1 p = 0 := (hadj_iff b).mp hadj
      have hle_card : Zᶜ.card ≤ (Finset.univ.filter fun p : Fin n ↦ b.1 p = 0).card :=
        Finset.card_le_card hsub
      have hcb : (Finset.univ.filter fun p : Fin n ↦ b.1 p = 0).card = j.1 + 1 :=
        (zeroCoordCount_eq_iff_zeroCoordPartition_eq b j).mpr hj
      rw [hZc_card, hcb] at hle_card
      have ha_lt := (zeroCoordPartition a).isLt
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero]

end QuotientP

/-! ### 3. Entry Formula for $W(P)$ and Factorization $W(P) = V D U$ -/

section WalkMatrixP

/-- The recursive coefficients $h_j$ in the walk-matrix expansion of $P[\alpha, n]$, defined by
$h_0 = 1$ and $h_{j+1} = F_{\alpha, j+2}^n - \sum_{r=0}^j h_r F_{\alpha, j+1-r}^n$. -/
def walkPolyCoeff (α : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 =>
      genFib α (j + 2) ^ n -
        ∑ r : Fin (j + 1), walkPolyCoeff α n r.1 * genFib α (j + 1 - r.1) ^ n

@[simp]
theorem walkPolyCoeff_zero (α : ℝ) (n : ℕ) : walkPolyCoeff α n 0 = 1 := by
  simp [walkPolyCoeff]

theorem walkPolyCoeff_succ (α : ℝ) (n j : ℕ) :
    walkPolyCoeff α n (j + 1) =
      genFib α (j + 2) ^ n -
        ∑ r ∈ Finset.range (j + 1), walkPolyCoeff α n r * genFib α (j + 1 - r) ^ n := by
  rw [walkPolyCoeff, Fin.sum_univ_eq_sum_range
    (fun r ↦ walkPolyCoeff α n r * genFib α (j + 1 - r) ^ n)]

private lemma sum_quotientPReal_mul (α : ℝ) (n : ℕ) (i : Fin (n - 1)) (v : Fin (n - 1) → ℝ) :
    ∑ j : Fin (n - 1), quotientPReal α n i j * v j =
      ∑ r ∈ Finset.range (i.1 + 1),
        ((i.1 + 1).choose (r + 1) : ℝ) * (α - 1) ^ (r + 1) *
          v ⟨n - 1 - (r + 1),
            Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) i.isLt) (Nat.succ_pos r)⟩ := by
  let f : Finset.range (i.1 + 1) → Fin (n - 1) := fun r ↦
    ⟨n - 1 - (r.1 + 1), Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) i.isLt) (Nat.succ_pos r.1)⟩
  have hf_inj : Function.Injective f := fun r₁ r₂ h ↦ by
    have hv := congrArg Fin.val h
    simp only [f] at hv
    have hi := i.isLt
    have hr1 : r₁.1 < i.1 + 1 := Finset.mem_range.mp r₁.2
    have hr2 : r₂.1 < i.1 + 1 := Finset.mem_range.mp r₂.2
    exact Subtype.ext (by omega)
  have hzero : ∀ j : Fin (n - 1), j ∉ Set.range f → quotientPReal α n i j * v j = 0 := by
    intro j hj
    rw [quotientPReal_apply_eq_choose]
    have hi := i.isLt
    have hjlt := j.isLt
    by_cases hle : n - (j.1 + 1) ≤ i.1 + 1
    · exfalso
      apply hj
      have hpos : 1 ≤ n - (j.1 + 1) := by omega
      refine ⟨⟨n - (j.1 + 1) - 1, Finset.mem_range.mpr (by omega)⟩, ?_⟩
      ext
      simp only [f]
      omega
    · rw [Nat.choose_eq_zero_of_lt (by omega : i.1 + 1 < n - (j.1 + 1))]
      simp
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) (fun j _ hj ↦
    hzero j (by simpa using hj)), Finset.sum_image (fun r₁ _ r₂ _ h ↦ hf_inj h),
    ← Finset.sum_coe_sort (Finset.range (i.1 + 1))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hi := i.isLt
  have hr : r.1 < i.1 + 1 := Finset.mem_range.mp r.2
  have hsub : n - ((f r).1 + 1) = r.1 + 1 := by
    simp only [f]
    omega
  rw [quotientPReal_apply_eq_choose, hsub]

private lemma quotientPReal_mulVec_genFibRatio_pow {α : ℝ} (hα : 1 < α) (n : ℕ)
    (i : Fin (n - 1)) (l : ℕ) :
    genFib α l ^ n *
        ∑ j : Fin (n - 1), quotientPReal α n i j * genFibRatio α l ^ (j.1 + 1) =
      genFib α (l + 1) ^ n * (genFibRatio α (l + 1) ^ (i.1 + 1) - 1) := by
  have hl0 : genFib α l ≠ 0 := genFib_ne_zero hα l
  have hl1 : genFib α (l + 1) ≠ 0 := genFib_ne_zero hα (l + 1)
  have hγ0 : genFibRatio α l ≠ 0 := genFibRatio_ne_zero hα l
  have hi := i.isLt
  rw [sum_quotientPReal_mul]
  have hterm : ∀ r ∈ Finset.range (i.1 + 1),
      ((i.1 + 1).choose (r + 1) : ℝ) * (α - 1) ^ (r + 1) *
        genFibRatio α l ^
          (⟨n - 1 - (r + 1),
            Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) i.isLt) (Nat.succ_pos r)⟩ :
              Fin (n - 1)).1.succ =
      genFibRatio α l ^ n *
        (((i.1 + 1).choose (r + 1) : ℝ) * ((α - 1) / genFibRatio α l) ^ (r + 1)) := by
    intro r hr
    have hr' : r < i.1 + 1 := Finset.mem_range.mp hr
    have hle : r + 1 ≤ n := by omega
    have hexp :
        (⟨n - 1 - (r + 1),
          Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) i.isLt) (Nat.succ_pos r)⟩ :
            Fin (n - 1)).1.succ = n - (r + 1) := by
      dsimp only
      omega
    rw [hexp, div_pow]
    calc
      ((i.1 + 1).choose (r + 1) : ℝ) * (α - 1) ^ (r + 1) * genFibRatio α l ^ (n - (r + 1))
        = (genFibRatio α l ^ (n - (r + 1)) * genFibRatio α l ^ (r + 1)) *
            (((i.1 + 1).choose (r + 1) : ℝ) *
              ((α - 1) ^ (r + 1) / genFibRatio α l ^ (r + 1))) := by
          field_simp [hγ0]
      _ = genFibRatio α l ^ n *
            (((i.1 + 1).choose (r + 1) : ℝ) *
              ((α - 1) ^ (r + 1) / genFibRatio α l ^ (r + 1))) := by
          rw [← pow_add, Nat.sub_add_cancel hle]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hbinom := add_pow ((α - 1) / genFibRatio α l) (1 : ℝ) (i.1 + 1)
  rw [add_comm ((α - 1) / genFibRatio α l) (1 : ℝ), Finset.sum_range_succ'] at hbinom
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one] at hbinom
  have hsum : ∑ r ∈ Finset.range (i.1 + 1),
      ((i.1 + 1).choose (r + 1) : ℝ) * ((α - 1) / genFibRatio α l) ^ (r + 1) =
      (1 + (α - 1) / genFibRatio α l) ^ (i.1 + 1) - 1 := by
    have hcomm :
        ∑ r ∈ Finset.range (i.1 + 1),
            ((i.1 + 1).choose (r + 1) : ℝ) * ((α - 1) / genFibRatio α l) ^ (r + 1) =
          ∑ r ∈ Finset.range (i.1 + 1),
            ((α - 1) / genFibRatio α l) ^ (r + 1) * ((i.1 + 1).choose (r + 1) : ℝ) :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hcomm]
    linarith
  rw [hsum, one_add_sub_one_div_genFibRatio hl1, ← mul_assoc, ← mul_pow,
    genFib_mul_genFibRatio hl0]

private lemma quotientPReal_pow_mulVec_one {α : ℝ} (hα : 1 < α) (n kv : ℕ) (i : Fin (n - 1)) :
    ((quotientPReal α n ^ kv) *ᵥ (fun _ : Fin (n - 1) ↦ (1 : ℝ))) i =
      genFib α kv ^ n * genFibRatio α kv ^ (i.1 + 1) -
        ∑ j ∈ Finset.range kv,
          walkPolyCoeff α n j * genFib α (kv - 1 - j) ^ n *
            genFibRatio α (kv - 1 - j) ^ (i.1 + 1) := by
  induction kv generalizing i with
  | zero => simp
  | succ kv ih =>
    have hpow : (quotientPReal α n ^ (kv + 1)) *ᵥ (fun _ : Fin (n - 1) ↦ (1 : ℝ)) =
        (quotientPReal α n) *ᵥ ((quotientPReal α n ^ kv) *ᵥ fun _ : Fin (n - 1) ↦ (1 : ℝ)) := by
      rw [pow_succ', ← Matrix.mulVec_mulVec]
    rw [hpow, Matrix.mulVec, dotProduct]
    have hcongr :
        ∑ s : Fin (n - 1),
            quotientPReal α n i s *
              ((quotientPReal α n ^ kv) *ᵥ (fun _ : Fin (n - 1) ↦ (1 : ℝ))) s =
          ∑ s : Fin (n - 1),
            (quotientPReal α n i s * (genFib α kv ^ n * genFibRatio α kv ^ (s.1 + 1)) -
              ∑ j ∈ Finset.range kv,
                quotientPReal α n i s *
                  (walkPolyCoeff α n j * genFib α (kv - 1 - j) ^ n *
                    genFibRatio α (kv - 1 - j) ^ (s.1 + 1))) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [ih s, mul_sub, Finset.mul_sum]
    rw [hcongr, Finset.sum_sub_distrib]
    have hmain := quotientPReal_mulVec_genFibRatio_pow hα n i kv
    have hmain' :
        ∑ s : Fin (n - 1),
            quotientPReal α n i s * (genFib α kv ^ n * genFibRatio α kv ^ (s.1 + 1)) =
          genFib α (kv + 1) ^ n * (genFibRatio α (kv + 1) ^ (i.1 + 1) - 1) := by
      rw [← hmain, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hmain', Finset.sum_comm]
    have hsub_term : ∀ j ∈ Finset.range kv,
        ∑ s : Fin (n - 1),
            quotientPReal α n i s *
              (walkPolyCoeff α n j * genFib α (kv - 1 - j) ^ n *
                genFibRatio α (kv - 1 - j) ^ (s.1 + 1)) =
          walkPolyCoeff α n j * genFib α (kv - j) ^ n *
            (genFibRatio α (kv - j) ^ (i.1 + 1) - 1) := fun j hj ↦ by
      have hj' : j < kv := Finset.mem_range.mp hj
      have hidx : kv - 1 - j + 1 = kv - j := by omega
      have hmul := quotientPReal_mulVec_genFibRatio_pow hα n i (kv - 1 - j)
      rw [hidx] at hmul
      calc
        ∑ s : Fin (n - 1),
            quotientPReal α n i s *
              (walkPolyCoeff α n j * genFib α (kv - 1 - j) ^ n *
                genFibRatio α (kv - 1 - j) ^ (s.1 + 1))
          = walkPolyCoeff α n j *
              (genFib α (kv - 1 - j) ^ n *
                ∑ s : Fin (n - 1),
                  quotientPReal α n i s * genFibRatio α (kv - 1 - j) ^ (s.1 + 1)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ by ring
        _ = walkPolyCoeff α n j * genFib α (kv - j) ^ n *
              (genFibRatio α (kv - j) ^ (i.1 + 1) - 1) := by
            rw [hmul]
            ring
    rw [Finset.sum_congr rfl hsub_term]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hidx0 : kv + 1 - 1 - kv = 0 := by omega
    have hsum_eq :
        ∑ j ∈ Finset.range kv,
            walkPolyCoeff α n j * genFib α (kv + 1 - 1 - j) ^ n *
              genFibRatio α (kv + 1 - 1 - j) ^ (i.1 + 1) =
          ∑ j ∈ Finset.range kv,
            walkPolyCoeff α n j * genFib α (kv - j) ^ n *
              genFibRatio α (kv - j) ^ (i.1 + 1) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have := Finset.mem_range.mp hj
        have hidx_j : kv + 1 - 1 - j = kv - j := by omega
        rw [hidx_j]
    have hwalk_kv : walkPolyCoeff α n kv =
        genFib α (kv + 1) ^ n -
          ∑ j ∈ Finset.range kv, walkPolyCoeff α n j * genFib α (kv - j) ^ n := by
      cases kv with
      | zero => simp
      | succ m => exact walkPolyCoeff_succ α n m
    conv_rhs => rw [Finset.sum_range_succ, hidx0, hsum_eq]
    rw [hwalk_kv]
    simp only [genFib_zero, one_pow, mul_one, genFibRatio_zero]
    ring

/-- Walk matrix entry formula for $P[\alpha, n]$ ($\alpha > 1$):
$[W(P)]_{i, k+1} = F_{\alpha, k}^n \gamma_{\alpha, k}^{i+1} -
  \sum_{j=0}^{k-1} h_j F_{\alpha, k-1-j}^n \gamma_{\alpha, k-1-j}^{i+1}$. -/
theorem walkMatrix_quotientPReal_apply {α : ℝ} (hα : 1 < α) (n : ℕ)
    (i : Fin (n - 1)) (k : Fin (Fintype.card (Fin (n - 1)))) :
    walkMatrix (quotientPReal α n) i k =
      genFib α k.1 ^ n * genFibRatio α k.1 ^ (i.1 + 1) -
        ∑ j ∈ Finset.range k.1,
          walkPolyCoeff α n j * genFib α (k.1 - 1 - j) ^ n *
            genFibRatio α (k.1 - 1 - j) ^ (i.1 + 1) := by
  rw [walkMatrix_apply]
  exact quotientPReal_pow_mulVec_one hα n k.1 i

/-- Walk matrix entry formula specialized to $P[m, n]$ for $m \ge 2$. -/
theorem walkMatrix_quotientP_apply {m : ℕ} (hm : 2 ≤ m) (n : ℕ)
    (i : Fin (n - 1)) (k : Fin (Fintype.card (Fin (n - 1)))) :
    walkMatrix (quotientP m n) i k =
      genFib (m : ℝ) k.1 ^ n * genFibRatio (m : ℝ) k.1 ^ (i.1 + 1) -
        ∑ j ∈ Finset.range k.1,
          walkPolyCoeff (m : ℝ) n j * genFib (m : ℝ) (k.1 - 1 - j) ^ n *
            genFibRatio (m : ℝ) (k.1 - 1 - j) ^ (i.1 + 1) := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  rw [quotientP_eq_quotientPReal (by omega : 1 ≤ m)]
  exact walkMatrix_quotientPReal_apply hm1 n i k

private noncomputable def vandermondeP (α : ℝ) (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  (Matrix.vandermonde fun k : Fin (n - 1) ↦ genFibRatio α k.1)ᵀ

private noncomputable def diagP (α : ℝ) (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  Matrix.diagonal fun k : Fin (n - 1) ↦ genFib α k.1 ^ n * genFibRatio α k.1

private noncomputable def upperP (α : ℝ) (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  Matrix.of fun r k : Fin (n - 1) ↦
    if r = k then 1 else if r < k then -walkPolyCoeff α n (k.1 - 1 - r.1) else 0

private lemma walkMatrix_quotientPReal_eq_mul {α : ℝ} (hα : 1 < α) (n : ℕ) :
    (walkMatrix (quotientPReal α n)).submatrix id (finCongr (Fintype.card_fin (n - 1)).symm) =
      vandermondeP α n * diagP α n * upperP α n := by
  ext i k
  simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, vandermondeP, diagP, upperP,
    Matrix.transpose_apply, Matrix.vandermonde_apply, Matrix.diagonal_apply, Matrix.of_apply]
  rw [walkMatrix_quotientPReal_apply hα n i (finCongr (Fintype.card_fin (n - 1)).symm k)]
  simp only [finCongr_apply, Fin.val_cast]
  have hdiag :
      ∀ r : Fin (n - 1),
        (∑ x : Fin (n - 1),
            genFibRatio α x.1 ^ i.1 *
              if x = r then genFib α x.1 ^ n * genFibRatio α x.1 else 0) =
          genFib α r.1 ^ n * genFibRatio α r.1 ^ (i.1 + 1) := fun r ↦ by
    rw [Finset.sum_eq_single r]
    · simp [pow_succ]
      ring
    · intro x _ hxr
      simp [hxr]
    · intro hr
      exact absurd (Finset.mem_univ r) hr
  simp_rw [hdiag]
  have hsplit_term : ∀ r : Fin (n - 1),
      (genFib α r.1 ^ n * genFibRatio α r.1 ^ (i.1 + 1)) *
          (if r = k then (1 : ℝ) else if r < k then -walkPolyCoeff α n (k.1 - 1 - r.1) else 0) =
        (if r = k then genFib α k.1 ^ n * genFibRatio α k.1 ^ (i.1 + 1) else 0) +
          (if r < k then
            -(walkPolyCoeff α n (k.1 - 1 - r.1) * genFib α r.1 ^ n *
                genFibRatio α r.1 ^ (i.1 + 1))
          else 0) := fun r ↦ by
    by_cases hrk : r = k
    · subst hrk; simp
    · by_cases hlt : r < k
      · simp [hrk, hlt]; ring
      · simp [hrk, hlt]
  simp_rw [hsplit_term, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← Finset.sum_filter, Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_right_inj]
  symm
  have hk_lt := k.isLt
  refine Finset.sum_bij (fun r _ ↦ k.1 - 1 - r.1)
    (fun r hr ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hr).2; omega))
    (fun r₁ hr₁ r₂ hr₂ h ↦ by
      have h1 := (Finset.mem_filter.mp hr₁).2
      have h2 := (Finset.mem_filter.mp hr₂).2
      exact Fin.ext (by omega))
    (fun j hj ↦ by
      have hj' : j < k.1 := Finset.mem_range.mp hj
      refine ⟨⟨k.1 - 1 - j, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change k.1 - 1 - j < k.1; omega⟩, ?_⟩
      dsimp only
      omega)
    (fun r hr ↦ by
      have hrk : r < k := (Finset.mem_filter.mp hr).2
      have hidx : k.1 - 1 - (k.1 - 1 - r.1) = r.1 := by omega
      rw [hidx])

private lemma det_upperP (α : ℝ) (n : ℕ) : (upperP α n).det = 1 := by
  have htri : (upperP α n).IsUpperTriangular := by
    intro r k hrk
    change k < r at hrk
    simp [upperP, hrk.ne', not_lt.mpr hrk.le]
  rw [Matrix.det_of_isUpperTriangular htri]
  exact Finset.prod_eq_one fun r _ ↦ by simp [upperP]

/-- Determinant formula for the walk matrix $W(P[m, n])$ ($m \ge 2$):
$$\det(W(P[m, n])) =
  \prod_{0 \le r < l \le n-2} (\gamma_{m, l} - \gamma_{m, r})
  \prod_{k=0}^{n-2} F_{m, k}^n \gamma_{m, k}.$$ -/
theorem det_walkMatrix_quotientP {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    ((walkMatrix (quotientP m n)).submatrix id
        (finCongr (Fintype.card_fin (n - 1)).symm)).det =
      (∏ r : Fin (n - 1), ∏ l ∈ Finset.Ioi r,
          (genFibRatio (m : ℝ) l.1 - genFibRatio (m : ℝ) r.1)) *
        (∏ k : Fin (n - 1), genFib (m : ℝ) k.1 ^ n * genFibRatio (m : ℝ) k.1) := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  rw [quotientP_eq_quotientPReal (by omega : 1 ≤ m),
    walkMatrix_quotientPReal_eq_mul hm1 n, Matrix.det_mul, Matrix.det_mul,
    det_upperP, mul_one, vandermondeP, diagP, det_transpose_vandermonde, Matrix.det_diagonal]

/-- For $m \ge 2$, the walk matrix $W(P[m, n])$ has nonzero determinant. -/
theorem det_walkMatrix_quotientP_ne_zero {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    ((walkMatrix (quotientP m n)).submatrix id
        (finCongr (Fintype.card_fin (n - 1)).symm)).det ≠ 0 := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  rw [det_walkMatrix_quotientP hm n]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ ↦
    Finset.prod_ne_zero_iff.mpr fun l hl ↦ sub_ne_zero.mpr ?_)
    (Finset.prod_ne_zero_iff.mpr fun k _ ↦
      mul_ne_zero (pow_ne_zero n (genFib_natCast_ne_zero hm k.1))
        (genFibRatio_natCast_ne_zero hm k.1))
  exact (genFibRatio_injective hm1).ne (Fin.val_ne_of_ne (Fin.ne_of_gt (Finset.mem_Ioi.mp hl)))

/-- For $m \ge 2$, the quotient matrix $P[m, n]$ is invertible ($\det(P[m, n]) \neq 0$). -/
theorem det_quotientP_ne_zero {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    (quotientP m n).det ≠ 0 := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  rw [quotientP_eq_quotientPReal (by omega : 1 ≤ m)]
  let M := (quotientPReal (m : ℝ) n).submatrix id (Fin.revPerm : Equiv.Perm (Fin (n - 1)))
  have htri : Mᵀ.IsUpperTriangular := by
    intro i j hij
    have hij' : j.1 < i.1 := hij
    have hi := i.isLt
    have hj := j.isLt
    dsimp only [M]
    rw [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Fin.revPerm_apply,
      quotientPReal_apply_eq_choose, Fin.val_rev]
    have hlt : j.1 + 1 < n - ((n - 1 - (i.1 + 1)) + 1) := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
  have hdetM : M.det ≠ 0 := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    have hi := i.isLt
    dsimp only [M]
    rw [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Fin.revPerm_apply,
      quotientPReal_apply_eq_choose, Fin.val_rev]
    have hsub : n - ((n - 1 - (i.1 + 1)) + 1) = i.1 + 1 := by omega
    rw [hsub, Nat.choose_self, Nat.cast_one, one_mul]
    exact pow_ne_zero _ (sub_ne_zero.mpr hm1.ne')
  have hperm := Matrix.det_permute' (Fin.revPerm : Equiv.Perm (Fin (n - 1)))
    (quotientPReal (m : ℝ) n)
  intro hdet0
  rw [hdet0, mul_zero] at hperm
  exact hdetM hperm

end WalkMatrixP

/-! ### 4. Main Eigenvalues of $\Gamma(\mathbb{F}_m^n)$ -/

section MainSpectrumZDG

/-- For any finite field $\mathbb{F}_m$ ($m \ge 2$) and integer $n \ge 2$, the zero-divisor graph
$\Gamma(\mathbb{F}_m^n)$ has exactly $n - 1$ main eigenvalues. -/
theorem ncard_mainEigenvalues_zeroDivisorGraph {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.zeroDivisorGraph (Fin n → F)).mainEigenvalues.ncard = n - 1 := by
  have hm : 2 ≤ Fintype.card F := Fintype.one_lt_card
  exact (mainEigenvalues_eq_charpoly_roots_of_det_walkMatrix_ne_zero
    (surjective_zeroCoordPartition (F := F) hn)
    (isEquitablePartition_zeroCoordPartition (F := F) n)
    (det_walkMatrix_quotientP_ne_zero hm n)
    (det_quotientP_ne_zero hm n)).1

/-- The main eigenvalues of $\Gamma(\mathbb{F}_m^n)$ ($n \ge 2$) are precisely the eigenvalues
(characteristic roots) of $P[m, n]$, all of which are nonzero. -/
theorem mainEigenvalues_zeroDivisorGraph_eq_charpoly_roots {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.zeroDivisorGraph (Fin n → F)).mainEigenvalues =
        {μ : ℝ | (quotientP (Fintype.card F) n).charpoly.IsRoot μ} ∧
      ∀ μ ∈ (SimpleGraph.zeroDivisorGraph (Fin n → F)).mainEigenvalues, μ ≠ 0 := by
  have hm : 2 ≤ Fintype.card F := Fintype.one_lt_card
  exact (mainEigenvalues_eq_charpoly_roots_of_det_walkMatrix_ne_zero
    (surjective_zeroCoordPartition (F := F) hn)
    (isEquitablePartition_zeroCoordPartition (F := F) n)
    (det_walkMatrix_quotientP_ne_zero hm n)
    (det_quotientP_ne_zero hm n)).2

end MainSpectrumZDG

end Papers.arxiv_2604_26603
