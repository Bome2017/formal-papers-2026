module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shoichi Kamada, "Identities that represent
   powers of positive integers using multinomial coefficients", arXiv:2603.17332,
   https://arxiv.org/abs/2603.17332. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Multinomial.PermutationOrbit
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2603_17332.ColumnRowIdentities
public import Papers.arxiv_2603_17332.MatrixSpace
public import Papers.arxiv_2603_17332.ProductGroupIdentities

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.Interval

/-!
# Concrete Examples and Weighted Quotient Sums

This module formalizes the three explicit families of matrix sets $V \subseteq K^n$ from Section 5
of Shoichi Kamada (`arXiv:2603.17332`), together with the weighted quotient-sum, prescribed-rank
counting, and normalized distribution identities discussed in Section 6, inside
`namespace Papers.arxiv_2603_17332` under standard Lean axioms.

1. **Example 1 (Binomial coefficients)**: $K = \mathrm{ZMod}\,2$ and $V \subseteq K^n$ consisting
   of binary vectors of Hamming weight $h$ with $|V| = \binom{n}{h}$. Because $V$ is a single
   $\mathcal{S}_n$-orbit and every element of $\mathrm{ZMod}\,2$ is self-inverse under addition,
   the column, row-column, and group-symmetric row-column identities (for
   $\mathrm{Multiplicative}(\mathrm{ZMod}\,2)$) hold for all $m, n, h$, while the weighted row
   identity holds unconditionally and the unweighted row identity holds for $m > 0$ if and only if
   $n < h$, $h = 0$, or $h = n$.
2. **Example 2 (Multinomial coefficients)**: finite alphabet $K$ (and $K = \mathrm{ZMod}\,q$ with
   $[NeZero\,q]$) and $V = \{x \in K^n \mid |\{i : x_i = a\}| = h_a\}$ for $\sum_a h_a = n$,
   giving $|V| = \binom{n}{\{h_a\}}$. Again the column, row-column, and weighted row identities hold
   unconditionally, the unweighted row identity holds for $m > 0$ iff $n = 0$ or some $h_a = n$, and
   over $\mathrm{Multiplicative}(\mathrm{ZMod}\,q)$ the group-symmetric row-column identity holds
   for $m > 0$ if and only if $h_a = h_{-a}$ for all $a \in \mathrm{ZMod}\,q$.
3. **Example 3 (Sums of integer squares)**: $K = \mathbb{Z}$ and
   $V = \{x \in \mathbb{Z}^n \mid \sum_{i=1}^n x_i^2 = h\}$ with cardinality $r_n(h)$. The column
   and weighted row identities hold unconditionally for all $m, n, h$, whereas for $h > 0$ with
   $r_n(h) > 0$, non-negativity of a signed representative prevents $f(\mathbf{r}) = f(-\mathbf{r})$
   so the group-symmetric identity fails for all $m > 0$ (all four hold at $h = 0$).
4. **Weighted quotient sums (Section 6)**: weighted matrix counts, column-invariant rank indicator
   counting over commutative semirings, normalized class probabilities $|[A]| / s^m$ over
   `Quotient r`, and real-valued expectation identities.

## Main declarations

- **Example 1**: `binomWeightSet`, `binomWeightSet_def`, `mem_binomWeightSet`,
  `finite_binomWeightSet`, `isSymmGroupInvariant_binomWeightSet`, `ncard_binomWeightSet`,
  `binomWeightSet_singleOrbit`, `pow_choose_eq_finsum_colSetoid`,
  `pow_choose_eq_finsum_rowEntrySetoid_weighted`, `pow_choose_eq_finsum_rowEntrySetoid_iff`,
  `pow_choose_eq_finsum_rowColSetoid`, `binomWeightMulSet`, `binomWeightMulSet_def`,
  `mem_binomWeightMulSet`, `finite_binomWeightMulSet`, `isSymmGroupInvariant_binomWeightMulSet`,
  `ncard_binomWeightMulSet`, `pow_choose_eq_finsum_rowSymColSetoid`.
- **Example 2**: `multinomialFiberSet`, `multinomialFiberSet_def`, `mem_multinomialFiberSet`,
  `finite_multinomialFiberSet`, `isSymmGroupInvariant_multinomialFiberSet`,
  `multinomialFiberSet_eq_coe_ofFn_eq`, `ncard_multinomialFiberSet`,
  `multinomialFiberSet_singleOrbit`, `pow_multinomial_eq_finsum_colSetoid`,
  `pow_multinomial_eq_finsum_rowEntrySetoid_weighted`,
  `pow_multinomial_eq_finsum_rowEntrySetoid_iff`, `pow_multinomial_eq_finsum_rowColSetoid`,
  `multinomialFiberMulSet`, `multinomialFiberMulSet_def`, `mem_multinomialFiberMulSet`,
  `finite_multinomialFiberMulSet`, `isSymmGroupInvariant_multinomialFiberMulSet`,
  `ncard_multinomialFiberMulSet`, `pow_multinomial_eq_finsum_rowSymColSetoid_iff`,
  `not_pow_multinomial_eq_finsum_rowSymColSetoid_zmod_three`.
- **Example 3**: `sumSqSet`, `sumSqSet_def`, `mem_sumSqSet`, `sumSqCount`, `sumSqCount_def`,
  `finite_sumSqSet`, `isSymmGroupInvariant_sumSqSet`, `pow_sumSqCount_eq_finsum_colSetoid`,
  `pow_sumSqCount_eq_finsum_rowEntrySetoid_weighted`, `sumSqCount_zero`, `sumSqCount_two_one`,
  `not_pow_sumSqCount_eq_finsum_rowEntrySetoid`, `not_pow_sumSqCount_eq_finsum_rowColSetoid`,
  `sumSqMulSet`, `sumSqMulSet_def`, `mem_sumSqMulSet`, `finite_sumSqMulSet`,
  `isSymmGroupInvariant_sumSqMulSet`, `ncard_sumSqMulSet`,
  `pow_sumSqCount_eq_finsum_rowSymColSetoid_zero`,
  `not_pow_sumSqCount_eq_finsum_rowSymColSetoid_of_pos`,
  `not_pow_sumSqCount_eq_finsum_rowSymColSetoid_two_one`.
- **Section 6 weighted sums**: `weighted_finsum_quotient_ncard`, `rank_eq_of_colEquiv`,
  `colRankIndicator`, `colRankIndicator_def`, `colRankIndicator_mk`,
  `ncard_rowMatrixSet_rank_eq`, `finsum_quotient_ncard_div_pow_eq_one`,
  `expectation_finsum_quotient_ncard`.

## Source correspondence

- Section 5, Example 1 (lines 727--733): `binomWeightSet`, `ncard_binomWeightSet`,
  `pow_choose_eq_finsum_colSetoid`, `pow_choose_eq_finsum_rowEntrySetoid_weighted`,
  `pow_choose_eq_finsum_rowEntrySetoid_iff`, `pow_choose_eq_finsum_rowColSetoid`,
  `binomWeightMulSet`, `pow_choose_eq_finsum_rowSymColSetoid`.
- Section 5, Example 2 (lines 735--742): `multinomialFiberSet`, `ncard_multinomialFiberSet`,
  `pow_multinomial_eq_finsum_colSetoid`, `pow_multinomial_eq_finsum_rowEntrySetoid_weighted`,
  `pow_multinomial_eq_finsum_rowEntrySetoid_iff`, `pow_multinomial_eq_finsum_rowColSetoid`,
  `multinomialFiberMulSet`, `pow_multinomial_eq_finsum_rowSymColSetoid_iff`,
  `not_pow_multinomial_eq_finsum_rowSymColSetoid_zmod_three`.
- Section 5, Example 3 (lines 744--750): `sumSqSet`, `sumSqCount`, `finite_sumSqSet`,
  `isSymmGroupInvariant_sumSqSet`, `pow_sumSqCount_eq_finsum_colSetoid`,
  `pow_sumSqCount_eq_finsum_rowEntrySetoid_weighted`, `sumSqCount_zero`, `sumSqCount_two_one`,
  `not_pow_sumSqCount_eq_finsum_rowEntrySetoid`, `not_pow_sumSqCount_eq_finsum_rowColSetoid`,
  `sumSqMulSet`, `pow_sumSqCount_eq_finsum_rowSymColSetoid_zero`,
  `not_pow_sumSqCount_eq_finsum_rowSymColSetoid_of_pos`,
  `not_pow_sumSqCount_eq_finsum_rowSymColSetoid_two_one`.
- Section 6, weighted sums, prescribed-rank counting, and normalized class weights (lines 751--760):
  `weighted_finsum_quotient_ncard`, `rank_eq_of_colEquiv`, `colRankIndicator`,
  `ncard_rowMatrixSet_rank_eq`, `finsum_quotient_ncard_div_pow_eq_one`,
  `expectation_finsum_quotient_ncard`.

## Formalization Notes

1. In Example 1 (lines 727--733), the unweighted row identity fails
   on $V$ whenever $m > 0$ and $0 < h < n$ (`pow_choose_eq_finsum_rowEntrySetoid_iff`), whereas the
   weighted row identity (`pow_choose_eq_finsum_rowEntrySetoid_weighted`) holds unconditionally.
2. In Example 2 (lines 735--742), for $m > 0$ on $K = \mathrm{Multiplicative}(\mathrm{ZMod}\,q)$,
   `\label{thm:row_sym_col_identity}` holds on $V$ if and only if the multiplicity specification is
   symmetric under negation modulo $q$, i.e., $h_a = h_{-a}$ for all $a \in \mathrm{ZMod}\,q$
   (`pow_multinomial_eq_finsum_rowSymColSetoid_iff`, with asymmetric counterexample at $q = 3$,
   $n = 1$, $m = 1$ in `not_pow_multinomial_eq_finsum_rowSymColSetoid_zmod_three`). Moreover, the
   unweighted row identity holds for $m > 0$ iff $n = 0$ or some $h_a = n$
   (`pow_multinomial_eq_finsum_rowEntrySetoid_iff`).
3. In Example 3 (lines 744--750), `sumSqSet n h` always satisfies the column and weighted row
   identities (`pow_sumSqCount_eq_finsum_colSetoid`,
   `pow_sumSqCount_eq_finsum_rowEntrySetoid_weighted`), while for $h > 0$ with $r_n(h) > 0$ the
   group-symmetric identity fails for every $m > 0$
   (`not_pow_sumSqCount_eq_finsum_rowSymColSetoid_of_pos`),
   and at $n = 2, h = 1$ both the unweighted row identity (`m = 1`) and the row-column product
   identity (`m = 2`) fail (`not_pow_sumSqCount_eq_finsum_rowEntrySetoid`,
   `not_pow_sumSqCount_eq_finsum_rowColSetoid`).
-/

public section

namespace Papers.arxiv_2603_17332

open PaperLib
open scoped Nat

private lemma card_filter_comp_perm {n : ℕ} {α : Type*} [DecidableEq α]
    (r : Fin n → α) (σ : Equiv.Perm (Fin n)) (a : α) :
    (Finset.univ.filter fun i ↦ (r ∘ σ) i = a).card =
      (Finset.univ.filter fun i ↦ r i = a).card := by
  refine Finset.card_bij (fun i _ ↦ σ i)
    (fun i hi ↦ by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] using hi)
    (fun _ _ _ _ h12 ↦ σ.injective h12)
    (fun j hj ↦ ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩)
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
    Equiv.apply_symm_apply] using hj

/-! ### Example 1: Binary Hamming-weight sets and binomial powers -/

section Example1

/-- Binary vectors in $(\mathrm{ZMod}\,2)^n$ with exactly $h$ entries equal to $1$. -/
def binomWeightSet (n h : ℕ) : Set (Fin n → ZMod 2) :=
  { x | (Finset.univ.filter fun i ↦ x i = 1).card = h }

theorem binomWeightSet_def (n h : ℕ) :
    binomWeightSet n h = { x : Fin n → ZMod 2 | (Finset.univ.filter fun i ↦ x i = 1).card = h } :=
  by unfold binomWeightSet; rfl

@[simp, grind =]
theorem mem_binomWeightSet {n h : ℕ} {x : Fin n → ZMod 2} :
    x ∈ binomWeightSet n h ↔ (Finset.univ.filter fun i ↦ x i = 1).card = h := by
  rw [binomWeightSet_def]; rfl

/-- The Hamming-weight set `binomWeightSet n h` is finite. -/
theorem finite_binomWeightSet (n h : ℕ) : (binomWeightSet n h).Finite :=
  Set.toFinite _

/-- The Hamming-weight set `binomWeightSet n h` is $\mathcal{S}_n$-invariant. -/
theorem isSymmGroupInvariant_binomWeightSet (n h : ℕ) :
    IsSymmGroupInvariant (binomWeightSet n h) := by
  rw [isSymmGroupInvariant_iff]
  intro r hr σ
  rw [mem_binomWeightSet] at hr ⊢
  rw [← hr, card_filter_comp_perm]

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

/-- Cardinality of `binomWeightSet n h` equals $\binom{n}{h}$. -/
theorem ncard_binomWeightSet (n h : ℕ) : (binomWeightSet n h).ncard = Nat.choose n h := by
  let f : (Fin n → ZMod 2) → Finset (Fin n) := fun x ↦ Finset.univ.filter fun i ↦ x i = 1
  let ψ : Finset (Fin n) → (Fin n → ZMod 2) := fun s i ↦ if i ∈ s then 1 else 0
  have hbij : Set.BijOn f (binomWeightSet n h) ((Finset.univ : Finset (Fin n)).powersetCard h) := by
    refine ⟨fun x hx ↦ ?_, fun x₁ _ x₂ _ h12 ↦ ?_, fun s hs ↦ ?_⟩
    · rw [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, mem_binomWeightSet.mp hx⟩
    · ext i
      have hiff : x₁ i = 1 ↔ x₂ i = 1 := by
        simpa [f] using Finset.ext_iff.mp h12 i
      rcases zmod_two_eq_zero_or_one (x₁ i) with h₁ | h₁ <;>
        rcases zmod_two_eq_zero_or_one (x₂ i) with h₂ | h₂
      · rw [h₁, h₂]
      · exact absurd (hiff.mpr h₂) (by rw [h₁]; decide)
      · exact absurd (hiff.mp h₁) (by rw [h₂]; decide)
      · rw [h₁, h₂]
    · rw [Finset.mem_coe, Finset.mem_powersetCard] at hs
      have hfψ : f (ψ s) = s := by
        ext i
        simp only [f, ψ, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with his
        · exact iff_of_true rfl his
        · exact iff_of_false (by decide) his
      exact ⟨ψ s, mem_binomWeightSet.mpr (congrArg Finset.card hfψ ▸ hs.2), hfψ⟩
  rw [hbij.ncard_eq, Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- All vectors in `binomWeightSet n h` share the same entry multiset (a single
$\mathcal{S}_n$-orbit). -/
theorem binomWeightSet_singleOrbit (n h : ℕ) :
    ∀ r₁ ∈ binomWeightSet n h, ∀ r₂ ∈ binomWeightSet n h,
      (List.ofFn r₁ : Multiset (ZMod 2)) = (List.ofFn r₂ : Multiset (ZMod 2)) := by
  intro r₁ hr₁ r₂ hr₂
  rw [mem_binomWeightSet] at hr₁ hr₂
  have hcount1 : ∀ r : Fin n → ZMod 2,
      (List.ofFn r : Multiset (ZMod 2)).count 1 = (Finset.univ.filter fun i ↦ r i = 1).card :=
    fun r ↦ by
      rw [← Fin.univ_val_map, Multiset.count_map]
      change (Finset.univ.filter fun i ↦ (1 : ZMod 2) = r i).card = _
      congr 1; ext i; simp [eq_comm]
  have hcount0 : ∀ r : Fin n → ZMod 2,
      (List.ofFn r : Multiset (ZMod 2)).count 0 =
        n - (Finset.univ.filter fun i ↦ r i = 1).card := fun r ↦ by
    have hsum : (List.ofFn r : Multiset (ZMod 2)).count 0 +
        (List.ofFn r : Multiset (ZMod 2)).count 1 = n := by
      have hsub : (List.ofFn r : Multiset (ZMod 2)).toFinset ⊆ ({0, 1} : Finset (ZMod 2)) := by
        intro a _
        rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> simp
      calc
        (List.ofFn r : Multiset (ZMod 2)).count 0 + (List.ofFn r : Multiset (ZMod 2)).count 1
          = ∑ a ∈ ({0, 1} : Finset (ZMod 2)), (List.ofFn r : Multiset (ZMod 2)).count a := by
              rw [Finset.sum_pair (by decide)]
        _ = ∑ a ∈ (List.ofFn r : Multiset (ZMod 2)).toFinset,
              (List.ofFn r : Multiset (ZMod 2)).count a :=
            (Finset.sum_subset hsub fun a _ ha ↦
              Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp ha)).symm
        _ = (List.ofFn r : Multiset (ZMod 2)).card := Multiset.toFinset_sum_count_eq _
        _ = n := by simp
    rw [hcount1 r] at hsum
    omega
  ext a
  rcases zmod_two_eq_zero_or_one a with rfl | rfl
  · rw [hcount0 r₁, hcount0 r₂, hr₁, hr₂]
  · rw [hcount1 r₁, hcount1 r₂, hr₁, hr₂]

/-- Column multinomial identity specialized to Example 1 (`binomWeightSet n h`), yielding
$\binom{n}{h}^m$. -/
theorem pow_choose_eq_finsum_colSetoid (m n h : ℕ) :
    Nat.choose n h ^ m =
      ∑ᶠ q : Quotient (colSetoid m (binomWeightSet n h)),
        colClassMultinomial m (binomWeightSet n h) q :=
  pow_eq_finsum_colSetoid (finite_binomWeightSet n h) (isSymmGroupInvariant_binomWeightSet n h)
    (ncard_binomWeightSet n h)

/-- Weighted row multinomial identity specialized to Example 1 (`binomWeightSet n h`), yielding
$\binom{n}{h}^m$. -/
theorem pow_choose_eq_finsum_rowEntrySetoid_weighted (m n h : ℕ) :
    Nat.choose n h ^ m =
      ∑ᶠ q : Quotient (rowEntrySetoid m (binomWeightSet n h)),
        rowClassWeightedMultinomial m (binomWeightSet n h) q :=
  pow_eq_finsum_rowEntrySetoid_weighted (finite_binomWeightSet n h)
    (isSymmGroupInvariant_binomWeightSet n h) (ncard_binomWeightSet n h)

/-- For $m > 0$, the unweighted row multinomial sum on `binomWeightSet n h` equals
$\binom{n}{h}^m$ if and only if $n < h$, $h = 0$, or $h = n$. -/
theorem pow_choose_eq_finsum_rowEntrySetoid_iff {m : ℕ} (hm : 0 < m) (n h : ℕ) :
    (Nat.choose n h ^ m =
      ∑ᶠ q : Quotient (rowEntrySetoid m (binomWeightSet n h)),
        rowClassMultinomial m (binomWeightSet n h) q) ↔
      n < h ∨ h = 0 ∨ h = n := by
  rw [← ncard_binomWeightSet n h,
    pow_eq_finsum_rowEntrySetoid_iff hm (finite_binomWeightSet n h)
      (isSymmGroupInvariant_binomWeightSet n h)]
  refine ⟨fun hconst ↦ ?_, fun hcase r hr j₁ j₂ ↦ ?_⟩
  · by_cases hlt : n < h
    · exact Or.inl hlt
    · right
      have hle : h ≤ n := Nat.le_of_not_lt hlt
      by_cases hz : h = 0
      · exact Or.inl hz
      · by_cases hn : h = n
        · exact Or.inr hn
        · exfalso
          have hpos : 0 < h := Nat.pos_of_ne_zero hz
          have hlt' : h < n := lt_of_le_of_ne hle hn
          let r₀ : Fin n → ZMod 2 := fun i ↦ if i.1 < h then 1 else 0
          have hr₀ : r₀ ∈ binomWeightSet n h := by
            rw [mem_binomWeightSet]
            have hf : (Finset.univ.filter fun i : Fin n ↦ r₀ i = 1) =
                Finset.univ.filter fun i : Fin n ↦ i.1 < h := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, r₀]
              split_ifs with hi
              · exact iff_of_true rfl hi
              · exact iff_of_false (by decide) hi
            rw [hf]
            have himg : (Finset.univ.filter fun i : Fin n ↦ i.1 < h).map
                  ⟨Fin.val, Fin.val_injective⟩ = Finset.range h := by
              ext k
              simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                Function.Embedding.coeFn_mk, Finset.mem_range]
              exact ⟨fun ⟨i, hi, hik⟩ ↦ hik ▸ hi, fun hk ↦ ⟨⟨k, hk.trans hlt'⟩, hk, rfl⟩⟩
            rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, himg, Finset.card_range]
          have h0n := hconst r₀ hr₀ ⟨0, hpos.trans hlt'⟩ ⟨h, hlt'⟩
          simp only [r₀, hpos, ↓reduceIte, lt_irrefl] at h0n
          exact (by decide : (1 : ZMod 2) ≠ 0) h0n
  · rcases hcase with hlt | rfl | rfl
    · have hlt' : (Finset.univ.filter fun i ↦ r i = 1).card ≤ n := by
        simpa using (Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ r i = 1))
      rw [mem_binomWeightSet] at hr
      omega
    · rw [mem_binomWeightSet, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hr
      have hr₁ : r j₁ = 0 := (zmod_two_eq_zero_or_one (r j₁)).resolve_right
        (by simpa using hr (Finset.mem_univ j₁))
      have hr₂ : r j₂ = 0 := (zmod_two_eq_zero_or_one (r j₂)).resolve_right
        (by simpa using hr (Finset.mem_univ j₂))
      rw [hr₁, hr₂]
    · rw [mem_binomWeightSet] at hr
      have heq : Finset.univ.filter (fun i ↦ r i = 1) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using hr)
      have hj₁_mem : j₁ ∈ Finset.univ.filter fun i ↦ r i = 1 := by
        rw [heq]; exact Finset.mem_univ j₁
      have hj₂_mem : j₂ ∈ Finset.univ.filter fun i ↦ r i = 1 := by
        rw [heq]; exact Finset.mem_univ j₂
      have hr₁ : r j₁ = 1 := (Finset.mem_filter.mp hj₁_mem).2
      have hr₂ : r j₂ = 1 := (Finset.mem_filter.mp hj₂_mem).2
      rw [hr₁, hr₂]

/-- Combined row-column product identity specialized to Example 1 (`binomWeightSet n h`),
yielding $\binom{n}{h}^m$ for all $m, n, h$. -/
theorem pow_choose_eq_finsum_rowColSetoid (m n h : ℕ) :
    Nat.choose n h ^ m =
      ∑ᶠ q : Quotient (rowColSetoid m (binomWeightSet n h)),
        rowColClassTerm m (binomWeightSet n h) q :=
  pow_eq_finsum_rowColSetoid_of_singleOrbit (finite_binomWeightSet n h)
    (isSymmGroupInvariant_binomWeightSet n h) (binomWeightSet_singleOrbit n h)
    (ncard_binomWeightSet n h)

/-- Multiplicative group version of `binomWeightSet n h` over
$\mathrm{Multiplicative}(\mathrm{ZMod}\,2)$, representing $K = \{0, 1\}$ as the additive group
modulo $2$. -/
def binomWeightMulSet (n h : ℕ) : Set (Fin n → Multiplicative (ZMod 2)) :=
  { x | (Finset.univ.filter fun i ↦ x i = Multiplicative.ofAdd 1).card = h }

theorem binomWeightMulSet_def (n h : ℕ) :
    binomWeightMulSet n h =
      { x : Fin n → Multiplicative (ZMod 2) |
        (Finset.univ.filter fun i ↦ x i = Multiplicative.ofAdd 1).card = h } := by
  unfold binomWeightMulSet; rfl

@[simp, grind =]
theorem mem_binomWeightMulSet {n h : ℕ} {x : Fin n → Multiplicative (ZMod 2)} :
    x ∈ binomWeightMulSet n h ↔
      (Finset.univ.filter fun i ↦ x i = Multiplicative.ofAdd 1).card = h := by
  rw [binomWeightMulSet_def]; rfl

private lemma binomWeightMulSet_eq_image (n h : ℕ) :
    binomWeightMulSet n h =
      (fun (x : Fin n → ZMod 2) (i : Fin n) ↦ Multiplicative.ofAdd (x i)) ''
        binomWeightSet n h := by
  ext x
  simp only [mem_binomWeightMulSet, Set.mem_image, mem_binomWeightSet]
  refine ⟨fun hx ↦ ⟨fun i ↦ (x i).toAdd, ?_, funext fun i ↦ rfl⟩, ?_⟩
  · convert hx using 2
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ by simpa using congrArg Multiplicative.ofAdd h,
      fun h ↦ by simpa using congrArg Multiplicative.toAdd h⟩
  · rintro ⟨y, hy, rfl⟩
    convert hy using 2
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ by simpa using congrArg Multiplicative.toAdd h,
      fun h ↦ by simpa using congrArg Multiplicative.ofAdd h⟩

/-- `binomWeightMulSet n h` is finite. -/
theorem finite_binomWeightMulSet (n h : ℕ) : (binomWeightMulSet n h).Finite := by
  rw [binomWeightMulSet_eq_image]
  exact (finite_binomWeightSet n h).image _

/-- `binomWeightMulSet n h` is $\mathcal{S}_n$-invariant. -/
theorem isSymmGroupInvariant_binomWeightMulSet (n h : ℕ) :
    IsSymmGroupInvariant (binomWeightMulSet n h) := by
  rw [isSymmGroupInvariant_iff]
  intro r hr σ
  rw [mem_binomWeightMulSet] at hr ⊢
  rw [← hr, card_filter_comp_perm]

/-- Cardinality of `binomWeightMulSet n h` equals $\binom{n}{h}$. -/
theorem ncard_binomWeightMulSet (n h : ℕ) : (binomWeightMulSet n h).ncard = Nat.choose n h := by
  have hinj : Function.Injective
      (fun (x : Fin n → ZMod 2) (i : Fin n) ↦ Multiplicative.ofAdd (x i)) :=
    fun _ _ hxy ↦ funext fun i ↦ Multiplicative.ofAdd.injective (congr_fun hxy i)
  rw [binomWeightMulSet_eq_image, Set.ncard_image_of_injective _ hinj, ncard_binomWeightSet]

/-- Group-symmetric row-column identity specialized to Example 1 over
$\mathrm{Multiplicative}(\mathrm{ZMod}\,2)$, yielding $\binom{n}{h}^m$ for all $m, n, h$. -/
theorem pow_choose_eq_finsum_rowSymColSetoid (m n h : ℕ) :
    Nat.choose n h ^ m =
      ∑ᶠ q : Quotient (rowSymColSetoid m (binomWeightMulSet n h)),
        rowSymColClassTerm m (binomWeightMulSet n h) q := by
  refine pow_eq_finsum_rowSymColSetoid_of_selfInv_singleOrbit (finite_binomWeightMulSet n h)
    (isSymmGroupInvariant_binomWeightMulSet n h) ?_ ?_ (ncard_binomWeightMulSet n h)
  · intro r _
    have hinv : r⁻¹ = r := funext fun i ↦ by
      apply Multiplicative.toAdd.injective
      change -(r i).toAdd = (r i).toAdd
      rcases zmod_two_eq_zero_or_one (r i).toAdd with h0 | h0 <;> rw [h0] <;> decide
    rw [hinv]
  · intro r₁ hr₁ r₂ hr₂
    rw [binomWeightMulSet_eq_image] at hr₁ hr₂
    rcases hr₁ with ⟨y₁, hy₁, rfl⟩
    rcases hr₂ with ⟨y₂, hy₂, rfl⟩
    have hmy := binomWeightSet_singleOrbit n h y₁ hy₁ y₂ hy₂
    have hcomp : ∀ y : Fin n → ZMod 2,
        (List.ofFn (fun i ↦ Multiplicative.ofAdd (y i)) : Multiset (Multiplicative (ZMod 2))) =
          (List.ofFn y : Multiset (ZMod 2)).map Multiplicative.ofAdd := fun y ↦ by
      rw [Multiset.map_coe, ← List.ofFn_comp']
    rw [hcomp y₁, hcomp y₂, hmy]

end Example1

/-! ### Example 2: Multinomial fibers on finite alphabets and modulo `q` -/

section Example2

section General

section Basic

variable {K : Type*} [DecidableEq K]

/-- Vectors in $K^n$ realizing prescribed entry multiplicities $h_a$ for every $a \in K$. -/
def multinomialFiberSet (n : ℕ) (h : K → ℕ) : Set (Fin n → K) :=
  { x | ∀ a : K, (Finset.univ.filter fun i ↦ x i = a).card = h a }

theorem multinomialFiberSet_def (n : ℕ) (h : K → ℕ) :
    multinomialFiberSet n h =
      { x : Fin n → K | ∀ a : K, (Finset.univ.filter fun i ↦ x i = a).card = h a } := by
  unfold multinomialFiberSet; rfl

@[simp, grind =]
theorem mem_multinomialFiberSet {n : ℕ} {h : K → ℕ} {x : Fin n → K} :
    x ∈ multinomialFiberSet n h ↔ ∀ a : K, (Finset.univ.filter fun i ↦ x i = a).card = h a := by
  rw [multinomialFiberSet_def]; rfl

/-- `multinomialFiberSet n h` is $\mathcal{S}_n$-invariant. -/
theorem isSymmGroupInvariant_multinomialFiberSet (n : ℕ) (h : K → ℕ) :
    IsSymmGroupInvariant (multinomialFiberSet n h) := by
  rw [isSymmGroupInvariant_iff]
  intro r hr σ
  rw [mem_multinomialFiberSet] at hr ⊢
  intro a
  rw [← hr a, card_filter_comp_perm]

/-- `multinomialFiberSet n h` is finite when `K` is finite. -/
theorem finite_multinomialFiberSet [Finite K] (n : ℕ) (h : K → ℕ) :
    (multinomialFiberSet n h).Finite :=
  Set.toFinite _

/-- All vectors in `multinomialFiberSet n h` lie in a single $\mathcal{S}_n$-orbit. -/
theorem multinomialFiberSet_singleOrbit (n : ℕ) (h : K → ℕ) :
    ∀ r₁ ∈ multinomialFiberSet n h, ∀ r₂ ∈ multinomialFiberSet n h,
      (List.ofFn r₁ : Multiset K) = (List.ofFn r₂ : Multiset K) := by
  intro r₁ hr₁ r₂ hr₂
  rw [mem_multinomialFiberSet] at hr₁ hr₂
  have hcount : ∀ (r : Fin n → K) (a : K),
      (List.ofFn r : Multiset K).count a = (Finset.univ.filter fun i ↦ r i = a).card :=
    fun r a ↦ by
      rw [← Fin.univ_val_map, Multiset.count_map]
      change (Finset.univ.filter fun i ↦ a = r i).card = _
      congr 1; ext i; simp [eq_comm]
  ext a
  rw [hcount r₁ a, hcount r₂ a, hr₁ a, hr₂ a]

end Basic

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- Characterization of `multinomialFiberSet n h` as the fiber of a single prescribed multiset
$\sum_{a \in K} h_a \cdot \{a\}$. -/
theorem multinomialFiberSet_eq_coe_ofFn_eq (n : ℕ) (h : K → ℕ) :
    multinomialFiberSet n h =
      { x : Fin n → K |
        (List.ofFn x : Multiset K) = ∑ a : K, Multiset.replicate (h a) a } := by
  ext x
  rw [mem_multinomialFiberSet, Set.mem_ofPred_eq, Multiset.ext]
  refine forall_congr' fun a ↦ ?_
  have hL : (List.ofFn x : Multiset K).count a = (Finset.univ.filter fun i ↦ x i = a).card := by
    rw [← Fin.univ_val_map, Multiset.count_map]
    change (Finset.univ.filter fun i ↦ a = x i).card = _
    congr 1; ext i; simp [eq_comm]
  have hR : (∑ b : K, Multiset.replicate (h b) b).count a = h a := by
    rw [Multiset.count_sum']
    simp only [Multiset.count_replicate, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hL, hR]

/-- When $\sum_{a \in K} h_a = n$, `multinomialFiberSet n h` has cardinality
$\binom{n}{\{h_a : a \in K\}}$. -/
theorem ncard_multinomialFiberSet {n : ℕ} {h : K → ℕ} (hn : ∑ a : K, h a = n) :
    (multinomialFiberSet n h).ncard = Nat.multinomial Finset.univ h := by
  let S : Multiset K := ∑ a : K, Multiset.replicate (h a) a
  have hS_count : ∀ a : K, S.count a = h a := fun a ↦ by
    dsimp only [S]
    rw [Multiset.count_sum']
    simp only [Multiset.count_replicate, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hS_card : S.card = n := by
    dsimp only [S]
    simpa only [Multiset.card_sum, Multiset.card_replicate] using hn
  rw [multinomialFiberSet_eq_coe_ofFn_eq, Set.ncard_coe_ofFn_eq, ← hS_card,
    Nat.multisetChoose_multiplicityMultiset]
  have hprod_eq : ∏ a ∈ S.toFinset, (S.count a)! = ∏ a : K, (h a)! := by
    calc
      ∏ a ∈ S.toFinset, (S.count a)! = ∏ a ∈ S.toFinset, (h a)! :=
          Finset.prod_congr rfl fun a _ ↦ by rw [hS_count a]
      _ = ∏ a : K, (h a)! := by
          refine Finset.prod_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
          have h0 : h a = 0 := by
            rw [← hS_count a]
            exact Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp ha)
          rw [h0, Nat.factorial_zero]
  have hspec1 := Multiset.prod_factorial_mul_multinomial_multiplicityMultiset S
  rw [hprod_eq, hS_card] at hspec1
  have hspec2 := Nat.multinomial_spec (Finset.univ : Finset K) h
  rw [hn] at hspec2
  exact Nat.eq_of_mul_eq_mul_left (Nat.prod_factorial_pos Finset.univ h) (hspec1.trans hspec2.symm)

/-- Column multinomial identity specialized to Example 2 (`multinomialFiberSet n h`). -/
theorem pow_multinomial_eq_finsum_colSetoid (m : ℕ) {n : ℕ} {h : K → ℕ}
    (hn : ∑ a : K, h a = n) :
    Nat.multinomial Finset.univ h ^ m =
      ∑ᶠ q : Quotient (colSetoid m (multinomialFiberSet n h)),
        colClassMultinomial m (multinomialFiberSet n h) q :=
  pow_eq_finsum_colSetoid (finite_multinomialFiberSet n h)
    (isSymmGroupInvariant_multinomialFiberSet n h) (ncard_multinomialFiberSet hn)

/-- Weighted row multinomial identity specialized to Example 2 (`multinomialFiberSet n h`). -/
theorem pow_multinomial_eq_finsum_rowEntrySetoid_weighted (m : ℕ) {n : ℕ} {h : K → ℕ}
    (hn : ∑ a : K, h a = n) :
    Nat.multinomial Finset.univ h ^ m =
      ∑ᶠ q : Quotient (rowEntrySetoid m (multinomialFiberSet n h)),
        rowClassWeightedMultinomial m (multinomialFiberSet n h) q :=
  pow_eq_finsum_rowEntrySetoid_weighted (finite_multinomialFiberSet n h)
    (isSymmGroupInvariant_multinomialFiberSet n h) (ncard_multinomialFiberSet hn)

/-- For $m > 0$ and $\sum_{a \in K} h_a = n$, the unweighted row multinomial sum on
`multinomialFiberSet n h` equals $\binom{n}{\{h_a\}}^m$ if and only if $n = 0$ or $h_a = n$ for
some $a \in K$. -/
theorem pow_multinomial_eq_finsum_rowEntrySetoid_iff {m n : ℕ} (hm : 0 < m) {h : K → ℕ}
    (hn : ∑ a : K, h a = n) :
    (Nat.multinomial Finset.univ h ^ m =
      ∑ᶠ q : Quotient (rowEntrySetoid m (multinomialFiberSet n h)),
        rowClassMultinomial m (multinomialFiberSet n h) q) ↔
      n = 0 ∨ ∃ a : K, h a = n := by
  rw [← ncard_multinomialFiberSet hn,
    pow_eq_finsum_rowEntrySetoid_iff hm (finite_multinomialFiberSet n h)
      (isSymmGroupInvariant_multinomialFiberSet n h)]
  refine ⟨fun hconst ↦ ?_, fun hcase r hr j₁ j₂ ↦ ?_⟩
  · by_cases hn0 : n = 0
    · exact Or.inl hn0
    · right
      have hne_empty : (multinomialFiberSet n h).Nonempty :=
        Set.nonempty_of_ncard_ne_zero (by
          rw [ncard_multinomialFiberSet hn]
          exact (Nat.multinomial_pos _ _).ne')
      obtain ⟨r₀, hr₀⟩ := hne_empty
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      let i₀ : Fin n := ⟨0, hn_pos⟩
      refine ⟨r₀ i₀, ?_⟩
      rw [← mem_multinomialFiberSet.mp hr₀ (r₀ i₀)]
      have heq_univ : Finset.univ.filter (fun i : Fin n ↦ r₀ i = r₀ i₀) = Finset.univ :=
        Finset.filter_true_of_mem fun i _ ↦ hconst r₀ hr₀ i i₀
      rw [heq_univ, Finset.card_univ, Fintype.card_fin]
  · rcases hcase with rfl | ⟨a, ha⟩
    · exact Fin.elim0 j₁
    · rw [mem_multinomialFiberSet] at hr
      have heq : Finset.univ.filter (fun i ↦ r i = a) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa [ha] using hr a)
      have hj₁_mem : j₁ ∈ Finset.univ.filter fun i ↦ r i = a := by
        rw [heq]; exact Finset.mem_univ j₁
      have hj₂_mem : j₂ ∈ Finset.univ.filter fun i ↦ r i = a := by
        rw [heq]; exact Finset.mem_univ j₂
      have hj₁ : r j₁ = a := (Finset.mem_filter.mp hj₁_mem).2
      have hj₂ : r j₂ = a := (Finset.mem_filter.mp hj₂_mem).2
      rw [hj₁, hj₂]

/-- Combined row-column product identity specialized to Example 2 (`multinomialFiberSet n h`) for
all $m, n$ and $\sum_{a \in K} h_a = n$. -/
theorem pow_multinomial_eq_finsum_rowColSetoid (m : ℕ) {n : ℕ} {h : K → ℕ}
    (hn : ∑ a : K, h a = n) :
    Nat.multinomial Finset.univ h ^ m =
      ∑ᶠ q : Quotient (rowColSetoid m (multinomialFiberSet n h)),
        rowColClassTerm m (multinomialFiberSet n h) q :=
  pow_eq_finsum_rowColSetoid_of_singleOrbit (finite_multinomialFiberSet n h)
    (isSymmGroupInvariant_multinomialFiberSet n h) (multinomialFiberSet_singleOrbit n h)
    (ncard_multinomialFiberSet hn)

end General

section ZModGroup

/-- Multiplicative group version of `multinomialFiberSet` over
$\mathrm{Multiplicative}(\mathrm{ZMod}\,q)$, representing $K = \{0, \dots, q - 1\}$ as the
additive group modulo $q$. -/
def multinomialFiberMulSet (q n : ℕ) (h : ZMod q → ℕ) :
    Set (Fin n → Multiplicative (ZMod q)) :=
  { x | ∀ a : ZMod q, (Finset.univ.filter fun i ↦ x i = Multiplicative.ofAdd a).card = h a }

theorem multinomialFiberMulSet_def (q n : ℕ) (h : ZMod q → ℕ) :
    multinomialFiberMulSet q n h =
      { x : Fin n → Multiplicative (ZMod q) |
        ∀ a : ZMod q, (Finset.univ.filter fun i ↦ x i = Multiplicative.ofAdd a).card = h a } := by
  unfold multinomialFiberMulSet; rfl

@[simp, grind =]
theorem mem_multinomialFiberMulSet {q n : ℕ} {h : ZMod q → ℕ}
    {x : Fin n → Multiplicative (ZMod q)} :
    x ∈ multinomialFiberMulSet q n h ↔
      ∀ a : ZMod q, (Finset.univ.filter fun i ↦ x i = Multiplicative.ofAdd a).card = h a := by
  rw [multinomialFiberMulSet_def]; rfl

private lemma multinomialFiberMulSet_eq_image (q n : ℕ) (h : ZMod q → ℕ) :
    multinomialFiberMulSet q n h =
      (fun (x : Fin n → ZMod q) (i : Fin n) ↦ Multiplicative.ofAdd (x i)) ''
        multinomialFiberSet n h := by
  ext x
  simp only [mem_multinomialFiberMulSet, Set.mem_image, mem_multinomialFiberSet]
  refine ⟨fun hx ↦ ⟨fun i ↦ (x i).toAdd, fun a ↦ ?_, funext fun i ↦ rfl⟩, ?_⟩
  · convert hx a using 2
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ha ↦ by simpa using congrArg Multiplicative.ofAdd ha,
      fun ha ↦ by simpa using congrArg Multiplicative.toAdd ha⟩
  · rintro ⟨y, hy, rfl⟩ a
    convert hy a using 2
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ha ↦ by simpa using congrArg Multiplicative.toAdd ha,
      fun ha ↦ by simpa using congrArg Multiplicative.ofAdd ha⟩

/-- `multinomialFiberMulSet q n h` is finite for $[NeZero\,q]$. -/
theorem finite_multinomialFiberMulSet (q n : ℕ) [NeZero q] (h : ZMod q → ℕ) :
    (multinomialFiberMulSet q n h).Finite := by
  rw [multinomialFiberMulSet_eq_image]
  exact (finite_multinomialFiberSet n h).image _

/-- `multinomialFiberMulSet q n h` is $\mathcal{S}_n$-invariant. -/
theorem isSymmGroupInvariant_multinomialFiberMulSet (q n : ℕ) (h : ZMod q → ℕ) :
    IsSymmGroupInvariant (multinomialFiberMulSet q n h) := by
  rw [isSymmGroupInvariant_iff]
  intro r hr σ
  rw [mem_multinomialFiberMulSet] at hr ⊢
  intro a
  rw [← hr a, card_filter_comp_perm]

/-- When $\sum_{a \in \mathrm{ZMod}\,q} h_a = n$, `multinomialFiberMulSet q n h` has cardinality
$\binom{n}{\{h_a : a \in \mathrm{ZMod}\,q\}}$. -/
theorem ncard_multinomialFiberMulSet {q n : ℕ} [NeZero q] {h : ZMod q → ℕ}
    (hn : ∑ a : ZMod q, h a = n) :
    (multinomialFiberMulSet q n h).ncard = Nat.multinomial Finset.univ h := by
  have hinj : Function.Injective
      (fun (x : Fin n → ZMod q) (i : Fin n) ↦ Multiplicative.ofAdd (x i)) :=
    fun _ _ hxy ↦ funext fun i ↦ Multiplicative.ofAdd.injective (congr_fun hxy i)
  rw [multinomialFiberMulSet_eq_image, Set.ncard_image_of_injective _ hinj,
    ncard_multinomialFiberSet hn]

/-- For $m > 0$ and $\sum_{a \in \mathrm{ZMod}\,q} h_a = n$, the group-symmetric row-column
identity over $\mathrm{Multiplicative}(\mathrm{ZMod}\,q)$ holds on `multinomialFiberMulSet q n h`
if and only if $h_a = h_{-a}$ for all $a \in \mathrm{ZMod}\,q$. -/
theorem pow_multinomial_eq_finsum_rowSymColSetoid_iff {q m n : ℕ} [NeZero q] (hm : 0 < m)
    {h : ZMod q → ℕ} (hn : ∑ a : ZMod q, h a = n) :
    (Nat.multinomial Finset.univ h ^ m =
      ∑ᶠ q' : Quotient (rowSymColSetoid m (multinomialFiberMulSet q n h)),
        rowSymColClassTerm m (multinomialFiberMulSet q n h) q') ↔
      ∀ a : ZMod q, h a = h (-a) := by
  have hfin : (multinomialFiberMulSet q n h).Finite := finite_multinomialFiberMulSet q n h
  have hsymm : IsSymmGroupInvariant (multinomialFiberMulSet q n h) :=
    isSymmGroupInvariant_multinomialFiberMulSet q n h
  have hcard : (multinomialFiberMulSet q n h).ncard = Nat.multinomial Finset.univ h :=
    ncard_multinomialFiberMulSet hn
  rw [← hcard, pow_eq_finsum_rowSymColSetoid_iff hm hfin hsymm]
  have hne : (multinomialFiberMulSet q n h).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [hcard]; exact (Nat.multinomial_pos _ _).ne')
  have hinv_iff : ∀ r ∈ multinomialFiberMulSet q n h,
      ((List.ofFn r : Multiset (Multiplicative (ZMod q))) =
        (List.ofFn (r⁻¹) : Multiset (Multiplicative (ZMod q)))) ↔
        ∀ a : ZMod q, h a = h (-a) := fun r hr ↦ by
    rw [mem_multinomialFiberMulSet] at hr
    have hcount_r : ∀ a : ZMod q,
        (List.ofFn r : Multiset (Multiplicative (ZMod q))).count (Multiplicative.ofAdd a) =
          h a := fun a ↦ by
      rw [← Fin.univ_val_map, Multiset.count_map]
      have hfilt : (Finset.univ.filter fun i ↦ Multiplicative.ofAdd a = r i) =
          Finset.univ.filter fun i ↦ r i = Multiplicative.ofAdd a := by
        ext i; simp [eq_comm]
      change (Finset.univ.filter fun i ↦ Multiplicative.ofAdd a = r i).card = h a
      rw [hfilt, hr a]
    have hcount_inv : ∀ a : ZMod q,
        (List.ofFn (r⁻¹) : Multiset (Multiplicative (ZMod q))).count (Multiplicative.ofAdd a) =
          h (-a) := fun a ↦ by
      rw [← Fin.univ_val_map, Multiset.count_map]
      have hfilt : (Finset.univ.filter fun i ↦ Multiplicative.ofAdd a = (r⁻¹) i) =
          Finset.univ.filter fun i ↦ r i = Multiplicative.ofAdd (-a) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.inv_apply]
        constructor <;> intro hia
        · exact (inv_inj.mp (by simpa [ofAdd_neg] using hia)).symm
        · rw [hia, ofAdd_neg, inv_inv]
      change (Finset.univ.filter fun i ↦ Multiplicative.ofAdd a = (r⁻¹) i).card = h (-a)
      rw [hfilt, hr (-a)]
    refine ⟨fun hmult a ↦ ?_, fun hsymm_h ↦ ?_⟩
    · have hc := congrArg (fun m : Multiset (Multiplicative (ZMod q)) ↦
          m.count (Multiplicative.ofAdd a)) hmult
      rwa [hcount_r a, hcount_inv a] at hc
    · ext g
      have hg : g = Multiplicative.ofAdd g.toAdd := rfl
      rw [hg, hcount_r g.toAdd, hcount_inv g.toAdd, hsymm_h g.toAdd]
  refine ⟨fun ⟨hinv, _⟩ ↦ ?_, fun hsymm_h ↦ ⟨fun r hr ↦ (hinv_iff r hr).mpr hsymm_h, ?_⟩⟩
  · obtain ⟨r₀, hr₀⟩ := hne
    exact (hinv_iff r₀ hr₀).mp (hinv r₀ hr₀)
  · right
    intro r₁ hr₁ r₂ hr₂
    rw [multinomialFiberMulSet_eq_image] at hr₁ hr₂
    rcases hr₁ with ⟨y₁, hy₁, rfl⟩
    rcases hr₂ with ⟨y₂, hy₂, rfl⟩
    have hmy := multinomialFiberSet_singleOrbit n h y₁ hy₁ y₂ hy₂
    have hcomp : ∀ y : Fin n → ZMod q,
        (List.ofFn (fun i ↦ Multiplicative.ofAdd (y i)) : Multiset (Multiplicative (ZMod q))) =
          (List.ofFn y : Multiset (ZMod q)).map Multiplicative.ofAdd := fun y ↦ by
      rw [Multiset.map_coe, ← List.ofFn_comp']
    rw [hcomp y₁, hcomp y₂, hmy]

/-- Asymmetric counterexample for Example 2 over $\mathrm{Multiplicative}(\mathrm{ZMod}\,3)$ at
$n = 1$, $m = 1$, and $(h_0, h_1, h_2) = (0, 1, 0)$: $\binom{1}{0, 1, 0}^1 = 1$, whereas the
group-symmetric sum evaluates to $2 \ne 1$. -/
theorem not_pow_multinomial_eq_finsum_rowSymColSetoid_zmod_three :
    let h : ZMod 3 → ℕ := fun a ↦ if a = 1 then 1 else 0
    (∑ a : ZMod 3, h a) = 1 ∧
      Nat.multinomial Finset.univ h ^ 1 ≠
        ∑ᶠ q' : Quotient (rowSymColSetoid 1 (multinomialFiberMulSet 3 1 h)),
          rowSymColClassTerm 1 (multinomialFiberMulSet 3 1 h) q' := by
  intro h
  have hsum : (∑ a : ZMod 3, h a) = 1 := by decide
  refine ⟨hsum, fun heq ↦ ?_⟩
  have hsym := (pow_multinomial_eq_finsum_rowSymColSetoid_iff Nat.zero_lt_one hsum).mp heq 1
  revert hsym
  decide

end ZModGroup

end Example2

/-! ### Example 3: Sums of integer squares -/

section Example3

/-- The set $V = \{x \in \mathbb{Z}^n \mid \sum_{i=1}^n x_i^2 = h\}$ of integer representations
of $h$ as a sum of $n$ squares. -/
def sumSqSet (n h : ℕ) : Set (Fin n → ℤ) :=
  { x | ∑ i : Fin n, (x i) ^ 2 = (h : ℤ) }

theorem sumSqSet_def (n h : ℕ) :
    sumSqSet n h = { x : Fin n → ℤ | ∑ i : Fin n, (x i) ^ 2 = (h : ℤ) } := by
  unfold sumSqSet; rfl

@[simp, grind =]
theorem mem_sumSqSet {n h : ℕ} {x : Fin n → ℤ} :
    x ∈ sumSqSet n h ↔ ∑ i : Fin n, (x i) ^ 2 = (h : ℤ) := by
  rw [sumSqSet_def]; rfl

/-- The sum-of-squares representation count $r_n(h) = |V|$. -/
noncomputable def sumSqCount (n h : ℕ) : ℕ :=
  (sumSqSet n h).ncard

theorem sumSqCount_def (n h : ℕ) : sumSqCount n h = (sumSqSet n h).ncard := by
  unfold sumSqCount; rfl

/-- The representation set `sumSqSet n h` is finite for all $n, h \in \mathbb{N}$. -/
theorem finite_sumSqSet (n h : ℕ) : (sumSqSet n h).Finite := by
  have hbox : (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-(h : ℤ)) (h : ℤ)).Finite :=
    Set.Finite.pi fun _ ↦ Set.finite_Icc _ _
  refine hbox.subset fun x hx i _ ↦ ?_
  rw [mem_sumSqSet] at hx
  have hsq_le : (x i) ^ 2 ≤ (h : ℤ) := by
    rw [← hx]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
  have habs : |x i| ≤ (h : ℤ) := by
    by_contra hlt
    push Not at hlt
    have hsq_gt : (h : ℤ) < (x i) ^ 2 := by
      have h1 : (h : ℤ) + 1 ≤ |x i| := by omega
      have h2 : ((h : ℤ) + 1) ^ 2 ≤ |x i| ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity), abs_abs]; exact h1)
      rw [sq_abs] at h2
      nlinarith
    omega
  exact abs_le.mp habs

/-- The representation set `sumSqSet n h` is $\mathcal{S}_n$-invariant. -/
theorem isSymmGroupInvariant_sumSqSet (n h : ℕ) : IsSymmGroupInvariant (sumSqSet n h) := by
  rw [isSymmGroupInvariant_iff]
  intro r hr σ
  rw [mem_sumSqSet] at hr ⊢
  rw [← hr]
  exact Equiv.sum_comp σ (fun i ↦ (r i) ^ 2)

/-- Column multinomial identity specialized to Example 3 (`sumSqSet n h`), expressing
$r_n(h)^m$ unconditionally for all $m, n, h \in \mathbb{N}$. -/
theorem pow_sumSqCount_eq_finsum_colSetoid (m n h : ℕ) :
    sumSqCount n h ^ m =
      ∑ᶠ q : Quotient (colSetoid m (sumSqSet n h)), colClassMultinomial m (sumSqSet n h) q :=
  pow_eq_finsum_colSetoid (finite_sumSqSet n h) (isSymmGroupInvariant_sumSqSet n h)
    (sumSqCount_def n h).symm

/-- Weighted row multinomial identity specialized to Example 3 (`sumSqSet n h`), expressing
$r_n(h)^m$ unconditionally for all $m, n, h \in \mathbb{N}$. -/
theorem pow_sumSqCount_eq_finsum_rowEntrySetoid_weighted (m n h : ℕ) :
    sumSqCount n h ^ m =
      ∑ᶠ q : Quotient (rowEntrySetoid m (sumSqSet n h)),
        rowClassWeightedMultinomial m (sumSqSet n h) q :=
  pow_eq_finsum_rowEntrySetoid_weighted (finite_sumSqSet n h) (isSymmGroupInvariant_sumSqSet n h)
    (sumSqCount_def n h).symm

/-- For $h = 0$, $r_n(0) = 1$ for every $n \in \mathbb{N}$. -/
theorem sumSqCount_zero (n : ℕ) : sumSqCount n 0 = 1 := by
  have hset : sumSqSet n 0 = {(0 : Fin n → ℤ)} := by
    ext x
    simp only [mem_sumSqSet, Nat.cast_zero, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ funext fun i ↦ ?_, fun hx ↦ by subst hx; simp⟩
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)), (0 : ℤ) ≤ (x j) ^ 2 :=
      fun j _ ↦ sq_nonneg (x j)
    have hsq : (x i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hx i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hsq
  rw [sumSqCount_def, hset, Set.ncard_singleton]

/-- Concrete witness for $r_2(1) = 4$. -/
theorem sumSqCount_two_one : sumSqCount 2 1 = 4 := by
  let S : Finset (Fin 2 → ℤ) := {![1, 0], ![(-1 : ℤ), 0], ![0, 1], ![0, -1]}
  have hset : sumSqSet 2 1 = (S : Set (Fin 2 → ℤ)) := by
    ext x
    simp only [mem_sumSqSet, Nat.cast_one, Fin.sum_univ_two, Finset.mem_coe, S,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      have hx0_le : (x 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 1)]
      have hx1_le : (x 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 0)]
      have h0 : x 0 = -1 ∨ x 0 = 0 ∨ x 0 = 1 := by
        have hle : x 0 ≤ 1 := by nlinarith
        have hge : -1 ≤ x 0 := by nlinarith
        omega
      have h1 : x 1 = -1 ∨ x 1 = 0 ∨ x 1 = 1 := by
        have hle : x 1 ≤ 1 := by nlinarith
        have hge : -1 ≤ x 1 := by nlinarith
        omega
      rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
        simp only [h0, h1] at hx
      · norm_num at hx
      · right; left; ext i; fin_cases i <;> simp [h0, h1]
      · norm_num at hx
      · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
      · norm_num at hx
      · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
      · norm_num at hx
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · norm_num at hx
    · rintro (rfl | rfl | rfl | rfl) <;> norm_num
  rw [sumSqCount_def, hset, Set.ncard_coe_finset]
  decide

/-- At $n = 2, h = 1, m = 1$, the unweighted row multinomial sum fails on `sumSqSet 2 1`. -/
theorem not_pow_sumSqCount_eq_finsum_rowEntrySetoid :
    sumSqCount 2 1 ^ 1 ≠
      ∑ᶠ q : Quotient (rowEntrySetoid 1 (sumSqSet 2 1)),
        rowClassMultinomial 1 (sumSqSet 2 1) q := by
  rw [sumSqCount_def]
  intro heq
  have hconst := (pow_eq_finsum_rowEntrySetoid_iff Nat.zero_lt_one (finite_sumSqSet 2 1)
    (isSymmGroupInvariant_sumSqSet 2 1)).mp heq
  have hr : (![1, 0] : Fin 2 → ℤ) ∈ sumSqSet 2 1 := by
    rw [mem_sumSqSet, Fin.sum_univ_two]
    norm_num
  have h01 := hconst ![1, 0] hr 0 1
  norm_num at h01

/-- At $n = 2, h = 1, m = 2$, the combined row-column product sum fails on `sumSqSet 2 1`. -/
theorem not_pow_sumSqCount_eq_finsum_rowColSetoid :
    sumSqCount 2 1 ^ 2 ≠
      ∑ᶠ q : Quotient (rowColSetoid 2 (sumSqSet 2 1)),
        rowColClassTerm 2 (sumSqSet 2 1) q := by
  rw [sumSqCount_def]
  intro heq
  rcases (pow_eq_finsum_rowColSetoid_iff (by omega) (finite_sumSqSet 2 1)
    (isSymmGroupInvariant_sumSqSet 2 1)).mp heq with h21 | horb
  · omega
  · have hr₁ : (![1, 0] : Fin 2 → ℤ) ∈ sumSqSet 2 1 := by
      rw [mem_sumSqSet, Fin.sum_univ_two]; norm_num
    have hr₂ : (![(-1 : ℤ), 0] : Fin 2 → ℤ) ∈ sumSqSet 2 1 := by
      rw [mem_sumSqSet, Fin.sum_univ_two]; norm_num
    have hm := horb ![1, 0] hr₁ ![(-1 : ℤ), 0] hr₂
    have hmem : (1 : ℤ) ∈ (List.ofFn ![(-1 : ℤ), 0] : Multiset ℤ) := by
      rw [← hm, Multiset.mem_coe, List.mem_ofFn]
      exact ⟨0, rfl⟩
    rw [Multiset.mem_coe, List.mem_ofFn] at hmem
    rcases hmem with ⟨i, hi⟩
    fin_cases i <;> norm_num at hi

/-- Multiplicative group version of `sumSqSet n h` over $\mathrm{Multiplicative}\,\mathbb{Z}$. -/
def sumSqMulSet (n h : ℕ) : Set (Fin n → Multiplicative ℤ) :=
  { x | ∑ i : Fin n, (x i).toAdd ^ 2 = (h : ℤ) }

theorem sumSqMulSet_def (n h : ℕ) :
    sumSqMulSet n h = { x : Fin n → Multiplicative ℤ | ∑ i : Fin n, (x i).toAdd ^ 2 = (h : ℤ) } :=
  by unfold sumSqMulSet; rfl

@[simp, grind =]
theorem mem_sumSqMulSet {n h : ℕ} {x : Fin n → Multiplicative ℤ} :
    x ∈ sumSqMulSet n h ↔ ∑ i : Fin n, (x i).toAdd ^ 2 = (h : ℤ) := by
  rw [sumSqMulSet_def]; rfl

private lemma sumSqMulSet_eq_image (n h : ℕ) :
    sumSqMulSet n h =
      (fun (x : Fin n → ℤ) (i : Fin n) ↦ Multiplicative.ofAdd (x i)) '' sumSqSet n h := by
  ext x
  simp only [mem_sumSqMulSet, Set.mem_image, mem_sumSqSet]
  exact ⟨fun hx ↦ ⟨fun i ↦ (x i).toAdd, hx, funext fun i ↦ rfl⟩,
    fun ⟨y, hy, hxy⟩ ↦ hxy ▸ hy⟩

/-- `sumSqMulSet n h` is finite. -/
theorem finite_sumSqMulSet (n h : ℕ) : (sumSqMulSet n h).Finite := by
  rw [sumSqMulSet_eq_image]
  exact (finite_sumSqSet n h).image _

/-- `sumSqMulSet n h` is $\mathcal{S}_n$-invariant. -/
theorem isSymmGroupInvariant_sumSqMulSet (n h : ℕ) : IsSymmGroupInvariant (sumSqMulSet n h) := by
  rw [isSymmGroupInvariant_iff]
  intro r hr σ
  rw [mem_sumSqMulSet] at hr ⊢
  rw [← hr]
  exact Equiv.sum_comp σ (fun i ↦ (r i).toAdd ^ 2)

/-- Cardinality of `sumSqMulSet n h` equals $r_n(h)$. -/
theorem ncard_sumSqMulSet (n h : ℕ) : (sumSqMulSet n h).ncard = sumSqCount n h := by
  have hinj : Function.Injective
      (fun (x : Fin n → ℤ) (i : Fin n) ↦ Multiplicative.ofAdd (x i)) :=
    fun _ _ hxy ↦ funext fun i ↦ Multiplicative.ofAdd.injective (congr_fun hxy i)
  rw [sumSqMulSet_eq_image, Set.ncard_image_of_injective _ hinj, sumSqCount_def]

/-- At $h = 0$, the group-symmetric row-column identity holds on `sumSqMulSet n 0` for all $m$
and $n$. -/
theorem pow_sumSqCount_eq_finsum_rowSymColSetoid_zero (m n : ℕ) :
    sumSqCount n 0 ^ m =
      ∑ᶠ q : Quotient (rowSymColSetoid m (sumSqMulSet n 0)),
        rowSymColClassTerm m (sumSqMulSet n 0) q := by
  have hset : sumSqMulSet n 0 = {(fun _ : Fin n ↦ (1 : Multiplicative ℤ))} := by
    ext x
    simp only [mem_sumSqMulSet, Nat.cast_zero, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ funext fun i ↦ ?_, fun hx ↦ by subst hx; simp⟩
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)), (0 : ℤ) ≤ (x j).toAdd ^ 2 :=
      fun j _ ↦ sq_nonneg _
    have hsq : (x i).toAdd ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hx i (Finset.mem_univ i)
    exact Multiplicative.toAdd.injective (sq_eq_zero_iff.mp hsq)
  refine pow_eq_finsum_rowSymColSetoid_of_selfInv_singleOrbit (finite_sumSqMulSet n 0)
    (isSymmGroupInvariant_sumSqMulSet n 0) ?_ ?_ (ncard_sumSqMulSet n 0)
  · intro r hr
    rw [hset, Set.mem_singleton_iff] at hr
    subst hr
    have hinv : (fun _ : Fin n ↦ (1 : Multiplicative ℤ))⁻¹ = fun _ ↦ 1 := by
      ext _; simp
    rw [hinv]
  · intro r₁ hr₁ r₂ hr₂
    rw [hset, Set.mem_singleton_iff] at hr₁ hr₂
    rw [hr₁, hr₂]

/-- Whenever $m > 0$, $h > 0$, and $r_n(h) > 0$, the group-symmetric row-column identity fails on
`sumSqMulSet n h`: choosing the nonnegative representative $(|x_1|, \ldots, |x_n|) \in V$ yields a
row whose entry multiset contains a positive integer while its inverse contains none. -/
theorem not_pow_sumSqCount_eq_finsum_rowSymColSetoid_of_pos {m n h : ℕ} (hm : 0 < m)
    (hh : 0 < h) (hne : (sumSqSet n h).Nonempty) :
    sumSqCount n h ^ m ≠
      ∑ᶠ q : Quotient (rowSymColSetoid m (sumSqMulSet n h)),
        rowSymColClassTerm m (sumSqMulSet n h) q := by
  rw [← ncard_sumSqMulSet n h]
  intro heq
  obtain ⟨hinv, -⟩ := (pow_eq_finsum_rowSymColSetoid_iff hm (finite_sumSqMulSet n h)
    (isSymmGroupInvariant_sumSqMulSet n h)).mp heq
  obtain ⟨x, hx⟩ := hne
  let y : Fin n → Multiplicative ℤ := fun i ↦ Multiplicative.ofAdd |x i|
  have hy : y ∈ sumSqMulSet n h := by
    rw [mem_sumSqMulSet]
    rw [mem_sumSqSet] at hx
    simpa only [y, toAdd_ofAdd, sq_abs] using hx
  have hsum_pos : 0 < ∑ i : Fin n, |x i| ^ 2 := by
    have hsq : ∑ i : Fin n, |x i| ^ 2 = (h : ℤ) := by
      rw [mem_sumSqSet] at hx
      simpa only [sq_abs] using hx
    omega
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
  have hxi₀ : 0 < |x i₀| := lt_of_le_of_ne (abs_nonneg _) (fun h0 ↦ hi₀ (by simp [← h0]))
  have hmem : y i₀ ∈ (List.ofFn (y⁻¹) : Multiset (Multiplicative ℤ)) := by
    rw [← hinv y hy, Multiset.mem_coe, List.mem_ofFn]
    exact ⟨i₀, rfl⟩
  rw [Multiset.mem_coe, List.mem_ofFn] at hmem
  obtain ⟨j, hj⟩ := hmem
  have hval : -|x j| = |x i₀| := congrArg Multiplicative.toAdd hj
  have hj_nonneg : 0 ≤ |x j| := abs_nonneg _
  omega

/-- Concrete counterexample at $n = 2, h = 1, m = 1$ for Example 3 under the group-symmetric
row-column identity. -/
theorem not_pow_sumSqCount_eq_finsum_rowSymColSetoid_two_one :
    sumSqCount 2 1 ^ 1 ≠
      ∑ᶠ q : Quotient (rowSymColSetoid 1 (sumSqMulSet 2 1)),
        rowSymColClassTerm 1 (sumSqMulSet 2 1) q :=
  not_pow_sumSqCount_eq_finsum_rowSymColSetoid_of_pos Nat.zero_lt_one Nat.zero_lt_one
    ⟨![1, 0], by rw [mem_sumSqSet, Fin.sum_univ_two]; norm_num⟩

end Example3

/-! ### Section 6: Weighted quotient sums and normalized class weights -/

section ConcludingRemarks

variable {m n : ℕ} {K : Type*}

/-- Weighted sum identity on $\mathcal{X} = \mathrm{rowMatrixSet}\,m\,V$ over any quotient
`Quotient r`: summing a class-dependent weight $w(\llbracket x \rrbracket)$ over $\mathcal{X}$
equals $\sum_{q \in \mathcal{X}/r} |q| \cdot w(q)$. -/
theorem weighted_finsum_quotient_ncard {V : Set (Fin n → K)} (hV : V.Finite)
    (r : Setoid ↥(rowMatrixSet m V)) (w : Quotient r → ℕ) :
    ∑ᶠ x : ↥(rowMatrixSet m V), w ⟦x⟧ =
      ∑ᶠ q : Quotient r, { x : ↥(rowMatrixSet m V) | ⟦x⟧ = q }.ncard * w q := by
  classical
  have : Finite ↥(rowMatrixSet m V) := (finite_rowMatrixSet hV).to_subtype
  have : Finite (Quotient r) := finite_quotient_rowMatrixSet hV r
  cases nonempty_fintype ↥(rowMatrixSet m V)
  cases nonempty_fintype (Quotient r)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  have hfib := Finset.sum_fiberwise (Finset.univ : Finset ↥(rowMatrixSet m V))
    (fun x ↦ (⟦x⟧ : Quotient r)) (fun x ↦ w ⟦x⟧)
  rw [← hfib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hcon : ∀ x ∈ Finset.univ.filter (fun x : ↥(rowMatrixSet m V) ↦ (⟦x⟧ : Quotient r) = q),
      w ⟦x⟧ = w q := fun x hx ↦ congrArg w (Finset.mem_filter.mp hx).2
  rw [Finset.sum_congr rfl hcon, Finset.sum_const, smul_eq_mul, ← Set.ncard_coe_finset]
  congr 2; ext x; simp

/-- Column-equivalent matrices over any commutative semiring have equal rank. -/
theorem rank_eq_of_colEquiv [CommSemiring K] {A B : Matrix (Fin m) (Fin n) K}
    (h : ColEquiv A B) : A.rank = B.rank := by
  obtain ⟨τ, rfl⟩ := colEquiv_iff_exists_perm.mp h
  exact Matrix.rank_submatrix B (Equiv.refl (Fin m)) τ

/-- Rank indicator weight on `Quotient (colSetoid m V)`: equals $1$ when representatives have
rank $k$, and $0$ otherwise. -/
noncomputable def colRankIndicator [CommSemiring K] (m k : ℕ) (V : Set (Fin n → K)) :
    Quotient (colSetoid m V) → ℕ :=
  Quotient.lift (fun a ↦ if a.1.rank = k then 1 else 0)
    fun _ _ h ↦ by rw [rank_eq_of_colEquiv (colSetoid_rel_iff.mp h)]

/-- Definitional unfolding identity for `colRankIndicator`. -/
theorem colRankIndicator_def [CommSemiring K] (m k : ℕ) (V : Set (Fin n → K)) :
    colRankIndicator m k V =
      Quotient.lift (fun a : ↥(rowMatrixSet m V) ↦ if a.1.rank = k then 1 else 0)
        (fun _ _ h ↦ by rw [rank_eq_of_colEquiv (colSetoid_rel_iff.mp h)]) := by
  unfold colRankIndicator; rfl

@[simp, grind =]
theorem colRankIndicator_mk [CommSemiring K] {V : Set (Fin n → K)} (k : ℕ)
    (a : ↥(rowMatrixSet m V)) :
    colRankIndicator m k V ⟦a⟧ = if a.1.rank = k then 1 else 0 := by
  rw [colRankIndicator_def, Quotient.lift_mk]

/-- Over a commutative semiring $K$, the number of matrices of prescribed rank $k$ in
$\mathcal{X} = \mathrm{rowMatrixSet}\,m\,V$ (for finite $\mathcal{S}_n$-invariant $V$) equals the
weighted column-class multinomial sum $\sum_{[A]_{\mathrm{c}}}
\binom{n}{\mathrm{Mult}(\mathrm{col}(A))} \cdot \mathbf{1}_{\mathrm{rank}(A) = k}$. -/
theorem ncard_rowMatrixSet_rank_eq [CommSemiring K] {V : Set (Fin n → K)} (hV_fin : V.Finite)
    (hV_symm : IsSymmGroupInvariant V) (k : ℕ) :
    { x : ↥(rowMatrixSet m V) | x.1.rank = k }.ncard =
      ∑ᶠ q : Quotient (colSetoid m V),
        colClassMultinomial m V q * colRankIndicator m k V q := by
  classical
  have hwt := weighted_finsum_quotient_ncard hV_fin (colSetoid m V) (colRankIndicator m k V)
  have hrhs :
      (∑ᶠ q : Quotient (colSetoid m V),
          { x : ↥(rowMatrixSet m V) | ⟦x⟧ = q }.ncard * colRankIndicator m k V q) =
        ∑ᶠ q : Quotient (colSetoid m V),
          colClassMultinomial m V q * colRankIndicator m k V q := by
    refine finsum_congr fun q ↦ Quotient.inductionOn q fun a ↦ ?_
    rw [ncard_colSetoid_class hV_symm a, colClassMultinomial_mk]
  rw [← hrhs, ← hwt]
  have : Finite ↥(rowMatrixSet m V) := (finite_rowMatrixSet hV_fin).to_subtype
  cases nonempty_fintype ↥(rowMatrixSet m V)
  rw [finsum_eq_sum_of_fintype]
  have hsum : ∑ x : ↥(rowMatrixSet m V), colRankIndicator m k V ⟦x⟧ =
      (Finset.univ.filter fun x : ↥(rowMatrixSet m V) ↦ x.1.rank = k).card := by
    simp only [colRankIndicator_mk, Finset.sum_boole, Nat.cast_id]
  rw [hsum, ← Set.ncard_coe_finset]
  congr 1; ext x; simp

/-- Normalized probability weights $P(\{q\}) = |q| / s^m$ over `Quotient r` sum to $1$ whenever
$V \subseteq K^n$ is finite with $|V| = s > 0$. -/
theorem finsum_quotient_ncard_div_pow_eq_one {s : ℕ} (hs_pos : 0 < s) {V : Set (Fin n → K)}
    (hV : V.Finite) (hs : V.ncard = s) (r : Setoid ↥(rowMatrixSet m V)) :
    ∑ᶠ q : Quotient r, ({ x : ↥(rowMatrixSet m V) | ⟦x⟧ = q }.ncard : ℝ) / (s : ℝ) ^ m = 1 := by
  classical
  have : Finite (Quotient r) := finite_quotient_rowMatrixSet hV r
  cases nonempty_fintype (Quotient r)
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_div]
  have hsum : ∑ q : Quotient r, ({ x : ↥(rowMatrixSet m V) | ⟦x⟧ = q }.ncard : ℝ) =
      (s : ℝ) ^ m := by
    have hnat := pow_eq_finsum_quotient_ncard (m := m) hV hs r
    rw [finsum_eq_sum_of_fintype] at hnat
    exact_mod_cast hnat.symm
  have hpow_ne : (s : ℝ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hs_pos.ne')
  rw [hsum, div_self hpow_ne]

/-- Expectation identity for a real-valued function $X : \mathcal{X}/r \to \mathbb{R}$ under the
normalized class distribution $P(\{q\}) = |q| / s^m$ where $s = |V| > 0$ and $|\mathcal{X}| = s^m$.
-/
theorem expectation_finsum_quotient_ncard {s : ℕ} (hs_pos : 0 < s) {V : Set (Fin n → K)}
    (hV : V.Finite) (hs : V.ncard = s) (r : Setoid ↥(rowMatrixSet m V)) (X : Quotient r → ℝ) :
    ∑ᶠ q : Quotient r,
        ({ x : ↥(rowMatrixSet m V) | ⟦x⟧ = q }.ncard : ℝ) / (s : ℝ) ^ m * X q =
      (∑ᶠ x : ↥(rowMatrixSet m V), X ⟦x⟧) / ((rowMatrixSet m V).ncard : ℝ) := by
  classical
  have : Finite ↥(rowMatrixSet m V) := (finite_rowMatrixSet hV).to_subtype
  have : Finite (Quotient r) := finite_quotient_rowMatrixSet hV r
  cases nonempty_fintype ↥(rowMatrixSet m V)
  cases nonempty_fintype (Quotient r)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  have hfib :
      ∑ x : ↥(rowMatrixSet m V), X ⟦x⟧ =
        ∑ q : Quotient r, ({ x : ↥(rowMatrixSet m V) | ⟦x⟧ = q }.ncard : ℝ) * X q := by
    have hfib0 := Finset.sum_fiberwise (Finset.univ : Finset ↥(rowMatrixSet m V))
      (fun x ↦ (⟦x⟧ : Quotient r)) (fun x ↦ X ⟦x⟧)
    rw [← hfib0]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hcon : ∀ x ∈ Finset.univ.filter (fun x : ↥(rowMatrixSet m V) ↦ (⟦x⟧ : Quotient r) = q),
        X ⟦x⟧ = X q := fun x hx ↦ congrArg X (Finset.mem_filter.mp hx).2
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 2; ext x; simp
  have hcard : ((rowMatrixSet m V).ncard : ℝ) = (s : ℝ) ^ m := by
    exact_mod_cast (pow_eq_ncard_rowMatrixSet hV hs).symm
  have hpow_ne : (s : ℝ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hs_pos.ne')
  rw [hcard, eq_div_iff hpow_ne, Finset.sum_mul, hfib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [mul_right_comm, div_mul_cancel₀ _ hpow_ne]

end ConcludingRemarks

end Papers.arxiv_2603_17332
