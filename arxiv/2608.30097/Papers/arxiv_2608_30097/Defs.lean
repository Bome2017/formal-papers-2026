module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Yaqubi, Madjid Mirzavaziri, "Prime
   and Touchard Congruences of Mixed-Type Bell Numbers", arXiv:2608.30097,
   https://arxiv.org/abs/2608.30097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BooleanChainBound
public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import PaperLib.Combinatorics.Enumerative.Touchard
public import PaperLib.Combinatorics.Enumerative.Twelvefold
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Combinatorial Interpretations for Mixed-Type Bell Sequences

This file formalizes the core definitions, `Finpartition` counting interpretations, closed forms,
and initial value tables (Sections 1–2) of Daniel Yaqubi and Madjid Mirzavaziri, *Prime and
Touchard Congruences of Mixed-Type Bell Numbers* (`arXiv:2608.30097v1`).

## Main declarations

- `mixedStirlingVec`, `mixedStirlingSecond`: mixed (multiset-cell) Stirling numbers of the second
  kind $\mathcal{S}(n; \mathbf{c})$ and $\mathcal{S}(n; (m, 1^k)) = k!\binom{m+k}{k}
  \genfrac{\{}{\}}{0pt}{}{n}{m+k}$.
- `generalMixedBell`: general mixed Bell numbers $\mathcal{GB}_n^{(k)} = T_n(k)$ defined via
  `Combinatorics.touchardBellPoly`, with its multinomial sum, $k$-colored `Finpartition` count,
  and polynomial derivative recurrence.
- `distinguishedPartitionCount`, `mixedBellOrder`, `extMixedBellOrder`: distinguished-block
  partition counts $D(n, k)$ and mixed Bell numbers of order $k$ ($\mathcal{MB}_{n,k}$ for
  $m \ge 1$ and $\widehat{\mathcal{MB}}_{n,k}$ for $m \ge 0$), with their `Finpartition` counts.
- `tbWeight`, `totalMixedBell`: total mixed Bell numbers $\mathcal{TB}_n = \sum_{k \ge 1}
  \mathcal{MB}_{n,k}$ and their Stirling–weight representation $W_r$.
- `mixedFubini`, `totalMixedFubini`: mixed Fubini numbers $\mathcal{MF}_{n,m}$ and total mixed
  Fubini numbers $\mathcal{MF}_n^{\mathrm{tot}}$, with closed forms, ordered-plus-unordered
  `Finpartition` counts, and initial value verifications for Tables 1–3 and 5.

## Source correspondence

Source: `Mixed_bellModularv1.tex` (`arXiv:2608.30097v1`):
- §1 (`eq:general-mixed-bell-egf`, `eq:MB-order-egf`, `eq:TMB-egf`): `mixedStirlingVec`,
  `mixedStirlingSecond`, `generalMixedBell`, `mixedBellOrder`, `totalMixedBell`.
- §2 (`sec:combinatorial-connections`, Eqs. (97), (104), Thm 2.1(1) derivative form):
  `generalMixedBell_eq_sum_stirlingSecond`, `card_finpartition_colored`,
  `distinguishedPartitionCount`, `mixedBellOrder_eq_factorial_mul_sub`,
  `generalMixedBell_succ_deriv`.
- §2.1 (`subsec:initial-values`, Tables 1–3 & 5, Eq. (201) `eq:TB-stirling-form`,
  `def:mixed-fubini`, Eq. (217), Eq. (328)): `tbWeight`, `tbWeight_eq_sum_inv_factorial`,
  `totalMixedBell_eq_sum_stirlingSecond_mul_tbWeight`, `mixedFubini`, `totalMixedFubini`,
  `mixedFubini_eq_sum_Icc`, `card_finpartition_mixedFubini`, and initial-value checks.

## Formalization Notes

- Table 2 (`tab:MB-values`, `Mixed_bellModularv1.tex:156-175`) lists `(n, k) = (0, 0)` as `1`
  (= `extMixedBellOrder 0 0`), whereas Definition 1.2 (`eq:MB-order-egf`, `m ≥ 1`) gives
  `mixedBellOrder 0 0 = 0`, which is required by Theorem 2.1(2) at `n = 0, k = 1`; see
  `mixedBellOrder_zero_zero_ne_ext`.
- Summary table `FT` (`Mixed_bellModularv1.tex:710-728`) misprints row 2
  $\mathcal{S}(n;(1^k)) = \genfrac{\{}{\}}{0pt}{}{n}{k}$ (missing $k!$), omits $n \ge 1$ in row 4
  $\mathcal{MB}_{n,1} + 1 = B_{n+1} - B_n$, and prints $\binom{n}{r}$ for
  $\genfrac{\{}{\}}{0pt}{}{n}{r}$ in row 6; see `tableFT_summary_discrepancies`.
-/

public section

namespace Papers.arxiv_2608_30097

open Finset

/-! ### 1. Mixed Stirling numbers of the second kind -/

/-- Mixed (multiset) Stirling number of the second kind $\mathcal{S}(n; \mathbf{c})$ for a cell
multiplicity vector `c : Fin k → ℕ`, equal to $\binom{\sum c_i}{c_1,\dots,c_k}
\genfrac{\{}{\}}{0pt}{}{n}{\sum c_i}$. -/
@[expose] def mixedStirlingVec {k : ℕ} (n : ℕ) (c : Fin k → ℕ) : ℕ :=
  Nat.multinomial Finset.univ c * n.stirlingSecond (∑ i, c i)

/-- Definitional unfolding of `mixedStirlingVec`. -/
theorem mixedStirlingVec_def {k : ℕ} (n : ℕ) (c : Fin k → ℕ) :
    mixedStirlingVec n c = Nat.multinomial Finset.univ c * n.stirlingSecond (∑ i, c i) :=
  rfl

/-- Mixed Stirling number $\mathcal{S}(n; (m, 1^k)) = k! \binom{m + k}{k}
\genfrac{\{}{\}}{0pt}{}{n}{m + k}$ for one unlabeled cell of multiplicity `m` and `k` labeled
cells of multiplicity `1`. -/
@[expose] def mixedStirlingSecond (n m k : ℕ) : ℕ :=
  k.factorial * (m + k).choose k * n.stirlingSecond (m + k)

/-- Definitional unfolding of `mixedStirlingSecond`. -/
theorem mixedStirlingSecond_def (n m k : ℕ) :
    mixedStirlingSecond n m k = k.factorial * (m + k).choose k * n.stirlingSecond (m + k) :=
  rfl

@[simp]
theorem mixedStirlingVec_cons_one (n m k : ℕ) :
    mixedStirlingVec n (Fin.cons m (fun _ : Fin k ↦ 1)) = mixedStirlingSecond n m k := by
  let v : Fin (k + 1) → ℕ := Fin.cons m (fun _ : Fin k ↦ 1)
  change mixedStirlingVec n v = mixedStirlingSecond n m k
  rw [mixedStirlingVec_def, mixedStirlingSecond_def]
  have hsum : (∑ i : Fin (k + 1), v i) = m + k := by
    simp [v, Fin.sum_univ_succ]
  have hprod : (∏ i : Fin (k + 1), (v i).factorial) = m.factorial := by
    simp [v, Fin.prod_univ_succ]
  have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin (k + 1))) v
  rw [hprod, hsum] at hspec
  have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k m)
  rw [Nat.add_sub_cancel] at hch
  have hmul : m.factorial * Nat.multinomial Finset.univ v =
      m.factorial * (k.factorial * (m + k).choose k) := by
    linear_combination hspec + hch.symm
  rw [Nat.mul_left_cancel (Nat.factorial_pos m) hmul, hsum]

/-- Clearing the denominator $m!$:
$m! \, \mathcal{S}(n; (m, 1^k)) = (m + k)! \genfrac{\{}{\}}{0pt}{}{n}{m + k}$. -/
theorem factorial_mul_mixedStirlingSecond (n m k : ℕ) :
    m.factorial * mixedStirlingSecond n m k = (m + k).factorial * n.stirlingSecond (m + k) := by
  rw [mixedStirlingSecond_def, ← mul_assoc, ← mul_assoc]
  congr 1
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k m)
  rw [Nat.add_sub_cancel] at h
  linear_combination h

@[simp]
theorem mixedStirlingSecond_zero_left (m k : ℕ) :
    mixedStirlingSecond 0 m k = if m + k = 0 then 1 else 0 := by
  rw [mixedStirlingSecond_def]
  rcases Nat.eq_zero_or_pos (m + k) with h | h
  · have hm : m = 0 := by omega
    have hk : k = 0 := by omega
    subst hm hk
    simp
  · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    split_ifs with heq
    · exact absurd heq h.ne'
    · simp [hr, Nat.stirlingSecond_zero_succ]

@[simp]
theorem mixedStirlingSecond_zero_middle (n k : ℕ) :
    mixedStirlingSecond n 0 k = k.factorial * n.stirlingSecond k := by
  simp [mixedStirlingSecond_def]

@[simp]
theorem mixedStirlingSecond_zero_right (n m : ℕ) :
    mixedStirlingSecond n m 0 = n.stirlingSecond m := by
  simp [mixedStirlingSecond_def]

theorem mixedStirlingSecond_eq_zero_of_lt {n m k : ℕ} (h : n < m + k) :
    mixedStirlingSecond n m k = 0 := by
  rw [mixedStirlingSecond_def, Nat.stirlingSecond_eq_zero_of_lt h, mul_zero]

theorem mixedStirlingSecond_self {n m k : ℕ} (h : m + k = n) :
    mixedStirlingSecond n m k = k.factorial * n.choose k := by
  rw [mixedStirlingSecond_def, h, Nat.stirlingSecond_self, mul_one]

/-- Integer alternating-sum formula cleared by $m!$:
$m! \, \mathcal{S}(n; (m, 1^k)) = \sum_{j=0}^{m+k} (-1)^{m+k-j}\binom{m+k}{j} j^n$. -/
theorem factorial_mul_mixedStirlingSecond_eq_alternating_sum (n m k : ℕ) :
    ((m.factorial * mixedStirlingSecond n m k : ℕ) : ℤ) =
      ∑ j ∈ Finset.range (m + k + 1),
        (-1 : ℤ) ^ (m + k - j) * ((m + k).choose j : ℤ) * (j : ℤ) ^ n := by
  rw [factorial_mul_mixedStirlingSecond]
  exact Nat.factorial_mul_stirlingSecond_eq_alternating_sum n (m + k)

/-- Combinatorial interpretation of $\mathcal{S}(\lvert s\rvert; (m, 1^k))$: it counts partitions
`P` of `s` into `m + k` nonempty blocks equipped with an injective labeling of `k` distinguished
blocks (leaving `m` unlabeled blocks). -/
theorem card_finpartition_with_labeled_blocks {α : Type*} [DecidableEq α] (s : Finset α)
    (m k : ℕ) :
    Fintype.card { p : (P : Finpartition s) × (Fin k ↪ P.parts) // #p.1.parts = m + k } =
      mixedStirlingSecond (#s) m k := by
  classical
  rw [Fintype.card_subtype,
    show Finset.univ.filter (fun p : (P : Finpartition s) × (Fin k ↪ P.parts) ↦
        #p.1.parts = m + k) =
      (Finset.univ.filter fun P : Finpartition s ↦ #P.parts = m + k).sigma
        (fun P ↦ (Finset.univ : Finset (Fin k ↪ P.parts))) by
      ext ⟨P, f⟩
      simp,
    Finset.card_sigma]
  have hterm : ∀ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ #P.parts = m + k),
      #(Finset.univ : Finset (Fin k ↪ P.parts)) = k.factorial * (m + k).choose k := by
    intro P hP
    have hcard : #P.parts = m + k := (Finset.mem_filter.mp hP).2
    rw [Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin, hcard,
      Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
    Finpartition.card_filter_card_parts_eq, mul_comm, mixedStirlingSecond_def]

/-! ### 2. General mixed Bell numbers $\mathcal{GB}_n^{(k)}$ -/

/-- The general mixed Bell number of order `k`, $\mathcal{GB}_n^{(k)} = T_n(k)$, defined via the
canonical Touchard polynomial `Combinatorics.touchardBellPoly`. -/
@[expose] def generalMixedBell (n k : ℕ) : ℕ :=
  Combinatorics.touchardBellPoly n k

/-- Definitional unfolding of `generalMixedBell`. -/
theorem generalMixedBell_def (n k : ℕ) :
    generalMixedBell n k = Combinatorics.touchardBellPoly n k :=
  rfl

/-- Stirling expansion $\mathcal{GB}_n^{(k)} = \sum_{j=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{j}
k^j$. -/
theorem generalMixedBell_eq_sum_stirlingSecond (n k : ℕ) :
    generalMixedBell n k = ∑ j ∈ Finset.range (n + 1), n.stirlingSecond j * k ^ j := by
  rw [generalMixedBell_def, Combinatorics.touchardBellPoly_def]
  simp

/-- Identification with `Polynomial.touchardPoly` evaluated at `k` over any semiring `R`. -/
theorem generalMixedBell_eq_eval_touchardPoly (R : Type*) [Semiring R] (n k : ℕ) :
    (generalMixedBell n k : R) = (Polynomial.touchardPoly R n).eval (k : R) := by
  rw [generalMixedBell_eq_sum_stirlingSecond, Polynomial.touchardPoly_def,
    Polynomial.eval_finsetSum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- Identification with `Combinatorics.touchardBellPoly n (k : R)` over any semiring `R`. -/
theorem generalMixedBell_eq_touchardBellPoly (R : Type*) [Semiring R] (n k : ℕ) :
    (generalMixedBell n k : R) = Combinatorics.touchardBellPoly n (k : R) := by
  rw [generalMixedBell_eq_sum_stirlingSecond, Combinatorics.touchardBellPoly_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

@[simp]
theorem generalMixedBell_zero_left (k : ℕ) : generalMixedBell 0 k = 1 := by
  simp [generalMixedBell_def]

@[simp]
theorem generalMixedBell_one_left (k : ℕ) : generalMixedBell 1 k = k := by
  rw [generalMixedBell_eq_sum_stirlingSecond, Finset.sum_range_succ, Finset.sum_range_one]
  simp [Nat.stirlingSecond_self]

@[simp]
theorem generalMixedBell_zero_right (n : ℕ) :
    generalMixedBell n 0 = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [generalMixedBell_eq_sum_stirlingSecond, Finset.sum_range_succ']
    simp [Nat.stirlingSecond_succ_zero]

@[simp]
theorem generalMixedBell_one_right (n : ℕ) : generalMixedBell n 1 = n.bell := by
  rw [generalMixedBell_eq_sum_stirlingSecond, Nat.bell_eq_sum_stirlingSecond]
  simp

/-- General mixed Bell number $\mathcal{GB}_n^{(k)}$ equals the sum of mixed Stirling numbers
$\mathcal{S}(n; \mathbf{c})$ over all cell-multiplicity vectors $\mathbf{c} \in \mathbb{N}^k$. -/
theorem generalMixedBell_eq_sum_mixedStirlingVec (n k : ℕ) :
    generalMixedBell n k =
      ∑ j ∈ Finset.range (n + 1),
        ∑ c ∈ Finset.piAntidiag (Finset.univ : Finset (Fin k)) j, mixedStirlingVec n c := by
  rw [generalMixedBell_eq_sum_stirlingSecond]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : (k : ℕ) ^ j =
      ∑ c ∈ Finset.piAntidiag (Finset.univ : Finset (Fin k)) j, Nat.multinomial Finset.univ c := by
    have h1 := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin k)) (fun _ ↦ (1 : ℕ)) j
    simpa using h1
  rw [mul_comm, hpow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [mixedStirlingVec_def, (Finset.mem_piAntidiag.mp hc).1]

/-- Combinatorial interpretation: $\mathcal{GB}_{|s|}^{(k)}$ counts all $k$-colored set partitions
of `s`. -/
theorem card_finpartition_colored {α : Type*} [DecidableEq α] (s : Finset α) (k : ℕ) :
    Fintype.card ((P : Finpartition s) × (P.parts → Fin k)) = generalMixedBell (#s) k := by
  classical
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  rw [generalMixedBell_eq_sum_stirlingSecond]
  have hmaps : ∀ P ∈ (Finset.univ : Finset (Finpartition s)), #P.parts ∈ Finset.range (#s + 1) := by
    intro P _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (P.card_parts_le_card))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun P ↦ k ^ #P.parts)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconst : ∑ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ #P.parts = j), k ^ #P.parts =
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ #P.parts = j), k ^ j :=
    Finset.sum_congr rfl fun P hP ↦ by rw [(Finset.mem_filter.mp hP).2]
  rw [hconst, Finset.sum_const, smul_eq_mul, Finpartition.card_filter_card_parts_eq, mul_comm]

/-- Derivative recurrence via Touchard polynomials:
$\mathcal{GB}_{n+1}^{(k)} = k \left(T_n(k) + T_n'(k)\right)$. -/
theorem generalMixedBell_succ_deriv (R : Type*) [CommRing R] (n k : ℕ) :
    (generalMixedBell (n + 1) k : R) =
      (k : R) * ((Polynomial.touchardPoly R n).eval (k : R) +
        (Polynomial.derivative (Polynomial.touchardPoly R n)).eval (k : R)) := by
  rw [generalMixedBell_eq_eval_touchardPoly, Polynomial.touchardPoly_succ,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add]

/-! ### 3. Distinguished-block partitions and mixed Bell numbers of order `k` -/

/-- Number $D(n, k) = \sum_{r=0}^{n} \binom{r}{k} \genfrac{\{}{\}}{0pt}{}{n}{r}$ of set partitions
of an $n$-element set with $k$ distinguished (unordered) blocks. -/
@[expose] def distinguishedPartitionCount (n k : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (n + 1), r.choose k * n.stirlingSecond r

/-- Definitional unfolding of `distinguishedPartitionCount`. -/
theorem distinguishedPartitionCount_def (n k : ℕ) :
    distinguishedPartitionCount n k =
      ∑ r ∈ Finset.range (n + 1), r.choose k * n.stirlingSecond r :=
  rfl

theorem distinguishedPartitionCount_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    distinguishedPartitionCount n k = 0 := by
  rw [distinguishedPartitionCount_def]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  have hrlt : r < k := (Finset.mem_range.mp hr).trans_le h
  rw [Nat.choose_eq_zero_of_lt hrlt, zero_mul]

@[simp]
theorem distinguishedPartitionCount_zero_right (n : ℕ) :
    distinguishedPartitionCount n 0 = n.bell := by
  simp [distinguishedPartitionCount_def, Nat.bell_eq_sum_stirlingSecond]

@[simp]
theorem distinguishedPartitionCount_self (n : ℕ) :
    distinguishedPartitionCount n n = 1 := by
  rw [distinguishedPartitionCount_def, Finset.sum_range_succ, Nat.choose_self,
    Nat.stirlingSecond_self, one_mul]
  have hzero : ∑ r ∈ Finset.range n, r.choose n * n.stirlingSecond r = 0 :=
    Finset.sum_eq_zero fun r hr ↦
      by rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hr), zero_mul]
  rw [hzero, zero_add]

theorem stirlingSecond_le_distinguishedPartitionCount (n k : ℕ) :
    n.stirlingSecond k ≤ distinguishedPartitionCount n k := by
  by_cases hk : k ≤ n
  · rw [distinguishedPartitionCount_def]
    have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    have hle := Finset.single_le_sum (f := fun r ↦ r.choose k * n.stirlingSecond r)
      (fun r _ ↦ Nat.zero_le _) hmem
    simpa [Nat.choose_self] using hle
  · rw [Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_of_not_ge hk)]
    exact Nat.zero_le _

/-- Mixed Bell number of order `k`, $\mathcal{MB}_{n,k} = \sum_{m=1}^{n} \mathcal{S}(n; (m, 1^k))$
(requiring at least one unlabeled block $m \ge 1$). -/
@[expose] def mixedBellOrder (n k : ℕ) : ℕ :=
  ∑ m ∈ Finset.Icc 1 n, mixedStirlingSecond n m k

/-- Definitional unfolding of `mixedBellOrder`. -/
theorem mixedBellOrder_def (n k : ℕ) :
    mixedBellOrder n k = ∑ m ∈ Finset.Icc 1 n, mixedStirlingSecond n m k :=
  rfl

/-- Extended mixed Bell number of order `k`, $\widehat{\mathcal{MB}}_{n,k} = \sum_{m=0}^{n}
\mathcal{S}(n; (m, 1^k))$ (including $m = 0$). -/
@[expose] def extMixedBellOrder (n k : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (n + 1), mixedStirlingSecond n m k

/-- Definitional unfolding of `extMixedBellOrder`. -/
theorem extMixedBellOrder_def (n k : ℕ) :
    extMixedBellOrder n k = ∑ m ∈ Finset.range (n + 1), mixedStirlingSecond n m k :=
  rfl

theorem mixedBellOrder_add_factorial_mul_stirlingSecond (n k : ℕ) :
    mixedBellOrder n k + k.factorial * n.stirlingSecond k = extMixedBellOrder n k := by
  rw [mixedBellOrder_def, extMixedBellOrder_def, Finset.sum_range_succ',
    mixedStirlingSecond_zero_middle]
  refine congrArg (· + k.factorial * n.stirlingSecond k) ?_
  refine Finset.sum_bij (fun m _ ↦ m - 1) ?_ ?_ ?_ ?_
  · intro m hm; simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
  · intro m₁ hm₁ m₂ hm₂ h; simp only [Finset.mem_Icc] at hm₁ hm₂; omega
  · intro a ha
    simp only [Finset.mem_range, Finset.mem_Icc] at ha ⊢
    exact ⟨a + 1, by omega, by omega⟩
  · intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [show m - 1 + 1 = m by omega]

theorem extMixedBellOrder_eq_sum_choose_mul_stirlingSecond (n k : ℕ) :
    extMixedBellOrder n k =
      k.factorial * ∑ j ∈ Finset.range (n + 1), j.choose k * n.stirlingSecond j := by
  rw [extMixedBellOrder_def, Finset.mul_sum]
  by_cases hkn : k ≤ n
  · have hsum1 : ∑ m ∈ Finset.range (n + 1), mixedStirlingSecond n m k =
        ∑ j ∈ Finset.Icc k n, k.factorial * (j.choose k * n.stirlingSecond j) := by
      have hsplit : Finset.range (n + 1) =
          Finset.Icc 0 (n - k) ∪ Finset.Icc (n - k + 1) n := by
        ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.Icc 0 (n - k)) (Finset.Icc (n - k + 1) n) :=
        Finset.disjoint_left.mpr fun m h1 h2 ↦ by
          simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hzero : ∑ m ∈ Finset.Icc (n - k + 1) n, mixedStirlingSecond n m k = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by
          simp only [Finset.mem_Icc] at hm
          exact mixedStirlingSecond_eq_zero_of_lt (by omega)
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun m _ ↦ m + k) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
      · intro m₁ _ m₂ _ h; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; exact ⟨j - k, by omega, by omega⟩
      · intro m _; rw [mixedStirlingSecond_def, mul_assoc]
    have hsum2 : ∑ j ∈ Finset.range (n + 1), k.factorial * (j.choose k * n.stirlingSecond j) =
        ∑ j ∈ Finset.Icc k n, k.factorial * (j.choose k * n.stirlingSecond j) := by
      have hsplit : Finset.range (n + 1) = Finset.range k ∪ Finset.Icc k n := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.range k) (Finset.Icc k n) :=
        Finset.disjoint_left.mpr fun j h1 h2 ↦ by
          simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hzero : ∑ j ∈ Finset.range k, k.factorial * (j.choose k * n.stirlingSecond j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj), zero_mul, mul_zero]
      rw [hzero, zero_add]
    rw [hsum1, hsum2]
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    have h1 : ∑ m ∈ Finset.range (n + 1), mixedStirlingSecond n m k = 0 :=
      Finset.sum_eq_zero fun m _ ↦ mixedStirlingSecond_eq_zero_of_lt (by omega)
    have h2 : ∑ j ∈ Finset.range (n + 1), k.factorial * (j.choose k * n.stirlingSecond j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Nat.choose_eq_zero_of_lt ((Finset.mem_range.mp hj).trans_le (by omega)), zero_mul,
          mul_zero]
    rw [h1, h2]

theorem extMixedBellOrder_eq_factorial_mul_distinguished (n k : ℕ) :
    extMixedBellOrder n k = k.factorial * distinguishedPartitionCount n k := by
  rw [extMixedBellOrder_eq_sum_choose_mul_stirlingSecond, distinguishedPartitionCount_def]

theorem mixedBellOrder_eq_factorial_mul_sub (n k : ℕ) :
    mixedBellOrder n k = k.factorial * (distinguishedPartitionCount n k - n.stirlingSecond k) := by
  have h := mixedBellOrder_add_factorial_mul_stirlingSecond n k
  rw [extMixedBellOrder_eq_factorial_mul_distinguished] at h
  have hle := stirlingSecond_le_distinguishedPartitionCount n k
  zify [hle] at h ⊢
  linarith

@[simp]
theorem mixedBellOrder_zero_left (k : ℕ) : mixedBellOrder 0 k = 0 := by
  simp [mixedBellOrder_def]

theorem extMixedBellOrder_zero_zero : extMixedBellOrder 0 0 = 1 := by
  simp [extMixedBellOrder_def]

@[simp]
theorem extMixedBellOrder_zero_succ (k : ℕ) : extMixedBellOrder 0 (k + 1) = 0 := by
  simp [extMixedBellOrder_def]

theorem mixedBellOrder_eq_zero_of_le {n k : ℕ} (h : n ≤ k) : mixedBellOrder n k = 0 := by
  rw [mixedBellOrder_def]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  exact mixedStirlingSecond_eq_zero_of_lt (by omega)

theorem extMixedBellOrder_eq_zero_of_lt {n k : ℕ} (h : n < k) : extMixedBellOrder n k = 0 := by
  rw [extMixedBellOrder_eq_factorial_mul_distinguished,
    distinguishedPartitionCount_eq_zero_of_lt h, mul_zero]

@[simp]
theorem extMixedBellOrder_zero_right (n : ℕ) : extMixedBellOrder n 0 = n.bell := by
  simp [extMixedBellOrder_eq_factorial_mul_distinguished]

theorem mixedBellOrder_zero_right {n : ℕ} (hn : 1 ≤ n) : mixedBellOrder n 0 = n.bell := by
  have h := mixedBellOrder_add_factorial_mul_stirlingSecond n 0
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using h

@[simp]
theorem extMixedBellOrder_self (n : ℕ) : extMixedBellOrder n n = n.factorial := by
  simp [extMixedBellOrder_eq_factorial_mul_distinguished]

/-- Combinatorial interpretation of $D(|s|, k)$: it counts set partitions `P` of `s` together
with a distinguished `k`-element subset `T ⊆ P.parts`. -/
theorem card_finpartition_distinguished {α : Type*} [DecidableEq α] (s : Finset α) (k : ℕ) :
    Fintype.card ((P : Finpartition s) × ↥(P.parts.powersetCard k)) =
      distinguishedPartitionCount (#s) k := by
  classical
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_coe, Finset.card_powersetCard]
  have hmaps : ∀ P ∈ (Finset.univ : Finset (Finpartition s)),
      #P.parts ∈ Finset.range (#s + 1) := by
    intro P _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le P.card_parts_le_card)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun P ↦ (#P.parts).choose k),
    distinguishedPartitionCount_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hconst : ∑ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ #P.parts = r),
      (#P.parts).choose k =
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ #P.parts = r), r.choose k :=
    Finset.sum_congr rfl fun P hP ↦ by rw [(Finset.mem_filter.mp hP).2]
  rw [hconst, Finset.sum_const, smul_eq_mul, Finpartition.card_filter_card_parts_eq, mul_comm]

/-- Combinatorial interpretation of $\mathcal{MB}_{|s|,k}$: it counts partitions `P` of `s` with
an injective labeling of `k` blocks and at least one remaining unlabeled block (`k < #P.parts`). -/
theorem card_finpartition_labeled_nonempty_unlabeled {α : Type*} [DecidableEq α] (s : Finset α)
    (k : ℕ) :
    Fintype.card { p : (P : Finpartition s) × (Fin k ↪ P.parts) // k < #p.1.parts } =
      mixedBellOrder (#s) k := by
  classical
  rw [Fintype.card_subtype,
    show Finset.univ.filter (fun p : (P : Finpartition s) × (Fin k ↪ P.parts) ↦ k < #p.1.parts) =
      (Finset.univ.filter fun P : Finpartition s ↦ k < #P.parts).sigma
        (fun P ↦ (Finset.univ : Finset (Fin k ↪ P.parts))) by
      ext ⟨P, f⟩; simp,
    Finset.card_sigma]
  have hterm : ∀ P : Finpartition s,
      #(Finset.univ : Finset (Fin k ↪ P.parts)) = (#P.parts).choose k * k.factorial := by
    intro P
    rw [Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin,
      Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  simp_rw [hterm]
  have hmaps : ∀ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ k < #P.parts),
      #P.parts ∈ Finset.Icc (k + 1) (#s) := by
    intro P hP
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hP).2, P.card_parts_le_card⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun P ↦ (#P.parts).choose k * k.factorial)]
  have hrhs : mixedBellOrder (#s) k =
      ∑ r ∈ Finset.Icc (k + 1) (#s), r.choose k * k.factorial * (#s).stirlingSecond r := by
    rw [mixedBellOrder_def]
    by_cases hkn : k + 1 ≤ #s
    · have htrunc : ∑ m ∈ Finset.Icc 1 (#s), mixedStirlingSecond (#s) m k =
          ∑ m ∈ Finset.Icc 1 (#s - k), mixedStirlingSecond (#s) m k := by
        have hsp : Finset.Icc 1 (#s) = Finset.Icc 1 (#s - k) ∪ Finset.Icc (#s - k + 1) (#s) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdj : Disjoint (Finset.Icc 1 (#s - k)) (Finset.Icc (#s - k + 1) (#s)) :=
          Finset.disjoint_left.mpr fun m h1 h2 ↦ by
            simp only [Finset.mem_Icc] at h1 h2; omega
        rw [hsp, Finset.sum_union hdj]
        have hzero : ∑ m ∈ Finset.Icc (#s - k + 1) (#s), mixedStirlingSecond (#s) m k = 0 :=
          Finset.sum_eq_zero fun m hm ↦ by
            simp only [Finset.mem_Icc] at hm
            exact mixedStirlingSecond_eq_zero_of_lt (by omega)
        rw [hzero, add_zero]
      rw [htrunc]
      refine Finset.sum_bij (fun m _ ↦ m + k) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
      · intro m₁ _ m₂ _ h; omega
      · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; exact ⟨r - k, by omega, by omega⟩
      · intro m _; rw [mixedStirlingSecond_def, mul_comm k.factorial]
    · have h1 : Finset.Icc (k + 1) (#s) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [h1, Finset.sum_empty]
      exact Finset.sum_eq_zero fun m hm ↦ by
        simp only [Finset.mem_Icc] at hm
        have hsk : #s ≤ k := by omega
        exact mixedStirlingSecond_eq_zero_of_lt (by omega)
  rw [hrhs]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hfilt : (Finset.univ.filter fun P : Finpartition s ↦ k < #P.parts).filter
      (fun P ↦ #P.parts = r) = Finset.univ.filter (fun P : Finpartition s ↦ #P.parts = r) := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hkr : k < r := (Finset.mem_Icc.mp hr).1
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩
  rw [hfilt]
  have hconst : ∑ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ #P.parts = r),
      (#P.parts).choose k * k.factorial =
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ #P.parts = r),
        r.choose k * k.factorial :=
    Finset.sum_congr rfl fun P hP ↦ by rw [(Finset.mem_filter.mp hP).2]
  rw [hconst, Finset.sum_const, smul_eq_mul, Finpartition.card_filter_card_parts_eq, mul_comm]

/-! ### 4. Total mixed Bell numbers $\mathcal{TB}_n$ and weights $W_r$ -/

/-- Mixed-to-total Stirling weight $W_r = \sum_{k=1}^{r-1} \binom{r}{k} k!$. -/
@[expose] def tbWeight (r : ℕ) : ℕ :=
  ∑ k ∈ Finset.Ico 1 r, r.choose k * k.factorial

/-- Definitional unfolding of `tbWeight`. -/
theorem tbWeight_def (r : ℕ) :
    tbWeight r = ∑ k ∈ Finset.Ico 1 r, r.choose k * k.factorial :=
  rfl

@[simp]
theorem tbWeight_zero : tbWeight 0 = 0 := by
  simp [tbWeight_def]

@[simp]
theorem tbWeight_one : tbWeight 1 = 0 := by
  simp [tbWeight_def]

/-- Factorial-reciprocal form of `tbWeight`:
$W_r = r! \sum_{j=1}^{r-1} \frac{1}{j!}$ over $\mathbb{Q}$. -/
theorem tbWeight_eq_sum_inv_factorial (r : ℕ) :
    (tbWeight r : ℚ) = (r.factorial : ℚ) * ∑ j ∈ Finset.Ico 1 r, (j.factorial : ℚ)⁻¹ := by
  rw [tbWeight_def, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_bij (fun k _ ↦ r - k) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
  · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
  · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; exact ⟨r - j, by omega, by omega⟩
  · intro k hk
    have hkr : k ≤ r := (Finset.mem_Ico.mp hk).2.le
    have hfac := Nat.choose_mul_factorial_mul_factorial hkr
    have hpos : ((r - k).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - k))
    have hq : (r.choose k : ℚ) * (k.factorial : ℚ) * ((r - k).factorial : ℚ) =
        (r.factorial : ℚ) := by
      exact_mod_cast hfac
    push_cast
    field_simp [hpos]
    exact hq

/-- Total mixed Bell number $\mathcal{TB}_n = \sum_{k=1}^{n} \mathcal{MB}_{n,k}$. -/
@[expose] def totalMixedBell (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, mixedBellOrder n k

/-- Definitional unfolding of `totalMixedBell`. -/
theorem totalMixedBell_def (n : ℕ) :
    totalMixedBell n = ∑ k ∈ Finset.Icc 1 n, mixedBellOrder n k :=
  rfl

@[simp]
theorem totalMixedBell_zero : totalMixedBell 0 = 0 := by
  simp [totalMixedBell_def]

@[simp]
theorem totalMixedBell_one : totalMixedBell 1 = 0 := by
  simp [totalMixedBell_def, mixedBellOrder_eq_zero_of_le]

/-- Stirling-weight representation of `totalMixedBell`:
$\mathcal{TB}_n = \sum_{r=2}^{n} \genfrac{\{}{\}}{0pt}{}{n}{r} W_r$. -/
theorem totalMixedBell_eq_sum_stirlingSecond_mul_tbWeight (n : ℕ) :
    totalMixedBell n = ∑ r ∈ Finset.Icc 2 n, n.stirlingSecond r * tbWeight r := by
  rw [totalMixedBell_def]
  simp_rw [mixedBellOrder_def, tbWeight_def, Finset.mul_sum]
  have h1 : ∀ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 n, mixedStirlingSecond n m k =
      ∑ m ∈ Finset.Icc 1 n, if m + k ≤ n then mixedStirlingSecond n m k else 0 := by
    intro k _
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs with h
    · rfl
    · exact mixedStirlingSecond_eq_zero_of_lt (Nat.lt_of_not_ge h)
  rw [Finset.sum_congr rfl h1]
  let S := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p ↦ p.1 + p.2 ≤ n)
  let T := (Finset.Icc 2 n).sigma fun r ↦ Finset.Ico 1 r
  have hlhs : ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 n,
        (if m + k ≤ n then mixedStirlingSecond n m k else 0) =
      ∑ p ∈ S, mixedStirlingSecond n p.2 p.1 := by
    dsimp only [S]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [add_comm]
  have hrhs : ∑ r ∈ Finset.Icc 2 n, ∑ k ∈ Finset.Ico 1 r,
        n.stirlingSecond r * (r.choose k * k.factorial) =
      ∑ q ∈ T, n.stirlingSecond q.1 * (q.1.choose q.2 * q.2.factorial) := by
    dsimp only [T]
    rw [Finset.sum_sigma]
  rw [hlhs, hrhs]
  refine Finset.sum_bij (fun p _ ↦ (⟨p.1 + p.2, p.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [S, T, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_sigma,
      Finset.mem_Ico] at hp ⊢
    omega
  · intro p₁ _ p₂ _ h
    have h1 : p₁.1 + p₁.2 = p₂.1 + p₂.2 := congrArg Sigma.fst h
    have h2 : p₁.1 = p₂.1 := by
      have := congrArg Sigma.snd h
      simpa using this
    exact Prod.ext h2 (by omega)
  · intro q hq
    simp only [S, T, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ico, Finset.mem_filter,
      Finset.mem_product] at hq ⊢
    refine ⟨(q.2, q.1 - q.2), ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, ?_⟩
    have hfst : q.2 + (q.1 - q.2) = q.1 := by omega
    exact Sigma.ext hfst (heq_of_eq rfl)
  · intro p _
    rw [mixedStirlingSecond_def, add_comm p.2 p.1]
    ring

/-- Distinguished-block expansion of `totalMixedBell`:
$\mathcal{TB}_n = \sum_{k=1}^{n-1} k! \bigl(D(n, k) - \genfrac{\{}{\}}{0pt}{}{n}{k}\bigr)$. -/
theorem totalMixedBell_eq_sum_Ico_distinguished (n : ℕ) :
    totalMixedBell n =
      ∑ k ∈ Finset.Ico 1 n,
        k.factorial * (distinguishedPartitionCount n k - n.stirlingSecond k) := by
  rw [totalMixedBell_def]
  have hsplit : Finset.Icc 1 n = (Finset.Ico 1 n) ∪ (if 1 ≤ n then {n} else ∅) := by
    ext k
    split_ifs with hn <;> simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico,
      Finset.mem_singleton, Finset.notMem_empty, or_false] <;> omega
  have hdisj : Disjoint (Finset.Ico 1 n) (if 1 ≤ n then {n} else ∅) := by
    split_ifs <;> simp
  rw [hsplit, Finset.sum_union hdisj]
  have htail : ∑ k ∈ (if 1 ≤ n then {n} else ∅), mixedBellOrder n k = 0 := by
    split_ifs
    · simp [mixedBellOrder_eq_zero_of_le]
    · simp
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ mixedBellOrder_eq_factorial_mul_sub n k

/-! ### 5. Mixed Fubini numbers $\mathcal{MF}_{n,m}$ and total mixed Fubini numbers -/

/-- Mixed Fubini number of type `(n, m)`,
$\mathcal{MF}_{n,m} = \sum_{k=0}^{n-m} \mathcal{S}(n; (m, 1^k))$ (`def:mixed-fubini`; also
equals $\mathcal{F}_n$ at $m = 0$ and $0$ when $n < m$). -/
@[expose] def mixedFubini (n m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n - m + 1), mixedStirlingSecond n m k

/-- Definitional unfolding of `mixedFubini`. -/
theorem mixedFubini_def (n m : ℕ) :
    mixedFubini n m = ∑ k ∈ Finset.range (n - m + 1), mixedStirlingSecond n m k :=
  rfl

theorem mixedFubini_eq_zero_of_lt {n m : ℕ} (h : n < m) : mixedFubini n m = 0 := by
  rw [mixedFubini_def, Nat.sub_eq_zero_of_le h.le, zero_add, Finset.sum_range_one]
  exact mixedStirlingSecond_eq_zero_of_lt (by omega)

@[simp]
theorem mixedFubini_self (n : ℕ) : mixedFubini n n = 1 := by
  rw [mixedFubini_def, Nat.sub_self, zero_add, Finset.sum_range_one, mixedStirlingSecond_def]
  simp [Nat.stirlingSecond_self]

/-- Zero-unlabeled-block boundary of `mixedFubini`: $\mathcal{MF}_{n,0} = \mathcal{F}_n$. -/
@[simp]
theorem mixedFubini_zero_right (n : ℕ) : mixedFubini n 0 = Nat.orderedBell n := by
  rw [mixedFubini_def, Nat.sub_zero, Nat.orderedBell_eq_sum_factorial_mul_stirlingSecond]
  refine Finset.sum_congr rfl fun k _ ↦ mixedStirlingSecond_zero_middle n k

/-- Closed-form binomial-Stirling expansion of `mixedFubini` in `ℕ`:
$\mathcal{MF}_{n,m} = \sum_{j=m}^{n} \binom{j}{m} (j - m)! \genfrac{\{}{\}}{0pt}{}{n}{j}$. -/
theorem mixedFubini_eq_sum_Icc (n m : ℕ) :
    mixedFubini n m =
      ∑ j ∈ Finset.Icc m n, j.choose m * (j - m).factorial * n.stirlingSecond j := by
  rw [mixedFubini_def]
  by_cases hmn : m ≤ n
  · refine Finset.sum_bij (fun k _ ↦ m + k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ _ k₂ _ h; omega
    · intro j hj
      simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢
      exact ⟨j - m, by omega, by omega⟩
    · intro k _
      rw [mixedStirlingSecond_def, Nat.add_sub_cancel_left, Nat.choose_symm_add,
        mul_comm k.factorial, mul_assoc]
  · have hlt : n < m := Nat.lt_of_not_ge hmn
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, Nat.sub_eq_zero_of_le hlt.le, zero_add,
      Finset.sum_range_one, mixedStirlingSecond_eq_zero_of_lt (by omega)]

/-- Cleared-factorial form of `mixedFubini`:
$m! \, \mathcal{MF}_{n,m} = \sum_{j=m}^{n} j! \genfrac{\{}{\}}{0pt}{}{n}{j}$. -/
theorem factorial_mul_mixedFubini_eq_sum_Icc (n m : ℕ) :
    m.factorial * mixedFubini n m =
      ∑ j ∈ Finset.Icc m n, j.factorial * n.stirlingSecond j := by
  rw [mixedFubini_eq_sum_Icc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hmj : m ≤ j := (Finset.mem_Icc.mp hj).1
  have hfac := Nat.choose_mul_factorial_mul_factorial hmj
  linear_combination n.stirlingSecond j * hfac

/-- Combinatorial interpretation (`thm:MF-EGF-symbolic`): $\mathcal{MF}_{|s|, m}$ counts
partitions `P` of `s` equipped with an unordered set `U` of `m` blocks and a linear ordering
`Fin (#P.parts - m) ≃ P.parts \ U` of the remaining blocks. -/
theorem card_finpartition_mixedFubini {α : Type*} [DecidableEq α] (s : Finset α) (m : ℕ) :
    Fintype.card (Σ P : Finpartition s,
      Σ U : ↥(P.parts.powersetCard m),
        (Fin (#P.parts - m) ≃ ↥(P.parts \ U.1))) =
      mixedFubini (#s) m := by
  classical
  rw [Fintype.card_sigma]
  have hpart : ∀ P : Finpartition s,
      Fintype.card (Σ U : ↥(P.parts.powersetCard m), (Fin (#P.parts - m) ≃ ↥(P.parts \ U.1))) =
        (#P.parts).choose m * (#P.parts - m).factorial := by
    intro P
    rw [Fintype.card_sigma]
    have hcard_eq : ∀ U : ↥(P.parts.powersetCard m),
        Fintype.card (Fin (#P.parts - m) ≃ ↥(P.parts \ U.1)) = (#P.parts - m).factorial := by
      intro U
      obtain ⟨hUP, hUm⟩ := Finset.mem_powersetCard.mp U.2
      have hsdiff : #(P.parts \ U.1) = #P.parts - m := by
        rw [Finset.card_sdiff_of_subset hUP, hUm]
      have hcard_sub : Fintype.card ↥(P.parts \ U.1) = #P.parts - m := by
        simpa using hsdiff
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin (#P.parts - m)))
        (Fintype.equivFinOfCardEq hcard_sub)), Fintype.card_perm, Fintype.card_fin]
    simp_rw [hcard_eq, Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_coe,
      Finset.card_powersetCard]
  simp_rw [hpart]
  have hmaps : ∀ P ∈ (Finset.univ : Finset (Finpartition s)),
      #P.parts ∈ Finset.range (#s + 1) := by
    intro P _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le P.card_parts_le_card)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, mixedFubini_eq_sum_Icc]
  have hsplit : Finset.range (#s + 1) = Finset.range (min m (#s + 1)) ∪ Finset.Icc m (#s) := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range (min m (#s + 1))) (Finset.Icc m (#s)) :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hzero : ∑ j ∈ Finset.range (min m (#s + 1)),
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ #P.parts = j),
        (#P.parts).choose m * (#P.parts - m).factorial = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun P hP ↦ ?_
    have hjm : #P.parts < m := by
      rw [(Finset.mem_filter.mp hP).2]
      exact lt_of_lt_of_le (Finset.mem_range.mp hj) (min_le_left _ _)
    rw [Nat.choose_eq_zero_of_lt hjm, zero_mul]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconst : ∑ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ #P.parts = j),
      (#P.parts).choose m * (#P.parts - m).factorial =
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ #P.parts = j),
        j.choose m * (j - m).factorial :=
    Finset.sum_congr rfl fun P hP ↦ by rw [(Finset.mem_filter.mp hP).2]
  rw [hconst, Finset.sum_const, smul_eq_mul, Finpartition.card_filter_card_parts_eq, mul_comm]

/-- Total mixed Fubini number
$\mathcal{MF}_n^{\mathrm{tot}} = \sum_{m=0}^{n} \mathcal{MF}_{n,m}$. -/
@[expose] def totalMixedFubini (n : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (n + 1), mixedFubini n m

/-- Definitional unfolding of `totalMixedFubini`. -/
theorem totalMixedFubini_def (n : ℕ) :
    totalMixedFubini n = ∑ m ∈ Finset.range (n + 1), mixedFubini n m :=
  rfl

/-! ### 6. Initial value checks (Tables 1–3, Table 5, and `rem:MF-global`) -/

/-- Initial values of $\mathcal{GB}_n^{(k)}$ for $n \le 4$ (`tab:GB_polynomials`). -/
theorem generalMixedBell_table1_initial (k : ℕ) :
    generalMixedBell 0 k = 1 ∧
    generalMixedBell 1 k = k ∧
    generalMixedBell 2 k = k ^ 2 + k ∧
    generalMixedBell 3 k = k ^ 3 + 3 * k ^ 2 + k ∧
    generalMixedBell 4 k = k ^ 4 + 6 * k ^ 3 + 7 * k ^ 2 + k := by
  have h21 : Nat.stirlingSecond 2 1 = 1 := by decide
  have h31 : Nat.stirlingSecond 3 1 = 1 := by decide
  have h32 : Nat.stirlingSecond 3 2 = 3 := by decide
  have h41 : Nat.stirlingSecond 4 1 = 1 := by decide
  have h42 : Nat.stirlingSecond 4 2 = 7 := by decide
  have h43 : Nat.stirlingSecond 4 3 = 6 := by decide
  simp only [generalMixedBell_eq_sum_stirlingSecond, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, Nat.stirlingSecond_succ_zero, Nat.stirlingSecond_self,
    h21, h31, h32, h41, h42, h43]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- Boundary discrepancy witness at `(0, 0)`: `mixedBellOrder 0 0 = 0`, whereas the
extended order-`0` mixed Bell number is `extMixedBellOrder 0 0 = 1`. -/
theorem mixedBellOrder_zero_zero_ne_ext :
    mixedBellOrder 0 0 = 0 ∧ extMixedBellOrder 0 0 = 1 ∧
      mixedBellOrder 0 0 ≠ extMixedBellOrder 0 0 := by
  decide

/-- Initial values of $\mathcal{MB}_{n,k}$ for $1 \le n \le 5$ and $0 \le k \le 5$
(`tab:MB-values`). -/
theorem mixedBellOrder_table2_initial :
    mixedBellOrder 1 0 = 1 ∧ mixedBellOrder 1 1 = 0 ∧
    mixedBellOrder 2 0 = 2 ∧ mixedBellOrder 2 1 = 2 ∧ mixedBellOrder 2 2 = 0 ∧
    mixedBellOrder 3 0 = 5 ∧ mixedBellOrder 3 1 = 9 ∧ mixedBellOrder 3 2 = 6 ∧
    mixedBellOrder 4 0 = 15 ∧ mixedBellOrder 4 1 = 36 ∧ mixedBellOrder 4 2 = 48 ∧
      mixedBellOrder 4 3 = 24 ∧
    mixedBellOrder 5 0 = 52 ∧ mixedBellOrder 5 1 = 150 ∧ mixedBellOrder 5 2 = 290 ∧
      mixedBellOrder 5 3 = 300 ∧ mixedBellOrder 5 4 = 120 := by
  decide

/-- Initial values of $\mathcal{TB}_n$ for $n \le 6$. -/
theorem totalMixedBell_table3_initial :
    totalMixedBell 0 = 0 ∧ totalMixedBell 1 = 0 ∧ totalMixedBell 2 = 2 ∧
      totalMixedBell 3 = 15 ∧ totalMixedBell 4 = 108 ∧ totalMixedBell 5 = 860 ∧
      totalMixedBell 6 = 7783 := by
  decide

/-- Initial values of $\mathcal{MF}_{n,m}$ for $1 \le m \le n \le 5$. -/
theorem mixedFubini_table5_initial :
    mixedFubini 1 1 = 1 ∧
    mixedFubini 2 1 = 3 ∧ mixedFubini 2 2 = 1 ∧
    mixedFubini 3 1 = 13 ∧ mixedFubini 3 2 = 6 ∧ mixedFubini 3 3 = 1 ∧
    mixedFubini 4 1 = 75 ∧ mixedFubini 4 2 = 37 ∧ mixedFubini 4 3 = 10 ∧ mixedFubini 4 4 = 1 ∧
    mixedFubini 5 1 = 541 ∧ mixedFubini 5 2 = 270 ∧ mixedFubini 5 3 = 85 ∧
      mixedFubini 5 4 = 15 ∧ mixedFubini 5 5 = 1 := by
  decide

/-- Separation check at `n = 2`: $\mathcal{MF}_2^{\mathrm{tot}} = 7 \neq 10$
(where `10` is $F_2(2) = 2! [x^2] (3 - 2 e^x)^{-1}$ at $n = 2$). -/
theorem totalMixedFubini_two_ne_ten :
    totalMixedFubini 2 = 7 ∧ totalMixedFubini 2 ≠ 10 := by
  decide

/-- Summary table discrepancy witnesses: $\mathcal{S}(2; (0, 1^2)) = 2 \neq 1 =
\genfrac{\{}{\}}{0pt}{}{2}{2}$, $\mathcal{MB}_{0,1} + 1 = 1 \neq 0 = B_1 - B_0$, and replacing
$\genfrac{\{}{\}}{0pt}{}{4}{r}$ by $\binom{4}{r}$ in the `tbWeight` sum gives `88 ≠ 108`. -/
theorem tableFT_summary_discrepancies :
    (mixedStirlingSecond 2 0 2 = 2 ∧ mixedStirlingSecond 2 0 2 ≠ Nat.stirlingSecond 2 2) ∧
    (mixedBellOrder 0 1 + 1 = 1 ∧ (1 : ℕ).bell - (0 : ℕ).bell = 0 ∧
      mixedBellOrder 0 1 + 1 ≠ (1 : ℕ).bell - (0 : ℕ).bell) ∧
    ((totalMixedBell 4 : ℚ) = 108 ∧
      (∑ r ∈ Finset.Icc 2 4,
        ((4 : ℕ).choose r : ℚ) * (r.factorial : ℚ) *
          ∑ j ∈ Finset.Ico 1 r, (j.factorial : ℚ)⁻¹) = 88 ∧
      (totalMixedBell 4 : ℚ) ≠
        ∑ r ∈ Finset.Icc 2 4,
          ((4 : ℕ).choose r : ℚ) * (r.factorial : ℚ) *
            ∑ j ∈ Finset.Ico 1 r, (j.factorial : ℚ)⁻¹) := by
  have hrow2 : mixedStirlingSecond 2 0 2 = 2 ∧
      mixedStirlingSecond 2 0 2 ≠ Nat.stirlingSecond 2 2 := by decide
  have hrow4 : mixedBellOrder 0 1 + 1 = 1 ∧ (1 : ℕ).bell - (0 : ℕ).bell = 0 ∧
      mixedBellOrder 0 1 + 1 ≠ (1 : ℕ).bell - (0 : ℕ).bell := by
    rw [Nat.bell_one, Nat.bell_zero]; decide
  have htb4 : (totalMixedBell 4 : ℚ) = 108 := by
    exact_mod_cast totalMixedBell_table3_initial.2.2.2.2.1
  have hrow6_nat : ∑ r ∈ Finset.Icc 2 4, (4 : ℕ).choose r * tbWeight r = 88 := by decide
  have hrow6_q :
      (∑ r ∈ Finset.Icc 2 4,
        ((4 : ℕ).choose r : ℚ) * (r.factorial : ℚ) *
          ∑ j ∈ Finset.Ico 1 r, (j.factorial : ℚ)⁻¹) = 88 := by
    have hq : ∀ r : ℕ,
        ((4 : ℕ).choose r : ℚ) * (r.factorial : ℚ) *
          ∑ j ∈ Finset.Ico 1 r, (j.factorial : ℚ)⁻¹ =
          ((4 : ℕ).choose r * tbWeight r : ℕ) := fun r ↦ by
      rw [mul_assoc, ← tbWeight_eq_sum_inv_factorial, Nat.cast_mul]
    simp_rw [hq, ← Nat.cast_sum, hrow6_nat]; rfl
  exact ⟨hrow2, hrow4, htb4, hrow6_q, fun h ↦ by linarith⟩

end Papers.arxiv_2608_30097
end
