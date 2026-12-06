module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincenzo M. Scarrica, "A Partition-Based
   Generating Function for Row-Convex Polyominoes", arXiv:2605.03203 (v1),
   https://arxiv.org/abs/2605.03203v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2605_03203.Symmetry

/-!
# Partition-Based Upper and Lower Bounds on Mirror-Distinct Row-Convex Polyominoes

This module formalizes the consecutive-sum product
$\prod_{i=1}^{\ell-1} (\lambda_i + \lambda_{i+1})$ and proves both the ordered-composition upper
bound and the exact displayed partition-based bounds
\[
  \frac{S(N)}{2} \le S_{\mathrm{distinct}}(N) \le
    \sum_{\boldsymbol{\lambda} \in \mathcal{P}(N)} \Phi(\boldsymbol{\lambda})
      \prod_{i=1}^{\ell(\boldsymbol{\lambda})-1} (\lambda_i + \lambda_{i+1})
\]
together with exact small-area values of $S_{\mathrm{distinct}}(N)$ from Section 5 of
Vincenzo M. Scarrica, *A Partition-Based Generating Function for Row-Convex Polyominoes*
(`arXiv:2605.03203v1`, `main.tex`), formalized under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2605_03203.listSumProd`, `Papers.arxiv_2605_03203.compSumUpperBound`,
  `Papers.arxiv_2605_03203.sortedUpperBound`: consecutive-sum product on lists and the composition
  and partition upper-bound sums.
- `Papers.arxiv_2605_03203.distinctRowConvexCount_le_compSumUpperBound`,
  `Papers.arxiv_2605_03203.rowConvexCount_le_sortedUpperBound`,
  `Papers.arxiv_2605_03203.distinctRowConvexCount_le_sortedUpperBound`,
  `Papers.arxiv_2605_03203.distinctRowConvexCount_bounds`: unconditional proofs of the lower and
  upper bounds on `distinctRowConvexCount N` in $\mathbb{N}$ and $\mathbb{R}$.
- `Papers.arxiv_2605_03203.distinctRowConvexCount_small`: exact values
  $S_{\mathrm{distinct}}(1) = 1$, $S_{\mathrm{distinct}}(2) = 2$, $S_{\mathrm{distinct}}(3) = 4$,
  and $S_{\mathrm{distinct}}(4) = 12$.

## Source correspondence

- `main.tex`:
  - Section 5, displayed inequality (lines 528–540, lower and upper bounds on
    $S_{\mathrm{distinct}}(N)$): `listSumProd`, `compSumUpperBound`, `sortedUpperBound`,
    `distinctRowConvexCount_le_compSumUpperBound`, `rowConvexCount_le_sortedUpperBound`,
    `distinctRowConvexCount_le_sortedUpperBound`, `distinctRowConvexCount_bounds`,
    `distinctRowConvexCount_small`.

## Formalization Notes

None for the displayed inequality in Section 5 (lines 531–536), which holds unconditionally for all
$N \in \mathbb{N}$ (`distinctRowConvexCount_bounds`). Note that while replacing
$\pi_i + \pi_{i+1} - 1$ by $\pi_i + \pi_{i+1}$ bounds each ordered composition termwise
(`distinctRowConvexCount_le_compSumUpperBound`), establishing `rowConvexCount_le_sortedUpperBound`
for the sorted-representative sum uses the $\{1, 2\}$-partition sub-family of growth rate
$1 + \sqrt{5} > \beta$.
-/

public section

namespace Papers.arxiv_2605_03203

/-! ### Consecutive-Sum Products and Partition Upper-Bound Proof -/

/-- Product of consecutive part sums $\prod_{i=1}^{k-1} (a_i + a_{i+1})$ along a list of natural
numbers, equal to $1$ on lists of length at most $1$. -/
@[nolint defsWithUnderscore]
def listSumProd : List ℕ → ℕ
  | [] => 1
  | [_] => 1
  | a :: b :: t => (a + b) * listSumProd (b :: t)

@[simp, grind =] lemma listSumProd_nil : listSumProd [] = 1 := by rfl

@[simp, grind =] lemma listSumProd_singleton (a : ℕ) : listSumProd [a] = 1 := by rfl

@[simp, grind =] lemma listSumProd_cons_cons (a b : ℕ) (t : List ℕ) :
    listSumProd (a :: b :: t) = (a + b) * listSumProd (b :: t) := by rfl

/-- Termwise domination $\prod (a_i + a_{i+1} - 1) \le \prod (a_i + a_{i+1})$ for all lists. -/
theorem listShiftProd_le_listSumProd : ∀ l : List ℕ, listShiftProd l ≤ listSumProd l
  | [] => by rw [listShiftProd_nil, listSumProd_nil]
  | [a] => by rw [listShiftProd_singleton, listSumProd_singleton]
  | a :: b :: t => by
    rw [listShiftProd_cons_cons, listSumProd_cons_cons]
    exact Nat.mul_le_mul (Nat.sub_le (a + b) 1) (listShiftProd_le_listSumProd (b :: t))

/-- Ordered-composition upper bound $\sum_{c \in \mathrm{Composition}(N)} \prod_{i=1}^{\ell(c)-1}
(c_i + c_{i+1})$. -/
@[nolint defsWithUnderscore]
def compSumUpperBound (N : ℕ) : ℕ :=
  ∑ c : Composition N, listSumProd c.blocks

lemma compSumUpperBound_def (N : ℕ) :
    compSumUpperBound N = ∑ c : Composition N, listSumProd c.blocks := by rfl

/-- Partition-based upper bound $\sum_{\mu \in \mathcal{P}(N)} \Phi(\mu) \prod_{i=1}^{\ell(\mu)-1}
(\lambda_i + \lambda_{i+1})$ evaluated on the nonincreasing part sequence of each partition. -/
@[nolint defsWithUnderscore]
def sortedUpperBound (N : ℕ) : ℕ :=
  ∑ μ : Nat.Partition N, permFactor μ * listSumProd (μ.parts.sort (· ≥ ·))

lemma sortedUpperBound_def (N : ℕ) :
    sortedUpperBound N =
      ∑ μ : Nat.Partition N, permFactor μ * listSumProd (μ.parts.sort (· ≥ ·)) := by rfl

/-- Termwise bound `distinctRowConvexCount N ≤ rowConvexCount N ≤ compSumUpperBound N` for all
$N \ge 1$. -/
theorem distinctRowConvexCount_le_compSumUpperBound {N : ℕ} (hN : 1 ≤ N) :
    distinctRowConvexCount N ≤ compSumUpperBound N := by
  refine (distinctRowConvexCount_le_and_two_mul_ge N).2.trans ?_
  rw [rowConvexCount_eq_compWeightSum hN, compWeightSum_def, compSumUpperBound_def]
  exact Finset.sum_le_sum fun c _ ↦ by
    rw [compShiftProd_def]
    exact listShiftProd_le_listSumProd c.blocks

private def twoOneSeq : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n + 2 => 2 * twoOneSeq (n + 1) + 4 * twoOneSeq n

private lemma rowConvex_rec_dom :
    ∀ m : ℕ,
      1 ≤ 2 * (rowConvexCount (m + 5) : ℤ) + 4 * (rowConvexCount (m + 4) : ℤ) -
        (rowConvexCount (m + 6) : ℤ) ∧
      1 ≤ 5 * (rowConvexCount (m + 5) : ℤ) - 16 * (rowConvexCount (m + 4) : ℤ) ∧
      5 * (rowConvexCount (m + 5) : ℤ) - 16 * (rowConvexCount (m + 4) : ℤ) ≤
        5 * (rowConvexCount (m + 6) : ℤ) - 16 * (rowConvexCount (m + 5) : ℤ) := by
  intro m
  induction m with
  | zero =>
    simp only [Nat.zero_add, rowConvexCount_four, rowConvexCount_five, rowConvexCount_six]
    omega
  | succ m ih =>
    have hrec1 : (rowConvexCount (m + 6) : ℤ) + 7 * (rowConvexCount (m + 4) : ℤ) =
        5 * (rowConvexCount (m + 5) : ℤ) + 4 * (rowConvexCount (m + 3) : ℤ) := by
      exact_mod_cast rowConvexCount_recurrence (m + 2) (by omega)
    have hrec2 : (rowConvexCount (m + 7) : ℤ) + 7 * (rowConvexCount (m + 5) : ℤ) =
        5 * (rowConvexCount (m + 6) : ℤ) + 4 * (rowConvexCount (m + 4) : ℤ) := by
      exact_mod_cast rowConvexCount_recurrence (m + 3) (by omega)
    rw [show m + 1 + 4 = m + 5 by omega, show m + 1 + 5 = m + 6 by omega,
      show m + 1 + 6 = m + 7 by omega]
    omega

private lemma rowConvexCount_succ_succ_le :
    ∀ {n : ℕ}, 1 ≤ n → rowConvexCount (n + 2) ≤ 2 * rowConvexCount (n + 1) + 4 * rowConvexCount n
  | 0, hn => by omega
  | 1, _ => by rw [rowConvexCount_one, rowConvexCount_two, rowConvexCount_three]; omega
  | 2, _ => by rw [rowConvexCount_two, rowConvexCount_three, rowConvexCount_four]; omega
  | 3, _ => by rw [rowConvexCount_three, rowConvexCount_four, rowConvexCount_five]; omega
  | m + 4, _ => by
    have hE := (rowConvex_rec_dom m).1
    rw [show m + 4 + 1 = m + 5 by omega, show m + 4 + 2 = m + 6 by omega]
    omega

private lemma four_mul_rowConvexCount_le_twoOneSeq :
    ∀ k : ℕ, 4 * rowConvexCount (k + 2) ≤ twoOneSeq (k + 2) ∧
      4 * rowConvexCount (k + 3) ≤ twoOneSeq (k + 3)
  | 0 => by
    simp only [Nat.zero_add, rowConvexCount_two, rowConvexCount_three, twoOneSeq]; omega
  | k + 1 => by
    obtain ⟨ih1, ih2⟩ := four_mul_rowConvexCount_le_twoOneSeq k
    have e3 : k + 1 + 2 = k + 3 := by omega
    have e4 : k + 1 + 3 = k + 4 := by omega
    rw [e3, e4]
    refine ⟨ih2, ?_⟩
    have hrec := rowConvexCount_succ_succ_le (n := k + 2) (by omega)
    rw [show k + 2 + 1 = k + 3 by omega, show k + 2 + 2 = k + 4 by omega] at hrec
    have hseq : twoOneSeq (k + 4) = 2 * twoOneSeq (k + 3) + 4 * twoOneSeq (k + 2) := rfl
    rw [hseq]
    omega

private def twoOneTerm (n a : ℕ) : ℕ :=
  if 2 * a ≤ n then (n - a).choose a * 4 ^ a * 2 ^ (n - 2 * a) else 0

private lemma twoOneTerm_rec_zero (n : ℕ) :
    twoOneTerm (n + 2) 0 = 2 * twoOneTerm (n + 1) 0 := by
  simp [twoOneTerm, pow_succ, mul_comm]

private lemma twoOneTerm_rec_succ (n k : ℕ) :
    twoOneTerm (n + 2) (k + 1) =
      2 * twoOneTerm (n + 1) (k + 1) + 4 * twoOneTerm n k := by
  simp only [twoOneTerm]
  by_cases h1 : 2 * (k + 1) ≤ n + 1
  · have h0 : 2 * (k + 1) ≤ n + 2 := by omega
    have h2 : 2 * k ≤ n := by omega
    simp only [h0, h1, h2, ↓reduceIte]
    have hc1 : n + 2 - (k + 1) = (n - k) + 1 := by omega
    have hc2 : n + 1 - (k + 1) = n - k := by omega
    have hp0 : n + 2 - 2 * (k + 1) = n - 2 * k := by omega
    have hp1 : n - 2 * k = (n + 1 - 2 * (k + 1)) + 1 := by omega
    rw [hc1, hc2, hp0, Nat.choose_succ_succ]
    have hpow2 : 2 ^ (n - 2 * k) = 2 * 2 ^ (n + 1 - 2 * (k + 1)) := by
      rw [hp1, pow_succ, mul_comm]
    have hpow4 : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ, mul_comm]
    rw [add_mul, add_mul, hpow4]
    conv_lhs => enter [2]; rw [hpow2]
    ring
  · by_cases h0 : 2 * (k + 1) ≤ n + 2
    · have hn : n = 2 * k := by omega
      subst hn
      simp only [h0, h1, ↓reduceIte, le_refl]
      have ha1 : 2 * k + 2 - (k + 1) = k + 1 := by omega
      have ha2 : 2 * k + 2 - 2 * (k + 1) = 0 := by omega
      have ha3 : 2 * k - k = k := by omega
      have ha4 : 2 * k - 2 * k = 0 := by omega
      rw [ha1, ha2, ha3, ha4, Nat.choose_self, Nat.choose_self, pow_zero]
      ring
    · have h2 : ¬ 2 * k ≤ n := by omega
      simp [h0, h1, h2]

private lemma sum_twoOneTerm_eq_twoOneSeq :
    ∀ n : ℕ, ∑ a ∈ Finset.range (n + 1), twoOneTerm n a = twoOneSeq n
  | 0 => by simp [twoOneTerm, twoOneSeq]
  | 1 => by simp [Finset.sum_range_succ, twoOneTerm, twoOneSeq]
  | n + 2 => by
    rw [twoOneSeq, ← sum_twoOneTerm_eq_twoOneSeq (n + 1), ← sum_twoOneTerm_eq_twoOneSeq n]
    rw [Finset.sum_range_succ' _ (n + 2), twoOneTerm_rec_zero]
    have htail :
        ∑ k ∈ Finset.range (n + 2), twoOneTerm (n + 2) (k + 1) =
          2 * ∑ k ∈ Finset.range (n + 2), twoOneTerm (n + 1) (k + 1) +
            4 * ∑ k ∈ Finset.range (n + 2), twoOneTerm n k := by
      simp_rw [twoOneTerm_rec_succ, Finset.sum_add_distrib, Finset.mul_sum]
    rw [htail]
    have h1 : ∑ k ∈ Finset.range (n + 2), twoOneTerm (n + 1) (k + 1) =
        ∑ k ∈ Finset.range (n + 1), twoOneTerm (n + 1) (k + 1) := by
      rw [Finset.sum_range_succ]
      have hz : twoOneTerm (n + 1) (n + 1 + 1) = 0 := by
        simp only [twoOneTerm]; split_ifs <;> omega
      rw [hz, add_zero]
    have h0 : ∑ k ∈ Finset.range (n + 2), twoOneTerm n k =
        ∑ k ∈ Finset.range (n + 1), twoOneTerm n k := by
      rw [Finset.sum_range_succ]
      have hz : twoOneTerm n (n + 1) = 0 := by
        simp only [twoOneTerm]; split_ifs <;> omega
      rw [hz, add_zero]
    rw [h1, h0, Finset.sum_range_succ' (twoOneTerm (n + 1)) (n + 1)]
    ring

private lemma listSumProd_replicate_const :
    ∀ {k c : ℕ}, 1 ≤ k → listSumProd (List.replicate k c) = (c + c) ^ (k - 1)
  | 0, _, hk => by omega
  | 1, _, _ => by simp
  | k + 2, c, _ => by
    rw [List.replicate_succ, List.replicate_succ, listSumProd_cons_cons, ← List.replicate_succ,
      listSumProd_replicate_const (k := k + 1) (by omega)]
    have hp : (c + c) ^ (k + 2 - 1) = (c + c) * (c + c) ^ k := by
      change (c + c) ^ (k + 1) = (c + c) * (c + c) ^ k
      rw [pow_succ, mul_comm]
    rw [Nat.add_sub_cancel, hp]

private lemma listSumProd_replicate_two_append_one :
    ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b →
      listSumProd (List.replicate a 2 ++ List.replicate b 1) = 4 ^ (a - 1) * 3 * 2 ^ (b - 1)
  | 0, _, ha, _ => by omega
  | 1, b, _, hb => by
    rcases b with _ | b'
    · omega
    · rw [List.replicate_one, List.singleton_append, List.replicate_succ, listSumProd_cons_cons,
        ← List.replicate_succ, listSumProd_replicate_const (k := b' + 1) (c := 1) (by omega)]
      simp
  | a + 2, b, _, hb => by
    rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append,
      listSumProd_cons_cons, ← List.cons_append, ← List.replicate_succ,
      listSumProd_replicate_two_append_one (a := a + 1) (b := b) (by omega) hb]
    have hp : 4 ^ (a + 2 - 1) = 4 * 4 ^ a := by
      change 4 ^ (a + 1) = 4 * 4 ^ a
      rw [pow_succ, mul_comm]
    rw [Nat.add_sub_cancel, hp]; ring

private lemma four_mul_listSumProd_two_one_ge {a b : ℕ} (hab : 1 ≤ a + b) :
    4 ^ a * 2 ^ b ≤ 4 * listSumProd (List.replicate a 2 ++ List.replicate b 1) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [List.replicate_zero, List.nil_append, pow_zero, one_mul]
    rw [listSumProd_replicate_const (k := b) (c := 1) (by omega)]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ b by omega)
    rw [Nat.add_sub_cancel_left, pow_add]
    change 2 * 2 ^ k ≤ 4 * 2 ^ k
    omega
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp only [List.replicate_zero, List.append_nil, pow_zero, mul_one]
      rw [listSumProd_replicate_const (k := a) (c := 2) ha]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
      rw [Nat.add_sub_cancel_left, pow_add]
      change 4 * 4 ^ k ≤ 4 * 4 ^ k
      exact le_rfl
    · rw [listSumProd_replicate_two_append_one ha hb]
      obtain ⟨ka, rfl⟩ := Nat.exists_eq_add_of_le ha
      obtain ⟨kb, rfl⟩ := Nat.exists_eq_add_of_le hb
      simp only [Nat.add_sub_cancel_left]
      calc
        4 ^ (1 + ka) * 2 ^ (1 + kb) = 8 * (4 ^ ka * 2 ^ kb) := by
          rw [pow_add, pow_add]; ring
        _ ≤ 12 * (4 ^ ka * 2 ^ kb) := Nat.mul_le_mul_right _ (by omega)
        _ = 4 * (4 ^ ka * 3 * 2 ^ kb) := by ring

private lemma count_replicate_ne {x y k : ℕ} (hxy : x ≠ y) :
    (List.replicate k x).count y = 0 :=
  List.count_eq_zero.mpr fun h ↦ hxy ((List.mem_replicate.mp h).2.symm)

private lemma permFactor_two_one {N a : ℕ} (ha : 2 * a ≤ N)
    {μ : Nat.Partition N}
    (hparts : μ.parts = Multiset.ofList (List.replicate a 2 ++ List.replicate (N - 2 * a) 1)) :
    permFactor μ = (N - a).choose a := by
  set b := N - 2 * a
  have hab : a + b = N - a := by omega
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · have hall : AllPartsEqual μ := by
      rw [allPartsEqual_iff, hparts]
      intro x hx y hy; simp at hx hy; omega
    rw [permFactor_def]; split_ifs; simp
  · rcases Nat.eq_zero_or_pos b with hb0 | hb_pos
    · have hall : AllPartsEqual μ := by
        rw [allPartsEqual_iff, hparts, hb0]
        intro x hx y hy; simp at hx hy; omega
      have hNa : N - a = a := by omega
      rw [permFactor_def]; split_ifs; simp [hNa]
    · rw [permFactor_eq_multinomial]
      have hcard : μ.parts.card = N - a := by
        rw [hparts, Multiset.coe_card, List.length_append, List.length_replicate,
          List.length_replicate]; exact hab
      have hfin : μ.parts.toFinset = {2, 1} := by
        ext v; rw [hparts]
        simp only [Multiset.mem_toFinset, Multiset.mem_coe, List.mem_append, List.mem_replicate,
          ne_eq, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro (⟨_, rfl⟩ | ⟨_, rfl⟩); exacts [Or.inl rfl, Or.inr rfl],
          by rintro (rfl | rfl); exacts [Or.inl ⟨by omega, rfl⟩, Or.inr ⟨by omega, rfl⟩]⟩
      have hc2 : μ.parts.count 2 = a := by
        rw [hparts, Multiset.coe_count, List.count_append, List.count_replicate_self,
          count_replicate_ne (by omega : 1 ≠ 2), add_zero]
      have hc1 : μ.parts.count 1 = b := by
        rw [hparts, Multiset.coe_count, List.count_append,
          count_replicate_ne (by omega : 2 ≠ 1), List.count_replicate_self, zero_add]
      rw [hcard, hfin, Finset.prod_pair (by omega), hc2, hc1,
        Nat.choose_eq_factorial_div_factorial (by omega)]
      have hsub : N - a - a = b := by omega
      rw [hsub]

private lemma twoOneSeq_le_four_mul_sortedUpperBound {N : ℕ} (hN : 1 ≤ N) :
    twoOneSeq N ≤ 4 * sortedUpperBound N := by
  rw [← sum_twoOneTerm_eq_twoOneSeq N, sortedUpperBound_def,
    ← Equiv.sum_comp (partitionEquivNonincreasingSeq N).symm, Finset.mul_sum]
  let S : Finset ℕ := (Finset.range (N + 1)).filter fun a ↦ 2 * a ≤ N
  have hsum_S : ∑ a ∈ Finset.range (N + 1), twoOneTerm N a =
      ∑ a ∈ S, (N - a).choose a * 4 ^ a * 2 ^ (N - 2 * a) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun a _ ↦ rfl
  rw [hsum_S]
  let emb : {a : ℕ // a ∈ S} → NonincreasingPartSeq N := fun a ↦
    ⟨List.replicate a.1 2 ++ List.replicate (N - 2 * a.1) 1,
     List.pairwise_append.mpr
       ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
        List.pairwise_replicate.mpr (Or.inr le_rfl),
        fun x hx y hy ↦ by
          rw [List.mem_replicate] at hx hy; omega⟩,
     fun x hx ↦ by
       simp only [List.mem_append, List.mem_replicate] at hx
       rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega,
     by have := (Finset.mem_filter.mp a.2).2; simp; omega⟩
  have hemb_inj : Function.Injective emb := fun a₁ a₂ heq ↦ by
    apply Subtype.ext
    have hc := congrArg (fun x : NonincreasingPartSeq N ↦ x.1.count 2) heq
    dsimp [emb] at hc
    rw [List.count_append, List.count_replicate_self, count_replicate_ne (by omega : 1 ≠ 2),
      add_zero, List.count_append, List.count_replicate_self,
      count_replicate_ne (by omega : 1 ≠ 2), add_zero] at hc
    exact hc
  let f : NonincreasingPartSeq N → ℕ := fun x ↦
    4 * (permFactor ((partitionEquivNonincreasingSeq N).symm x) *
      listSumProd (((partitionEquivNonincreasingSeq N).symm x).parts.sort (· ≥ ·)))
  have hle_image :
      ∑ a ∈ S, (N - a).choose a * 4 ^ a * 2 ^ (N - 2 * a) ≤
        ∑ x ∈ S.attach.map ⟨emb, hemb_inj⟩, f x := by
    rw [Finset.sum_map, ← Finset.sum_attach S]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have ha_le : 2 * a.1 ≤ N := (Finset.mem_filter.mp a.2).2
    let x := emb a
    let μ := (partitionEquivNonincreasingSeq N).symm x
    have hsort : μ.parts.sort (· ≥ ·) = x.1 := by
      rw [← partitionEquivNonincreasingSeq_apply N μ]
      exact congrArg Subtype.val ((partitionEquivNonincreasingSeq N).apply_symm_apply x)
    have hparts : μ.parts = Multiset.ofList x.1 := by
      rw [← Multiset.sort_eq μ.parts (· ≥ ·), hsort]
    have hpf : permFactor μ = (N - a.1).choose a.1 := permFactor_two_one ha_le hparts
    dsimp only [Function.Embedding.coeFn_mk, f]
    change (N - a.1).choose a.1 * 4 ^ a.1 * 2 ^ (N - 2 * a.1) ≤
      4 * (permFactor μ * listSumProd (μ.parts.sort (· ≥ ·)))
    rw [hsort, hpf]
    have h4 := four_mul_listSumProd_two_one_ge (a := a.1) (b := N - 2 * a.1) (by omega)
    calc
      (N - a.1).choose a.1 * 4 ^ a.1 * 2 ^ (N - 2 * a.1) =
          (N - a.1).choose a.1 * (4 ^ a.1 * 2 ^ (N - 2 * a.1)) := by ring
      _ ≤ (N - a.1).choose a.1 *
          (4 * listSumProd (List.replicate a.1 2 ++ List.replicate (N - 2 * a.1) 1)) :=
          Nat.mul_le_mul_left _ h4
      _ = 4 * ((N - a.1).choose a.1 * listSumProd x.1) := by dsimp [x, emb]; ring
  exact hle_image.trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)

/-- For every $N \in \mathbb{N}$, the total number of normalized row-convex polyominoes
`rowConvexCount N` is bounded above by `sortedUpperBound N`. -/
theorem rowConvexCount_le_sortedUpperBound (N : ℕ) :
    rowConvexCount N ≤ sortedUpperBound N := by
  rcases N with _ | _ | k
  · simp
  · have h2 : 2 ≤ 4 * sortedUpperBound 1 :=
      twoOneSeq_le_four_mul_sortedUpperBound (N := 1) le_rfl
    change rowConvexCount 1 ≤ sortedUpperBound 1
    rw [rowConvexCount_one]
    omega
  · have h1 : 4 * rowConvexCount (k + 2) ≤ twoOneSeq (k + 2) :=
      (four_mul_rowConvexCount_le_twoOneSeq k).1
    have h2 : twoOneSeq (k + 2) ≤ 4 * sortedUpperBound (k + 2) :=
      twoOneSeq_le_four_mul_sortedUpperBound (N := k + 2) (by omega)
    change rowConvexCount (k + 2) ≤ sortedUpperBound (k + 2)
    omega

/-- For every $N \in \mathbb{N}$, the number of distinct row-convex polyominoes up to mirror
reflection satisfies $S_{\mathrm{distinct}}(N) \le \mathrm{sortedUpperBound}(N)$. -/
theorem distinctRowConvexCount_le_sortedUpperBound (N : ℕ) :
    distinctRowConvexCount N ≤ sortedUpperBound N :=
  (distinctRowConvexCount_le_and_two_mul_ge N).2.trans (rowConvexCount_le_sortedUpperBound N)

/-- Exact real-valued lower and upper bounds on $S_{\mathrm{distinct}}(N)$:
$\frac{S(N)}{2} \le S_{\mathrm{distinct}}(N) \le \sum_{\boldsymbol{\lambda} \in \mathcal{P}(N)}
\Phi(\boldsymbol{\lambda}) \prod_{i=1}^{\ell(\boldsymbol{\lambda})-1}
(\lambda_i + \lambda_{i+1})$ for all $N \in \mathbb{N}$. -/
theorem distinctRowConvexCount_bounds (N : ℕ) :
    (rowConvexCount N : ℝ) / 2 ≤ (distinctRowConvexCount N : ℝ) ∧
      (distinctRowConvexCount N : ℝ) ≤ (sortedUpperBound N : ℝ) := by
  have hlo_nat : rowConvexCount N ≤ 2 * distinctRowConvexCount N :=
    (distinctRowConvexCount_le_and_two_mul_ge N).1
  have hlo_real : (rowConvexCount N : ℝ) ≤ 2 * (distinctRowConvexCount N : ℝ) := by
    exact_mod_cast hlo_nat
  refine ⟨by linarith, ?_⟩
  exact_mod_cast distinctRowConvexCount_le_sortedUpperBound N

private lemma blocks_mem_small :
    ∀ {n : ℕ} (l : List ℕ), (∀ x ∈ l, 1 ≤ x) → l.sum = n →
      (n = 1 → l = [1]) ∧
      (n = 2 → l = [2] ∨ l = [1, 1]) ∧
      (n = 3 → l = [3] ∨ l = [2, 1] ∨ l = [1, 2] ∨ l = [1, 1, 1]) ∧
      (n = 4 → l = [4] ∨ l = [3, 1] ∨ l = [2, 2] ∨ l = [1, 3] ∨
        l = [2, 1, 1] ∨ l = [1, 2, 1] ∨ l = [1, 1, 2] ∨ l = [1, 1, 1, 1])
  | n, [], _, hs => by subst hs; simp
  | n, [a], hp, hs => by
    subst hs; simp only [List.sum_singleton]
    exact ⟨fun h ↦ by simp [h], fun h ↦ Or.inl (by simp [h]), fun h ↦ Or.inl (by simp [h]),
      fun h ↦ Or.inl (by simp [h])⟩
  | n, [a, b], hp, hs => by
    have ha := hp a List.mem_cons_self
    have hb := hp b (List.mem_cons_of_mem _ List.mem_cons_self)
    subst hs; simp only [List.sum_cons, List.sum_nil]
    refine ⟨by omega, fun _ ↦ Or.inr (by congr <;> omega), fun _ ↦ ?_, fun _ ↦ ?_⟩
    · rcases eq_or_ne a 2 with rfl | _
      · exact Or.inr (Or.inl (by congr; omega))
      · exact Or.inr (Or.inr (Or.inl (by congr <;> omega)))
    · rcases eq_or_ne a 3 with rfl | ha3
      · exact Or.inr (Or.inl (by congr; omega))
      · rcases eq_or_ne a 2 with rfl | ha2
        · exact Or.inr (Or.inr (Or.inl (by congr; omega)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by congr <;> omega))))
  | n, [a, b, c], hp, hs => by
    have ha := hp a List.mem_cons_self
    have hb := hp b (List.mem_cons_of_mem _ List.mem_cons_self)
    have hc := hp c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    subst hs; simp only [List.sum_cons, List.sum_nil]
    refine ⟨by omega, by omega, fun _ ↦ Or.inr (Or.inr (Or.inr (by congr <;> omega))), fun _ ↦ ?_⟩
    rcases eq_or_ne a 2 with rfl | ha2
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by congr <;> omega)))))
    · rcases eq_or_ne b 2 with rfl | hb2
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by congr <;> omega))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by congr <;> omega)))))))
  | n, [a, b, c, d], hp, hs => by
    have ha := hp a List.mem_cons_self
    have hb := hp b (List.mem_cons_of_mem _ List.mem_cons_self)
    have hc := hp c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hd := hp d (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    subst hs; simp only [List.sum_cons, List.sum_nil]
    exact ⟨by omega, by omega, by omega,
      fun _ ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by congr <;> omega)))))))⟩
  | n, a :: b :: c :: d :: e :: rest, hp, hs => by
    have ha := hp a (by simp)
    have hb := hp b (by simp)
    have hc := hp c (by simp)
    have hd := hp d (by simp)
    have he := hp e (by simp)
    subst hs; simp only [List.sum_cons]
    exact ⟨by omega, by omega, by omega, by omega⟩

private lemma card_sameParity_eq_of_list {N : ℕ} (L : List (List ℕ)) (hnd : L.Nodup)
    (hvalid : ∀ l ∈ L, (∀ x ∈ l, 1 ≤ x) ∧ l.sum = N ∧ (∀ x ∈ l, ∀ y ∈ l, x % 2 = y % 2))
    (hcomp : ∀ c : Composition N, HasSameRowParity c → c.blocks ∈ L) :
    Fintype.card {c : Composition N // HasSameRowParity c} = L.length := by
  rw [← Finset.card_univ, ← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun c _ ↦ c.1.blocks)
    (fun c _ ↦ List.mem_toFinset.mpr (hcomp c.1 c.2))
    (fun _ _ _ _ h ↦ Subtype.ext (Composition.ext h))
    (fun l hl ↦ by
      obtain ⟨hp, hs, hpar⟩ := hvalid l (List.mem_toFinset.mp hl)
      exact ⟨⟨⟨l, fun {i} hi ↦ hp i hi, hs⟩, hasSameRowParity_iff.mpr hpar⟩,
        Finset.mem_univ _, rfl⟩)

/-- Exact small-area values $S_{\mathrm{distinct}}(1) = 1$, $S_{\mathrm{distinct}}(2) = 2$,
$S_{\mathrm{distinct}}(3) = 4$, and $S_{\mathrm{distinct}}(4) = 12$. -/
theorem distinctRowConvexCount_small :
    distinctRowConvexCount 1 = 1 ∧ distinctRowConvexCount 2 = 2 ∧
      distinctRowConvexCount 3 = 4 ∧ distinctRowConvexCount 4 = 12 := by
  have hs1 : symmetricRowConvexCount 1 = 1 := by
    rw [symmetricRowConvexCount_eq_card_sameParity le_rfl]
    refine card_sameParity_eq_of_list [[1]] (by decide) (by decide) fun c _ ↦ ?_
    have h := (blocks_mem_small c.blocks (fun _ hx ↦ c.blocks_pos hx) c.blocks_sum).1 rfl
    simp [h]
  have hs2 : symmetricRowConvexCount 2 = 2 := by
    rw [symmetricRowConvexCount_eq_card_sameParity (by omega)]
    refine card_sameParity_eq_of_list [[2], [1, 1]] (by decide) (by decide) fun c _ ↦ ?_
    rcases (blocks_mem_small c.blocks (fun _ hx ↦ c.blocks_pos hx) c.blocks_sum).2.1 rfl
      with h | h <;> simp [h]
  have hs3 : symmetricRowConvexCount 3 = 2 := by
    rw [symmetricRowConvexCount_eq_card_sameParity (by omega)]
    refine card_sameParity_eq_of_list [[3], [1, 1, 1]] (by decide) (by decide) fun c hc ↦ ?_
    rcases (blocks_mem_small c.blocks (fun _ hx ↦ c.blocks_pos hx) c.blocks_sum).2.2.1 rfl
      with h | h | h | h
    · simp [h]
    · exfalso; have hp := (hasSameRowParity_iff.mp hc) 2 (by simp [h]) 1 (by simp [h]); omega
    · exfalso; have hp := (hasSameRowParity_iff.mp hc) 1 (by simp [h]) 2 (by simp [h]); omega
    · simp [h]
  have hs4 : symmetricRowConvexCount 4 = 5 := by
    rw [symmetricRowConvexCount_eq_card_sameParity (by omega)]
    refine card_sameParity_eq_of_list [[4], [3, 1], [2, 2], [1, 3], [1, 1, 1, 1]]
      (by decide) (by decide) fun c hc ↦ ?_
    rcases (blocks_mem_small c.blocks (fun _ hx ↦ c.blocks_pos hx) c.blocks_sum).2.2.2 rfl
      with h | h | h | h | h | h | h | h
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · exfalso; have hp := (hasSameRowParity_iff.mp hc) 2 (by simp [h]) 1 (by simp [h]); omega
    · exfalso; have hp := (hasSameRowParity_iff.mp hc) 1 (by simp [h]) 2 (by simp [h]); omega
    · exfalso; have hp := (hasSameRowParity_iff.mp hc) 1 (by simp [h]) 2 (by simp [h]); omega
    · simp [h]
  have hb1 := two_mul_distinctRowConvexCount 1
  have hb2 := two_mul_distinctRowConvexCount 2
  have hb3 := two_mul_distinctRowConvexCount 3
  have hb4 := two_mul_distinctRowConvexCount 4
  rw [rowConvexCount_one, hs1] at hb1
  rw [rowConvexCount_two, hs2] at hb2
  rw [rowConvexCount_three, hs3] at hb3
  rw [rowConvexCount_four, hs4] at hb4
  omega

end Papers.arxiv_2605_03203
