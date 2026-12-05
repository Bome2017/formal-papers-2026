module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Ingels, Antoine Limasset, Camille
   Marchet, Mikaël Salson, "Vigemers: on the number of $k$-mers sharing the same XOR-based
   minimizer", arXiv:2602.03337 (v1), https://arxiv.org/abs/2602.03337. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03337.VigeminBasics
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Antidiag.Nat
public import Mathlib.Algebra.Order.Antidiag.Prod

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Finset.Card

/-!
# Antemers, Postmers, and Decomposition of Vigemin Counts

This module formalizes the first half of Section 2.3 of Florian Ingels, Antoine Limasset, Camille
Marchet, and Mikaël Salson, *Vigemers: on the number of $k$-mers sharing the same XOR-based
minimizer* (`arXiv:2602.03337v1`):

1. **Antemers and antemer counts**: the predicate `isAntemer`, total count `antemerCount`
   ($A(\alpha)$), prefix-stratified count `antemerCountPrefix` ($A_i(\alpha)$), boundary values
   $A(0) = 1$, $A_m(\alpha) = 0$ (for $m \ge 1$), $A_i(\alpha) = 0$ ($i > \alpha$), and the
   partition identity $A(\alpha) = \sum_{i=0}^{m-1} A_i(\alpha)$.
2. **Postmers and postmer counts**: the predicate `isPostmer`, total count `postmerCount`
   ($P(\beta)$), prefix-stratified count `postmerCountPrefix` ($P_i(\beta)$), small-length values
   $P(\beta) = |\Sigma|^\beta$ ($\beta < m$), $P(0) = 1$, and $P(\beta) = \sum_{i=0}^m P_i(\beta)$.
3. **Antemer–postmer decomposition**: bijection $x = ywz$ between $k$-mers with vigemin $w$ and
   pairs $(y, wz)$ of antemers and postmers sharing $w$ as an $m$-prefix, yielding
   $\pi_k^\gamma(w) = \sum_{\alpha + \beta = k - m} A(\alpha) \cdot P_m(\beta + m)$.

## Main declarations

- `Papers.arxiv_2602_03337.isAntemer`, `Papers.arxiv_2602_03337.antemerCount`,
  `Papers.arxiv_2602_03337.antemerCountPrefix`: antemer predicate and counting functions.
- `Papers.arxiv_2602_03337.isPostmer`, `Papers.arxiv_2602_03337.postmerCount`,
  `Papers.arxiv_2602_03337.postmerCountPrefix`: postmer predicate and counting functions.
- `Papers.arxiv_2602_03337.piCount_eq_sum_antemer_postmer`,
  `Papers.arxiv_2602_03337.piCount_eq_sum_antidiagonal`: decomposition formula
  `\eqref{eq:reformulation}` for $\pi_k^\gamma(w)$.

## Source correspondence

- `vigemer.tex` (Section 2.3, lines 68–86):
  - Antemer definition: `isAntemer`, `antemerCount`, `antemerCountPrefix`.
  - Postmer definition: `isPostmer`, `postmerCount`, `postmerCountPrefix`.
  - Equation `\eqref{eq:reformulation}`: `piCount_eq_sum_antemer_postmer`,
    `piCount_eq_sum_antidiagonal`.
-/

@[expose] public section

namespace Papers.arxiv_2602_03337

open scoped BigOperators

/-! ### 1. Antemers, Postmers, and Prefix-Stratified Counts -/

section AntemersAndPostmers

variable {α : Type*} {m : ℕ} [Add α] [LinearOrder α]

/-- A word `y` is an *antemer* with respect to `w, γ : List.Vector α m` iff every `m`-mer `w'` of
`y ++ w.toList` except the last one (i.e. at 0-based starting index `j < y.length`) satisfies
`wordXor w.toList γ.toList < wordXor w' γ.toList`. -/
def isAntemer (w γ : List.Vector α m) (y : List α) : Prop :=
  ∀ j < y.length, wordXor w.toList γ.toList < wordXor (factorAt (y ++ w.toList) j m) γ.toList

/-- Definitional unfolding of `isAntemer`. -/
theorem isAntemer_def (w γ : List.Vector α m) (y : List α) :
    isAntemer w γ y =
      ∀ j < y.length,
        wordXor w.toList γ.toList < wordXor (factorAt (y ++ w.toList) j m) γ.toList :=
  rfl

instance instDecidableIsAntemer (w γ : List.Vector α m) (y : List α) :
    Decidable (isAntemer w γ y) :=
  Nat.decidableBallLT y.length _

/-- The empty word `[]` is always an antemer. -/
@[simp]
theorem isAntemer_nil (w γ : List.Vector α m) : isAntemer w γ [] := by
  intro j hj
  simp at hj

/-- Number $A(\alpha)$ of antemers of length `αlen` over `α` with respect to `w, γ`. -/
def antemerCount [Fintype α] (w γ : List.Vector α m) (αlen : ℕ) : ℕ :=
  (Finset.univ.filter fun y : List.Vector α αlen ↦ isAntemer w γ y.toList).card

/-- Definitional unfolding of `antemerCount`. -/
theorem antemerCount_def [Fintype α] (w γ : List.Vector α m) (αlen : ℕ) :
    antemerCount w γ αlen =
      (Finset.univ.filter fun y : List.Vector α αlen ↦ isAntemer w γ y.toList).card :=
  rfl

/-- Number $A_i(\alpha)$ of antemers of length `αlen` sharing with `w` a longest common prefix of
length `i`. -/
def antemerCountPrefix [Fintype α] (w γ : List.Vector α m) (i αlen : ℕ) : ℕ :=
  (Finset.univ.filter fun y : List.Vector α αlen ↦
    isAntemer w γ y.toList ∧ lcp y.toList w.toList = i).card

/-- Definitional unfolding of `antemerCountPrefix`. -/
theorem antemerCountPrefix_def [Fintype α] (w γ : List.Vector α m) (i αlen : ℕ) :
    antemerCountPrefix w γ i αlen =
      (Finset.univ.filter fun y : List.Vector α αlen ↦
        isAntemer w γ y.toList ∧ lcp y.toList w.toList = i).card :=
  rfl

/-- Base value $A(0) = 1$: the unique empty word is an antemer. -/
@[simp]
theorem antemerCount_zero [Fintype α] (w γ : List.Vector α m) :
    antemerCount w γ 0 = 1 := by
  rw [antemerCount_def, Finset.filter_true_of_mem]
  · have hu : (Finset.univ : Finset (List.Vector α 0)) = {List.Vector.nil} := by
      ext v
      simp [List.Vector.eq_nil v]
    rw [hu, Finset.card_singleton]
  · intro y _
    rw [List.eq_nil_of_length_eq_zero (vec_len y)]
    exact isAntemer_nil w γ

/-- Whenever `αlen < i`, no word of length `αlen` can share a prefix of length `i` with `w`, so
$A_i(\alpha) = 0$. -/
theorem antemerCountPrefix_eq_zero_of_lt [Fintype α]
    (w γ : List.Vector α m) {i αlen : ℕ} (h : αlen < i) :
    antemerCountPrefix w γ i αlen = 0 := by
  rw [antemerCountPrefix_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y _ ⟨_, hlcp⟩
  have hle : lcp y.toList w.toList ≤ y.toList.length := lcp_le_left y.toList w.toList
  have hlen : y.toList.length = αlen := vec_len y
  omega

/-- For `1 ≤ m`, no antemer can share all `m` letters of `w` as a prefix: $A_m(\alpha) = 0$. -/
theorem antemerCountPrefix_m_eq_zero [Fintype α]
    (w γ : List.Vector α m) (hm : 1 ≤ m) (αlen : ℕ) :
    antemerCountPrefix w γ m αlen = 0 := by
  rw [antemerCountPrefix_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y _ ⟨hant, hlcp⟩
  have hle : m ≤ y.toList.length := hlcp ▸ lcp_le_left y.toList w.toList
  have h0 : 0 < y.toList.length := lt_of_lt_of_le hm hle
  have htake : y.toList.take m = w.toList := by
    have ht := take_lcp_eq y.toList w.toList
    rw [hlcp, List.take_of_length_le (le_of_eq (vec_len w))] at ht
    exact ht
  have hfac : factorAt (y.toList ++ w.toList) 0 m = w.toList := by
    rw [factorAt_def, List.drop_zero, List.take_append_of_le_length hle, htake]
  have hlt := hant 0 h0
  rw [hfac] at hlt
  exact lt_irrefl _ hlt

/-- Partition identity $A(\alpha) = \sum_{i=0}^m A_i(\alpha)$. -/
theorem antemerCount_eq_sum_range_succ [Fintype α]
    (w γ : List.Vector α m) (αlen : ℕ) :
    antemerCount w γ αlen =
      ∑ i ∈ Finset.range (m + 1), antemerCountPrefix w γ i αlen := by
  rw [antemerCount_def]
  have hmaps : ∀ y ∈ Finset.univ.filter (fun y : List.Vector α αlen ↦ isAntemer w γ y.toList),
      lcp y.toList w.toList ∈ Finset.range (m + 1) := by
    intro y _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have hr := lcp_le_right y.toList w.toList
    rwa [vec_len w] at hr
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [antemerCountPrefix_def]
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Partition identity $A(\alpha) = \sum_{i=0}^{m-1} A_i(\alpha)$ for `1 ≤ m`. -/
theorem antemerCount_eq_sum [Fintype α]
    (w γ : List.Vector α m) (hm : 1 ≤ m) (αlen : ℕ) :
    antemerCount w γ αlen =
      ∑ i ∈ Finset.range m, antemerCountPrefix w γ i αlen := by
  rw [antemerCount_eq_sum_range_succ, Finset.sum_range_succ,
    antemerCountPrefix_m_eq_zero w γ hm αlen, add_zero]

/-- $A_0(0) = 1$: the unique empty antemer shares prefix `0` with `w`. -/
theorem antemerCountPrefix_zero_zero [Fintype α]
    (w γ : List.Vector α m) : antemerCountPrefix w γ 0 0 = 1 := by
  have hsum := antemerCount_eq_sum_range_succ w γ 0
  rw [antemerCount_zero, Finset.sum_range_succ'] at hsum
  have hzero : ∑ x ∈ Finset.range m, antemerCountPrefix w γ (x + 1) 0 = 0 :=
    Finset.sum_eq_zero fun x _ ↦ antemerCountPrefix_eq_zero_of_lt w γ (Nat.succ_pos x)
  rw [hzero, zero_add] at hsum
  exact hsum.symm

/-- For `m = 0` and `αlen ≥ 1`, every word contains the empty `0`-mer at position `0` with
equal XOR value `[]`, so $A(\alpha) = 0$. -/
theorem antemerCount_eq_zero_of_m_zero [Fintype α]
    (w γ : List.Vector α 0) {αlen : ℕ} (hα : 1 ≤ αlen) :
    antemerCount w γ αlen = 0 := by
  rw [antemerCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y _ hant
  have hy : y.toList.length = αlen := y.2
  have h0 := hant 0 (by omega)
  have hw0 : w.toList = [] := List.eq_nil_of_length_eq_zero w.2
  have hg0 : γ.toList = [] := List.eq_nil_of_length_eq_zero γ.2
  rw [hw0] at h0
  have hfac : factorAt (y.toList ++ []) 0 0 = [] := by simp [factorAt_def]
  rw [hg0, hfac, wordXor_nil_left] at h0
  exact lt_irrefl _ h0

/-- A word `z` is a *postmer* with respect to `w, γ : List.Vector α m` iff every `m`-mer `w'` of
`z` (at 0-based starting index `j` with `j + m ≤ z.length`) satisfies
`wordXor w.toList γ.toList ≤ wordXor w' γ.toList`. -/
def isPostmer (w γ : List.Vector α m) (z : List α) : Prop :=
  ∀ j, j + m ≤ z.length → wordXor w.toList γ.toList ≤ wordXor (factorAt z j m) γ.toList

/-- Definitional unfolding of `isPostmer`. -/
theorem isPostmer_def (w γ : List.Vector α m) (z : List α) :
    isPostmer w γ z =
      ∀ j, j + m ≤ z.length → wordXor w.toList γ.toList ≤ wordXor (factorAt z j m) γ.toList :=
  rfl

instance instDecidableIsPostmer (w γ : List.Vector α m) (z : List α) :
    Decidable (isPostmer w γ z) := by
  have hiff : isPostmer w γ z ↔
      ∀ j < z.length + 1, j + m ≤ z.length →
        wordXor w.toList γ.toList ≤ wordXor (factorAt z j m) γ.toList := by
    constructor
    · intro h j _ hjm
      exact h j hjm
    · intro h j hjm
      exact h j (by omega) hjm
  exact decidable_of_iff' _ hiff

/-- Every word `z` of length strictly less than `m` has no `m`-mers and is therefore a postmer. -/
theorem isPostmer_of_length_lt (w γ : List.Vector α m) {z : List α} (hz : z.length < m) :
    isPostmer w γ z := by
  intro j hjm
  omega

/-- The empty word `[]` is always a postmer. -/
@[simp]
theorem isPostmer_nil (w γ : List.Vector α m) : isPostmer w γ [] := by
  intro j hjm
  have hm0 : m = 0 := by
    simp only [List.length_nil] at hjm
    omega
  subst hm0
  have hw0 : w.toList = [] := List.eq_nil_of_length_eq_zero w.2
  rw [hw0]
  simp [factorAt_def]

/-- Number $P(\beta)$ of postmers of length `β` over `α` with respect to `w, γ`. -/
def postmerCount [Fintype α] (w γ : List.Vector α m) (β : ℕ) : ℕ :=
  (Finset.univ.filter fun z : List.Vector α β ↦ isPostmer w γ z.toList).card

/-- Definitional unfolding of `postmerCount`. -/
theorem postmerCount_def [Fintype α] (w γ : List.Vector α m) (β : ℕ) :
    postmerCount w γ β =
      (Finset.univ.filter fun z : List.Vector α β ↦ isPostmer w γ z.toList).card :=
  rfl

/-- Number $P_i(\beta)$ of postmers of length `β` sharing with `w` a longest common prefix of
length `i`. -/
def postmerCountPrefix [Fintype α] (w γ : List.Vector α m) (i β : ℕ) : ℕ :=
  (Finset.univ.filter fun z : List.Vector α β ↦
    isPostmer w γ z.toList ∧ lcp z.toList w.toList = i).card

/-- Definitional unfolding of `postmerCountPrefix`. -/
theorem postmerCountPrefix_def [Fintype α] (w γ : List.Vector α m) (i β : ℕ) :
    postmerCountPrefix w γ i β =
      (Finset.univ.filter fun z : List.Vector α β ↦
        isPostmer w γ z.toList ∧ lcp z.toList w.toList = i).card :=
  rfl

/-- For `β < m`, every word of length `β` is a postmer, so $P(\beta) = |\Sigma|^\beta$. -/
theorem postmerCount_of_lt [Fintype α] (w γ : List.Vector α m) {β : ℕ} (hβ : β < m) :
    postmerCount w γ β = (Fintype.card α) ^ β := by
  rw [postmerCount_def, Finset.filter_true_of_mem]
  · simp
  · intro z _
    exact isPostmer_of_length_lt w γ (by rw [vec_len z]; exact hβ)

/-- Base value $P(0) = 1$: the unique empty word is a postmer. -/
@[simp]
theorem postmerCount_zero [Fintype α] (w γ : List.Vector α m) :
    postmerCount w γ 0 = 1 := by
  rw [postmerCount_def, Finset.filter_true_of_mem]
  · have hu : (Finset.univ : Finset (List.Vector α 0)) = {List.Vector.nil} := by
      ext v
      simp [List.Vector.eq_nil v]
    rw [hu, Finset.card_singleton]
  · intro z _
    rw [List.eq_nil_of_length_eq_zero (vec_len z)]
    exact isPostmer_nil w γ

/-- Whenever `β < i`, no word of length `β` can share a prefix of length `i` with `w`, so
$P_i(\beta) = 0$. -/
theorem postmerCountPrefix_eq_zero_of_lt [Fintype α]
    (w γ : List.Vector α m) {i β : ℕ} (h : β < i) :
    postmerCountPrefix w γ i β = 0 := by
  rw [postmerCountPrefix_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro z _ ⟨_, hlcp⟩
  have hle : lcp z.toList w.toList ≤ z.toList.length := lcp_le_left z.toList w.toList
  have hlen : z.toList.length = β := vec_len z
  omega

/-- Whenever `m < i`, no word can share a prefix of length `i` with `w` of length `m`, so
$P_i(\beta) = 0$. -/
theorem postmerCountPrefix_eq_zero_of_m_lt [Fintype α]
    (w γ : List.Vector α m) {i β : ℕ} (hmi : m < i) :
    postmerCountPrefix w γ i β = 0 := by
  rw [postmerCountPrefix_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro z _ ⟨_, hlcp⟩
  have hr := lcp_le_right z.toList w.toList
  rw [hlcp, vec_len w] at hr
  omega

/-- Partition identity $P(\beta) = \sum_{i=0}^m P_i(\beta)$. -/
theorem postmerCount_eq_sum [Fintype α]
    (w γ : List.Vector α m) (β : ℕ) :
    postmerCount w γ β =
      ∑ i ∈ Finset.range (m + 1), postmerCountPrefix w γ i β := by
  rw [postmerCount_def]
  have hmaps : ∀ z ∈ Finset.univ.filter (fun z : List.Vector α β ↦ isPostmer w γ z.toList),
      lcp z.toList w.toList ∈ Finset.range (m + 1) := by
    intro z _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have hr := lcp_le_right z.toList w.toList
    rwa [vec_len w] at hr
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [postmerCountPrefix_def]
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- $P_0(0) = 1$: the unique empty postmer shares prefix `0` with `w`. -/
theorem postmerCountPrefix_zero_zero [Fintype α]
    (w γ : List.Vector α m) : postmerCountPrefix w γ 0 0 = 1 := by
  have hsum := postmerCount_eq_sum w γ 0
  rw [postmerCount_zero, Finset.sum_range_succ'] at hsum
  have hzero : ∑ x ∈ Finset.range m, postmerCountPrefix w γ (x + 1) 0 = 0 :=
    Finset.sum_eq_zero fun x _ ↦ postmerCountPrefix_eq_zero_of_lt w γ (Nat.succ_pos x)
  rw [hzero, zero_add] at hsum
  exact hsum.symm

/-- For `m = 0`, every word of length `β` is a postmer sharing prefix `0` with `w`, so
$P_0(\beta) = |\Sigma|^\beta$. -/
theorem postmerCountPrefix_zero_of_m_zero [Fintype α]
    (w γ : List.Vector α 0) (β : ℕ) :
    postmerCountPrefix w γ 0 β = (Fintype.card α) ^ β := by
  rw [postmerCountPrefix_def, Finset.filter_true_of_mem]
  · simp
  · intro z _
    have hw0 : w.toList = [] := List.eq_nil_of_length_eq_zero w.2
    have hg0 : γ.toList = [] := List.eq_nil_of_length_eq_zero γ.2
    refine ⟨fun j _ ↦ ?_, ?_⟩
    · have hfac : factorAt z.toList j 0 = [] := by simp [factorAt_def]
      rw [hw0, hg0, hfac, wordXor_nil_left]
    · rw [hw0, lcp_nil_right]

end AntemersAndPostmers

/-! ### 2. Antemer–Postmer Decomposition of Vigemins (`\eqref{eq:reformulation}`) -/

section Decomposition

variable {α : Type*} {m : ℕ} [Add α] [LinearOrder α]

/-- Decomposition equivalence characterizing when a `k`-mer `x` (`m ≤ k`) has `w` as its leftmost
vigemin under key `γ`: `x = y ++ w ++ z` where `y` is an antemer of length `αlen`, `z` has length
`β`, `αlen + β = k - m`, and `w ++ z` is a postmer. -/
theorem vigemin_eq_iff_exists_antemer_postmer {k : ℕ} (hmk : m ≤ k)
    (γ w : List.Vector α m) (x : List.Vector α k) :
    vigemin γ x.toList (x.2.symm ▸ hmk) = w ↔
      ∃ αlen β : ℕ, ∃ y : List.Vector α αlen, ∃ z : List.Vector α β,
        αlen + β = k - m ∧
        x.toList = y.toList ++ w.toList ++ z.toList ∧
        isAntemer w γ y.toList ∧
        isPostmer w γ (w.toList ++ z.toList) := by
  rcases x with ⟨xl, hxl⟩
  change vigemin γ xl (hxl.symm ▸ hmk) = w ↔ _
  rw [vigemin_eq_iff]
  have hwlen : w.toList.length = m := w.2
  constructor
  · rintro ⟨j, hj_le, hfac, hlt, hle⟩
    rw [hxl] at hj_le
    refine ⟨j, k - m - j, ⟨xl.take j, by simp [hxl]; omega⟩,
      ⟨xl.drop (j + m), by simp [hxl]; omega⟩, by omega, ?_, ?_, ?_⟩
    · change xl = xl.take j ++ w.toList ++ xl.drop (j + m)
      have h1 : xl = xl.take j ++ xl.drop j := (List.take_append_drop j xl).symm
      have h2 : xl.drop j = factorAt xl j m ++ xl.drop (j + m) := by
        rw [factorAt_def, ← List.drop_drop, List.take_append_drop]
      conv_lhs => rw [h1, h2, hfac, ← List.append_assoc]
    · change isAntemer w γ (xl.take j)
      intro j' hj'
      simp only [List.length_take, hxl, Nat.min_eq_left (by omega : j ≤ k)] at hj'
      have hsub : factorAt (xl.take j ++ w.toList) j' m = factorAt xl j' m := by
        have hdrop : xl.take j ++ w.toList = xl.take (j + m) := by
          have htake : xl.take (j + m) = xl.take j ++ (xl.drop j).take m := by
            conv_lhs => rw [← List.take_append_drop j xl]
            rw [List.take_append, List.length_take, hxl,
              Nat.min_eq_left (by omega : j ≤ k), Nat.add_sub_cancel_left,
              List.take_take, Nat.min_eq_right (by omega : j ≤ j + m)]
          rw [htake, ← factorAt_def, hfac]
        rw [hdrop, factorAt_def, factorAt_def, List.drop_take, List.take_take,
          Nat.min_eq_left (by omega : m ≤ j + m - j')]
      rw [hsub]
      exact hlt j' hj'
    · change isPostmer w γ (w.toList ++ xl.drop (j + m))
      intro r hr
      simp only [List.length_append, hwlen] at hr
      have hlen_drop : (xl.drop (j + m)).length = k - (j + m) := by simp [hxl]
      have hjm : j + r ≤ k - m := by omega
      have hsub : factorAt (w.toList ++ xl.drop (j + m)) r m = factorAt xl (j + r) m := by
        have htail : w.toList ++ xl.drop (j + m) = xl.drop j := by
          rw [← hfac, factorAt_def, ← List.drop_drop, List.take_append_drop]
        rw [htail, factorAt_def, factorAt_def, List.drop_drop]
      rw [hsub]
      exact hle (j + r) (by rw [hxl]; exact hjm) (by omega)
  · rintro ⟨αlen, β, y, z, hsum, hsplit, hant, hpost⟩
    have hylen : y.toList.length = αlen := y.2
    have hzlen : z.toList.length = β := z.2
    have hsplit' : xl = y.toList ++ w.toList ++ z.toList := hsplit
    refine ⟨αlen, by rw [hxl]; omega, ?_, ?_, ?_⟩
    · rw [hsplit', List.append_assoc,
        factorAt_append_right y.toList (w.toList ++ z.toList) αlen m (le_of_eq hylen),
        hylen, Nat.sub_self, factorAt_def, List.drop_zero, List.take_left' hwlen]
    · intro j' hj'
      rw [hsplit']
      have h1 : factorAt (y.toList ++ w.toList ++ z.toList) j' m =
          factorAt (y.toList ++ w.toList) j' m := by
        apply factorAt_append_left
        rw [List.length_append, hylen, hwlen]
        omega
      rw [h1]
      exact hant j' (by rw [hylen]; exact hj')
    · intro j' hj' hle'
      rw [hxl] at hj'
      rw [hsplit', List.append_assoc,
        factorAt_append_right y.toList (w.toList ++ z.toList) j' m (by rw [hylen]; exact hle'),
        hylen]
      apply hpost (j' - αlen)
      rw [List.length_append, hwlen, hzlen]
      omega

private theorem antemer_postmer_split_unique {k : ℕ} (w γ : List.Vector α m) (x : List α)
    {β₁ β₂ : ℕ} (hβ₁ : β₁ ≤ k - m) (hβ₂ : β₂ ≤ k - m)
    (y₁ : List.Vector α (k - m - β₁)) (z₁ : List.Vector α β₁)
    (y₂ : List.Vector α (k - m - β₂)) (z₂ : List.Vector α β₂)
    (hs₁ : x = y₁.toList ++ w.toList ++ z₁.toList)
    (hs₂ : x = y₂.toList ++ w.toList ++ z₂.toList)
    (ha₁ : isAntemer w γ y₁.toList) (ha₂ : isAntemer w γ y₂.toList) :
    β₁ = β₂ := by
  have hlen_y₁ : y₁.toList.length = k - m - β₁ := y₁.2
  have hlen_y₂ : y₂.toList.length = k - m - β₂ := y₂.2
  have hlen_w : w.toList.length = m := w.2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hy_lt : y₂.toList.length < y₁.toList.length := by omega
    have hfac1 : factorAt x y₂.toList.length m = w.toList := by
      rw [hs₂, List.append_assoc, factorAt_append_right _ _ _ _ le_rfl,
        Nat.sub_self, factorAt_def, List.drop_zero, List.take_left' hlen_w]
    have hfac2 : factorAt x y₂.toList.length m =
        factorAt (y₁.toList ++ w.toList) y₂.toList.length m := by
      rw [hs₁]
      apply factorAt_append_left
      rw [List.length_append, hlen_w]
      omega
    have hlt_ant := ha₁ y₂.toList.length hy_lt
    rw [← hfac2, hfac1] at hlt_ant
    exact lt_irrefl _ hlt_ant
  · have hy_lt : y₁.toList.length < y₂.toList.length := by omega
    have hfac1 : factorAt x y₁.toList.length m = w.toList := by
      rw [hs₁, List.append_assoc, factorAt_append_right _ _ _ _ le_rfl,
        Nat.sub_self, factorAt_def, List.drop_zero, List.take_left' hlen_w]
    have hfac2 : factorAt x y₁.toList.length m =
        factorAt (y₂.toList ++ w.toList) y₁.toList.length m := by
      rw [hs₂]
      apply factorAt_append_left
      rw [List.length_append, hlen_w]
      omega
    have hlt_ant := ha₂ y₁.toList.length hy_lt
    rw [← hfac2, hfac1] at hlt_ant
    exact lt_irrefl _ hlt_ant

private theorem exists_beta_split {k : ℕ} (hmk : m ≤ k) (γ w : List.Vector α m)
    (x : List.Vector α k) (hx : hasVigemin γ x.toList w) :
    ∃ β : ℕ, β ≤ k - m ∧
      ∃ y : List.Vector α (k - m - β), ∃ z : List.Vector α β,
        x.toList = y.toList ++ w.toList ++ z.toList ∧
        isAntemer w γ y.toList ∧
        isPostmer w γ (w.toList ++ z.toList) := by
  have hvig : vigemin γ x.toList (x.2.symm ▸ hmk) = w :=
    (hasVigemin_iff_of_le γ (x.2.symm ▸ hmk) w).mp hx
  rcases (vigemin_eq_iff_exists_antemer_postmer hmk γ w x).mp hvig with
    ⟨αlen, β, y, z, hsum, hsplit, hant, hpost⟩
  have hα : αlen = k - m - β := by omega
  subst hα
  exact ⟨β, by omega, y, z, hsplit, hant, hpost⟩

private noncomputable def decompFwd {k : ℕ} (hmk : m ≤ k) (γ w : List.Vector α m) :
    {x : List.Vector α k // hasVigemin γ x.toList w} →
      Σ β : Fin (k - m + 1),
        {y : List.Vector α (k - m - β.1) // isAntemer w γ y.toList} ×
        {u : List.Vector α (β.1 + m) // isPostmer w γ u.toList ∧ lcp u.toList w.toList = m}
  | ⟨x, hx⟩ =>
    let hex := exists_beta_split hmk γ w x hx
    let βval := Classical.choose hex
    let hspec := Classical.choose_spec hex
    let βFin : Fin (k - m + 1) := ⟨βval, Nat.lt_succ_of_le hspec.1⟩
    let y : List.Vector α (k - m - βFin.1) :=
      ⟨x.toList.take (k - m - βFin.1), by simp; omega⟩
    let u : List.Vector α (βFin.1 + m) :=
      ⟨x.toList.drop (k - m - βFin.1), by
        dsimp only [βFin]
        have h1 : βval ≤ k - m := hspec.1
        rw [List.length_drop, vec_len x]
        omega⟩
    ⟨βFin, ⟨y, by
      rcases hspec.2 with ⟨y₀, z₀, hsplit, hant, _⟩
      have hy0 : y = y₀ := by
        apply List.Vector.toList_injective
        have hlen : y₀.toList.length = k - m - βFin.1 := vec_len y₀
        change x.toList.take (k - m - βFin.1) = y₀.toList
        calc
          x.toList.take (k - m - βFin.1)
              = List.take (k - m - βFin.1) (y₀.toList ++ (w.toList ++ z₀.toList)) :=
            congrArg (fun l : List α ↦ List.take (k - m - βFin.1) l)
              (hsplit.trans (List.append_assoc y₀.toList w.toList z₀.toList))
          _ = y₀.toList := List.take_left' hlen
      rw [hy0]
      exact hant⟩,
    ⟨u, by
      rcases hspec.2 with ⟨y₀, z₀, hsplit, _, hpost⟩
      have hu0 : u.toList = w.toList ++ z₀.toList := by
        have hlen : y₀.toList.length = k - m - βFin.1 := vec_len y₀
        change x.toList.drop (k - m - βFin.1) = w.toList ++ z₀.toList
        calc
          x.toList.drop (k - m - βFin.1)
              = List.drop (k - m - βFin.1) (y₀.toList ++ (w.toList ++ z₀.toList)) :=
            congrArg (fun l : List α ↦ List.drop (k - m - βFin.1) l)
              (hsplit.trans (List.append_assoc y₀.toList w.toList z₀.toList))
          _ = w.toList ++ z₀.toList := List.drop_left' hlen
      rw [hu0]
      exact hpost,
    by
      rcases hspec.2 with ⟨y₀, z₀, hsplit, _, _⟩
      have hu0 : u.toList = w.toList ++ z₀.toList := by
        have hlen : y₀.toList.length = k - m - βFin.1 := vec_len y₀
        change x.toList.drop (k - m - βFin.1) = w.toList ++ z₀.toList
        calc
          x.toList.drop (k - m - βFin.1)
              = List.drop (k - m - βFin.1) (y₀.toList ++ (w.toList ++ z₀.toList)) :=
            congrArg (fun l : List α ↦ List.drop (k - m - βFin.1) l)
              (hsplit.trans (List.append_assoc y₀.toList w.toList z₀.toList))
          _ = w.toList ++ z₀.toList := List.drop_left' hlen
      rw [hu0]
      exact (lcp_append_of_prefix w.toList z₀.toList w.toList le_rfl List.take_length).trans
        (vec_len w)⟩⟩

private theorem decompFwd_y_toList {k : ℕ} (hmk : m ≤ k) (γ w : List.Vector α m)
    (p : {x : List.Vector α k // hasVigemin γ x.toList w}) :
    (decompFwd hmk γ w p).2.1.1.toList =
      p.1.toList.take (k - m - (decompFwd hmk γ w p).1.1) :=
  rfl

private theorem decompFwd_u_toList {k : ℕ} (hmk : m ≤ k) (γ w : List.Vector α m)
    (p : {x : List.Vector α k // hasVigemin γ x.toList w}) :
    (decompFwd hmk γ w p).2.2.1.toList =
      p.1.toList.drop (k - m - (decompFwd hmk γ w p).1.1) :=
  rfl

private noncomputable def decompInv {k : ℕ} (hmk : m ≤ k) (γ w : List.Vector α m) :
    (Σ β : Fin (k - m + 1),
      {y : List.Vector α (k - m - β.1) // isAntemer w γ y.toList} ×
      {u : List.Vector α (β.1 + m) // isPostmer w γ u.toList ∧ lcp u.toList w.toList = m}) →
    {x : List.Vector α k // hasVigemin γ x.toList w}
  | ⟨β, ⟨y, hy⟩, ⟨u, hu_post, hu_lcp⟩⟩ =>
    let x : List.Vector α k :=
      ⟨y.toList ++ u.toList, by simp; omega⟩
    ⟨x, by
      rw [hasVigemin_iff_of_le γ (x.2.symm ▸ hmk) w,
        vigemin_eq_iff_exists_antemer_postmer hmk γ w x]
      have hutake : u.toList.take m = w.toList := by
        have ht := take_lcp_eq u.toList w.toList
        rw [hu_lcp, List.take_of_length_le (le_of_eq (vec_len w))] at ht
        exact ht
      have husplit : u.toList = w.toList ++ u.toList.drop m := by
        conv_lhs => rw [← List.take_append_drop m u.toList, hutake]
      refine ⟨k - m - β.1, β.1, y, ⟨u.toList.drop m, by simp⟩,
        Nat.sub_add_cancel (Nat.lt_succ_iff.mp β.2), ?_, hy, ?_⟩
      · change y.toList ++ u.toList = y.toList ++ w.toList ++ u.toList.drop m
        conv_lhs => rw [husplit]
        rw [List.append_assoc]
      · change isPostmer w γ (w.toList ++ u.toList.drop m)
        rw [← husplit]
        exact hu_post⟩

private theorem decomp_left_inv {k : ℕ} (hmk : m ≤ k) (γ w : List.Vector α m) :
    Function.LeftInverse (decompInv hmk γ w) (decompFwd hmk γ w) := by
  rintro ⟨x, hx⟩
  ext1
  apply List.Vector.toList_injective
  exact List.take_append_drop _ x.toList

private theorem decomp_right_inv {k : ℕ} (hmk : m ≤ k) (γ w : List.Vector α m) :
    Function.RightInverse (decompInv hmk γ w) (decompFwd hmk γ w) := by
  rintro ⟨β, ⟨y, hy⟩, ⟨u, hu_post, hu_lcp⟩⟩
  have hutake : u.toList.take m = w.toList := by
    have ht := take_lcp_eq u.toList w.toList
    rw [hu_lcp, List.take_of_length_le (le_of_eq (vec_len w))] at ht
    exact ht
  have husplit : u.toList = w.toList ++ u.toList.drop m := by
    conv_lhs => rw [← List.take_append_drop m u.toList, hutake]
  have hsplit1 : y.toList ++ u.toList = y.toList ++ w.toList ++ u.toList.drop m := by
    conv_lhs => rw [husplit]
    rw [List.append_assoc]
  have hβ_eq : (decompFwd hmk γ w (decompInv hmk γ w
      ⟨β, ⟨y, hy⟩, ⟨u, hu_post, hu_lcp⟩⟩)).1 = β := by
    apply Fin.ext
    set p := decompInv hmk γ w ⟨β, ⟨y, hy⟩, ⟨u, hu_post, hu_lcp⟩⟩
    have hspec := Classical.choose_spec (exists_beta_split hmk γ w p.1 p.2)
    rcases hspec.2 with ⟨y', z', hsplit', hant', _⟩
    exact antemer_postmer_split_unique w γ (y.toList ++ u.toList)
      hspec.1 (Nat.lt_succ_iff.mp β.2) y' z' y ⟨u.toList.drop m, by simp⟩
      hsplit' hsplit1 hant' hy
  have hy_eq : (decompFwd hmk γ w (decompInv hmk γ w
      ⟨β, ⟨y, hy⟩, ⟨u, hu_post, hu_lcp⟩⟩)).2.1.1.toList = y.toList := by
    rw [decompFwd_y_toList, hβ_eq]
    exact List.take_left' y.2
  have hu_eq : (decompFwd hmk γ w (decompInv hmk γ w
      ⟨β, ⟨y, hy⟩, ⟨u, hu_post, hu_lcp⟩⟩)).2.2.1.toList = u.toList := by
    rw [decompFwd_u_toList, hβ_eq]
    exact List.drop_left' y.2
  rcases hres : decompFwd hmk γ w (decompInv hmk γ w
      ⟨β, ⟨y, hy⟩, ⟨u, hu_post, hu_lcp⟩⟩) with
    ⟨β', ⟨y', hy'⟩, ⟨u', hu'_post, hu'_lcp⟩⟩
  rw [hres] at hβ_eq hy_eq hu_eq
  subst hβ_eq
  congr 1
  ext1
  · exact Subtype.ext (List.Vector.toList_injective hy_eq)
  · exact Subtype.ext (List.Vector.toList_injective hu_eq)

/-- For `m ≤ k`, the number of `k`-mers with leftmost vigemin `w` under key `γ` decomposes as
$\pi_k^\gamma(w) = \sum_{\beta=0}^{k-m} A(k - m - \beta) \cdot P_m(\beta + m)$. -/
theorem piCount_eq_sum_antemer_postmer [Fintype α]
    (k : ℕ) (hmk : m ≤ k) (γ w : List.Vector α m) :
    piCount k γ w =
      ∑ β ∈ Finset.range (k - m + 1),
        antemerCount w γ (k - m - β) * postmerCountPrefix w γ m (β + m) := by
  have heq :
      {x : List.Vector α k // hasVigemin γ x.toList w} ≃
      Σ β : Finset.range (k - m + 1),
        {y : List.Vector α (k - m - β.1) // isAntemer w γ y.toList} ×
        {u : List.Vector α (β.1 + m) // isPostmer w γ u.toList ∧ lcp u.toList w.toList = m} := by
    let eFin : Fin (k - m + 1) ≃ Finset.range (k - m + 1) :=
      { toFun := fun i ↦ ⟨i.1, Finset.mem_range.mpr i.2⟩
        invFun := fun i ↦ ⟨i.1, Finset.mem_range.mp i.2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    refine Equiv.trans ⟨decompFwd hmk γ w, decompInv hmk γ w,
      decomp_left_inv hmk γ w, decomp_right_inv hmk γ w⟩ ?_
    exact Equiv.sigmaCongrLeft (β := fun β : Finset.range (k - m + 1) ↦
      {y : List.Vector α (k - m - β.1) // isAntemer w γ y.toList} ×
      {u : List.Vector α (β.1 + m) // isPostmer w γ u.toList ∧ lcp u.toList w.toList = m}) eFin
  have hcard := Fintype.card_congr heq
  rw [Fintype.card_subtype, Fintype.card_sigma, Finset.univ_eq_attach] at hcard
  rw [Finset.sum_attach (Finset.range (k - m + 1)) (fun β ↦
    Fintype.card ({y : List.Vector α (k - m - β) // isAntemer w γ y.toList} ×
      {u : List.Vector α (β + m) // isPostmer w γ u.toList ∧ lcp u.toList w.toList = m}))] at hcard
  rw [piCount_def, hcard]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_subtype,
    antemerCount_def, postmerCountPrefix_def]

/-- Antidiagonal decomposition of `piCount k γ w` for `m ≤ k`:
$\pi_k^\gamma(w) = \sum_{(\alpha, \beta) \in \mathrm{antidiagonal}(k - m)}
A(\alpha) P_m(\beta + m)$. -/
theorem piCount_eq_sum_antidiagonal [Fintype α]
    (k : ℕ) (hmk : m ≤ k) (γ w : List.Vector α m) :
    piCount k γ w =
      ∑ ab ∈ Finset.antidiagonal (k - m),
        antemerCount w γ ab.1 * postmerCountPrefix w γ m (ab.2 + m) := by
  rw [piCount_eq_sum_antemer_postmer k hmk γ w]
  symm
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ antemerCount w γ a * postmerCountPrefix w γ m (b + m)) (k - m)]
  rw [← Finset.sum_range_reflect]
  simp only [Nat.succ_sub_succ_eq_sub, tsub_zero]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hβ
  have hsub : k - m - (k - m - β) = β := by omega
  rw [hsub, mul_comm]

end Decomposition

end Papers.arxiv_2602_03337
