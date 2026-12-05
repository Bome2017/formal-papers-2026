module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, Matthias Beck,
   "Bergeron's conjecture & a tale of two binomial coefficients", arXiv:2607.04050,
   https://arxiv.org/abs/2607.04050. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.GammaBinomial
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod

/-!
# Combinatorial Double-Counting Proofs of Binomial Inequalities

This module formalizes the combinatorial section of Tewodros Amdeberhan and Matthias Beck,
*"Bergeron's Conjecture & A Tale of Two Binomial Coefficients"* (`arXiv:2607.04050`).

The proof establishes the binomial inequality
$$\binom{b + \beta a}{b} \ge \binom{a + \beta b}{a}$$
for integers $1 \le a < b$ and $\beta \ge 2$ via an explicit subset-linking double-counting
construction on disjoint finite sets $U$ and $V$ with $S = U \cup V$, combined with induction on
$\beta$ starting from the $\beta = 2$ base case.

## Main declarations

* `Papers.arxiv_2607_04050.div_add_mod_decomposition` and Euclidean division-algorithm
  cardinality rewrites connecting $b = n a + r$ to $|U|$, $|V|$, $|S|$, and $|B \cup V|$.
* `Papers.arxiv_2607_04050.familyA`, `Papers.arxiv_2607_04050.familyB`, and
  `Papers.arxiv_2607_04050.linkedPairs`: the explicit finite collections $\mathcal{A}$,
  $\mathcal{B}$, and linked pairs $E = \{(A, B) \in \mathcal{A} \times \mathcal{B} : A \cap U
  \subseteq B\}$.
* `Papers.arxiv_2607_04050.card_fiber_familyB`,
  `Papers.arxiv_2607_04050.card_linkedPairs_eq`: exact $\mathcal{B}$-side count of linked pairs.
* `Papers.arxiv_2607_04050.card_fiber_familyA`,
  `Papers.arxiv_2607_04050.le_card_fiber_familyA`,
  `Papers.arxiv_2607_04050.le_card_linkedPairs`: $\mathcal{A}$-side lower bound on linked pairs.
* `Papers.arxiv_2607_04050.choose_add_two_mul_ge`,
  `Papers.arxiv_2607_04050.int_choose_add_two_mul_ge`: the $\beta = 2$ combinatorial inequality.
* `Papers.arxiv_2607_04050.choose_add_nat_mul_ge`,
  `Papers.arxiv_2607_04050.choose_add_nat_mul_ge_of_one_le`,
  `Papers.arxiv_2607_04050.int_choose_add_int_mul_ge`,
  `Papers.arxiv_2607_04050.int_choose_add_int_mul_ge_of_one_le`: the general integer $\beta \ge 2$
  (and $\beta \ge 1$) inequalities proved by induction on $\beta$.

## Source correspondence

Source file: `bergeron.tex`, Section 4 (`\label{sec:combin1}`,
lines 309–458):
* Lines 315–380: `choose_add_two_mul_ge`, `int_choose_add_two_mul_ge`.
* Lines 384–458 (Theorem 5): `choose_add_nat_mul_ge`, `int_choose_add_int_mul_ge` (with the
  $\beta = 1$ remark on line 313 in `choose_add_nat_mul_ge_of_one_le` and
  `int_choose_add_int_mul_ge_of_one_le`).
* Lines 320–378 and 389–456: `div_add_mod_decomposition`, `familyA`, `familyB`, `linkedPairs`,
  `card_linkedPairs_eq`, and `le_card_linkedPairs`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_04050

/-! ### Division-algorithm decomposition and cardinality rewrites -/

/-- Euclidean division decomposition of $b$ by $a$ when $1 \le a < b$: writing $b = n a + r$
with $n = b / a \ge 1$ and $0 \le r = b \bmod a < a$. -/
theorem div_add_mod_decomposition {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    1 ≤ b / a ∧ b % a < a ∧ b = (b / a) * a + b % a := by
  refine ⟨?_, Nat.mod_lt b ha, ?_⟩
  · exact Nat.div_pos hab.le ha
  · rw [mul_comm]
    exact (Nat.div_add_mod b a).symm

/-- Cardinality rewrite for $|U| = (n + \beta) a + r = b + \beta a$ when $b = n a + r$. -/
theorem card_U_eq_of_div_add_mod {a b n r β : ℕ} (hb : b = n * a + r) :
    (n + β) * a + r = b + β * a := by
  rw [hb]
  ring

/-- Cardinality rewrite for $|V| = (\beta - 1) ((n - 1) a + r) = (\beta - 1)(b - a)$ when
$b = n a + r$ and $1 \le n$. -/
theorem card_V_eq_of_div_add_mod {a b n r β : ℕ} (hb : b = n * a + r) (hn : 1 ≤ n) :
    (β - 1) * ((n - 1) * a + r) = (β - 1) * (b - a) := by
  have hba : b - a = (n - 1) * a + r := by
    zify [hn, show a ≤ b by nlinarith]
    rw [hb]
    push_cast
    ring
  rw [hba]

/-- Cardinality rewrite for $|S| = |U| + |V| = (\beta n + 1) a + \beta r = a + \beta b$ when
$b = n a + r$ and $1 \le n$, $1 \le \beta$. -/
theorem card_S_eq_of_div_add_mod {a b n r β : ℕ} (hb : b = n * a + r) (hn : 1 ≤ n)
    (hβ : 1 ≤ β) :
    (b + β * a) + (β - 1) * (b - a) = a + β * b ∧
      (β * n + 1) * a + β * r = a + β * b := by
  have hab : a ≤ b := by
    rw [hb]
    nlinarith
  constructor
  · zify [hab, hβ]
    ring
  · rw [hb]
    ring

/-- Cardinality rewrite for $|B \cup V| = ((\beta - 1) n + 1) a + (\beta - 1) r = a + (\beta - 1) b$
when $b = n a + r$, $1 \le n$, and $1 \le \beta$. -/
theorem card_BV_eq_of_div_add_mod {a b n r β : ℕ} (hb : b = n * a + r) (hn : 1 ≤ n)
    (hβ : 1 ≤ β) :
    β * a + (β - 1) * (b - a) = a + (β - 1) * b ∧
      ((β - 1) * n + 1) * a + (β - 1) * r = a + (β - 1) * b := by
  have hab : a ≤ b := by
    rw [hb]
    nlinarith
  constructor
  · zify [hab, hβ]
    ring
  · rw [hb]
    ring

/-! ### Explicit subset-linking incidence construction -/

section Incidence

variable {α : Type*}

/-- The family $\mathcal{B}$ of all $m$-element subsets of $U$. -/
@[expose] def familyB (U : Finset α) (m : ℕ) : Finset (Finset α) :=
  U.powersetCard m

/-- Definitional expansion of `familyB`. -/
theorem familyB_def (U : Finset α) (m : ℕ) :
    familyB U m = U.powersetCard m :=
  rfl

/-- Membership characterization for `familyB`. -/
@[simp, grind =]
theorem mem_familyB {U : Finset α} {m : ℕ} {B : Finset α} :
    B ∈ familyB U m ↔ B ⊆ U ∧ B.card = m := by
  rw [familyB_def, Finset.mem_powersetCard]

/-- Cardinality of `familyB`. -/
theorem card_familyB (U : Finset α) (m : ℕ) :
    (familyB U m).card = U.card.choose m := by
  rw [familyB_def, Finset.card_powersetCard]

section Decidable

variable [DecidableEq α]

/-- The family $\mathcal{A}$ of all $a$-element subsets of $U \cup V$. -/
@[expose] def familyA (U V : Finset α) (a : ℕ) : Finset (Finset α) :=
  (U ∪ V).powersetCard a

/-- Definitional expansion of `familyA`. -/
theorem familyA_def (U V : Finset α) (a : ℕ) :
    familyA U V a = (U ∪ V).powersetCard a :=
  rfl

/-- Membership characterization for `familyA`. -/
@[simp, grind =]
theorem mem_familyA {U V : Finset α} {a : ℕ} {A : Finset α} :
    A ∈ familyA U V a ↔ A ⊆ U ∪ V ∧ A.card = a := by
  rw [familyA_def, Finset.mem_powersetCard]

/-- Cardinality of `familyA` when $U$ and $V$ are disjoint. -/
theorem card_familyA {U V : Finset α} (hUV : Disjoint U V) (a : ℕ) :
    (familyA U V a).card = (U.card + V.card).choose a := by
  rw [familyA_def, Finset.card_powersetCard, Finset.card_union_of_disjoint hUV]

/-- The set of linked pairs $(A, B) \in \mathcal{A} \times \mathcal{B}$ satisfying
$A \cap U \subseteq B$. -/
@[expose] def linkedPairs (U V : Finset α) (a m : ℕ) : Finset (Finset α × Finset α) :=
  ((familyA U V a) ×ˢ (familyB U m)).filter (fun p ↦ p.1 ∩ U ⊆ p.2)

/-- Definitional expansion of `linkedPairs`. -/
theorem linkedPairs_def (U V : Finset α) (a m : ℕ) :
    linkedPairs U V a m =
      ((familyA U V a) ×ˢ (familyB U m)).filter (fun p ↦ p.1 ∩ U ⊆ p.2) :=
  rfl

/-- Membership characterization for `linkedPairs`. -/
@[simp, grind =]
theorem mem_linkedPairs {U V : Finset α} {a m : ℕ} {p : Finset α × Finset α} :
    p ∈ linkedPairs U V a m ↔ p.1 ∈ familyA U V a ∧ p.2 ∈ familyB U m ∧ p.1 ∩ U ⊆ p.2 := by
  rw [linkedPairs_def, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- For a fixed $B \in \mathcal{B}$ (with $U$ and $V$ disjoint), the subsets $A \in \mathcal{A}$
linked to $B$ are precisely the $a$-element subsets of $B \cup V$. -/
theorem filter_familyA_inter_subset_eq {U V : Finset α} (hUV : Disjoint U V) {a m : ℕ}
    {B : Finset α} (hB : B ∈ familyB U m) :
    (familyA U V a).filter (fun A ↦ A ∩ U ⊆ B) = (B ∪ V).powersetCard a := by
  rw [mem_familyB] at hB
  ext A
  simp only [Finset.mem_filter, mem_familyA, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hA_sub, hA_card⟩, hAU⟩
    refine ⟨fun x hx ↦ ?_, hA_card⟩
    rcases Finset.mem_union.mp (hA_sub hx) with hxU | hxV
    · exact Finset.mem_union_left V (hAU (Finset.mem_inter.mpr ⟨hx, hxU⟩))
    · exact Finset.mem_union_right B hxV
  · rintro ⟨hA_sub, hA_card⟩
    have hBV_sub : B ∪ V ⊆ U ∪ V :=
      Finset.union_subset (hB.1.trans Finset.subset_union_left) Finset.subset_union_right
    refine ⟨⟨Finset.Subset.trans hA_sub hBV_sub, hA_card⟩, ?_⟩
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxA, hxU⟩
    rcases Finset.mem_union.mp (hA_sub hxA) with hxB | hxV
    · exact hxB
    · exact False.elim (Finset.disjoint_left.mp hUV hxU hxV)

/-- Counting from the $\mathcal{B}$-side: each $B \in \mathcal{B}$ links to exactly
$\binom{m + |V|}{a}$ subsets $A \in \mathcal{A}$. -/
theorem card_fiber_familyB {U V : Finset α} (hUV : Disjoint U V) {a m : ℕ} {B : Finset α}
    (hB : B ∈ familyB U m) :
    ((familyA U V a).filter (fun A ↦ A ∩ U ⊆ B)).card = (m + V.card).choose a := by
  rw [filter_familyA_inter_subset_eq hUV hB, Finset.card_powersetCard]
  rw [mem_familyB] at hB
  have hBV : Disjoint B V := Finset.disjoint_of_subset_left hB.1 hUV
  rw [Finset.card_union_of_disjoint hBV, hB.2]

/-- Exact $\mathcal{B}$-side count of all linked pairs:
$|E| = \binom{|U|}{m} \binom{m + |V|}{a}$. -/
theorem card_linkedPairs_eq {U V : Finset α} (hUV : Disjoint U V) (a m : ℕ) :
    (linkedPairs U V a m).card = U.card.choose m * (m + V.card).choose a := by
  rw [linkedPairs_def, Finset.card_filter, Finset.sum_product_right]
  have hsum :
      ∑ B ∈ familyB U m, ∑ A ∈ familyA U V a, (if A ∩ U ⊆ B then 1 else 0) =
        ∑ B ∈ familyB U m, (m + V.card).choose a := by
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    rw [← Finset.card_filter, card_fiber_familyB hUV hB]
  rw [hsum, Finset.sum_const, smul_eq_mul, card_familyB]

/-- Counting from the $\mathcal{A}$-side: for $A \in \mathcal{A}$ with $|A \cap U| \le m$, the
number of subsets $B \in \mathcal{B}$ linked to $A$ equals
$\binom{|U| - |A \cap U|}{m - |A \cap U|}$. -/
theorem card_fiber_familyA (U : Finset α) {m : ℕ} (A : Finset α) (hkm : (A ∩ U).card ≤ m) :
    ((familyB U m).filter (fun B ↦ A ∩ U ⊆ B)).card =
      (U.card - (A ∩ U).card).choose (m - (A ∩ U).card) := by
  have hAU : A ∩ U ⊆ U := Finset.inter_subset_right
  rw [← Finset.card_sdiff_of_subset hAU, ← Finset.card_powersetCard]
  refine Finset.card_nbij' (fun B ↦ B \ (A ∩ U)) (fun C ↦ (A ∩ U) ∪ C) ?_ ?_ ?_ ?_
  · intro B hB
    simp only [Finset.mem_coe, Finset.mem_filter, mem_familyB, Finset.mem_powersetCard] at hB ⊢
    rcases hB with ⟨⟨hBU, hBm⟩, hAUB⟩
    refine ⟨Finset.sdiff_subset_sdiff hBU Finset.Subset.rfl, ?_⟩
    rw [Finset.card_sdiff_of_subset hAUB, hBm]
  · intro C hC
    simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.mem_filter, mem_familyB] at hC ⊢
    rcases hC with ⟨hCU, hCcard⟩
    have hdisj : Disjoint (A ∩ U) C :=
      Finset.disjoint_left.mpr fun _x hx hxC ↦ (Finset.mem_sdiff.mp (hCU hxC)).2 hx
    refine ⟨⟨Finset.union_subset hAU (Finset.Subset.trans hCU Finset.sdiff_subset), ?_⟩,
      Finset.subset_union_left⟩
    rw [Finset.card_union_of_disjoint hdisj, hCcard, Nat.add_sub_cancel' hkm]
  · intro B hB
    simp only [Finset.mem_coe, Finset.mem_filter] at hB
    exact Finset.union_sdiff_of_subset hB.2
  · intro C hC
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hC
    have hdisj : Disjoint (A ∩ U) C :=
      Finset.disjoint_left.mpr fun _x hx hxC ↦ (Finset.mem_sdiff.mp (hC.1 hxC)).2 hx
    exact Finset.union_sdiff_cancel_left hdisj

/-- Lower bound on the $\mathcal{A}$-side fiber cardinality: when $a \le m \le |U|$ and
$A \in \mathcal{A}$, at least $\binom{|U| - a}{m - a}$ subsets $B \in \mathcal{B}$ link to $A$. -/
theorem le_card_fiber_familyA {U V : Finset α} {a m : ℕ} (ham : a ≤ m) (hmU : m ≤ U.card)
    {A : Finset α} (hA : A ∈ familyA U V a) :
    (U.card - a).choose (m - a) ≤ ((familyB U m).filter (fun B ↦ A ∩ U ⊆ B)).card := by
  rw [mem_familyA] at hA
  have hk : (A ∩ U).card ≤ a := by
    calc
      (A ∩ U).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
      _ = a := hA.2
  rw [card_fiber_familyA U A (hk.trans ham)]
  have hmk : m - (A ∩ U).card ≤ U.card - (A ∩ U).card :=
    Nat.sub_le_sub_right hmU _
  have hma : m - a ≤ U.card - a := Nat.sub_le_sub_right hmU a
  rw [← Nat.choose_symm hmk, ← Nat.choose_symm hma]
  have hsub1 : U.card - (A ∩ U).card - (m - (A ∩ U).card) = U.card - m := by omega
  have hsub2 : U.card - a - (m - a) = U.card - m := by omega
  rw [hsub1, hsub2]
  exact Nat.choose_le_choose (U.card - m) (Nat.sub_le_sub_left hk U.card)

/-- $\mathcal{A}$-side lower bound on all linked pairs when $U$ and $V$ are disjoint and
$a \le m \le |U|$: $\binom{|U| + |V|}{a} \binom{|U| - a}{m - a} \le |E|$. -/
theorem le_card_linkedPairs {U V : Finset α} (hUV : Disjoint U V) {a m : ℕ} (ham : a ≤ m)
    (hmU : m ≤ U.card) :
    (U.card + V.card).choose a * (U.card - a).choose (m - a) ≤ (linkedPairs U V a m).card := by
  rw [linkedPairs_def, Finset.card_filter, Finset.sum_product]
  have hle :
      ∑ A ∈ familyA U V a, (U.card - a).choose (m - a) ≤
        ∑ A ∈ familyA U V a, ∑ B ∈ familyB U m, (if A ∩ U ⊆ B then 1 else 0) := by
    refine Finset.sum_le_sum fun A hA ↦ ?_
    rw [← Finset.card_filter]
    exact le_card_fiber_familyA ham hmU hA
  calc
    (U.card + V.card).choose a * (U.card - a).choose (m - a)
      = (familyA U V a).card * (U.card - a).choose (m - a) := by rw [card_familyA hUV a]
    _ = ∑ _A ∈ familyA U V a, (U.card - a).choose (m - a) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ A ∈ familyA U V a, ∑ B ∈ familyB U m, (if A ∩ U ⊆ B then 1 else 0) := hle

end Decidable

/-- Combined double-counting inequality on arbitrary disjoint finite sets $U, V$ with
$a \le m \le |U|$:
$\binom{|U| + |V|}{a} \binom{|U| - a}{m - a} \le \binom{|U|}{m} \binom{m + |V|}{a}$. -/
theorem card_linkedPairs_ineq {U V : Finset α} (hUV : Disjoint U V) {a m : ℕ} (ham : a ≤ m)
    (hmU : m ≤ U.card) :
    (U.card + V.card).choose a * (U.card - a).choose (m - a) ≤
      U.card.choose m * (m + V.card).choose a := by
  classical
  calc
    (U.card + V.card).choose a * (U.card - a).choose (m - a)
      ≤ (linkedPairs U V a m).card := le_card_linkedPairs hUV ham hmU
    _ = U.card.choose m * (m + V.card).choose a := card_linkedPairs_eq hUV a m

end Incidence

/-! ### Instantiation on canonical disjoint finite sets -/

/-- Canonical finite set $U \subseteq \mathrm{Fin}\,u \oplus \mathrm{Fin}\,v$ of size $u$. -/
@[expose] def canonU (u v : ℕ) : Finset (Fin u ⊕ Fin v) :=
  Finset.univ.map Function.Embedding.inl

/-- Canonical finite set $V \subseteq \mathrm{Fin}\,u \oplus \mathrm{Fin}\,v$ of size $v$. -/
@[expose] def canonV (u v : ℕ) : Finset (Fin u ⊕ Fin v) :=
  Finset.univ.map Function.Embedding.inr

/-- Definitional expansion of `canonU`. -/
theorem canonU_def (u v : ℕ) :
    canonU u v = Finset.univ.map Function.Embedding.inl :=
  rfl

/-- Definitional expansion of `canonV`. -/
theorem canonV_def (u v : ℕ) :
    canonV u v = Finset.univ.map Function.Embedding.inr :=
  rfl

/-- Disjointness of the canonical finite sets `canonU u v` and `canonV u v`. -/
theorem disjoint_canonU_canonV (u v : ℕ) : Disjoint (canonU u v) (canonV u v) := by
  rw [canonU_def, canonV_def, Finset.disjoint_left]
  intro x hxU hxV
  rw [Finset.mem_map] at hxU hxV
  rcases hxU with ⟨i, -, rfl⟩
  rcases hxV with ⟨j, -, h⟩
  cases h

/-- Cardinality of `canonU u v`. -/
@[simp, grind =]
theorem card_canonU (u v : ℕ) : (canonU u v).card = u := by
  rw [canonU_def, Finset.card_map, Finset.card_fin]

/-- Cardinality of `canonV u v`. -/
@[simp, grind =]
theorem card_canonV (u v : ℕ) : (canonV u v).card = v := by
  rw [canonV_def, Finset.card_map, Finset.card_fin]

/-- Numerical double-counting inequality obtained by instantiating `card_linkedPairs_ineq` on
`canonU u v` and `canonV u v`: for $a \le m \le u$ and any $v$,
$\binom{u + v}{a} \binom{u - a}{m - a} \le \binom{u}{m} \binom{m + v}{a}$. -/
theorem choose_mul_choose_le_choose_mul_choose {u v a m : ℕ} (ham : a ≤ m) (hmU : m ≤ u) :
    (u + v).choose a * (u - a).choose (m - a) ≤ u.choose m * (m + v).choose a := by
  have hineq := card_linkedPairs_ineq (disjoint_canonU_canonV u v) ham (by simpa using hmU)
  simpa using hineq

/-! ### Base case ($\beta = 2$) and inductive proof for integer $\beta \ge 2$ -/

/-- Combinatorial proof of the $\beta = 2$ binomial inequality: for integers $1 \le a < b$,
$$\binom{a + 2 b}{a} \le \binom{b + 2 a}{b}.$$ -/
theorem choose_add_two_mul_ge {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    (a + 2 * b).choose a ≤ (b + 2 * a).choose b := by
  have h1 : a ≤ 2 * a := by omega
  have h2 : 2 * a ≤ b + 2 * a := by omega
  have hineq := choose_mul_choose_le_choose_mul_choose (u := b + 2 * a) (v := b - a) h1 h2
  have huv : b + 2 * a + (b - a) = a + 2 * b := by omega
  have hua : b + 2 * a - a = b + a := by omega
  have hma : 2 * a - a = a := by omega
  have hmv : 2 * a + (b - a) = b + a := by omega
  have hsymm : (b + 2 * a).choose (2 * a) = (b + 2 * a).choose b := by
    rw [← Nat.choose_symm h2]
    congr 1
    omega
  rw [huv, hua, hma, hmv, hsymm] at hineq
  have hpos : 0 < (b + a).choose a := Nat.choose_pos (by omega)
  exact Nat.le_of_mul_le_mul_right hineq hpos

/-- Division-algorithm form of the $\beta = 2$ inequality with $n = b / a$ and $r = b \bmod a$:
$$\binom{(2 n + 1) a + 2 r}{a} \le \binom{(n + 2) a + r}{2 a}.$$ -/
theorem choose_add_two_mul_ge_div {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    let n := b / a
    let r := b % a
    ((2 * n + 1) * a + 2 * r).choose a ≤ ((n + 2) * a + r).choose (2 * a) := by
  dsimp only
  have hdec := div_add_mod_decomposition ha hab
  have h1 : (2 * (b / a) + 1) * a + 2 * (b % a) = a + 2 * b := by
    have hb := hdec.2.2
    linarith
  have h2 : (b / a + 2) * a + b % a = b + 2 * a := by
    have hb := hdec.2.2
    linarith
  have h3 : ((b / a + 2) * a + b % a).choose (2 * a) = (b + 2 * a).choose b := by
    rw [h2, ← Nat.choose_symm (by omega : 2 * a ≤ b + 2 * a)]
    congr 1
    omega
  rw [h1, h3]
  exact choose_add_two_mul_ge ha hab

/-- Integer-binder version of the $\beta = 2$ binomial inequality: for integers $1 \le a < b$,
$$\binom{a + 2 b}{a}_\Gamma \le \binom{b + 2 a}{b}_\Gamma.$$ -/
theorem int_choose_add_two_mul_ge {a b : ℤ} (ha : 1 ≤ a) (hab : a < b) :
    Real.gammaChoose ((a + 2 * b : ℤ) : ℝ) (a : ℝ) ≤
      Real.gammaChoose ((b + 2 * a : ℤ) : ℝ) (b : ℝ) := by
  lift a to ℕ using (by omega)
  lift b to ℕ using (by omega)
  have ha' : 1 ≤ a := by omega
  have hab' : a < b := by omega
  have hnat := choose_add_two_mul_ge ha' hab'
  have hL : (((a : ℤ) + 2 * (b : ℤ) : ℤ) : ℝ) = ((a + 2 * b : ℕ) : ℝ) := by push_cast; ring
  have hR : (((b : ℤ) + 2 * (a : ℤ) : ℤ) : ℝ) = ((b + 2 * a : ℕ) : ℝ) := by push_cast; ring
  rw [hL, hR]
  norm_cast
  rw [Real.gammaChoose_natCast, Real.gammaChoose_natCast]
  exact Nat.cast_le.mpr hnat

/-- Combinatorial proof of the general integer-$\beta$ binomial inequality by induction on
$\beta \ge 2$: for integers $1 \le a < b$ and $\beta \ge 2$,
$$\binom{a + \beta b}{a} \le \binom{b + \beta a}{b}.$$ -/
theorem choose_add_nat_mul_ge {a b β : ℕ} (ha : 1 ≤ a) (hab : a < b) (hβ : 2 ≤ β) :
    (a + β * b).choose a ≤ (b + β * a).choose b := by
  induction β, hβ using Nat.le_induction with
  | base => exact choose_add_two_mul_ge ha hab
  | succ β hβ ih =>
    have h1 : a ≤ (β + 1) * a := by
      calc
        a = 1 * a := (one_mul a).symm
        _ ≤ (β + 1) * a := Nat.mul_le_mul_right a (by omega)
    have h2 : (β + 1) * a ≤ b + (β + 1) * a := Nat.le_add_left _ _
    have hineq :=
      choose_mul_choose_le_choose_mul_choose (u := b + (β + 1) * a) (v := β * (b - a)) h1 h2
    have huv : b + (β + 1) * a + β * (b - a) = a + (β + 1) * b := by
      zify [hab.le]
      ring
    have hua : b + (β + 1) * a - a = b + β * a := by
      calc
        b + (β + 1) * a - a = b + β * a + a - a := by ring_nf
        _ = b + β * a := Nat.add_sub_cancel _ _
    have hma : (β + 1) * a - a = β * a := by
      calc
        (β + 1) * a - a = β * a + a - a := by ring_nf
        _ = β * a := Nat.add_sub_cancel _ _
    have hmv : (β + 1) * a + β * (b - a) = a + β * b := by
      zify [hab.le]
      ring
    have hsymm_u : (b + (β + 1) * a).choose ((β + 1) * a) = (b + (β + 1) * a).choose b := by
      rw [← Nat.choose_symm h2, Nat.add_sub_cancel]
    have hsymm_ih : (b + β * a).choose (β * a) = (b + β * a).choose b := by
      rw [← Nat.choose_symm (Nat.le_add_left (β * a) b), Nat.add_sub_cancel]
    rw [huv, hua, hma, hmv, hsymm_u, hsymm_ih] at hineq
    have hcomb :
        (a + (β + 1) * b).choose a * (a + β * b).choose a ≤
          (b + (β + 1) * a).choose b * (a + β * b).choose a :=
      le_trans (Nat.mul_le_mul_left _ ih) hineq
    have hpos : 0 < (a + β * b).choose a := Nat.choose_pos (Nat.le_add_right a (β * b))
    exact Nat.le_of_mul_le_mul_right hcomb hpos

/-- Division-algorithm form of the general integer-$\beta$ inequality with $n = b / a$ and
$r = b \bmod a$:
$$\binom{(\beta n + 1) a + \beta r}{a} \le \binom{(n + \beta) a + r}{\beta a}.$$ -/
theorem choose_add_nat_mul_ge_div {a b β : ℕ} (ha : 1 ≤ a) (hab : a < b) (hβ : 2 ≤ β) :
    let n := b / a
    let r := b % a
    ((β * n + 1) * a + β * r).choose a ≤ ((n + β) * a + r).choose (β * a) := by
  dsimp only
  have hdec := div_add_mod_decomposition ha hab
  have h1 : (β * (b / a) + 1) * a + β * (b % a) = a + β * b := by
    have hb := hdec.2.2
    nlinarith
  have h2 : (b / a + β) * a + b % a = b + β * a := by
    have hb := hdec.2.2
    linarith
  have h3 : ((b / a + β) * a + b % a).choose (β * a) = (b + β * a).choose b := by
    rw [h2, ← Nat.choose_symm (Nat.le_add_left (β * a) b), Nat.add_sub_cancel]
  rw [h1, h3]
  exact choose_add_nat_mul_ge ha hab hβ

/-- Extension of the combinatorial binomial inequality to all integers $\beta \ge 1$ (including
the equality case $\beta = 1$). -/
theorem choose_add_nat_mul_ge_of_one_le {a b β : ℕ} (ha : 1 ≤ a) (hab : a < b) (hβ : 1 ≤ β) :
    (a + β * b).choose a ≤ (b + β * a).choose b := by
  rcases eq_or_lt_of_le hβ with rfl | hgt
  · simp only [one_mul]
    rw [add_comm b a, ← Nat.choose_symm (Nat.le_add_right a b), Nat.add_sub_cancel_left]
  · exact choose_add_nat_mul_ge ha hab hgt

/-- Integer-binder version of the general combinatorial binomial inequality: for integers
$1 \le a < b$ and $\beta \ge 2$,
$$\binom{a + \beta b}{a}_\Gamma \le \binom{b + \beta a}{b}_\Gamma.$$ -/
theorem int_choose_add_int_mul_ge {a b β : ℤ} (ha : 1 ≤ a) (hab : a < b) (hβ : 2 ≤ β) :
    Real.gammaChoose ((a + β * b : ℤ) : ℝ) (a : ℝ) ≤
      Real.gammaChoose ((b + β * a : ℤ) : ℝ) (b : ℝ) := by
  lift a to ℕ using (by omega)
  lift b to ℕ using (by omega)
  lift β to ℕ using (by omega)
  have ha' : 1 ≤ a := by omega
  have hab' : a < b := by omega
  have hβ' : 2 ≤ β := by omega
  have hnat := choose_add_nat_mul_ge ha' hab' hβ'
  have hL : (((a : ℤ) + (β : ℤ) * (b : ℤ) : ℤ) : ℝ) = ((a + β * b : ℕ) : ℝ) := by
    push_cast; ring
  have hR : (((b : ℤ) + (β : ℤ) * (a : ℤ) : ℤ) : ℝ) = ((b + β * a : ℕ) : ℝ) := by
    push_cast; ring
  rw [hL, hR]
  norm_cast
  rw [Real.gammaChoose_natCast, Real.gammaChoose_natCast]
  exact Nat.cast_le.mpr hnat

/-- Integer-binder extension to all integers $\beta \ge 1$. -/
theorem int_choose_add_int_mul_ge_of_one_le {a b β : ℤ} (ha : 1 ≤ a) (hab : a < b) (hβ : 1 ≤ β) :
    Real.gammaChoose ((a + β * b : ℤ) : ℝ) (a : ℝ) ≤
      Real.gammaChoose ((b + β * a : ℤ) : ℝ) (b : ℝ) := by
  lift a to ℕ using (by omega)
  lift b to ℕ using (by omega)
  lift β to ℕ using (by omega)
  have ha' : 1 ≤ a := by omega
  have hab' : a < b := by omega
  have hβ' : 1 ≤ β := by omega
  have hnat := choose_add_nat_mul_ge_of_one_le ha' hab' hβ'
  have hL : (((a : ℤ) + (β : ℤ) * (b : ℤ) : ℤ) : ℝ) = ((a + β * b : ℕ) : ℝ) := by
    push_cast; ring
  have hR : (((b : ℤ) + (β : ℤ) * (a : ℤ) : ℤ) : ℝ) = ((b + β * a : ℕ) : ℝ) := by
    push_cast; ring
  rw [hL, hR]
  norm_cast
  rw [Real.gammaChoose_natCast, Real.gammaChoose_natCast]
  exact Nat.cast_le.mpr hnat

end Papers.arxiv_2607_04050
