module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Qiang Chen, Quan-Hui Yang, "On a
   problem of Erdős and Nathanson related to minimal asymptotic bases of order $h$",
   arXiv:2609.08706, https://arxiv.org/abs/2609.08706. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.AsymptoticBasis.Basic
public import PaperLib.Combinatorics.Additive.HigherSidon
public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import PaperLib.NumberTheory.RomanoffSumset.Basic

import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Minimal Asymptotic Bases of Prescribed Density

Foundational definitions for the formalization of Shi-Qiang Chen and Quan-Hui Yang,
*On a problem of Erdős and Nathanson related to minimal asymptotic bases of order $h$*
(`arXiv:2609.08706`), stated on canonical `Mathlib` and `PaperLib` carriers:

1. **Counting function (`prefixCount`)**: real-cutoff counting function
   $A(x) = |A \cap [1, x]| = \mathrm{prefixCardIcc}\ A\ \lfloor x \rfloor_+$.
2. **$B_k$-sequences (`IsBkSequence`)**: uniqueness of unordered $k$-term representations in
   $k \cdot B$, realized via `Set.IsAddSidonOfOrder B k 1`.
3. **Disjoint representation multiplicity (`disjointRepCount`)**: the maximal number $r(n)$ of
   pairwise disjoint representations $n = b_1 + \cdots + b_{h-1} + c$ with
   $b_1 < \cdots < b_{h-1} \in B$ and $c \in C$.
4. **Restricted sumset $W$ (`uniqueCSummandSet`) and companion set $\Omega(n)$ (`omegaSet`)**,
   together with the Erdős–Nathanson pruning hypotheses (`ErdosNathansonHypotheses`).

## Main declarations

* `Papers.arxiv_2609_08706.prefixCount`, `Papers.arxiv_2609_08706.prefixCount_def`,
  `Papers.arxiv_2609_08706.prefixCount_natCast`,
  `Papers.arxiv_2609_08706.hasAsymptoticDensity_iff_tendsto_prefixCount_div`.
* `Papers.arxiv_2609_08706.IsBkSequence`, `Papers.arxiv_2609_08706.isBkSequence_def`,
  `Papers.arxiv_2609_08706.IsBkSequence.eq_of_sum_eq`.
* `Papers.arxiv_2609_08706.IsRepTuple`, `Papers.arxiv_2609_08706.IsDisjointRepFamily`,
  `Papers.arxiv_2609_08706.disjointRepCount`,
  `Papers.arxiv_2609_08706.disjointRepCount_le_add_one`,
  `Papers.arxiv_2609_08706.exists_isDisjointRepFamily_card_eq`,
  `Papers.arxiv_2609_08706.IsDisjointRepFamily.card_le_disjointRepCount`.
* `Papers.arxiv_2609_08706.uniqueCSummandSet`,
  `Papers.arxiv_2609_08706.mem_uniqueCSummandSet_iff`,
  `Papers.arxiv_2609_08706.omegaSet`, `Papers.arxiv_2609_08706.mem_omegaSet_iff`,
  `Papers.arxiv_2609_08706.ErdosNathansonHypotheses`.

## Source correspondence

Corresponds to Sections 1–2 of `Chenyang20260908.tex`
(`arXiv:2609.08706`):

* Section 1 (`A(x)`, $d(A)$, $B_k$-sequence): `prefixCount`, `IsBkSequence`.
* Section 2, Lemma 1 (`\label{lem1}`, $r(n)$, $W$, $\Omega(n)$, conditions (1)–(4)):
  `disjointRepCount`, `uniqueCSummandSet`, `omegaSet`, `ErdosNathansonHypotheses`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Pointwise Topology

namespace Papers.arxiv_2609_08706

/-! ### 1. Counting function $A(x)$ and asymptotic density -/

section Counting

/-- The counting function $A(x) = |A \cap [1, x]|$ of a subset $A \subseteq \mathbb{N}$ for a
real cutoff $x \in \mathbb{R}$, defined via `Dynamics.prefixCardIcc A ⌊x⌋₊`. -/
noncomputable def prefixCount (A : Set ℕ) (x : ℝ) : ℕ :=
  Dynamics.prefixCardIcc A ⌊x⌋₊

/-- Definitional unfolding of `prefixCount`. -/
theorem prefixCount_def (A : Set ℕ) (x : ℝ) :
    prefixCount A x = Dynamics.prefixCardIcc A ⌊x⌋₊ := rfl

/-- At natural number arguments `N : ℕ`, `prefixCount A N` equals `Dynamics.prefixCardIcc A N`. -/
@[simp]
theorem prefixCount_natCast (A : Set ℕ) (N : ℕ) :
    prefixCount A (N : ℝ) = Dynamics.prefixCardIcc A N := by
  simp [prefixCount_def]

/-- Monotonicity of `prefixCount` in the set argument. -/
theorem prefixCount_mono_set {A B : Set ℕ} (hAB : A ⊆ B) (x : ℝ) :
    prefixCount A x ≤ prefixCount B x :=
  Dynamics.prefixCardIcc_mono hAB ⌊x⌋₊

/-- Monotonicity of `prefixCount` in the real cutoff argument. -/
theorem prefixCount_mono_left (A : Set ℕ) {x y : ℝ} (hxy : x ≤ y) :
    prefixCount A x ≤ prefixCount A y := by
  simp only [prefixCount_def, Dynamics.prefixCardIcc_def]
  refine Set.ncard_le_ncard (fun k hk ↦ ?_) ((Set.finite_Icc 1 ⌊y⌋₊).subset Set.inter_subset_right)
  have hfl : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono hxy
  exact ⟨hk.1, hk.2.1, hk.2.2.trans hfl⟩

/-- Subadditivity of `prefixCount` over unions. -/
theorem prefixCount_union_le (A B : Set ℕ) (x : ℝ) :
    prefixCount (A ∪ B) x ≤ prefixCount A x + prefixCount B x := by
  simp only [prefixCount_def, Dynamics.prefixCardIcc_def]
  have hunion : (A ∪ B) ∩ Set.Icc 1 ⌊x⌋₊ = (A ∩ Set.Icc 1 ⌊x⌋₊) ∪ (B ∩ Set.Icc 1 ⌊x⌋₊) := by
    ext k; simp [or_and_right]
  rw [hunion]
  exact Set.ncard_union_le _ _

/-- Additivity of `prefixCount` over disjoint unions. -/
theorem prefixCount_union_disjoint {A B : Set ℕ} (hAB : Disjoint A B) (x : ℝ) :
    prefixCount (A ∪ B) x = prefixCount A x + prefixCount B x := by
  simp only [prefixCount_def, Dynamics.prefixCardIcc_def]
  have hunion : (A ∪ B) ∩ Set.Icc 1 ⌊x⌋₊ = (A ∩ Set.Icc 1 ⌊x⌋₊) ∪ (B ∩ Set.Icc 1 ⌊x⌋₊) := by
    ext k; simp [or_and_right]
  have hdisj : Disjoint (A ∩ Set.Icc 1 ⌊x⌋₊) (B ∩ Set.Icc 1 ⌊x⌋₊) :=
    hAB.mono Set.inter_subset_left Set.inter_subset_left
  rw [hunion]
  exact Set.ncard_union_eq hdisj
    ((Set.finite_Icc 1 ⌊x⌋₊).subset Set.inter_subset_right)
    ((Set.finite_Icc 1 ⌊x⌋₊).subset Set.inter_subset_right)

/-- `ProbabilityTheory.HasAsymptoticDensity A α` is equivalent to `A(x) / x → α` as `x → ∞`. -/
theorem hasAsymptoticDensity_iff_tendsto_prefixCount_div (A : Set ℕ) (α : ℝ) :
    ProbabilityTheory.HasAsymptoticDensity A α ↔
      Filter.Tendsto (fun x : ℝ ↦ (prefixCount A x : ℝ) / x) Filter.atTop (𝓝 α) :=
  ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_prefixCardIcc_div

end Counting

/-! ### 2. $B_k$-sequences -/

section BkSequence

/-- A subset `B ⊆ ℕ` is a *$B_k$-sequence* if every sum of `k` elements of `B` (up to permutation)
has at most one representation, formalized via `Set.IsAddSidonOfOrder B k 1`. -/
def IsBkSequence (k : ℕ) (B : Set ℕ) : Prop :=
  Set.IsAddSidonOfOrder B k 1

/-- Definitional unfolding of `IsBkSequence`. -/
theorem isBkSequence_def (k : ℕ) (B : Set ℕ) :
    IsBkSequence k B = Set.IsAddSidonOfOrder B k 1 := rfl

private lemma pairwise_mergeSort_le (l : List ℕ) :
    (l.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) :=
  (List.pairwise_mergeSort (le := fun a b : ℕ ↦ decide (a ≤ b))
    (fun a b c ↦ by simp; omega) (fun a b ↦ by simp; omega) l).imp (by simp)

private lemma list_sort_eq_of_perm {l₁ l₂ : List ℕ} (hp : l₁.Perm l₂) :
    l₁.mergeSort (· ≤ ·) = l₂.mergeSort (· ≤ ·) :=
  ((List.mergeSort_perm l₁ _).trans (hp.trans (List.mergeSort_perm l₂ _).symm)).eq_of_pairwise
    (fun _ _ _ _ h₁ h₂ ↦ Nat.le_antisymm h₁ h₂)
    (pairwise_mergeSort_le l₁) (pairwise_mergeSort_le l₂)

private lemma list_ofFn_mergeSort_eq_of_monotone {k : ℕ} {a : Fin k → ℕ} (ha : Monotone a) :
    (List.ofFn a).mergeSort (· ≤ ·) = List.ofFn a := by
  refine (List.mergeSort_perm _ _).eq_of_pairwise
    (fun _ _ _ _ h₁ h₂ ↦ Nat.le_antisymm h₁ h₂) (pairwise_mergeSort_le _) ?_
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_ofFn]
  exact ha (Fin.mk_le_mk.mpr (le_of_lt hij))

/-- Uniqueness of nondecreasing $k$-term representations in a $B_k$-sequence: if `IsBkSequence k B`
and `a, b : Fin k → ℕ` are monotone tuples in `B` with equal sums, then `a = b`. -/
theorem IsBkSequence.eq_of_sum_eq {k : ℕ} {B : Set ℕ} (hB : IsBkSequence k B)
    {a b : Fin k → ℕ} (ha_mono : Monotone a) (hb_mono : Monotone b)
    (ha_mem : ∀ i, a i ∈ B) (hb_mem : ∀ i, b i ∈ B)
    (hsum : (∑ i, a i) = ∑ i, b i) : a = b := by
  classical
  let ma : Sym ℕ k := ⟨Multiset.ofList (List.ofFn a), by simp⟩
  let mb : Sym ℕ k := ⟨Multiset.ofList (List.ofFn b), by simp⟩
  have hma_mem : ∀ x ∈ ma, x ∈ B := by
    intro x hx
    rw [Sym.mem_mk, Multiset.mem_coe, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact ha_mem i
  have hmb_mem : ∀ x ∈ mb, x ∈ B := by
    intro x hx
    rw [Sym.mem_mk, Multiset.mem_coe, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hb_mem i
  have hma_sum : (ma : Multiset ℕ).sum = ∑ i, a i := by
    change (Multiset.ofList (List.ofFn a)).sum = _
    rw [Multiset.sum_coe, List.sum_ofFn]
  have hmb_sum : (mb : Multiset ℕ).sum = ∑ i, a i := by
    change (Multiset.ofList (List.ofFn b)).sum = _
    rw [Multiset.sum_coe, List.sum_ofFn, hsum]
  have hcard : ({ma, mb} : Finset (Sym ℕ k)).card ≤ 1 := by
    refine hB (∑ i, a i) {ma, mb} fun m hm ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact ⟨hma_mem, hma_sum⟩
    · exact ⟨hmb_mem, hmb_sum⟩
  have hmab : ma = mb := by
    by_contra hne
    rw [Finset.card_pair hne] at hcard
    omega
  have hmult : Multiset.ofList (List.ofFn a) = Multiset.ofList (List.ofFn b) :=
    congrArg Subtype.val hmab
  have hperm : (List.ofFn a).Perm (List.ofFn b) := Multiset.coe_eq_coe.mp hmult
  have hlist : List.ofFn a = List.ofFn b := by
    rw [← list_ofFn_mergeSort_eq_of_monotone ha_mono, ← list_ofFn_mergeSort_eq_of_monotone hb_mono]
    exact list_sort_eq_of_perm hperm
  exact List.ofFn_injective hlist

end BkSequence

/-! ### 3. Disjoint representation count $r(n)$, $W$, $\Omega(n)$, and Lemma 1 hypotheses -/

section ErdosNathansonDefs

/-- A single representation `n = ∑ b ∈ S, b + c` with `S ⊆ B` of cardinality `h - 1` (encoding
`b₁ < ⋯ < b_{h-1} ∈ B`) and `c ∈ C`. -/
def IsRepTuple (h : ℕ) (B C : Set ℕ) (n : ℕ) (p : Finset ℕ × ℕ) : Prop :=
  (p.1 : Set ℕ) ⊆ B ∧ p.1.card = h - 1 ∧ p.2 ∈ C ∧ (∑ b ∈ p.1, b) + p.2 = n

/-- A finite family `ℱ` of representations of `n` is pairwise disjoint if each member satisfies
`IsRepTuple h B C n` and the support sets `insert p.2 p.1` are pairwise disjoint. -/
def IsDisjointRepFamily (h : ℕ) (B C : Set ℕ) (n : ℕ)
    (ℱ : Finset (Finset ℕ × ℕ)) : Prop :=
  (∀ p ∈ ℱ, IsRepTuple h B C n p) ∧
    (ℱ : Set (Finset ℕ × ℕ)).PairwiseDisjoint (fun p ↦ insert p.2 p.1)

/-- The largest number `r(n)` of pairwise disjoint representations
`n = b₁ + ⋯ + b_{h-1} + c` with `b₁ < ⋯ < b_{h-1} ∈ B` and `c ∈ C`. -/
noncomputable def disjointRepCount (h : ℕ) (B C : Set ℕ) (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ ℱ : Finset (Finset ℕ × ℕ), IsDisjointRepFamily h B C n ℱ ∧ ℱ.card = k}

/-- Definitional unfolding of `disjointRepCount`. -/
theorem disjointRepCount_def (h : ℕ) (B C : Set ℕ) (n : ℕ) :
    disjointRepCount h B C n =
      sSup {k : ℕ | ∃ ℱ : Finset (Finset ℕ × ℕ), IsDisjointRepFamily h B C n ℱ ∧ ℱ.card = k} :=
  rfl

private lemma isDisjointRepFamily_card_le {h : ℕ} {B C : Set ℕ} {n k : ℕ}
    (hk : k ∈ {k : ℕ | ∃ ℱ : Finset (Finset ℕ × ℕ), IsDisjointRepFamily h B C n ℱ ∧ ℱ.card = k}) :
    k ≤ n + 1 := by
  rcases hk with ⟨ℱ, ⟨hrep, hdisj⟩, rfl⟩
  have hsub : ∀ p ∈ ℱ, insert p.2 p.1 ⊆ Finset.Iic n := by
    intro p hp
    obtain ⟨_, _, _, hsum⟩ := hrep p hp
    intro x hx
    rw [Finset.mem_Iic]
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · omega
    · have hxle : x ≤ ∑ b ∈ p.1, b :=
        Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hxS
      omega
  have hne : ∀ p ∈ ℱ, (insert p.2 p.1).Nonempty := fun p _ ↦ Finset.insert_nonempty p.2 p.1
  calc ℱ.card = ∑ _p ∈ ℱ, 1 := by simp
    _ ≤ ∑ p ∈ ℱ, (insert p.2 p.1).card :=
        Finset.sum_le_sum fun p hp ↦ Finset.one_le_card.mpr (hne p hp)
    _ = (ℱ.biUnion (fun p ↦ insert p.2 p.1)).card :=
        (Finset.card_biUnion (fun p hp q hq hpq ↦ hdisj hp hq hpq)).symm
    _ ≤ (Finset.Iic n).card :=
        Finset.card_le_card (Finset.biUnion_subset.mpr hsub)
    _ = n + 1 := by simp

private lemma isDisjointRepFamily_bddAbove (h : ℕ) (B C : Set ℕ) (n : ℕ) :
    BddAbove {k : ℕ | ∃ ℱ : Finset (Finset ℕ × ℕ), IsDisjointRepFamily h B C n ℱ ∧ ℱ.card = k} :=
  ⟨n + 1, fun _ hk ↦ isDisjointRepFamily_card_le hk⟩

private lemma isDisjointRepFamily_nonempty (h : ℕ) (B C : Set ℕ) (n : ℕ) :
    {k : ℕ | ∃ ℱ : Finset (Finset ℕ × ℕ), IsDisjointRepFamily h B C n ℱ ∧ ℱ.card = k}.Nonempty :=
  ⟨0, ∅, ⟨fun _ hp ↦ by simp at hp, by simp⟩, rfl⟩

/-- Upper bound `disjointRepCount h B C n ≤ n + 1`. -/
theorem disjointRepCount_le_add_one (h : ℕ) (B C : Set ℕ) (n : ℕ) :
    disjointRepCount h B C n ≤ n + 1 := by
  rw [disjointRepCount_def]
  exact csSup_le (isDisjointRepFamily_nonempty h B C n) fun _ hk ↦ isDisjointRepFamily_card_le hk

/-- Attainment of `disjointRepCount h B C n` by a concrete pairwise disjoint family `ℱ`. -/
theorem exists_isDisjointRepFamily_card_eq (h : ℕ) (B C : Set ℕ) (n : ℕ) :
    ∃ ℱ : Finset (Finset ℕ × ℕ),
      IsDisjointRepFamily h B C n ℱ ∧ ℱ.card = disjointRepCount h B C n :=
  Nat.sSup_mem (isDisjointRepFamily_nonempty h B C n) (isDisjointRepFamily_bddAbove h B C n)

/-- Any pairwise disjoint family `ℱ` of representations of `n` has cardinality at most
`disjointRepCount h B C n`. -/
theorem IsDisjointRepFamily.card_le_disjointRepCount {h : ℕ} {B C : Set ℕ} {n : ℕ}
    {ℱ : Finset (Finset ℕ × ℕ)} (hℱ : IsDisjointRepFamily h B C n ℱ) :
    ℱ.card ≤ disjointRepCount h B C n :=
  le_csSup (isDisjointRepFamily_bddAbove h B C n) ⟨ℱ, hℱ, rfl⟩

/-- The set `W` of elements `w ∈ h • A` every representation of which by `h` elements of `A`
contains at most one element of `C`. -/
def uniqueCSummandSet (h : ℕ) (A C : Set ℕ) : Set ℕ :=
  {w : ℕ | w ∈ h • A ∧ ∀ a : Fin h → ℕ, (∀ i, a i ∈ A) → (∑ i, a i) = w →
    ∀ i j : Fin h, i ≠ j → a i ∈ C → a j ∈ C → False}

/-- Membership characterization for `uniqueCSummandSet`. -/
@[simp]
theorem mem_uniqueCSummandSet_iff {h : ℕ} {A C : Set ℕ} {w : ℕ} :
    w ∈ uniqueCSummandSet h A C ↔
      w ∈ h • A ∧ ∀ a : Fin h → ℕ, (∀ i, a i ∈ A) → (∑ i, a i) = w →
        ∀ i j : Fin h, i ≠ j → a i ∈ C → a j ∈ C → False :=
  Iff.rfl

/-- The companion set `Ω(n) = {c ∈ C : c ≤ n ∧ n - c ∈ (h - 1) • B}`. -/
def omegaSet (h : ℕ) (B C : Set ℕ) (n : ℕ) : Set ℕ :=
  {c : ℕ | c ∈ C ∧ c ≤ n ∧ n - c ∈ (h - 1) • B}

/-- Membership characterization for `omegaSet`. -/
@[simp]
theorem mem_omegaSet_iff {h : ℕ} {B C : Set ℕ} {n c : ℕ} :
    c ∈ omegaSet h B C n ↔ c ∈ C ∧ c ≤ n ∧ n - c ∈ (h - 1) • B :=
  Iff.rfl

/-- The four pruning hypotheses of Erdős–Nathanson (1988, Theorem 1) for `A = B ∪ C` and
`δ ∈ (0, 1)`. -/
structure ErdosNathansonHypotheses (h : ℕ) (B C : Set ℕ) (b : ℕ → ℕ) (δ : ℝ) : Prop where
  hh : 2 ≤ h
  hdisj : Disjoint B C
  hbasis : (B ∪ C).IsAsymptoticBasisOfOrder h
  hδ_pos : 0 < δ
  hδ_lt_one : δ < 1
  hb_strictMono : StrictMono b
  hb_range : Set.range b = B
  hb_lacunary : ∀ i : ℕ, (2 * h - 2) * b i < b (i + 1)
  hr_tendsto : Filter.Tendsto (disjointRepCount h B C) Filter.atTop Filter.atTop
  hcond3 : ∀ c ∈ C, ∀ W₀ : ℕ, ∃ bTuple : Fin (h - 1) → ℕ,
    (∀ i, bTuple i ∈ B) ∧
    let w := (∑ i, bTuple i) + c
    W₀ ≤ w ∧ w ∈ uniqueCSummandSet h (B ∪ C) C \ h • B ∧
      ∀ c' ∈ omegaSet h B C w \ {c}, δ * (w : ℝ) < (c' : ℝ)
  hcond4 : ∀ b₁ ∈ B, ∀ W₀ : ℕ, ∃ w : ℕ, W₀ ≤ w ∧
    ((∃ (bTail : Fin (h - 2) → ℕ) (c : ℕ),
        (∀ i, bTail i ∈ B) ∧ c ∈ C ∧ w = b₁ + (∑ i, bTail i) + c ∧
        w ∈ uniqueCSummandSet h (B ∪ C) C \ h • B ∧
        ∀ c' ∈ omegaSet h B C w \ {c}, δ * (w : ℝ) < (c' : ℝ)) ∨
     (∃ (bTail : Fin (h - 1) → ℕ),
        (∀ i, bTail i ∈ B) ∧ w = b₁ + (∑ i, bTail i) ∧
        w ∈ uniqueCSummandSet h (B ∪ C) C ∧
        ∀ c' ∈ omegaSet h B C w, δ * (w : ℝ) < (c' : ℝ)))

end ErdosNathansonDefs

end Papers.arxiv_2609_08706

end
