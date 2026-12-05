module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, "Restricted partition
   functions and additive complements", arXiv:2606.18027, https://arxiv.org/abs/2606.18027.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.AdditiveComplement
public import PaperLib.Combinatorics.Partition.Restricted
public import PaperLib.NumberTheory.AsymptoticBasis.Radix
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Nat.Nth

import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Nat.Log

/-!
# Restricted Partition Functions and Complete Additive Complements

This module formalizes, under standard Lean axioms, the Canfield–Wilf restricted partition
function $p(n, \mathcal{A}, \mathcal{M})$, its polynomial growth condition, complete additive
complements on $\mathbb{N}_0$, the dyadic part and multiplicity constructions, the Dai–Chen
question predicate, and the main dyadic partition theorem from `arXiv:2606.18027`:

1. **Canfield–Wilf restricted partition function (`restrictedPartitionSet`,
   `restrictedPartitionCount`)**: representations $n = \sum_{a \in \mathcal{A}} m_a a$ with
   $m_a \in \mathcal{M} \cup \{0\}$ and finitely many nonzero coefficients, equivalence with
   subtype-indexed finitely supported functions `A →₀ ℕ`, finiteness whenever `0 ∉ A`, monotonicity,
   boundary evaluations, and agreement with `Nat.Partition.restrictedCount` when
   $\mathcal{M} = \mathbb{N}_{\ge 1}$.
2. **Polynomial growth (`HasPolynomialGrowth`)**: upper bound $p(n, \mathcal{A}, \mathcal{M}) \le
   n^c$ for some $c > 0$ and all sufficiently large $n$, with equivalences across `ℕ`-thresholds,
   `ℤ`-thresholds on positive integers, and `Filter.atTop`.
3. **Complete additive complements and dyadic sets (`IsCompleteAdditiveComplement`, `twoPowSet`,
   `dyadicSubsetSumSet`)**: sumsets $\mathscr{B} + \mathscr{S} = \mathbb{N}_0$, power-of-two part
   sets $\{2^b : b \in \mathscr{B}\}$, dyadic subset-sum multiplicity sets
   $\{\sum_{d \in \mathcal{D}} 2^d : \mathcal{D} \subseteq \mathscr{S},\ 0 < |\mathcal{D}| <
   \infty\}$, bridge to `Nat.gadicSet 2`, uniqueness of binary subset-sum representations, and
   infinitude characterizations.
4. **Dai–Chen question (`DaiChenQuestion`)**: existence of infinite subsets
   $\mathcal{A}, \mathcal{M} \subseteq \mathbb{N}_{\ge 1}$ with super-logarithmic consecutive
   log-ratio growth, eventual positivity of $p(n, \mathcal{A}, \mathcal{M})$, and polynomial
   growth, together with strictly monotone sequence characterizations.
5. **Main dyadic construction
   (`restrictedPartitionCount_pos_and_hasPolynomialGrowth_of_completeAdditiveComplement`)**:
   if $\mathscr{B} + \mathscr{S} = \mathbb{N}_0$ and $\mathscr{B}(x)\mathscr{S}(x) \ll x$, then
   for $\mathcal{A} = \{2^b : b \in \mathscr{B}\}$ and $\mathcal{M}$ the nonempty finite dyadic
   subset sums over $\mathscr{S}$, one has $p(n, \mathcal{A}, \mathcal{M}) > 0$ for all $n \ge 1$
   and $p$ has polynomial growth, verified on explicit infinite dyadic parity complements.

## Main declarations

- `Papers.arxiv_2606_18027.restrictedPartitionSet`,
  `Papers.arxiv_2606_18027.restrictedPartitionSetEquivSubtype`,
  `Papers.arxiv_2606_18027.restrictedPartitionCount`,
  `Papers.arxiv_2606_18027.finite_restrictedPartitionSet`,
  `Papers.arxiv_2606_18027.restrictedPartitionCount_pos_iff`,
  `Papers.arxiv_2606_18027.restrictedPartitionCount_eq_restrictedCount`: Canfield–Wilf restricted
  partition representations and counts.
- `Papers.arxiv_2606_18027.HasPolynomialGrowth`,
  `Papers.arxiv_2606_18027.hasPolynomialGrowth_iff_eventually`,
  `Papers.arxiv_2606_18027.hasPolynomialGrowth_iff_int`: polynomial growth predicate and
  threshold equivalences.
- `Papers.arxiv_2606_18027.IsCompleteAdditiveComplement`,
  `Papers.arxiv_2606_18027.twoPowSet`, `Papers.arxiv_2606_18027.nth_twoPowSet`,
  `Papers.arxiv_2606_18027.dyadicSubsetSumSet`,
  `Papers.arxiv_2606_18027.dyadicSubsetSumSet_eq_gadicSet`,
  `Papers.arxiv_2606_18027.sum_two_pow_inj`,
  `Papers.arxiv_2606_18027.existsUnique_finset_sum_two_pow`,
  `Papers.arxiv_2606_18027.existsUnique_finset_of_mem_dyadicSubsetSumSet`: complete additive
  complements and dyadic sets.
- `Papers.arxiv_2606_18027.DaiChenQuestion`,
  `Papers.arxiv_2606_18027.eq_nth_of_strictMono_range`,
  `Papers.arxiv_2606_18027.daiChenQuestion_iff_strictMono_range`,
  `Papers.arxiv_2606_18027.daiChenQuestion_iff_strictMono_range_log_nat`: Dai–Chen question
  predicate and sequence equivalences.
- `restrictedPartitionCount_pos_and_hasPolynomialGrowth_of_completeAdditiveComplement`,
  `Papers.arxiv_2606_18027.evenBitSet`, `Papers.arxiv_2606_18027.oddBitSet`,
  `Papers.arxiv_2606_18027.evenBitSet_oddBitSet_partition_witness`: main theorem and infinite
  intended-domain non-vacuity witness.

## Source correspondence

Source file: `partition_additive_revised.tex` (`arXiv:2606.18027`):

- Lines 83–87, 95–99: `restrictedPartitionSet`, `restrictedPartitionSetEquivSubtype`,
  `restrictedPartitionCount`, `finite_restrictedPartitionSet`, `restrictedPartitionCount_pos_iff`,
  `restrictedPartitionCount_eq_restrictedCount`.
- Lines 99–100: `HasPolynomialGrowth`, `hasPolynomialGrowth_iff_eventually`,
  `hasPolynomialGrowth_iff_int`.
- Question 1 (`\label{question1}`, lines 111–117): `DaiChenQuestion`,
  `daiChenQuestion_iff_strictMono_range`.
- Lines 119–131: `IsCompleteAdditiveComplement`, `twoPowSet`, `dyadicSubsetSumSet`.
- Theorem 1 (`\label{main-thm}`, lines 123–188):
  `restrictedPartitionCount_pos_and_hasPolynomialGrowth_of_completeAdditiveComplement`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2606_18027

/-! ### 1. Canfield–Wilf restricted partition function -/

/-- Set of Canfield–Wilf representations of `n` with parts in `A` and nonzero multiplicities in `M`:
finitely supported multiplicity functions `m : ℕ →₀ ℕ` supported in `A`, taking values in `M` on
their support, and satisfying `∑ a ∈ m.support, m a * a = n`. -/
def restrictedPartitionSet (n : ℕ) (A M : Set ℕ) : Set (ℕ →₀ ℕ) :=
  {m : ℕ →₀ ℕ | (↑m.support : Set ℕ) ⊆ A ∧ (∀ a ∈ m.support, m a ∈ M) ∧
    (m.sum fun a c ↦ c * a) = n}

/-- Definitional unfolding of `restrictedPartitionSet`. -/
theorem restrictedPartitionSet_def (n : ℕ) (A M : Set ℕ) :
    restrictedPartitionSet n A M =
      {m : ℕ →₀ ℕ | (↑m.support : Set ℕ) ⊆ A ∧ (∀ a ∈ m.support, m a ∈ M) ∧
        (m.sum fun a c ↦ c * a) = n} :=
  rfl

/-- Membership characterization for `restrictedPartitionSet`. -/
@[simp, grind =]
theorem mem_restrictedPartitionSet {n : ℕ} {A M : Set ℕ} {m : ℕ →₀ ℕ} :
    m ∈ restrictedPartitionSet n A M ↔
      (↑m.support : Set ℕ) ⊆ A ∧ (∀ a ∈ m.support, m a ∈ M) ∧
        (m.sum fun a c ↦ c * a) = n :=
  Iff.rfl

/-- Equivalence between `restrictedPartitionSet n A M` and subtype-indexed finitely supported
functions `m : A →₀ ℕ` satisfying `∀ a : A, m a ∈ M ∪ {0}` and `∑ a, m a * a = n`. -/
noncomputable def restrictedPartitionSetEquivSubtype (n : ℕ) (A M : Set ℕ) :
    restrictedPartitionSet n A M ≃
      {m : A →₀ ℕ // (∀ a : A, m a ∈ M ∪ {0}) ∧ (m.sum fun a c ↦ c * (a : ℕ)) = n} := by
  let emb : A ↪ ℕ := Function.Embedding.subtype (· ∈ A)
  refine
    { toFun := fun m ↦
        ⟨m.1.subtypeDomain (· ∈ A), ?_, ?_⟩
      invFun := fun f ↦
        ⟨f.1.embDomain emb, ?_, ?_, ?_⟩
      left_inv := fun m ↦ ?_
      right_inv := fun f ↦ ?_ }
  · intro a
    rw [Finsupp.subtypeDomain_apply]
    by_cases h0 : m.1 a.1 = 0
    · exact Or.inr h0
    · exact Or.inl (m.2.2.1 a.1 (Finsupp.mem_support_iff.mpr h0))
  · rw [Finsupp.sum_subtypeDomain_index (h := fun x c ↦ c * x) (fun x hx ↦ m.2.1 hx)]
    exact m.2.2.2
  · intro x hx
    rw [Finset.mem_coe, Finsupp.support_embDomain, Finset.mem_map] at hx
    rcases hx with ⟨a, _, rfl⟩
    exact a.2
  · intro x hx
    rw [Finsupp.support_embDomain, Finset.mem_map] at hx
    rcases hx with ⟨a, ha, rfl⟩
    rw [Finsupp.embDomain_apply_self]
    have hne : f.1 a ≠ 0 := Finsupp.mem_support_iff.mp ha
    exact (f.2.1 a).resolve_right hne
  · rw [Finsupp.sum_embDomain]
    exact f.2.2
  · apply Subtype.ext
    ext x
    by_cases hx : x ∈ A
    · change (Finsupp.embDomain emb (m.1.subtypeDomain (· ∈ A))) (emb ⟨x, hx⟩) = m.1 x
      rw [Finsupp.embDomain_apply_self, Finsupp.subtypeDomain_apply]
    · have hnr : x ∉ Set.range emb := by
        rintro ⟨a, rfl⟩
        exact hx a.2
      have hns : x ∉ m.1.support := fun hs ↦ hx (m.2.1 hs)
      rw [Finsupp.embDomain_of_notMem_range _ _ _ hnr, Finsupp.notMem_support_iff.mp hns]
  · apply Subtype.ext
    ext a
    change (Finsupp.embDomain emb f.1) (emb a) = f.1 a
    exact Finsupp.embDomain_apply_self emb f.1 a

/-- Canfield–Wilf restricted partition count $p(n, \mathcal{A}, \mathcal{M})$. -/
noncomputable def restrictedPartitionCount (n : ℕ) (A M : Set ℕ) : ℕ :=
  (restrictedPartitionSet n A M).ncard

/-- Definitional unfolding of `restrictedPartitionCount`. -/
theorem restrictedPartitionCount_def (n : ℕ) (A M : Set ℕ) :
    restrictedPartitionCount n A M = (restrictedPartitionSet n A M).ncard :=
  rfl

/-- Whenever `0 ∉ A`, every representation in `restrictedPartitionSet n A M` has parts and
multiplicities bounded by `n`, so `restrictedPartitionSet n A M` is finite. -/
theorem finite_restrictedPartitionSet {A : Set ℕ} (hA : 0 ∉ A) (n : ℕ) (M : Set ℕ) :
    (restrictedPartitionSet n A M).Finite := by
  let S : Set (ℕ →₀ ℕ) := restrictedPartitionSet n A M
  have hbound : ∀ m ∈ S, ∀ a ∈ m.support, a ∈ Finset.Icc 1 n ∧ m a ≤ n := by
    intro m hm a ha
    have haA : a ∈ A := hm.1 ha
    have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hA (h0 ▸ haA)
    have hma1 : 1 ≤ m a := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ha)
    have hle_sum : m a * a ≤ n := by
      rw [← hm.2.2]
      exact Finset.single_le_sum (f := fun x ↦ m x * x) (fun _ _ ↦ Nat.zero_le _) ha
    have han : a ≤ n := (Nat.le_mul_of_pos_left a hma1).trans hle_sum
    have hman : m a ≤ n := (Nat.le_mul_of_pos_right (m a) ha1).trans hle_sum
    exact ⟨Finset.mem_Icc.mpr ⟨ha1, han⟩, hman⟩
  let g : S → (Finset.Icc 1 n → Fin (n + 1)) := fun m x ↦
    ⟨m.1 x.1, by
      by_cases hx : x.1 ∈ m.1.support
      · exact Nat.lt_succ_of_le (hbound m.1 m.2 x.1 hx).2
      · rw [Finsupp.notMem_support_iff.mp hx]
        exact Nat.succ_pos n⟩
  have hinj : Function.Injective g := by
    intro m₁ m₂ h
    apply Subtype.ext
    ext a
    by_cases ha : a ∈ Finset.Icc 1 n
    · exact congrArg Fin.val (congrFun h ⟨a, ha⟩)
    · have ha₁ : a ∉ m₁.1.support := fun hs ↦ ha (hbound m₁.1 m₁.2 a hs).1
      have ha₂ : a ∉ m₂.1.support := fun hs ↦ ha (hbound m₂.1 m₂.2 a hs).1
      rw [Finsupp.notMem_support_iff.mp ha₁, Finsupp.notMem_support_iff.mp ha₂]
  exact Set.finite_coe_iff.mp (Finite.of_injective g hinj)

/-- When `0 ∉ A`, `restrictedPartitionCount n A M > 0` holds if and only if `n` admits at least one
Canfield–Wilf representation with parts in `A` and nonzero multiplicities in `M`. -/
theorem restrictedPartitionCount_pos_iff {A : Set ℕ} (hA : 0 ∉ A) {n : ℕ} {M : Set ℕ} :
    0 < restrictedPartitionCount n A M ↔ (restrictedPartitionSet n A M).Nonempty :=
  Set.ncard_pos (finite_restrictedPartitionSet hA n M)

/-- Monotonicity of `restrictedPartitionCount` in both `A` and `M` when `0 ∉ A'`. -/
theorem restrictedPartitionCount_mono {n : ℕ} {A A' M M' : Set ℕ} (hA' : 0 ∉ A')
    (hAA' : A ⊆ A') (hMM' : M ⊆ M') :
    restrictedPartitionCount n A M ≤ restrictedPartitionCount n A' M' := by
  refine Set.ncard_le_ncard ?_ (finite_restrictedPartitionSet hA' n M')
  intro m hm
  exact ⟨hm.1.trans hAA', fun a ha ↦ hMM' (hm.2.1 a ha), hm.2.2⟩

/-- At `n = 0` with `0 ∉ A`, the zero function is the unique representation, so
`restrictedPartitionCount 0 A M = 1`. -/
theorem restrictedPartitionCount_zero {A : Set ℕ} (hA : 0 ∉ A) (M : Set ℕ) :
    restrictedPartitionCount 0 A M = 1 := by
  have hEq : restrictedPartitionSet 0 A M = {0} := by
    ext m
    simp only [mem_restrictedPartitionSet, Set.mem_singleton_iff]
    refine ⟨fun hm ↦ ?_, ?_⟩
    · ext a
      by_contra hne
      have ha : a ∈ m.support := Finsupp.mem_support_iff.mpr hne
      have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hA (h0 ▸ hm.1 ha)
      have hma1 : 1 ≤ m a := Nat.one_le_iff_ne_zero.mpr hne
      have hpos : 0 < m a * a := Nat.mul_pos hma1 ha1
      have hle : m a * a ≤ 0 := by
        rw [← hm.2.2]
        exact Finset.single_le_sum (f := fun x ↦ m x * x) (fun _ _ ↦ Nat.zero_le _) ha
      omega
    · rintro rfl
      simp
  rw [restrictedPartitionCount_def, hEq, Set.ncard_singleton]

/-- With empty multiplicity set `M = ∅`, `restrictedPartitionCount n A ∅` is `1` at `n = 0` and `0`
otherwise. -/
@[simp, grind =]
theorem restrictedPartitionCount_empty_right (n : ℕ) (A : Set ℕ) :
    restrictedPartitionCount n A ∅ = if n = 0 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hEq : restrictedPartitionSet 0 A ∅ = {0} := by
      ext m
      simp only [mem_restrictedPartitionSet, Set.mem_empty_iff_false, Set.mem_singleton_iff]
      refine ⟨fun hm ↦ ?_, fun h ↦ by subst h; simp⟩
      ext a
      by_contra hne
      exact hm.2.1 a (Finsupp.mem_support_iff.mpr hne)
    simp [restrictedPartitionCount_def, hEq]
  · have hEq : restrictedPartitionSet n A ∅ = ∅ := by
      ext m
      simp only [mem_restrictedPartitionSet, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hM, hsum⟩
      have hm0 : m = 0 := by
        ext a
        by_contra hne
        exact hM a (Finsupp.mem_support_iff.mpr hne)
      subst hm0
      exact hn hsum.symm
    simp [restrictedPartitionCount_def, hEq, hn]

/-- With empty part set `A = ∅`, `restrictedPartitionCount n ∅ M` is `1` at `n = 0` and `0`
otherwise. -/
@[simp, grind =]
theorem restrictedPartitionCount_empty_left (n : ℕ) (M : Set ℕ) :
    restrictedPartitionCount n ∅ M = if n = 0 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using restrictedPartitionCount_zero (Set.notMem_empty 0) M
  · have hEq : restrictedPartitionSet n ∅ M = ∅ := by
      ext m
      simp only [mem_restrictedPartitionSet, Set.subset_empty_iff, Finset.coe_eq_empty,
        Finsupp.support_eq_empty, Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl, _, hsum⟩
      exact hn hsum.symm
    simp [restrictedPartitionCount_def, hEq, hn]

/-- When all positive multiplicities `M = {k : ℕ | 1 ≤ k}` are allowed and `0 ∉ A`,
`restrictedPartitionCount n A {k : ℕ | 1 ≤ k}` agrees with `Nat.Partition.restrictedCount A n`. -/
theorem restrictedPartitionCount_eq_restrictedCount {A : Set ℕ} (hA : 0 ∉ A) (n : ℕ) :
    restrictedPartitionCount n A {k : ℕ | 1 ≤ k} = Nat.Partition.restrictedCount A n := by
  rw [restrictedPartitionCount_def, Nat.Partition.restrictedCount_def]
  refine Set.ncard_congr
    (fun m hm ↦
      ⟨m.toMultiset,
        fun {a} ha ↦ by
          have haA : a ∈ A := hm.1 ((Finsupp.mem_toMultiset m a).mp ha)
          exact Nat.pos_of_ne_zero fun h0 ↦ hA (h0 ▸ haA),
        by
          rw [Finsupp.sum_toMultiset]
          simpa only [smul_eq_mul] using hm.2.2⟩)
    (fun m hm a ha ↦ hm.1 ((Finsupp.mem_toMultiset m a).mp ha))
    (fun m₁ m₂ _ _ hEq ↦ by
      have hparts : m₁.toMultiset = m₂.toMultiset := congrArg Nat.Partition.parts hEq
      rw [← Finsupp.toMultiset_toFinsupp m₁, ← Finsupp.toMultiset_toFinsupp m₂, hparts])
    (fun p hp ↦
      ⟨Multiset.toFinsupp p.parts,
        ⟨fun a ha ↦ hp a (Multiset.mem_toFinset.mp ha),
          fun a ha ↦ Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ha),
          by
            have hsum := Finsupp.sum_toMultiset (Multiset.toFinsupp p.parts)
            rw [Multiset.toFinsupp_toMultiset, p.parts_sum] at hsum
            simpa only [smul_eq_mul] using hsum.symm⟩,
        Nat.Partition.ext (Multiset.toFinsupp_toMultiset p.parts)⟩)

/-! ### 2. Polynomial growth of restricted partition functions -/

/-- `HasPolynomialGrowth A M` states that there exist `c > 0` and `n₀ : ℕ` such that
`p(n, A, M) ≤ n ^ c` for all `n ≥ n₀`. -/
def HasPolynomialGrowth (A M : Set ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    (restrictedPartitionCount n A M : ℝ) ≤ (n : ℝ) ^ c

/-- Definitional unfolding of `HasPolynomialGrowth`. -/
theorem hasPolynomialGrowth_def (A M : Set ℕ) :
    HasPolynomialGrowth A M =
      (∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        (restrictedPartitionCount n A M : ℝ) ≤ (n : ℝ) ^ c) :=
  rfl

/-- Explicit threshold characterization of `HasPolynomialGrowth`. -/
@[simp, grind =]
theorem hasPolynomialGrowth_iff {A M : Set ℕ} :
    HasPolynomialGrowth A M ↔
      ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        (restrictedPartitionCount n A M : ℝ) ≤ (n : ℝ) ^ c :=
  Iff.rfl

/-- Filter characterization of `HasPolynomialGrowth` along `Filter.atTop`. -/
theorem hasPolynomialGrowth_iff_eventually {A M : Set ℕ} :
    HasPolynomialGrowth A M ↔
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
        (restrictedPartitionCount n A M : ℝ) ≤ (n : ℝ) ^ c := by
  simp only [hasPolynomialGrowth_iff, Filter.eventually_atTop]

/-- Equivalence between `HasPolynomialGrowth` and an integer threshold `n₀ : ℤ` over positive
integers `n ≥ 1`. -/
theorem hasPolynomialGrowth_iff_int {A M : Set ℕ} :
    HasPolynomialGrowth A M ↔
      ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℤ, ∀ n : ℕ, 1 ≤ n → n₀ ≤ (n : ℤ) →
        (restrictedPartitionCount n A M : ℝ) ≤ (n : ℝ) ^ c := by
  constructor
  · rintro ⟨c, hc, n₀, hn₀⟩
    exact ⟨c, hc, (n₀ : ℤ), fun n _ hle ↦ hn₀ n (Int.ofNat_le.mp hle)⟩
  · rintro ⟨c, hc, n₀, hn₀⟩
    refine ⟨c, hc, max n₀.toNat 1, fun n hn ↦ hn₀ n ((le_max_right _ 1).trans hn) ?_⟩
    have h1 : n₀ ≤ (n₀.toNat : ℤ) := Int.self_le_toNat n₀
    have h2 : n₀.toNat ≤ n := (le_max_left n₀.toNat 1).trans hn
    omega

/-! ### 3. Complete additive complements and dyadic constructions -/

/-- `IsCompleteAdditiveComplement B S` states that every natural number is the sum of an element of
`B` and an element of `S`, i.e., `B + S = Set.univ`. -/
def IsCompleteAdditiveComplement (B S : Set ℕ) : Prop :=
  B + S = Set.univ

/-- Definitional unfolding of `IsCompleteAdditiveComplement`. -/
theorem isCompleteAdditiveComplement_def (B S : Set ℕ) :
    IsCompleteAdditiveComplement B S = (B + S = Set.univ) :=
  rfl

/-- Elementwise sum characterization of `IsCompleteAdditiveComplement`. -/
theorem isCompleteAdditiveComplement_iff {B S : Set ℕ} :
    IsCompleteAdditiveComplement B S ↔ ∀ n : ℕ, ∃ b ∈ B, ∃ s ∈ S, b + s = n := by
  simp only [isCompleteAdditiveComplement_def, Set.eq_univ_iff_forall, Set.mem_add]

/-- Symmetry of `IsCompleteAdditiveComplement`. -/
theorem IsCompleteAdditiveComplement.symm {B S : Set ℕ}
    (h : IsCompleteAdditiveComplement B S) : IsCompleteAdditiveComplement S B := by
  rw [isCompleteAdditiveComplement_def, add_comm]
  exact h

/-- Commutativity equivalence for `IsCompleteAdditiveComplement`. -/
theorem isCompleteAdditiveComplement_comm (B S : Set ℕ) :
    IsCompleteAdditiveComplement B S ↔ IsCompleteAdditiveComplement S B :=
  ⟨IsCompleteAdditiveComplement.symm, IsCompleteAdditiveComplement.symm⟩

/-- Every complete additive complement pair is an asymptotic additive complement. -/
theorem IsCompleteAdditiveComplement.isAdditiveComplement {B S : Set ℕ}
    (h : IsCompleteAdditiveComplement B S) : B.IsAdditiveComplement S := by
  rw [Set.isAdditiveComplement_def, h]
  exact Filter.Eventually.of_forall fun _ ↦ trivial

/-- `0 ∈ B` for any complete additive complement pair `(B, S)`. -/
theorem IsCompleteAdditiveComplement.zero_mem_left {B S : Set ℕ}
    (h : IsCompleteAdditiveComplement B S) : 0 ∈ B := by
  obtain ⟨b, hb, s, _, hbs⟩ := isCompleteAdditiveComplement_iff.mp h 0
  have hb0 : b = 0 := by omega
  rwa [← hb0]

/-- `0 ∈ S` for any complete additive complement pair `(B, S)`. -/
theorem IsCompleteAdditiveComplement.zero_mem_right {B S : Set ℕ}
    (h : IsCompleteAdditiveComplement B S) : 0 ∈ S :=
  h.symm.zero_mem_left

/-- Power-of-two part set `{2 ^ b : b ∈ B}`. -/
def twoPowSet (B : Set ℕ) : Set ℕ :=
  {a : ℕ | ∃ b ∈ B, 2 ^ b = a}

/-- Definitional unfolding of `twoPowSet`. -/
theorem twoPowSet_def (B : Set ℕ) :
    twoPowSet B = {a : ℕ | ∃ b ∈ B, 2 ^ b = a} :=
  rfl

/-- Membership characterization for `twoPowSet`. -/
@[grind =]
theorem mem_twoPowSet {B : Set ℕ} {a : ℕ} :
    a ∈ twoPowSet B ↔ ∃ b ∈ B, 2 ^ b = a :=
  Iff.rfl

/-- `2 ^ b ∈ twoPowSet B` holds if and only if `b ∈ B`. -/
@[simp, grind =]
theorem twoPow_mem_twoPowSet_iff {B : Set ℕ} {b : ℕ} :
    2 ^ b ∈ twoPowSet B ↔ b ∈ B := by
  constructor
  · rintro ⟨b', hb', heq⟩
    rwa [← Nat.pow_right_injective (by decide : 2 ≤ 2) heq]
  · exact fun hb ↦ ⟨b, hb, rfl⟩

/-- Every element of `twoPowSet B` is at least `1`. -/
theorem pos_of_mem_twoPowSet {B : Set ℕ} {a : ℕ} (ha : a ∈ twoPowSet B) : 1 ≤ a := by
  rcases ha with ⟨b, _, rfl⟩
  exact Nat.one_le_two_pow

/-- `twoPowSet B` is contained in `{n : ℕ | 1 ≤ n}`. -/
theorem twoPowSet_subset_Ici_one (B : Set ℕ) : twoPowSet B ⊆ {n : ℕ | 1 ≤ n} :=
  fun _ ha ↦ pos_of_mem_twoPowSet ha

/-- `0` never belongs to `twoPowSet B`. -/
@[simp, grind .]
theorem zero_notMem_twoPowSet (B : Set ℕ) : 0 ∉ twoPowSet B :=
  fun h ↦ absurd (pos_of_mem_twoPowSet h) (by decide)

/-- `twoPowSet B` is infinite if and only if `B` is infinite. -/
theorem twoPowSet_infinite_iff {B : Set ℕ} : (twoPowSet B).Infinite ↔ B.Infinite := by
  have himg : twoPowSet B = (fun b : ℕ ↦ 2 ^ b) '' B := rfl
  rw [himg]
  exact Set.infinite_image_iff (Nat.pow_right_injective (by decide : 2 ≤ 2)).injOn

/-- Order-enumeration compatibility: for infinite `B`, the `n`-th element of `twoPowSet B` is
`2 ^ Nat.nth (· ∈ B) n`. -/
theorem nth_twoPowSet {B : Set ℕ} (hB : B.Infinite) (n : ℕ) :
    Nat.nth (· ∈ twoPowSet B) n = 2 ^ Nat.nth (· ∈ B) n := by
  have hA : (twoPowSet B).Infinite := twoPowSet_infinite_iff.mpr hB
  have hcomp := Nat.nth_comp_of_strictMono (p := (· ∈ twoPowSet B)) (n := n)
    (fun _ _ h ↦ Nat.pow_lt_pow_right (by decide : 1 < 2) h)
    (fun k ⟨b, _, hb⟩ ↦ ⟨b, hb⟩)
    (fun hfi ↦ (hA hfi).elim)
  have hpred : (fun i : ℕ ↦ 2 ^ i ∈ twoPowSet B) = (· ∈ B) :=
    funext fun _ ↦ propext twoPow_mem_twoPowSet_iff
  rw [hpred] at hcomp
  exact hcomp.symm

/-- Dyadic subset-sum set `{\sum_{d ∈ D} 2^d : D ⊆ S, D.Nonempty}`. -/
def dyadicSubsetSumSet (S : Set ℕ) : Set ℕ :=
  {m : ℕ | ∃ D : Finset ℕ, D.Nonempty ∧ (↑D : Set ℕ) ⊆ S ∧ ∑ d ∈ D, 2 ^ d = m}

/-- Definitional unfolding of `dyadicSubsetSumSet`. -/
theorem dyadicSubsetSumSet_def (S : Set ℕ) :
    dyadicSubsetSumSet S =
      {m : ℕ | ∃ D : Finset ℕ, D.Nonempty ∧ (↑D : Set ℕ) ⊆ S ∧ ∑ d ∈ D, 2 ^ d = m} :=
  rfl

/-- Membership characterization for `dyadicSubsetSumSet`. -/
@[grind =]
theorem mem_dyadicSubsetSumSet {S : Set ℕ} {m : ℕ} :
    m ∈ dyadicSubsetSumSet S ↔
      ∃ D : Finset ℕ, D.Nonempty ∧ (↑D : Set ℕ) ⊆ S ∧ ∑ d ∈ D, 2 ^ d = m :=
  Iff.rfl

/-- `dyadicSubsetSumSet S` coincides with the base-`2` digit-support set `Nat.gadicSet 2 S`. -/
theorem dyadicSubsetSumSet_eq_gadicSet (S : Set ℕ) :
    dyadicSubsetSumSet S = Nat.gadicSet 2 S := by
  ext m
  simp only [mem_dyadicSubsetSumSet, Nat.gadicSet_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨D, hD, hDS, rfl⟩
    exact ⟨D, hD, hDS, fun _ ↦ 1, fun _ _ ↦ ⟨le_rfl, le_rfl⟩, by simp⟩
  · rintro ⟨D, hD, hDS, a, ha, rfl⟩
    refine ⟨D, hD, hDS, Finset.sum_congr rfl fun d hd ↦ ?_⟩
    have had : a d = 1 := by have := ha d hd; omega
    simp [had]

/-- Every element of `dyadicSubsetSumSet S` is at least `1`. -/
theorem pos_of_mem_dyadicSubsetSumSet {S : Set ℕ} {m : ℕ} (hm : m ∈ dyadicSubsetSumSet S) :
    1 ≤ m := by
  rw [dyadicSubsetSumSet_eq_gadicSet] at hm
  exact Nat.pos_of_mem_gadicSet hm

/-- `dyadicSubsetSumSet S` is contained in `{n : ℕ | 1 ≤ n}`. -/
theorem dyadicSubsetSumSet_subset_Ici_one (S : Set ℕ) :
    dyadicSubsetSumSet S ⊆ {n : ℕ | 1 ≤ n} :=
  fun _ hm ↦ pos_of_mem_dyadicSubsetSumSet hm

/-- `0` never belongs to `dyadicSubsetSumSet S`. -/
@[simp, grind .]
theorem zero_notMem_dyadicSubsetSumSet (S : Set ℕ) : 0 ∉ dyadicSubsetSumSet S :=
  fun h ↦ absurd (pos_of_mem_dyadicSubsetSumSet h) (by decide)

/-- Every power of two `2 ^ s` with `s ∈ S` belongs to `dyadicSubsetSumSet S`. -/
theorem twoPow_mem_dyadicSubsetSumSet {S : Set ℕ} {s : ℕ} (hs : s ∈ S) :
    2 ^ s ∈ dyadicSubsetSumSet S :=
  ⟨{s}, Finset.singleton_nonempty s, by simp [hs], by simp⟩

/-- Injectivity of finite dyadic sums `D ↦ ∑ d ∈ D, 2 ^ d`. -/
theorem sum_two_pow_inj {D₁ D₂ : Finset ℕ}
    (h : ∑ d ∈ D₁, 2 ^ d = ∑ d ∈ D₂, 2 ^ d) : D₁ = D₂ := by
  ext r
  have h1 := Nat.radixDigit_sum_finset (by decide : 2 ≤ 2) D₁ (a := fun _ ↦ 1)
    (fun _ _ ↦ by decide) r
  have h2 := Nat.radixDigit_sum_finset (by decide : 2 ≤ 2) D₂ (a := fun _ ↦ 1)
    (fun _ _ ↦ by decide) r
  simp only [one_mul] at h1 h2
  rw [h, h2] at h1
  by_cases hr₁ : r ∈ D₁ <;> by_cases hr₂ : r ∈ D₂ <;> simp [hr₁, hr₂] at h1 ⊢

private def binarySupport (m : ℕ) : Finset ℕ :=
  (Finset.range m).filter fun r ↦ Nat.radixDigit 2 r m ≠ 0

private lemma sum_two_pow_binarySupport (m : ℕ) :
    ∑ r ∈ binarySupport m, 2 ^ r = m := by
  have hm_lt : m < 2 ^ m := Nat.lt_pow_self (by decide : 1 < 2)
  conv_rhs => rw [Nat.eq_sum_radixDigit_of_lt_pow (by decide : 0 < 2) hm_lt]
  have hsub : binarySupport m ⊆ Finset.range m := Finset.filter_subset _ _
  calc
    ∑ r ∈ binarySupport m, 2 ^ r
        = ∑ r ∈ binarySupport m, Nat.radixDigit 2 r m * 2 ^ r := by
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hne : Nat.radixDigit 2 r m ≠ 0 := (Finset.mem_filter.mp hr).2
            have hlt : Nat.radixDigit 2 r m < 2 := Nat.radixDigit_lt (by decide) r m
            have heq : Nat.radixDigit 2 r m = 1 := by omega
            rw [heq, one_mul]
      _ = ∑ r ∈ Finset.range m, Nat.radixDigit 2 r m * 2 ^ r := by
            refine Finset.sum_subset hsub fun r hr hnot ↦ ?_
            have hz : Nat.radixDigit 2 r m = 0 := by
              by_contra hne
              exact hnot (Finset.mem_filter.mpr ⟨hr, hne⟩)
            rw [hz, zero_mul]

private lemma binarySupport_nonempty_of_pos {m : ℕ} (hm : 1 ≤ m) :
    (binarySupport m).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hsum := sum_two_pow_binarySupport m
  rw [hempty, Finset.sum_empty] at hsum
  omega

private lemma binarySupport_sum_two_pow (D : Finset ℕ) :
    binarySupport (∑ d ∈ D, 2 ^ d) = D :=
  sum_two_pow_inj (sum_two_pow_binarySupport _)

private lemma coe_binarySupport_subset_of_mem_dyadicSubsetSumSet {S : Set ℕ} {m : ℕ}
    (hm : m ∈ dyadicSubsetSumSet S) : (↑(binarySupport m) : Set ℕ) ⊆ S := by
  rcases hm with ⟨D, _, hDS, rfl⟩
  rwa [binarySupport_sum_two_pow]

/-- Every positive integer `n ≥ 1` has a unique nonempty finite binary support `J : Finset ℕ`
satisfying `∑ j ∈ J, 2 ^ j = n`. -/
theorem existsUnique_finset_sum_two_pow {n : ℕ} (hn : 1 ≤ n) :
    ∃! J : Finset ℕ, J.Nonempty ∧ ∑ j ∈ J, 2 ^ j = n :=
  ⟨binarySupport n, ⟨binarySupport_nonempty_of_pos hn, sum_two_pow_binarySupport n⟩,
    fun _ ⟨_, hsum⟩ ↦ (sum_two_pow_inj (hsum.trans (sum_two_pow_binarySupport n).symm))⟩

/-- Every `m ∈ dyadicSubsetSumSet S` has a unique nonempty finite subset `D ⊆ S` with
`∑ d ∈ D, 2 ^ d = m`. -/
theorem existsUnique_finset_of_mem_dyadicSubsetSumSet {S : Set ℕ} {m : ℕ}
    (hm : m ∈ dyadicSubsetSumSet S) :
    ∃! D : Finset ℕ, D.Nonempty ∧ (↑D : Set ℕ) ⊆ S ∧ ∑ d ∈ D, 2 ^ d = m := by
  rcases hm with ⟨D, hD, hDS, rfl⟩
  exact ⟨D, ⟨hD, hDS, rfl⟩, fun D' ⟨_, _, hsum⟩ ↦ sum_two_pow_inj hsum⟩

/-- `dyadicSubsetSumSet S` is infinite if and only if `S` is infinite. -/
theorem dyadicSubsetSumSet_infinite_iff {S : Set ℕ} :
    (dyadicSubsetSumSet S).Infinite ↔ S.Infinite := by
  constructor
  · intro hinf hfin
    have hsub : dyadicSubsetSumSet S ⊆
        (fun D : Finset ℕ ↦ ∑ d ∈ D, 2 ^ d) '' (hfin.toFinset.powerset : Set (Finset ℕ)) := by
      rintro m ⟨D, _, hDS, rfl⟩
      refine ⟨D, ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_powerset]
      intro d hd
      exact hfin.mem_toFinset.mpr (hDS hd)
    exact hinf ((Finset.finite_toSet _).image _ |>.subset hsub)
  · intro hS
    have hsub : twoPowSet S ⊆ dyadicSubsetSumSet S := by
      rintro _ ⟨s, hs, rfl⟩
      exact twoPow_mem_dyadicSubsetSumSet hs
    exact (twoPowSet_infinite_iff.mpr hS).mono hsub

/-! ### 4. The Dai–Chen question -/

/-- Any strictly monotone sequence `a : ℕ → ℕ` coincides with the canonical order enumeration
`Nat.nth (· ∈ Set.range a)`. -/
theorem eq_nth_of_strictMono_range {a : ℕ → ℕ} (ha : StrictMono a) :
    a = Nat.nth (· ∈ Set.range a) := by
  let A : Set ℕ := Set.range a
  have hA : A.Infinite := Set.infinite_range_of_injective ha.injective
  have heq := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p := (· ∈ A)) a
    (fun y hy ↦ let ⟨k, hk⟩ := hy; ⟨k, fun hf ↦ (hA hf).elim, hk⟩)
    (fun k _ ↦ ⟨k, rfl⟩)
    (ha.strictMonoOn _)
  funext n
  exact heq (fun hf ↦ (hA hf).elim)

/-- Statement of the Dai–Chen question: existence of two infinite subsets `A, M ⊆ ℕ_{≥ 1}` whose
1-indexed enumeration `a_n = Nat.nth (· ∈ A) (n - 1)` satisfies
`(log a_{n+1} - log a_n) / log n → +∞` as `n → ∞`, `p(n, A, M) > 0` for all sufficiently large `n`,
and `p(·, A, M)` has polynomial growth. -/
def DaiChenQuestion : Prop :=
  ∃ A M : Set ℕ,
    A ⊆ {n : ℕ | 1 ≤ n} ∧ M ⊆ {n : ℕ | 1 ≤ n} ∧
    A.Infinite ∧ M.Infinite ∧
    Filter.Tendsto
      (fun n : ℕ ↦
        (Real.log (Nat.nth (· ∈ A) n : ℝ) - Real.log (Nat.nth (· ∈ A) (n - 1) : ℝ)) /
          Real.log (n : ℝ))
      Filter.atTop Filter.atTop ∧
    (∀ᶠ n : ℕ in Filter.atTop, 0 < restrictedPartitionCount n A M) ∧
    HasPolynomialGrowth A M

/-- Definitional unfolding of `DaiChenQuestion`. -/
theorem daiChenQuestion_def :
    DaiChenQuestion =
      (∃ A M : Set ℕ,
        A ⊆ {n : ℕ | 1 ≤ n} ∧ M ⊆ {n : ℕ | 1 ≤ n} ∧
        A.Infinite ∧ M.Infinite ∧
        Filter.Tendsto
          (fun n : ℕ ↦
            (Real.log (Nat.nth (· ∈ A) n : ℝ) - Real.log (Nat.nth (· ∈ A) (n - 1) : ℝ)) /
              Real.log (n : ℝ))
          Filter.atTop Filter.atTop ∧
        (∀ᶠ n : ℕ in Filter.atTop, 0 < restrictedPartitionCount n A M) ∧
        HasPolynomialGrowth A M) :=
  rfl

/-- Logical unfolding equivalence for `DaiChenQuestion`. -/
theorem daiChenQuestion_iff :
    DaiChenQuestion ↔
      ∃ A M : Set ℕ,
        A ⊆ {n : ℕ | 1 ≤ n} ∧ M ⊆ {n : ℕ | 1 ≤ n} ∧
        A.Infinite ∧ M.Infinite ∧
        Filter.Tendsto
          (fun n : ℕ ↦
            (Real.log (Nat.nth (· ∈ A) n : ℝ) - Real.log (Nat.nth (· ∈ A) (n - 1) : ℝ)) /
              Real.log (n : ℝ))
          Filter.atTop Filter.atTop ∧
        (∀ᶠ n : ℕ in Filter.atTop, 0 < restrictedPartitionCount n A M) ∧
        HasPolynomialGrowth A M :=
  Iff.rfl

/-- Sequence formulation of `DaiChenQuestion` in terms of a strictly monotone sequence `a : ℕ → ℕ`
of positive integers enumerating `A = Set.range a`. -/
theorem daiChenQuestion_iff_strictMono_range :
    DaiChenQuestion ↔
      ∃ (a : ℕ → ℕ) (M : Set ℕ),
        StrictMono a ∧ (∀ k, 1 ≤ a k) ∧
        M ⊆ {n : ℕ | 1 ≤ n} ∧ M.Infinite ∧
        Filter.Tendsto
          (fun n : ℕ ↦
            (Real.log (a (n + 1) : ℝ) - Real.log (a n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ))
          Filter.atTop Filter.atTop ∧
        (∀ᶠ n : ℕ in Filter.atTop, 0 < restrictedPartitionCount n (Set.range a) M) ∧
        HasPolynomialGrowth (Set.range a) M := by
  constructor
  · rintro ⟨A, M, hA1, hM1, hAinf, hMinf, hlim, hpos, hpoly⟩
    have hrange : Set.range (Nat.nth (· ∈ A)) = A := Nat.range_nth_of_infinite hAinf
    refine ⟨Nat.nth (· ∈ A), M, Nat.nth_strictMono hAinf,
      fun k ↦ hA1 (Nat.nth_mem_of_infinite hAinf k), hM1, hMinf, ?_, ?_, ?_⟩
    · exact (Filter.tendsto_add_atTop_iff_nat 1).mpr hlim
    · rwa [hrange]
    · rwa [hrange]
  · rintro ⟨a, M, ha, ha1, hM1, hMinf, hlim, hpos, hpoly⟩
    have hnth : a = Nat.nth (· ∈ Set.range a) := eq_nth_of_strictMono_range ha
    refine ⟨Set.range a, M, ?_, hM1, Set.infinite_range_of_injective ha.injective,
      hMinf, ?_, hpos, hpoly⟩
    · rintro _ ⟨k, rfl⟩
      exact ha1 k
    · rw [← hnth]
      exact (Filter.tendsto_add_atTop_iff_nat 1).mp hlim

/-- Equivalent sequence formulation of `DaiChenQuestion` with `Real.log (n : ℝ)` in the
denominator of the 0-indexed consecutive log-difference ratio. -/
theorem daiChenQuestion_iff_strictMono_range_log_nat :
    DaiChenQuestion ↔
      ∃ (a : ℕ → ℕ) (M : Set ℕ),
        StrictMono a ∧ (∀ k, 1 ≤ a k) ∧
        M ⊆ {n : ℕ | 1 ≤ n} ∧ M.Infinite ∧
        Filter.Tendsto
          (fun n : ℕ ↦
            (Real.log (a (n + 1) : ℝ) - Real.log (a n : ℝ)) / Real.log (n : ℝ))
          Filter.atTop Filter.atTop ∧
        (∀ᶠ n : ℕ in Filter.atTop, 0 < restrictedPartitionCount n (Set.range a) M) ∧
        HasPolynomialGrowth (Set.range a) M := by
  rw [daiChenQuestion_iff_strictMono_range]
  refine exists_congr fun a ↦ exists_congr fun M ↦ ?_
  refine and_congr_right fun ha ↦ and_congr_right fun ha1 ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_left fun _ ↦ ?_
  let u : ℕ → ℝ := fun n ↦ Real.log (a (n + 1) : ℝ) - Real.log (a n : ℝ)
  have hu : ∀ n, 0 ≤ u n := fun n ↦ by
    have han : (0 : ℝ) < (a n : ℝ) := by exact_mod_cast ha1 n
    have hle : (a n : ℝ) ≤ (a (n + 1) : ℝ) := by exact_mod_cast (ha (Nat.lt_succ_self n)).le
    exact sub_nonneg.mpr (Real.log_le_log han hle)
  constructor
  · intro hlim
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlim
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hlog_le : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)
    exact div_le_div_of_nonneg_left (hu n) hlog_pos hlog_le
  · intro hlim
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_
      (hlim.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
    have hlog1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < n + 1 by omega))
    have hsq : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      exact_mod_cast (show n + 1 ≤ n ^ 2 by nlinarith)
    have hlog_le : Real.log ((n + 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) hsq
    rw [div_div, mul_comm _ (2 : ℝ)]
    exact div_le_div_of_nonneg_left (hu n) hlog1_pos hlog_le

/-! ### 5. Main dyadic partition theorem -/

private lemma restrictedPartitionCount_pos_of_completeAdditiveComplement
    {B S : Set ℕ} (hcomp : IsCompleteAdditiveComplement B S) {n : ℕ} (hn : 1 ≤ n) :
    0 < restrictedPartitionCount n (twoPowSet B) (dyadicSubsetSumSet S) := by
  classical
  rw [restrictedPartitionCount_pos_iff (zero_notMem_twoPowSet B)]
  obtain ⟨J, ⟨_, hJ_sum⟩, _⟩ := existsUnique_finset_sum_two_pow hn
  choose fb hfb fs hfs hfbs using isCompleteAdditiveComplement_iff.mp hcomp
  let B₀ : Finset ℕ := J.image fb
  let Jb : ℕ → Finset ℕ := fun b ↦ J.filter fun j ↦ fb j = b
  let coeff : ℕ → ℕ := fun b ↦ ∑ j ∈ Jb b, 2 ^ fs j
  let m : ℕ →₀ ℕ := ∑ b ∈ B₀, Finsupp.single (2 ^ b) (coeff b)
  have hpow_inj : Function.Injective (fun b : ℕ ↦ 2 ^ b) :=
    Nat.pow_right_injective (by decide : 2 ≤ 2)
  have hcoeff_mem : ∀ b ∈ B₀, coeff b ∈ dyadicSubsetSumSet S := by
    intro b hb
    obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_image.mp hb
    have hJb_ne : (Jb (fb j₀)).Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨hj₀, rfl⟩⟩
    have hinj : Set.InjOn fs (Jb (fb j₀)) := by
      intro j₁ hj₁ j₂ hj₂ heq
      have h1 : fb j₁ = fb j₀ := (Finset.mem_filter.mp hj₁).2
      have h2 : fb j₂ = fb j₀ := (Finset.mem_filter.mp hj₂).2
      have hs1 := hfbs j₁
      have hs2 := hfbs j₂
      omega
    refine ⟨(Jb (fb j₀)).image fs, hJb_ne.image fs, ?_, ?_⟩
    · intro d hd
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hd
      exact hfs j
    · rw [Finset.sum_image hinj]
  have hm_apply_pow : ∀ b ∈ B₀, m (2 ^ b) = coeff b := by
    intro b hb
    dsimp only [m]
    rw [Finset.sum_apply', Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'
      exact Finsupp.single_eq_of_ne (hpow_inj.ne hb'.symm)
    · intro hnot
      exact (hnot hb).elim
  have hsupp : m.support = B₀.image (fun b ↦ 2 ^ b) := by
    ext a
    simp only [Finsupp.mem_support_iff, Finset.mem_image]
    constructor
    · intro hne
      by_contra hnot
      push Not at hnot
      have hz : m a = 0 := by
        dsimp only [m]
        rw [Finset.sum_apply']
        exact Finset.sum_eq_zero fun b hb ↦ Finsupp.single_eq_of_ne (hnot b hb).symm
      exact hne hz
    · rintro ⟨b, hb, rfl⟩
      rw [hm_apply_pow b hb]
      have hpos := pos_of_mem_dyadicSubsetSumSet (hcoeff_mem b hb)
      omega
  refine ⟨m, ?_, ?_, ?_⟩
  · intro a ha
    rw [Finset.mem_coe, hsupp, Finset.mem_image] at ha
    rcases ha with ⟨b, hb, rfl⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨fb j, hfb j, rfl⟩
  · intro a ha
    rw [hsupp, Finset.mem_image] at ha
    rcases ha with ⟨b, hb, rfl⟩
    rw [hm_apply_pow b hb]
    exact hcoeff_mem b hb
  · change ∑ a ∈ m.support, m a * a = n
    rw [hsupp, Finset.sum_image (fun b₁ _ b₂ _ h ↦ hpow_inj h)]
    have hstep : ∑ b ∈ B₀, m (2 ^ b) * 2 ^ b = ∑ b ∈ B₀, ∑ j ∈ Jb b, 2 ^ j := by
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [hm_apply_pow b hb]
      dsimp only [coeff]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hfb_eq : fb j = b := (Finset.mem_filter.mp hj).2
      rw [← pow_add, add_comm, ← hfb_eq, hfbs j]
    have hbiU : B₀.biUnion Jb = J := by
      ext j
      simp only [B₀, Jb, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hj, _⟩ ↦ hj, fun hj ↦ ⟨fb j, ⟨j, hj, rfl⟩, hj, rfl⟩⟩
    have hdisj : (B₀ : Set ℕ).PairwiseDisjoint Jb := by
      intro b₁ _ b₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro j hj₁ hj₂
      exact hne ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2)
    rw [hstep, ← Finset.sum_biUnion hdisj, hbiU, hJ_sum]

private lemma hasPolynomialGrowth_of_completeAdditiveComplement_bound
    {B S : Set ℕ}
    (hbound : (fun x : ℝ ↦ (B.realCount x : ℝ) * (S.realCount x : ℝ)) =O[Filter.atTop]
      fun x : ℝ ↦ x) :
    HasPolynomialGrowth (twoPowSet B) (dyadicSubsetSumSet S) := by
  classical
  obtain ⟨c₀, hc₀, hEv⟩ := Asymptotics.isBigO_iff'.mp hbound
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hEv
  let M₀ : ℝ := max X₀ 0
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let n₀ : ℕ := max 2 ⌈Real.exp (M₀ * Real.log 2)⌉₊
  refine ⟨c₀, hc₀, n₀, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_left 2 _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let N : ℝ := Real.log (n : ℝ) / Real.log 2
  have hM₀_le_N : M₀ ≤ N := by
    have hexp_le : Real.exp (M₀ * Real.log 2) ≤ (n : ℝ) := by
      have hceil : ⌈Real.exp (M₀ * Real.log 2)⌉₊ ≤ n := (le_max_right 2 _).trans hn
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have hlog_le : M₀ * Real.log 2 ≤ Real.log (n : ℝ) := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le
    exact (le_div_iff₀ hlog2).mpr hlog_le
  have hN0 : 0 ≤ N := (le_max_right X₀ 0).trans hM₀_le_N
  have hcount_le : (B.realCount N : ℝ) * (S.realCount N : ℝ) ≤ c₀ * N := by
    have hnorm := hX₀ N ((le_max_left X₀ 0).trans hM₀_le_N)
    rwa [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hN0] at hnorm
  let K : ℕ := ⌊N⌋₊
  let SB_fin : Finset (ℕ × ℕ) :=
    ((Finset.Iic K).filter (· ∈ S) ×ˢ (Finset.Iic K).filter (· ∈ B)).filter
      fun p ↦ p.1 + p.2 ≤ K
  have hSB_card : SB_fin.card ≤ B.realCount N * S.realCount N := by
    calc
      SB_fin.card
          ≤ ((Finset.Iic K).filter (· ∈ S) ×ˢ (Finset.Iic K).filter (· ∈ B)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
      _ = S.natCount K * B.natCount K := by
            rw [Finset.card_product, Set.natCount_eq_card_filter, Set.natCount_eq_card_filter]
      _ = B.realCount N * S.realCount N := by
            rw [Set.realCount_eq_natCount_floor B hN0, Set.realCount_eq_natCount_floor S hN0,
              mul_comm]
  let P : (ℕ →₀ ℕ) → Finset (ℕ × ℕ) := fun m ↦
    m.support.biUnion fun a ↦ (binarySupport (m a)).image fun s ↦ (s, Nat.log 2 a)
  have hlog_mem : ∀ {m : ℕ →₀ ℕ},
      m ∈ restrictedPartitionSet n (twoPowSet B) (dyadicSubsetSumSet S) →
      ∀ {a : ℕ}, a ∈ m.support → Nat.log 2 a ∈ B ∧ 2 ^ Nat.log 2 a = a := by
    intro m hm a ha
    obtain ⟨b, hbB, rfl⟩ := hm.1 ha
    rw [Nat.log_pow (by decide : 1 < 2)]
    exact ⟨hbB, rfl⟩
  have hmem_P_iff : ∀ {m : ℕ →₀ ℕ},
      m ∈ restrictedPartitionSet n (twoPowSet B) (dyadicSubsetSumSet S) →
      ∀ s b : ℕ, (s, b) ∈ P m ↔ s ∈ binarySupport (m (2 ^ b)) := by
    intro m hm s b
    simp only [P, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨a, ha, s', hs', rfl, rfl⟩
      rw [(hlog_mem hm ha).2]
      exact hs'
    · intro hs
      have hm_ne : m (2 ^ b) ≠ 0 := by
        intro h0
        rw [h0] at hs
        simp [binarySupport] at hs
      exact ⟨2 ^ b, Finsupp.mem_support_iff.mpr hm_ne, s, hs, rfl,
        Nat.log_pow (by decide : 1 < 2) b⟩
  have hsum_P : ∀ {m : ℕ →₀ ℕ},
      m ∈ restrictedPartitionSet n (twoPowSet B) (dyadicSubsetSumSet S) →
      ∑ p ∈ P m, 2 ^ (p.1 + p.2) = n := by
    intro m hm
    have hdisj : (m.support : Set ℕ).PairwiseDisjoint
        (fun a ↦ (binarySupport (m a)).image fun s ↦ (s, Nat.log 2 a)) := by
      intro a₁ ha₁ a₂ ha₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨s₂, _, heq⟩ := Finset.mem_image.mp hp₂
      have hlog_eq : Nat.log 2 a₂ = Nat.log 2 a₁ := (Prod.ext_iff.mp heq).2
      apply hne
      rw [← (hlog_mem hm ha₁).2, ← (hlog_mem hm ha₂).2, hlog_eq]
    dsimp only [P]
    rw [Finset.sum_biUnion hdisj]
    calc
      ∑ a ∈ m.support, ∑ p ∈ (binarySupport (m a)).image (fun s ↦ (s, Nat.log 2 a)),
          2 ^ (p.1 + p.2)
          = ∑ a ∈ m.support, ∑ s ∈ binarySupport (m a), 2 ^ (s + Nat.log 2 a) := by
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_image ?_
              intro s₁ _ s₂ _ h
              exact (Prod.ext_iff.mp h).1
      _ = ∑ a ∈ m.support, m a * a := by
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            calc
              ∑ s ∈ binarySupport (m a), 2 ^ (s + Nat.log 2 a)
                  = (∑ s ∈ binarySupport (m a), 2 ^ s) * 2 ^ Nat.log 2 a := by
                      simp_rw [pow_add]
                      exact (Finset.sum_mul _ _ _).symm
              _ = m a * a := by
                    rw [sum_two_pow_binarySupport, (hlog_mem hm ha).2]
      _ = n := hm.2.2
  let hfin := finite_restrictedPartitionSet (zero_notMem_twoPowSet B) n (dyadicSubsetSumSet S)
  let T : Finset (ℕ →₀ ℕ) := hfin.toFinset
  have hmaps : Set.MapsTo P T SB_fin.powerset := by
    intro m hmT
    have hm : m ∈ restrictedPartitionSet n (twoPowSet B) (dyadicSubsetSumSet S) :=
      hfin.mem_toFinset.mp hmT
    rw [Finset.mem_coe, Finset.mem_powerset]
    rintro ⟨s, b⟩ hsb
    have hpow_le : 2 ^ (s + b) ≤ n := by
      rw [← hsum_P hm]
      exact Finset.single_le_sum (f := fun p : ℕ × ℕ ↦ 2 ^ (p.1 + p.2))
        (fun _ _ ↦ Nat.zero_le _) hsb
    have hsb_le_N : ((s + b : ℕ) : ℝ) ≤ N := by
      have hcast : ((2 : ℝ) ^ (s + b)) ≤ (n : ℝ) := by exact_mod_cast hpow_le
      have hlog : ((s + b : ℕ) : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
        simpa only [Real.log_pow] using Real.log_le_log (by positivity) hcast
      exact (le_div_iff₀ hlog2).mpr hlog
    have hsb_le_K : s + b ≤ K := (Nat.le_floor_iff hN0).mpr hsb_le_N
    obtain ⟨a, ha, s', hs', heq_s, heq_b⟩ := by
      simpa only [P, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq] using hsb
    subst heq_s heq_b
    have hsS : s' ∈ S :=
      coe_binarySupport_subset_of_mem_dyadicSubsetSumSet (hm.2.1 a ha) hs'
    have hbB : Nat.log 2 a ∈ B := (hlog_mem hm ha).1
    simp only [SB_fin, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic]
    exact ⟨⟨⟨by omega, hsS⟩, ⟨by omega, hbB⟩⟩, hsb_le_K⟩
  have hinj : Set.InjOn P T := by
    intro m₁ hm₁T m₂ hm₂T hPeq
    have hm₁ := hfin.mem_toFinset.mp hm₁T
    have hm₂ := hfin.mem_toFinset.mp hm₂T
    have hpow_eq : ∀ b : ℕ, m₁ (2 ^ b) = m₂ (2 ^ b) := by
      intro b
      have hbin : binarySupport (m₁ (2 ^ b)) = binarySupport (m₂ (2 ^ b)) := by
        ext s
        rw [← hmem_P_iff hm₁ s b, hPeq, hmem_P_iff hm₂ s b]
      rw [← sum_two_pow_binarySupport (m₁ (2 ^ b)), ← sum_two_pow_binarySupport (m₂ (2 ^ b)),
        hbin]
    ext a
    by_cases ha : a ∈ twoPowSet B
    · rcases ha with ⟨b, _, rfl⟩
      exact hpow_eq b
    · have ha₁ : a ∉ m₁.support := fun hs ↦ ha (hm₁.1 hs)
      have ha₂ : a ∉ m₂.support := fun hs ↦ ha (hm₂.1 hs)
      rw [Finsupp.notMem_support_iff.mp ha₁, Finsupp.notMem_support_iff.mp ha₂]
  have hcard_T : restrictedPartitionCount n (twoPowSet B) (dyadicSubsetSumSet S) ≤
      2 ^ SB_fin.card := by
    rw [restrictedPartitionCount_def, Set.ncard_eq_toFinset_card _ hfin]
    exact (Finset.card_le_card_of_injOn P hmaps hinj).trans_eq (Finset.card_powerset SB_fin)
  have hexp_le : (SB_fin.card : ℝ) ≤ c₀ * N :=
    (by exact_mod_cast hSB_card : (SB_fin.card : ℝ) ≤
      (B.realCount N : ℝ) * (S.realCount N : ℝ)).trans hcount_le
  calc
    (restrictedPartitionCount n (twoPowSet B) (dyadicSubsetSumSet S) : ℝ)
        ≤ ((2 ^ SB_fin.card : ℕ) : ℝ) := by exact_mod_cast hcard_T
    _ = (2 : ℝ) ^ (SB_fin.card : ℝ) := by
          rw [Real.rpow_natCast]
          push_cast
          rfl
    _ ≤ (2 : ℝ) ^ (c₀ * N) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le
    _ = (n : ℝ) ^ c₀ := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
            Real.rpow_def_of_pos hn_pos]
          congr 1
          dsimp only [N]
          have hne : Real.log 2 ≠ 0 := hlog2.ne'
          field_simp [hne]

/-- If `B` and `S` are complete additive complements satisfying `B(x) S(x) = O(x)`, then for
`A = twoPowSet B` and `M = dyadicSubsetSumSet S`, one has `restrictedPartitionCount n A M > 0` for
every `n ≥ 1` and `restrictedPartitionCount · A M` has polynomial growth. -/
theorem restrictedPartitionCount_pos_and_hasPolynomialGrowth_of_completeAdditiveComplement
    {B S : Set ℕ} (hcomp : IsCompleteAdditiveComplement B S)
    (hbound : (fun x : ℝ ↦ (B.realCount x : ℝ) * (S.realCount x : ℝ)) =O[Filter.atTop]
      fun x : ℝ ↦ x) :
    (∀ n : ℕ, 1 ≤ n →
      0 < restrictedPartitionCount n (twoPowSet B) (dyadicSubsetSumSet S)) ∧
    HasPolynomialGrowth (twoPowSet B) (dyadicSubsetSumSet S) :=
  ⟨fun _ hn ↦ restrictedPartitionCount_pos_of_completeAdditiveComplement hcomp hn,
    hasPolynomialGrowth_of_completeAdditiveComplement_bound hbound⟩

/-! ### 6. Infinite dyadic parity non-vacuity witness -/

/-- Natural numbers whose nonzero binary digits occur only at even bit indices. -/
def evenBitSet : Set ℕ :=
  {b : ℕ | ∀ r : ℕ, r % 2 = 1 → Nat.radixDigit 2 r b = 0}

/-- Definitional unfolding of `evenBitSet`. -/
theorem evenBitSet_def :
    evenBitSet = {b : ℕ | ∀ r : ℕ, r % 2 = 1 → Nat.radixDigit 2 r b = 0} :=
  rfl

/-- Membership characterization for `evenBitSet`. -/
@[simp, grind =]
theorem mem_evenBitSet {b : ℕ} :
    b ∈ evenBitSet ↔ ∀ r : ℕ, r % 2 = 1 → Nat.radixDigit 2 r b = 0 :=
  Iff.rfl

/-- Natural numbers whose nonzero binary digits occur only at odd bit indices. -/
def oddBitSet : Set ℕ :=
  {s : ℕ | ∀ r : ℕ, r % 2 = 0 → Nat.radixDigit 2 r s = 0}

/-- Definitional unfolding of `oddBitSet`. -/
theorem oddBitSet_def :
    oddBitSet = {s : ℕ | ∀ r : ℕ, r % 2 = 0 → Nat.radixDigit 2 r s = 0} :=
  rfl

/-- Membership characterization for `oddBitSet`. -/
@[simp, grind =]
theorem mem_oddBitSet {s : ℕ} :
    s ∈ oddBitSet ↔ ∀ r : ℕ, r % 2 = 0 → Nat.radixDigit 2 r s = 0 :=
  Iff.rfl

/-- Concrete non-vacuity witness on infinite intended-domain sets: `evenBitSet` and `oddBitSet`
are both infinite, form complete additive complements, satisfy `B(x) S(x) = O(x)`, and therefore
yield infinite sets `twoPowSet evenBitSet` and `dyadicSubsetSumSet oddBitSet` with everywhere
positive restricted partition counts on `n ≥ 1` and polynomial growth. -/
theorem evenBitSet_oddBitSet_partition_witness :
    evenBitSet.Infinite ∧ oddBitSet.Infinite ∧
    IsCompleteAdditiveComplement evenBitSet oddBitSet ∧
    ((fun x : ℝ ↦ (evenBitSet.realCount x : ℝ) * (oddBitSet.realCount x : ℝ)) =O[Filter.atTop]
      fun x : ℝ ↦ x) ∧
    (twoPowSet evenBitSet).Infinite ∧ (dyadicSubsetSumSet oddBitSet).Infinite ∧
    (∀ n : ℕ, 1 ≤ n →
      0 < restrictedPartitionCount n (twoPowSet evenBitSet) (dyadicSubsetSumSet oddBitSet)) ∧
    HasPolynomialGrowth (twoPowSet evenBitSet) (dyadicSubsetSumSet oddBitSet) := by
  have heven_inf : evenBitSet.Infinite := by
    refine (Set.infinite_range_of_injective
      (fun k₁ k₂ (h : 2 ^ (2 * k₁) = 2 ^ (2 * k₂)) ↦ by
        have := Nat.pow_right_injective (by decide : 2 ≤ 2) h; omega)).mono ?_
    rintro _ ⟨k, rfl⟩ r hr
    have h := Nat.radixDigit_mul_pow (g := 2) (r := 2 * k) (c := 1)
      (by decide) (by decide) r
    rw [one_mul] at h
    rw [h, ite_eq_right (by omega)]
  have hodd_inf : oddBitSet.Infinite := by
    refine (Set.infinite_range_of_injective
      (fun k₁ k₂ (h : 2 ^ (2 * k₁ + 1) = 2 ^ (2 * k₂ + 1)) ↦ by
        have := Nat.pow_right_injective (by decide : 2 ≤ 2) h; omega)).mono ?_
    rintro _ ⟨k, rfl⟩ r hr
    have h := Nat.radixDigit_mul_pow (g := 2) (r := 2 * k + 1) (c := 1)
      (by decide) (by decide) r
    rw [one_mul] at h
    rw [h, ite_eq_right (by omega)]
  have hcomp : IsCompleteAdditiveComplement evenBitSet oddBitSet := by
    rw [isCompleteAdditiveComplement_iff]
    intro n
    let Fe : Finset ℕ := (binarySupport n).filter fun r ↦ r % 2 = 0
    let Fo : Finset ℕ := (binarySupport n).filter fun r ↦ r % 2 = 1
    refine ⟨∑ r ∈ Fe, 2 ^ r, ?_, ∑ r ∈ Fo, 2 ^ r, ?_, ?_⟩
    · intro r hr
      have h := Nat.radixDigit_sum_finset (by decide : 2 ≤ 2) Fe (a := fun _ ↦ 1)
        (fun _ _ ↦ by decide) r
      simp only [one_mul] at h
      have hnot : r ∉ Fe := fun hmem ↦ by have := (Finset.mem_filter.mp hmem).2; omega
      rw [h, ite_eq_right hnot]
    · intro r hr
      have h := Nat.radixDigit_sum_finset (by decide : 2 ≤ 2) Fo (a := fun _ ↦ 1)
        (fun _ _ ↦ by decide) r
      simp only [one_mul] at h
      have hnot : r ∉ Fo := fun hmem ↦ by have := (Finset.mem_filter.mp hmem).2; omega
      rw [h, ite_eq_right hnot]
    · have hpart : Fe ∪ Fo = binarySupport n := by
        ext r
        simp only [Fe, Fo, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h ↦ h.elim And.left And.left,
          fun hr ↦ (Nat.mod_two_eq_zero_or_one r).elim (fun h0 ↦ Or.inl ⟨hr, h0⟩)
            fun h1 ↦ Or.inr ⟨hr, h1⟩⟩
      have hdisj : Disjoint Fe Fo := by
        rw [Finset.disjoint_left]
        intro r h1 h2
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
      rw [← Finset.sum_union hdisj, hpart, sum_two_pow_binarySupport]
  have hbound : (fun x : ℝ ↦ (evenBitSet.realCount x : ℝ) * (oddBitSet.realCount x : ℝ))
      =O[Filter.atTop] fun x : ℝ ↦ x := by
    refine Asymptotics.IsBigO.of_bound 2 ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx1
    have hx0 : 0 ≤ x := zero_le_one.trans hx1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hx0,
      Set.realCount_eq_natCount_floor evenBitSet hx0,
      Set.realCount_eq_natCount_floor oddBitSet hx0]
    let X : ℕ := ⌊x⌋₊
    have hX1 : 1 ≤ X := Nat.le_floor (by exact_mod_cast hx1)
    let m : ℕ := Nat.log 2 X + 1
    have hX_lt : X < 2 ^ m := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
    have hpow_le : 2 ^ Nat.log 2 X ≤ X := Nat.pow_log_le_self 2 (by omega)
    let We : Set ℕ := {r : ℕ | r % 2 = 0}
    let Wo : Set ℕ := {r : ℕ | r % 2 = 1}
    have hcnt_e : evenBitSet.natCount X ≤ 2 ^ (We ∩ Set.Iio m).ncard := by
      rw [Set.natCount_def, ← Nat.ncard_lt_pow_radixDigit_eq_zero_off (by decide : 2 ≤ 2) We]
      refine Set.ncard_le_ncard (fun b ⟨hb, hbX⟩ ↦ ⟨lt_of_le_of_lt hbX hX_lt, fun r _ hrW ↦ ?_⟩) ?_
      · exact hb r (by simp [We] at hrW; omega)
      · exact (Set.finite_Iio (2 ^ m)).subset fun _ h ↦ h.1
    have hcnt_o : oddBitSet.natCount X ≤ 2 ^ (Wo ∩ Set.Iio m).ncard := by
      rw [Set.natCount_def, ← Nat.ncard_lt_pow_radixDigit_eq_zero_off (by decide : 2 ≤ 2) Wo]
      refine Set.ncard_le_ncard (fun s ⟨hs, hsX⟩ ↦ ⟨lt_of_le_of_lt hsX hX_lt, fun r _ hrW ↦ ?_⟩) ?_
      · exact hs r (by simp [Wo] at hrW; omega)
      · exact (Set.finite_Iio (2 ^ m)).subset fun _ h ↦ h.1
    have hcard_sum : (We ∩ Set.Iio m).ncard + (Wo ∩ Set.Iio m).ncard = m := by
      have hunion : (We ∩ Set.Iio m) ∪ (Wo ∩ Set.Iio m) = Set.Iio m := by
        ext r
        simp only [We, Wo, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio]
        exact ⟨fun h ↦ h.elim And.right And.right,
          fun hr ↦ (Nat.mod_two_eq_zero_or_one r).elim (fun h0 ↦ Or.inl ⟨h0, hr⟩)
            fun h1 ↦ Or.inr ⟨h1, hr⟩⟩
      have hdisj : Disjoint (We ∩ Set.Iio m) (Wo ∩ Set.Iio m) := by
        rw [Set.disjoint_left]
        rintro r ⟨h0, _⟩ ⟨h1, _⟩
        simp only [We, Wo, Set.mem_ofPred_eq] at h0 h1
        omega
      rw [← Set.ncard_union_eq hdisj ((Set.finite_Iio m).subset Set.inter_subset_right)
        ((Set.finite_Iio m).subset Set.inter_subset_right), hunion]
      have hcoe : ((Finset.range m : Finset ℕ) : Set ℕ) = Set.Iio m := Finset.coe_range m
      rw [← hcoe, Set.ncard_coe_finset, Finset.card_range]
    have hprod_nat : evenBitSet.natCount X * oddBitSet.natCount X ≤ 2 * X := by
      calc
        evenBitSet.natCount X * oddBitSet.natCount X
            ≤ 2 ^ (We ∩ Set.Iio m).ncard * 2 ^ (Wo ∩ Set.Iio m).ncard :=
              Nat.mul_le_mul hcnt_e hcnt_o
        _ = 2 ^ m := by rw [← pow_add, hcard_sum]
        _ = 2 * 2 ^ Nat.log 2 X := by dsimp [m]; ring
        _ ≤ 2 * X := Nat.mul_le_mul_left 2 hpow_le
    have hprod_real : (evenBitSet.natCount X : ℝ) * (oddBitSet.natCount X : ℝ) ≤ 2 * (X : ℝ) := by
      exact_mod_cast hprod_nat
    exact hprod_real.trans (mul_le_mul_of_nonneg_left (Nat.floor_le hx0) (by norm_num))
  have hmain :=
    restrictedPartitionCount_pos_and_hasPolynomialGrowth_of_completeAdditiveComplement
      hcomp hbound
  exact ⟨heven_inf, hodd_inf, hcomp, hbound, twoPowSet_infinite_iff.mpr heven_inf,
    dyadicSubsetSumSet_infinite_iff.mpr hodd_inf, hmain.1, hmain.2⟩

end Papers.arxiv_2606_18027
