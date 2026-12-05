module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zixiang Xu,
"A solution to a strengthened conjecture of Bukh, van Hintum and Keevash on additive bases",
arXiv:2605.10771 (v1), https://arxiv.org/abs/2605.10771. Original paper copyright (c) 2026
Zixiang Xu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See Papers/arxiv_2605_10771/README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Extremal Constructions and Sharpness for Sumset Covering of Additive Bases

Given a basis $S = \{s_1, \dots, s_n\}$ of an $n$-dimensional module over a characteristic-zero
ring (in particular $\mathbb{R}^n$ or $\mathbb{Q}^n$) and an integer $t$ with $0 \le t < n$,
this module constructs the explicit extremal sets
$$A = \{s_1, \dots, s_{n-t}\}, \qquad
  B = \{s_1, \dots, s_n\} \cup \{s_i + s_j - s_1 : n - t < i \le j \le n\}$$
(indexed in $0$-based `Fin n`) and proves that $S + S \subseteq A + B$, $|A| = n - t$, and
$|B| = n + \binom{t+1}{2}$. Specializing to arbitrary bases of $\mathbb{R}^n$ and to the standard
basis of $\mathbb{Q}^n$ establishes the sharpness of the lower bounds for every $n$ and every
$0 \le t \le n - 1$.

## Main declarations

- **Explicit extremal sets for an indexed basis**:
  - `Module.Basis.extremalLeftSet`, `Module.Basis.extremalLeftSet_def`,
    `Module.Basis.mem_extremalLeftSet`, `Module.Basis.extremalLeftSet_zero`,
    `Module.Basis.extremalLeftSet_subset_range`, `Module.Basis.extremalLeftSet_finite`.
  - `Module.Basis.encard_extremalLeftSet`, `Module.Basis.ncard_extremalLeftSet`.
  - `Module.Basis.extremalRightSet`, `Module.Basis.extremalRightSet_def`,
    `Module.Basis.mem_extremalRightSet`, `Module.Basis.extremalRightSet_zero`,
    `Module.Basis.range_subset_extremalRightSet`,
    `Module.Basis.extremalLeftSet_subset_extremalRightSet`,
    `Module.Basis.extremalRightSet_finite`.
  - `Module.Basis.range_add_subset_extremal`, `Module.Basis.encard_extremalRightSet`,
    `Module.Basis.ncard_extremalRightSet`.
  - `Module.Basis.exists_range_add_subset_encard_eq`,
    `Module.Basis.exists_range_add_subset_card_eq`.
- **Sharpness for arbitrary bases of $\mathbb{R}^n$**:
  - `Set.exists_basis_add_subset_encard_eq`, `Finset.exists_basis_add_subset_card_eq`,
    `Set.exists_basis_add_subset_encard_add_encard_eq_two_mul`.
- **Sharpness for the standard basis of $\mathbb{Q}^n$**:
  - `Set.exists_rat_stdBasis_add_subset_encard_eq`,
    `Finset.exists_rat_stdBasis_add_subset_card_eq`,
    `Set.exists_rat_stdBasis_add_subset_encard_add_encard_eq_two_mul`.

## Source correspondence

Coverage of `main.tex` (`arXiv:2605.10771v1`, Section 1,
`lines 136–142` and `178–206`):
- Extremal construction $A = \{s_1, \dots, s_{n-t}\}$ and
  $B = \{s_1, \dots, s_n\} \cup \{s_i + s_j - s_1 : n - t < i \le j \le n\}$ (`lines 178–194`):
  `Module.Basis.extremalLeftSet`, `Module.Basis.extremalRightSet`,
  `Module.Basis.range_add_subset_extremal`, `Module.Basis.encard_extremalLeftSet`,
  `Module.Basis.encard_extremalRightSet`.
- Sharpness of Theorem 1.1 (`\label{thm:main}`, `lines 136–140` and `163–194`):
  `Set.exists_basis_add_subset_encard_eq`, `Finset.exists_basis_add_subset_card_eq`,
  `Set.exists_basis_add_subset_encard_add_encard_eq_two_mul`.
- Sharpness of Corollary 1.2 (`\label{cor:BHK}`, `lines 195–206`):
  `Set.exists_rat_stdBasis_add_subset_encard_eq`,
  `Finset.exists_rat_stdBasis_add_subset_card_eq`,
  `Set.exists_rat_stdBasis_add_subset_encard_add_encard_eq_two_mul`.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2605_10771

private lemma encard_fin_lt {n m : ℕ} (hm : m ≤ n) :
    {i : Fin n | i.val < m}.encard = ↑m := by
  let f : Fin m → Fin n := Fin.castLE hm
  have hf_inj : Function.Injective f := Fin.castLE_injective hm
  have himg : f '' Set.univ = {i : Fin n | i.val < m} := by
    ext i
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq, f]
    refine ⟨?_, fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩⟩
    rintro ⟨a, rfl⟩
    exact a.isLt
  rw [← himg, hf_inj.encard_image, Set.encard_univ, ENat.card_eq_coe_natCard, Nat.card_fin]

private lemma encard_upper_pairs (t : ℕ) :
    {p : Fin t × Fin t | p.1 ≤ p.2}.encard = ↑((t + 1).choose 2) := by
  let S : Set (Fin t × Fin t) := {p | p.1 ≤ p.2}
  let P : Finset (Finset (Fin (t + 1))) := Finset.powersetCard 2 Finset.univ
  let φ : Fin t × Fin t → Finset (Fin (t + 1)) := fun p ↦
    {⟨p.1.val, by omega⟩, ⟨p.2.val + 1, by omega⟩}
  have hφ_inj : Set.InjOn φ S := by
    rintro ⟨a₁, c₁⟩ ha₁ ⟨a₂, c₂⟩ ha₂ hEq
    change a₁ ≤ c₁ at ha₁
    change a₂ ≤ c₂ at ha₂
    let u₁ : Fin (t + 1) := ⟨a₁.val, by omega⟩
    let v₁ : Fin (t + 1) := ⟨c₁.val + 1, by omega⟩
    let u₂ : Fin (t + 1) := ⟨a₂.val, by omega⟩
    let v₂ : Fin (t + 1) := ⟨c₂.val + 1, by omega⟩
    have hset : ({u₁, v₁} : Finset (Fin (t + 1))) = {u₂, v₂} := hEq
    have hu₁_mem : u₁ ∈ ({u₂, v₂} : Finset (Fin (t + 1))) := by
      rw [← hset]
      exact Finset.mem_insert_self u₁ {v₁}
    have hv₁_mem : v₁ ∈ ({u₂, v₂} : Finset (Fin (t + 1))) := by
      rw [← hset]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
    have hu₂_mem : u₂ ∈ ({u₁, v₁} : Finset (Fin (t + 1))) := by
      rw [hset]
      exact Finset.mem_insert_self u₂ {v₂}
    have hv₂_mem : v₂ ∈ ({u₁, v₁} : Finset (Fin (t + 1))) := by
      rw [hset]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂)
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, u₁, v₁, u₂, v₂]
      at hu₁_mem hv₁_mem hu₂_mem hv₂_mem
    have ha12 : a₁.val ≤ c₁.val := ha₁
    have ha22 : a₂.val ≤ c₂.val := ha₂
    ext <;> simp only <;> omega
  have hφ_img : φ '' S = (P : Set (Finset (Fin (t + 1)))) := by
    ext s
    simp only [Set.mem_image, Finset.mem_coe, P, Finset.mem_powersetCard, Finset.subset_univ,
      true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨a, c⟩, hac, rfl⟩
      change a ≤ c at hac
      have hne : (⟨a.val, by omega⟩ : Fin (t + 1)) ≠ ⟨c.val + 1, by omega⟩ := by
        intro h
        have hv := congr_arg Fin.val h
        dsimp only at hv
        omega
      exact Finset.card_pair hne
    · intro hs
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · refine ⟨(⟨x.val, by omega⟩, ⟨y.val - 1, by omega⟩), ?_, ?_⟩
        · change (⟨x.val, _⟩ : Fin t) ≤ ⟨y.val - 1, _⟩
          simp only [Fin.le_def]
          omega
        · dsimp only [φ]
          congr 2
          ext
          simp only
          omega
      · refine ⟨(⟨y.val, by omega⟩, ⟨x.val - 1, by omega⟩), ?_, ?_⟩
        · change (⟨y.val, _⟩ : Fin t) ≤ ⟨x.val - 1, _⟩
          simp only [Fin.le_def]
          omega
        · rw [Finset.pair_comm]
          dsimp only [φ]
          congr 2
          ext
          simp only
          omega
  calc
    S.encard = (φ '' S).encard := (hφ_inj.encard_image).symm
    _ = (P : Set (Finset (Fin (t + 1)))).encard := by rw [hφ_img]
    _ = ↑P.card := Set.encard_coe_eq_coe_finsetCard P
    _ = ↑((t + 1).choose 2) := by
      simp [P, Finset.card_powersetCard]

private lemma encard_tail_pairs {n t : ℕ} (ht : t ≤ n) :
    {p : Fin n × Fin n | n - t ≤ p.1.val ∧ p.1 ≤ p.2}.encard = ↑((t + 1).choose 2) := by
  let ψ : Fin t × Fin t → Fin n × Fin n := fun q ↦
    (⟨n - t + q.1.val, by omega⟩, ⟨n - t + q.2.val, by omega⟩)
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨a₁, c₁⟩ ⟨a₂, c₂⟩ h
    dsimp only [ψ] at h
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    ext <;> simp only <;> omega
  have hψ_img : ψ '' {q : Fin t × Fin t | q.1 ≤ q.2} =
      {p : Fin n × Fin n | n - t ≤ p.1.val ∧ p.1 ≤ p.2} := by
    ext ⟨i, j⟩
    simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists, Prod.mk.injEq, ψ]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, c, hac, rfl, rfl⟩
      have hle : a.val ≤ c.val := hac
      refine ⟨?_, ?_⟩
      · dsimp only
        omega
      · simp only [Fin.le_def]
        omega
    · rintro ⟨hi, hij⟩
      have hij' : i.val ≤ j.val := hij
      refine ⟨⟨i.val - (n - t), by omega⟩, ⟨j.val - (n - t), by omega⟩, ?_, ?_, ?_⟩
      · simp only [Fin.le_def]
        omega
      · ext
        simp only
        omega
      · ext
        simp only
        omega
  rw [← hψ_img, hψ_inj.encard_image, encard_upper_pairs]

namespace Module.Basis

section Semiring

variable {n : ℕ} {K M : Type*} [Semiring K] [AddCommMonoid M] [Module K M]

/-- The extremal left subset $\{b_0, \dots, b_{n - t - 1}\}$ associated to an $n$-element basis
`b : Module.Basis (Fin n) K M` and parameter `t : ℕ`, consisting of the first `n - t` basis
vectors. -/
noncomputable def extremalLeftSet (b : Module.Basis (Fin n) K M) (t : ℕ) : Set M :=
  {x | ∃ i : Fin n, i.val < n - t ∧ x = b i}

/-- Explicit set-builder unfolding of `Module.Basis.extremalLeftSet`. -/
theorem extremalLeftSet_def (b : Module.Basis (Fin n) K M) (t : ℕ) :
    extremalLeftSet b t = {x | ∃ i : Fin n, i.val < n - t ∧ x = b i} :=
  rfl

@[simp, grind =]
theorem mem_extremalLeftSet {b : Module.Basis (Fin n) K M} {t : ℕ} {x : M} :
    x ∈ extremalLeftSet b t ↔ ∃ i : Fin n, i.val < n - t ∧ x = b i :=
  Iff.rfl

/-- At `t = 0`, `Module.Basis.extremalLeftSet` coincides with the full basis range `Set.range b`. -/
@[simp]
theorem extremalLeftSet_zero (b : Module.Basis (Fin n) K M) :
    extremalLeftSet b 0 = Set.range b := by
  ext x
  simp only [mem_extremalLeftSet, Nat.sub_zero, Set.mem_range]
  refine ⟨fun ⟨i, _, hx⟩ ↦ ⟨i, hx.symm⟩, fun ⟨i, hx⟩ ↦ ⟨i, i.isLt, hx.symm⟩⟩

/-- Every element of `b.extremalLeftSet t` is a basis vector in `Set.range b`. -/
theorem extremalLeftSet_subset_range (b : Module.Basis (Fin n) K M) (t : ℕ) :
    extremalLeftSet b t ⊆ Set.range b := by
  rintro _ ⟨i, _, rfl⟩
  exact ⟨i, rfl⟩

private lemma extremalLeftSet_eq_image (b : Module.Basis (Fin n) K M) (t : ℕ) :
    extremalLeftSet b t = b '' {i : Fin n | i.val < n - t} := by
  ext x
  simp [eq_comm]

/-- For every `t : ℕ`, the extremal left set `b.extremalLeftSet t` is finite. -/
theorem extremalLeftSet_finite (b : Module.Basis (Fin n) K M) (t : ℕ) :
    (extremalLeftSet b t).Finite := by
  rw [extremalLeftSet_eq_image]
  exact (Set.toFinite _).image b

end Semiring

section NontrivialSemiring

variable {n : ℕ} {K M : Type*} [Semiring K] [Nontrivial K] [AddCommMonoid M] [Module K M]

/-- Over a nontrivial semiring, the extremal left set `b.extremalLeftSet t` has extended
cardinality `n - t`. -/
theorem encard_extremalLeftSet (b : Module.Basis (Fin n) K M) (t : ℕ) :
    (extremalLeftSet b t).encard = ↑(n - t) := by
  rw [extremalLeftSet_eq_image, b.injective.encard_image, encard_fin_lt (Nat.sub_le n t)]

/-- Over a nontrivial semiring, the extremal left set `b.extremalLeftSet t` has `ℕ`-cardinality
`n - t`. -/
theorem ncard_extremalLeftSet (b : Module.Basis (Fin n) K M) (t : ℕ) :
    (extremalLeftSet b t).ncard = n - t := by
  have h := encard_extremalLeftSet b t
  rw [← (extremalLeftSet_finite b t).cast_ncard_eq] at h
  exact Nat.cast_injective h

end NontrivialSemiring

section Ring

variable {n : ℕ} {K M : Type*} [Ring K] [AddCommGroup M] [Module K M]

/-- The extremal right subset
$\{b_0, \dots, b_{n-1}\} \cup \{b_i + b_j - b_0 : n - t \le i \le j < n\}$ associated to an
$n$-element basis `b : Module.Basis (Fin n) K M` and parameter `t : ℕ`. -/
noncomputable def extremalRightSet (b : Module.Basis (Fin n) K M) (t : ℕ) : Set M :=
  Set.range b ∪
    {x | ∃ (h0 : 0 < n) (i j : Fin n), n - t ≤ i.val ∧ i ≤ j ∧ x = b i + b j - b ⟨0, h0⟩}

/-- Explicit set-builder unfolding of `Module.Basis.extremalRightSet`. -/
theorem extremalRightSet_def (b : Module.Basis (Fin n) K M) (t : ℕ) :
    extremalRightSet b t = Set.range b ∪
      {x | ∃ (h0 : 0 < n) (i j : Fin n), n - t ≤ i.val ∧ i ≤ j ∧ x = b i + b j - b ⟨0, h0⟩} :=
  rfl

@[simp, grind =]
theorem mem_extremalRightSet {b : Module.Basis (Fin n) K M} {t : ℕ} {x : M} :
    x ∈ extremalRightSet b t ↔
      x ∈ Set.range b ∨
        ∃ (h0 : 0 < n) (i j : Fin n), n - t ≤ i.val ∧ i ≤ j ∧ x = b i + b j - b ⟨0, h0⟩ :=
  Iff.rfl

/-- At `t = 0`, the shifted-sum component is empty and `b.extremalRightSet 0 = Set.range b`. -/
@[simp]
theorem extremalRightSet_zero (b : Module.Basis (Fin n) K M) :
    extremalRightSet b 0 = Set.range b := by
  ext x
  simp only [mem_extremalRightSet, Nat.sub_zero, or_iff_left_iff_imp]
  rintro ⟨_, i, _, hi, _, _⟩
  exact absurd (lt_of_le_of_lt hi i.isLt) (lt_irrefl n)

/-- The basis range `Set.range b` is contained in `b.extremalRightSet t`. -/
theorem range_subset_extremalRightSet (b : Module.Basis (Fin n) K M) (t : ℕ) :
    Set.range b ⊆ extremalRightSet b t :=
  Set.subset_union_left

/-- The extremal left set `b.extremalLeftSet t` is contained in `b.extremalRightSet t`. -/
theorem extremalLeftSet_subset_extremalRightSet (b : Module.Basis (Fin n) K M) (t : ℕ) :
    extremalLeftSet b t ⊆ extremalRightSet b t :=
  (extremalLeftSet_subset_range b t).trans (range_subset_extremalRightSet b t)

/-- For every `t : ℕ`, the extremal right set `b.extremalRightSet t` is finite. -/
theorem extremalRightSet_finite (b : Module.Basis (Fin n) K M) (t : ℕ) :
    (extremalRightSet b t).Finite := by
  refine (Set.finite_range b).union ?_
  by_cases h0 : 0 < n
  · refine ((Set.toFinite (Set.univ : Set (Fin n × Fin n))).image
      (fun p ↦ b p.1 + b p.2 - b ⟨0, h0⟩)).subset ?_
    rintro _ ⟨h0', i, j, _, _, rfl⟩
    exact ⟨(i, j), Set.mem_univ _, rfl⟩
  · convert Set.finite_empty
    simp [h0]

/-- Whenever `t < n`, every pairwise sum of basis vectors in `Set.range b + Set.range b` belongs to
`b.extremalLeftSet t + b.extremalRightSet t`. -/
theorem range_add_subset_extremal (b : Module.Basis (Fin n) K M) {t : ℕ} (ht : t < n) :
    Set.range b + Set.range b ⊆ extremalLeftSet b t + extremalRightSet b t := by
  have hord : ∀ {i j : Fin n}, i ≤ j →
      b i + b j ∈ extremalLeftSet b t + extremalRightSet b t := by
    intro i j hij
    by_cases hi : i.val < n - t
    · exact ⟨b i, ⟨i, hi, rfl⟩, b j, Or.inl ⟨j, rfl⟩, rfl⟩
    · have h0 : 0 < n := by omega
      let i₀ : Fin n := ⟨0, h0⟩
      have hi₀ : i₀.val < n - t := by
        dsimp only [i₀]
        omega
      refine ⟨b i₀, ⟨i₀, hi₀, rfl⟩, b i + b j - b i₀,
        Or.inr ⟨h0, i, j, by omega, hij, rfl⟩, ?_⟩
      exact add_sub_cancel (b i₀) (b i + b j)
  rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
  rcases le_total i j with hij | hji
  · exact hord hij
  · dsimp only
    rw [add_comm (b i) (b j)]
    exact hord hji

end Ring

section CharZeroRing

variable {n : ℕ} {K M : Type*} [Ring K] [CharZero K] [AddCommGroup M] [Module K M]

private lemma repr_add_basis_ne_zero_iff (b : Module.Basis (Fin n) K M) (i j k : Fin n) :
    b.repr (b i + b j) k ≠ 0 ↔ k = i ∨ k = j := by
  classical
  rw [map_add, b.repr_self, b.repr_self, Finsupp.add_apply, Finsupp.single_apply,
    Finsupp.single_apply]
  by_cases hik : i = k <;> by_cases hjk : j = k
  · subst hik
    simp only [↓reduceIte, hjk, true_or, iff_true]
    exact_mod_cast (by decide : (2 : ℕ) ≠ 0)
  · simp [hik, hjk, eq_comm]
  · simp [hik, hjk, eq_comm]
  · simp [hik, hjk, eq_comm]

private lemma pair_sum_injective (b : Module.Basis (Fin n) K M)
    {i j i' j' : Fin n} (hij : i ≤ j) (hi'j' : i' ≤ j')
    (hsum : b i + b j = b i' + b j') : i = i' ∧ j = j' := by
  have hsupp : ∀ k : Fin n, k = i ∨ k = j ↔ k = i' ∨ k = j' := fun k ↦ by
    rw [← repr_add_basis_ne_zero_iff b i j k, ← repr_add_basis_ne_zero_iff b i' j' k, hsum]
  have h1 : i = i' ∨ i = j' := (hsupp i).mp (Or.inl rfl)
  have h2 : j = i' ∨ j = j' := (hsupp j).mp (Or.inr rfl)
  have h3 : i' = i ∨ i' = j := (hsupp i').mpr (Or.inl rfl)
  have h4 : j' = i ∨ j' = j := (hsupp j').mpr (Or.inr rfl)
  simp only [Fin.ext_iff] at h1 h2 h3 h4 ⊢
  have hij_val : i.val ≤ j.val := hij
  have hi'j'_val : i'.val ≤ j'.val := hi'j'
  omega

/-- Over a characteristic-zero ring, whenever `t < n`, the extremal right set
`b.extremalRightSet t` has extended cardinality `n + (t + 1).choose 2`. -/
theorem encard_extremalRightSet (b : Module.Basis (Fin n) K M) {t : ℕ} (ht : t < n) :
    (extremalRightSet b t).encard = ↑(n + (t + 1).choose 2) := by
  have h0 : 0 < n := by omega
  let i₀ : Fin n := ⟨0, h0⟩
  let T : Set (Fin n × Fin n) := {p | n - t ≤ p.1.val ∧ p.1 ≤ p.2}
  let g : Fin n × Fin n → M := fun p ↦ b p.1 + b p.2 - b i₀
  have hB₂_eq : {x : M | ∃ (h0' : 0 < n) (i j : Fin n),
      n - t ≤ i.val ∧ i ≤ j ∧ x = b i + b j - b ⟨0, h0'⟩} = g '' T := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, T, g, i₀]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, i, j, hi, hij, rfl⟩
      exact ⟨i, j, ⟨hi, hij⟩, rfl⟩
    · rintro ⟨i, j, ⟨hi, hij⟩, rfl⟩
      exact ⟨h0, i, j, hi, hij, rfl⟩
  have hdisj : Disjoint (Set.range b) (g '' T) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ ⟨⟨i, j⟩, ⟨hi, hij⟩, hgk⟩
    dsimp only [T] at hi
    dsimp only [g] at hgk
    have hsum : b i₀ + b k = b i + b j := by
      rw [add_comm]
      exact eq_sub_iff_add_eq.mp hgk.symm
    have hi₀k : i₀ ≤ k := Nat.zero_le k.val
    have hi_eq := (pair_sum_injective b hi₀k hij hsum).1
    have hi_zero : 0 = i.val := by simpa [i₀] using congr_arg Fin.val hi_eq
    omega
  have hg_inj : Set.InjOn g T := by
    rintro ⟨i, j⟩ ⟨_, hij⟩ ⟨i', j'⟩ ⟨_, hi'j'⟩ hEq
    dsimp only [g] at hEq
    have hsum : b i + b j = b i' + b j' := sub_left_inj.mp hEq
    obtain ⟨rfl, rfl⟩ := pair_sum_injective b hij hi'j' hsum
    rfl
  have hrange_encard : (Set.range b).encard = ↑n := by
    rw [← Set.image_univ, b.injective.encard_image, Set.encard_univ, ENat.card_eq_coe_natCard,
      Nat.card_fin]
  rw [extremalRightSet_def, hB₂_eq, Set.encard_union_eq hdisj, hrange_encard, hg_inj.encard_image,
    encard_tail_pairs (Nat.le_of_lt ht), ← Nat.cast_add]

/-- Over a characteristic-zero ring, whenever `t < n`, the extremal right set
`b.extremalRightSet t` has `ℕ`-cardinality `n + (t + 1).choose 2`. -/
theorem ncard_extremalRightSet (b : Module.Basis (Fin n) K M) {t : ℕ} (ht : t < n) :
    (extremalRightSet b t).ncard = n + (t + 1).choose 2 := by
  have h := encard_extremalRightSet b ht
  rw [← (extremalRightSet_finite b t).cast_ncard_eq] at h
  exact Nat.cast_injective h

/-- For every `n`-element basis `b : Module.Basis (Fin n) K M` over a characteristic-zero ring and
every `t < n`, there exist subsets `A, B : Set M` with `Set.range b + Set.range b ⊆ A + B`,
`A.encard = n - t`, and `B.encard = n + (t + 1).choose 2`. -/
theorem exists_range_add_subset_encard_eq (b : Module.Basis (Fin n) K M) {t : ℕ} (ht : t < n) :
    ∃ A B : Set M,
      Set.range b + Set.range b ⊆ A + B ∧
      A.encard = ↑(n - t) ∧
      B.encard = ↑(n + (t + 1).choose 2) :=
  ⟨extremalLeftSet b t, extremalRightSet b t, range_add_subset_extremal b ht,
    encard_extremalLeftSet b t, encard_extremalRightSet b ht⟩

/-- Finite-set version of `Module.Basis.exists_range_add_subset_encard_eq`: for every `n`-element
basis `b : Module.Basis (Fin n) K M` over a characteristic-zero ring and every `t < n`, there
exist `A, B : Finset M` with `Set.range b + Set.range b ⊆ (A : Set M) + (B : Set M)`,
`A.card = n - t`, and `B.card = n + (t + 1).choose 2`. -/
theorem exists_range_add_subset_card_eq (b : Module.Basis (Fin n) K M) {t : ℕ} (ht : t < n) :
    ∃ A B : Finset M,
      Set.range b + Set.range b ⊆ (A : Set M) + (B : Set M) ∧
      A.card = n - t ∧
      B.card = n + (t + 1).choose 2 := by
  let hA := extremalLeftSet_finite b t
  let hB := extremalRightSet_finite b t
  refine ⟨hA.toFinset, hB.toFinset, ?_, ?_, ?_⟩
  · simpa [Set.Finite.coe_toFinset] using range_add_subset_extremal b ht
  · rw [← Set.ncard_coe_finset, hA.coe_toFinset]
    exact ncard_extremalLeftSet b t
  · rw [← Set.ncard_coe_finset, hB.coe_toFinset]
    exact ncard_extremalRightSet b ht

end CharZeroRing

end Module.Basis

private noncomputable def basisOfLinearIndependentSpanTop {n : ℕ} {K : Type*} [DivisionRing K]
    {S : Set (Fin n → K)} (hS_indep : LinearIndependent K ((↑) : S → Fin n → K))
    (hS_span : Submodule.span K S = ⊤) : Module.Basis (Fin n) K (Fin n → K) := by
  let b₀ : Module.Basis S K (Fin n → K) :=
    Module.Basis.mk hS_indep (by rw [Subtype.range_coe, hS_span])
  exact b₀.reindex (b₀.indexEquiv (Pi.basisFun K (Fin n)))

private lemma range_basisOfLinearIndependentSpanTop {n : ℕ} {K : Type*} [DivisionRing K]
    {S : Set (Fin n → K)} (hS_indep : LinearIndependent K ((↑) : S → Fin n → K))
    (hS_span : Submodule.span K S = ⊤) :
    Set.range (basisOfLinearIndependentSpanTop hS_indep hS_span) = S := by
  dsimp only [basisOfLinearIndependentSpanTop]
  rw [Module.Basis.range_reindex, Module.Basis.coe_mk, Subtype.range_coe]

namespace Set

/-- For every subset `S ⊆ Fin n → ℝ` forming a basis of `Fin n → ℝ` and every `t < n`, there exist
subsets `A, B ⊆ Fin n → ℝ` such that `S + S ⊆ A + B`, `A.encard = n - t`, and
`B.encard = n + (t + 1).choose 2`. -/
theorem exists_basis_add_subset_encard_eq {n t : ℕ}
    {S : Set (Fin n → ℝ)}
    (hS_indep : LinearIndependent ℝ ((↑) : S → Fin n → ℝ))
    (hS_span : Submodule.span ℝ S = ⊤) (ht : t < n) :
    ∃ A B : Set (Fin n → ℝ),
      S + S ⊆ A + B ∧
      A.encard = ↑(n - t) ∧
      B.encard = ↑(n + (t + 1).choose 2) := by
  let b := basisOfLinearIndependentSpanTop hS_indep hS_span
  rw [← range_basisOfLinearIndependentSpanTop hS_indep hS_span]
  exact Module.Basis.exists_range_add_subset_encard_eq b ht

/-- For every subset `S ⊆ Fin n → ℝ` forming a basis of `Fin n → ℝ`, there exist subsets
`A, B ⊆ Fin n → ℝ` such that `S + S ⊆ A + B` and `A.encard + B.encard = 2 * n`. -/
theorem exists_basis_add_subset_encard_add_encard_eq_two_mul {n : ℕ}
    {S : Set (Fin n → ℝ)}
    (hS_indep : LinearIndependent ℝ ((↑) : S → Fin n → ℝ))
    (hS_span : Submodule.span ℝ S = ⊤) :
    ∃ A B : Set (Fin n → ℝ),
      S + S ⊆ A + B ∧
      A.encard + B.encard = 2 * (n : ℕ∞) := by
  let b := basisOfLinearIndependentSpanTop hS_indep hS_span
  have hrange : Set.range b = S := range_basisOfLinearIndependentSpanTop hS_indep hS_span
  refine ⟨S, S, subset_rfl, ?_⟩
  have hS_encard : S.encard = ↑n := by
    rw [← hrange, ← Set.image_univ, b.injective.encard_image, Set.encard_univ,
      ENat.card_eq_coe_natCard, Nat.card_fin]
  rw [hS_encard, two_mul]

/-- For every `n` and `t < n`, there exist subsets `A, B ⊆ Fin n → ℚ` whose sumset `A + B` covers
all pairwise sums `Pi.single i 1 + Pi.single j 1` (`i ≤ j`) of the standard basis of `Fin n → ℚ`,
with `A.encard = n - t` and `B.encard = n + (t + 1).choose 2`. -/
theorem exists_rat_stdBasis_add_subset_encard_eq {n t : ℕ} (ht : t < n) :
    ∃ A B : Set (Fin n → ℚ),
      {v : Fin n → ℚ | ∃ i j : Fin n, i ≤ j ∧ v = Pi.single i 1 + Pi.single j 1} ⊆
        A + B ∧
      A.encard = ↑(n - t) ∧
      B.encard = ↑(n + (t + 1).choose 2) := by
  let b : Module.Basis (Fin n) ℚ (Fin n → ℚ) := Pi.basisFun ℚ (Fin n)
  obtain ⟨A, B, hcov, hA, hB⟩ := Module.Basis.exists_range_add_subset_encard_eq b ht
  refine ⟨A, B, ?_, hA, hB⟩
  rintro _ ⟨i, j, _, rfl⟩
  apply hcov
  exact ⟨b i, ⟨i, rfl⟩, b j, ⟨j, rfl⟩, by simp [b, Pi.basisFun_apply]⟩

/-- For every `n : ℕ`, there exist subsets `A, B ⊆ Fin n → ℚ` whose sumset `A + B` covers all
pairwise sums `Pi.single i 1 + Pi.single j 1` (`i ≤ j`) of the standard basis of `Fin n → ℚ`,
with `A.encard + B.encard = 2 * n`. -/
theorem exists_rat_stdBasis_add_subset_encard_add_encard_eq_two_mul (n : ℕ) :
    ∃ A B : Set (Fin n → ℚ),
      {v : Fin n → ℚ | ∃ i j : Fin n, i ≤ j ∧ v = Pi.single i 1 + Pi.single j 1} ⊆
        A + B ∧
      A.encard + B.encard = 2 * (n : ℕ∞) := by
  let b : Module.Basis (Fin n) ℚ (Fin n → ℚ) := Pi.basisFun ℚ (Fin n)
  refine ⟨Set.range b, Set.range b, ?_, ?_⟩
  · rintro _ ⟨i, j, _, rfl⟩
    exact ⟨b i, ⟨i, rfl⟩, b j, ⟨j, rfl⟩, by simp [b, Pi.basisFun_apply]⟩
  · have hb : (Set.range b).encard = ↑n := by
      rw [← Set.image_univ, b.injective.encard_image, Set.encard_univ, ENat.card_eq_coe_natCard,
        Nat.card_fin]
    rw [hb, two_mul]

end Set

namespace Finset

/-- Finite-set version of `Set.exists_basis_add_subset_encard_eq`: for every subset
`S ⊆ Fin n → ℝ` forming a basis of `Fin n → ℝ` and every `t < n`, there exist finite subsets
`A, B : Finset (Fin n → ℝ)` such that `S + S ⊆ (A : Set (Fin n → ℝ)) + (B : Set (Fin n → ℝ))`,
`A.card = n - t`, and `B.card = n + (t + 1).choose 2`. -/
theorem exists_basis_add_subset_card_eq {n t : ℕ}
    {S : Set (Fin n → ℝ)}
    (hS_indep : LinearIndependent ℝ ((↑) : S → Fin n → ℝ))
    (hS_span : Submodule.span ℝ S = ⊤) (ht : t < n) :
    ∃ A B : Finset (Fin n → ℝ),
      S + S ⊆ (A : Set (Fin n → ℝ)) + (B : Set (Fin n → ℝ)) ∧
      A.card = n - t ∧
      B.card = n + (t + 1).choose 2 := by
  let b := basisOfLinearIndependentSpanTop hS_indep hS_span
  rw [← range_basisOfLinearIndependentSpanTop hS_indep hS_span]
  exact Module.Basis.exists_range_add_subset_card_eq b ht

/-- Finite-set version of `Set.exists_rat_stdBasis_add_subset_encard_eq`: for every `n` and
`t < n`, there exist finite subsets `A, B : Finset (Fin n → ℚ)` whose sumset covers all pairwise
sums `Pi.single i 1 + Pi.single j 1` (`i ≤ j`) of the standard basis of `Fin n → ℚ`, with
`A.card = n - t` and `B.card = n + (t + 1).choose 2`. -/
theorem exists_rat_stdBasis_add_subset_card_eq {n t : ℕ} (ht : t < n) :
    ∃ A B : Finset (Fin n → ℚ),
      {v : Fin n → ℚ | ∃ i j : Fin n, i ≤ j ∧ v = Pi.single i 1 + Pi.single j 1} ⊆
        (A : Set (Fin n → ℚ)) + (B : Set (Fin n → ℚ)) ∧
      A.card = n - t ∧
      B.card = n + (t + 1).choose 2 := by
  let b : Module.Basis (Fin n) ℚ (Fin n → ℚ) := Pi.basisFun ℚ (Fin n)
  obtain ⟨A, B, hcov, hA, hB⟩ := Module.Basis.exists_range_add_subset_card_eq b ht
  refine ⟨A, B, ?_, hA, hB⟩
  rintro _ ⟨i, j, _, rfl⟩
  apply hcov
  exact ⟨b i, ⟨i, rfl⟩, b j, ⟨j, rfl⟩, by simp [b, Pi.basisFun_apply]⟩

end Finset

end Papers.arxiv_2605_10771
