module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, Jaeho Lee, "N-ary groups of
   panmagic permutations from the Post coset theorem", arXiv:2606.23735,
   https://arxiv.org/abs/2606.23735, DOI: https://doi.org/10.1016/j.disc.2025.114467. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23735.CycleTypes
public import Papers.arxiv_2606_23735.ModularOrders
public import Papers.arxiv_2606_23735.StrictArities

import Mathlib.Tactic.Ring

/-!
# Longest Cycles and Monotypic Panmagic Cosets of $\overline{D}_n$

This module formalizes Section 8.2 (`\label{CompLongCyc}`, `\label{componecycle}`, and the
$4k + 1$ monotypic and strictly ternary $4$-cycle characterization) of Sergiy Koshkin and Jaeho
Lee, *$N$-ary groups of panmagic permutations from the Post coset theorem* (`arXiv:2606.23735`):

1. **Maximum cycle length and monotypic permutation sets**: `maxCycleLength`, `IsMonotypic`,
   equivalences with `Equiv.Perm.cycleType` and conjugacy, and evaluation of `maxCycleLength` on
   `linearPerm` and fixed-point / panmagic `affinePerm`.
2. **Longest cycles in panmagic multidihedral cosets (`\label{CompLongCyc}`)**: uniform longest
   cycle length $2(N - 1)$ for odd strict arity $N$, the $\{N - 1, 2(N - 1)\}$ split for even
   strict arity $N$, and prime-dimension cycle decomposition and monotypism.
3. **Monotypic cosets of $\overline{D}_n$ (`\label{componecycle}` and $4k + 1$ characterization)**:
   evenness of $\mathrm{ord}_p(a^2)$ across all prime factors $p \mid n$, arity-determined special
   cases (prime powers, even $N$, and $N - 1 = 2^k$), composite ambiguity at $N = 7$ ($n = 35$ vs
   $n = 13$), equivalence of monotypic panmagic cosets of $\overline{D}_n$ with all prime factors
   having the form $4k + 1$, and strictly ternary panmagic cosets having one fixed point and only
   $4$-cycles.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2606.23735»`:

- **Maximum cycle length and monotypism**: `maxCycleLength`, `maxCycleLength_eq_iff`,
  `maxCycleLength_linearPerm`, `maxCycleLength_affinePerm_of_fixedPoint`,
  `maxCycleLength_affinePerm_of_isPanmagicPerm`, `IsMonotypic`,
  `isMonotypic_iff_forall_cycleType_eq`, `isMonotypic_iff_forall_isConj`.
- **Longest cycles (`\label{CompLongCyc}`)**:
  `maxCycleLength_of_mem_multidihedral_coset_of_odd_arity`,
  `maxCycleLength_multidihedral_coset_of_strictArity`,
  `fullCycleType_affinePerm_prime_of_isPanmagicPerm`,
  `isMonotypic_dihedral_coset_prime_iff_odd_arity`.
- **Monotypic $\overline{D}_n$ cosets (`\label{componecycle}` and $4k + 1$ theorem)**:
  `isMonotypic_multidihedral_coset_iff_forall_primeFactors_even`,
  `isMonotypic_multidihedral_coset_prime_pow_iff_odd_arity`,
  `not_isMonotypic_multidihedral_coset_of_even_arity`,
  `isMonotypic_multidihedral_coset_of_orderOf_sq_eq_two_pow`,
  `not_isMonotypic_two_smul_multidihedral_35`, `isMonotypic_two_smul_multidihedral_13`,
  `fullCycleType_of_mem_strictlyNary_three_multidihedral_coset`,
  `isMonotypic_of_strictlyNary_three_multidihedral_coset`,
  `exists_panmagic_strictlyNary_three_multidihedral_four_cycles`,
  `exists_panmagic_isMonotypic_multidihedral_coset_iff`,
  `exists_affine_panmagic_isMonotypic_multidihedral_coset_iff`.

## Source correspondence

- `CompPanMag.tex` (`arXiv:2606.23735`), Section 8.2
  (lines 520–583):
  - Monotypic coset definition (line 521): `IsMonotypic`, `isMonotypic_iff_forall_cycleType_eq`,
    `isMonotypic_iff_forall_isConj`.
  - `\label{CompLongCyc}` and prime-dimension specialization (lines 537–544): `maxCycleLength`,
    `maxCycleLength_linearPerm`, `maxCycleLength_of_mem_multidihedral_coset_of_odd_arity`,
    `maxCycleLength_multidihedral_coset_of_strictArity`,
    `fullCycleType_affinePerm_prime_of_isPanmagicPerm`,
    `isMonotypic_dihedral_coset_prime_iff_odd_arity`.
  - `\label{componecycle}` and arity-determined / ambiguous regimes (lines 557–570):
    `isMonotypic_multidihedral_coset_iff_forall_primeFactors_even`,
    `isMonotypic_multidihedral_coset_prime_pow_iff_odd_arity`,
    `not_isMonotypic_multidihedral_coset_of_even_arity`,
    `isMonotypic_multidihedral_coset_of_orderOf_sq_eq_two_pow`,
    `not_isMonotypic_two_smul_multidihedral_35`, `isMonotypic_two_smul_multidihedral_13`.
  - $4k + 1$ monotypic and strictly ternary $4$-cycle theorem (lines 571–583):
    `fullCycleType_of_mem_strictlyNary_three_multidihedral_coset`,
    `isMonotypic_of_strictlyNary_three_multidihedral_coset`,
    `exists_panmagic_strictlyNary_three_multidihedral_four_cycles`,
    `exists_panmagic_isMonotypic_multidihedral_coset_iff`,
    `exists_affine_panmagic_isMonotypic_multidihedral_coset_iff`.
-/

public section

namespace Papers.arxiv_2606_23735

open Subgroup
open scoped Pointwise

/-! ### Maximum cycle length and monotypic sets of permutations -/

/-- The maximum cycle length in the full cycle decomposition of a permutation $\sigma$ on a finite
type $\alpha$ ($0$ when $\alpha$ is empty). -/
def maxCycleLength {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) : ℕ :=
  σ.fullCycleType.toFinset.sup id

lemma maxCycleLength_def {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    maxCycleLength σ = σ.fullCycleType.toFinset.sup id := by rfl

/-- Every cycle length occurring in `σ.fullCycleType` is at most `maxCycleLength σ`. -/
theorem le_maxCycleLength_of_mem {α : Type*} [Fintype α] [DecidableEq α] {σ : Equiv.Perm α}
    {l : ℕ} (hl : l ∈ σ.fullCycleType) : l ≤ maxCycleLength σ :=
  Finset.le_sup (f := id) (Multiset.mem_toFinset.mpr hl)

/-- On a nonempty finite type, `maxCycleLength σ` occurs as a cycle length in `σ.fullCycleType`. -/
theorem maxCycleLength_mem_fullCycleType {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (σ : Equiv.Perm α) : maxCycleLength σ ∈ σ.fullCycleType := by
  have hne : σ.fullCycleType ≠ 0 := by
    intro h0
    have hsum := Equiv.Perm.sum_fullCycleType σ
    rw [h0, Multiset.sum_zero] at hsum
    exact Fintype.card_ne_zero hsum.symm
  obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup _ (Multiset.toFinset_nonempty.mpr hne) id
  rw [maxCycleLength_def, hsup]
  exact Multiset.mem_toFinset.mp hm

/-- Characterization of `maxCycleLength σ` on a nonempty finite type $\alpha$. -/
theorem maxCycleLength_eq_iff {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {σ : Equiv.Perm α} {m : ℕ} :
    maxCycleLength σ = m ↔ m ∈ σ.fullCycleType ∧ ∀ l ∈ σ.fullCycleType, l ≤ m := by
  refine ⟨fun h ↦ ⟨h ▸ maxCycleLength_mem_fullCycleType σ,
      fun l hl ↦ h ▸ le_maxCycleLength_of_mem hl⟩,
    fun ⟨hm, hall⟩ ↦ le_antisymm ?_ (le_maxCycleLength_of_mem hm)⟩
  rw [maxCycleLength_def]
  exact Finset.sup_le fun l hl ↦ hall l (Multiset.mem_toFinset.mp hl)

/-- Permutations with equal `fullCycleType` have equal `maxCycleLength`. -/
theorem maxCycleLength_eq_of_fullCycleType_eq {α : Type*} [Fintype α] [DecidableEq α]
    {σ τ : Equiv.Perm α} (h : σ.fullCycleType = τ.fullCycleType) :
    maxCycleLength σ = maxCycleLength τ := by
  rw [maxCycleLength_def, maxCycleLength_def, h]

/-- Conjugate permutations have equal `maxCycleLength`. -/
theorem maxCycleLength_eq_of_isConj {α : Type*} [Fintype α] [DecidableEq α]
    {σ τ : Equiv.Perm α} (h : IsConj σ τ) : maxCycleLength σ = maxCycleLength τ :=
  maxCycleLength_eq_of_fullCycleType_eq (Equiv.Perm.fullCycleType_eq_of_isConj h)

/-- For $n \neq 0$ and $a \in (\mathbb{Z}/n\mathbb{Z})^\times$, the longest cycle length of
`linearPerm a` equals `orderOf a`. -/
@[simp]
theorem maxCycleLength_linearPerm {n : ℕ} [NeZero n] (a : (ZMod n)ˣ) :
    maxCycleLength (linearPerm a) = orderOf a := by
  rw [maxCycleLength_eq_iff]
  have hn_div : n ∈ n.divisors := Nat.mem_divisors_self n (NeZero.ne n)
  have hself : orderOf (((a : ZMod n).val : ZMod n)) = orderOf a := by
    rw [ZMod.natCast_zmod_val, orderOf_units]
  refine ⟨mem_fullCycleType_linearPerm_iff.mpr ⟨n, hn_div, hself⟩, fun l hl ↦ ?_⟩
  obtain ⟨d, hd, rfl⟩ := mem_fullCycleType_linearPerm_iff.mp hl
  have hdvd := orderOf_val_cast_dvd_of_dvd (Nat.dvd_of_mem_divisors hd) dvd_rfl a
  rw [hself] at hdvd
  exact Nat.le_of_dvd (orderOf_pos a) hdvd

/-- Any affine permutation $\pi_{a, b}$ on `ZMod n` ($n \neq 0$) with a fixed point has longest
cycle length `orderOf a`. -/
theorem maxCycleLength_affinePerm_of_fixedPoint {n : ℕ} [NeZero n] {a : (ZMod n)ˣ} {b : ZMod n}
    (hfix : ∃ x : ZMod n, affinePerm a b x = x) :
    maxCycleLength (affinePerm a b) = orderOf a := by
  rw [maxCycleLength_eq_of_fullCycleType_eq
    (fullCycleType_affinePerm_eq_fullCycleType_linearPerm_of_fixedPoint hfix),
    maxCycleLength_linearPerm]

/-- Any panmagic affine permutation $\pi_{a, b}$ on `ZMod n` ($n \neq 0$) has longest cycle length
`orderOf a`. -/
theorem maxCycleLength_affinePerm_of_isPanmagicPerm {n : ℕ} [NeZero n] {a : (ZMod n)ˣ}
    {b : ZMod n} (h : IsPanmagicPerm (affinePerm a b)) :
    maxCycleLength (affinePerm a b) = orderOf a :=
  maxCycleLength_affinePerm_of_fixedPoint (exists_fixedPoint_of_isPanmagicPerm h)

/-- A set $C$ of permutations on a finite type $\alpha$ is monotypic when all permutations in $C$
have the same full cycle decomposition. -/
def IsMonotypic {α : Type*} [Fintype α] [DecidableEq α] (C : Set (Equiv.Perm α)) : Prop :=
  ∀ σ ∈ C, ∀ τ ∈ C, σ.fullCycleType = τ.fullCycleType

lemma isMonotypic_def {α : Type*} [Fintype α] [DecidableEq α] (C : Set (Equiv.Perm α)) :
    IsMonotypic C = ∀ σ ∈ C, ∀ τ ∈ C, σ.fullCycleType = τ.fullCycleType := by rfl

@[simp, grind =]
lemma isMonotypic_iff {α : Type*} [Fintype α] [DecidableEq α] {C : Set (Equiv.Perm α)} :
    IsMonotypic C ↔ ∀ σ ∈ C, ∀ τ ∈ C, σ.fullCycleType = τ.fullCycleType := by rfl

private lemma fullCycleType_eq_iff_cycleType_eq {α : Type*} [Fintype α] [DecidableEq α]
    {σ τ : Equiv.Perm α} : σ.fullCycleType = τ.fullCycleType ↔ σ.cycleType = τ.cycleType := by
  refine ⟨fun h ↦ ?_, fun h ↦ Multiset.ext.mpr fun k ↦ ?_⟩
  · rw [← Equiv.Perm.filter_fullCycleType_eq_cycleType,
      ← Equiv.Perm.filter_fullCycleType_eq_cycleType, h]
  · rcases eq_or_ne k 1 with rfl | hk1
    · rw [Equiv.Perm.count_one_fullCycleType, Equiv.Perm.count_one_fullCycleType,
        ← Equiv.Perm.sum_cycleType, ← Equiv.Perm.sum_cycleType, h]
    · rw [Equiv.Perm.count_fullCycleType_of_ne_one _ hk1,
        Equiv.Perm.count_fullCycleType_of_ne_one _ hk1, h]

/-- `IsMonotypic C` holds if and only if all permutations in $C$ have equal `cycleType`. -/
theorem isMonotypic_iff_forall_cycleType_eq {α : Type*} [Fintype α] [DecidableEq α]
    {C : Set (Equiv.Perm α)} :
    IsMonotypic C ↔ ∀ σ ∈ C, ∀ τ ∈ C, σ.cycleType = τ.cycleType := by
  simp_rw [isMonotypic_iff, fullCycleType_eq_iff_cycleType_eq]

/-- `IsMonotypic C` holds if and only if all permutations in $C$ are pairwise conjugate in
`Equiv.Perm α`. -/
theorem isMonotypic_iff_forall_isConj {α : Type*} [Fintype α] [DecidableEq α]
    {C : Set (Equiv.Perm α)} :
    IsMonotypic C ↔ ∀ σ ∈ C, ∀ τ ∈ C, IsConj σ τ := by
  simp_rw [isMonotypic_iff_forall_cycleType_eq, Equiv.Perm.isConj_iff_cycleType_eq]

/-! ### Longest cycles in panmagic multidihedral cosets -/

private lemma mem_linearPerm_smul_multidihedral_iff {n : ℕ} {a : (ZMod n)ˣ}
    {σ : Equiv.Perm (ZMod n)} :
    σ ∈ linearPerm a • (multidihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) ↔
      ∃ ε ∈ unitSqrtOne n, ∃ b : ZMod n, σ = affinePerm (ε * a) b := by
  refine ⟨?_, ?_⟩
  · rintro ⟨δ, hδ, rfl⟩
    obtain ⟨ε, hε, b, rfl⟩ := mem_multidihedralPermSubgroup_iff.mp hδ
    refine ⟨ε, hε, (a : ZMod n) * b, ?_⟩
    change linearPerm a * affinePerm ε b = affinePerm (ε * a) ((a : ZMod n) * b)
    rw [linearPerm_def, affinePerm_mul_affinePerm, mul_comm a ε, add_zero]
  · rintro ⟨ε, hε, b, rfl⟩
    refine ⟨affinePerm ε ((a⁻¹ : (ZMod n)ˣ) * b),
      affinePerm_mem_multidihedralPermSubgroup_iff.mpr hε, ?_⟩
    change linearPerm a * affinePerm ε ((a⁻¹ : (ZMod n)ˣ) * b) = affinePerm (ε * a) b
    rw [linearPerm_def, affinePerm_mul_affinePerm, mul_comm a ε, add_zero, ← mul_assoc,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

private lemma linearPerm_mul_mem_multidihedral_coset {n : ℕ} {a ε : (ZMod n)ˣ}
    (hε : ε ∈ unitSqrtOne n) :
    linearPerm (ε * a) ∈
      linearPerm a • (multidihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) :=
  mem_linearPerm_smul_multidihedral_iff.mpr ⟨ε, hε, 0, linearPerm_def (ε * a)⟩

/-- When $n \neq 0$, $a \in (\mathbb{Z}/n\mathbb{Z})^\times$ is panmagic, and the strict arity
$N = \mathrm{ord}_n(a^2) + 1$ of $\pi_a \overline{D}_n$ is odd, every permutation in
$\pi_a \overline{D}_n$ has longest cycle length $2 \cdot \mathrm{ord}_n(a^2)$. -/
theorem maxCycleLength_of_mem_multidihedral_coset_of_odd_arity {n : ℕ} [NeZero n] {a : (ZMod n)ˣ}
    (ha : IsPanmagicUnit a) (hodd : Odd (orderOf (a ^ 2) + 1)) {σ : Equiv.Perm (ZMod n)}
    (hσ : σ ∈ linearPerm a • (multidihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) :
    maxCycleLength σ = 2 * orderOf (a ^ 2) := by
  have heven : Even (orderOf (a ^ 2)) := by
    rcases Nat.even_or_odd (orderOf (a ^ 2)) with he | ho
    · exact he
    · exact (Nat.not_odd_iff_even.mpr (ho.add_odd odd_one) hodd).elim
  have hpan := forall_isPanmagicPerm_linearPerm_smul_multidihedralPermSubgroup_iff.mpr ha σ hσ
  obtain ⟨ε, hε, b, rfl⟩ := mem_linearPerm_smul_multidihedral_iff.mp hσ
  rw [maxCycleLength_affinePerm_of_isPanmagicPerm hpan]
  have hsq : (ε * a) ^ 2 = a ^ 2 := by rw [mul_pow, mem_unitSqrtOne_iff.mp hε, one_mul]
  have h1 := (orderOf_eq_two_mul_and_neg_of_even_orderOf_sq (hsq.symm ▸ heven)).1
  rwa [hsq] at h1

/-- Characterization of longest cycle lengths in a strictly $N$-ary panmagic coset
$C = \pi_a \overline{D}_n$ in a Pólya dimension $n$: when $N$ is odd, every permutation in $C$ has
longest cycle length $2(N - 1)$; when $N$ is even, every permutation in $C$ has longest cycle
length $N - 1$ or $2(N - 1)$, and both values occur in $C$. -/
theorem maxCycleLength_multidihedral_coset_of_strictArity {n N : ℕ} [NeZero n] (hn : IsPolyaDim n)
    {a : (ZMod n)ˣ} (ha : IsPanmagicUnit a)
    (hstrict : IsStrictlyNarySubgroup N
      (linearPerm a • (multidihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))))) :
    let C := linearPerm a • (multidihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))
    (Odd N → ∀ σ ∈ C, maxCycleLength σ = 2 * (N - 1)) ∧
      (Even N → (∀ σ ∈ C, maxCycleLength σ = N - 1 ∨ maxCycleLength σ = 2 * (N - 1)) ∧
        (∃ σ ∈ C, maxCycleLength σ = N - 1) ∧
        (∃ σ ∈ C, maxCycleLength σ = 2 * (N - 1))) := by
  have hN_eq : N = orderOf (a ^ 2) + 1 :=
    hstrict.isStrictlyNary.eq_of_isStrictlyNary
      (isStrictlyNarySubgroup_linearPerm_smul_multidihedralPermSubgroup a).isStrictlyNary
  subst hN_eq
  dsimp only
  rw [Nat.add_sub_cancel]
  refine ⟨fun hodd σ hσ ↦ maxCycleLength_of_mem_multidihedral_coset_of_odd_arity ha hodd hσ,
    fun heven ↦ ?_⟩
  have hodd_sq : Odd (orderOf (a ^ 2)) := by
    rcases Nat.even_or_odd (orderOf (a ^ 2)) with he | ho
    · exact (Nat.not_even_iff_odd.mpr (he.add_odd odd_one) heven).elim
    · exact ho
  refine ⟨fun σ hσ ↦ ?_, ?_, ?_⟩
  · have hpan := forall_isPanmagicPerm_linearPerm_smul_multidihedralPermSubgroup_iff.mpr ha σ hσ
    obtain ⟨ε, hε, b, rfl⟩ := mem_linearPerm_smul_multidihedral_iff.mp hσ
    rw [maxCycleLength_affinePerm_of_isPanmagicPerm hpan]
    have hcases := orderOf_mul_of_mem_unitSqrtOne_of_odd_orderOf_sq hε hodd_sq
    by_cases h : ε = a ^ orderOf (a ^ 2)
    · exact Or.inl (hcases.1 h)
    · exact Or.inr (hcases.2 h)
  · refine ⟨linearPerm (a ^ orderOf (a ^ 2) * a),
      linearPerm_mul_mem_multidihedral_coset (pow_orderOf_sq_mem_unitSqrtOne a), ?_⟩
    rw [maxCycleLength_linearPerm]
    exact (orderOf_mul_of_mem_unitSqrtOne_of_odd_orderOf_sq
      (pow_orderOf_sq_mem_unitSqrtOne a) hodd_sq).1 rfl
  · obtain ⟨ε, hε, hord⟩ := exists_mem_unitSqrtOne_orderOf_mul_eq_two_mul_of_odd_orderOf_sq
      (le_trans (by decide : 3 ≤ 5) hn.five_le) hodd_sq
    refine ⟨linearPerm (ε * a), linearPerm_mul_mem_multidihedral_coset hε, ?_⟩
    rw [maxCycleLength_linearPerm, hord]

/-- In prime dimension $p$, every panmagic affine permutation $\pi_{a, b}$ decomposes into one
fixed point and $(p - 1) / \mathrm{ord}_p(a)$ cycles of maximal length $\mathrm{ord}_p(a)$. -/
theorem fullCycleType_affinePerm_prime_of_isPanmagicPerm {p : ℕ} [NeZero p] (hp : p.Prime)
    {a : (ZMod p)ˣ} {b : ZMod p} (h : IsPanmagicPerm (affinePerm a b)) :
    (affinePerm a b).fullCycleType =
      1 ::ₘ Multiset.replicate ((p - 1) / orderOf a) (orderOf a) := by
  rw [fullCycleType_affinePerm_of_isPanmagicPerm h, hp.divisors,
    Finset.sum_pair hp.ne_one.symm]
  have h1 : orderOf (((a : ZMod p).val : ZMod 1)) = 1 :=
    orderOf_eq_one_iff.mpr (Subsingleton.elim _ _)
  have hp_ord : orderOf (((a : ZMod p).val : ZMod p)) = orderOf a := by
    rw [ZMod.natCast_zmod_val, orderOf_units]
  rw [h1, hp_ord, Nat.totient_one, Nat.div_one, Nat.totient_prime hp, Multiset.replicate_one,
    Multiset.singleton_add]

/-- In prime dimension $p \ge 5$, a panmagic dihedral coset $\pi_a D_p$ is monotypic if and only if
its strict arity $\mathrm{ord}_p(a^2) + 1$ is odd. -/
theorem isMonotypic_dihedral_coset_prime_iff_odd_arity {p : ℕ} [NeZero p] (hp : p.Prime)
    (hp5 : 5 ≤ p) {a : (ZMod p)ˣ} (ha : IsPanmagicUnit a) :
    IsMonotypic (linearPerm a • (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))) ↔
      Odd (orderOf (a ^ 2) + 1) := by
  have hpolya : IsPolyaDim p := by
    refine isPolyaDim_iff.mpr ⟨by omega, fun h2 ↦ ?_, fun h3 ↦ ?_⟩
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2; omega
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3; omega
  have hd_eq : dihedralPermSubgroup p = multidihedralPermSubgroup p := by
    have h1 := multidihedralPermSubgroup_prime_pow_eq_dihedralPermSubgroup hp (by omega) (α := 1)
    rw [pow_one] at h1
    exact h1.symm
  rw [hd_eq]
  refine ⟨fun hmono ↦ ?_, fun hodd σ hσ τ hτ ↦ ?_⟩
  · by_contra hnot_odd
    have heven : Even (orderOf (a ^ 2) + 1) := Nat.not_odd_iff_even.mp hnot_odd
    have hlong := (maxCycleLength_multidihedral_coset_of_strictArity hpolya ha
      (isStrictlyNarySubgroup_linearPerm_smul_multidihedralPermSubgroup a)).2 heven
    obtain ⟨σ, hσ, hσ_len⟩ := hlong.2.1
    obtain ⟨τ, hτ, hτ_len⟩ := hlong.2.2
    have heq := maxCycleLength_eq_of_fullCycleType_eq (hmono σ hσ τ hτ)
    have hpos : 0 < orderOf (a ^ 2) := orderOf_pos (a ^ 2)
    rw [hσ_len, hτ_len] at heq
    omega
  · have hpan_σ := forall_isPanmagicPerm_linearPerm_smul_multidihedralPermSubgroup_iff.mpr ha σ hσ
    have hpan_τ := forall_isPanmagicPerm_linearPerm_smul_multidihedralPermSubgroup_iff.mpr ha τ hτ
    have hlen_σ := maxCycleLength_of_mem_multidihedral_coset_of_odd_arity ha hodd hσ
    have hlen_τ := maxCycleLength_of_mem_multidihedral_coset_of_odd_arity ha hodd hτ
    obtain ⟨ε₁, _, b₁, rfl⟩ := mem_linearPerm_smul_multidihedral_iff.mp hσ
    obtain ⟨ε₂, _, b₂, rfl⟩ := mem_linearPerm_smul_multidihedral_iff.mp hτ
    rw [maxCycleLength_affinePerm_of_isPanmagicPerm hpan_σ] at hlen_σ
    rw [maxCycleLength_affinePerm_of_isPanmagicPerm hpan_τ] at hlen_τ
    rw [fullCycleType_affinePerm_prime_of_isPanmagicPerm hp hpan_σ,
      fullCycleType_affinePerm_prime_of_isPanmagicPerm hp hpan_τ, hlen_σ, hlen_τ]

/-! ### Characterization of monotypic multidihedral cosets and $4k + 1$ primes -/

private lemma val_cast_sq_eq {d n : ℕ} [NeZero n] (hd : d ∣ n) (a : (ZMod n)ˣ) :
    (((a ^ 2 : (ZMod n)ˣ) : ZMod n).val : ZMod d) = (((a : ZMod n).val : ZMod d)) ^ 2 := by
  have hcast : ∀ x : ZMod n, (x.val : ZMod d) = ZMod.castHom hd (ZMod d) x := fun x ↦ by
    conv_rhs => rw [← ZMod.natCast_zmod_val x]
    simp
  rw [hcast, Units.val_pow_eq_pow_val, map_pow, ← hcast]

private lemma orderOf_val_cast_sq_eq_orderOf_unitsMap_sq {d n : ℕ} [NeZero n] (hd : d ∣ n)
    (a : (ZMod n)ˣ) :
    orderOf (((a : ZMod n).val : ZMod d) ^ 2) = orderOf ((ZMod.unitsMap hd a) ^ 2) := by
  rw [← val_cast_sq_eq hd a, orderOf_val_cast_eq_orderOf_unitsMap hd (a ^ 2), map_pow]

private lemma exists_mem_unitSqrtOne_unitsMap_eq_of_coprime {h n : ℕ} (hh_dvd : h ∣ n)
    (hcop : h.Coprime (n / h)) {δ : (ZMod h)ˣ} (hδ : δ ∈ unitSqrtOne h) :
    ∃ ε ∈ unitSqrtOne n, ZMod.unitsMap hh_dvd ε = δ := by
  set k := n / h
  have hmul : h * k = n := Nat.mul_div_cancel' hh_dvd
  let cr : ZMod (h * k) ≃+* ZMod h × ZMod k := ZMod.chineseRemainder hcop
  let eu : (ZMod (h * k))ˣ ≃* (ZMod h)ˣ × (ZMod k)ˣ :=
    (Units.mapEquiv cr.toMulEquiv).trans MulEquiv.prodUnits
  let u₀ : (ZMod (h * k))ˣ := eu.symm (δ, 1)
  have hu₀_sq : u₀ ^ 2 = 1 := by
    apply eu.injective
    rw [map_pow, map_one, eu.apply_symm_apply, Prod.pow_mk, mem_unitSqrtOne_iff.mp hδ, one_pow]
    rfl
  have h1 : (RingHom.fst (ZMod h) (ZMod k)).comp cr.toRingHom =
      ZMod.castHom (dvd_mul_right h k) (ZMod h) := Subsingleton.elim _ _
  have hu₀_map : ZMod.unitsMap (dvd_mul_right h k) u₀ = δ := by
    have hfst : (eu u₀).1 = ZMod.unitsMap (dvd_mul_right h k) u₀ :=
      Units.ext (DFunLike.congr_fun h1 (u₀ : ZMod (h * k)))
    rw [← hfst, eu.apply_symm_apply]
  let eqv : (ZMod (h * k))ˣ ≃* (ZMod n)ˣ := Units.mapEquiv (ZMod.ringEquivCongr hmul).toMulEquiv
  refine ⟨eqv u₀, ?_, ?_⟩
  · rw [mem_unitSqrtOne_iff, ← map_pow, hu₀_sq, map_one]
  · rw [← hu₀_map]
    ext
    have hhom : (ZMod.castHom hh_dvd (ZMod h)).comp (ZMod.ringEquivCongr hmul).toRingHom =
        ZMod.castHom (dvd_mul_right h k) (ZMod h) := Subsingleton.elim _ _
    exact DFunLike.congr_fun hhom (u₀ : ZMod (h * k))

/-- In any Pólya dimension $n$, a panmagic multidihedral coset $\pi_a \overline{D}_n$ is monotypic
if and only if $\mathrm{ord}_p(a^2)$ is even for every prime factor $p$ of $n$. -/
theorem isMonotypic_multidihedral_coset_iff_forall_primeFactors_even {n : ℕ} [NeZero n]
    (hn : IsPolyaDim n) {a : (ZMod n)ˣ} (ha : IsPanmagicUnit a) :
    IsMonotypic (linearPerm a • (multidihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) ↔
      ∀ p ∈ n.primeFactors, Even (orderOf (((a : ZMod n).val : ZMod p) ^ 2)) := by
  refine ⟨fun hmono ↦ ?_, fun hall σ hσ τ hτ ↦ ?_⟩
  · by_contra hnot_all
    push Not at hnot_all
    obtain ⟨p₀, hp₀_pf, hnot_even_p₀⟩ := hnot_all
    have hodd_p₀ : Odd (orderOf (((a ^ 2 : (ZMod n)ˣ) : ZMod n).val : ZMod p₀)) := by
      rw [val_cast_sq_eq (Nat.dvd_of_mem_primeFactors hp₀_pf) a]
      exact hnot_even_p₀
    obtain ⟨h, hh_dvd, hcop, hd_iff, _⟩ := exists_max_dvd_odd_orderOf hn.odd (a ^ 2)
    have hp₀_h : p₀ ∣ h := (hd_iff p₀ (Nat.dvd_of_mem_primeFactors hp₀_pf)).mp hodd_p₀
    have hp₀_prime : p₀.Prime := Nat.prime_of_mem_primeFactors hp₀_pf
    have hh_odd : Odd h := hn.odd.of_dvd_nat hh_dvd
    have hh_ge3 : 3 ≤ h := by
      have hh_gt1 : 1 < h :=
        lt_of_lt_of_le hp₀_prime.one_lt (Nat.le_of_dvd hh_odd.pos hp₀_h)
      rcases eq_or_ne h 2 with rfl | _
      · exact (Nat.not_even_iff_odd.mpr hh_odd even_two).elim
      · omega
    have : NeZero h := ⟨by omega⟩
    have hodd_h : Odd (orderOf (((a ^ 2 : (ZMod n)ˣ) : ZMod n).val : ZMod h)) :=
      (hd_iff h hh_dvd).mpr dvd_rfl
    set a_h : (ZMod h)ˣ := ZMod.unitsMap hh_dvd a
    have hodd_ah : Odd (orderOf (a_h ^ 2)) := by
      rwa [← map_pow, ← orderOf_val_cast_eq_orderOf_unitsMap hh_dvd (a ^ 2)]
    set δ₀ : (ZMod h)ˣ := a_h ^ orderOf (a_h ^ 2)
    obtain ⟨ε₁, hε₁, hmap_ε₁⟩ := exists_mem_unitSqrtOne_unitsMap_eq_of_coprime hh_dvd hcop
      (pow_orderOf_sq_mem_unitSqrtOne a_h)
    have hneg_ε₁ : -ε₁ ∈ unitSqrtOne n := by
      rw [mem_unitSqrtOne_iff, neg_sq]
      exact mem_unitSqrtOne_iff.mp hε₁
    have hmap_neg : ZMod.unitsMap hh_dvd (-ε₁) = -δ₀ := by
      dsimp only [δ₀]
      rw [← hmap_ε₁]
      ext
      simp [ZMod.unitsMap_def]
    have hord_ε₁ : orderOf (((ε₁ * a : (ZMod n)ˣ) : ZMod n).val : ZMod h) = orderOf (a_h ^ 2) := by
      rw [orderOf_val_cast_eq_orderOf_unitsMap hh_dvd (ε₁ * a), map_mul, hmap_ε₁]
      exact (orderOf_mul_of_mem_unitSqrtOne_of_odd_orderOf_sq
        (pow_orderOf_sq_mem_unitSqrtOne a_h) hodd_ah).1 rfl
    have hord_neg : orderOf (((-ε₁ * a : (ZMod n)ˣ) : ZMod n).val : ZMod h) =
        2 * orderOf (a_h ^ 2) := by
      rw [orderOf_val_cast_eq_orderOf_unitsMap hh_dvd (-ε₁ * a), map_mul, hmap_neg]
      obtain ⟨hneg_mem, hneg_ne⟩ := neg_pow_orderOf_sq_mem_and_ne hh_ge3 a_h
      exact (orderOf_mul_of_mem_unitSqrtOne_of_odd_orderOf_sq hneg_mem hodd_ah).2 hneg_ne
    have hct_eq := hmono (linearPerm (-ε₁ * a)) (linearPerm_mul_mem_multidihedral_coset hneg_ε₁)
      (linearPerm (ε₁ * a)) (linearPerm_mul_mem_multidihedral_coset hε₁)
    have hh_mem_div : h ∈ n.divisors := Nat.mem_divisors.mpr ⟨hh_dvd, NeZero.ne n⟩
    have hmem_2m : 2 * orderOf (a_h ^ 2) ∈ (linearPerm (ε₁ * a)).fullCycleType := by
      rw [← hct_eq, mem_fullCycleType_linearPerm_iff]
      exact ⟨h, hh_mem_div, hord_neg⟩
    obtain ⟨h', hh'_div, hord_h'⟩ := mem_fullCycleType_linearPerm_iff.mp hmem_2m
    have hh'_dvd : h' ∣ n := Nat.dvd_of_mem_divisors hh'_div
    have : NeZero h' := ⟨(Nat.pos_of_mem_divisors hh'_div).ne'⟩
    set u_h' : (ZMod h')ˣ := ZMod.unitsMap hh'_dvd (ε₁ * a)
    have hu_h'_ord : orderOf u_h' = 2 * orderOf (a_h ^ 2) := by
      rwa [← orderOf_val_cast_eq_orderOf_unitsMap hh'_dvd (ε₁ * a)]
    have hu_h'_sq : u_h' ^ 2 = ZMod.unitsMap hh'_dvd (a ^ 2) := by
      dsimp [u_h']
      rw [← map_pow, mul_pow, mem_unitSqrtOne_iff.mp hε₁, one_mul]
    have hord_sq_h' : orderOf (((a ^ 2 : (ZMod n)ˣ) : ZMod n).val : ZMod h') =
        orderOf (a_h ^ 2) := by
      rw [orderOf_val_cast_eq_orderOf_unitsMap hh'_dvd (a ^ 2), ← hu_h'_sq,
        orderOf_pow_of_dvd (by decide : 2 ≠ 0) ⟨orderOf (a_h ^ 2), hu_h'_ord⟩, hu_h'_ord,
        Nat.mul_div_right _ (by decide : 0 < 2)]
    have hh'_h : h' ∣ h := (hd_iff h' hh'_dvd).mp (hord_sq_h' ▸ hodd_ah)
    have hdvd_ord := orderOf_val_cast_dvd_of_dvd hh'_h hh_dvd (ε₁ * a)
    rw [hord_h', hord_ε₁] at hdvd_ord
    have hpos_ah : 0 < orderOf (a_h ^ 2) := orderOf_pos (a_h ^ 2)
    have hle := Nat.le_of_dvd hpos_ah hdvd_ord
    omega
  · have hall_div : ∀ d, d ∣ n → d ≠ 1 →
        Even (orderOf (((a ^ 2 : (ZMod n)ˣ) : ZMod n).val : ZMod d)) := by
      refine (forall_dvd_even_orderOf_iff_forall_primeFactors hn.odd (a ^ 2)).mpr fun p hp ↦ ?_
      rw [val_cast_sq_eq (Nat.dvd_of_mem_primeFactors hp) a]
      exact hall p hp
    have h_eq_a : ∀ ε ∈ unitSqrtOne n, (linearPerm (ε * a)).fullCycleType =
        (linearPerm a).fullCycleType := fun ε hε ↦ by
      rw [fullCycleType_linearPerm, fullCycleType_linearPerm]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
      have : NeZero d := ⟨(Nat.pos_of_mem_divisors hd).ne'⟩
      have hord_eq : orderOf (((ε * a : (ZMod n)ˣ) : ZMod n).val : ZMod d) =
          orderOf (((a : ZMod n).val : ZMod d)) := by
        rcases eq_or_ne d 1 with rfl | hd1
        · rw [orderOf_eq_one_iff.mpr (Subsingleton.elim _ _),
            orderOf_eq_one_iff.mpr (Subsingleton.elim _ _)]
        · rw [orderOf_val_cast_eq_orderOf_unitsMap hd_dvd (ε * a),
            orderOf_val_cast_eq_orderOf_unitsMap hd_dvd a]
          have hev : Even (orderOf ((ZMod.unitsMap hd_dvd a) ^ 2)) := by
            rw [← map_pow, ← orderOf_val_cast_eq_orderOf_unitsMap hd_dvd (a ^ 2)]
            exact hall_div d hd_dvd hd1
          have hsq_eq : (ZMod.unitsMap hd_dvd (ε * a)) ^ 2 = (ZMod.unitsMap hd_dvd a) ^ 2 := by
            rw [← map_pow, mul_pow, mem_unitSqrtOne_iff.mp hε, one_mul, map_pow]
          have h1 := (orderOf_eq_two_mul_and_neg_of_even_orderOf_sq (hsq_eq ▸ hev)).1
          have h2 := (orderOf_eq_two_mul_and_neg_of_even_orderOf_sq hev).1
          rw [h1, hsq_eq, h2]
      rw [hord_eq]
    have hpan_σ := forall_isPanmagicPerm_linearPerm_smul_multidihedralPermSubgroup_iff.mpr ha σ hσ
    have hpan_τ := forall_isPanmagicPerm_linearPerm_smul_multidihedralPermSubgroup_iff.mpr ha τ hτ
    obtain ⟨ε₁, hε₁, b₁, rfl⟩ := mem_linearPerm_smul_multidihedral_iff.mp hσ
    obtain ⟨ε₂, hε₂, b₂, rfl⟩ := mem_linearPerm_smul_multidihedral_iff.mp hτ
    rw [fullCycleType_affinePerm_eq_fullCycleType_linearPerm_of_fixedPoint
      (exists_fixedPoint_of_isPanmagicPerm hpan_σ),
      fullCycleType_affinePerm_eq_fullCycleType_linearPerm_of_fixedPoint
      (exists_fixedPoint_of_isPanmagicPerm hpan_τ),
      h_eq_a ε₁ hε₁, h_eq_a ε₂ hε₂]

/-- For any odd prime power $p^\alpha$ ($p \ge 5$, $\alpha \neq 0$) and panmagic
$a \in (\mathbb{Z}/p^\alpha\mathbb{Z})^\times$, $\pi_a \overline{D}_{p^\alpha}$ is monotypic iff
its strict arity $\mathrm{ord}_{p^\alpha}(a^2) + 1$ is odd. -/
theorem isMonotypic_multidihedral_coset_prime_pow_iff_odd_arity {p α : ℕ} [NeZero (p ^ α)]
    (hp : p.Prime) (hp5 : 5 ≤ p) (hα : α ≠ 0) {a : (ZMod (p ^ α))ˣ} (ha : IsPanmagicUnit a) :
    IsMonotypic
      (linearPerm a • (multidihedralPermSubgroup (p ^ α) : Set (Equiv.Perm (ZMod (p ^ α))))) ↔
      Odd (orderOf (a ^ 2) + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hα
  have hpf : (p ^ (k + 1)).primeFactors = {p} := by rw [Nat.primeFactors_pow_succ, hp.primeFactors]
  have hpolya : IsPolyaDim (p ^ (k + 1)) := by
    refine isPolyaDim_iff.mpr ⟨lt_of_lt_of_le (by omega : 1 < p) (Nat.le_self_pow (by omega) p),
      fun h2 ↦ ?_, fun h3 ↦ ?_⟩
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.Prime.dvd_of_dvd_pow
        Nat.prime_two h2); omega
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.Prime.dvd_of_dvd_pow
        Nat.prime_three h3); omega
  rw [isMonotypic_multidihedral_coset_iff_forall_primeFactors_even hpolya ha, hpf]
  simp only [Finset.mem_singleton, forall_eq]
  rw [← val_cast_sq_eq (dvd_pow_self p (by omega)) a]
  obtain ⟨j, _, hj⟩ := orderOf_prime_pow_eq_pow_mul_orderOf hp (by omega : k + 1 ≠ 0) (a ^ 2)
  rw [← orderOf_val_cast_eq_orderOf_unitsMap (dvd_pow_self p (by omega)) (a ^ 2)] at hj
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
  · have hev_pa : Even (orderOf (a ^ 2)) := by rw [hj]; exact hev.mul_left (p ^ j)
    exact hev_pa.add_odd odd_one
  · by_contra hnot
    have hodd_p : Odd (orderOf (((a ^ 2 : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1))).val :
        ZMod p)) := Nat.not_even_iff_odd.mp hnot
    have hodd_pa : Odd (orderOf (a ^ 2)) := by rw [hj]; exact hp_odd.pow.mul hodd_p
    exact Nat.not_odd_iff_even.mpr (hodd_pa.add_odd odd_one) hodd

/-- When the strict arity $N = \mathrm{ord}_n(a^2) + 1$ of a panmagic coset $\pi_a \overline{D}_n$
is even in a Pólya dimension $n$, $\pi_a \overline{D}_n$ is not monotypic. -/
theorem not_isMonotypic_multidihedral_coset_of_even_arity {n : ℕ} [NeZero n] (hn : IsPolyaDim n)
    {a : (ZMod n)ˣ} (ha : IsPanmagicUnit a) (heven : Even (orderOf (a ^ 2) + 1)) :
    ¬ IsMonotypic (linearPerm a • (multidihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) := by
  intro hmono
  have hlong := (maxCycleLength_multidihedral_coset_of_strictArity hn ha
    (isStrictlyNarySubgroup_linearPerm_smul_multidihedralPermSubgroup a)).2 heven
  obtain ⟨σ, hσ, hσ_len⟩ := hlong.2.1
  obtain ⟨τ, hτ, hτ_len⟩ := hlong.2.2
  have heq := maxCycleLength_eq_of_fullCycleType_eq (hmono σ hσ τ hτ)
  have hpos : 0 < orderOf (a ^ 2) := orderOf_pos (a ^ 2)
  rw [hσ_len, hτ_len] at heq
  omega

/-- When $\mathrm{ord}_n(a^2) = 2^k$ for a panmagic unit $a \in (\mathbb{Z}/n\mathbb{Z})^\times$ in
a Pólya dimension $n$, the coset $\pi_a \overline{D}_n$ is monotypic. -/
theorem isMonotypic_multidihedral_coset_of_orderOf_sq_eq_two_pow {n k : ℕ} [NeZero n]
    (hn : IsPolyaDim n) {a : (ZMod n)ˣ} (ha : IsPanmagicUnit a) (hord : orderOf (a ^ 2) = 2 ^ k) :
    IsMonotypic (linearPerm a • (multidihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) := by
  rw [isMonotypic_multidihedral_coset_iff_forall_primeFactors_even hn ha]
  intro p hp
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hdvd : orderOf (((a : ZMod n).val : ZMod p) ^ 2) ∣ 2 ^ k := by
    rw [← val_cast_sq_eq hp_dvd a, ← hord]
    have h := orderOf_val_cast_dvd_of_dvd hp_dvd dvd_rfl (a ^ 2)
    rwa [ZMod.natCast_zmod_val, orderOf_units] at h
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  rcases eq_or_ne j 0 with rfl | hj0
  · exfalso
    rw [pow_zero] at hj
    exact (isPanmagicUnit_iff_forall_primeFactors a).mp ha p hp (orderOf_eq_one_iff.mp hj)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    rw [hj, pow_succ']
    exact even_two_mul (2 ^ m)

/-- At $n = 35 = 5 \cdot 7$ and $a = 2$, $\pi_2 \overline{D}_{35}$ has strict arity $7$, yet is not
monotypic because $\mathrm{ord}_7(2^2) = 3$ is odd. -/
theorem not_isMonotypic_two_smul_multidihedral_35 :
    let a : (ZMod 35)ˣ := ZMod.unitOfCoprime 2 (by decide)
    IsPanmagicUnit a ∧ orderOf (a ^ 2) + 1 = 7 ∧
      ¬ IsMonotypic
        (linearPerm a • (multidihedralPermSubgroup 35 : Set (Equiv.Perm (ZMod 35)))) := by
  intro a
  have hpolya : IsPolyaDim 35 := by rw [isPolyaDim_iff]; decide
  have ha : IsPanmagicUnit a := by
    rw [isPanmagicUnit_iff]
    exact ⟨⟨ZMod.unitOfCoprime 1 (by decide), by decide⟩,
      ⟨ZMod.unitOfCoprime 3 (by decide), by decide⟩⟩
  have hord : orderOf (a ^ 2) = 6 :=
    orderOf_eq_of_pow_and_pow_div_prime (by decide) fun p hp hdvd ↦ by
      have := Nat.le_of_dvd (by decide) hdvd; interval_cases p <;> revert hp hdvd <;> decide
  refine ⟨ha, by omega, ?_⟩
  rw [isMonotypic_multidihedral_coset_iff_forall_primeFactors_even hpolya ha]
  intro hall
  have h7 : 7 ∈ (35 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
  have hev := hall 7 h7
  have hord7 : orderOf (((a : ZMod 35).val : ZMod 7) ^ 2) = 3 :=
    orderOf_eq_of_pow_and_pow_div_prime (by decide) fun p hp hdvd ↦ by
      have := Nat.le_of_dvd (by decide) hdvd; interval_cases p <;> revert hp hdvd <;> decide
  rw [hord7] at hev
  exact absurd hev (by decide)

/-- At $n = 13$ and $a = 2$, $\pi_2 \overline{D}_{13}$ has strict arity $7$ and is monotypic,
showing that strict arity $N = 7$ alone does not determine monotypism across dimensions. -/
theorem isMonotypic_two_smul_multidihedral_13 :
    let a : (ZMod 13)ˣ := ZMod.unitOfCoprime 2 (by decide)
    IsPanmagicUnit a ∧ orderOf (a ^ 2) + 1 = 7 ∧
      IsMonotypic
        (linearPerm a • (multidihedralPermSubgroup 13 : Set (Equiv.Perm (ZMod 13)))) := by
  intro a
  have ha : IsPanmagicUnit a := by
    rw [isPanmagicUnit_iff]
    exact ⟨⟨ZMod.unitOfCoprime 1 (by decide), by decide⟩,
      ⟨ZMod.unitOfCoprime 3 (by decide), by decide⟩⟩
  have hord : orderOf (a ^ 2) = 6 :=
    orderOf_eq_of_pow_and_pow_div_prime (by decide) fun p hp hdvd ↦ by
      have := Nat.le_of_dvd (by decide) hdvd; interval_cases p <;> revert hp hdvd <;> decide
  have hd_eq : multidihedralPermSubgroup 13 = dihedralPermSubgroup 13 :=
    multidihedralPermSubgroup_prime_pow_eq_dihedralPermSubgroup
      (by decide : Nat.Prime 13) (by decide) (α := 1)
  refine ⟨ha, by omega, ?_⟩
  rw [hd_eq, isMonotypic_dihedral_coset_prime_iff_odd_arity (by decide) (by decide) ha, hord]
  decide

private lemma orderOf_neg_one_units_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    orderOf (-1 : (ZMod d)ˣ) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine orderOf_eq_prime (by rw [sq, neg_mul_neg, one_mul]) fun h ↦ ?_
  have hval : (-1 : ZMod d) = 1 := congrArg Units.val h
  have h20 : ((2 : ℕ) : ZMod d) = 0 := by
    calc ((2 : ℕ) : ZMod d) = 1 + 1 := by push_cast; ring
      _ = -1 + 1 := by nth_rw 1 [← hval]
      _ = 0 := neg_add_cancel 1
  have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 d).mp h20)
  omega

private lemma sq_eq_neg_one_of_panmagic_strictlyNary_three_multidihedral {n : ℕ} {a : (ZMod n)ˣ}
    (ha : IsPanmagicUnit a)
    (hstrict : IsStrictlyNarySubgroup 3
      (linearPerm a • (multidihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))))) :
    a ^ 2 = -1 := by
  have hcanon := isStrictlyNarySubgroup_linearPerm_smul_multidihedralPermSubgroup a
  have h3 : 3 = orderOf (a ^ 2) + 1 :=
    hstrict.isStrictlyNary.eq_of_isStrictlyNary hcanon.isStrictlyNary
  have hord : orderOf (a ^ 2) = 2 := by omega
  have ha4 : (a ^ 2) ^ 2 = 1 := by nth_rw 2 [← hord]; exact pow_orderOf_eq_one (a ^ 2)
  have hunit : IsUnit ((a : ZMod n) ^ 2 - 1) := isPanmagicUnit_iff_isUnit_sq_sub_one.mp ha
  have hprod : ((a : ZMod n) ^ 2 - 1) * ((a : ZMod n) ^ 2 + 1) = 0 := by
    have hval := congrArg Units.val ha4
    simp only [Units.val_pow_eq_pow_val, Units.val_one] at hval
    calc ((a : ZMod n) ^ 2 - 1) * ((a : ZMod n) ^ 2 + 1)
        = ((a : ZMod n) ^ 2) ^ 2 - 1 := by ring
      _ = 0 := by rw [hval, sub_self]
  have hadd : (a : ZMod n) ^ 2 + 1 = 0 := hunit.mul_right_eq_zero.mp hprod
  exact Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    exact eq_neg_of_add_eq_zero_left hadd)

private lemma multiset_eq_one_cons_replicate_four {M : Multiset ℕ} {n : ℕ}
    (hc1 : M.count 1 = 1) (hall : ∀ l ∈ M, l = 1 ∨ l = 4) (hsum : M.sum = n) :
    M = 1 ::ₘ Multiset.replicate ((n - 1) / 4) 4 := by
  have h1_mem : 1 ∈ M := Multiset.count_pos.mp (by omega)
  obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem h1_mem
  rw [Multiset.count_cons_self] at hc1
  have hc1' : M'.count 1 = 0 := by omega
  have hnot1 : 1 ∉ M' := Multiset.count_eq_zero.mp hc1'
  have hall4 : ∀ l ∈ M', l = 4 := fun l hl ↦
    (hall l (Multiset.mem_cons_of_mem hl)).resolve_left fun h1 ↦ hnot1 (h1 ▸ hl)
  have hrep : M' = Multiset.replicate (Multiset.card M') 4 := Multiset.eq_replicate.mpr ⟨rfl, hall4⟩
  rw [Multiset.sum_cons, hrep, Multiset.sum_replicate, smul_eq_mul] at hsum
  have hdiv : (n - 1) / 4 = Multiset.card M' := by omega
  conv_lhs => rw [hrep]
  rw [← hdiv]

/-- In any Pólya dimension $n$, every permutation in a strictly ternary panmagic coset
$\pi_a \overline{D}_n$ decomposes into one fixed point and $(n - 1) / 4$ disjoint $4$-cycles. -/
theorem fullCycleType_of_mem_strictlyNary_three_multidihedral_coset {n : ℕ} [NeZero n]
    (hn : IsPolyaDim n) {a : (ZMod n)ˣ} (ha : IsPanmagicUnit a)
    (hstrict : IsStrictlyNarySubgroup 3
      (linearPerm a • (multidihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))))
    {σ : Equiv.Perm (ZMod n)}
    (hσ : σ ∈ linearPerm a • (multidihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) :
    σ.fullCycleType = 1 ::ₘ Multiset.replicate ((n - 1) / 4) 4 := by
  have ha2 : a ^ 2 = -1 := sq_eq_neg_one_of_panmagic_strictlyNary_three_multidihedral ha hstrict
  have hpan := forall_isPanmagicPerm_linearPerm_smul_multidihedralPermSubgroup_iff.mpr ha σ hσ
  have hc1 := count_one_fullCycleType_of_isPanmagicPerm hpan
  have hsum : σ.fullCycleType.sum = n := by rw [Equiv.Perm.sum_fullCycleType, ZMod.card]
  refine multiset_eq_one_cons_replicate_four hc1 (fun l hl ↦ ?_) hsum
  obtain ⟨ε, hε, b, rfl⟩ := mem_linearPerm_smul_multidihedral_iff.mp hσ
  rw [fullCycleType_affinePerm_eq_fullCycleType_linearPerm_of_fixedPoint
    (exists_fixedPoint_of_isPanmagicPerm hpan), mem_fullCycleType_linearPerm_iff] at hl
  obtain ⟨d, hd_div, rfl⟩ := hl
  rcases eq_or_ne d 1 with rfl | hd1
  · exact Or.inl (orderOf_eq_one_iff.mpr (Subsingleton.elim _ _))
  · refine Or.inr ?_
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd_div
    have hd_odd : Odd d := hn.odd.of_dvd_nat hd_dvd
    have hd_ge3 : 3 ≤ d := by
      have hd_pos : 0 < d := hd_odd.pos
      rcases eq_or_ne d 2 with rfl | _
      · exact (Nat.not_even_iff_odd.mpr hd_odd even_two).elim
      · omega
    have : NeZero d := ⟨by omega⟩
    rw [orderOf_val_cast_eq_orderOf_unitsMap hd_dvd (ε * a)]
    set u_d : (ZMod d)ˣ := ZMod.unitsMap hd_dvd (ε * a)
    have hu_d_sq : u_d ^ 2 = -1 := by
      dsimp [u_d]; rw [← map_pow, mul_pow, mem_unitSqrtOne_iff.mp hε, one_mul, ha2]
      ext; simp [ZMod.unitsMap_def]
    have hord_neg1 : orderOf (u_d ^ 2) = 2 := hu_d_sq ▸ orderOf_neg_one_units_of_three_le hd_ge3
    have hev : Even (orderOf (u_d ^ 2)) := by rw [hord_neg1]; exact even_two
    rw [(orderOf_eq_two_mul_and_neg_of_even_orderOf_sq hev).1, hord_neg1]

/-- Every strictly ternary panmagic coset $\pi_a \overline{D}_n$ in a Pólya dimension $n$ is
monotypic. -/
theorem isMonotypic_of_strictlyNary_three_multidihedral_coset {n : ℕ} [NeZero n] (hn : IsPolyaDim n)
    {a : (ZMod n)ˣ} (ha : IsPanmagicUnit a)
    (hstrict : IsStrictlyNarySubgroup 3
      (linearPerm a • (multidihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))))) :
    IsMonotypic (linearPerm a • (multidihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) := by
  intro σ hσ τ hτ
  rw [fullCycleType_of_mem_strictlyNary_three_multidihedral_coset hn ha hstrict hσ,
    fullCycleType_of_mem_strictlyNary_three_multidihedral_coset hn ha hstrict hτ]

/-- In any Pólya dimension $n$ whose prime factors all have the form $4k + 1$, $\overline{D}_n$
admits a strictly ternary panmagic coset $\pi_a \overline{D}_n$ (hence monotypic) whose
permutations all consist of one fixed point and $(n - 1) / 4$ disjoint $4$-cycles. -/
theorem exists_panmagic_strictlyNary_three_multidihedral_four_cycles {n : ℕ} [NeZero n]
    (hn : IsPolyaDim n) (h4 : ∀ p ∈ n.primeFactors, ∃ k : ℕ, p = 4 * k + 1) :
    ∃ a : (ZMod n)ˣ, IsPanmagicUnit a ∧
      IsStrictlyNarySubgroup 3
        (linearPerm a • (multidihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) ∧
      IsMonotypic
        (linearPerm a • (multidihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) ∧
      ∀ σ ∈ linearPerm a • (multidihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))),
        σ.fullCycleType = 1 ::ₘ Multiset.replicate ((n - 1) / 4) 4 := by
  obtain ⟨a, ha_sq⟩ := mem_quadraticResidues_iff.mp
    ((neg_one_mem_quadraticResidues_iff_exists_four_mul_add_one hn.odd).mpr h4)
  have ha_pan : IsPanmagicUnit a :=
    (isPanmagicUnit_and_strictlyNary_three_of_sq_eq_neg_one hn ha_sq).1
  have hord : orderOf (-1 : (ZMod n)ˣ) = 2 :=
    orderOf_neg_one_units_of_three_le (le_trans (by decide : 3 ≤ 5) hn.five_le)
  have hstrict : IsStrictlyNarySubgroup 3
      (linearPerm a • (multidihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) := by
    have h := isStrictlyNarySubgroup_linearPerm_smul_multidihedralPermSubgroup a
    rwa [ha_sq, hord] at h
  exact ⟨a, ha_pan, hstrict,
    isMonotypic_of_strictlyNary_three_multidihedral_coset hn ha_pan hstrict,
    fun σ hσ ↦ fullCycleType_of_mem_strictlyNary_three_multidihedral_coset hn ha_pan hstrict hσ⟩

/-- In any Pólya dimension $n$, $\overline{D}_n$ has a monotypic panmagic coset
$\pi_a \overline{D}_n$ if and only if every prime factor of $n$ has the form $4k + 1$. -/
theorem exists_panmagic_isMonotypic_multidihedral_coset_iff {n : ℕ} [NeZero n]
    (hn : IsPolyaDim n) :
    (∃ a : (ZMod n)ˣ, IsPanmagicUnit a ∧
      IsMonotypic (linearPerm a • (multidihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))))) ↔
      ∀ p ∈ n.primeFactors, ∃ k : ℕ, p = 4 * k + 1 := by
  refine ⟨fun ⟨a, ha, hmono⟩ p hp ↦ ?_, fun h4 ↦ ?_⟩
  · have hev :=
      (isMonotypic_multidihedral_coset_iff_forall_primeFactors_even hn ha).mp hmono p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have : NeZero p := ⟨hp_prime.ne_zero⟩
    set u_p : (ZMod p)ˣ := ZMod.unitsMap hp_dvd a
    have hev_up : Even (orderOf (u_p ^ 2)) := by
      rwa [← orderOf_val_cast_sq_eq_orderOf_unitsMap_sq hp_dvd a]
    have hord_up : orderOf u_p = 2 * orderOf (u_p ^ 2) :=
      (orderOf_eq_two_mul_and_neg_of_even_orderOf_sq hev_up).1
    obtain ⟨m, hm⟩ := even_iff_two_dvd.mp hev_up
    have h4_dvd_ord : 4 ∣ orderOf u_p := ⟨m, by rw [hord_up, hm]; ring⟩
    have hord_dvd_tot : orderOf u_p ∣ p - 1 := by
      rw [← Nat.totient_prime hp_prime, ← ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card]
      exact orderOf_dvd_natCard u_p
    obtain ⟨k, hk⟩ := dvd_trans h4_dvd_ord hord_dvd_tot
    have hp2 := hp_prime.two_le
    exact ⟨k, by omega⟩
  · obtain ⟨a, ha, _, hmono, _⟩ :=
      exists_panmagic_strictlyNary_three_multidihedral_four_cycles hn h4
    exact ⟨a, ha, hmono⟩

/-- Coset-level equivalence: in any Pólya dimension $n$, $\overline{D}_n$ has a monotypic affine
panmagic coset $\sigma \overline{D}_n$ ($\sigma \in \mathrm{Aff}(\mathbb{Z}_n)$) if and only if
every prime factor of $n$ has the form $4k + 1$. -/
theorem exists_affine_panmagic_isMonotypic_multidihedral_coset_iff {n : ℕ} [NeZero n]
    (hn : IsPolyaDim n) :
    (∃ σ ∈ affinePermSubgroup n,
      (∀ τ ∈ σ • (multidihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))), IsPanmagicPerm τ) ∧
      IsMonotypic (σ • (multidihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))))) ↔
      ∀ p ∈ n.primeFactors, ∃ k : ℕ, p = 4 * k + 1 := by
  rw [← exists_panmagic_isMonotypic_multidihedral_coset_iff hn]
  refine ⟨fun ⟨σ, hσ, hpan, hmono⟩ ↦ ?_, fun ⟨a, ha, hmono⟩ ↦ ?_⟩
  · obtain ⟨a, b, rfl⟩ := mem_affinePermSubgroup_iff.mp hσ
    rw [affinePerm_smul_multidihedralPermSubgroup_eq_linearPerm_smul] at hpan hmono
    exact ⟨a, forall_isPanmagicPerm_linearPerm_smul_multidihedralPermSubgroup_iff.mp hpan, hmono⟩
  · exact ⟨linearPerm a, linearPerm_mem_affinePermSubgroup a,
      forall_isPanmagicPerm_linearPerm_smul_multidihedralPermSubgroup_iff.mpr ha, hmono⟩

end Papers.arxiv_2606_23735
