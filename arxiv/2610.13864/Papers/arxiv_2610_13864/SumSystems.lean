module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin N. Huxley, Matthew C. Lettington,
   Karl Michael Schmidt, "On Divisor Function Polynomials and Dirichlet Series",
   arXiv:2610.13864 (v1), https://arxiv.org/abs/2610.13864. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minkowski Sum Systems and Vaidya–Long–de Bruijn Block Division

This module formalizes unconstrained and non-trivial $m$-part Minkowski sum systems and proves the
two-set Vaidya–Long–de Bruijn block-division theorem underlying Section 1 of Martin N. Huxley,
Matthew C. Lettington, and Karl Michael Schmidt, *On Divisor Function Polynomials and Dirichlet
Series* (`arXiv:2610.13864v1`), under standard Lean axioms.

## Main declarations

* `mem_sum_finset_iff`: membership characterization for $m$-fold Minkowski sums of finite subsets of
  $\mathbb{N}$.
* `IsUnconstrainedSumSystem`, `isUnconstrainedSumSystem_iff_unique_repr`,
  `unconstrainedSumSystems`: unconstrained $m$-part sum systems (allowing singleton parts $\{0\}$).
* `IsSumSystem`, `isSumSystem_iff_unique_repr`, `sumSystems`: non-trivial $m$-part sum systems
  ($|A_j| \ge 2$).
* `exists_block_division_of_sum_eq_range`: two-set Vaidya–Long–de Bruijn block-division theorem.

## Source correspondence

* `DIVGEN_AAS.tex` (`arXiv:2610.13864v1`), Section 1:
  `mem_sum_finset_iff`, `IsUnconstrainedSumSystem`, `isUnconstrainedSumSystem_iff_unique_repr`,
  `unconstrainedSumSystems`, `IsSumSystem`, `isSumSystem_iff_unique_repr`, `sumSystems`,
  `exists_block_division_of_sum_eq_range`.
-/

public section

namespace Papers.arxiv_2610_13864

open Finset Nat
open scoped Pointwise

/-- Membership in an $m$-fold Minkowski sum of finite subsets of $\mathbb{N}$: an integer $x$
belongs to $\sum_j A_j$ if and only if $x = \sum_j a_j$ for some tuple $a_j \in A_j$. -/
theorem mem_sum_finset_iff {m : ℕ} (A : Fin m → Finset ℕ) (x : ℕ) :
    x ∈ ∑ j, A j ↔ ∃ a : Fin m → ℕ, (∀ j, a j ∈ A j) ∧ ∑ j, a j = x := by
  rw [← Finset.mem_coe, Finset.coe_sum, Set.mem_fintype_sum]
  simp only [Finset.mem_coe, exists_prop]

private lemma image_sum_piFinset {m : ℕ} (A : Fin m → Finset ℕ) :
    (Fintype.piFinset A).image (fun a ↦ ∑ j, a j) = ∑ j, A j := by
  ext x
  rw [mem_image, mem_sum_finset_iff]
  simp only [Fintype.mem_piFinset]

/-- An unconstrained $m$-part sum system for $n$ is an $m$-tuple of finite subsets
$A_0, \dots, A_{m-1} \subseteq \mathbb{N}$ whose Minkowski sum equals $\{0, \dots, n - 1\}$ and
whose cardinalities satisfy $\prod_j |A_j| = n$ (allowing singleton parts $\{0\}$). -/
def IsUnconstrainedSumSystem (m n : ℕ) (A : Fin m → Finset ℕ) : Prop :=
  ∑ j, A j = Finset.range n ∧ ∏ j, #(A j) = n

/-- Definitional unfolding of `IsUnconstrainedSumSystem`. -/
theorem isUnconstrainedSumSystem_def (m n : ℕ) (A : Fin m → Finset ℕ) :
    IsUnconstrainedSumSystem m n A = (∑ j, A j = Finset.range n ∧ ∏ j, #(A j) = n) := by rfl

@[simp, grind =]
theorem isUnconstrainedSumSystem_iff {m n : ℕ} {A : Fin m → Finset ℕ} :
    IsUnconstrainedSumSystem m n A ↔ ∑ j, A j = Finset.range n ∧ ∏ j, #(A j) = n := by rfl

/-- Decidability of `IsUnconstrainedSumSystem`. -/
instance instDecidableIsUnconstrainedSumSystem (m n : ℕ) (A : Fin m → Finset ℕ) :
    Decidable (IsUnconstrainedSumSystem m n A) := by
  rw [isUnconstrainedSumSystem_def]
  infer_instance

/-- Equivalence between the cardinality-product condition $\prod_j |A_j| = n$ and unique additive
representation of every $k < n$ as $\sum_j a_j$ with $a_j \in A_j$. -/
theorem isUnconstrainedSumSystem_iff_unique_repr {m n : ℕ} {A : Fin m → Finset ℕ} :
    IsUnconstrainedSumSystem m n A ↔
      ∑ j, A j = Finset.range n ∧
        ∀ k < n, ∃! a : Fin m → ℕ, (∀ j, a j ∈ A j) ∧ ∑ j, a j = k := by
  rw [isUnconstrainedSumSystem_iff]
  refine and_congr_right fun hsum ↦ ?_
  have himg : (Fintype.piFinset A).image (fun a ↦ ∑ j, a j) = Finset.range n :=
    (image_sum_piFinset A).trans hsum
  have hcard_img : #((Fintype.piFinset A).image (fun a ↦ ∑ j, a j)) = n := by
    rw [himg, card_range]
  have hiff : (∏ j, #(A j) = n) ↔
      #((Fintype.piFinset A).image (fun a ↦ ∑ j, a j)) = #(Fintype.piFinset A) := by
    rw [hcard_img, Fintype.card_piFinset, eq_comm]
  rw [hiff, card_image_iff]
  constructor
  · intro hinj k hk
    have hk_mem : k ∈ ∑ j, A j := by rwa [hsum, mem_range]
    obtain ⟨a, ha, rfl⟩ := (mem_sum_finset_iff A k).mp hk_mem
    refine ⟨a, ⟨ha, rfl⟩, fun b ⟨hb, hsum_b⟩ ↦ ?_⟩
    exact hinj (Fintype.mem_piFinset.mpr hb) (Fintype.mem_piFinset.mpr ha) hsum_b
  · intro huniq a ha b hb hab
    rw [mem_coe, Fintype.mem_piFinset] at ha hb
    have hmem : ∑ j, a j ∈ Finset.range n := by
      rw [← hsum, mem_sum_finset_iff]
      exact ⟨a, ha, rfl⟩
    obtain ⟨c, -, hc⟩ := huniq (∑ j, a j) (mem_range.mp hmem)
    exact (hc a ⟨ha, rfl⟩).trans (hc b ⟨hb, hab.symm⟩).symm

/-- In an unconstrained sum system for $n \ge 1$, every component set $A_j$ contains $0$. -/
theorem zero_mem_of_isUnconstrainedSumSystem {m n : ℕ} {A : Fin m → Finset ℕ}
    (hn : 1 ≤ n) (hA : IsUnconstrainedSumSystem m n A) (j : Fin m) : 0 ∈ A j := by
  have h0 : 0 ∈ ∑ i, A i := by
    rw [hA.1, mem_range]
    omega
  obtain ⟨a, ha, hsum⟩ := (mem_sum_finset_iff A 0).mp h0
  have haj : a j = 0 := sum_eq_zero_iff.mp hsum j (mem_univ j)
  exact haj ▸ ha j

/-- In an unconstrained sum system for $n \ge 1$, every component set satisfies
$A_j \subseteq \{0, \dots, n - 1\}$. -/
theorem subset_range_of_isUnconstrainedSumSystem {m n : ℕ} {A : Fin m → Finset ℕ}
    (hn : 1 ≤ n) (hA : IsUnconstrainedSumSystem m n A) (j : Fin m) :
    A j ⊆ Finset.range n := by
  intro x hx
  have h0 : ∀ i, 0 ∈ A i := zero_mem_of_isUnconstrainedSumSystem hn hA
  let a : Fin m → ℕ := fun i ↦ if i = j then x else 0
  have ha_mem : ∀ i, a i ∈ A i := fun i ↦ by
    rcases eq_or_ne i j with rfl | hne
    · simpa [a] using hx
    · simpa [a, hne] using h0 i
  have hsum_a : ∑ i, a i = x := by simp [a]
  have hx_mem : x ∈ ∑ i, A i := (mem_sum_finset_iff A x).mpr ⟨a, ha_mem, hsum_a⟩
  rwa [hA.1] at hx_mem

/-- At $n = 1$, the unique unconstrained $m$-part sum system has $A_j = \{0\}$ for every $j$. -/
theorem isUnconstrainedSumSystem_one_iff {m : ℕ} {A : Fin m → Finset ℕ} :
    IsUnconstrainedSumSystem m 1 A ↔ A = fun _ ↦ {0} := by
  constructor
  · intro hA
    ext j x
    simp only [mem_singleton]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ zero_mem_of_isUnconstrainedSumSystem le_rfl hA j⟩
    have hlt := mem_range.mp (subset_range_of_isUnconstrainedSumSystem le_rfl hA j hx)
    omega
  · rintro rfl
    rw [isUnconstrainedSumSystem_iff]
    refine ⟨?_, by simp⟩
    ext x
    rw [mem_sum_finset_iff, mem_range]
    simp only [mem_singleton]
    refine ⟨?_, fun hx ↦ ⟨fun _ ↦ 0, fun _ ↦ rfl, by simp; omega⟩⟩
    rintro ⟨a, ha, rfl⟩
    simp [ha]

/-- The finite set of unconstrained $m$-part sum systems for $n$ (defined as $\emptyset$ at $n = 0$,
since for $m \ge 1$ setting one factor empty and another arbitrary would give infinitely many
tuples with empty sum). -/
def unconstrainedSumSystems (m n : ℕ) : Finset (Fin m → Finset ℕ) :=
  if n = 0 then ∅ else
    (Fintype.piFinset fun _ : Fin m ↦ (Finset.range n).powerset).filter
      (IsUnconstrainedSumSystem m n)

/-- Definitional unfolding of `unconstrainedSumSystems`. -/
theorem unconstrainedSumSystems_def (m n : ℕ) :
    unconstrainedSumSystems m n =
      if n = 0 then ∅ else
        (Fintype.piFinset fun _ : Fin m ↦ (Finset.range n).powerset).filter
          (IsUnconstrainedSumSystem m n) := by rfl

@[simp]
theorem unconstrainedSumSystems_zero (m : ℕ) : unconstrainedSumSystems m 0 = ∅ := by rfl

@[simp, grind =]
theorem mem_unconstrainedSumSystems_iff {m n : ℕ} (hn : 1 ≤ n) {A : Fin m → Finset ℕ} :
    A ∈ unconstrainedSumSystems m n ↔ IsUnconstrainedSumSystem m n A := by
  have hn0 : n ≠ 0 := by omega
  rw [unconstrainedSumSystems_def, ite_eq_right hn0, mem_filter, Fintype.mem_piFinset]
  simp only [mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨subset_range_of_isUnconstrainedSumSystem hn h, h⟩⟩

/-- A non-trivial $m$-part sum system for $n$ is an $m$-tuple of finite subsets
$A_0, \dots, A_{m-1} \subseteq \mathbb{N}$ with $|A_j| \ge 2$ for every $j$, Minkowski sum
$\sum_j A_j = \{0, \dots, n - 1\}$, and $\prod_j |A_j| = n$. -/
def IsSumSystem (m n : ℕ) (A : Fin m → Finset ℕ) : Prop :=
  (∀ j, 2 ≤ #(A j)) ∧ ∑ j, A j = Finset.range n ∧ ∏ j, #(A j) = n

/-- Definitional unfolding of `IsSumSystem`. -/
theorem isSumSystem_def (m n : ℕ) (A : Fin m → Finset ℕ) :
    IsSumSystem m n A =
      ((∀ j, 2 ≤ #(A j)) ∧ ∑ j, A j = Finset.range n ∧ ∏ j, #(A j) = n) := by rfl

@[simp, grind =]
theorem isSumSystem_iff {m n : ℕ} {A : Fin m → Finset ℕ} :
    IsSumSystem m n A ↔ (∀ j, 2 ≤ #(A j)) ∧ ∑ j, A j = Finset.range n ∧ ∏ j, #(A j) = n := by rfl

/-- Equivalence between `IsSumSystem` and unique additive representation with non-trivial
component sets ($|A_j| \ge 2$). -/
theorem isSumSystem_iff_unique_repr {m n : ℕ} {A : Fin m → Finset ℕ} :
    IsSumSystem m n A ↔
      (∀ j, 2 ≤ #(A j)) ∧ ∑ j, A j = Finset.range n ∧
        ∀ k < n, ∃! a : Fin m → ℕ, (∀ j, a j ∈ A j) ∧ ∑ j, a j = k := by
  rw [isSumSystem_iff, ← isUnconstrainedSumSystem_iff, isUnconstrainedSumSystem_iff_unique_repr]

/-- The finite set of non-trivial $m$-part sum systems for $n$. -/
def sumSystems (m n : ℕ) : Finset (Fin m → Finset ℕ) :=
  (unconstrainedSumSystems m n).filter (fun A ↦ ∀ j, 2 ≤ #(A j))

/-- Definitional unfolding of `sumSystems`. -/
theorem sumSystems_def (m n : ℕ) :
    sumSystems m n = (unconstrainedSumSystems m n).filter (fun A ↦ ∀ j, 2 ≤ #(A j)) := by rfl

@[simp, grind =]
theorem mem_sumSystems_iff {m n : ℕ} {A : Fin m → Finset ℕ} :
    A ∈ sumSystems m n ↔ IsSumSystem m n A := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [sumSystems_def, unconstrainedSumSystems_zero, filter_empty, notMem_empty,
      isSumSystem_iff, false_iff]
    rintro ⟨h2, -, hprod⟩
    have hpos : 0 < ∏ j, #(A j) := prod_pos fun j _ ↦ by have := h2 j; omega
    omega
  · rw [sumSystems_def, mem_filter,
      mem_unconstrainedSumSystems_iff (Nat.one_le_iff_ne_zero.mpr hn0),
      isUnconstrainedSumSystem_iff, isSumSystem_iff, and_comm]

@[simp]
theorem sumSystems_zero_right (m : ℕ) : sumSystems m 0 = ∅ := by
  rw [sumSystems_def, unconstrainedSumSystems_zero, filter_empty]

/-! ### Two-set Vaidya–Long–de Bruijn block-division theorem -/

section TwoSetBlockDivision

private lemma image_add_product (U V : Finset ℕ) :
    (U ×ˢ V).image (fun p ↦ p.1 + p.2) = U + V := by
  ext x
  rw [Finset.mem_image, Finset.mem_add]
  simp only [Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, hab⟩ ↦ ⟨a, ha, b, hb, hab⟩,
    fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨a, b, ⟨ha, hb⟩, hab⟩⟩

private lemma injOn_add_range_mul_image {g : ℕ} (S : Finset ℕ) :
    Set.InjOn (fun p : ℕ × ℕ ↦ p.1 + p.2) ↑(Finset.range g ×ˢ S.image (g * ·)) := by
  rintro ⟨r₁, w₁⟩ hp₁ ⟨r₂, w₂⟩ hp₂ heq
  rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
  simp only [Finset.mem_range, Finset.mem_image] at hp₁ hp₂
  obtain ⟨hr₁, q₁, -, rfl⟩ := hp₁
  obtain ⟨hr₂, q₂, -, rfl⟩ := hp₂
  dsimp only at heq
  have hmod : (r₁ + g * q₁) % g = (r₂ + g * q₂) % g := congrArg (· % g) heq
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hmod
  subst hmod
  exact Prod.ext rfl (add_left_cancel heq)

private lemma unique_add_of_sum_eq_range {n : ℕ} {U V : Finset ℕ}
    (hsum : U + V = Finset.range n) (hcard : #U * #V = n)
    {u₁ v₁ u₂ v₂ : ℕ} (hu₁ : u₁ ∈ U) (hv₁ : v₁ ∈ V) (hu₂ : u₂ ∈ U) (hv₂ : v₂ ∈ V)
    (heq : u₁ + v₁ = u₂ + v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have hcard_img : #((U ×ˢ V).image (fun p ↦ p.1 + p.2)) = #(U ×ˢ V) := by
    rw [image_add_product, hsum, Finset.card_range, Finset.card_product, hcard]
  exact Prod.mk.inj <| (Finset.card_image_iff.mp hcard_img)
    (Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hu₁, hv₁⟩))
    (Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hu₂, hv₂⟩)) heq

private lemma zero_mem_left_of_sum_eq_range {n : ℕ} (hn : 1 ≤ n) {U V : Finset ℕ}
    (hsum : U + V = Finset.range n) : 0 ∈ U := by
  have h0 : 0 ∈ U + V := by rw [hsum, Finset.mem_range]; omega
  obtain ⟨u, hu, v, _, huv⟩ := Finset.mem_add.mp h0
  exact (show u = 0 by omega) ▸ hu

private lemma zero_mem_right_of_sum_eq_range {n : ℕ} (hn : 1 ≤ n) {U V : Finset ℕ}
    (hsum : U + V = Finset.range n) : 0 ∈ V := by
  have h0 : 0 ∈ U + V := by rw [hsum, Finset.mem_range]; omega
  obtain ⟨u, _, v, hv, huv⟩ := Finset.mem_add.mp h0
  exact (show v = 0 by omega) ▸ hv

private lemma erase_zero_nonempty_of_two_le_card {V : Finset ℕ} (hV : 2 ≤ #V) :
    (V.erase 0).Nonempty := by
  rw [← Finset.card_pos]
  by_cases h0 : 0 ∈ V
  · have := Finset.card_erase_of_mem h0; omega
  · rw [Finset.erase_eq_of_notMem h0]; omega

private def minPosElem (V : Finset ℕ) (hV : 2 ≤ #V) : ℕ :=
  (V.erase 0).min' (erase_zero_nonempty_of_two_le_card hV)

private lemma minPosElem_mem {V : Finset ℕ} (hV : 2 ≤ #V) : minPosElem V hV ∈ V :=
  Finset.mem_of_mem_erase (Finset.min'_mem _ _)

private lemma minPosElem_pos {V : Finset ℕ} (hV : 2 ≤ #V) : 0 < minPosElem V hV :=
  Nat.pos_of_ne_zero (Finset.ne_of_mem_erase (Finset.min'_mem _ _))

private lemma le_of_mem_pos {V : Finset ℕ} (hV : 2 ≤ #V) {v : ℕ} (hv : v ∈ V) (hv0 : 0 < v) :
    minPosElem V hV ≤ v :=
  Finset.min'_le _ v (Finset.mem_erase.mpr ⟨by omega, hv⟩)

private lemma two_set_block_invariant {n : ℕ} {U V : Finset ℕ}
    (hsum : U + V = Finset.range n) (hcard : #U * #V = n) (h1U : 1 ∈ U) (hV2 : 2 ≤ #V) :
    let g := minPosElem V hV2
    2 ≤ g ∧ g < n ∧
      ∀ q : ℕ, q * g < n →
        (∀ r < g, q * g + r < n) ∧
        ((∀ r < g, q * g + r ∉ U) ∨ (∀ r < g, q * g + r ∈ U)) ∧
        (∀ s, 1 ≤ s → s < g → q * g + s ∉ V) := by
  set g := minPosElem V hV2
  have hg_mem : g ∈ V := minPosElem_mem hV2
  have hg_pos : 0 < g := minPosElem_pos hV2
  have hn1 : 1 ≤ n := by
    have h1mem : 1 + g ∈ U + V := Finset.add_mem_add h1U hg_mem
    rw [hsum, Finset.mem_range] at h1mem; omega
  have h0U : 0 ∈ U := zero_mem_left_of_sum_eq_range hn1 hsum
  have h0V : 0 ∈ V := zero_mem_right_of_sum_eq_range hn1 hsum
  have hg_lt_n : g < n := by
    have : 0 + g ∈ U + V := Finset.add_mem_add h0U hg_mem
    rw [hsum, Finset.mem_range] at this; omega
  have hg2 : 2 ≤ g := by
    by_contra! hlt
    have hg1 : g = 1 := by omega
    have hcol := unique_add_of_sum_eq_range hsum hcard h1U h0V h0U (hg1 ▸ hg_mem) (by omega)
    omega
  have hrange_sub_U : ∀ r < g, r ∈ U := fun r hr ↦ by
    have hrmem : r ∈ U + V := by rw [hsum, Finset.mem_range]; omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.mem_add.mp hrmem
    rcases eq_or_ne v 0 with rfl | hv0
    · simpa using huv ▸ hu
    · have := le_of_mem_pos hV2 hv (Nat.pos_of_ne_zero hv0); omega
  refine ⟨hg2, hg_lt_n, fun q ↦ Nat.strong_induction_on q fun q ih hqg ↦ ?_⟩
  rcases eq_or_ne q 0 with rfl | hq0
  · refine ⟨fun r hr ↦ by simpa using lt_trans hr hg_lt_n,
      Or.inr fun r hr ↦ by simpa using hrange_sub_U r hr, fun s hs1 hsg hsV ↦ ?_⟩
    have := le_of_mem_pos hV2 hsV (by omega)
    simp only [zero_mul, zero_add] at this; omega
  · have hq1 : 1 ≤ q := by omega
    obtain ⟨u₀, hu₀, v₀, hv₀, hu₀v₀⟩ := Finset.mem_add.mp (by rwa [hsum, Finset.mem_range] :
      q * g ∈ U + V)
    rcases eq_or_lt_of_le (show v₀ ≤ q * g by omega) with rfl | hv₀_lt
    · have hlt_all : ∀ r < g, q * g + r < n := fun r hr ↦ by
        have : r + q * g ∈ U + V := Finset.add_mem_add (hrange_sub_U r hr) hv₀
        rw [hsum, Finset.mem_range] at this; omega
      refine ⟨hlt_all, Or.inl fun r hr hU_r ↦ ?_, fun s hs1 hsg hV_s ↦ ?_⟩
      · have hcol := unique_add_of_sum_eq_range hsum hcard hU_r h0V (hrange_sub_U r hr) hv₀
          (by omega)
        have : g ≤ q * g := Nat.le_mul_of_pos_left g hq1; omega
      · have hcol := unique_add_of_sum_eq_range hsum hcard h0U hV_s (hrange_sub_U s hsg) hv₀
          (by omega)
        omega
    · set q' := v₀ / g; set s' := v₀ % g
      have hv₀_div : q' * g + s' = v₀ := by rw [mul_comm]; exact Nat.div_add_mod v₀ g
      have hs'_lt : s' < g := Nat.mod_lt v₀ hg_pos
      have hq'_lt : q' < q := by
        by_contra! hge; have := Nat.mul_le_mul_right g hge; omega
      have hq'g_lt : q' * g < n := lt_trans (lt_of_le_of_lt (by omega) hv₀_lt) hqg
      have hs'_zero : s' = 0 := by
        by_contra hs'_ne
        exact (ih q' hq'_lt hq'g_lt).2.2 s' (by omega) hs'_lt (hv₀_div.symm ▸ hv₀)
      have hv₀_eq : v₀ = q' * g := by omega
      set q'' := q - q'
      have hq''_pos : 1 ≤ q'' := by omega
      have hq''_add : q'' + q' = q := Nat.sub_add_cancel (le_of_lt hq'_lt)
      have hu₀_eq : u₀ = q'' * g := by
        have : q'' * g + q' * g = q * g := by rw [← add_mul, hq''_add]
        omega
      have hq''g_U : q'' * g ∈ U := hu₀_eq ▸ hu₀
      rcases eq_or_ne q' 0 with hq'0 | hq'0
      · have hqg_U : q * g ∈ U := (show q'' = q by omega) ▸ hq''g_U
        have hlt_all : ∀ r < g, q * g + r < n := fun r hr ↦ by
          have : q * g + g ∈ U + V := Finset.add_mem_add hqg_U hg_mem
          rw [hsum, Finset.mem_range] at this; omega
        have hV_disj : ∀ s < g, q * g + s ∉ V := fun s hs hV_s ↦ by
          rcases eq_or_ne s 0 with rfl | hs0
          · simp only [add_zero] at hV_s
            have hcol := unique_add_of_sum_eq_range hsum hcard hqg_U h0V h0U hV_s (by omega)
            have : g ≤ q * g := Nat.le_mul_of_pos_left g hq1; omega
          · have hcol := unique_add_of_sum_eq_range hsum hcard
              (hrange_sub_U (g - s) (by omega)) hV_s hqg_U hg_mem (by omega)
            have : g ≤ q * g := Nat.le_mul_of_pos_left g hq1; omega
        refine ⟨hlt_all, Or.inr fun r hr ↦ ?_, fun s _ hsg ↦ hV_disj s hsg⟩
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.mem_add.mp (show q * g + r ∈ U + V by
          rw [hsum, Finset.mem_range]; exact hlt_all r hr)
        have hv_lt : v < q * g := by
          by_contra! hge
          exact hV_disj (v - q * g) (by omega) (by rwa [Nat.add_sub_of_le hge])
        set q₁ := v / g; set s₁ := v % g
        have hv_div : q₁ * g + s₁ = v := by rw [mul_comm]; exact Nat.div_add_mod v g
        have hs₁_lt : s₁ < g := Nat.mod_lt v hg_pos
        have hq₁_lt : q₁ < q := by
          by_contra! hge; have := Nat.mul_le_mul_right g hge; omega
        have hs₁_zero : s₁ = 0 := by
          by_contra hs₁_ne
          exact (ih q₁ hq₁_lt (lt_trans (lt_of_le_of_lt (by omega) hv_lt) hqg)).2.2
            s₁ (by omega) hs₁_lt (hv_div.symm ▸ hv)
        have hv_eq : v = q₁ * g := by omega
        rcases eq_or_ne q₁ 0 with hq₁0 | hq₁0
        · have hv0 : v = 0 := by simp [hv_eq, hq₁0]
          exact (show u = q * g + r by omega) ▸ hu
        · set q₂ := q - q₁
          have hq₂_lt : q₂ < q := Nat.sub_lt (by omega) (Nat.pos_of_ne_zero hq₁0)
          have hq₂_add : q₂ + q₁ = q := Nat.sub_add_cancel (le_of_lt hq₁_lt)
          have hu_eq : u = q₂ * g + r := by
            have : (q₂ * g + r) + q₁ * g = q * g + r := by
              rw [show (q₂ * g + r) + q₁ * g = (q₂ + q₁) * g + r by ring, hq₂_add]
            omega
          have hq₂g_lt : q₂ * g < n := by
            have := Nat.mul_le_mul_right g (Nat.sub_le q q₁); omega
          rcases (ih q₂ hq₂_lt hq₂g_lt).2.1 with hnoU | hallU
          · exact False.elim (hnoU r hr (hu_eq ▸ hu))
          · have hq₂g_U : q₂ * g ∈ U := by simpa using hallU 0 hg_pos
            have hcol := unique_add_of_sum_eq_range hsum hcard hq₂g_U (hv_eq ▸ hv) hqg_U h0V
              (by rw [← add_mul, hq₂_add, add_zero])
            have := Nat.le_mul_of_pos_left g (Nat.pos_of_ne_zero hq₁0); omega
      · have hq''_lt : q'' < q := Nat.sub_lt (by omega) (Nat.pos_of_ne_zero hq'0)
        have hq''g_lt : q'' * g < n := by
          have := (Nat.mul_lt_mul_right hg_pos).mpr hq''_lt; omega
        have hallU'' : ∀ r < g, q'' * g + r ∈ U := by
          rcases (ih q'' hq''_lt hq''g_lt).2.1 with hnoU | hallU
          · exact False.elim (hnoU 0 hg_pos (by simpa using hq''g_U))
          · exact hallU
        have hq'g_V : q' * g ∈ V := hv₀_eq ▸ hv₀
        have hlt_all : ∀ r < g, q * g + r < n := fun r hr ↦ by
          have hmem : (q'' * g + r) + q' * g ∈ U + V := Finset.add_mem_add (hallU'' r hr) hq'g_V
          rwa [show (q'' * g + r) + q' * g = (q'' + q') * g + r by ring, hq''_add, hsum,
            Finset.mem_range] at hmem
        refine ⟨hlt_all, Or.inl fun r hr hU_r ↦ ?_, fun s _ hsg hV_s ↦ ?_⟩
        · have hcol := unique_add_of_sum_eq_range hsum hcard hU_r h0V (hallU'' r hr) hq'g_V
            (by rw [add_zero, ← hq''_add]; ring)
          have := Nat.le_mul_of_pos_left g (Nat.pos_of_ne_zero hq'0); omega
        · have hcol := unique_add_of_sum_eq_range hsum hcard h0U hV_s (hallU'' s hsg) hq'g_V
            (by rw [zero_add, ← hq''_add]; ring)
          have := Nat.le_mul_of_pos_left g hq''_pos; omega

/-- **Vaidya–Long–de Bruijn two-set block-division theorem**: if finite sets
$U, V \subseteq \mathbb{N}$ satisfy $U + V = \{0, \dots, n - 1\}$, $|U|\,|V| = n$, $1 \in U$, and
$|V| \ge 2$, then the least positive element $g$ of $V$ satisfies $2 \le g$, $g < n$, and
$g \mid n$; moreover every element of $V$ is divisible by $g$, and setting
$U' = \{u / g \mid u \in U,\, g \mid u\}$ and $V' = \{v / g \mid v \in V\}$ yields
$V = g \cdot V'$, $U = \{0, \dots, g - 1\} + g \cdot U'$, $|U| = g\,|U'|$, $1 \notin U'$,
$U' + V' = \{0, \dots, n / g - 1\}$, and $|U'|\,|V'| = n / g$. -/
theorem exists_block_division_of_sum_eq_range {n : ℕ} {U V : Finset ℕ}
    (hsum : U + V = Finset.range n) (hcard : #U * #V = n) (h1U : 1 ∈ U) (hV2 : 2 ≤ #V) :
    ∃ g : ℕ, 2 ≤ g ∧ g < n ∧ g ∣ n ∧
      (∀ v ∈ V, g ∣ v) ∧
      let U' := (U.filter (g ∣ ·)).image (· / g)
      let V' := V.image (· / g)
      V = V'.image (g * ·) ∧
      U = Finset.range g + U'.image (g * ·) ∧
      #U = g * #U' ∧ #V' = #V ∧ 1 ∉ U' ∧
      U' + V' = Finset.range (n / g) ∧ #U' * #V' = n / g := by
  have hinv_all := two_set_block_invariant hsum hcard h1U hV2
  set g := minPosElem V hV2
  obtain ⟨hg2, hg_lt_n, hinv⟩ := hinv_all
  have hg_pos : 0 < g := by omega
  have hg_mem : g ∈ V := minPosElem_mem hV2
  have h0U : 0 ∈ U := zero_mem_left_of_sum_eq_range (by omega) hsum
  have h0V : 0 ∈ V := zero_mem_right_of_sum_eq_range (by omega) hsum
  have hdvd_n : g ∣ n := by
    set q_last := (n - 1) / g
    have hqlast_lt : q_last * g < n := by
      have hle : q_last * g ≤ n - 1 := by rw [mul_comm]; exact Nat.mul_div_le (n - 1) g
      omega
    have htop : q_last * g + (g - 1) < n := (hinv q_last hqlast_lt).1 (g - 1) (by omega)
    have hdiv_mod : q_last * g + (n - 1) % g = n - 1 := by
      rw [mul_comm]; exact Nat.div_add_mod (n - 1) g
    have hmod_lt : (n - 1) % g < g := Nat.mod_lt (n - 1) hg_pos
    have hmod_eq : (n - 1) % g = g - 1 := by omega
    refine ⟨q_last + 1, ?_⟩
    calc n = (n - 1) + 1 := by omega
      _ = q_last * g + (g - 1) + 1 := by rw [← hdiv_mod, hmod_eq]
      _ = q_last * g + g := by omega
      _ = g * (q_last + 1) := by ring
  have hsub_U : U ⊆ Finset.range n := fun u hu ↦ by
    simpa [hsum] using Finset.add_mem_add hu h0V
  have hsub_V : V ⊆ Finset.range n := fun v hv ↦ by
    simpa [hsum] using Finset.add_mem_add h0U hv
  have hdvd_V : ∀ v ∈ V, g ∣ v := fun v hv ↦ by
    have hv_lt : v < n := Finset.mem_range.mp (hsub_V hv)
    set q := v / g; set s := v % g
    have hv_div : q * g + s = v := by rw [mul_comm]; exact Nat.div_add_mod v g
    have hs_lt : s < g := Nat.mod_lt v hg_pos
    rcases eq_or_ne s 0 with hs0 | hs0
    · exact Nat.dvd_of_mod_eq_zero hs0
    · exact False.elim ((hinv q (by omega)).2.2 s (by omega) hs_lt (hv_div.symm ▸ hv))
  set U' := (U.filter (g ∣ ·)).image (· / g)
  set V' := V.image (· / g)
  have hV_eq : V = V'.image (g * ·) := by
    ext v; simp only [V', Finset.mem_image]
    exact ⟨fun hv ↦ ⟨v / g, ⟨v, hv, rfl⟩, Nat.mul_div_cancel' (hdvd_V v hv)⟩,
      by rintro ⟨_, ⟨v₀, hv₀, rfl⟩, rfl⟩; rwa [Nat.mul_div_cancel' (hdvd_V v₀ hv₀)]⟩
  have hcard_V' : #V' = #V := by
    refine Finset.card_image_of_injOn fun v₁ hv₁ v₂ hv₂ heq ↦ ?_
    rw [Finset.mem_coe] at hv₁ hv₂
    rw [← Nat.mul_div_cancel' (hdvd_V v₁ hv₁), heq, Nat.mul_div_cancel' (hdvd_V v₂ hv₂)]
  have hU_eq : U = Finset.range g + U'.image (g * ·) := by
    ext u; rw [Finset.mem_add]
    simp only [U', Finset.mem_range, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hu
      have hu_lt : u < n := Finset.mem_range.mp (hsub_U hu)
      set q := u / g; set r := u % g
      have hu_div : q * g + r = u := by rw [mul_comm]; exact Nat.div_add_mod u g
      have hr_lt : r < g := Nat.mod_lt u hg_pos
      have hallU : ∀ r' < g, q * g + r' ∈ U := by
        rcases (hinv q (by omega)).2.1 with hnoU | hallU
        · exact False.elim (hnoU r hr_lt (hu_div.symm ▸ hu))
        · exact hallU
      have hqg_U : q * g ∈ U := by simpa using hallU 0 hg_pos
      refine ⟨r, hr_lt, g * q, ⟨q, ⟨q * g, ⟨hqg_U, ⟨q, mul_comm q g⟩⟩,
        Nat.mul_div_cancel q hg_pos⟩, rfl⟩, by linarith⟩
    · rintro ⟨r, hr_lt, w, ⟨q, ⟨u₀, ⟨hu₀, hdvd₀⟩, rfl⟩, rfl⟩, rfl⟩
      have hmul₀ : g * (u₀ / g) = u₀ := Nat.mul_div_cancel' hdvd₀
      rw [hmul₀]
      have hu₀_lt : u₀ < n := Finset.mem_range.mp (hsub_U hu₀)
      set q₀ := u₀ / g
      have hq₀g_eq : q₀ * g = u₀ := by rw [mul_comm]; exact hmul₀
      rcases (hinv q₀ (hq₀g_eq.symm ▸ hu₀_lt)).2.1 with hnoU | hallU
      · exact False.elim (hnoU 0 hg_pos (by rw [add_zero, hq₀g_eq]; exact hu₀))
      · have := hallU r hr_lt; rwa [hq₀g_eq, add_comm] at this
  have hcard_U'_img : #(U'.image (g * ·)) = #U' :=
    Finset.card_image_of_injective U' (mul_right_injective₀ (by omega))
  have hcard_U : #U = g * #U' := by
    calc #U = #((Finset.range g ×ˢ U'.image (g * ·)).image (fun p ↦ p.1 + p.2)) := by
          rw [image_add_product, ← hU_eq]
      _ = #(Finset.range g ×ˢ U'.image (g * ·)) :=
          Finset.card_image_of_injOn (injOn_add_range_mul_image U')
      _ = g * #U' := by rw [Finset.card_product, Finset.card_range, hcard_U'_img]
  have h1_notMem_U' : 1 ∉ U' := by
    simp only [U', Finset.mem_image, Finset.mem_filter]
    rintro ⟨u, ⟨hu, hdvd⟩, hdiv⟩
    have hu_eq : u = g := by
      have hmul : g * (u / g) = u := Nat.mul_div_cancel' hdvd
      rw [hdiv, mul_one] at hmul; exact hmul.symm
    have hcol := unique_add_of_sum_eq_range hsum hcard (hu_eq ▸ hu) h0V h0U hg_mem (by omega)
    omega
  have hcard_prod' : #U' * #V' = n / g := by
    refine Nat.eq_of_mul_eq_mul_left hg_pos ?_
    calc g * (#U' * #V') = (g * #U') * #V' := by ring
      _ = #U * #V := by rw [← hcard_U, hcard_V']
      _ = g * (n / g) := by rw [hcard, Nat.mul_div_cancel' hdvd_n]
  have hsum' : U' + V' = Finset.range (n / g) := by
    ext k; rw [Finset.mem_add, Finset.mem_range]
    constructor
    · rintro ⟨u', hu', v', hv', rfl⟩
      simp only [U', V', Finset.mem_image, Finset.mem_filter] at hu' hv'
      obtain ⟨u, ⟨hu, hdvd_u⟩, rfl⟩ := hu'
      obtain ⟨v, hv, rfl⟩ := hv'
      have huv_lt : u + v < n := by
        simpa [hsum] using Finset.add_mem_add hu hv
      have huv_eq : g * (u / g + v / g) = u + v := by
        rw [mul_add, Nat.mul_div_cancel' hdvd_u, Nat.mul_div_cancel' (hdvd_V v hv)]
      have hn_eq : g * (n / g) = n := Nat.mul_div_cancel' hdvd_n
      exact (Nat.mul_lt_mul_left hg_pos).mp (by omega)
    · intro hk
      have hgk_lt : g * k < n := by
        have hn_eq : g * (n / g) = n := Nat.mul_div_cancel' hdvd_n
        have := (Nat.mul_lt_mul_left hg_pos).mpr hk; omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.mem_add.mp (by rwa [hsum, Finset.mem_range] :
        g * k ∈ U + V)
      have hdvd_v : g ∣ v := hdvd_V v hv
      have hdvd_u : g ∣ u := (Nat.dvd_add_left hdvd_v).mp (huv.symm ▸ dvd_mul_right g k)
      refine ⟨u / g, Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hdvd_u⟩, rfl⟩,
        v / g, Finset.mem_image_of_mem _ hv, Nat.eq_of_mul_eq_mul_left hg_pos ?_⟩
      rw [mul_add, Nat.mul_div_cancel' hdvd_u, Nat.mul_div_cancel' hdvd_v, huv]
  exact ⟨g, hg2, hg_lt_n, hdvd_n, hdvd_V, hV_eq, hU_eq, hcard_U, hcard_V', h1_notMem_U',
    hsum', hcard_prod'⟩

end TwoSetBlockDivision


end Papers.arxiv_2610_13864
