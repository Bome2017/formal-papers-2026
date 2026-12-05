module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Boon Suan Ho,
"A 4AP-free permutation of the positive integers", arXiv:2609.12780 (v1),
https://arxiv.org/abs/2609.12780v1. Original paper copyright (c) 2026 Boon Suan Ho,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2609_12780/README.md.
-/

public import Mathlib.Data.List.Defs
public import Mathlib.Data.PNat.Defs
public import Mathlib.Order.Fin.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Subperm

/-!
# Arithmetic-Progression-Free Orders, Prefix Completions, and Permutations

This file develops the order-theoretic and permutation infrastructure underlying the
construction of a 4AP-free permutation of the positive integers:

1. **3AP-free and 4AP-free binary relations on `ℕ`**: predicates `Nat.IsThreeAPFreeOrder` and
   `Nat.IsFourAPFreeOrder` ruling out monotone three-term and four-term arithmetic progressions
   with nonzero integer common difference, together with reversal (`flip`) symmetry and
   invariance under nonconstant affine and parity pullbacks (`x ↦ m * x + c`, `x ↦ 2 * x`,
   `x ↦ 2 * x + 1`).
2. **Word-prefix completion orders**: `Nat.orderCompletionLt baseLt P`, which places the finite
   word `P` first according to first-occurrence position (`List.idxOf`), precedes all remaining
   natural numbers by `P`, and orders elements outside `P` by `baseLt`. We establish strict
   total order preservation on duplicate-free prefixes, initial-segment closure, prefix
   stability, and block-splicing order relations.
3. **4AP-free permutations of `ℕ` and `ℕ+` and computable prefix-chain limits**: predicates
   `Equiv.Perm.IsFourAPFreeNat` and `Equiv.Perm.IsFourAPFreePNat`, equivalence with avoidance
   of four-term arithmetic-progression subsequences indexed by strictly monotone maps
   `Fin 4 → ℕ+`, the shift conjugacy `Equiv.Perm.liftPNat` via `Nat.succPNatEquiv : ℕ ≃ ℕ+`,
   and the computable permutation constructor `Nat.permOfPrefixChain` turning an exhausting
   chain of safe duplicate-free prefixes into a 4AP-free permutation of `ℕ`.

## Main declarations

* `Nat.IsThreeAPFreeOrder`, `Nat.IsFourAPFreeOrder`: 3AP-freeness and 4AP-freeness of binary
  relations on `ℕ`.
* `Nat.IsThreeAPFreeOrder.isFourAPFreeOrder`, `Nat.isThreeAPFreeOrder_flip_iff`,
  `Nat.isFourAPFreeOrder_flip_iff`: monotonicity in progression length and order-reversal
  invariance.
* `Nat.IsFourAPFreeOrder.of_affine_iff`, `Nat.IsFourAPFreeOrder.of_two_mul_iff`,
  `Nat.IsFourAPFreeOrder.of_two_mul_add_one_iff`: pullback invariance along affine maps and
  even/odd rescalings.
* `Nat.orderCompletionLt`, `Nat.isStrictTotalOrder_orderCompletionLt`: word-prefix completion
  of a base order on `ℕ` and strict total order structure on duplicate-free words.
* `Nat.mem_of_orderCompletionLt_of_mem`, `Nat.orderCompletionLt_prefix_iff_of_mem_left`,
  `Nat.mem_and_orderCompletionLt_of_prefix_of_mem_right`,
  `Nat.orderCompletionLt_middle_of_append`: initial-segment, prefix-extension, and spliced-block
  properties of `Nat.orderCompletionLt`.
* `Equiv.Perm.IsFourAPFreeNat`, `Equiv.Perm.IsFourAPFreePNat`,
  `Equiv.Perm.isFourAPFreePNat_iff_strictMono`: 4AP-freeness of permutations of `ℕ` and `ℕ+`.
* `Nat.succPNatEquiv`, `Equiv.Perm.liftPNat`, `Equiv.Perm.isFourAPFreePNat_liftPNat_iff`:
  translation between permutations of `ℕ` and `ℕ+` by adding `1`.
* `Nat.lt_length_of_prefixChain`, `Nat.permOfPrefixChain`,
  `Nat.permOfPrefixChain_eq_getElem_of_lt`, `Nat.isFourAPFreeNat_permOfPrefixChain`: computable
  limit permutation of an exhausting duplicate-free prefix chain and transfer of 4AP-freeness.

## Source correspondence

* Main theorem statement and reduction from `ℕ+` to `ℕ` (`4ap.tex`, lines 71–80):
  `Equiv.Perm.IsFourAPFreePNat`, `Equiv.Perm.IsFourAPFreeNat`,
  `Equiv.Perm.isFourAPFreePNat_iff_strictMono`, `Nat.succPNatEquiv`, `Equiv.Perm.liftPNat`,
  `Equiv.Perm.isFourAPFreePNat_liftPNat_iff`.
* 4AP-free linear orders, 3AP-freeness of duals, and parity/affine restriction invariance
  (`4ap.tex`, lines 82–84, 114–115, 177–189, 254–260): `Nat.IsThreeAPFreeOrder`,
  `Nat.IsFourAPFreeOrder`, `Nat.isThreeAPFreeOrder_flip_iff`, `Nat.isFourAPFreeOrder_flip_iff`,
  `Nat.IsFourAPFreeOrder.of_affine_iff`, `Nat.IsFourAPFreeOrder.of_two_mul_iff`,
  `Nat.IsFourAPFreeOrder.of_two_mul_add_one_iff`.
* Prefix completion $\mathcal{C}(P)$, initial-segment property, prefix stability, and spliced
  word $Q = P\,O\,E$ (`4ap.tex`, lines 123–125, 144–145, 261–267, 289–307):
  `Nat.orderCompletionLt`, `Nat.isStrictTotalOrder_orderCompletionLt`,
  `Nat.mem_of_orderCompletionLt_of_mem`, `Nat.orderCompletionLt_prefix_iff_of_mem_left`,
  `Nat.mem_and_orderCompletionLt_of_prefix_of_mem_right`,
  `Nat.orderCompletionLt_middle_of_append`.
* Union of nested safe prefixes and finite-stage computability of the $j$-th entry (`4ap.tex`,
  lines 318–331, 351–354): `Nat.lt_length_of_prefixChain`, `Nat.permOfPrefixChain`,
  `Nat.permOfPrefixChain_eq_getElem_of_lt`, `Nat.isFourAPFreeNat_permOfPrefixChain`.
-/

@[expose] public section

namespace Papers.arxiv_2609_12780

namespace Nat

/-! ### 3AP-free and 4AP-free binary relations on `ℕ` -/

/-- A binary relation `lt` on `ℕ` is 3AP-free if no three-term arithmetic progression
`(a, a + r, a + 2 * r)` in `ℕ` with nonzero integer common difference `r` satisfies
`lt a b` and `lt b c`. -/
def IsThreeAPFreeOrder (lt : ℕ → ℕ → Prop) : Prop :=
  ¬ ∃ (a b c : ℕ) (r : ℤ),
    r ≠ 0 ∧ (b : ℤ) = a + r ∧ (c : ℤ) = a + 2 * r ∧ lt a b ∧ lt b c

/-- Propositional unfolding equality for `Nat.IsThreeAPFreeOrder`. -/
theorem isThreeAPFreeOrder_def (lt : ℕ → ℕ → Prop) :
    IsThreeAPFreeOrder lt =
      ¬ ∃ (a b c : ℕ) (r : ℤ),
        r ≠ 0 ∧ (b : ℤ) = a + r ∧ (c : ℤ) = a + 2 * r ∧ lt a b ∧ lt b c :=
  rfl

@[simp, grind =]
theorem isThreeAPFreeOrder_iff (lt : ℕ → ℕ → Prop) :
    IsThreeAPFreeOrder lt ↔
      ¬ ∃ (a b c : ℕ) (r : ℤ),
        r ≠ 0 ∧ (b : ℤ) = a + r ∧ (c : ℤ) = a + 2 * r ∧ lt a b ∧ lt b c :=
  Iff.rfl

/-- A binary relation `lt` on `ℕ` is 4AP-free if no four-term arithmetic progression
`(a, a + r, a + 2 * r, a + 3 * r)` in `ℕ` with nonzero integer common difference `r`
satisfies `lt a b`, `lt b c`, and `lt c d`. -/
def IsFourAPFreeOrder (lt : ℕ → ℕ → Prop) : Prop :=
  ¬ ∃ (a b c d : ℕ) (r : ℤ),
    r ≠ 0 ∧ (b : ℤ) = a + r ∧ (c : ℤ) = a + 2 * r ∧ (d : ℤ) = a + 3 * r ∧
      lt a b ∧ lt b c ∧ lt c d

/-- Propositional unfolding equality for `Nat.IsFourAPFreeOrder`. -/
theorem isFourAPFreeOrder_def (lt : ℕ → ℕ → Prop) :
    IsFourAPFreeOrder lt =
      ¬ ∃ (a b c d : ℕ) (r : ℤ),
        r ≠ 0 ∧ (b : ℤ) = a + r ∧ (c : ℤ) = a + 2 * r ∧ (d : ℤ) = a + 3 * r ∧
          lt a b ∧ lt b c ∧ lt c d :=
  rfl

@[simp, grind =]
theorem isFourAPFreeOrder_iff (lt : ℕ → ℕ → Prop) :
    IsFourAPFreeOrder lt ↔
      ¬ ∃ (a b c d : ℕ) (r : ℤ),
        r ≠ 0 ∧ (b : ℤ) = a + r ∧ (c : ℤ) = a + 2 * r ∧ (d : ℤ) = a + 3 * r ∧
          lt a b ∧ lt b c ∧ lt c d :=
  Iff.rfl

/-- Every 3AP-free binary relation on `ℕ` is also 4AP-free. -/
theorem IsThreeAPFreeOrder.isFourAPFreeOrder {lt : ℕ → ℕ → Prop}
    (h : IsThreeAPFreeOrder lt) : IsFourAPFreeOrder lt := by
  rintro ⟨a, b, c, _, r, hr, hb, hc, _, hab, hbc, _⟩
  exact h ⟨a, b, c, r, hr, hb, hc, hab, hbc⟩

/-- Pointwise equivalent binary relations on `ℕ` preserve 3AP-freeness. -/
theorem IsThreeAPFreeOrder.congr {lt lt' : ℕ → ℕ → Prop}
    (hiff : ∀ x y, lt' x y ↔ lt x y) (h : IsThreeAPFreeOrder lt) :
    IsThreeAPFreeOrder lt' := by
  rintro ⟨a, b, c, r, hr, hb, hc, hab, hbc⟩
  exact h ⟨a, b, c, r, hr, hb, hc, (hiff a b).mp hab, (hiff b c).mp hbc⟩

/-- Pointwise equivalent binary relations on `ℕ` preserve 4AP-freeness. -/
theorem IsFourAPFreeOrder.congr {lt lt' : ℕ → ℕ → Prop}
    (hiff : ∀ x y, lt' x y ↔ lt x y) (h : IsFourAPFreeOrder lt) :
    IsFourAPFreeOrder lt' := by
  rintro ⟨a, b, c, d, r, hr, hb, hc, hd, hab, hbc, hcd⟩
  exact h ⟨a, b, c, d, r, hr, hb, hc, hd,
    (hiff a b).mp hab, (hiff b c).mp hbc, (hiff c d).mp hcd⟩

private theorem isThreeAPFreeOrder_flip {lt : ℕ → ℕ → Prop}
    (h : IsThreeAPFreeOrder lt) : IsThreeAPFreeOrder (flip lt) := by
  rintro ⟨a, b, c, r, hr, hb, hc, hab, hbc⟩
  exact h ⟨c, b, a, -r, by omega, by omega, by omega, hbc, hab⟩

/-- Reversing a binary relation on `ℕ` via `flip` preserves 3AP-freeness. -/
theorem isThreeAPFreeOrder_flip_iff {lt : ℕ → ℕ → Prop} :
    IsThreeAPFreeOrder (flip lt) ↔ IsThreeAPFreeOrder lt :=
  ⟨fun h ↦ isThreeAPFreeOrder_flip h, isThreeAPFreeOrder_flip⟩

private theorem isFourAPFreeOrder_flip {lt : ℕ → ℕ → Prop}
    (h : IsFourAPFreeOrder lt) : IsFourAPFreeOrder (flip lt) := by
  rintro ⟨a, b, c, d, r, hr, hb, hc, hd, hab, hbc, hcd⟩
  exact h ⟨d, c, b, a, -r, by omega, by omega, by omega, by omega, hcd, hbc, hab⟩

/-- Reversing a binary relation on `ℕ` via `flip` preserves 4AP-freeness. -/
theorem isFourAPFreeOrder_flip_iff {lt : ℕ → ℕ → Prop} :
    IsFourAPFreeOrder (flip lt) ↔ IsFourAPFreeOrder lt :=
  ⟨fun h ↦ isFourAPFreeOrder_flip h, isFourAPFreeOrder_flip⟩

/-- Pulling back a 4AP-free relation `lt` along a nonconstant affine map `x ↦ m * x + c`
(`m ≠ 0`) yields a 4AP-free relation. -/
theorem IsFourAPFreeOrder.of_affine_iff {lt lt' : ℕ → ℕ → Prop} {m c : ℕ} (hm : m ≠ 0)
    (hiff : ∀ x y, lt' x y ↔ lt (m * x + c) (m * y + c)) (h : IsFourAPFreeOrder lt) :
    IsFourAPFreeOrder lt' := by
  rintro ⟨x₀, x₁, x₂, x₃, r, hr, hx₁, hx₂, hx₃, h₀₁, h₁₂, h₂₃⟩
  have hmr : (m : ℤ) * r ≠ 0 := Int.mul_ne_zero (by omega) hr
  have hy₁ : ((m * x₁ + c : ℕ) : ℤ) = (m * x₀ + c : ℕ) + (m : ℤ) * r := by
    push_cast
    rw [hx₁, Int.mul_add]
    omega
  have hy₂ : ((m * x₂ + c : ℕ) : ℤ) = (m * x₀ + c : ℕ) + 2 * ((m : ℤ) * r) := by
    push_cast
    rw [hx₂, Int.mul_add, Int.mul_left_comm]
    omega
  have hy₃ : ((m * x₃ + c : ℕ) : ℤ) = (m * x₀ + c : ℕ) + 3 * ((m : ℤ) * r) := by
    push_cast
    rw [hx₃, Int.mul_add, Int.mul_left_comm]
    omega
  exact h ⟨m * x₀ + c, m * x₁ + c, m * x₂ + c, m * x₃ + c, (m : ℤ) * r,
    hmr, hy₁, hy₂, hy₃, (hiff x₀ x₁).mp h₀₁, (hiff x₁ x₂).mp h₁₂, (hiff x₂ x₃).mp h₂₃⟩

/-- Pulling back a 4AP-free relation along `x ↦ 2 * x` yields a 4AP-free relation. -/
theorem IsFourAPFreeOrder.of_two_mul_iff {lt lt' : ℕ → ℕ → Prop}
    (hiff : ∀ x y, lt' x y ↔ lt (2 * x) (2 * y)) (h : IsFourAPFreeOrder lt) :
    IsFourAPFreeOrder lt' :=
  h.of_affine_iff (m := 2) (c := 0) (by decide) (by simpa using hiff)

/-- Pulling back a 4AP-free relation along `x ↦ 2 * x + 1` yields a 4AP-free relation. -/
theorem IsFourAPFreeOrder.of_two_mul_add_one_iff {lt lt' : ℕ → ℕ → Prop}
    (hiff : ∀ x y, lt' x y ↔ lt (2 * x + 1) (2 * y + 1)) (h : IsFourAPFreeOrder lt) :
    IsFourAPFreeOrder lt' :=
  h.of_affine_iff (m := 2) (c := 1) (by decide) hiff

/-- The standard strict order `<` on `ℕ` is not 3AP-free, witnessed by `(0, 1, 2)`. -/
theorem not_isThreeAPFreeOrder_lt : ¬ IsThreeAPFreeOrder (· < ·) := fun h ↦
  h ⟨0, 1, 2, 1, by decide, by decide, by decide, by decide, by decide⟩

/-- The standard strict order `<` on `ℕ` is not 4AP-free, witnessed by `(0, 1, 2, 3)`. -/
theorem not_isFourAPFreeOrder_lt : ¬ IsFourAPFreeOrder (· < ·) := fun h ↦
  h ⟨0, 1, 2, 3, 1, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ### Word-prefix completion order -/

/-- The completion order `orderCompletionLt baseLt P` places entries of `P` first in order of
their first occurrence (`List.idxOf`), places every entry of `P` before every element outside
`P`, and orders elements outside `P` by `baseLt`. -/
def orderCompletionLt (baseLt : ℕ → ℕ → Prop) (P : List ℕ) (x y : ℕ) : Prop :=
  if x ∈ P then
    if y ∈ P then P.idxOf x < P.idxOf y else True
  else
    if y ∈ P then False else baseLt x y

/-- `orderCompletionLt baseLt P` is decidable whenever `baseLt` is decidable. -/
instance instDecidableRelOrderCompletionLt (baseLt : ℕ → ℕ → Prop) [DecidableRel baseLt]
    (P : List ℕ) : DecidableRel (orderCompletionLt baseLt P) :=
  fun x y ↦ inferInstanceAs (Decidable
    (if x ∈ P then if y ∈ P then P.idxOf x < P.idxOf y else True
    else if y ∈ P then False else baseLt x y))

/-- Propositional unfolding equality for `Nat.orderCompletionLt`. -/
theorem orderCompletionLt_def (baseLt : ℕ → ℕ → Prop) (P : List ℕ) (x y : ℕ) :
    orderCompletionLt baseLt P x y =
      if x ∈ P then
        if y ∈ P then P.idxOf x < P.idxOf y else True
      else
        if y ∈ P then False else baseLt x y :=
  rfl

@[simp]
theorem orderCompletionLt_nil (baseLt : ℕ → ℕ → Prop) (x y : ℕ) :
    orderCompletionLt baseLt [] x y ↔ baseLt x y := by
  simp [orderCompletionLt]

/-- Within `P`, `orderCompletionLt baseLt P` compares elements by first-occurrence index. -/
theorem orderCompletionLt_of_mem_of_mem {baseLt : ℕ → ℕ → Prop} {P : List ℕ} {x y : ℕ}
    (hx : x ∈ P) (hy : y ∈ P) :
    orderCompletionLt baseLt P x y ↔ P.idxOf x < P.idxOf y := by
  simp [orderCompletionLt, hx, hy]

/-- Every element of `P` precedes every element outside `P` under `orderCompletionLt`. -/
theorem orderCompletionLt_of_mem_of_not_mem {baseLt : ℕ → ℕ → Prop} {P : List ℕ} {x y : ℕ}
    (hx : x ∈ P) (hy : y ∉ P) : orderCompletionLt baseLt P x y := by
  simp [orderCompletionLt, hx, hy]

/-- No element outside `P` precedes any element of `P` under `orderCompletionLt`. -/
theorem not_orderCompletionLt_of_not_mem_of_mem {baseLt : ℕ → ℕ → Prop} {P : List ℕ}
    {x y : ℕ} (hx : x ∉ P) (hy : y ∈ P) : ¬ orderCompletionLt baseLt P x y := by
  simp [orderCompletionLt, hx, hy]

/-- Outside `P`, `orderCompletionLt baseLt P` agrees with `baseLt`. -/
theorem orderCompletionLt_of_not_mem_of_not_mem {baseLt : ℕ → ℕ → Prop} {P : List ℕ}
    {x y : ℕ} (hx : x ∉ P) (hy : y ∉ P) :
    orderCompletionLt baseLt P x y ↔ baseLt x y := by
  simp [orderCompletionLt, hx, hy]

/-- In a duplicate-free word `P`, `orderCompletionLt baseLt P` compares indexed entries by
their indices. -/
theorem orderCompletionLt_getElem_iff {baseLt : ℕ → ℕ → Prop} {P : List ℕ} (hP : P.Nodup)
    {i j : ℕ} (hi : i < P.length) (hj : j < P.length) :
    orderCompletionLt baseLt P P[i] P[j] ↔ i < j := by
  rw [orderCompletionLt_of_mem_of_mem (List.getElem_mem hi) (List.getElem_mem hj),
    hP.idxOf_getElem i hi, hP.idxOf_getElem j hj]

/-- If `P` is pairwise ordered by `rel`, then `orderCompletionLt baseLt P` implies `rel` on
elements of `P`. -/
theorem rel_of_pairwise_of_orderCompletionLt_of_mem {baseLt rel : ℕ → ℕ → Prop} {P : List ℕ}
    (hrel : P.Pairwise rel) {x y : ℕ} (hx : x ∈ P) (hy : y ∈ P)
    (hxy : orderCompletionLt baseLt P x y) : rel x y := by
  have hlt : P.idxOf x < P.idxOf y := (orderCompletionLt_of_mem_of_mem hx hy).mp hxy
  have hix : P.idxOf x < P.length := List.idxOf_lt_length_of_mem hx
  have hiy : P.idxOf y < P.length := List.idxOf_lt_length_of_mem hy
  have hpair := List.pairwise_iff_getElem.mp hrel (P.idxOf x) (P.idxOf y) hix hiy hlt
  simpa [List.getElem_idxOf hix, List.getElem_idxOf hiy] using hpair

/-- Completing a strict total order `baseLt` on `ℕ` by a duplicate-free prefix `P` yields a
strict total order on `ℕ`. -/
theorem isStrictTotalOrder_orderCompletionLt (baseLt : ℕ → ℕ → Prop)
    [IsStrictTotalOrder ℕ baseLt] {P : List ℕ} (hP : P.Nodup) :
    IsStrictTotalOrder ℕ (orderCompletionLt baseLt P) where
  irrefl x := by
    by_cases hx : x ∈ P
    · rw [orderCompletionLt_of_mem_of_mem hx hx]
      exact Nat.lt_irrefl _
    · rw [orderCompletionLt_of_not_mem_of_not_mem hx hx]
      exact irrefl_of baseLt x
  trans x y z hxy hyz := by
    by_cases hx : x ∈ P
    · by_cases hz : z ∈ P
      · by_cases hy : y ∈ P
        · rw [orderCompletionLt_of_mem_of_mem hx hz]
          exact Nat.lt_trans ((orderCompletionLt_of_mem_of_mem hx hy).mp hxy)
            ((orderCompletionLt_of_mem_of_mem hy hz).mp hyz)
        · exact absurd hyz (not_orderCompletionLt_of_not_mem_of_mem hy hz)
      · exact orderCompletionLt_of_mem_of_not_mem hx hz
    · have hy : y ∉ P := fun hy ↦ not_orderCompletionLt_of_not_mem_of_mem hx hy hxy
      have hz : z ∉ P := fun hz ↦ not_orderCompletionLt_of_not_mem_of_mem hy hz hyz
      rw [orderCompletionLt_of_not_mem_of_not_mem hx hz]
      exact _root_.trans ((orderCompletionLt_of_not_mem_of_not_mem hx hy).mp hxy)
        ((orderCompletionLt_of_not_mem_of_not_mem hy hz).mp hyz)
  trichotomous x y hxy hyx := by
    by_cases hx : x ∈ P
    · by_cases hy : y ∈ P
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        rw [orderCompletionLt_getElem_iff hP hi hj] at hxy
        rw [orderCompletionLt_getElem_iff hP hj hi] at hyx
        have hij : i = j := by omega
        subst hij
        rfl
      · exact absurd (orderCompletionLt_of_mem_of_not_mem hx hy) hxy
    · by_cases hy : y ∈ P
      · exact absurd (orderCompletionLt_of_mem_of_not_mem hy hx) hyx
      · rw [orderCompletionLt_of_not_mem_of_not_mem hx hy] at hxy
        rw [orderCompletionLt_of_not_mem_of_not_mem hy hx] at hyx
        exact Std.Trichotomous.trichotomous x y hxy hyx

/-- `orderCompletionLt baseLt P` is irreflexive when `baseLt` is a strict total order and `P`
is duplicate-free. -/
theorem orderCompletionLt_irrefl (baseLt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ baseLt]
    {P : List ℕ} (hP : P.Nodup) (x : ℕ) : ¬ orderCompletionLt baseLt P x x :=
  have := isStrictTotalOrder_orderCompletionLt baseLt hP
  irrefl x

/-- `orderCompletionLt baseLt P` is asymmetric when `baseLt` is a strict total order and `P`
is duplicate-free. -/
theorem orderCompletionLt_asymm {baseLt : ℕ → ℕ → Prop} [IsStrictTotalOrder ℕ baseLt]
    {P : List ℕ} (hP : P.Nodup) {x y : ℕ}
    (hxy : orderCompletionLt baseLt P x y) : ¬ orderCompletionLt baseLt P y x :=
  have := isStrictTotalOrder_orderCompletionLt baseLt hP
  asymm hxy

/-- `orderCompletionLt baseLt P` is transitive when `baseLt` is a strict total order and `P`
is duplicate-free. -/
theorem orderCompletionLt_trans {baseLt : ℕ → ℕ → Prop} [IsStrictTotalOrder ℕ baseLt]
    {P : List ℕ} (hP : P.Nodup) {x y z : ℕ}
    (hxy : orderCompletionLt baseLt P x y) (hyz : orderCompletionLt baseLt P y z) :
    orderCompletionLt baseLt P x z :=
  have := isStrictTotalOrder_orderCompletionLt baseLt hP
  _root_.trans hxy hyz

/-- `orderCompletionLt baseLt P` is trichotomous when `baseLt` is a strict total order and `P`
is duplicate-free. -/
theorem orderCompletionLt_trichotomous (baseLt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ baseLt]
    {P : List ℕ} (hP : P.Nodup) (x y : ℕ) :
    orderCompletionLt baseLt P x y ∨ x = y ∨ orderCompletionLt baseLt P y x := by
  have := isStrictTotalOrder_orderCompletionLt baseLt hP
  by_cases hxy : orderCompletionLt baseLt P x y
  · exact Or.inl hxy
  · by_cases hyx : orderCompletionLt baseLt P y x
    · exact Or.inr (Or.inr hyx)
    · exact Or.inr (Or.inl (Std.Trichotomous.trichotomous x y hxy hyx))

/-- `P` is an initial segment under `orderCompletionLt baseLt P`: any element preceding a
member of `P` also belongs to `P`. -/
theorem mem_of_orderCompletionLt_of_mem {baseLt : ℕ → ℕ → Prop} {P : List ℕ} {x y : ℕ}
    (hxy : orderCompletionLt baseLt P x y) (hy : y ∈ P) : x ∈ P := by
  by_contra hx
  exact not_orderCompletionLt_of_not_mem_of_mem hx hy hxy

private theorem idxOf_eq_of_prefix_of_mem {P Q : List ℕ} (hPQ : P <+: Q) (hQ : Q.Nodup)
    {x : ℕ} (hx : x ∈ P) : Q.idxOf x = P.idxOf x := by
  obtain ⟨S, rfl⟩ := hPQ
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hiQ : i < (P ++ S).length := by simp; omega
  have hP : P.Nodup := hQ.of_append_left
  rw [hP.idxOf_getElem i hi]
  simpa [List.getElem_append_left hi] using hQ.idxOf_getElem i hiQ

/-- Extending a prefix `P` to a duplicate-free word `Q` leaves all comparisons `x ≺ y` with
`x ∈ P` unchanged for every `y : ℕ`. -/
theorem orderCompletionLt_prefix_iff_of_mem_left {baseLt : ℕ → ℕ → Prop} {P Q : List ℕ}
    (hPQ : P <+: Q) (hQ : Q.Nodup) {x y : ℕ} (hx : x ∈ P) :
    orderCompletionLt baseLt Q x y ↔ orderCompletionLt baseLt P x y := by
  have hxQ : x ∈ Q := hPQ.subset hx
  by_cases hyP : y ∈ P
  · have hyQ : y ∈ Q := hPQ.subset hyP
    rw [orderCompletionLt_of_mem_of_mem hxQ hyQ, orderCompletionLt_of_mem_of_mem hx hyP,
      idxOf_eq_of_prefix_of_mem hPQ hQ hx, idxOf_eq_of_prefix_of_mem hPQ hQ hyP]
  · refine iff_of_true ?_ (orderCompletionLt_of_mem_of_not_mem hx hyP)
    by_cases hyQ : y ∈ Q
    · rw [orderCompletionLt_of_mem_of_mem hxQ hyQ, idxOf_eq_of_prefix_of_mem hPQ hQ hx]
      obtain ⟨S, rfl⟩ := hPQ
      have hyS : y ∈ S := by
        rcases List.mem_append.mp hyQ with h | h
        · exact absurd h hyP
        · exact h
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hyS
      have hjQ : P.length + j < (P ++ S).length := by simp; omega
      have hidx : (P ++ S).idxOf S[j] = P.length + j := by
        simpa [List.getElem_append_right (Nat.le_add_right P.length j)] using
          hQ.idxOf_getElem (P.length + j) hjQ
      have hxlen : P.idxOf x < P.length := List.idxOf_lt_length_of_mem hx
      omega
    · exact orderCompletionLt_of_mem_of_not_mem hxQ hyQ

/-- If `P` is a prefix of a duplicate-free word `Q`, `y ∈ P`, and `x` precedes `y` in the
completion of `Q`, then `x ∈ P` and `x` precedes `y` in the completion of `P`. -/
theorem mem_and_orderCompletionLt_of_prefix_of_mem_right {baseLt : ℕ → ℕ → Prop}
    {P Q : List ℕ} (hPQ : P <+: Q) (hQ : Q.Nodup) {x y : ℕ} (hy : y ∈ P)
    (hxy : orderCompletionLt baseLt Q x y) :
    x ∈ P ∧ orderCompletionLt baseLt P x y := by
  have hyQ : y ∈ Q := hPQ.subset hy
  have hxQ : x ∈ Q := mem_of_orderCompletionLt_of_mem hxy hyQ
  have hlt : Q.idxOf x < Q.idxOf y := (orderCompletionLt_of_mem_of_mem hxQ hyQ).mp hxy
  rw [idxOf_eq_of_prefix_of_mem hPQ hQ hy] at hlt
  have hylen : P.idxOf y < P.length := List.idxOf_lt_length_of_mem hy
  have hxlenP : Q.idxOf x < P.length := Nat.lt_trans hlt hylen
  have hxlenQ : Q.idxOf x < Q.length := List.idxOf_lt_length_of_mem hxQ
  have hxP : x ∈ P := by
    obtain ⟨S, rfl⟩ := hPQ
    have hget : (P ++ S)[(P ++ S).idxOf x]'hxlenQ = x := List.getElem_idxOf hxlenQ
    rw [List.getElem_append_left hxlenP] at hget
    exact hget ▸ List.getElem_mem hxlenP
  exact ⟨hxP, (orderCompletionLt_prefix_iff_of_mem_left hPQ hQ hxP).mp hxy⟩

/-- In a duplicate-free spliced word `P ++ O ++ E`, every element of the middle block `O`
precedes every element of the final block `E` under `orderCompletionLt`. -/
theorem orderCompletionLt_middle_of_append {baseLt : ℕ → ℕ → Prop} {P O E : List ℕ}
    (hNodup : (P ++ O ++ E).Nodup) {y x : ℕ} (hy : y ∈ O) (hx : x ∈ E) :
    orderCompletionLt baseLt (P ++ O ++ E) y x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hiPO : P.length + i < (P ++ O).length := by simp; omega
  have hiQ : P.length + i < (P ++ O ++ E).length := by simp; omega
  have hjQ : (P ++ O).length + j < (P ++ O ++ E).length := by simp; omega
  have hgety : (P ++ O ++ E)[P.length + i]'hiQ = O[i] := by
    rw [List.getElem_append_left hiPO]
    simp [List.getElem_append_right (Nat.le_add_right P.length i)]
  have hgetx : (P ++ O ++ E)[(P ++ O).length + j]'hjQ = E[j] := by
    rw [List.getElem_append_right (Nat.le_add_right (P ++ O).length j)]
    simp
  have hlt : P.length + i < (P ++ O).length + j := by simp; omega
  rw [← hgety, ← hgetx, orderCompletionLt_getElem_iff hNodup hiQ hjQ]
  exact hlt

end Nat

/-! ### 4AP-free permutations of `ℕ` and `ℕ+` and shift equivalence -/

namespace Equiv.Perm

private theorem strictMono_fin4_iff {α : Type*} [Preorder α] {idx : Fin 4 → α} :
    StrictMono idx ↔ idx 0 < idx 1 ∧ idx 1 < idx 2 ∧ idx 2 < idx 3 := by
  refine ⟨fun h ↦ ⟨h (by decide), h (by decide), h (by decide)⟩, ?_⟩
  rintro ⟨h01, h12, h23⟩ ⟨a, ha⟩ ⟨b, hb⟩ hab
  change a < b at hab
  match a, b with
  | 0, 1 => exact h01
  | 0, 2 => exact h01.trans h12
  | 0, 3 => exact (h01.trans h12).trans h23
  | 1, 2 => exact h12
  | 1, 3 => exact h12.trans h23
  | 2, 3 => exact h23
  | _ + 4, _ => omega
  | _, _ + 4 => omega
  | 0, 0 => omega
  | 1, 0 => omega
  | 1, 1 => omega
  | 2, 0 => omega
  | 2, 1 => omega
  | 2, 2 => omega
  | 3, 0 => omega
  | 3, 1 => omega
  | 3, 2 => omega
  | 3, 3 => omega

/-- A permutation `σ` of `ℕ` is 4AP-free if it contains no four-term arithmetic progression
`(a, a + r, a + 2 * r, a + 3 * r)` with nonzero integer common difference `r` at strictly
increasing indices `i < j < k < l`. -/
def IsFourAPFreeNat (σ : Equiv.Perm ℕ) : Prop :=
  ¬ ∃ (i j k l : ℕ) (a r : ℤ),
    i < j ∧ j < k ∧ k < l ∧ r ≠ 0 ∧
      (σ i : ℤ) = a ∧ (σ j : ℤ) = a + r ∧ (σ k : ℤ) = a + 2 * r ∧ (σ l : ℤ) = a + 3 * r

/-- Propositional unfolding equality for `Equiv.Perm.IsFourAPFreeNat`. -/
theorem isFourAPFreeNat_def (σ : Equiv.Perm ℕ) :
    IsFourAPFreeNat σ =
      ¬ ∃ (i j k l : ℕ) (a r : ℤ),
        i < j ∧ j < k ∧ k < l ∧ r ≠ 0 ∧
          (σ i : ℤ) = a ∧ (σ j : ℤ) = a + r ∧
            (σ k : ℤ) = a + 2 * r ∧ (σ l : ℤ) = a + 3 * r :=
  rfl

@[simp, grind =]
theorem isFourAPFreeNat_iff (σ : Equiv.Perm ℕ) :
    IsFourAPFreeNat σ ↔
      ¬ ∃ (i j k l : ℕ) (a r : ℤ),
        i < j ∧ j < k ∧ k < l ∧ r ≠ 0 ∧
          (σ i : ℤ) = a ∧ (σ j : ℤ) = a + r ∧
            (σ k : ℤ) = a + 2 * r ∧ (σ l : ℤ) = a + 3 * r :=
  Iff.rfl

/-- Characterization of `Equiv.Perm.IsFourAPFreeNat` via strictly monotone four-element
subsequence indexings `Fin 4 → ℕ`. -/
theorem isFourAPFreeNat_iff_strictMono (σ : Equiv.Perm ℕ) :
    IsFourAPFreeNat σ ↔
      ¬ ∃ (idx : Fin 4 → ℕ) (a r : ℤ),
        StrictMono idx ∧ r ≠ 0 ∧ ∀ m : Fin 4, (σ (idx m) : ℤ) = a + (m : ℤ) * r := by
  rw [isFourAPFreeNat_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨i, j, k, l, a, r, hij, hjk, hkl, hr, hi, hj, hk, hl⟩
    let idx : Fin 4 → ℕ := fun
      | ⟨0, _⟩ => i
      | ⟨1, _⟩ => j
      | ⟨2, _⟩ => k
      | ⟨3, _⟩ => l
    refine ⟨idx, a, r, strictMono_fin4_iff.mpr ⟨hij, hjk, hkl⟩, hr, ?_⟩
    intro m
    match m with
    | ⟨0, _⟩ => simpa [idx] using hi
    | ⟨1, _⟩ => simpa [idx] using hj
    | ⟨2, _⟩ => simpa [idx] using hk
    | ⟨3, _⟩ => simpa [idx] using hl
    | ⟨_ + 4, hn⟩ => omega
  · rintro ⟨idx, a, r, hmono, hr, hterm⟩
    obtain ⟨h01, h12, h23⟩ := strictMono_fin4_iff.mp hmono
    refine ⟨idx 0, idx 1, idx 2, idx 3, a, r, h01, h12, h23, hr, ?_, ?_, ?_, ?_⟩
    · simpa using hterm ⟨0, by decide⟩
    · simpa using hterm ⟨1, by decide⟩
    · simpa using hterm ⟨2, by decide⟩
    · simpa using hterm ⟨3, by decide⟩

/-- A permutation `σ` of `ℕ+` is 4AP-free if it contains no four-term arithmetic progression
`(a, a + r, a + 2 * r, a + 3 * r)` with nonzero integer common difference `r` at strictly
increasing indices `i < j < k < l`. -/
def IsFourAPFreePNat (σ : Equiv.Perm ℕ+) : Prop :=
  ¬ ∃ (i j k l : ℕ+) (a r : ℤ),
    i < j ∧ j < k ∧ k < l ∧ r ≠ 0 ∧
      (σ i : ℤ) = a ∧ (σ j : ℤ) = a + r ∧ (σ k : ℤ) = a + 2 * r ∧ (σ l : ℤ) = a + 3 * r

/-- Propositional unfolding equality for `Equiv.Perm.IsFourAPFreePNat`. -/
theorem isFourAPFreePNat_def (σ : Equiv.Perm ℕ+) :
    IsFourAPFreePNat σ =
      ¬ ∃ (i j k l : ℕ+) (a r : ℤ),
        i < j ∧ j < k ∧ k < l ∧ r ≠ 0 ∧
          (σ i : ℤ) = a ∧ (σ j : ℤ) = a + r ∧
            (σ k : ℤ) = a + 2 * r ∧ (σ l : ℤ) = a + 3 * r :=
  rfl

@[simp, grind =]
theorem isFourAPFreePNat_iff (σ : Equiv.Perm ℕ+) :
    IsFourAPFreePNat σ ↔
      ¬ ∃ (i j k l : ℕ+) (a r : ℤ),
        i < j ∧ j < k ∧ k < l ∧ r ≠ 0 ∧
          (σ i : ℤ) = a ∧ (σ j : ℤ) = a + r ∧
            (σ k : ℤ) = a + 2 * r ∧ (σ l : ℤ) = a + 3 * r :=
  Iff.rfl

/-- Characterization of `Equiv.Perm.IsFourAPFreePNat` via strictly monotone four-element
subsequence indexings `Fin 4 → ℕ+`. -/
theorem isFourAPFreePNat_iff_strictMono (σ : Equiv.Perm ℕ+) :
    IsFourAPFreePNat σ ↔
      ¬ ∃ (idx : Fin 4 → ℕ+) (a r : ℤ),
        StrictMono idx ∧ r ≠ 0 ∧ ∀ m : Fin 4, (σ (idx m) : ℤ) = a + (m : ℤ) * r := by
  rw [isFourAPFreePNat_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨i, j, k, l, a, r, hij, hjk, hkl, hr, hi, hj, hk, hl⟩
    let idx : Fin 4 → ℕ+ := fun
      | ⟨0, _⟩ => i
      | ⟨1, _⟩ => j
      | ⟨2, _⟩ => k
      | ⟨3, _⟩ => l
    refine ⟨idx, a, r, strictMono_fin4_iff.mpr ⟨hij, hjk, hkl⟩, hr, ?_⟩
    intro m
    match m with
    | ⟨0, _⟩ => simpa [idx] using hi
    | ⟨1, _⟩ => simpa [idx] using hj
    | ⟨2, _⟩ => simpa [idx] using hk
    | ⟨3, _⟩ => simpa [idx] using hl
    | ⟨_ + 4, hn⟩ => omega
  · rintro ⟨idx, a, r, hmono, hr, hterm⟩
    obtain ⟨h01, h12, h23⟩ := strictMono_fin4_iff.mp hmono
    refine ⟨idx 0, idx 1, idx 2, idx 3, a, r, h01, h12, h23, hr, ?_, ?_, ?_, ?_⟩
    · simpa using hterm ⟨0, by decide⟩
    · simpa using hterm ⟨1, by decide⟩
    · simpa using hterm ⟨2, by decide⟩
    · simpa using hterm ⟨3, by decide⟩

/-- The identity permutation `Equiv.refl ℕ` is not 4AP-free, witnessed by `(0, 1, 2, 3)`. -/
theorem not_isFourAPFreeNat_refl : ¬ IsFourAPFreeNat (Equiv.refl ℕ) := fun h ↦
  h ⟨0, 1, 2, 3, 0, 1, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-- The identity permutation `Equiv.refl ℕ+` is not 4AP-free, witnessed by `(1, 2, 3, 4)`. -/
theorem not_isFourAPFreePNat_refl : ¬ IsFourAPFreePNat (Equiv.refl ℕ+) := fun h ↦
  h ⟨⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, 1, 1,
    show (1 : ℕ) < 2 by decide, show (2 : ℕ) < 3 by decide, show (3 : ℕ) < 4 by decide,
    by decide, by decide, by decide, by decide, by decide⟩

end Equiv.Perm

namespace Nat

/-- The shift equivalence `ℕ ≃ ℕ+` sending `n` to `n + 1` and `x : ℕ+` to `x - 1`. -/
def succPNatEquiv : ℕ ≃ ℕ+ where
  toFun n := ⟨n + 1, Nat.succ_pos n⟩
  invFun x := x.val - 1
  left_inv n := Nat.add_sub_cancel n 1
  right_inv x := Subtype.ext (Nat.sub_add_cancel x.pos)

/-- Propositional unfolding equality for `Nat.succPNatEquiv`. -/
theorem succPNatEquiv_def :
    succPNatEquiv =
      { toFun := fun n ↦ ⟨n + 1, Nat.succ_pos n⟩
        invFun := fun x ↦ x.val - 1
        left_inv := fun n ↦ Nat.add_sub_cancel n 1
        right_inv := fun x ↦ Subtype.ext (Nat.sub_add_cancel x.pos) } :=
  rfl

@[simp, grind =]
theorem succPNatEquiv_apply (n : ℕ) :
    succPNatEquiv n = ⟨n + 1, Nat.succ_pos n⟩ :=
  rfl

@[simp, grind =]
theorem succPNatEquiv_symm_apply (x : ℕ+) :
    succPNatEquiv.symm x = x.val - 1 :=
  rfl

end Nat

namespace Equiv.Perm

/-- Lift a permutation `σ` of `ℕ` to a permutation of `ℕ+` by conjugating with
`Nat.succPNatEquiv`, shifting both indices and values by `+ 1`. -/
def liftPNat (σ : Equiv.Perm ℕ) : Equiv.Perm ℕ+ :=
  Nat.succPNatEquiv.symm.trans (σ.trans Nat.succPNatEquiv)

/-- Propositional unfolding equality for `Equiv.Perm.liftPNat`. -/
theorem liftPNat_def (σ : Equiv.Perm ℕ) :
    liftPNat σ = Nat.succPNatEquiv.symm.trans (σ.trans Nat.succPNatEquiv) :=
  rfl

@[simp, grind =]
theorem liftPNat_apply (σ : Equiv.Perm ℕ) (x : ℕ+) :
    liftPNat σ x = ⟨σ (x.val - 1) + 1, Nat.succ_pos _⟩ :=
  rfl

@[simp, grind =]
theorem liftPNat_symm (σ : Equiv.Perm ℕ) :
    (liftPNat σ).symm = liftPNat σ.symm := by
  ext x
  rfl

/-- Evaluating `liftPNat σ` at `Nat.succPNatEquiv n` shifts `σ n` by `+ 1`. -/
theorem liftPNat_succPNatEquiv (σ : Equiv.Perm ℕ) (n : ℕ) :
    liftPNat σ (Nat.succPNatEquiv n) = Nat.succPNatEquiv (σ n) := by
  apply Subtype.ext
  change σ ((n + 1) - 1) + 1 = σ n + 1
  rw [Nat.add_sub_cancel]

/-- Lifting a permutation `σ` of `ℕ` to `ℕ+` by adding `1` preserves 4AP-freeness. -/
theorem isFourAPFreePNat_liftPNat_iff (σ : Equiv.Perm ℕ) :
    IsFourAPFreePNat (liftPNat σ) ↔ IsFourAPFreeNat σ := by
  rw [isFourAPFreePNat_iff, isFourAPFreeNat_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨i, j, k, l, a, r, hij, hjk, hkl, hr, hi, hj, hk, hl⟩
    have hi_pos : 0 < i.val := i.pos
    have hj_pos : 0 < j.val := j.pos
    have hk_pos : 0 < k.val := k.pos
    have hl_pos : 0 < l.val := l.pos
    have hij' : i.val < j.val := hij
    have hjk' : j.val < k.val := hjk
    have hkl' : k.val < l.val := hkl
    refine ⟨i.val - 1, j.val - 1, k.val - 1, l.val - 1, a - 1, r,
      by omega, by omega, by omega, hr, ?_, ?_, ?_, ?_⟩
    · have : ((σ (i.val - 1) + 1 : ℕ) : ℤ) = a := hi
      push_cast at this
      omega
    · have : ((σ (j.val - 1) + 1 : ℕ) : ℤ) = a + r := hj
      push_cast at this
      omega
    · have : ((σ (k.val - 1) + 1 : ℕ) : ℤ) = a + 2 * r := hk
      push_cast at this
      omega
    · have : ((σ (l.val - 1) + 1 : ℕ) : ℤ) = a + 3 * r := hl
      push_cast at this
      omega
  · rintro ⟨i, j, k, l, a, r, hij, hjk, hkl, hr, hi, hj, hk, hl⟩
    refine ⟨Nat.succPNatEquiv i, Nat.succPNatEquiv j, Nat.succPNatEquiv k, Nat.succPNatEquiv l,
      a + 1, r, ?_, ?_, ?_, hr, ?_, ?_, ?_, ?_⟩
    · change i + 1 < j + 1; omega
    · change j + 1 < k + 1; omega
    · change k + 1 < l + 1; omega
    · change ((σ ((i + 1) - 1) + 1 : ℕ) : ℤ) = a + 1
      rw [Nat.add_sub_cancel]
      push_cast
      omega
    · change ((σ ((j + 1) - 1) + 1 : ℕ) : ℤ) = a + 1 + r
      rw [Nat.add_sub_cancel]
      push_cast
      omega
    · change ((σ ((k + 1) - 1) + 1 : ℕ) : ℤ) = a + 1 + 2 * r
      rw [Nat.add_sub_cancel]
      push_cast
      omega
    · change ((σ ((l + 1) - 1) + 1 : ℕ) : ℤ) = a + 1 + 3 * r
      rw [Nat.add_sub_cancel]
      push_cast
      omega

end Equiv.Perm

/-! ### Computable prefix-chain permutation constructor -/

namespace Nat

private theorem isPrefix_of_le {W : ℕ → List ℕ} (hpref : ∀ n, W n <+: W (n + 1))
    {m n : ℕ} (hmn : m ≤ n) : W m <+: W n := by
  induction hmn with
  | refl => exact List.prefix_refl (W m)
  | step _ ih => exact ih.trans (hpref _)

private theorem prefixChain_getElem_eq {W : ℕ → List ℕ} (hpref : ∀ n, W n <+: W (n + 1))
    {m n j : ℕ} (hm : j < (W m).length) (hn : j < (W n).length) :
    (W m)[j]'hm = (W n)[j]'hn := by
  rcases Nat.le_total m n with hmn | hnm
  · obtain ⟨S, hS⟩ := isPrefix_of_le hpref hmn
    simp [← hS, List.getElem_append_left hm]
  · obtain ⟨S, hS⟩ := isPrefix_of_le hpref hnm
    simp [← hS, List.getElem_append_left hn]

/-- In a chain of prefixes `W` with `n ∈ W (n + 1)` for every `n`, the word `W (j + 1)` has
length strictly greater than `j`. -/
theorem lt_length_of_prefixChain {W : ℕ → List ℕ} (hpref : ∀ n, W n <+: W (n + 1))
    (hmem : ∀ n, n ∈ W (n + 1)) (j : ℕ) :
    j < (W (j + 1)).length := by
  have hsub : (List.range (j + 1)).Subperm (W (j + 1)) := by
    refine List.nodup_range.subperm fun k hk ↦ ?_
    have hkj : k + 1 ≤ j + 1 := by
      simp only [List.mem_range] at hk
      omega
    exact (isPrefix_of_le hpref hkj).subset (hmem k)
  have hlen := hsub.length_le
  rw [List.length_range] at hlen
  omega

/-- Computable permutation of `ℕ` determined by a growing chain of duplicate-free words
`W : ℕ → List ℕ` such that `W n <+: W (n + 1)` and `n ∈ W (n + 1)` for every `n`. The `j`-th
term is `(W (j + 1))[j]` and the inverse index of `x` is `(W (x + 1)).idxOf x`. -/
def permOfPrefixChain (W : ℕ → List ℕ) (hnodup : ∀ n, (W n).Nodup)
    (hpref : ∀ n, W n <+: W (n + 1)) (hmem : ∀ n, n ∈ W (n + 1)) : Equiv.Perm ℕ where
  toFun j := (W (j + 1))[j]'(lt_length_of_prefixChain hpref hmem j)
  invFun x := (W (x + 1)).idxOf x
  left_inv j := by
    dsimp only
    set x := (W (j + 1))[j]'(lt_length_of_prefixChain hpref hmem j)
    let M := max (j + 1) (x + 1)
    have hjM : W (j + 1) <+: W M := isPrefix_of_le hpref (Nat.le_max_left _ _)
    have hxM : W (x + 1) <+: W M := isPrefix_of_le hpref (Nat.le_max_right _ _)
    have hjlen : j < (W (j + 1)).length := lt_length_of_prefixChain hpref hmem j
    have hjlenM : j < (W M).length := Nat.lt_of_lt_of_le hjlen hjM.length_le
    have hgetM : (W M)[j]'hjlenM = x :=
      (prefixChain_getElem_eq hpref hjlen hjlenM).symm
    rw [← idxOf_eq_of_prefix_of_mem hxM (hnodup M) (hmem x), ← hgetM]
    exact (hnodup M).idxOf_getElem j hjlenM
  right_inv x := by
    dsimp only
    set j := (W (x + 1)).idxOf x
    have hj : j < (W (x + 1)).length := List.idxOf_lt_length_of_mem (hmem x)
    have hj' : j < (W (j + 1)).length := lt_length_of_prefixChain hpref hmem j
    rw [prefixChain_getElem_eq hpref hj' hj]
    exact List.getElem_idxOf hj

/-- Propositional unfolding equality for `Nat.permOfPrefixChain`. -/
theorem permOfPrefixChain_def (W : ℕ → List ℕ) (hnodup : ∀ n, (W n).Nodup)
    (hpref : ∀ n, W n <+: W (n + 1)) (hmem : ∀ n, n ∈ W (n + 1)) :
    (permOfPrefixChain W hnodup hpref hmem : ℕ → ℕ) =
      fun j ↦ (W (j + 1))[j]'(lt_length_of_prefixChain hpref hmem j) :=
  rfl

@[simp, grind =]
theorem permOfPrefixChain_apply (W : ℕ → List ℕ) (hnodup : ∀ n, (W n).Nodup)
    (hpref : ∀ n, W n <+: W (n + 1)) (hmem : ∀ n, n ∈ W (n + 1)) (j : ℕ) :
    permOfPrefixChain W hnodup hpref hmem j =
      (W (j + 1))[j]'(lt_length_of_prefixChain hpref hmem j) :=
  rfl

@[simp, grind =]
theorem permOfPrefixChain_symm_apply (W : ℕ → List ℕ) (hnodup : ∀ n, (W n).Nodup)
    (hpref : ∀ n, W n <+: W (n + 1)) (hmem : ∀ n, n ∈ W (n + 1)) (x : ℕ) :
    (permOfPrefixChain W hnodup hpref hmem).symm x = (W (x + 1)).idxOf x :=
  rfl

/-- Whenever stage `W N` has length strictly greater than `j`, its `j`-th entry equals the
`j`-th entry of the final permutation `permOfPrefixChain W hnodup hpref hmem`. -/
theorem permOfPrefixChain_eq_getElem_of_lt {W : ℕ → List ℕ} {hnodup : ∀ n, (W n).Nodup}
    {hpref : ∀ n, W n <+: W (n + 1)} {hmem : ∀ n, n ∈ W (n + 1)} {N j : ℕ}
    (hj : j < (W N).length) :
    permOfPrefixChain W hnodup hpref hmem j = (W N)[j]'hj :=
  prefixChain_getElem_eq hpref (lt_length_of_prefixChain hpref hmem j) hj

/-- If the completion order `orderCompletionLt baseLt (W n)` is 4AP-free at every finite
stage `n`, then `permOfPrefixChain W hnodup hpref hmem` is a 4AP-free permutation of `ℕ`. -/
theorem isFourAPFreeNat_permOfPrefixChain {baseLt : ℕ → ℕ → Prop} {W : ℕ → List ℕ}
    (hnodup : ∀ n, (W n).Nodup) (hpref : ∀ n, W n <+: W (n + 1))
    (hmem : ∀ n, n ∈ W (n + 1))
    (hsafe : ∀ n, IsFourAPFreeOrder (orderCompletionLt baseLt (W n))) :
    Equiv.Perm.IsFourAPFreeNat (permOfPrefixChain W hnodup hpref hmem) := by
  rw [Equiv.Perm.isFourAPFreeNat_iff]
  rintro ⟨i, j, k, l, a, r, hij, hjk, hkl, hr, hi, hj, hk, hl⟩
  let N := l + 1
  have hlN : l < (W N).length := lt_length_of_prefixChain hpref hmem l
  have hkN : k < (W N).length := Nat.lt_trans hkl hlN
  have hjN : j < (W N).length := Nat.lt_trans hjk hkN
  have hiN : i < (W N).length := Nat.lt_trans hij hjN
  set σ := permOfPrefixChain W hnodup hpref hmem
  have hσi : σ i = (W N)[i]'hiN := permOfPrefixChain_eq_getElem_of_lt hiN
  have hσj : σ j = (W N)[j]'hjN := permOfPrefixChain_eq_getElem_of_lt hjN
  have hσk : σ k = (W N)[k]'hkN := permOfPrefixChain_eq_getElem_of_lt hkN
  have hσl : σ l = (W N)[l]'hlN := permOfPrefixChain_eq_getElem_of_lt hlN
  have hij_lt : orderCompletionLt baseLt (W N) (σ i) (σ j) := by
    rw [hσi, hσj, orderCompletionLt_getElem_iff (hnodup N) hiN hjN]
    exact hij
  have hjk_lt : orderCompletionLt baseLt (W N) (σ j) (σ k) := by
    rw [hσj, hσk, orderCompletionLt_getElem_iff (hnodup N) hjN hkN]
    exact hjk
  have hkl_lt : orderCompletionLt baseLt (W N) (σ k) (σ l) := by
    rw [hσk, hσl, orderCompletionLt_getElem_iff (hnodup N) hkN hlN]
    exact hkl
  exact hsafe N ⟨σ i, σ j, σ k, σ l, r, hr, by omega, by omega, by omega,
    hij_lt, hjk_lt, hkl_lt⟩

end Nat

end Papers.arxiv_2609_12780
