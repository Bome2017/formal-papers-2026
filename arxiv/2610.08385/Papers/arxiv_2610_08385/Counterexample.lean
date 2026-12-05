module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Smolensky, "Cayley graph diameters
   for fixed cycle types are eventually quasipolynomial", arXiv:2610.08385v1,
   https://arxiv.org/abs/2610.08385v1. Original paper copyright © 2026 Andrei Smolensky, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Even
public import Papers.arxiv_2610_08385.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Conjugation-Invariant Counterexample for Unions of Generating Sequences

Formalization of the conjugation-invariant counterexample from Section 2 (item 3) of Andrei
Smolensky, *Cayley graph diameters for fixed cycle types are eventually quasipolynomial*
(`arXiv:2610.08385`), showing that the union of two sequences of conjugation-invariant
generating sets with eventually quasipolynomial (indeed eventually constant) Cayley diameters
need not have eventually quasipolynomial Cayley diameters.

Specifically, let
$$U_n = S_n \setminus \mathcal{C}_{(2),n}, \qquad V_n = S_n \setminus \mathcal{C}_{(3),n},$$
and define $X_n = U_n$ and $Y_n = U_n$ when $n$ is a perfect square and $Y_n = V_n$ otherwise.
For all $n \ge 4$:
- $U_n$, $V_n$, $X_n$, and $Y_n$ are conjugation-invariant, inverse-closed generating sets of
  $S_n$ with Cayley diameter $2$;
- $X_n \cup Y_n$ has Cayley diameter $2$ if $n$ is a perfect square and $1$ otherwise, which
  fails to be eventually quasipolynomial over $\mathbb{Q}$.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.08385».complTranspositions`,
  `Papers.«arxiv-2610.08385».complThreeCycles`,
  `Papers.«arxiv-2610.08385».unionCounterexampleX`,
  `Papers.«arxiv-2610.08385».unionCounterexampleY`.
- `Papers.«arxiv-2610.08385».closure_complTranspositions_eq_top`,
  `Papers.«arxiv-2610.08385».cayleyDiam_complTranspositions`,
  `Papers.«arxiv-2610.08385».closure_complThreeCycles_eq_top`,
  `Papers.«arxiv-2610.08385».cayleyDiam_complThreeCycles`.
- `Papers.«arxiv-2610.08385».eventuallyIsQuasiPolynomial_unionCounterexampleX`,
  `Papers.«arxiv-2610.08385».eventuallyIsQuasiPolynomial_unionCounterexampleY`,
  `Papers.«arxiv-2610.08385».cayleyDiam_unionCounterexample_of_isSquare`,
  `Papers.«arxiv-2610.08385».cayleyDiam_unionCounterexample_of_not_isSquare`,
  `Papers.«arxiv-2610.08385».not_eventuallyIsQuasiPolynomial_unionCounterexample`,
  `Papers.«arxiv-2610.08385».exists_conjInvariant_union_not_eventuallyIsQuasiPolynomial`.

## Source correspondence

- `conjugacy_diameter_porc.tex`:
  - Section 2, counterexample list item 3 (lines 481–486).
-/

public section

namespace Papers.arxiv_2610_08385

open Equiv Equiv.Perm Finset

/-! ### 1. Definitions and Symmetry Properties -/

section Definitions

/-- The set `U_n = S_n \ C_{(2), n}` of all permutations in `Perm (Fin n)` that are not
transpositions. -/
def complTranspositions (n : ℕ) : Set (Perm (Fin n)) :=
  (cycleClass {2} n)ᶜ

/-- Unfolding lemma for `complTranspositions`. -/
theorem complTranspositions_def (n : ℕ) :
    complTranspositions n = (cycleClass {2} n)ᶜ := by
  rfl

/-- Membership characterization for `complTranspositions`. -/
@[simp, grind =]
theorem mem_complTranspositions_iff {n : ℕ} {g : Perm (Fin n)} :
    g ∈ complTranspositions n ↔ g.cycleType ≠ {2} := by
  simp [complTranspositions_def, mem_cycleClass_iff]

/-- The set `V_n = S_n \ C_{(3), n}` of all permutations in `Perm (Fin n)` that are not
3-cycles. -/
def complThreeCycles (n : ℕ) : Set (Perm (Fin n)) :=
  (cycleClass {3} n)ᶜ

/-- Unfolding lemma for `complThreeCycles`. -/
theorem complThreeCycles_def (n : ℕ) :
    complThreeCycles n = (cycleClass {3} n)ᶜ := by
  rfl

/-- Membership characterization for `complThreeCycles`. -/
@[simp, grind =]
theorem mem_complThreeCycles_iff {n : ℕ} {g : Perm (Fin n)} :
    g ∈ complThreeCycles n ↔ g.cycleType ≠ {3} := by
  simp [complThreeCycles_def, mem_cycleClass_iff]

/-- The first generating sequence `X_n = U_n` in the conjugation-invariant union
counterexample. -/
def unionCounterexampleX (n : ℕ) : Set (Perm (Fin n)) :=
  complTranspositions n

/-- Unfolding lemma for `unionCounterexampleX`. -/
theorem unionCounterexampleX_def (n : ℕ) :
    unionCounterexampleX n = complTranspositions n := by
  rfl

/-- Membership characterization for `unionCounterexampleX`. -/
@[simp, grind =]
theorem mem_unionCounterexampleX_iff {n : ℕ} {g : Perm (Fin n)} :
    g ∈ unionCounterexampleX n ↔ g.cycleType ≠ {2} := by
  simp [unionCounterexampleX_def]

/-- The second generating sequence `Y_n` in the conjugation-invariant union counterexample:
`U_n` when `n` is a square and `V_n` otherwise. -/
def unionCounterexampleY (n : ℕ) : Set (Perm (Fin n)) :=
  {g | (IsSquare n → g ∈ complTranspositions n) ∧ (¬ IsSquare n → g ∈ complThreeCycles n)}

/-- Unfolding lemma for `unionCounterexampleY`. -/
theorem unionCounterexampleY_def (n : ℕ) :
    unionCounterexampleY n =
      {g | (IsSquare n → g ∈ complTranspositions n) ∧
        (¬ IsSquare n → g ∈ complThreeCycles n)} := by
  rfl

/-- Value of `unionCounterexampleY` on square indices. -/
theorem unionCounterexampleY_of_isSquare {n : ℕ} (hn : IsSquare n) :
    unionCounterexampleY n = complTranspositions n := by
  ext g
  simp [unionCounterexampleY_def, hn]

/-- Value of `unionCounterexampleY` on non-square indices. -/
theorem unionCounterexampleY_of_not_isSquare {n : ℕ} (hn : ¬ IsSquare n) :
    unionCounterexampleY n = complThreeCycles n := by
  ext g
  simp [unionCounterexampleY_def, hn]

/-- `complTranspositions n` is closed under inverses. -/
theorem inv_mem_complTranspositions {n : ℕ} {g : Perm (Fin n)}
    (hg : g ∈ complTranspositions n) : g⁻¹ ∈ complTranspositions n := by
  simpa [mem_complTranspositions_iff] using hg

/-- `complTranspositions n` is conjugation-invariant. -/
theorem conj_mem_complTranspositions {n : ℕ} {g π : Perm (Fin n)}
    (hg : g ∈ complTranspositions n) : π * g * π⁻¹ ∈ complTranspositions n := by
  simpa [mem_complTranspositions_iff] using hg

/-- `complThreeCycles n` is closed under inverses. -/
theorem inv_mem_complThreeCycles {n : ℕ} {g : Perm (Fin n)}
    (hg : g ∈ complThreeCycles n) : g⁻¹ ∈ complThreeCycles n := by
  simpa [mem_complThreeCycles_iff] using hg

/-- `complThreeCycles n` is conjugation-invariant. -/
theorem conj_mem_complThreeCycles {n : ℕ} {g π : Perm (Fin n)}
    (hg : g ∈ complThreeCycles n) : π * g * π⁻¹ ∈ complThreeCycles n := by
  simpa [mem_complThreeCycles_iff] using hg

/-- `unionCounterexampleX n` is closed under inverses. -/
theorem inv_mem_unionCounterexampleX {n : ℕ} {g : Perm (Fin n)}
    (hg : g ∈ unionCounterexampleX n) : g⁻¹ ∈ unionCounterexampleX n :=
  inv_mem_complTranspositions hg

/-- `unionCounterexampleX n` is conjugation-invariant. -/
theorem conj_mem_unionCounterexampleX {n : ℕ} {g π : Perm (Fin n)}
    (hg : g ∈ unionCounterexampleX n) : π * g * π⁻¹ ∈ unionCounterexampleX n :=
  conj_mem_complTranspositions hg

/-- `unionCounterexampleY n` is closed under inverses. -/
theorem inv_mem_unionCounterexampleY {n : ℕ} {g : Perm (Fin n)}
    (hg : g ∈ unionCounterexampleY n) : g⁻¹ ∈ unionCounterexampleY n := by
  by_cases hn : IsSquare n
  · rw [unionCounterexampleY_of_isSquare hn] at hg ⊢
    exact inv_mem_complTranspositions hg
  · rw [unionCounterexampleY_of_not_isSquare hn] at hg ⊢
    exact inv_mem_complThreeCycles hg

/-- `unionCounterexampleY n` is conjugation-invariant. -/
theorem conj_mem_unionCounterexampleY {n : ℕ} {g π : Perm (Fin n)}
    (hg : g ∈ unionCounterexampleY n) : π * g * π⁻¹ ∈ unionCounterexampleY n := by
  by_cases hn : IsSquare n
  · rw [unionCounterexampleY_of_isSquare hn] at hg ⊢
    exact conj_mem_complTranspositions hg
  · rw [unionCounterexampleY_of_not_isSquare hn] at hg ⊢
    exact conj_mem_complThreeCycles hg

/-- The union of `complTranspositions n` and `complThreeCycles n` is all of `Perm (Fin n)`. -/
theorem complTranspositions_union_complThreeCycles (n : ℕ) :
    complTranspositions n ∪ complThreeCycles n = Set.univ := by
  ext g
  simp only [Set.mem_union, mem_complTranspositions_iff, mem_complThreeCycles_iff, Set.mem_univ,
    iff_true]
  by_cases h2 : g.cycleType = {2}
  · right
    rw [h2]
    decide
  · exact Or.inl h2

end Definitions

/-! ### 2. Word-Length Bounds and Exact Cayley Diameters -/

section Diameters

private lemma wordLength_le_one_of_mem {G : Type*} [Group G] {S : Set G}
    (hS : ∀ s ∈ S, s⁻¹ ∈ S) {g : Subgroup.closure S} (hg : (g : G) ∈ S) :
    wordLength S g ≤ 1 := by
  refine (wordLength_le_iff_exists_list hS g 1).mpr ⟨[(g : G)], ?_, by simp, by simp⟩
  intro s hs
  rcases List.mem_singleton.mp hs with rfl
  exact hg

private lemma wordLength_le_two_of_mul {G : Type*} [Group G] {S : Set G}
    (hS : ∀ s ∈ S, s⁻¹ ∈ S) {g : Subgroup.closure S} {x y : G}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x * y = (g : G)) :
    wordLength S g ≤ 2 := by
  refine (wordLength_le_iff_exists_list hS g 2).mpr ⟨[x, y], ?_, by simpa using hxy, by simp⟩
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact hx
  · exact hy

private lemma one_le_wordLength_of_ne_one {G : Type*} [Group G] {S : Set G}
    {g : Subgroup.closure S} (hg : (g : G) ≠ 1) :
    1 ≤ wordLength S g := by
  by_contra hlt
  have hz : wordLength S g = 0 := by omega
  have hg1 : g = 1 := (wordLength_eq_zero_iff S g).mp hz
  exact hg (by simpa using congrArg Subtype.val hg1)

private lemma two_le_wordLength_of_notMem {G : Type*} [Group G] {S : Set G}
    (hS : ∀ s ∈ S, s⁻¹ ∈ S) {g : Subgroup.closure S} (hg1 : (g : G) ≠ 1)
    (hgS : (g : G) ∉ S) : 2 ≤ wordLength S g := by
  by_contra hlt
  have hle : wordLength S g ≤ 1 := by omega
  obtain ⟨l, hl, hprod, hlen⟩ := (wordLength_le_iff_exists_list hS g 1).mp hle
  match l with
  | [] =>
    exact hg1 (by simpa using hprod.symm)
  | [s] =>
    have hs : s = (g : G) := by simpa using hprod
    exact hgS (hs ▸ hl s List.mem_cons_self)
  | _ :: _ :: _ =>
    simp at hlen

private lemma mem_complTranspositions_of_apply_apply_ne {n : ℕ} {σ : Perm (Fin n)} {z : Fin n}
    (h : σ (σ z) ≠ z) : σ ∈ complTranspositions n := by
  rw [mem_complTranspositions_iff]
  intro hcyc
  obtain ⟨u, v, _, rfl⟩ := Equiv.Perm.isSwap_iff_cycleType.mpr hcyc
  have hsq : Equiv.swap u v * Equiv.swap u v = 1 := Equiv.swap_mul_self u v
  have hz : (Equiv.swap u v * Equiv.swap u v) z = z := by simp [hsq]
  rw [Perm.mul_apply] at hz
  exact h hz

/-- For `n ≥ 4`, every transposition in `Perm (Fin n)` factors as the product of two elements of
`complTranspositions n` (a 4-cycle and a 3-cycle). -/
private lemma exists_mul_complTranspositions_eq_swap {n : ℕ} (hn : 4 ≤ n) {a b : Fin n}
    (hab : a ≠ b) :
    ∃ x ∈ complTranspositions n, ∃ y ∈ complTranspositions n, x * y = Equiv.swap a b := by
  let s : Finset (Fin n) := ({a, b} : Finset (Fin n))ᶜ
  have hs_card : 1 < #s := by
    have hpair : #({a, b} : Finset (Fin n)) = 2 := Finset.card_pair hab
    have hcompl : #s = Fintype.card (Fin n) - #({a, b} : Finset (Fin n)) :=
      Finset.card_compl ({a, b} : Finset (Fin n))
    rw [hcompl, Fintype.card_fin, hpair]
    omega
  obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.mp hs_card
  simp only [s, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hc hd
  have hca : c ≠ a := hc.1
  have hcb : c ≠ b := hc.2
  have hda : d ≠ a := hd.1
  have hdb : d ≠ b := hd.2
  let τ : Perm (Fin n) := Equiv.swap b c * Equiv.swap c d
  let x : Perm (Fin n) := Equiv.swap a b * τ
  let y : Perm (Fin n) := τ⁻¹
  have hxa : x a = b := by
    simp only [x, τ, Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne hca.symm hda.symm,
      Equiv.swap_apply_of_ne_of_ne hab hca.symm, Equiv.swap_apply_left]
  have hxb : x b = c := by
    simp only [x, τ, Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne hcb.symm hdb.symm,
      Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hca hcb]
  have hx : x ∈ complTranspositions n :=
    mem_complTranspositions_of_apply_apply_ne (z := a) (by rw [hxa, hxb]; exact hca)
  have hy_eq : y = Equiv.swap c d * Equiv.swap b c := by
    simp [y, τ, mul_inv_rev]
  have hyb : y b = d := by
    rw [hy_eq, Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_left]
  have hyd : y d = c := by
    rw [hy_eq, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hdb hcd.symm, Equiv.swap_apply_right]
  have hy : y ∈ complTranspositions n :=
    mem_complTranspositions_of_apply_apply_ne (z := b) (by rw [hyb, hyd]; exact hcb)
  exact ⟨x, hx, y, hy, mul_inv_cancel_right (Equiv.swap a b) τ⟩

/-- Every 3-cycle in `Perm (Fin n)` factors as the product of two elements of
`complThreeCycles n` (two transpositions). -/
private lemma exists_mul_complThreeCycles_eq_of_cycleType {n : ℕ} {g : Perm (Fin n)}
    (hg : g.cycleType = {3}) :
    ∃ x ∈ complThreeCycles n, ∃ y ∈ complThreeCycles n, x * y = g := by
  have hthree : g.IsThreeCycle := hg
  have hsupp : #g.support = 3 := by
    rw [← Equiv.Perm.sum_cycleType, hg]
    simp
  obtain ⟨l, hlen, hl, hprod, -⟩ := exists_swap_pairs_of_isCycle hthree.isCycle
  rw [hsupp] at hlen
  match l, hlen with
  | [p, q], _ =>
    have hp : p.1 ≠ p.2 := (hl p List.mem_cons_self).1
    have hq : q.1 ≠ q.2 := (hl q (List.mem_cons_of_mem _ List.mem_cons_self)).1
    have hxp : (Equiv.swap p.1 p.2).cycleType = {2} :=
      Equiv.Perm.isSwap_iff_cycleType.mp ⟨p.1, p.2, hp, rfl⟩
    have hyq : (Equiv.swap q.1 q.2).cycleType = {2} :=
      Equiv.Perm.isSwap_iff_cycleType.mp ⟨q.1, q.2, hq, rfl⟩
    refine ⟨Equiv.swap p.1 p.2, ?_, Equiv.swap q.1 q.2, ?_, by simpa using hprod⟩
    · rw [mem_complThreeCycles_iff, hxp]
      decide
    · rw [mem_complThreeCycles_iff, hyq]
      decide

/-- For `n ≥ 4`, `complTranspositions n` generates all of `Perm (Fin n)`. -/
theorem closure_complTranspositions_eq_top {n : ℕ} (hn : 4 ≤ n) :
    Subgroup.closure (complTranspositions n) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro g
  by_cases hg : g ∈ complTranspositions n
  · exact Subgroup.subset_closure hg
  · rw [mem_complTranspositions_iff, not_ne_iff] at hg
    obtain ⟨a, b, hab, rfl⟩ := Equiv.Perm.isSwap_iff_cycleType.mpr hg
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_mul_complTranspositions_eq_swap hn hab
    rw [← hxy]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure hx) (Subgroup.subset_closure hy)

/-- For `n ≥ 4`, the Cayley diameter of `complTranspositions n` is `2`. -/
theorem cayleyDiam_complTranspositions {n : ℕ} (hn : 4 ≤ n) :
    cayleyDiam (complTranspositions n) = 2 := by
  have hsymm : ∀ s ∈ complTranspositions n, s⁻¹ ∈ complTranspositions n :=
    fun _ hs ↦ inv_mem_complTranspositions hs
  apply le_antisymm
  · rw [cayleyDiam_le_iff]
    intro g
    by_cases hg : (g : Perm (Fin n)) ∈ complTranspositions n
    · exact (wordLength_le_one_of_mem hsymm hg).trans (by omega)
    · rw [mem_complTranspositions_iff, not_ne_iff] at hg
      obtain ⟨a, b, hab, hswap⟩ := Equiv.Perm.isSwap_iff_cycleType.mpr hg
      obtain ⟨x, hx, y, hy, hxy⟩ := exists_mul_complTranspositions_eq_swap hn hab
      exact wordLength_le_two_of_mul hsymm hx hy (hxy.trans hswap.symm)
  · let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    have hab : a ≠ b := by simp [a, b]
    have hmem : Equiv.swap a b ∈ Subgroup.closure (complTranspositions n) := by
      rw [closure_complTranspositions_eq_top hn]
      trivial
    have hne : Equiv.swap a b ≠ 1 := by
      intro h
      have h0 : Equiv.swap a b a = a := by simp [h]
      rw [Equiv.swap_apply_left] at h0
      exact hab h0.symm
    have hnot : Equiv.swap a b ∉ complTranspositions n := by
      rw [mem_complTranspositions_iff, not_ne_iff]
      exact Equiv.Perm.isSwap_iff_cycleType.mp ⟨a, b, hab, rfl⟩
    exact (two_le_wordLength_of_notMem hsymm (g := ⟨Equiv.swap a b, hmem⟩) hne hnot).trans
      (wordLength_le_cayleyDiam _ _)

/-- For every `n`, `complThreeCycles n` generates all of `Perm (Fin n)`. -/
theorem closure_complThreeCycles_eq_top (n : ℕ) :
    Subgroup.closure (complThreeCycles n) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro g
  by_cases hg : g ∈ complThreeCycles n
  · exact Subgroup.subset_closure hg
  · rw [mem_complThreeCycles_iff, not_ne_iff] at hg
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_mul_complThreeCycles_eq_of_cycleType hg
    rw [← hxy]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure hx) (Subgroup.subset_closure hy)

/-- For `n ≥ 3`, the Cayley diameter of `complThreeCycles n` is `2`. -/
theorem cayleyDiam_complThreeCycles {n : ℕ} (hn : 3 ≤ n) :
    cayleyDiam (complThreeCycles n) = 2 := by
  have hsymm : ∀ s ∈ complThreeCycles n, s⁻¹ ∈ complThreeCycles n :=
    fun _ hs ↦ inv_mem_complThreeCycles hs
  apply le_antisymm
  · rw [cayleyDiam_le_iff]
    intro g
    by_cases hg : (g : Perm (Fin n)) ∈ complThreeCycles n
    · exact (wordLength_le_one_of_mem hsymm hg).trans (by omega)
    · rw [mem_complThreeCycles_iff, not_ne_iff] at hg
      obtain ⟨x, hx, y, hy, hxy⟩ := exists_mul_complThreeCycles_eq_of_cycleType hg
      exact wordLength_le_two_of_mul hsymm hx hy hxy
  · let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    let c : Fin n := ⟨2, by omega⟩
    have hab : a ≠ b := by simp [a, b]
    have hac : a ≠ c := by simp [a, c]
    have hbc : b ≠ c := by simp [b, c]
    let σ : Perm (Fin n) := Equiv.swap a b * Equiv.swap a c
    have hthree : σ.IsThreeCycle := Equiv.Perm.isThreeCycle_swap_mul_swap_same hab hac hbc
    have hmem : σ ∈ Subgroup.closure (complThreeCycles n) := by
      rw [closure_complThreeCycles_eq_top n]
      trivial
    have hne : σ ≠ 1 := by
      intro h
      have hcyc : σ.cycleType = {3} := hthree.cycleType
      rw [h, Equiv.Perm.cycleType_one] at hcyc
      exact Multiset.singleton_ne_zero 3 hcyc.symm
    have hnot : σ ∉ complThreeCycles n := by
      rw [mem_complThreeCycles_iff, not_ne_iff]
      exact hthree.cycleType
    exact (two_le_wordLength_of_notMem hsymm (g := ⟨σ, hmem⟩) hne hnot).trans
      (wordLength_le_cayleyDiam _ _)

/-- For `n ≥ 2`, the full permutation group `Set.univ : Set (Perm (Fin n))` has Cayley
diameter `1`. -/
theorem cayleyDiam_univ_perm {n : ℕ} (hn : 2 ≤ n) :
    cayleyDiam (Set.univ : Set (Perm (Fin n))) = 1 := by
  have hsymm : ∀ s ∈ (Set.univ : Set (Perm (Fin n))), s⁻¹ ∈ (Set.univ : Set (Perm (Fin n))) :=
    fun _ _ ↦ Set.mem_univ _
  apply le_antisymm
  · rw [cayleyDiam_le_iff]
    intro g
    exact wordLength_le_one_of_mem hsymm (Set.mem_univ _)
  · let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    have hab : a ≠ b := by simp [a, b]
    have hmem : Equiv.swap a b ∈ Subgroup.closure (Set.univ : Set (Perm (Fin n))) :=
      Subgroup.subset_closure (Set.mem_univ _)
    have hne : Equiv.swap a b ≠ 1 := by
      intro h
      have h0 : Equiv.swap a b a = a := by simp [h]
      rw [Equiv.swap_apply_left] at h0
      exact hab h0.symm
    exact (one_le_wordLength_of_ne_one (g := ⟨Equiv.swap a b, hmem⟩) hne).trans
      (wordLength_le_cayleyDiam _ _)

/-- For `n ≥ 2`, `complTranspositions n ∪ complThreeCycles n` has Cayley diameter `1`. -/
theorem cayleyDiam_complTranspositions_union_complThreeCycles {n : ℕ} (hn : 2 ≤ n) :
    cayleyDiam (complTranspositions n ∪ complThreeCycles n) = 1 := by
  rw [complTranspositions_union_complThreeCycles]
  exact cayleyDiam_univ_perm hn

/-- For `n ≥ 4`, `unionCounterexampleX n` generates `Perm (Fin n)`. -/
theorem closure_unionCounterexampleX_eq_top {n : ℕ} (hn : 4 ≤ n) :
    Subgroup.closure (unionCounterexampleX n) = ⊤ :=
  closure_complTranspositions_eq_top hn

/-- For `n ≥ 4`, `unionCounterexampleY n` generates `Perm (Fin n)`. -/
theorem closure_unionCounterexampleY_eq_top {n : ℕ} (hn : 4 ≤ n) :
    Subgroup.closure (unionCounterexampleY n) = ⊤ := by
  by_cases hsq : IsSquare n
  · rw [unionCounterexampleY_of_isSquare hsq]
    exact closure_complTranspositions_eq_top hn
  · rw [unionCounterexampleY_of_not_isSquare hsq]
    exact closure_complThreeCycles_eq_top n

/-- For `n ≥ 4`, `unionCounterexampleX n` has Cayley diameter `2`. -/
theorem cayleyDiam_unionCounterexampleX {n : ℕ} (hn : 4 ≤ n) :
    cayleyDiam (unionCounterexampleX n) = 2 :=
  cayleyDiam_complTranspositions hn

/-- For `n ≥ 4`, `unionCounterexampleY n` has Cayley diameter `2`. -/
theorem cayleyDiam_unionCounterexampleY {n : ℕ} (hn : 4 ≤ n) :
    cayleyDiam (unionCounterexampleY n) = 2 := by
  by_cases hsq : IsSquare n
  · rw [unionCounterexampleY_of_isSquare hsq]
    exact cayleyDiam_complTranspositions hn
  · rw [unionCounterexampleY_of_not_isSquare hsq]
    exact cayleyDiam_complThreeCycles (by omega)

/-- For `n ≥ 4` a square, the Cayley diameter of `unionCounterexampleX n ∪ unionCounterexampleY n`
is `2`. -/
theorem cayleyDiam_unionCounterexample_of_isSquare {n : ℕ} (hn : 4 ≤ n) (hsq : IsSquare n) :
    cayleyDiam (unionCounterexampleX n ∪ unionCounterexampleY n) = 2 := by
  rw [unionCounterexampleX_def, unionCounterexampleY_of_isSquare hsq, Set.union_self]
  exact cayleyDiam_complTranspositions hn

/-- For `n ≥ 4` not a square, the Cayley diameter of
`unionCounterexampleX n ∪ unionCounterexampleY n` is `1`. -/
theorem cayleyDiam_unionCounterexample_of_not_isSquare {n : ℕ} (hn : 4 ≤ n)
    (hsq : ¬ IsSquare n) :
    cayleyDiam (unionCounterexampleX n ∪ unionCounterexampleY n) = 1 := by
  rw [unionCounterexampleX_def, unionCounterexampleY_of_not_isSquare hsq]
  exact cayleyDiam_complTranspositions_union_complThreeCycles (by omega)

end Diameters

/-! ### 3. Failure of Eventual Quasipolynomiality for the Union -/

section Counterexample

/-- The Cayley diameters of `unionCounterexampleX` are eventually quasipolynomial over `ℚ`. -/
theorem eventuallyIsQuasiPolynomial_unionCounterexampleX :
    EventuallyIsQuasiPolynomial ℚ (fun n ↦ (cayleyDiam (unionCounterexampleX n) : ℚ)) := by
  have hconst : EventuallyIsQuasiPolynomial ℚ (fun _ : ℕ ↦ (2 : ℚ)) :=
    (isQuasiPolynomialOfPeriod_const (R := ℚ) (2 : ℚ)).isQuasiPolynomial.eventually
  exact hconst.congr_eventually (M := 4) fun n hn ↦ by
    rw [cayleyDiam_unionCounterexampleX hn]
    norm_num

/-- The Cayley diameters of `unionCounterexampleY` are eventually quasipolynomial over `ℚ`. -/
theorem eventuallyIsQuasiPolynomial_unionCounterexampleY :
    EventuallyIsQuasiPolynomial ℚ (fun n ↦ (cayleyDiam (unionCounterexampleY n) : ℚ)) := by
  have hconst : EventuallyIsQuasiPolynomial ℚ (fun _ : ℕ ↦ (2 : ℚ)) :=
    (isQuasiPolynomialOfPeriod_const (R := ℚ) (2 : ℚ)).isQuasiPolynomial.eventually
  exact hconst.congr_eventually (M := 4) fun n hn ↦ by
    rw [cayleyDiam_unionCounterexampleY hn]
    norm_num

/-- The Cayley diameters of `unionCounterexampleX n ∪ unionCounterexampleY n` are not eventually
quasipolynomial over `ℚ`. -/
theorem not_eventuallyIsQuasiPolynomial_unionCounterexample :
    ¬ EventuallyIsQuasiPolynomial ℚ
        (fun n ↦ (cayleyDiam (unionCounterexampleX n ∪ unionCounterexampleY n) : ℚ)) := by
  intro hqp
  obtain ⟨T, hTqp⟩ := (eventuallyIsQuasiPolynomial_def (R := ℚ)).mp hqp
  obtain ⟨hT, N, P, hP⟩ := (eventuallyIsQuasiPolynomialOfPeriod_def (R := ℚ)).mp hTqp
  let m : ℕ := max (max N 4) T
  have hmN : N ≤ m := le_trans (le_max_left N 4) (le_max_left _ T)
  have hm4 : 4 ≤ m := le_trans (le_max_right N 4) (le_max_left _ T)
  have hmT : T ≤ m := le_max_right _ T
  let r : Fin T := ⟨(m * m) % T, Nat.mod_lt _ hT⟩
  let s : ℕ → ℕ := fun k ↦ (m + k * T) * (m + k * T)
  have hs_eval : ∀ k : ℕ,
      (P r).eval ((s k : ℕ) : ℚ) = (Polynomial.C (2 : ℚ)).eval ((s k : ℕ) : ℚ) := by
    intro k
    have hsk_ge : m * m ≤ s k :=
      Nat.mul_le_mul (Nat.le_add_right m _) (Nat.le_add_right m _)
    have hm_sq : m ≤ m * m := Nat.le_mul_self m
    have hsk_N : N ≤ s k := by omega
    have hsk_4 : 4 ≤ s k := by omega
    have hsk_mod : s k % T = (m * m) % T := by
      have hdecomp : s k = m * m + (2 * m * k + k * k * T) * T := by
        dsimp only [s]
        ring
      rw [hdecomp, Nat.add_mul_mod_self_right]
    have hsk_fin : (⟨s k % T, Nat.mod_lt _ hT⟩ : Fin T) = r := Fin.ext hsk_mod
    have hsk_sq : IsSquare (s k) := ⟨m + k * T, rfl⟩
    have heq := hP (s k) hsk_N
    rw [hsk_fin, cayleyDiam_unionCounterexample_of_isSquare hsk_4 hsk_sq] at heq
    simp only [Nat.cast_ofNat] at heq
    rw [Polynomial.eval_C]
    exact heq.symm
  let f : ℕ → ℚ := fun k ↦ ((s k : ℕ) : ℚ)
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ hk
    have hs_eq : s k₁ = s k₂ := Nat.cast_injective hk
    dsimp only [s] at hs_eq
    have hlin : m + k₁ * T = m + k₂ * T :=
      (Nat.pow_left_inj (by omega : 2 ≠ 0)).mp (by simpa [sq] using hs_eq)
    have hmul : k₁ * T = k₂ * T := by omega
    exact Nat.eq_of_mul_eq_mul_right hT hmul
  have hinf : Set.Infinite {x : ℚ | (P r).eval x = (Polynomial.C (2 : ℚ)).eval x} :=
    (Set.infinite_range_of_injective hf_inj).mono (by
      rintro x ⟨k, rfl⟩
      exact hs_eval k)
  have hPr : P r = Polynomial.C (2 : ℚ) := Polynomial.eq_of_infinite_eval_eq (P r) _ hinf
  let n₀ : ℕ := m * m + T
  have hm_sq : m ≤ m * m := Nat.le_mul_self m
  have hn₀_N : N ≤ n₀ := by dsimp only [n₀]; omega
  have hn₀_4 : 4 ≤ n₀ := by dsimp only [n₀]; omega
  have hn₀_fin : (⟨n₀ % T, Nat.mod_lt _ hT⟩ : Fin T) = r :=
    Fin.ext (Nat.add_mod_right (m * m) T)
  have hn₀_not_sq : ¬ IsSquare n₀ := by
    rintro ⟨k, hk⟩
    have hlt1 : m * m < k * k := by dsimp only [n₀] at hk; omega
    have hmk : m < k := by nlinarith
    have hlt2 : k * k < (m + 1) * (m + 1) := by dsimp only [n₀] at hk; nlinarith
    nlinarith
  have hfinal := hP n₀ hn₀_N
  rw [hn₀_fin, hPr, Polynomial.eval_C,
    cayleyDiam_unionCounterexample_of_not_isSquare hn₀_4 hn₀_not_sq] at hfinal
  norm_num at hfinal

/-- There exist two sequences `X, Y` of conjugation-invariant, inverse-closed generating sets of
`Perm (Fin n)` (for all `n ≥ 4`) whose Cayley diameters are eventually quasipolynomial over `ℚ`,
yet the Cayley diameters of their pointwise union `X n ∪ Y n` are not eventually quasipolynomial
over `ℚ`. -/
theorem exists_conjInvariant_union_not_eventuallyIsQuasiPolynomial :
    ∃ X Y : (n : ℕ) → Set (Perm (Fin n)),
      (∀ n π g, g ∈ X n → π * g * π⁻¹ ∈ X n) ∧
      (∀ n π g, g ∈ Y n → π * g * π⁻¹ ∈ Y n) ∧
      (∀ n g, g ∈ X n → g⁻¹ ∈ X n) ∧
      (∀ n g, g ∈ Y n → g⁻¹ ∈ Y n) ∧
      (∀ n, 4 ≤ n → Subgroup.closure (X n) = ⊤) ∧
      (∀ n, 4 ≤ n → Subgroup.closure (Y n) = ⊤) ∧
      EventuallyIsQuasiPolynomial ℚ (fun n ↦ (cayleyDiam (X n) : ℚ)) ∧
      EventuallyIsQuasiPolynomial ℚ (fun n ↦ (cayleyDiam (Y n) : ℚ)) ∧
      ¬ EventuallyIsQuasiPolynomial ℚ (fun n ↦ (cayleyDiam (X n ∪ Y n) : ℚ)) :=
  ⟨unionCounterexampleX, unionCounterexampleY,
    fun _ _ _ hg ↦ conj_mem_unionCounterexampleX hg,
    fun _ _ _ hg ↦ conj_mem_unionCounterexampleY hg,
    fun _ _ hg ↦ inv_mem_unionCounterexampleX hg,
    fun _ _ hg ↦ inv_mem_unionCounterexampleY hg,
    fun _ hn ↦ closure_unionCounterexampleX_eq_top hn,
    fun _ hn ↦ closure_unionCounterexampleY_eq_top hn,
    eventuallyIsQuasiPolynomial_unionCounterexampleX,
    eventuallyIsQuasiPolynomial_unionCounterexampleY,
    not_eventuallyIsQuasiPolynomial_unionCounterexample⟩

end Counterexample

end Papers.arxiv_2610_08385
