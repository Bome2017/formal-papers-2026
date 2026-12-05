module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Korbelář, Jiří Tolar, "Structure
   of Clifford groups of composite finite quantum systems", arXiv:2606.08215 (v1),
   https://arxiv.org/abs/2606.08215. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2606_08215.DivisibleByFour
public import Papers.arxiv_2606_08215.TwoModFour
import Mathlib.Data.DFinsupp.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Algebra.DirectSum.Basic

/-!
# The Introduction Conjecture for Finite Abelian Configuration Spaces

This module combines the non-splitting theorem for $4 \mid \prod_i d_i$ (`DivisibleByFour`,
Theorem 5.2), the splitting theorem for $\prod_i d_i \equiv 2 \pmod 4$ (`TwoModFour`,
Theorem 6.2), the odd-order Weil splitting (`OddOrderSplitting`), and the extension-isomorphism
invariance of Section 3 (`ExactSequences`, Proposition 3.1) to prove the main conjecture stated
in the Introduction of `arXiv:2606.08215v1`.

All results in this module are proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.08215».clifford_projClifford_tfae`: full equivalence between linear
  Clifford splitting, projective Clifford splitting, and `¬ 4 ∣ ∏ i, d i`.
* `Papers.«arxiv-2606.08215».clifford_projClifford_tfae_of_even`: even-order TFAE equivalence
  with `(∏ i, d i) % 4 = 2`.
* `Papers.«arxiv-2606.08215».exists_addEquiv_pi_zmod`,
  `Papers.«arxiv-2606.08215».clifford_splitting_iff_of_both_addEquiv`,
  `Papers.«arxiv-2606.08215».projClifford_splitting_iff_of_both_addEquiv`,
  `Papers.«arxiv-2606.08215».nat_card_eq_prod_of_addEquiv`: realization of any finite abelian
  group $A$ as $\bigoplus_{i=1}^k \mathbb{Z}_{d_i}$ with $d_i > 1$ and decomposition
  invariance of splitting.
* `Papers.«arxiv-2606.08215».introduction_conjecture`,
  `Papers.«arxiv-2606.08215».introduction_conjecture_exists`: the Introduction Conjecture for
  arbitrary finite abelian groups of even order.
* `Papers.«arxiv-2606.08215».nonvacuity_cyclic_four`,
  `Papers.«arxiv-2606.08215».nonvacuity_composite_four`,
  `Papers.«arxiv-2606.08215».nonvacuity_two_mod_four`,
  `Papers.«arxiv-2606.08215».nonvacuity_odd_order`,
  `Papers.«arxiv-2606.08215».nonvacuity_conjecture_zmod6`: joint non-vacuity checks on concrete
  non-degenerate quantum systems.

## Source correspondence

* `arXiv:2606.08215v1`, Introduction Conjecture (lines 178–196), together with Theorems 5.2
  (`\label{main_theorem_1}`) and 6.2 (`\label{main_theorem_2}`).
-/

public section

namespace Papers.arxiv_2606_08215

open scoped DirectSum

private lemma tfae_three {P Q R : Prop} (hPQ : P → Q) (hQR : Q → R) (hRP : R → P) :
    List.TFAE [P, Q, R] := by
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · rfl
  · exact ⟨hPQ, fun hq ↦ hRP (hQR hq)⟩
  · exact ⟨fun hp ↦ hQR (hPQ hp), hRP⟩
  · exact ⟨fun hq ↦ hRP (hQR hq), hPQ⟩
  · rfl
  · exact ⟨hQR, fun hr ↦ hPQ (hRP hr)⟩
  · exact ⟨hRP, fun hp ↦ hQR (hPQ hp)⟩
  · exact ⟨fun hr ↦ hPQ (hRP hr), hQR⟩
  · rfl

/-! ### Main TFAE characterizations on cyclic tuples -/

/-- Complete splitting characterization for composite Clifford extensions: over any tuple of
positive subsystem dimensions `d`, right splitting of `cliffordExtension d`, right splitting of
`projCliffordExtension d`, and non-divisibility `¬ 4 ∣ ∏ i, d i` are equivalent. -/
theorem clifford_projClifford_tfae {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    List.TFAE [Nonempty (cliffordExtension d).Splitting,
      Nonempty (projCliffordExtension d).Splitting, ¬ 4 ∣ ∏ i, d i] := by
  refine tfae_three ?_ ?_ ?_
  · exact nonempty_projClifford_splitting_of_clifford_splitting d
  · intro ⟨s⟩ h4
    exact (four_dvd_prod_isEmpty_projCliffordSplitting d h4).false s
  · intro hnot4
    rw [Nat.dvd_iff_mod_eq_zero] at hnot4
    by_cases hmod : (∏ i, d i) % 4 = 2
    · exact two_mod_four_nonempty_cliffordSplitting d hmod
    · have hodd : Odd (∏ i, d i) := Nat.odd_iff.mpr (by omega)
      exact oddOrderClifford_nonempty_splitting d hodd

/-- Introduction Conjecture on cyclic tuples of even total dimension: when `Even (∏ i, d i)`,
right splitting of `cliffordExtension d`, right splitting of `projCliffordExtension d`, and
`(∏ i, d i) % 4 = 2` are equivalent. -/
theorem clifford_projClifford_tfae_of_even {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (hN : Even (∏ i, d i)) :
    List.TFAE [Nonempty (cliffordExtension d).Splitting,
      Nonempty (projCliffordExtension d).Splitting, (∏ i, d i) % 4 = 2] := by
  refine tfae_three ?_ ?_ ?_
  · exact nonempty_projClifford_splitting_of_clifford_splitting d
  · intro ⟨s⟩
    have hnot4 : ¬ 4 ∣ ∏ i, d i := fun h4 ↦
      (four_dvd_prod_isEmpty_projCliffordSplitting d h4).false s
    rw [Nat.dvd_iff_mod_eq_zero] at hnot4
    have hev : (∏ i, d i) % 2 = 0 := Nat.even_iff.mp hN
    omega
  · exact two_mod_four_nonempty_cliffordSplitting d

/-! ### Finite abelian realization and decomposition independence -/

/-- Structure theorem realization: every finite abelian group `A` is additively isomorphic to
`∀ i : Fin k, ZMod (d i)` for some `k : ℕ` and nontrivial cyclic orders `1 < d i`. -/
theorem exists_addEquiv_pi_zmod (A : Type*) [AddCommGroup A] [Finite A] :
    ∃ (k : ℕ) (d : Fin k → ℕ),
      (∀ i, 1 < d i) ∧ Nonempty (A ≃+ ∀ i : Fin k, ZMod (d i)) := by
  obtain ⟨ι, hι, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' A
  let σ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let d : Fin (Fintype.card ι) → ℕ := fun j ↦ n (σ.symm j)
  have hd : ∀ j, 1 < d j := fun j ↦ hn (σ.symm j)
  let eCongr : (⨁ i : ι, ZMod (n i)) ≃+ ⨁ j : Fin (Fintype.card ι), ZMod (d j) :=
    DirectSum.equivCongrLeft σ
  let eProd : (⨁ j : Fin (Fintype.card ι), ZMod (d j)) ≃+
      (∀ j : Fin (Fintype.card ι), ZMod (d j)) :=
    { toEquiv := DFinsupp.equivFunOnFintype
      map_add' := fun x y ↦ funext fun _ ↦ rfl }
  exact ⟨Fintype.card ι, d, hd, ⟨(e.trans eCongr).trans eProd⟩⟩

/-- Decomposition independence for linear Clifford splittings: any two cyclic decompositions of
the same finite abelian configuration space `A` have simultaneously splitting linear Clifford
extensions. -/
theorem clifford_splitting_iff_of_both_addEquiv {A : Type*} [AddCommGroup A]
    {k₁ k₂ : ℕ} (d₁ : Fin k₁ → ℕ) (d₂ : Fin k₂ → ℕ)
    [∀ i, NeZero (d₁ i)] [∀ j, NeZero (d₂ j)]
    (h₁ : Nonempty (A ≃+ ∀ i : Fin k₁, ZMod (d₁ i)))
    (h₂ : Nonempty (A ≃+ ∀ j : Fin k₂, ZMod (d₂ j))) :
    Nonempty (cliffordExtension d₁).Splitting ↔
      Nonempty (cliffordExtension d₂).Splitting := by
  obtain ⟨e₁⟩ := h₁
  obtain ⟨e₂⟩ := h₂
  exact cliffordExtension_nonempty_splitting_iff_of_addEquiv d₁ d₂ (e₁.symm.trans e₂)

/-- Decomposition independence for projective Clifford splittings: any two cyclic decompositions
of the same finite abelian configuration space `A` have simultaneously splitting projective
Clifford extensions. -/
theorem projClifford_splitting_iff_of_both_addEquiv {A : Type*} [AddCommGroup A]
    {k₁ k₂ : ℕ} (d₁ : Fin k₁ → ℕ) (d₂ : Fin k₂ → ℕ)
    [∀ i, NeZero (d₁ i)] [∀ j, NeZero (d₂ j)]
    (h₁ : Nonempty (A ≃+ ∀ i : Fin k₁, ZMod (d₁ i)))
    (h₂ : Nonempty (A ≃+ ∀ j : Fin k₂, ZMod (d₂ j))) :
    Nonempty (projCliffordExtension d₁).Splitting ↔
      Nonempty (projCliffordExtension d₂).Splitting := by
  obtain ⟨e₁⟩ := h₁
  obtain ⟨e₂⟩ := h₂
  exact projCliffordExtension_nonempty_splitting_iff_of_addEquiv d₁ d₂ (e₁.symm.trans e₂)

/-- Cardinality of a finite abelian group `A` equals `∏ i, d i` for any cyclic product
realization `A ≃+ ∀ i, ZMod (d i)` with positive `d i`. -/
theorem nat_card_eq_prod_of_addEquiv {A : Type*} [AddCommGroup A]
    {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (hA : Nonempty (A ≃+ ∀ i : Fin k, ZMod (d i))) :
    Nat.card A = ∏ i, d i := by
  obtain ⟨e⟩ := hA
  rw [Nat.card_congr e.toEquiv, Nat.card_pi]
  simp

/-! ### The Introduction Conjecture for finite abelian groups of even order -/

/-- Introduction Conjecture (for every cyclic decomposition): for any finite abelian
configuration space `A` of even cardinality and any cyclic realization
`A ≃+ ∀ i, ZMod (d i)`, right splitting of the linear Clifford extension, right splitting of
the projective Clifford extension, and `Nat.card A % 4 = 2` are equivalent. -/
theorem introduction_conjecture (A : Type*) [AddCommGroup A] [Finite A]
    (hA : Even (Nat.card A)) :
    ∀ {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)],
      Nonempty (A ≃+ ∀ i : Fin k, ZMod (d i)) →
      List.TFAE [Nonempty (cliffordExtension d).Splitting,
        Nonempty (projCliffordExtension d).Splitting, Nat.card A % 4 = 2] := by
  intro k d _ ⟨e⟩
  have hcard : Nat.card A = ∏ i, d i := by
    rw [@Nat.card_eq_fintype_card A (Fintype.ofFinite A),
      @Fintype.card_congr A _ (Fintype.ofFinite A) _ e.toEquiv, Fintype.card_pi]
    simp
  rw [hcard] at hA ⊢
  exact clifford_projClifford_tfae_of_even d hA

/-- Introduction Conjecture (existential realization): every finite abelian configuration space
`A` of even cardinality admits a nontrivial cyclic realization `A ≃+ ∀ i, ZMod (d i)` with
`∀ i, 1 < d i` satisfying the three-way splitting equivalence. -/
theorem introduction_conjecture_exists (A : Type*) [AddCommGroup A] [Finite A]
    (hA : Even (Nat.card A)) :
    ∃ (k : ℕ) (d : Fin k → ℕ) (_ : ∀ i, NeZero (d i)),
      (∀ i, 1 < d i) ∧
      Nonempty (A ≃+ ∀ i : Fin k, ZMod (d i)) ∧
      List.TFAE [Nonempty (cliffordExtension d).Splitting,
        Nonempty (projCliffordExtension d).Splitting, Nat.card A % 4 = 2] := by
  obtain ⟨k, d, hd_gt, heq⟩ := exists_addEquiv_pi_zmod A
  have hnz : ∀ i, NeZero (d i) := fun i ↦ ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one (hd_gt i))⟩
  exact ⟨k, d, hnz, hd_gt, heq, introduction_conjecture A hA d heq⟩

/-! ### Joint non-vacuity checks on concrete non-degenerate systems -/

/-- Non-vacuity check for Theorem 5.1 (single qudit of dimension `4`): `d = ![4]` satisfies
`4 ∣ ∏ i, d i` and admits no projective Clifford splitting. -/
theorem nonvacuity_cyclic_four :
    (4 ∣ ∏ i : Fin 1, (![4] : Fin 1 → ℕ) i) ∧
    IsEmpty (projCliffordExtension ![4]).Splitting := by
  have h4 : 4 ∣ ∏ i : Fin 1, (![4] : Fin 1 → ℕ) i := by decide
  exact ⟨h4, cyclic_four_dvd_isEmpty_projCliffordSplitting 4 (by decide)⟩

/-- Non-vacuity check for Theorem 5.2 (composite system `[2, 2]`): satisfies `2 ≤ 2`,
`∀ i, 2 ≤ d i`, `4 ∣ ∏ i, d i`, and non-existence of both linear and projective splittings. -/
theorem nonvacuity_composite_four :
    (2 : ℕ) ≤ 2 ∧
    (∀ i : Fin 2, 2 ≤ (![2, 2] : Fin 2 → ℕ) i) ∧
    (4 ∣ ∏ i : Fin 2, (![2, 2] : Fin 2 → ℕ) i) ∧
    IsEmpty (cliffordExtension ![2, 2]).Splitting ∧
    IsEmpty (projCliffordExtension ![2, 2]).Splitting := by
  have hge : ∀ i : Fin 2, 2 ≤ (![2, 2] : Fin 2 → ℕ) i := by decide
  have h4 : 4 ∣ ∏ i : Fin 2, (![2, 2] : Fin 2 → ℕ) i := by decide
  exact ⟨le_rfl, hge, h4, four_dvd_prod_isEmpty_splittings ![2, 2] h4⟩

/-- Non-vacuity check for Theorem 6.2 (composite system `[2, 3]`): satisfies `∀ i, 2 ≤ d i`,
`(∏ i, d i) % 4 = 2`, and existence of both linear and projective splittings. -/
theorem nonvacuity_two_mod_four :
    (∀ i : Fin 2, 2 ≤ (![2, 3] : Fin 2 → ℕ) i) ∧
    (∏ i : Fin 2, (![2, 3] : Fin 2 → ℕ) i) % 4 = 2 ∧
    Nonempty (cliffordExtension ![2, 3]).Splitting ∧
    Nonempty (projCliffordExtension ![2, 3]).Splitting := by
  have hge : ∀ i : Fin 2, 2 ≤ (![2, 3] : Fin 2 → ℕ) i := by decide
  have hmod : (∏ i : Fin 2, (![2, 3] : Fin 2 → ℕ) i) % 4 = 2 := by decide
  exact ⟨hge, hmod, two_mod_four_nonempty_splittings ![2, 3] hmod⟩

/-- Non-vacuity check for odd-order composite splitting (system `[3, 3]`): satisfies
`∀ i, 2 ≤ d i`, `Odd (∏ i, d i)`, and existence of both linear and projective splittings. -/
theorem nonvacuity_odd_order :
    (∀ i : Fin 2, 2 ≤ (![3, 3] : Fin 2 → ℕ) i) ∧
    Odd (∏ i : Fin 2, (![3, 3] : Fin 2 → ℕ) i) ∧
    Nonempty (cliffordExtension ![3, 3]).Splitting ∧
    Nonempty (projCliffordExtension ![3, 3]).Splitting := by
  have hge : ∀ i : Fin 2, 2 ≤ (![3, 3] : Fin 2 → ℕ) i := by decide
  have hodd : Odd (∏ i : Fin 2, (![3, 3] : Fin 2 → ℕ) i) := by decide
  exact ⟨hge, hodd, oddOrderClifford_nonempty_splitting ![3, 3] hodd,
    oddOrderProjClifford_nonempty_splitting ![3, 3] hodd⟩

/-- Non-vacuity check for the Introduction Conjecture on `ZMod 6`: `Even (Nat.card (ZMod 6))`,
`Nat.card (ZMod 6) % 4 = 2`, and `Nonempty (ZMod 6 ≃+ ∀ i : Fin 1, ZMod (![6] i))`. -/
theorem nonvacuity_conjecture_zmod6 :
    Even (Nat.card (ZMod 6)) ∧
    Nat.card (ZMod 6) % 4 = 2 ∧
    Nonempty (ZMod 6 ≃+ ∀ i : Fin 1, ZMod ((![6] : Fin 1 → ℕ) i)) := by
  have hcard : Nat.card (ZMod 6) = 6 := Nat.card_zmod 6
  have hev : Even (Nat.card (ZMod 6)) := by rw [hcard]; exact ⟨3, rfl⟩
  have hmod : Nat.card (ZMod 6) % 4 = 2 := by rw [hcard]
  let e : ZMod 6 ≃+ ∀ i : Fin 1, ZMod ((![6] : Fin 1 → ℕ) i) :=
    { toFun := fun x i ↦ (Fin.eq_zero i).symm ▸ x
      invFun := fun f ↦ f 0
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun i ↦ by
        obtain rfl : i = 0 := Fin.eq_zero i
        rfl
      map_add' := fun x y ↦ funext fun i ↦ by
        obtain rfl : i = 0 := Fin.eq_zero i
        rfl }
  exact ⟨hev, hmod, ⟨e⟩⟩

end Papers.arxiv_2606_08215
