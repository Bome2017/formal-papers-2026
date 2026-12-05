module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Miller, "Primary decompositions via
   exponent matrices", arXiv:2609.25409, https://arxiv.org/abs/2609.25409. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25409.IrreducibleDecomposition

import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Alexander Duality and Irreducible Primary Decompositions of Monomial Ideals

This module formalizes Section 2.1.2 (Alexander duality for monomial ideals) and Example
`\ref{exm-alexanderduality}` from Jacob Miller's *Primary decompositions via exponent matrices*
(`arXiv:2609.25409`), under standard Lean axioms.

Given an upper-bound exponent vector `a : V →₀ ℕ` dominating every minimal monomial generator of a
monomial ideal `I` in `MvPolynomial V K` over a finite variable type `V`, `alexDiff a b` maps
coordinate `i` to `a i + 1 - b i` when `b i > 0` and `0` when `b i = 0`, and the Alexander dual
`alexDual K a I` is the intersection of `purePowerIdeal K (alexDiff a b)` over minimal monomial
exponents `b` of `I`. Applying `alexDual K a` twice recovers `I`, expressing `I` as a minimal
irreducible — and over an integral domain `K`, primary — decomposition into pure variable-power
ideals indexed by the minimal monomial generators of `alexDual K a I`.

## Main declarations

- **Alexander difference on exponent vectors**: `alexDiff`, `alexDiff_def`, `alexDiff_apply`,
  `alexDiff_le`, `alexDiff_zero`, `support_alexDiff_of_le`, `alexDiff_alexDiff_of_le`, and
  `purePowerIdeal_alexDiff_le_iff`.
- **Alexander dual and involutive decomposition**: `alexDual`, `alexDual_def`,
  `isMonomialIdeal_alexDual`, `mem_monomialUpperSet_alexDual_iff`,
  `minimalMonomialExponents_alexDual_le`, `alexDual_alexDual`,
  `eq_iInf_alexDual_purePowerIdeal`, `alexDual_irreducible_primary_decomposition`, and
  `exists_isMinimalIrreducibleDecomposition_alexDual`.
- **Literal formula discrepancy witness**: `literalAlexDiff`, `literalAlexDiff_def`,
  `literalAlexDiff_apply`, `literalAlexDual`, `literalAlexDual_def`, and
  `literalAlexDiff_counterexample`.
- **Worked example**: `exm_alexanderduality`.

## Source correspondence

- Section 2.1.2 (`Primary_decompositions_via_exponent_matrices.tex:114-131`):
  `alexDiff`, `alexDual`, `alexDual_alexDual`, `eq_iInf_alexDual_purePowerIdeal`,
  `alexDual_irreducible_primary_decomposition`,
  `exists_isMinimalIrreducibleDecomposition_alexDual`.
- Example `\label{exm-alexanderduality}`
  (`Primary_decompositions_via_exponent_matrices.tex:133-135`): `exm_alexanderduality`.

## Formalization Notes

In Section 2.1.2 (`Primary_decompositions_via_exponent_matrices.tex:118-121`, `arXiv:2609.25409`),
the coordinatewise formula for `a_i \ b_i` prints `a_1 + 1 - b_1` (with fixed subscript `1`) rather
than `a_i + 1 - b_i` in the `b_i > 0` branch, whereas the subsequent worked calculation in Example
`\ref{exm-alexanderduality}` (`lines 133-135`) evaluates `a_i + 1 - b_i` coordinatewise. Under the
literal `a_1 + 1 - b_1` definition (`literalAlexDiff` and `literalAlexDual`),
`literalAlexDiff_counterexample` shows on `I = ⟨x^2 y, y z^2⟩` and `a = (2, 1, 2)` in `ℚ[x, y, z]`
that every minimal generator of `I` divides `x^2 y z^2`, yet `(I^[a])^[a] ≠ I`. All main
declarations (`alexDiff`, `alexDual`) use the index-consistent formula `a_i + 1 - b_i`.
-/

@[expose] public section

namespace Papers.arxiv_2609_25409

open MvPolynomial

/-! ### 1. Private monomial and three-variable helpers -/

section Helpers

private lemma support_monomial_one {V K : Type*} [CommSemiring K] [Nontrivial K] (α : V →₀ ℕ) :
    (monomial α (1 : K)).support = {α} := by
  classical
  rw [support_monomial, ite_eq_right_iff.mpr fun h ↦ False.elim (one_ne_zero h)]

private lemma monomial_one_mem_span_monomial_image_iff {V K : Type*} [CommSemiring K]
    [Nontrivial K] {S : Set (V →₀ ℕ)} {β : V →₀ ℕ} :
    monomial β (1 : K) ∈ Ideal.span ((fun α : V →₀ ℕ ↦ monomial α (1 : K)) '' S) ↔
      ∃ α ∈ S, α ≤ β := by
  rw [mem_ideal_span_monomial_image, support_monomial_one]
  simp

private lemma span_two_eq_monomial_image {V K : Type*} [CommSemiring K]
    {p₁ p₂ : MvPolynomial V K} {a₁ a₂ : V →₀ ℕ}
    (h1 : p₁ = monomial a₁ 1) (h2 : p₂ = monomial a₂ 1) :
    Ideal.span {p₁, p₂} =
      Ideal.span ((fun α : V →₀ ℕ ↦ monomial α (1 : K)) '' {a₁, a₂}) := by
  rw [h1, h2, Set.image_pair]

private lemma minimalExponents_two {V K : Type*} [CommSemiring K] [Nontrivial K]
    {I : Ideal (MvPolynomial V K)} {a₁ a₂ : V →₀ ℕ}
    (hI : I = Ideal.span ((fun α : V →₀ ℕ ↦ monomial α (1 : K)) '' {a₁, a₂}))
    (h12 : ¬ a₁ ≤ a₂) (h21 : ¬ a₂ ≤ a₁) :
    minimalMonomialExponents I = {a₁, a₂} := by
  refine ((hI ▸ isMonomialIdeal_span_monomial_image _).eq_minimalMonomialExponents_iff.mpr
    ⟨?_, hI⟩).symm
  intro α hα β hβ hne hle
  rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl
  · exact hne rfl
  · exact h12 hle
  · exact h21 hle
  · exact hne rfl

private lemma minimalFinset_two {V K : Type*} [Finite V] [DecidableEq V] [CommSemiring K]
    [Nontrivial K] {I : Ideal (MvPolynomial V K)} {a₁ a₂ : V →₀ ℕ}
    (hI : I = Ideal.span ((fun α : V →₀ ℕ ↦ monomial α (1 : K)) '' {a₁, a₂}))
    (h12 : ¬ a₁ ≤ a₂) (h21 : ¬ a₂ ≤ a₁) :
    minimalMonomialFinset I = {a₁, a₂} := by
  ext α; rw [mem_minimalMonomialFinset_iff, minimalExponents_two hI h12 h21]; simp

private lemma purePowerIdeal_single {V K : Type*} [CommSemiring K]
    (i : V) {m : ℕ} (hm : m ≠ 0) :
    purePowerIdeal K (Finsupp.single i m) = Ideal.span {X i ^ m} := by
  classical
  have hs : (Finsupp.single i m).support = {i} := by
    ext k; simp only [Finsupp.mem_support_iff, Finset.mem_singleton]
    by_cases hki : k = i <;> simp_all
  rw [purePowerIdeal_def, hs, Finset.coe_singleton, Set.image_singleton, Finsupp.single_eq_same]

private lemma purePowerIdeal_single_add_single {V K : Type*} [CommSemiring K]
    {i j : V} (hij : i ≠ j) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    purePowerIdeal K (Finsupp.single i m + Finsupp.single j n) =
      Ideal.span {X i ^ m, X j ^ n} := by
  classical
  have hs : (Finsupp.single i m + Finsupp.single j n).support = {i, j} := by
    ext k
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert, Finset.mem_singleton]
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all
  rw [purePowerIdeal_def, hs, Finset.coe_insert, Finset.coe_singleton, Set.image_pair]
  simp [Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne hij.symm]

private noncomputable def vec3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

private lemma vec3_le_iff {a b c : ℕ} {β : Fin 3 →₀ ℕ} :
    vec3 a b c ≤ β ↔ a ≤ β 0 ∧ b ≤ β 1 ∧ c ≤ β 2 := by
  refine ⟨fun h ↦ ⟨by simpa [vec3] using h 0, by simpa [vec3] using h 1,
    by simpa [vec3] using h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ ?_⟩
  fin_cases i <;> simp [vec3, h0, h1, h2]

private lemma monomial_vec3_one {K : Type*} [CommSemiring K] (a b c : ℕ) :
    monomial (vec3 a b c) (1 : K) = X 0 ^ a * X 1 ^ b * X 2 ^ c := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial,
    monomial_mul_monomial, monomial_mul_monomial, mul_one, mul_one, vec3]

end Helpers

/-! ### 2. Alexander difference and Alexander duality -/

section AlexanderDuality

/-- Coordinatewise Alexander difference `a \ b` on exponent vectors, sending coordinate `i` to
`a i + 1 - b i` if `b i > 0` and `0` if `b i = 0`. -/
noncomputable def alexDiff {V : Type*} (a b : V →₀ ℕ) : V →₀ ℕ :=
  Finsupp.zipWith (fun x y ↦ if y > 0 then x + 1 - y else 0) (by simp) a b

/-- Definitional unfolding of `alexDiff`. -/
lemma alexDiff_def {V : Type*} (a b : V →₀ ℕ) :
    alexDiff a b =
      Finsupp.zipWith (fun x y ↦ if y > 0 then x + 1 - y else 0) (by simp) a b := rfl

/-- Coordinatewise evaluation of `alexDiff a b`. -/
@[simp, grind =] lemma alexDiff_apply {V : Type*} (a b : V →₀ ℕ) (i : V) :
    alexDiff a b i = if b i > 0 then a i + 1 - b i else 0 :=
  Finsupp.zipWith_apply

/-- Every Alexander difference `alexDiff a b` satisfies `alexDiff a b ≤ a`. -/
theorem alexDiff_le {V : Type*} (a b : V →₀ ℕ) : alexDiff a b ≤ a := fun i ↦ by
  rw [alexDiff_apply]; split_ifs <;> omega

/-- Evaluating `alexDiff a` at `0` yields `0`. -/
@[simp, grind =] theorem alexDiff_zero {V : Type*} (a : V →₀ ℕ) : alexDiff a 0 = 0 := by
  ext i; simp

/-- When `b ≤ a`, `alexDiff a b` has the exact same variable support as `b`. -/
theorem support_alexDiff_of_le {V : Type*} {a b : V →₀ ℕ} (hba : b ≤ a) :
    (alexDiff a b).support = b.support := by
  ext i
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, alexDiff_apply]
  have := hba i
  split_ifs <;> omega

/-- When `b ≤ a`, `alexDiff a` is involutive on `b`: `alexDiff a (alexDiff a b) = b`. -/
theorem alexDiff_alexDiff_of_le {V : Type*} {a b : V →₀ ℕ} (hba : b ≤ a) :
    alexDiff a (alexDiff a b) = b := by
  ext i; rw [alexDiff_apply, alexDiff_apply]; have := hba i; split_ifs <;> omega

/-- Over `[Nontrivial K]`, for exponents `b₁, b₂ ≤ a`, containment of pure variable-power ideals
`purePowerIdeal K (alexDiff a b₁) ≤ purePowerIdeal K (alexDiff a b₂)` holds if and only if
`b₁ ≤ b₂`. -/
theorem purePowerIdeal_alexDiff_le_iff {V K : Type*} [CommSemiring K] [Nontrivial K]
    {a b₁ b₂ : V →₀ ℕ} (hb₁ : b₁ ≤ a) (hb₂ : b₂ ≤ a) :
    purePowerIdeal K (alexDiff a b₁) ≤ purePowerIdeal K (alexDiff a b₂) ↔ b₁ ≤ b₂ := by
  rw [purePowerIdeal_le_purePowerIdeal_iff]
  constructor
  · intro h i
    have h1 := hb₁ i
    have h2 := hb₂ i
    by_cases hpos : 0 < b₁ i
    · have hne : alexDiff a b₁ i ≠ 0 := by rw [alexDiff_apply]; split_ifs <;> omega
      obtain ⟨hne2, hle⟩ := h i hne
      rw [alexDiff_apply] at hne2
      rw [alexDiff_apply, alexDiff_apply] at hle
      split_ifs at hne2 hle <;> omega
    · omega
  · intro hle i hne
    have h1 := hb₁ i
    have h2 := hb₂ i
    have h12 := hle i
    rw [alexDiff_apply] at hne ⊢
    rw [alexDiff_apply]
    split_ifs at hne ⊢ <;> omega

/-- Alexander dual `I^[a]` of an ideal `I` with respect to an upper-bound exponent vector
`a : V →₀ ℕ`, defined as the intersection of `purePowerIdeal K (alexDiff a b)` over minimal
monomial exponents `b` of `I`. -/
noncomputable def alexDual {V : Type*} (K : Type*) [CommSemiring K] [Finite V]
    (a : V →₀ ℕ) (I : Ideal (MvPolynomial V K)) : Ideal (MvPolynomial V K) :=
  ⨅ b ∈ minimalMonomialFinset I, purePowerIdeal K (alexDiff a b)

/-- Definitional unfolding of `alexDual`. -/
lemma alexDual_def {V : Type*} (K : Type*) [CommSemiring K] [Finite V]
    (a : V →₀ ℕ) (I : Ideal (MvPolynomial V K)) :
    alexDual K a I = ⨅ b ∈ minimalMonomialFinset I, purePowerIdeal K (alexDiff a b) := rfl

/-- Every Alexander dual `alexDual K a I` is a monomial ideal. -/
theorem isMonomialIdeal_alexDual {V K : Type*} [CommSemiring K] [Finite V]
    (a : V →₀ ℕ) (I : Ideal (MvPolynomial V K)) : IsMonomialIdeal (alexDual K a I) :=
  isMonomialIdeal_iInf fun _ ↦ isMonomialIdeal_iInf fun _ ↦ isMonomialIdeal_purePowerIdeal K _

/-- Exponent upper-set membership criterion for `alexDual K a I` on exponents `c ≤ a`:
`c ∈ monomialUpperSet (alexDual K a I)` iff `monomial (a - c) 1 ∉ I`. -/
theorem mem_monomialUpperSet_alexDual_iff {V K : Type*} [CommSemiring K] [Nontrivial K] [Finite V]
    {I : Ideal (MvPolynomial V K)} {a : V →₀ ℕ}
    (hle : ∀ b ∈ minimalMonomialExponents I, b ≤ a) {c : V →₀ ℕ} (hc : c ≤ a) :
    c ∈ monomialUpperSet (alexDual K a I) ↔ monomial (a - c) (1 : K) ∉ I := by
  rw [mem_monomialUpperSet_iff, alexDual_def, Ideal.mem_iInf]
  simp only [Ideal.mem_iInf, mem_minimalMonomialFinset_iff, ← mem_monomialUpperSet_iff,
    mem_monomialUpperSet_purePowerIdeal_iff]
  have hiff : (∀ b ∈ minimalMonomialExponents I,
      ∃ i ∈ (alexDiff a b).support, alexDiff a b i ≤ c i) ↔
      ∀ b ∈ minimalMonomialExponents I, ¬ (b ≤ a - c) := by
    refine forall₂_congr fun b hb ↦ ?_
    have hba := hle b hb
    constructor
    · rintro ⟨i, hi, hle_i⟩ hbac
      rw [Finsupp.mem_support_iff, alexDiff_apply] at hi
      rw [alexDiff_apply] at hle_i
      have hle_c := hbac i; have hci := hc i; have hbi := hba i
      rw [Finsupp.tsub_apply] at hle_c
      split_ifs at hi hle_i <;> omega
    · intro hnot
      rw [Finsupp.le_iff] at hnot; push Not at hnot
      obtain ⟨i, hlt⟩ := hnot
      have hci := hc i; have hbi := hba i
      rw [Finsupp.tsub_apply] at hlt
      have hbi_pos : 0 < b i := by omega
      refine ⟨i, ?_, ?_⟩
      · rw [Finsupp.mem_support_iff, alexDiff_apply, ite_eq_left_iff.mpr fun h ↦ absurd hbi_pos h]
        omega
      · rw [alexDiff_apply, ite_eq_left_iff.mpr fun h ↦ absurd hbi_pos h]
        omega
  rw [hiff]
  exact ⟨fun hnot hmem ↦ let ⟨b, hb, hble⟩ :=
      exists_minimalMonomialExponents_le (mem_monomialUpperSet_iff.mpr hmem); hnot b hb hble,
    fun hnot b hb hble ↦ hnot (monomial_one_mem_of_le hble hb.prop)⟩

/-- Every minimal monomial exponent of `alexDual K a I` is componentwise `≤ a`. -/
theorem minimalMonomialExponents_alexDual_le {V K : Type*} [CommSemiring K] [Nontrivial K]
    [Finite V] (a : V →₀ ℕ) (I : Ideal (MvPolynomial V K)) {b : V →₀ ℕ}
    (hb : b ∈ minimalMonomialExponents (alexDual K a I)) : b ≤ a := by
  have hinf : b ⊓ a ∈ monomialUpperSet (alexDual K a I) := by
    rw [mem_monomialUpperSet_iff, alexDual_def, Ideal.mem_iInf]
    intro c; rw [Ideal.mem_iInf]; intro hc
    have hb_mem := hb.prop
    rw [mem_monomialUpperSet_iff, alexDual_def, Ideal.mem_iInf] at hb_mem
    obtain ⟨i, hi, hle⟩ :=
      mem_monomialUpperSet_purePowerIdeal_iff.mp (Ideal.mem_iInf.mp (hb_mem c) hc)
    rw [← mem_monomialUpperSet_iff, mem_monomialUpperSet_purePowerIdeal_iff]
    exact ⟨i, hi, by rw [Finsupp.inf_apply, le_inf_iff]; exact ⟨hle, alexDiff_le a c i⟩⟩
  exact (hb.eq_of_le hinf inf_le_left).symm ▸ inf_le_right

/-- **Alexander duality involution.** Over `[CommSemiring K] [Nontrivial K] [Finite V]`, if `I` is
a monomial ideal whose minimal monomial exponents are all `≤ a`, then `(I^[a])^[a] = I`. -/
theorem alexDual_alexDual {V K : Type*} [CommSemiring K] [Nontrivial K] [Finite V]
    {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) {a : V →₀ ℕ}
    (hle : ∀ b ∈ minimalMonomialExponents I, b ≤ a) :
    alexDual K a (alexDual K a I) = I := by
  refine ((isMonomialIdeal_alexDual a (alexDual K a I)).ext_iff hI).mpr fun c ↦ ?_
  have hc_lhs : monomial c (1 : K) ∈ alexDual K a (alexDual K a I) ↔
      monomial (c ⊓ a) (1 : K) ∈ alexDual K a (alexDual K a I) := by
    refine ⟨fun hmem ↦ ?_, fun hmem ↦ monomial_one_mem_of_le inf_le_left hmem⟩
    rw [alexDual_def, Ideal.mem_iInf] at hmem ⊢
    intro b; rw [Ideal.mem_iInf]; intro hb
    have hb_mem := Ideal.mem_iInf.mp (hmem b) hb
    rw [← mem_monomialUpperSet_iff, mem_monomialUpperSet_purePowerIdeal_iff] at hb_mem ⊢
    obtain ⟨i, hi, hle_i⟩ := hb_mem
    exact ⟨i, hi, by rw [Finsupp.inf_apply, le_inf_iff]; exact ⟨hle_i, alexDiff_le a b i⟩⟩
  have hc_rhs : monomial c (1 : K) ∈ I ↔ monomial (c ⊓ a) (1 : K) ∈ I := by
    refine ⟨fun hmem ↦ ?_, fun hmem ↦ monomial_one_mem_of_le inf_le_left hmem⟩
    obtain ⟨b, hb, hbc⟩ := exists_minimalMonomialExponents_le (mem_monomialUpperSet_iff.mpr hmem)
    exact monomial_one_mem_of_le (le_inf hbc (hle b hb)) hb.prop
  have hcancel : a - (a - (c ⊓ a)) = c ⊓ a := Finsupp.ext fun i ↦ by
    simp only [Finsupp.tsub_apply, Finsupp.inf_apply]; exact Nat.sub_sub_self inf_le_right
  rw [hc_lhs, hc_rhs, ← mem_monomialUpperSet_iff,
    mem_monomialUpperSet_alexDual_iff
      (fun b hb ↦ minimalMonomialExponents_alexDual_le a I hb) inf_le_right,
    ← mem_monomialUpperSet_iff, mem_monomialUpperSet_alexDual_iff hle tsub_le_self,
    hcancel, not_not]

/-- **Pure-power intersection formula via Alexander duality.** Over `[CommSemiring K]`,
`[Nontrivial K]`, and `[Finite V]`, if `I` is a monomial ideal with minimal monomial exponents
`≤ a`, then `I` equals the intersection of `purePowerIdeal K (alexDiff a b)` over minimal monomial
exponents `b` of `alexDual K a I`. -/
theorem eq_iInf_alexDual_purePowerIdeal {V K : Type*} [CommSemiring K] [Nontrivial K] [Finite V]
    {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) {a : V →₀ ℕ}
    (hle : ∀ b ∈ minimalMonomialExponents I, b ≤ a) :
    I = ⨅ b ∈ minimalMonomialFinset (alexDual K a I), purePowerIdeal K (alexDiff a b) :=
  (alexDual_alexDual hI hle).symm

/-- **Irreducible and primary decomposition via Alexander duality.** Over an integral domain `K`
and finite variable set `V`, for any monomial ideal `I` whose minimal monomial exponents are `≤ a`,
`I` equals the intersection of `purePowerIdeal K (alexDiff a b)` over minimal monomial exponents `b`
of `alexDual K a I`, and every factor in this intersection is both inf-irreducible and primary. -/
theorem alexDual_irreducible_primary_decomposition {V K : Type*} [CommRing K] [IsDomain K]
    [Finite V] {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) {a : V →₀ ℕ}
    (hle : ∀ b ∈ minimalMonomialExponents I, b ≤ a) :
    I = (⨅ b ∈ minimalMonomialFinset (alexDual K a I), purePowerIdeal K (alexDiff a b)) ∧
      (∀ b ∈ minimalMonomialFinset (alexDual K a I),
        InfIrred (purePowerIdeal K (alexDiff a b)) ∧
          (purePowerIdeal K (alexDiff a b)).IsPrimary) :=
  ⟨eq_iInf_alexDual_purePowerIdeal hI hle, fun b _ ↦
    ⟨infIrred_purePowerIdeal (alexDiff a b), isPrimary_purePowerIdeal K (alexDiff a b)⟩⟩

/-- **Minimal irreducible decomposition via Alexander duality.** Over an integral domain `K` and
finite variable set `V`, the pure variable-power ideals `purePowerIdeal K (alexDiff a b)` indexed
by `b ∈ minimalMonomialExponents (alexDual K a I)` form a finite minimal irreducible decomposition
of `I`. -/
theorem exists_isMinimalIrreducibleDecomposition_alexDual {V K : Type*} [CommRing K] [IsDomain K]
    [Finite V] {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) {a : V →₀ ℕ}
    (hle : ∀ b ∈ minimalMonomialExponents I, b ≤ a) :
    ∃ t : Finset (Ideal (MvPolynomial V K)),
      (t : Set (Ideal (MvPolynomial V K))) =
        (fun b ↦ purePowerIdeal K (alexDiff a b)) '' minimalMonomialExponents (alexDual K a I) ∧
      IsMinimalIrreducibleDecomposition I t := by
  classical
  let J := alexDual K a I
  let f : (V →₀ ℕ) → Ideal (MvPolynomial V K) := fun b ↦ purePowerIdeal K (alexDiff a b)
  let t : Finset (Ideal (MvPolynomial V K)) := (minimalMonomialFinset J).image f
  refine ⟨t, ?_, isMinimalIrreducibleDecomposition_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · ext Q
    simp only [t, J, f, Finset.mem_coe, Finset.mem_image, mem_minimalMonomialFinset_iff,
      Set.mem_image]
  · rw [Finset.inf_image, Finset.inf_eq_iInf]
    exact (eq_iInf_alexDual_purePowerIdeal hI hle).symm
  · intro Q hQ
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hQ
    exact infIrred_purePowerIdeal (alexDiff a b)
  · intro Q hQ hle_erase
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hQ
    have hmon : ∀ Q' ∈ t.erase (f b₀), IsMonomialIdeal Q' := fun Q' hQ' ↦ by
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (Finset.erase_subset _ _ hQ')
      exact isMonomialIdeal_purePowerIdeal K (alexDiff a b)
    obtain ⟨Q', hQ'_erase, hQ'_le⟩ := (finsetInf_le_purePowerIdeal_iff hmon).mp hle_erase
    obtain ⟨hne, hQ'_mem⟩ := Finset.mem_erase.mp hQ'_erase
    obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_image.mp hQ'_mem
    have hb₀_min : b₀ ∈ minimalMonomialExponents J := mem_minimalMonomialFinset_iff.mp hb₀
    have hb₁_min : b₁ ∈ minimalMonomialExponents J := mem_minimalMonomialFinset_iff.mp hb₁
    have hb₁_le_b₀ : b₁ ≤ b₀ :=
      (purePowerIdeal_alexDiff_le_iff (minimalMonomialExponents_alexDual_le a I hb₁_min)
        (minimalMonomialExponents_alexDual_le a I hb₀_min)).mp hQ'_le
    have hb_ne : b₁ ≠ b₀ := fun heq ↦ hne (congrArg f heq)
    exact isAntichain_minimalMonomialExponents J hb₁_min hb₀_min hb_ne hb₁_le_b₀

end AlexanderDuality

/-! ### 3. Literal `a_1 + 1 - b_1` formula and counterexample -/

section LiteralAlexanderFormula

/-- The literal `a_1 + 1 - b_1` difference formula printed in the source text (`Fin n` with
`0 < n`), mapping coordinate `i` to `a 0 + 1 - b 0` whenever `b i > 0`. -/
noncomputable def literalAlexDiff {n : ℕ} (hn : 0 < n) (a b : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  b.mapRange (fun y ↦ if y > 0 then a ⟨0, hn⟩ + 1 - b ⟨0, hn⟩ else 0) (by simp)

/-- Definitional unfolding of `literalAlexDiff`. -/
lemma literalAlexDiff_def {n : ℕ} (hn : 0 < n) (a b : Fin n →₀ ℕ) :
    literalAlexDiff hn a b =
      b.mapRange (fun y ↦ if y > 0 then a ⟨0, hn⟩ + 1 - b ⟨0, hn⟩ else 0) (by simp) := rfl

/-- Coordinatewise evaluation of `literalAlexDiff`. -/
@[simp, grind =] lemma literalAlexDiff_apply {n : ℕ} (hn : 0 < n) (a b : Fin n →₀ ℕ) (i : Fin n) :
    literalAlexDiff hn a b i = if b i > 0 then a ⟨0, hn⟩ + 1 - b ⟨0, hn⟩ else 0 :=
  Finsupp.mapRange_apply

/-- Alexander dual defined using the literal `a_1 + 1 - b_1` formula `literalAlexDiff`. -/
noncomputable def literalAlexDual {n : ℕ} (K : Type*) [CommSemiring K] (hn : 0 < n)
    (a : Fin n →₀ ℕ) (I : Ideal (MvPolynomial (Fin n) K)) : Ideal (MvPolynomial (Fin n) K) :=
  ⨅ b ∈ minimalMonomialFinset I, purePowerIdeal K (literalAlexDiff hn a b)

/-- Definitional unfolding of `literalAlexDual`. -/
lemma literalAlexDual_def {n : ℕ} (K : Type*) [CommSemiring K] (hn : 0 < n)
    (a : Fin n →₀ ℕ) (I : Ideal (MvPolynomial (Fin n) K)) :
    literalAlexDual K hn a I =
      ⨅ b ∈ minimalMonomialFinset I, purePowerIdeal K (literalAlexDiff hn a b) := rfl

/-- **Counterexample to involutivity under the literal `a_1 + 1 - b_1` formula.**
For `I = ⟨x^2 y, y z^2⟩` in `ℚ[x, y, z]` and `a = (2, 1, 2)`, `I` is a monomial ideal whose minimal
monomial exponents are all `≤ a`, yet `literalAlexDual` fails the involution `(I^[a])^[a] = I`. -/
theorem literalAlexDiff_counterexample :
    let I : Ideal (MvPolynomial (Fin 3) ℚ) :=
      Ideal.span {X 0 ^ 2 * X 1, X 1 * X 2 ^ 2}
    let a : Fin 3 →₀ ℕ :=
      Finsupp.single 0 2 + Finsupp.single 1 1 + Finsupp.single 2 2
    IsMonomialIdeal I ∧ (∀ b ∈ minimalMonomialExponents I, b ≤ a) ∧
      literalAlexDual ℚ (Nat.zero_lt_succ 2) a
        (literalAlexDual ℚ (Nat.zero_lt_succ 2) a I) ≠ I := by
  intro I a
  let hn : 0 < 3 := Nat.zero_lt_succ 2
  let b₁ : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1
  let b₂ : Fin 3 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 2
  have hI_eq : I = Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : ℚ)) '' {b₁, b₂}) :=
    span_two_eq_monomial_image
      (by rw [X_pow_eq_monomial, X, monomial_mul_monomial, mul_one])
      (by rw [X, X_pow_eq_monomial, monomial_mul_monomial, mul_one])
  have hI_mon : IsMonomialIdeal I := hI_eq ▸ isMonomialIdeal_span_monomial_image _
  have hI_min : minimalMonomialExponents I = {b₁, b₂} :=
    minimalExponents_two hI_eq (fun h ↦ by have h0 := h 0; simp [b₁, b₂] at h0)
      (fun h ↦ by have h2 := h 2; simp [b₁, b₂] at h2)
  have hI_fin : minimalMonomialFinset I = {b₁, b₂} := by
    ext α; rw [mem_minimalMonomialFinset_iff, hI_min]; simp
  refine ⟨hI_mon, ?_, ?_⟩
  · rw [hI_min]; rintro b (rfl | rfl) i <;> fin_cases i <;> simp [a, b₁, b₂]
  · have hy3_mem :
        monomial (Finsupp.single (1 : Fin 3) 3) (1 : ℚ) ∈ literalAlexDual ℚ hn a I := by
      rw [literalAlexDual_def, hI_fin, Finset.iInf_insert, Finset.iInf_singleton, Ideal.mem_inf]
      have hd1 : literalAlexDiff hn a b₁ = Finsupp.single 0 1 + Finsupp.single 1 1 := by
        ext i; fin_cases i <;> simp [a, b₁]
      have hd2 : literalAlexDiff hn a b₂ = Finsupp.single 1 3 + Finsupp.single 2 3 := by
        ext i; fin_cases i <;> simp [a, b₂]
      rw [hd1, hd2, monomial_one_mem_purePowerIdeal_iff, monomial_one_mem_purePowerIdeal_iff]
      refine ⟨⟨1, ?_, by simp⟩, ⟨1, ?_, by simp⟩⟩ <;> rw [Finsupp.mem_support_iff] <;> simp
    obtain ⟨c, hc_min, hcle⟩ :=
      exists_minimalMonomialExponents_le (mem_monomialUpperSet_iff.mpr hy3_mem)
    have hc_eq : c = Finsupp.single 1 3 := by
      have hc0 : c 0 = 0 := Nat.le_zero.mp (by simpa using hcle 0)
      have hc2 : c 2 = 0 := Nat.le_zero.mp (by simpa using hcle 2)
      have hc1_le : c 1 ≤ 3 := by simpa using hcle 1
      have hc1_ge : 3 ≤ c 1 := by
        have hmem := hc_min.prop
        rw [mem_monomialUpperSet_iff, literalAlexDual_def, hI_fin, Finset.iInf_insert,
          Finset.iInf_singleton, Ideal.mem_inf] at hmem
        have hd2 : literalAlexDiff hn a b₂ = Finsupp.single 1 3 + Finsupp.single 2 3 := by
          ext i; fin_cases i <;> simp [a, b₂]
        have h2 := hmem.2
        rw [hd2, monomial_one_mem_purePowerIdeal_iff] at h2
        obtain ⟨i, hi, hci⟩ := h2
        fin_cases i
        · simp at hi
        · simpa using hci
        · simp [hc2] at hi hci
      ext i; fin_cases i <;> simp [hc0, hc2, le_antisymm hc1_le hc1_ge]
    intro heq
    have hx2y_mem :
        monomial b₁ (1 : ℚ) ∈ literalAlexDual ℚ hn a (literalAlexDual ℚ hn a I) := by
      rw [heq, hI_eq]; exact Ideal.subset_span ⟨b₁, Or.inl rfl, rfl⟩
    have hx2y_pure : monomial b₁ (1 : ℚ) ∈ purePowerIdeal ℚ (literalAlexDiff hn a c) := by
      rw [literalAlexDual_def, Ideal.mem_iInf] at hx2y_mem
      exact Ideal.mem_iInf.mp (hx2y_mem c) (mem_minimalMonomialFinset_iff.mpr hc_min)
    have hdc : literalAlexDiff hn a c = Finsupp.single 1 3 := by
      rw [hc_eq]; ext i; fin_cases i <;> simp [a]
    rw [hdc, monomial_one_mem_purePowerIdeal_iff] at hx2y_pure
    obtain ⟨i, hi, hle_i⟩ := hx2y_pure
    fin_cases i <;> simp [b₁] at hi hle_i

end LiteralAlexanderFormula

/-! ### 4. Worked Alexander-duality example -/

section AlexanderDualityExample

/-- Worked Alexander-duality calculation in `K[x, y, z]` over any field `K`:
for `I = ⟨x^2 y, y z^2⟩` and `a = (2, 1, 2)`, `I^[a] = ⟨x, y⟩ ⊓ ⟨y, z⟩ = ⟨x z, y⟩`,
`(I^[a])^[a] = ⟨x^2, z^2⟩ ⊓ ⟨y⟩ = I`, and both components are primary. -/
theorem exm_alexanderduality (K : Type*) [Field K] :
    let I : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {X 0 ^ 2 * X 1, X 1 * X 2 ^ 2}
    let a : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1 + Finsupp.single 2 2
    alexDual K a I = Ideal.span {X 0, X 1} ⊓ Ideal.span {X 1, X 2} ∧
      alexDual K a I = Ideal.span {X 0 * X 2, X 1} ∧
      alexDual K a (alexDual K a I) = Ideal.span {X 0 ^ 2, X 2 ^ 2} ⊓ Ideal.span {X 1} ∧
      I = Ideal.span {X 0 ^ 2, X 2 ^ 2} ⊓ Ideal.span {X 1} ∧
      (Ideal.span {(X (0 : Fin 3) : MvPolynomial (Fin 3) K) ^ 2, X 2 ^ 2}).IsPrimary ∧
      (Ideal.span {(X (1 : Fin 3) : MvPolynomial (Fin 3) K)}).IsPrimary := by
  classical
  intro I a
  have ha_eq : a = vec3 2 1 2 := rfl
  have hI_eq : I = Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) ''
      {vec3 2 1 0, vec3 0 1 2}) :=
    span_two_eq_monomial_image
      (by simpa [vec3] using (monomial_vec3_one (K := K) 2 1 0).symm)
      (by simpa [vec3] using (monomial_vec3_one (K := K) 0 1 2).symm)
  have hI_mon : IsMonomialIdeal I := hI_eq ▸ isMonomialIdeal_span_monomial_image _
  have hI_min : minimalMonomialFinset I = {vec3 2 1 0, vec3 0 1 2} :=
    minimalFinset_two hI_eq (fun h ↦ by have h0 := h 0; simp [vec3] at h0)
      (fun h ↦ by have h2 := h 2; simp [vec3] at h2)
  have hd1 : alexDiff a (vec3 2 1 0) = Finsupp.single 0 1 + Finsupp.single 1 1 := by
    ext i; fin_cases i <;> simp [ha_eq, vec3]
  have hd2 : alexDiff a (vec3 0 1 2) = Finsupp.single 1 1 + Finsupp.single 2 1 := by
    ext i; fin_cases i <;> simp [ha_eq, vec3]
  have hP01 : purePowerIdeal K (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1) =
      Ideal.span {X 0, X 1} := by
    rw [purePowerIdeal_single_add_single (by decide : (0 : Fin 3) ≠ 1) (by decide) (by decide)]
    simp
  have hP12 : purePowerIdeal K (Finsupp.single (1 : Fin 3) 1 + Finsupp.single 2 1) =
      Ideal.span {X 1, X 2} := by
    rw [purePowerIdeal_single_add_single (by decide : (1 : Fin 3) ≠ 2) (by decide) (by decide)]
    simp
  have halex1 : alexDual K a I = Ideal.span {X 0, X 1} ⊓ Ideal.span {X 1, X 2} := by
    rw [alexDual_def, hI_min, Finset.iInf_insert, Finset.iInf_singleton, hd1, hd2, hP01, hP12]
  have hD_eq : Ideal.span {(X (0 : Fin 3) : MvPolynomial (Fin 3) K), X 1} ⊓
      Ideal.span {X 1, X 2} = Ideal.span {X 0 * X 2, X 1} := by
    have hR : Ideal.span {(X (0 : Fin 3) : MvPolynomial (Fin 3) K) * X 2, X 1} =
        Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) ''
          {vec3 1 0 1, vec3 0 1 0}) :=
      span_two_eq_monomial_image
        (by simpa [vec3] using (monomial_vec3_one (K := K) 1 0 1).symm)
        (by simpa [vec3] using (monomial_vec3_one (K := K) 0 1 0).symm)
    have hmonL : IsMonomialIdeal (Ideal.span {(X (0 : Fin 3) : MvPolynomial (Fin 3) K), X 1}) :=
      hP01 ▸ isMonomialIdeal_purePowerIdeal K _
    have hmonM : IsMonomialIdeal (Ideal.span {(X (1 : Fin 3) : MvPolynomial (Fin 3) K), X 2}) :=
      hP12 ▸ isMonomialIdeal_purePowerIdeal K _
    have hmonR :
        IsMonomialIdeal (Ideal.span {(X (0 : Fin 3) : MvPolynomial (Fin 3) K) * X 2, X 1}) :=
      hR ▸ isMonomialIdeal_span_monomial_image _
    refine ((hmonL.inf hmonM).ext_iff hmonR).mpr fun β ↦ ?_
    rw [Submodule.mem_inf, ← hP01, ← hP12, hR, monomial_one_mem_purePowerIdeal_iff,
      monomial_one_mem_purePowerIdeal_iff, monomial_one_mem_span_monomial_image_iff]
    have hs01 : (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1).support = {0, 1} := by
      ext i; fin_cases i <;> simp
    have hs12 : (Finsupp.single (1 : Fin 3) 1 + Finsupp.single 2 1).support = {1, 2} := by
      ext i; fin_cases i <;> simp
    rw [hs01, hs12]
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
      Set.mem_insert_iff, Set.mem_singleton_iff, vec3_le_iff, Finsupp.add_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1), add_zero, zero_add]
    omega
  have halex2 : alexDual K a I = Ideal.span {X 0 * X 2, X 1} := halex1.trans hD_eq
  have hD_span : alexDual K a I =
      Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : K)) '' {vec3 1 0 1, vec3 0 1 0}) := by
    rw [halex2]
    exact span_two_eq_monomial_image
      (by simpa [vec3] using (monomial_vec3_one (K := K) 1 0 1).symm)
      (by simpa [vec3] using (monomial_vec3_one (K := K) 0 1 0).symm)
  have hD_min : minimalMonomialFinset (alexDual K a I) = {vec3 1 0 1, vec3 0 1 0} :=
    minimalFinset_two hD_span (fun h ↦ by have h0 := h 0; simp [vec3] at h0)
      (fun h ↦ by have h1 := h 1; simp [vec3] at h1)
  have hd3 : alexDiff a (vec3 1 0 1) = Finsupp.single 0 2 + Finsupp.single 2 2 := by
    ext i; fin_cases i <;> simp [ha_eq, vec3]
  have hd4 : alexDiff a (vec3 0 1 0) = Finsupp.single 1 1 := by
    ext i; fin_cases i <;> simp [ha_eq, vec3]
  have hP202 : purePowerIdeal K (Finsupp.single (0 : Fin 3) 2 + Finsupp.single 2 2) =
      Ideal.span {X 0 ^ 2, X 2 ^ 2} :=
    purePowerIdeal_single_add_single (by decide : (0 : Fin 3) ≠ 2) (by decide) (by decide)
  have hP010 : purePowerIdeal K (Finsupp.single (1 : Fin 3) 1) = Ideal.span {X 1} := by
    rw [purePowerIdeal_single 1 (by decide), pow_one]
  have halex_dbl :
      alexDual K a (alexDual K a I) = Ideal.span {X 0 ^ 2, X 2 ^ 2} ⊓ Ideal.span {X 1} := by
    rw [alexDual_def, hD_min, Finset.iInf_insert, Finset.iInf_singleton, hd3, hd4, hP202, hP010]
  have hI_le_a : ∀ b ∈ minimalMonomialExponents I, b ≤ a := by
    intro b hb
    rw [← mem_minimalMonomialFinset_iff, hI_min] at hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> intro i <;> fin_cases i <;> simp [ha_eq, vec3]
  have hI_eq_inf : I = Ideal.span {X 0 ^ 2, X 2 ^ 2} ⊓ Ideal.span {X 1} :=
    (alexDual_alexDual hI_mon hI_le_a).symm.trans halex_dbl
  have hp1 : (Ideal.span {(X (0 : Fin 3) : MvPolynomial (Fin 3) K) ^ 2, X 2 ^ 2}).IsPrimary :=
    hP202 ▸ isPrimary_purePowerIdeal K _
  have hp2 : (Ideal.span {(X (1 : Fin 3) : MvPolynomial (Fin 3) K)}).IsPrimary :=
    hP010 ▸ isPrimary_purePowerIdeal K _
  exact ⟨halex1, halex2, halex_dbl, hI_eq_inf, hp1, hp2⟩

end AlexanderDualityExample

end Papers.arxiv_2609_25409

end
