module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hidefumi Ohsugi, "Quadratic Gröbner bases
   for cut ideals of cycles and ring graphs", arXiv:2609.11512,
   https://arxiv.org/abs/2609.11512. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Sym.Sym2
public import TauCeti.RingTheory.MvPolynomial.ToricIdeal.Basic

/-!
# Even subsets, cycle cut ideals, and parity-adjusted sorting

This module formalizes the cut ideal of a cycle graph $C_n$ and the parity-adjusted sorting
operation on pairs of even subsets of $\{0, \dots, n - 1\}$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_11512.EvenSubset`: the subtype of even-cardinality subsets of `Fin n`.
* `Papers.arxiv_2609_11512.charVec`: the $\{0, 1\}$-characteristic vector of a subset of `Fin n`.
* `Papers.arxiv_2609_11512.cycleCutExponent`, `Papers.arxiv_2609_11512.cutMap`,
  `Papers.arxiv_2609_11512.cycleCutIdeal`: the toric parametrization and cut ideal of $C_n$.
* `Papers.arxiv_2609_11512.evenSortPair`, `Papers.arxiv_2609_11512.evenSort`,
  `Papers.arxiv_2609_11512.IsEvenSorted`: the parity-adjusted sorting operation on pairs of
  even subsets.
* `Papers.arxiv_2609_11512.sorting_binomial_mem_cycleCutIdeal`: every parity-adjusted sorting
  binomial lies in the cycle cut ideal.
* `Papers.arxiv_2609_11512.prefixCount`,
  `Papers.arxiv_2609_11512.exists_prefixCount_ge_of_isEvenSorted`: prefix-count paths and the
  weak-dominance shape characterization of even-sorted pairs.

## Source correspondence

* `arXiv:2609.11512v1`, Section 1 (`eq:cutmap`) and Section 2 (`def:evensort`,
  `lem:sortingfiber`, `lem:pairshape`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_11512

open Finset Finsupp MvPolynomial

/-! ### Even subsets of `Fin n` -/

/-- The type of even-cardinality subsets of `Fin n`. -/
abbrev EvenSubset (n : ℕ) := { A : Finset (Fin n) // Even A.card }

/-- Extensionality for `EvenSubset n`. -/
@[ext]
theorem EvenSubset.ext {n : ℕ} {A B : EvenSubset n} (h : A.1 = B.1) : A = B :=
  Subtype.ext h

/-- The underlying finite set of an `EvenSubset n` has even cardinality. -/
theorem EvenSubset.even_card {n : ℕ} (A : EvenSubset n) : Even A.1.card :=
  A.2

/-- Toggle membership of a fixed element `i₀ : Fin n` in a subset of `Fin n`. -/
private def toggleElem {n : ℕ} (i₀ : Fin n) (A : Finset (Fin n)) : Finset (Fin n) :=
  symmDiff A {i₀}

private theorem toggleElem_involutive {n : ℕ} (i₀ : Fin n) :
    Function.Involutive (@toggleElem n i₀) := by
  intro A
  simp [toggleElem, symmDiff_symmDiff_cancel_right]

private theorem even_card_toggleElem_iff {n : ℕ} (i₀ : Fin n) (A : Finset (Fin n)) :
    Even (toggleElem i₀ A).card ↔ ¬ Even A.card := by
  by_cases hi : i₀ ∈ A
  · have hsub : {i₀} ⊆ A := Finset.singleton_subset_iff.mpr hi
    have hsd : toggleElem i₀ A = A \ {i₀} := by
      rw [toggleElem, symmDiff_of_ge hsub]
    rw [hsd, Finset.card_sdiff_of_subset hsub, Finset.card_singleton]
    have hpos : 1 ≤ A.card := Finset.card_pos.mpr ⟨i₀, hi⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hpos
    rw [hk]
    simp [Nat.even_add_one, add_comm]
  · have hdisj : Disjoint A {i₀} := Finset.disjoint_singleton_right.mpr hi
    have hsd : toggleElem i₀ A = A ∪ {i₀} := by
      rw [toggleElem, hdisj.symmDiff_eq_sup]
    rw [hsd, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
    simp [Nat.even_add_one]

/-- For `1 ≤ n`, there are `2 ^ (n - 1)` even-cardinality subsets of `Fin n`. -/
theorem card_evenSubset {n : ℕ} (hn : 1 ≤ n) : Fintype.card (EvenSubset n) = 2 ^ (n - 1) := by
  classical
  let i₀ : Fin n := ⟨0, hn⟩
  let e : EvenSubset n ≃ { A : Finset (Fin n) // ¬ Even A.card } :=
    { toFun := fun A ↦ ⟨toggleElem i₀ A.1,
        fun h ↦ (even_card_toggleElem_iff i₀ A.1).mp h A.2⟩
      invFun := fun A ↦ ⟨toggleElem i₀ A.1,
        (even_card_toggleElem_iff i₀ A.1).mpr A.2⟩
      left_inv := fun A ↦ Subtype.ext (toggleElem_involutive i₀ A.1)
      right_inv := fun A ↦ Subtype.ext (toggleElem_involutive i₀ A.1) }
  have hcompl := Fintype.card_subtype_compl (fun A : Finset (Fin n) ↦ Even A.card)
  have hle : Fintype.card { A : Finset (Fin n) // Even A.card } ≤
      Fintype.card (Finset (Fin n)) :=
    Fintype.card_subtype_le _
  have hsum : Fintype.card { A : Finset (Fin n) // Even A.card } +
      Fintype.card { A : Finset (Fin n) // ¬ Even A.card } =
      Fintype.card (Finset (Fin n)) := by
    rw [hcompl]
    omega
  change Fintype.card (EvenSubset n) +
      Fintype.card { A : Finset (Fin n) // ¬ Even A.card } =
      Fintype.card (Finset (Fin n)) at hsum
  rw [← Fintype.card_congr e] at hsum
  have htot : Fintype.card (Finset (Fin n)) = 2 ^ n := by
    simp
  rw [htot] at hsum
  have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_two]
  omega

/-! ### Characteristic vectors and the cycle cut ideal -/

/-- The $\{0, 1\}$-characteristic vector of a subset `A : Finset (Fin n)` as a `Finsupp`. -/
noncomputable def charVec {n : ℕ} (A : Finset (Fin n)) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i ↦ if i ∈ A then 1 else 0)

theorem charVec_def {n : ℕ} (A : Finset (Fin n)) :
    charVec A = Finsupp.equivFunOnFinite.symm (fun i ↦ if i ∈ A then 1 else 0) :=
  rfl

@[simp]
theorem charVec_apply {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    charVec A i = if i ∈ A then 1 else 0 := by
  rw [charVec_def]
  exact Finsupp.equivFunOnFinite_symm_apply_apply _ i

@[simp]
theorem charVec_empty (n : ℕ) : charVec (∅ : Finset (Fin n)) = 0 := by
  ext i
  simp

/-- Characteristic vectors uniquely determine subsets of `Fin n`. -/
theorem charVec_injective (n : ℕ) : Function.Injective (@charVec n) := by
  intro A B h
  ext i
  have hi := DFunLike.congr_fun h i
  simp only [charVec_apply] at hi
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp_all

theorem charVec_eq_iff {n : ℕ} {A B : Finset (Fin n)} : charVec A = charVec B ↔ A = B :=
  (charVec_injective n).eq_iff

/-- Decomposition of the sum of two characteristic vectors into intersection and symmetric
difference. -/
theorem charVec_add_charVec {n : ℕ} (A B : Finset (Fin n)) :
    charVec A + charVec B = 2 • charVec (A ∩ B) + charVec (symmDiff A B) := by
  ext i
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, charVec_apply, Finset.mem_inter,
    Finset.mem_symmDiff]
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [hA, hB]

/-- The exponent vector in `(Fin n ⊕ Fin n) →₀ ℕ` of the image of `q_A` under the cut map. -/
noncomputable def cycleCutExponent (n : ℕ) (A : EvenSubset n) : (Fin n ⊕ Fin n) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun x ↦
    match x with
    | Sum.inl i => if i ∈ A.1 then 1 else 0
    | Sum.inr i => if i ∈ A.1 then 0 else 1

theorem cycleCutExponent_def (n : ℕ) (A : EvenSubset n) :
    cycleCutExponent n A = Finsupp.equivFunOnFinite.symm fun x ↦
      match x with
      | Sum.inl i => if i ∈ A.1 then 1 else 0
      | Sum.inr i => if i ∈ A.1 then 0 else 1 :=
  rfl

@[simp]
theorem cycleCutExponent_apply_inl (n : ℕ) (A : EvenSubset n) (i : Fin n) :
    cycleCutExponent n A (Sum.inl i) = if i ∈ A.1 then 1 else 0 := by
  rw [cycleCutExponent_def]
  exact Finsupp.equivFunOnFinite_symm_apply_apply _ (Sum.inl i)

@[simp]
theorem cycleCutExponent_apply_inr (n : ℕ) (A : EvenSubset n) (i : Fin n) :
    cycleCutExponent n A (Sum.inr i) = if i ∈ A.1 then 0 else 1 := by
  rw [cycleCutExponent_def]
  exact Finsupp.equivFunOnFinite_symm_apply_apply _ (Sum.inr i)

/-- The toric parametrization `K[q_A : A ∈ E_n] →ₐ[K] K[s_i, t_i]` of the cycle cut ideal. -/
noncomputable def cutMap (K : Type*) [CommSemiring K] (n : ℕ) :
    MvPolynomial (EvenSubset n) K →ₐ[K] MvPolynomial (Fin n ⊕ Fin n) K :=
  MvPolynomial.aeval (fun A ↦ MvPolynomial.monomial (cycleCutExponent n A) 1)

theorem cutMap_def (K : Type*) [CommSemiring K] (n : ℕ) :
    cutMap K n = MvPolynomial.aeval (fun A ↦ MvPolynomial.monomial (cycleCutExponent n A) 1) :=
  rfl

@[simp]
theorem cutMap_X (K : Type*) [CommSemiring K] (n : ℕ) (A : EvenSubset n) :
    cutMap K n (X A) = monomial (cycleCutExponent n A) 1 := by
  simp [cutMap_def]

@[simp]
theorem cutMap_monomial (K : Type*) [CommSemiring K] (n : ℕ) (u : EvenSubset n →₀ ℕ) (c : K) :
    cutMap K n (monomial u c) =
      monomial (Finsupp.linearCombination ℕ (cycleCutExponent n) u) c := by
  rw [cutMap_def]
  simp_rw [← single_eq_monomial]
  exact TauCeti.aeval_single_monomial K (cycleCutExponent n) u c

/-- The cut ideal of the cycle $C_n$ over a commutative semiring `K`. -/
noncomputable def cycleCutIdeal (K : Type*) [CommSemiring K] (n : ℕ) :
    Ideal (MvPolynomial (EvenSubset n) K) :=
  RingHom.ker (cutMap K n)

theorem cycleCutIdeal_def (K : Type*) [CommSemiring K] (n : ℕ) :
    cycleCutIdeal K n = RingHom.ker (cutMap K n) :=
  rfl

theorem mem_cycleCutIdeal_iff {K : Type*} [CommSemiring K] {n : ℕ}
    {f : MvPolynomial (EvenSubset n) K} :
    f ∈ cycleCutIdeal K n ↔ cutMap K n f = 0 :=
  RingHom.mem_ker

/-- The cycle cut ideal coincides with the toric ideal of the exponent family
`cycleCutExponent n`. -/
theorem cycleCutIdeal_eq_toricIdeal (K : Type*) [CommSemiring K] (n : ℕ) :
    cycleCutIdeal K n = TauCeti.toricIdeal K (cycleCutExponent n) := by
  rw [cycleCutIdeal_def, cutMap_def, TauCeti.toricIdeal_eq_ker_aeval_monomial]

/-- The incidence vector $\rho(u) = \sum_A u_A \chi_A \in \mathbb{N}^n$ of a monomial exponent
`u : EvenSubset n →₀ ℕ`. -/
noncomputable def rho {n : ℕ} (u : EvenSubset n →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.linearCombination ℕ (fun A : EvenSubset n ↦ charVec A.1) u

theorem rho_def {n : ℕ} (u : EvenSubset n →₀ ℕ) :
    rho u = Finsupp.linearCombination ℕ (fun A : EvenSubset n ↦ charVec A.1) u :=
  rfl

@[simp]
theorem rho_zero (n : ℕ) : rho (0 : EvenSubset n →₀ ℕ) = 0 := by
  simp [rho_def]

@[simp]
theorem rho_single {n : ℕ} (A : EvenSubset n) (k : ℕ) :
    rho (Finsupp.single A k) = k • charVec A.1 := by
  simp [rho_def]

@[simp]
theorem rho_add {n : ℕ} (u v : EvenSubset n →₀ ℕ) : rho (u + v) = rho u + rho v := by
  simp [rho_def]

theorem rho_apply {n : ℕ} (u : EvenSubset n →₀ ℕ) (i : Fin n) :
    rho u i = u.sum (fun A k ↦ if i ∈ A.1 then k else 0) := by
  rw [rho_def, Finsupp.linearCombination_apply, Finsupp.sum_apply]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  by_cases hi : i ∈ A.1 <;> simp [hi]

/-- The total degree $\sum_A u_A$ of a monomial exponent `u : EvenSubset n →₀ ℕ`. -/
def totalDeg {n : ℕ} (u : EvenSubset n →₀ ℕ) : ℕ :=
  u.sum (fun _ k ↦ k)

theorem totalDeg_def {n : ℕ} (u : EvenSubset n →₀ ℕ) :
    totalDeg u = u.sum (fun _ k ↦ k) :=
  rfl

@[simp]
theorem totalDeg_zero (n : ℕ) : totalDeg (0 : EvenSubset n →₀ ℕ) = 0 := by
  simp [totalDeg_def]

@[simp]
theorem totalDeg_single {n : ℕ} (A : EvenSubset n) (k : ℕ) :
    totalDeg (Finsupp.single A k) = k := by
  simp [totalDeg_def]

@[simp]
theorem totalDeg_add {n : ℕ} (u v : EvenSubset n →₀ ℕ) :
    totalDeg (u + v) = totalDeg u + totalDeg v := by
  rw [totalDeg_def, totalDeg_def, totalDeg_def]
  exact Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

private theorem linearCombination_cycleCutExponent_apply_inl {n : ℕ}
    (u : EvenSubset n →₀ ℕ) (i : Fin n) :
    Finsupp.linearCombination ℕ (cycleCutExponent n) u (Sum.inl i) = rho u i := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum_apply, rho_apply]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  by_cases hi : i ∈ A.1 <;> simp [hi]

private theorem linearCombination_cycleCutExponent_apply_inr_add_rho {n : ℕ}
    (u : EvenSubset n →₀ ℕ) (i : Fin n) :
    Finsupp.linearCombination ℕ (cycleCutExponent n) u (Sum.inr i) + rho u i = totalDeg u := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum_apply, rho_apply, totalDeg_def,
    ← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  by_cases hi : i ∈ A.1 <;> simp [hi]

theorem linearCombination_cycleCutExponent_eq_iff {n : ℕ} (hn : 1 ≤ n)
    (u v : EvenSubset n →₀ ℕ) :
    Finsupp.linearCombination ℕ (cycleCutExponent n) u =
      Finsupp.linearCombination ℕ (cycleCutExponent n) v ↔
      totalDeg u = totalDeg v ∧ rho u = rho v := by
  constructor
  · intro h
    have hrho : rho u = rho v := by
      ext i
      rw [← linearCombination_cycleCutExponent_apply_inl,
        ← linearCombination_cycleCutExponent_apply_inl, h]
    let i₀ : Fin n := ⟨0, hn⟩
    have hdeg : totalDeg u = totalDeg v := by
      have hu := linearCombination_cycleCutExponent_apply_inr_add_rho u i₀
      have hv := linearCombination_cycleCutExponent_apply_inr_add_rho v i₀
      rw [h, hrho] at hu
      omega
    exact ⟨hdeg, hrho⟩
  · rintro ⟨hdeg, hrho⟩
    ext x
    cases x with
    | inl i =>
      rw [linearCombination_cycleCutExponent_apply_inl,
        linearCombination_cycleCutExponent_apply_inl, hrho]
    | inr i =>
      have hu := linearCombination_cycleCutExponent_apply_inr_add_rho u i
      have hv := linearCombination_cycleCutExponent_apply_inr_add_rho v i
      rw [hrho, hdeg] at hu
      omega

/-- Two monomials in `K[q_A : A ∈ E_n]` have the same image under `cutMap K n` if and only if
they have the same total degree and the same incidence vector `rho`. -/
theorem cutMap_monomial_eq_iff {K : Type*} [CommRing K] [Nontrivial K] {n : ℕ} (hn : 1 ≤ n)
    (u v : EvenSubset n →₀ ℕ) :
    cutMap K n (monomial u 1) = cutMap K n (monomial v 1) ↔
      totalDeg u = totalDeg v ∧ rho u = rho v := by
  rw [cutMap_monomial, cutMap_monomial,
    monomial_left_inj (one_ne_zero (α := K)),
    linearCombination_cycleCutExponent_eq_iff hn]

/-- A binomial `X^u - X^v` lies in `cycleCutIdeal K n` if and only if `u` and `v` have the same
total degree and the same incidence vector `rho`. -/
theorem monomial_sub_monomial_mem_cycleCutIdeal_iff {K : Type*} [CommRing K] [Nontrivial K]
    {n : ℕ} (hn : 1 ≤ n) (u v : EvenSubset n →₀ ℕ) :
    monomial u (1 : K) - monomial v 1 ∈ cycleCutIdeal K n ↔
      totalDeg u = totalDeg v ∧ rho u = rho v := by
  rw [cycleCutIdeal_eq_toricIdeal, TauCeti.monomial_sub_monomial_mem_toricIdeal_iff,
    linearCombination_cycleCutExponent_eq_iff hn]

/-! ### Parity-adjusted sorting of two even subsets -/

private theorem even_card_symmDiff {n : ℕ} (A B : EvenSubset n) :
    Even (symmDiff A.1 B.1).card := by
  classical
  have hsub : A.1 ∩ B.1 ⊆ A.1 ∪ B.1 := Finset.inter_subset_union
  have hsd : symmDiff A.1 B.1 = (A.1 ∪ B.1) \ (A.1 ∩ B.1) := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    tauto
  have hcard1 : (symmDiff A.1 B.1).card + (A.1 ∩ B.1).card = (A.1 ∪ B.1).card := by
    rw [hsd, Finset.card_sdiff_add_card_eq_card hsub]
  have hcard2 : (A.1 ∪ B.1).card + (A.1 ∩ B.1).card = A.1.card + B.1.card :=
    Finset.card_union_add_card_inter A.1 B.1
  obtain ⟨a, ha⟩ := A.2
  obtain ⟨b, hb⟩ := B.2
  refine ⟨a + b - (A.1 ∩ B.1).card, ?_⟩
  omega

private theorem disjoint_inter_symmDiff {n : ℕ} (A B : Finset (Fin n)) :
    Disjoint (A ∩ B) (symmDiff A B) := by
  rw [Finset.disjoint_left]
  intro x
  simp only [Finset.mem_inter, Finset.mem_symmDiff]
  tauto

private theorem image_orderEmbOfFin_univ {n : ℕ} (D : Finset (Fin n)) :
    Finset.univ.image (D.orderEmbOfFin rfl) = D := by
  ext x
  rw [← Finset.mem_coe, Finset.coe_image, Finset.coe_univ, Set.image_univ,
    Finset.range_orderEmbOfFin, Finset.mem_coe]

private theorem disjoint_image_of_inj {α β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {s t : Finset α} (hst : Disjoint s t) :
    Disjoint (s.image f) (t.image f) := by
  rw [Finset.disjoint_left] at hst ⊢
  intro y hy1 hy2
  rcases Finset.mem_image.mp hy1 with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hy2 with ⟨b, hb, hab⟩
  exact hst ha (hf hab ▸ hb)

/-- Index set of symmetric-difference elements assigned to the first sorted subset. -/
def evenSortFirstIdx (d p : ℕ) : Finset (Fin d) :=
  let m := d / 2
  if m % 2 = p % 2 then
    Finset.univ.filter (fun k : Fin d ↦ Even (k : ℕ))
  else
    Finset.univ.filter (fun k : Fin d ↦ Even (k : ℕ) ∨ (k : ℕ) = d - 1)

/-- Index set of symmetric-difference elements assigned to the second sorted subset. -/
def evenSortSecondIdx (d p : ℕ) : Finset (Fin d) :=
  let m := d / 2
  if m % 2 = p % 2 then
    Finset.univ.filter (fun k : Fin d ↦ ¬ Even (k : ℕ))
  else
    Finset.univ.filter (fun k : Fin d ↦ ¬ Even (k : ℕ) ∧ (k : ℕ) ≠ d - 1)

private theorem evenSortIdx_disjoint (d p : ℕ) :
    Disjoint (evenSortFirstIdx d p) (evenSortSecondIdx d p) := by
  rw [Finset.disjoint_left]
  intro k hk1 hk2
  simp only [evenSortFirstIdx, evenSortSecondIdx] at hk1 hk2
  split_ifs at hk1 hk2 <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2 <;>
    tauto

private theorem evenSortIdx_union (d p : ℕ) :
    evenSortFirstIdx d p ∪ evenSortSecondIdx d p = Finset.univ := by
  ext k
  simp only [evenSortFirstIdx, evenSortSecondIdx, Finset.mem_union, Finset.mem_univ, iff_true]
  split_ifs with h
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact em (Even (k : ℕ))
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases he : Even (k : ℕ)
    · exact Or.inl (Or.inl he)
    · by_cases hlast : (k : ℕ) = d - 1
      · exact Or.inl (Or.inr hlast)
      · exact Or.inr ⟨he, hlast⟩

private theorem card_filter_even_fin (m : ℕ) :
    (Finset.univ.filter (fun k : Fin (2 * m) ↦ Even (k : ℕ))).card = m := by
  let f : Fin m ↪ Fin (2 * m) :=
    ⟨fun r ↦ ⟨2 * r.1, by omega⟩, by
      intro a b h
      have hv := Fin.mk.inj_iff.mp h
      exact Fin.ext (by omega)⟩
  have himg : Finset.univ.filter (fun k : Fin (2 * m) ↦ Even (k : ℕ)) = Finset.univ.map f := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨⟨r, by omega⟩, ?_⟩
      ext
      change 2 * r = k.1
      omega
    · rintro ⟨r, rfl⟩
      exact ⟨r.1, by change 2 * r.1 = r.1 + r.1; omega⟩
  rw [himg, Finset.card_map, Finset.card_fin]

private theorem card_filter_odd_fin (m : ℕ) :
    (Finset.univ.filter (fun k : Fin (2 * m) ↦ ¬ Even (k : ℕ))).card = m := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (2 * m)))) (p := fun k : Fin (2 * m) ↦ Even (k : ℕ))
  rw [card_filter_even_fin, Finset.card_fin] at h
  omega

private theorem evenSortIdx_cards {d p : ℕ} (hd : Even d) (hp0 : d = 0 → Even p) :
    let m := d / 2
    (m % 2 = p % 2 →
      (evenSortFirstIdx d p).card = m ∧ (evenSortSecondIdx d p).card = m) ∧
    (m % 2 ≠ p % 2 →
      1 ≤ m ∧ (evenSortFirstIdx d p).card = m + 1 ∧ (evenSortSecondIdx d p).card = m - 1) := by
  obtain ⟨m, rfl⟩ := hd
  have h2m : m + m = 2 * m := by ring
  rw [h2m] at hp0 ⊢
  have hm : (2 * m) / 2 = m := by omega
  dsimp only
  rw [hm]
  constructor
  · intro hpar
    simp only [evenSortFirstIdx, evenSortSecondIdx, hm, hpar, ↓reduceIte]
    exact ⟨card_filter_even_fin m, card_filter_odd_fin m⟩
  · intro hpar
    have hm1 : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      have hp_even := hp0 (by omega)
      have hp_mod : p % 2 = 0 := Nat.even_iff.mp hp_even
      omega
    let last : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
    have hnot_even_last : ¬ Even (last : ℕ) := by
      simp only [last, Nat.even_iff]
      omega
    have h1 : evenSortFirstIdx (2 * m) p =
        insert last (Finset.univ.filter (fun k : Fin (2 * m) ↦ Even (k : ℕ))) := by
      ext k
      simp only [evenSortFirstIdx, hm, hpar, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_insert, Fin.ext_iff, last]
      tauto
    have h2 : evenSortSecondIdx (2 * m) p =
        (Finset.univ.filter (fun k : Fin (2 * m) ↦ ¬ Even (k : ℕ))).erase last := by
      ext k
      simp only [evenSortSecondIdx, hm, hpar, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_erase, last]
      constructor
      · rintro ⟨he, hne⟩
        exact ⟨fun hk_eq ↦ hne (congrArg Fin.val hk_eq), he⟩
      · rintro ⟨hne, he⟩
        exact ⟨he, fun hv ↦ hne (Fin.ext hv)⟩
    have hnotmem : last ∉ Finset.univ.filter (fun k : Fin (2 * m) ↦ Even (k : ℕ)) := by
      simp [hnot_even_last]
    have hmem : last ∈ Finset.univ.filter (fun k : Fin (2 * m) ↦ ¬ Even (k : ℕ)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hnot_even_last
    rw [h1, h2, Finset.card_insert_of_notMem hnotmem, Finset.card_erase_of_mem hmem,
      card_filter_even_fin, card_filter_odd_fin]
    exact ⟨hm1, rfl, rfl⟩

private theorem even_inter_of_symmDiff_empty {n : ℕ} (A B : EvenSubset n)
    (hD : (symmDiff A.1 B.1).card = 0) : Even (A.1 ∩ B.1).card := by
  have hsd0 : symmDiff A.1 B.1 = ∅ := Finset.card_eq_zero.mp hD
  have hAB : A.1 = B.1 := symmDiff_eq_bot.mp hsd0
  rw [hAB, Finset.inter_self]
  exact B.2

/-- Underlying `Finset (Fin n)` constructed from intersection `I` and symmetric difference `D`. -/
def evenSortRawSet {n : ℕ} (I D : Finset (Fin n)) (first : Bool) : Finset (Fin n) :=
  I ∪ (if first then evenSortFirstIdx D.card I.card else evenSortSecondIdx D.card I.card).image
    (D.orderEmbOfFin rfl)

/-- Even cardinality of the two sorted components produced by parity-adjusted sorting. -/
theorem evenSortRaw_even_cards {n : ℕ} (A B : EvenSubset n) :
    Even (evenSortRawSet (A.1 ∩ B.1) (symmDiff A.1 B.1) true).card ∧
      Even (evenSortRawSet (A.1 ∩ B.1) (symmDiff A.1 B.1) false).card := by
  classical
  simp only [evenSortRawSet, ↓reduceIte, Bool.false_eq_true]
  set I := A.1 ∩ B.1
  set D := symmDiff A.1 B.1
  set e : Fin D.card ↪o Fin n := D.orderEmbOfFin rfl
  set S₁ := (evenSortFirstIdx D.card I.card).image e
  set S₂ := (evenSortSecondIdx D.card I.card).image e
  have hS_union : S₁ ∪ S₂ = D := by
    rw [← Finset.image_union, evenSortIdx_union, image_orderEmbOfFin_univ]
  have hID : Disjoint I D := disjoint_inter_symmDiff A.1 B.1
  have hIS₁ : Disjoint I S₁ := hID.mono_right (fun x hx ↦ hS_union ▸ Finset.mem_union_left _ hx)
  have hIS₂ : Disjoint I S₂ := hID.mono_right (fun x hx ↦ hS_union ▸ Finset.mem_union_right _ hx)
  rw [Finset.card_union_of_disjoint hIS₁, Finset.card_union_of_disjoint hIS₂,
    Finset.card_image_of_injective _ e.injective, Finset.card_image_of_injective _ e.injective]
  obtain ⟨hcase1, hcase2⟩ := evenSortIdx_cards (p := I.card) (even_card_symmDiff A B)
    (even_inter_of_symmDiff_empty A B)
  by_cases hpar : (D.card / 2) % 2 = I.card % 2
  · obtain ⟨hc1, hc2⟩ := hcase1 hpar
    rw [hc1, hc2]
    refine ⟨?_, ?_⟩ <;> exact Nat.even_iff.mpr (by omega)
  · obtain ⟨hm1, hc1, hc2⟩ := hcase2 hpar
    rw [hc1, hc2]
    refine ⟨?_, ?_⟩ <;> exact Nat.even_iff.mpr (by omega)

/-- The ordered parity-adjusted sorted pair `(A♯, B♯)` associated with `A, B : EvenSubset n`. -/
def evenSortPair {n : ℕ} (A B : EvenSubset n) : EvenSubset n × EvenSubset n :=
  (⟨evenSortRawSet (A.1 ∩ B.1) (symmDiff A.1 B.1) true, (evenSortRaw_even_cards A B).1⟩,
   ⟨evenSortRawSet (A.1 ∩ B.1) (symmDiff A.1 B.1) false, (evenSortRaw_even_cards A B).2⟩)

/-- The unordered parity-adjusted sorted pair `esort(A, B) = s(A♯, B♯)`. -/
def evenSort {n : ℕ} (A B : EvenSubset n) : Sym2 (EvenSubset n) :=
  s((evenSortPair A B).1, (evenSortPair A B).2)

/-- A pair `(A, B)` of even subsets is *even-sorted* if `s(A, B) = esort(A, B)`. -/
def IsEvenSorted {n : ℕ} (A B : EvenSubset n) : Prop :=
  s(A, B) = evenSort A B

theorem evenSort_def {n : ℕ} (A B : EvenSubset n) :
    evenSort A B = s((evenSortPair A B).1, (evenSortPair A B).2) :=
  rfl

theorem isEvenSorted_def {n : ℕ} (A B : EvenSubset n) :
    IsEvenSorted A B ↔ s(A, B) = evenSort A B :=
  Iff.rfl

/-- The intersection of the parity-adjusted sorted pair equals `A ∩ B`. -/
theorem evenSortPair_inter {n : ℕ} (A B : EvenSubset n) :
    (evenSortPair A B).1.1 ∩ (evenSortPair A B).2.1 = A.1 ∩ B.1 := by
  classical
  simp only [evenSortPair, evenSortRawSet, ↓reduceIte, Bool.false_eq_true]
  set I := A.1 ∩ B.1
  set D := symmDiff A.1 B.1
  set e : Fin D.card ↪o Fin n := D.orderEmbOfFin rfl
  have hdisj : Disjoint ((evenSortFirstIdx D.card I.card).image e)
      ((evenSortSecondIdx D.card I.card).image e) :=
    disjoint_image_of_inj e.injective (evenSortIdx_disjoint D.card I.card)
  ext x
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨hx1 | hx1, hx2 | hx2⟩
    · exact hx1
    · exact hx1
    · exact hx2
    · exact False.elim (Finset.disjoint_left.mp hdisj hx1 hx2)
  · intro hx
    exact ⟨Or.inl hx, Or.inl hx⟩

/-- The symmetric difference of the parity-adjusted sorted pair equals `symmDiff A B`. -/
theorem evenSortPair_symmDiff {n : ℕ} (A B : EvenSubset n) :
    symmDiff (evenSortPair A B).1.1 (evenSortPair A B).2.1 = symmDiff A.1 B.1 := by
  have haux : ∀ (I D S₁ S₂ : Finset (Fin n)),
      S₁ ∪ S₂ = D → Disjoint S₁ S₂ → Disjoint I D →
      symmDiff (I ∪ S₁) (I ∪ S₂) = D := by
    intro I D S₁ S₂ hU hD12 hID
    ext x
    have hx1 : ¬ (x ∈ I ∧ x ∈ S₁) := fun h ↦
      Finset.disjoint_left.mp (hID.mono_right (fun y hy ↦ hU ▸ Finset.mem_union_left _ hy)) h.1 h.2
    have hx2 : ¬ (x ∈ I ∧ x ∈ S₂) := fun h ↦
      Finset.disjoint_left.mp (hID.mono_right (fun y hy ↦ hU ▸ Finset.mem_union_right _ hy)) h.1 h.2
    have hx12 : ¬ (x ∈ S₁ ∧ x ∈ S₂) := fun h ↦ Finset.disjoint_left.mp hD12 h.1 h.2
    have hxD : x ∈ D ↔ x ∈ S₁ ∨ x ∈ S₂ := by rw [← hU, Finset.mem_union]
    rw [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_union]
    have hmem : ∀ P Q R S : Prop,
        ¬(P ∧ Q) → ¬(P ∧ R) → ¬(Q ∧ R) → (S ↔ Q ∨ R) →
        (((P ∨ Q) ∧ ¬(P ∨ R)) ∨ ((P ∨ R) ∧ ¬(P ∨ Q)) ↔ S) := by
      intro P Q R S hPQ hPR hQR hS
      refine ⟨?_, ?_⟩
      · rintro (⟨hP | hQ, hnPR⟩ | ⟨hP | hR, hnPQ⟩)
        · exact False.elim (hnPR (Or.inl hP))
        · exact hS.mpr (Or.inl hQ)
        · exact False.elim (hnPQ (Or.inl hP))
        · exact hS.mpr (Or.inr hR)
      · intro hs
        rcases hS.mp hs with hQ | hR
        · exact Or.inl ⟨Or.inr hQ, fun hPR' ↦
            hPR'.elim (fun hP ↦ hPQ ⟨hP, hQ⟩) (fun hR ↦ hQR ⟨hQ, hR⟩)⟩
        · exact Or.inr ⟨Or.inr hR, fun hPQ' ↦
            hPQ'.elim (fun hP ↦ hPR ⟨hP, hR⟩) (fun hQ ↦ hQR ⟨hQ, hR⟩)⟩
    exact hmem (x ∈ I) (x ∈ S₁) (x ∈ S₂) (x ∈ D) hx1 hx2 hx12 hxD
  simp only [evenSortPair, evenSortRawSet, ↓reduceIte, Bool.false_eq_true]
  set D := symmDiff A.1 B.1
  set e : Fin D.card ↪o Fin n := D.orderEmbOfFin rfl
  exact haux (A.1 ∩ B.1) D ((evenSortFirstIdx D.card (A.1 ∩ B.1).card).image e)
    ((evenSortSecondIdx D.card (A.1 ∩ B.1).card).image e)
    (by rw [← Finset.image_union, evenSortIdx_union, image_orderEmbOfFin_univ])
    (disjoint_image_of_inj e.injective (evenSortIdx_disjoint _ _))
    (disjoint_inter_symmDiff A.1 B.1)

private theorem evenSortPair_eq_of_inter_and_symmDiff {n : ℕ} {U V A B : EvenSubset n}
    (hI : U.1 ∩ V.1 = A.1 ∩ B.1) (hD : symmDiff U.1 V.1 = symmDiff A.1 B.1) :
    evenSortPair U V = evenSortPair A B := by
  have h1 : (evenSortPair U V).1.1 = (evenSortPair A B).1.1 := by
    change evenSortRawSet (U.1 ∩ V.1) (symmDiff U.1 V.1) true =
      evenSortRawSet (A.1 ∩ B.1) (symmDiff A.1 B.1) true
    rw [hI, hD]
  have h2 : (evenSortPair U V).2.1 = (evenSortPair A B).2.1 := by
    change evenSortRawSet (U.1 ∩ V.1) (symmDiff U.1 V.1) false =
      evenSortRawSet (A.1 ∩ B.1) (symmDiff A.1 B.1) false
    rw [hI, hD]
  exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

/-- The ordered parity-adjusted sorting operation is symmetric in its two arguments. -/
theorem evenSortPair_symm {n : ℕ} (A B : EvenSubset n) :
    evenSortPair B A = evenSortPair A B :=
  evenSortPair_eq_of_inter_and_symmDiff (Finset.inter_comm B.1 A.1) (symmDiff_comm B.1 A.1)

/-- The unordered parity-adjusted sorting operation is symmetric. -/
theorem evenSort_symm {n : ℕ} (A B : EvenSubset n) :
    evenSort B A = evenSort A B := by
  rw [evenSort_def, evenSort_def, evenSortPair_symm]

/-- Symmetry of `IsEvenSorted`. -/
theorem isEvenSorted_symm {n : ℕ} {A B : EvenSubset n} (h : IsEvenSorted A B) :
    IsEvenSorted B A := by
  rw [isEvenSorted_def, Sym2.eq_swap, evenSort_symm]
  exact h

/-- Every diagonal pair `(A, A)` is even-sorted. -/
theorem isEvenSorted_self {n : ℕ} (A : EvenSubset n) : IsEvenSorted A A := by
  rw [isEvenSorted_def, evenSort_def]
  have h1 : (evenSortPair A A).1 = A := by
    ext i
    simp [evenSortPair, evenSortRawSet]
  have h2 : (evenSortPair A A).2 = A := by
    ext i
    simp [evenSortPair, evenSortRawSet]
  rw [h1, h2]

/-- The output of `evenSortPair A B` is always even-sorted. -/
theorem isEvenSorted_evenSortPair {n : ℕ} (A B : EvenSubset n) :
    IsEvenSorted (evenSortPair A B).1 (evenSortPair A B).2 := by
  rw [isEvenSorted_def, evenSort_def]
  have hidem : evenSortPair (evenSortPair A B).1 (evenSortPair A B).2 = evenSortPair A B :=
    evenSortPair_eq_of_inter_and_symmDiff (evenSortPair_inter A B) (evenSortPair_symmDiff A B)
  rw [hidem]

/-- Parity-adjusted sorting preserves the sum of characteristic vectors. -/
theorem charVec_evenSortPair_add {n : ℕ} (A B : EvenSubset n) :
    charVec (evenSortPair A B).1.1 + charVec (evenSortPair A B).2.1 =
      charVec A.1 + charVec B.1 := by
  rw [charVec_add_charVec, charVec_add_charVec, evenSortPair_inter, evenSortPair_symmDiff]

/-- Pairs with the same sum of characteristic vectors have identical intersection and symmetric
difference, hence identical `evenSortPair`. -/
theorem evenSortPair_eq_of_charVec_add_eq {n : ℕ} {U V A B : EvenSubset n}
    (h : charVec U.1 + charVec V.1 = charVec A.1 + charVec B.1) :
    evenSortPair U V = evenSortPair A B := by
  have hI : U.1 ∩ V.1 = A.1 ∩ B.1 := by
    ext i
    have hi := DFunLike.congr_fun h i
    simp only [Finsupp.add_apply, charVec_apply, Finset.mem_inter] at hi ⊢
    by_cases hU : i ∈ U.1 <;> by_cases hV : i ∈ V.1 <;>
      by_cases hA : i ∈ A.1 <;> by_cases hB : i ∈ B.1 <;> simp_all
  have hD : symmDiff U.1 V.1 = symmDiff A.1 B.1 := by
    ext i
    have hi := DFunLike.congr_fun h i
    simp only [Finsupp.add_apply, charVec_apply, Finset.mem_symmDiff] at hi ⊢
    by_cases hU : i ∈ U.1 <;> by_cases hV : i ∈ V.1 <;>
      by_cases hA : i ∈ A.1 <;> by_cases hB : i ∈ B.1 <;> simp_all
  exact evenSortPair_eq_of_inter_and_symmDiff hI hD

/-- Every quadratic parity-adjusted sorting binomial `q_A q_B - q_{A♯} q_{B♯}` belongs to the
cycle cut ideal. -/
theorem sorting_binomial_mem_cycleCutIdeal (K : Type*) [CommRing K] {n : ℕ}
    (A B : EvenSubset n) :
    X A * X B - X (evenSortPair A B).1 * X (evenSortPair A B).2 ∈ cycleCutIdeal K n := by
  rw [cycleCutIdeal_eq_toricIdeal]
  simp_rw [X, monomial_mul_monomial, one_mul]
  refine TauCeti.monomial_sub_monomial_mem_toricIdeal ?_
  simp only [map_add, Finsupp.linearCombination_single, one_smul]
  ext x
  cases x with
  | inl i =>
    have hi := DFunLike.congr_fun (charVec_evenSortPair_add A B) i
    simp only [Finsupp.add_apply, cycleCutExponent_apply_inl, charVec_apply] at hi ⊢
    exact hi.symm
  | inr i =>
    have hi := DFunLike.congr_fun (charVec_evenSortPair_add A B) i
    simp only [Finsupp.add_apply, cycleCutExponent_apply_inr, charVec_apply] at hi ⊢
    by_cases h1 : i ∈ (evenSortPair A B).1.1 <;> by_cases h2 : i ∈ (evenSortPair A B).2.1 <;>
      by_cases hA : i ∈ A.1 <;> by_cases hB : i ∈ B.1 <;> simp_all

/-! ### Prefix-count paths and shape of even-sorted pairs -/

/-- The prefix-count path $F_k(U) = |U \cap \{0, \dots, k - 1\}|$ of a subset
`U : Finset (Fin n)`. -/
def prefixCount {n : ℕ} (U : Finset (Fin n)) (k : ℕ) : ℕ :=
  (U.filter (fun i : Fin n ↦ (i : ℕ) < k)).card

theorem prefixCount_def {n : ℕ} (U : Finset (Fin n)) (k : ℕ) :
    prefixCount U k = (U.filter (fun i : Fin n ↦ (i : ℕ) < k)).card :=
  rfl

@[simp]
theorem prefixCount_zero {n : ℕ} (U : Finset (Fin n)) : prefixCount U 0 = 0 := by
  simp [prefixCount_def]

@[simp]
theorem prefixCount_empty (n k : ℕ) : prefixCount (∅ : Finset (Fin n)) k = 0 := by
  simp [prefixCount_def]

theorem prefixCount_eq_card_of_ge {n : ℕ} (U : Finset (Fin n)) {k : ℕ} (hk : n ≤ k) :
    prefixCount U k = U.card := by
  rw [prefixCount_def]
  congr 1
  ext i
  simp [lt_of_lt_of_le i.isLt hk]

@[simp]
theorem prefixCount_self {n : ℕ} (U : Finset (Fin n)) : prefixCount U n = U.card :=
  prefixCount_eq_card_of_ge U le_rfl

theorem prefixCount_monotone {n : ℕ} (U : Finset (Fin n)) : Monotone (prefixCount U) := by
  intro a b hab
  rw [prefixCount_def, prefixCount_def]
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, lt_of_lt_of_le hi.2 hab⟩

theorem prefixCount_le_self {n : ℕ} (U : Finset (Fin n)) (k : ℕ) : prefixCount U k ≤ k := by
  let f : { i : Fin n // i ∈ U.filter (fun i : Fin n ↦ (i : ℕ) < k) } ↪ Fin k :=
    ⟨fun x ↦ ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩, by
      intro a b h
      have hv := Fin.mk.inj_iff.mp h
      exact Subtype.ext (Fin.ext hv)⟩
  rw [prefixCount_def, ← Fintype.card_coe]
  simpa using Fintype.card_le_of_injective f f.injective

theorem prefixCount_step {n : ℕ} (U : Finset (Fin n)) (i : Fin n) :
    prefixCount U (i + 1) = prefixCount U i + if i ∈ U then 1 else 0 := by
  rw [prefixCount_def, prefixCount_def]
  by_cases hi : i ∈ U
  · have hfilter : U.filter (fun j : Fin n ↦ (j : ℕ) < (i : ℕ) + 1) =
        insert i (U.filter (fun j : Fin n ↦ (j : ℕ) < i)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
      constructor
      · rintro ⟨hjU, hjlt⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjlt with hlt | heq
        · exact Or.inr ⟨hjU, hlt⟩
        · exact Or.inl heq
      · rintro (heq | ⟨hjU, hlt⟩)
        · have hj : j = i := Fin.ext heq
          exact ⟨hj ▸ hi, heq ▸ Nat.lt_succ_self (i : ℕ)⟩
        · exact ⟨hjU, Nat.lt_succ_of_lt hlt⟩
    have hnotmem : i ∉ U.filter (fun j : Fin n ↦ (j : ℕ) < i) := by
      simp
    have hite : (if i ∈ U then 1 else 0) = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hi h
    rw [hfilter, Finset.card_insert_of_notMem hnotmem, hite, add_comm]
  · have hfilter : U.filter (fun j : Fin n ↦ (j : ℕ) < (i : ℕ) + 1) =
        U.filter (fun j : Fin n ↦ (j : ℕ) < i) := by
      ext j
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hjU, hjlt⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjlt with hlt | heq
        · exact ⟨hjU, hlt⟩
        · exfalso
          exact hi (Fin.ext heq ▸ hjU)
      · rintro ⟨hjU, hlt⟩
        exact ⟨hjU, Nat.lt_succ_of_lt hlt⟩
    have hite : (if i ∈ U then 1 else 0) = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hi
    rw [hfilter, hite, add_zero]

private theorem prefixCount_union_of_disjoint {n : ℕ} {U V : Finset (Fin n)}
    (h : Disjoint U V) (k : ℕ) :
    prefixCount (U ∪ V) k = prefixCount U k + prefixCount V k := by
  rw [prefixCount_def, prefixCount_def, prefixCount_def, Finset.filter_union]
  exact Finset.card_union_of_disjoint (h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))

private theorem card_filter_lt_orderEmb {n d : ℕ} (e : Fin d ↪o Fin n) (k : ℕ) :
    let c := ((Finset.univ.image e).filter (fun i : Fin n ↦ (i : ℕ) < k)).card
    ∀ r : Fin d, ((e r : ℕ) < k ↔ (r : ℕ) < c) := by
  intro c r
  set S := (Finset.univ.image e).filter (fun i : Fin n ↦ (i : ℕ) < k)
  have hc : S.card = c := rfl
  constructor
  · intro hr
    have hsub : Finset.univ.filter (fun s : Fin d ↦ (s : ℕ) ≤ (r : ℕ)) ⊆
        Finset.univ.filter (fun s : Fin d ↦ e s ∈ S) := by
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_image] at hs ⊢
      refine ⟨⟨s, rfl⟩, ?_⟩
      have hes : (e s : ℕ) ≤ (e r : ℕ) := e.monotone (Fin.le_iff_val_le_val.mpr hs)
      omega
    have hcard_le : (Finset.univ.filter (fun s : Fin d ↦ (s : ℕ) ≤ (r : ℕ))).card ≤ S.card := by
      calc (Finset.univ.filter (fun s : Fin d ↦ (s : ℕ) ≤ (r : ℕ))).card
          ≤ (Finset.univ.filter (fun s : Fin d ↦ e s ∈ S)).card := Finset.card_le_card hsub
        _ = ((Finset.univ.filter (fun s : Fin d ↦ e s ∈ S)).image e).card :=
            (Finset.card_image_of_injective _ e.injective).symm
        _ ≤ S.card := Finset.card_le_card fun x hx ↦ by
            rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
            exact (Finset.mem_filter.mp hs).2
    have hcard_Iic : (Finset.univ.filter (fun s : Fin d ↦ (s : ℕ) ≤ (r : ℕ))).card =
        (r : ℕ) + 1 := by
      let g : Fin ((r : ℕ) + 1) ↪ Fin d :=
        ⟨fun t ↦ ⟨t.1, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj_iff.mp h)⟩
      have himg : Finset.univ.filter (fun s : Fin d ↦ (s : ℕ) ≤ (r : ℕ)) = Finset.univ.map g := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hs
          exact ⟨⟨s.1, by omega⟩, Fin.ext rfl⟩
        · rintro ⟨t, rfl⟩
          change (t : ℕ) ≤ (r : ℕ)
          omega
      rw [himg, Finset.card_map, Finset.card_fin]
    omega
  · intro hrc
    by_contra hnot
    have hge : k ≤ (e r : ℕ) := Nat.not_lt.mp hnot
    have hsub : S ⊆ (Finset.univ.filter (fun s : Fin d ↦ (s : ℕ) < (r : ℕ))).image e := by
      intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
      rcases hx with ⟨⟨s, rfl⟩, hxk⟩
      refine ⟨s, ?_, rfl⟩
      have hsr : e s < e r := Fin.lt_def.mpr (lt_of_lt_of_le hxk hge)
      exact Fin.lt_def.mp (e.lt_iff_lt.mp hsr)
    have hcard_lt : (Finset.univ.filter (fun s : Fin d ↦ (s : ℕ) < (r : ℕ))).card = (r : ℕ) := by
      let g : Fin (r : ℕ) ↪ Fin d :=
        ⟨fun t ↦ ⟨t.1, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj_iff.mp h)⟩
      have himg : Finset.univ.filter (fun s : Fin d ↦ (s : ℕ) < (r : ℕ)) = Finset.univ.map g := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hs
          exact ⟨⟨s.1, hs⟩, Fin.ext rfl⟩
        · rintro ⟨t, rfl⟩
          exact t.2
      rw [himg, Finset.card_map, Finset.card_fin]
    have hle : c ≤ (r : ℕ) := by
      calc c = S.card := rfl
        _ ≤ ((Finset.univ.filter (fun s : Fin d ↦ (s : ℕ) < (r : ℕ))).image e).card :=
            Finset.card_le_card hsub
        _ = (Finset.univ.filter (fun s : Fin d ↦ (s : ℕ) < (r : ℕ))).card :=
            Finset.card_image_of_injective _ e.injective
        _ = (r : ℕ) := hcard_lt
    omega

private theorem card_filter_lt_even (c : ℕ) :
    (Finset.univ.filter (fun r : Fin c ↦ Even (r : ℕ))).card = (c + 1) / 2 := by
  let f : Fin ((c + 1) / 2) ↪ Fin c :=
    ⟨fun t ↦ ⟨2 * t.1, by omega⟩, by
      intro a b h
      have hv := Fin.mk.inj_iff.mp h
      exact Fin.ext (by omega)⟩
  have himg : Finset.univ.filter (fun r : Fin c ↦ Even (r : ℕ)) = Finset.univ.map f := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨⟨t, by omega⟩, ?_⟩
      ext
      change 2 * t = r.1
      omega
    · rintro ⟨t, rfl⟩
      exact ⟨t.1, by change 2 * t.1 = t.1 + t.1; omega⟩
  rw [himg, Finset.card_map, Finset.card_fin]

private theorem card_filter_lt_odd (c : ℕ) :
    (Finset.univ.filter (fun r : Fin c ↦ ¬ Even (r : ℕ))).card = c / 2 := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin c))) (p := fun r : Fin c ↦ Even (r : ℕ))
  rw [card_filter_lt_even, Finset.card_fin] at h
  omega

/-- Shape of the prefix-count paths of an even-sorted pair. -/
theorem exists_prefixCount_ge_of_isEvenSorted {n : ℕ} {U V : EvenSubset n}
    (h : IsEvenSorted U V) :
    ∃ U' V' : EvenSubset n,
      s(U', V') = s(U, V) ∧
      (∀ k ≤ n, prefixCount V'.1 k ≤ prefixCount U'.1 k) ∧
      ((U'.1.card = V'.1.card ∧
          ∀ k ≤ n, prefixCount U'.1 k - prefixCount V'.1 k ∈ ({0, 1} : Set ℕ)) ∨
        (U'.1.card = V'.1.card + 2 ∧
          (∀ k ≤ n, prefixCount U'.1 k - prefixCount V'.1 k ∈ ({0, 1, 2} : Set ℕ)) ∧
          ∀ k l, k ≤ l → l ≤ n →
            prefixCount U'.1 k - prefixCount V'.1 k = 2 →
            prefixCount U'.1 l - prefixCount V'.1 l = 2)) := by
  classical
  refine ⟨(evenSortPair U V).1, (evenSortPair U V).2, h.symm, ?_⟩
  set I := U.1 ∩ V.1
  set D := symmDiff U.1 V.1
  set e : Fin D.card ↪o Fin n := D.orderEmbOfFin rfl
  have hD_img : Finset.univ.image e = D := image_orderEmbOfFin_univ D
  have hID : Disjoint I D := disjoint_inter_symmDiff U.1 V.1
  have hS_union : (evenSortFirstIdx D.card I.card).image e ∪
      (evenSortSecondIdx D.card I.card).image e = D := by
    rw [← Finset.image_union, evenSortIdx_union, hD_img]
  have hIS₁ : Disjoint I ((evenSortFirstIdx D.card I.card).image e) :=
    hID.mono_right (fun x hx ↦ hS_union ▸ Finset.mem_union_left _ hx)
  have hIS₂ : Disjoint I ((evenSortSecondIdx D.card I.card).image e) :=
    hID.mono_right (fun x hx ↦ hS_union ▸ Finset.mem_union_right _ hx)
  have hdiff_eq (k : ℕ) :
      prefixCount (evenSortPair U V).1.1 k =
        prefixCount I k + ((evenSortFirstIdx D.card I.card).filter
          (fun r : Fin D.card ↦ (r : ℕ) < (D.filter (fun i : Fin n ↦ (i : ℕ) < k)).card)).card ∧
      prefixCount (evenSortPair U V).2.1 k =
        prefixCount I k + ((evenSortSecondIdx D.card I.card).filter
          (fun r : Fin D.card ↦ (r : ℕ) < (D.filter (fun i : Fin n ↦ (i : ℕ) < k)).card)).card := by
    set c := (D.filter (fun i : Fin n ↦ (i : ℕ) < k)).card
    have hc : c = ((Finset.univ.image e).filter (fun i : Fin n ↦ (i : ℕ) < k)).card := by
      simp [c, hD_img]
    have hpred := card_filter_lt_orderEmb e k
    simp only [← hc] at hpred
    have h1 : prefixCount ((evenSortFirstIdx D.card I.card).image e) k =
        ((evenSortFirstIdx D.card I.card).filter (fun r : Fin D.card ↦ (r : ℕ) < c)).card := by
      rw [prefixCount_def, Finset.filter_image,
        Finset.card_image_of_injective _ e.injective]
      congr 1
      ext r
      simp [hpred r]
    have h2 : prefixCount ((evenSortSecondIdx D.card I.card).image e) k =
        ((evenSortSecondIdx D.card I.card).filter (fun r : Fin D.card ↦ (r : ℕ) < c)).card := by
      rw [prefixCount_def, Finset.filter_image,
        Finset.card_image_of_injective _ e.injective]
      congr 1
      ext r
      simp [hpred r]
    refine ⟨?_, ?_⟩
    · have hfst : (evenSortPair U V).1.1 = I ∪ (evenSortFirstIdx D.card I.card).image e := by
        simp only [evenSortPair, evenSortRawSet, ↓reduceIte, Bool.false_eq_true]
        rfl
      rw [hfst, prefixCount_union_of_disjoint hIS₁, h1]
    · have hsnd : (evenSortPair U V).2.1 = I ∪ (evenSortSecondIdx D.card I.card).image e := by
        simp only [evenSortPair, evenSortRawSet, ↓reduceIte, Bool.false_eq_true]
        rfl
      rw [hsnd, prefixCount_union_of_disjoint hIS₂, h2]
  have hstep (k : ℕ) :
      (D.filter (fun i : Fin n ↦ (i : ℕ) < k)).card ≤ D.card ∧
      ((evenSortFirstIdx D.card I.card).filter
        (fun r : Fin D.card ↦ (r : ℕ) < (D.filter (fun i : Fin n ↦ (i : ℕ) < k)).card)).card =
        (if (D.card / 2) % 2 = I.card % 2 then
          ((D.filter (fun i : Fin n ↦ (i : ℕ) < k)).card + 1) / 2
         else
          ((D.filter (fun i : Fin n ↦ (i : ℕ) < k)).card + 1) / 2 +
            if (D.filter (fun i : Fin n ↦ (i : ℕ) < k)).card = D.card then 1 else 0) ∧
      ((evenSortSecondIdx D.card I.card).filter
        (fun r : Fin D.card ↦ (r : ℕ) < (D.filter (fun i : Fin n ↦ (i : ℕ) < k)).card)).card =
        (if (D.card / 2) % 2 = I.card % 2 then
          (D.filter (fun i : Fin n ↦ (i : ℕ) < k)).card / 2
         else
          (D.filter (fun i : Fin n ↦ (i : ℕ) < k)).card / 2 -
            if (D.filter (fun i : Fin n ↦ (i : ℕ) < k)).card = D.card then 1 else 0) := by
    have hc_le : (D.filter (fun i : Fin n ↦ (i : ℕ) < k)).card ≤ D.card :=
      Finset.card_filter_le _ _
    generalize (D.filter (fun i : Fin n ↦ (i : ℕ) < k)).card = c at hc_le ⊢
    let emb : Fin c ↪ Fin D.card :=
      ⟨fun t ↦ ⟨t.1, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj_iff.mp h)⟩
    have heven_c : (Finset.univ.filter (fun r : Fin D.card ↦
        Even (r : ℕ) ∧ (r : ℕ) < c)).card = (c + 1) / 2 := by
      have himg : Finset.univ.filter (fun r : Fin D.card ↦ Even (r : ℕ) ∧ (r : ℕ) < c) =
          (Finset.univ.filter (fun t : Fin c ↦ Even (t : ℕ))).map emb := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
        constructor
        · rintro ⟨he, hlt⟩
          exact ⟨⟨r.1, hlt⟩, he, Fin.ext rfl⟩
        · rintro ⟨t, he, rfl⟩
          exact ⟨he, t.2⟩
      rw [himg, Finset.card_map, card_filter_lt_even]
    have hodd_c : (Finset.univ.filter (fun r : Fin D.card ↦
        ¬ Even (r : ℕ) ∧ (r : ℕ) < c)).card = c / 2 := by
      have himg : Finset.univ.filter (fun r : Fin D.card ↦ ¬ Even (r : ℕ) ∧ (r : ℕ) < c) =
          (Finset.univ.filter (fun t : Fin c ↦ ¬ Even (t : ℕ))).map emb := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
        constructor
        · rintro ⟨he, hlt⟩
          exact ⟨⟨r.1, hlt⟩, he, Fin.ext rfl⟩
        · rintro ⟨t, he, rfl⟩
          exact ⟨he, t.2⟩
      rw [himg, Finset.card_map, card_filter_lt_odd]
    refine ⟨hc_le, ?_, ?_⟩
    · by_cases hpar : (D.card / 2) % 2 = I.card % 2
      · simp only [evenSortFirstIdx, hpar, ↓reduceIte, Finset.filter_filter]
        exact heven_c
      · obtain ⟨m, hmD⟩ := even_card_symmDiff U V
        have h2m : D.card = 2 * m := by rw [hmD]; ring
        have hm1 : 1 ≤ m := by
          by_contra h0
          have hp_even := even_inter_of_symmDiff_empty U V (by omega)
          have hp_mod : I.card % 2 = 0 := Nat.even_iff.mp hp_even
          omega
        let last : Fin D.card := ⟨D.card - 1, by omega⟩
        have hnot_even_last : ¬ Even (last : ℕ) := by
          simp only [last, h2m, Nat.even_iff]
          omega
        have hfilt : (evenSortFirstIdx D.card I.card).filter (fun r : Fin D.card ↦ (r : ℕ) < c) =
            if c = D.card then
              insert last (Finset.univ.filter (fun r : Fin D.card ↦ Even (r : ℕ) ∧ (r : ℕ) < c))
            else
              Finset.univ.filter (fun r : Fin D.card ↦ Even (r : ℕ) ∧ (r : ℕ) < c) := by
          split_ifs with hceq
          · ext r
            simp only [evenSortFirstIdx, hpar, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_insert, Fin.ext_iff, last, hceq]
            constructor
            · rintro ⟨he | hlast, hlt⟩
              · exact Or.inr ⟨he, hlt⟩
              · exact Or.inl hlast
            · rintro (hlast | ⟨he, hlt⟩)
              · exact ⟨Or.inr hlast, by omega⟩
              · exact ⟨Or.inl he, hlt⟩
          · ext r
            simp only [evenSortFirstIdx, hpar, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
              true_and]
            constructor
            · rintro ⟨he | hlast, hlt⟩
              · exact ⟨he, hlt⟩
              · exfalso
                omega
            · rintro ⟨he, hlt⟩
              exact ⟨Or.inl he, hlt⟩
        simp only [hpar, ↓reduceIte, hfilt]
        split_ifs with hceq
        · have hnotmem : last ∉ Finset.univ.filter
              (fun r : Fin D.card ↦ Even (r : ℕ) ∧ (r : ℕ) < c) := by
            simp [hnot_even_last]
          rw [Finset.card_insert_of_notMem hnotmem, heven_c]
        · rw [heven_c, add_zero]
    · by_cases hpar : (D.card / 2) % 2 = I.card % 2
      · simp only [evenSortSecondIdx, hpar, ↓reduceIte, Finset.filter_filter]
        exact hodd_c
      · obtain ⟨m, hmD⟩ := even_card_symmDiff U V
        have h2m : D.card = 2 * m := by rw [hmD]; ring
        have hm1 : 1 ≤ m := by
          by_contra h0
          have hp_even := even_inter_of_symmDiff_empty U V (by omega)
          have hp_mod : I.card % 2 = 0 := Nat.even_iff.mp hp_even
          omega
        let last : Fin D.card := ⟨D.card - 1, by omega⟩
        have hnot_even_last : ¬ Even (last : ℕ) := by
          simp only [last, h2m, Nat.even_iff]
          omega
        have hfilt : (evenSortSecondIdx D.card I.card).filter (fun r : Fin D.card ↦ (r : ℕ) < c) =
            if c = D.card then
              (Finset.univ.filter (fun r : Fin D.card ↦ ¬ Even (r : ℕ) ∧ (r : ℕ) < c)).erase last
            else
              Finset.univ.filter (fun r : Fin D.card ↦ ¬ Even (r : ℕ) ∧ (r : ℕ) < c) := by
          split_ifs with hceq
          · ext r
            simp only [evenSortSecondIdx, hpar, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_erase, last]
            constructor
            · rintro ⟨⟨he, hne⟩, hlt⟩
              exact ⟨fun hreq ↦ hne (congrArg Fin.val hreq), he, hlt⟩
            · rintro ⟨hne, he, hlt⟩
              exact ⟨⟨he, fun hv ↦ hne (Fin.ext hv)⟩, hlt⟩
          · ext r
            simp only [evenSortSecondIdx, hpar, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
              true_and]
            constructor
            · rintro ⟨⟨he, _⟩, hlt⟩
              exact ⟨he, hlt⟩
            · rintro ⟨he, hlt⟩
              exact ⟨⟨he, by omega⟩, hlt⟩
        simp only [hpar, ↓reduceIte, hfilt]
        split_ifs with hceq
        · have hmem : last ∈ Finset.univ.filter
              (fun r : Fin D.card ↦ ¬ Even (r : ℕ) ∧ (r : ℕ) < c) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, last, hceq]
            exact ⟨hnot_even_last, by omega⟩
          rw [Finset.card_erase_of_mem hmem, hodd_c]
        · rw [hodd_c, Nat.sub_zero]
  have hcards :
      ((D.card / 2) % 2 = I.card % 2 →
        (evenSortPair U V).1.1.card = (evenSortPair U V).2.1.card) ∧
      ((D.card / 2) % 2 ≠ I.card % 2 →
        (evenSortPair U V).1.1.card = (evenSortPair U V).2.1.card + 2) := by
    have hcard_n1 := (hdiff_eq n).1
    have hcard_n2 := (hdiff_eq n).2
    rw [prefixCount_self, prefixCount_self] at hcard_n1 hcard_n2
    have hcn : (D.filter (fun i : Fin n ↦ (i : ℕ) < n)).card = D.card := by
      rw [← prefixCount_def, prefixCount_self]
    obtain ⟨_, hs1, hs2⟩ := hstep n
    rw [hcn] at hcard_n1 hcard_n2 hs1 hs2
    rw [hs1] at hcard_n1
    rw [hs2] at hcard_n2
    obtain ⟨m, hmD⟩ := even_card_symmDiff U V
    have h2m : D.card = 2 * m := by rw [hmD]; ring
    constructor
    · intro hpar
      simp only [hpar, ↓reduceIte] at hcard_n1 hcard_n2
      omega
    · intro hpar
      have hm1 : 1 ≤ m := by
        by_contra h0
        have hp_even := even_inter_of_symmDiff_empty U V (by omega)
        have hp_mod : I.card % 2 = 0 := Nat.even_iff.mp hp_even
        omega
      simp only [hpar, ↓reduceIte] at hcard_n1 hcard_n2
      omega
  by_cases hpar : (D.card / 2) % 2 = I.card % 2
  · refine ⟨fun k _ ↦ ?_, Or.inl ⟨hcards.1 hpar, fun k _ ↦ ?_⟩⟩
    · set c := (D.filter (fun i : Fin n ↦ (i : ℕ) < k)).card
      obtain ⟨h1, h2⟩ := hdiff_eq k
      obtain ⟨hc_le, hs1, hs2⟩ := hstep k
      simp only [hpar, ↓reduceIte] at hs1 hs2
      change prefixCount (evenSortPair U V).1.1 k = prefixCount I k +
        ((evenSortFirstIdx D.card I.card).filter (fun r : Fin D.card ↦ (r : ℕ) < c)).card at h1
      change prefixCount (evenSortPair U V).2.1 k = prefixCount I k +
        ((evenSortSecondIdx D.card I.card).filter (fun r : Fin D.card ↦ (r : ℕ) < c)).card at h2
      rw [hs1] at h1
      rw [hs2] at h2
      omega
    · set c := (D.filter (fun i : Fin n ↦ (i : ℕ) < k)).card
      obtain ⟨h1, h2⟩ := hdiff_eq k
      obtain ⟨hc_le, hs1, hs2⟩ := hstep k
      simp only [hpar, ↓reduceIte] at hs1 hs2
      change prefixCount (evenSortPair U V).1.1 k = prefixCount I k +
        ((evenSortFirstIdx D.card I.card).filter (fun r : Fin D.card ↦ (r : ℕ) < c)).card at h1
      change prefixCount (evenSortPair U V).2.1 k = prefixCount I k +
        ((evenSortSecondIdx D.card I.card).filter (fun r : Fin D.card ↦ (r : ℕ) < c)).card at h2
      rw [hs1] at h1
      rw [hs2] at h2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
  · obtain ⟨m, hmD⟩ := even_card_symmDiff U V
    have h2m : D.card = 2 * m := by rw [hmD]; ring
    have hm1 : 1 ≤ m := by
      by_contra h0
      have hp_even := even_inter_of_symmDiff_empty U V (by omega)
      have hp_mod : I.card % 2 = 0 := Nat.even_iff.mp hp_even
      omega
    refine ⟨fun k _ ↦ ?_, Or.inr ⟨hcards.2 hpar, fun k _ ↦ ?_, fun k l hkl _ h2 ↦ ?_⟩⟩
    · set c := (D.filter (fun i : Fin n ↦ (i : ℕ) < k)).card
      obtain ⟨h1, h2⟩ := hdiff_eq k
      obtain ⟨hc_le, hs1, hs2⟩ := hstep k
      simp only [hpar, ↓reduceIte] at hs1 hs2
      change prefixCount (evenSortPair U V).1.1 k = prefixCount I k +
        ((evenSortFirstIdx D.card I.card).filter (fun r : Fin D.card ↦ (r : ℕ) < c)).card at h1
      change prefixCount (evenSortPair U V).2.1 k = prefixCount I k +
        ((evenSortSecondIdx D.card I.card).filter (fun r : Fin D.card ↦ (r : ℕ) < c)).card at h2
      rw [hs1] at h1
      rw [hs2] at h2
      omega
    · set c := (D.filter (fun i : Fin n ↦ (i : ℕ) < k)).card
      obtain ⟨h1, h2⟩ := hdiff_eq k
      obtain ⟨hc_le, hs1, hs2⟩ := hstep k
      simp only [hpar, ↓reduceIte] at hs1 hs2
      change prefixCount (evenSortPair U V).1.1 k = prefixCount I k +
        ((evenSortFirstIdx D.card I.card).filter (fun r : Fin D.card ↦ (r : ℕ) < c)).card at h1
      change prefixCount (evenSortPair U V).2.1 k = prefixCount I k +
        ((evenSortSecondIdx D.card I.card).filter (fun r : Fin D.card ↦ (r : ℕ) < c)).card at h2
      rw [hs1] at h1
      rw [hs2] at h2
      by_cases hceq : c = D.card
      · have hceq' : (D.filter (fun i : Fin n ↦ (i : ℕ) < k)).card = D.card := hceq
        simp only [hceq', ↓reduceIte] at h1 h2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
      · have hceq' : (D.filter (fun i : Fin n ↦ (i : ℕ) < k)).card ≠ D.card := hceq
        simp only [hceq', ↓reduceIte] at h1 h2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
    · set ck := (D.filter (fun i : Fin n ↦ (i : ℕ) < k)).card
      obtain ⟨h1k, h2k⟩ := hdiff_eq k
      obtain ⟨hck_le, hs1k, hs2k⟩ := hstep k
      simp only [hpar, ↓reduceIte] at hs1k hs2k
      change prefixCount (evenSortPair U V).1.1 k = prefixCount I k +
        ((evenSortFirstIdx D.card I.card).filter (fun r : Fin D.card ↦ (r : ℕ) < ck)).card at h1k
      change prefixCount (evenSortPair U V).2.1 k = prefixCount I k +
        ((evenSortSecondIdx D.card I.card).filter (fun r : Fin D.card ↦ (r : ℕ) < ck)).card at h2k
      rw [hs1k] at h1k
      rw [hs2k] at h2k
      have hck : ck = D.card := by
        by_contra hne
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))] at h1k h2k
        omega
      have hcl_ge : D.card ≤ (D.filter (fun i : Fin n ↦ (i : ℕ) < l)).card := by
        rw [← hck]
        exact prefixCount_monotone D hkl
      obtain ⟨hcl_le, hs1l, hs2l⟩ := hstep l
      have hcl : (D.filter (fun i : Fin n ↦ (i : ℕ) < l)).card = D.card := le_antisymm hcl_le hcl_ge
      obtain ⟨h1l, h2l⟩ := hdiff_eq l
      simp only [hpar, ↓reduceIte, hcl] at hs1l hs2l
      rw [hcl] at h1l h2l
      rw [hs1l] at h1l
      rw [hs2l] at h2l
      obtain ⟨m, hmD⟩ := even_card_symmDiff U V
      have h2m : D.card = 2 * m := by rw [hmD]; ring
      have hm1 : 1 ≤ m := by
        by_contra h0
        have hp_even := even_inter_of_symmDiff_empty U V (by omega)
        have hp_mod : I.card % 2 = 0 := Nat.even_iff.mp hp_even
        omega
      omega

end Papers.arxiv_2609_11512
