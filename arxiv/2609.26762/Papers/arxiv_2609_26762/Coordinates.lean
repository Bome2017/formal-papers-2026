module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manjul Bhargava, "The existence and
   uniqueness of magic-faced hypercubes, and applications to Khajuraho most-perfect magic
   squares, cubes, and hypercubes", arXiv:2609.26762 (v2), https://arxiv.org/abs/2609.26762.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26762.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Abel

/-!
# Coordinate Parameterization, Folded Hypercubes, and Walsh-Fourier Analysis

Formalization of Section 2 of Manjul Bhargava's paper *The existence and uniqueness of magic-faced
hypercubes, and applications to Khajuraho most-perfect magic squares, cubes, and hypercubes*
(`arXiv:2609.26762v2`), proved under standard Lean axioms.

## Main results

* `coordHypercube_isFaceMagicWith`, `exists_coordHypercube_of_isFaceMagicWith`,
  `coordHypercube_injective`, `existsUnique_coordHypercube_of_isFaceMagic`:
  coordinate parameterization of face-magic hypercubes over any ring in which `2` is a unit.
* `faceMagicLinearEquiv`, `finrank_faceMagicSubmodule`, `faceMagicBasis`:
  the explicit `(n + 2)`-dimensional linear equivalence and basis for `faceMagicSubmodule n F`
  when `2 ≤ n` and `(2 : F) ≠ 0`, together with the low-dimensional counterexamples
  `not_finrank_faceMagicSubmodule_zero` and `not_finrank_faceMagicSubmodule_one`.
* `coordHypercube_add_antipode_even`, `coordHypercube_isAssociative_iff_even`,
  `coordHypercube_sub_antipode_odd`: antipodal sums, differences, and the coordinate criterion
  `b 0 = 0` for associativity in even dimension.
* `isGraphFaceMagicWith_foldedHypercubeGraph_of_even`,
  `isGraphFaceMagicWith_hierarchicalFoldedHypercubeGraph_of_odd`,
  `coordHypercube_b_eq_zero_of_isGraphFaceMagicWith_hierarchicalFoldedHypercubeGraph`:
  4-cycle characterizations and automatic folded / hierarchical-folded face-magic structures.
-/

public section

namespace Papers.arxiv_2609_26762

open scoped BigOperators

/-! ### Auxiliary parity and unit-cancellation helpers -/

private theorem even_card_vertexSupport_flipBit {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    Even (vertexSupport (flipBit i x)).card ↔ ¬ Even (vertexSupport x).card := by
  cases hx : x i
  · rw [vertexSupport_flipBit_of_false hx, Finset.card_insert_of_notMem (by simp [hx]),
      Nat.even_add_one]
  · rw [vertexSupport_flipBit_of_true hx]
    have hi : i ∈ vertexSupport x := by simp [hx]
    have hpos : 1 ≤ (vertexSupport x).card := Finset.one_le_card.mpr ⟨i, hi⟩
    rw [Finset.card_erase_of_mem hi]
    constructor
    · rintro ⟨a, ha⟩ ⟨b, hb⟩; omega
    · intro h
      obtain ⟨b, hb⟩ := Nat.not_even_iff_odd.mp h
      exact ⟨b, by omega⟩

private theorem even_card_vertexSupport_antipode_even {n : ℕ} (hn : Even n) (x : Fin n → Bool) :
    Even (vertexSupport (antipode x)).card ↔ Even (vertexSupport x).card := by
  rw [card_vertexSupport_antipode]
  have hle : (vertexSupport x).card ≤ n := by
    simpa using Finset.card_le_univ (vertexSupport x)
  rcases hn with ⟨m, rfl⟩
  constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨m - k, by omega⟩

private theorem even_card_vertexSupport_antipode_odd {n : ℕ} (hn : Odd n) (x : Fin n → Bool) :
    Even (vertexSupport (antipode x)).card ↔ ¬ Even (vertexSupport x).card := by
  rw [card_vertexSupport_antipode]
  have hle : (vertexSupport x).card ≤ n := by
    simpa using Finset.card_le_univ (vertexSupport x)
  rcases hn with ⟨m, rfl⟩
  constructor
  · rintro ⟨k, hk⟩ ⟨l, hl⟩; omega
  · intro h
    obtain ⟨l, hl⟩ := Nat.not_even_iff_odd.mp h
    exact ⟨m - l, by omega⟩

private theorem four_mul_eq_add {R : Type*} [Semiring R] (x : R) :
    4 * x = x + x + x + x := by
  have h4 : (4 : R) = 2 + 2 := by
    rw [show (4 : R) = ((2 + 2 : ℕ) : R) by rfl, Nat.cast_add]
    rfl
  rw [h4, add_mul, two_mul]
  ac_rfl

private theorem unit_two_cancel {R : Type*} [Ring R] (h2 : IsUnit (2 : R))
    {x y : R} (h : 2 * x = 2 * y) : x = y :=
  h2.mul_left_cancel h

private theorem unit_four_cancel {R : Type*} [Ring R] (h2 : IsUnit (2 : R))
    {x y : R} (h : 4 * x = 4 * y) : x = y := by
  apply unit_two_cancel h2
  apply unit_two_cancel h2
  have h4 : (4 : R) = 2 * 2 := by
    rw [show (4 : R) = ((2 * 2 : ℕ) : R) by rfl, Nat.cast_mul]
    rfl
  simpa [h4, mul_assoc] using h

private theorem unit_two_pow_cancel {R : Type*} [Ring R] (h2 : IsUnit (2 : R)) (n : ℕ)
    {x y : R} (h : (2 : R) ^ n * x = (2 : R) ^ n * y) : x = y := by
  induction n with
  | zero => simpa using h
  | succ k ih =>
    apply ih
    apply unit_two_cancel h2
    simpa [pow_succ', mul_assoc] using h

/-! ### Linearity and coordinate parameterization of face-magic hypercubes -/

/-- `coordHypercube` is additive in `(a₀, b)`. -/
theorem coordHypercube_add {n : ℕ} {R : Type*} [AddCommMonoid R]
    (a₀ a₀' : R) (b b' : Fin (n + 1) → R) :
    coordHypercube (a₀ + a₀') (b + b') = coordHypercube a₀ b + coordHypercube a₀' b' := by
  funext x
  by_cases h : Even (vertexSupport x).card
  · simp only [Pi.add_apply, coordHypercube_apply_even _ _ h, Finset.sum_add_distrib]
    ac_rfl
  · simp only [Pi.add_apply, coordHypercube_apply_odd _ _ h, Finset.sum_add_distrib]
    ac_rfl

/-- `coordHypercube` is scalar-homogeneous in `(a₀, b)`. -/
theorem coordHypercube_smul {n : ℕ} {R : Type*} [Semiring R]
    (c a₀ : R) (b : Fin (n + 1) → R) :
    coordHypercube (c * a₀) (c • b) = c • coordHypercube a₀ b := by
  funext x
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases h : Even (vertexSupport x).card
  · simp [coordHypercube_apply_even _ _ h, mul_add, Finset.mul_sum]
  · simp [coordHypercube_apply_odd _ _ h, mul_add, Finset.mul_sum]

/-- Every coordinate hypercube `coordHypercube a₀ b` is face-magic with constant
`4 * a₀ + 2 * ∑ k, b k`. -/
theorem coordHypercube_isFaceMagicWith {n : ℕ} {R : Type*} [Semiring R]
    (a₀ : R) (b : Fin (n + 1) → R) :
    IsFaceMagicWith (coordHypercube a₀ b) (4 * a₀ + 2 * ∑ k : Fin (n + 1), b k) := by
  rw [isFaceMagicWith_iff_subset]
  intro S i j hij hi hj
  have h1 : (insert i S).card = S.card + 1 := Finset.card_insert_of_notMem hi
  have h2 : (insert j S).card = S.card + 1 := Finset.card_insert_of_notMem hj
  have hijS : i ∉ insert j S := by simp [hij, hi]
  have h3 : (insert i (insert j S)).card = S.card + 2 := by
    rw [Finset.card_insert_of_notMem hijS, h2]
  have hsum_succ : ∑ k : Fin (n + 1), b k = b 0 + ∑ k : Fin n, b k.succ :=
    Fin.sum_univ_succ b
  by_cases hS : Even S.card
  · have heS : Even (vertexSupport (vertexOfSubset S)).card := by simpa using hS
    have hoi : ¬ Even (vertexSupport (vertexOfSubset (insert i S))).card := by
      simp [h1, Nat.even_add_one, hS]
    have hoj : ¬ Even (vertexSupport (vertexOfSubset (insert j S))).card := by
      simp [h2, Nat.even_add_one, hS]
    have heij : Even (vertexSupport (vertexOfSubset (insert i (insert j S)))).card := by
      simpa [h3, Nat.even_add] using hS
    rw [coordHypercube_apply_even _ _ heS, coordHypercube_apply_odd _ _ hoi,
      coordHypercube_apply_odd _ _ hoj, coordHypercube_apply_even _ _ heij]
    simp only [vertexSupport_vertexOfSubset]
    have hi_compl := Finset.sum_add_sum_compl (insert i S) (fun k ↦ b k.succ)
    have hj_compl := Finset.sum_add_sum_compl (insert j S) (fun k ↦ b k.succ)
    rw [Finset.sum_insert hi] at hi_compl
    rw [Finset.sum_insert hj] at hj_compl
    rw [Finset.sum_insert hijS, Finset.sum_insert hj, hsum_succ]
    calc
      a₀ + ∑ k ∈ S, b k.succ + (a₀ + b 0 + ∑ k ∈ (insert i S)ᶜ, b k.succ) +
          (a₀ + b 0 + ∑ k ∈ (insert j S)ᶜ, b k.succ) +
          (a₀ + (b i.succ + (b j.succ + ∑ k ∈ S, b k.succ)))
        = 4 * a₀ + 2 * b 0 +
            (b i.succ + ∑ k ∈ S, b k.succ + ∑ k ∈ (insert i S)ᶜ, b k.succ) +
            (b j.succ + ∑ k ∈ S, b k.succ + ∑ k ∈ (insert j S)ᶜ, b k.succ) := by
          rw [four_mul_eq_add, two_mul]; ac_rfl
      _ = 4 * a₀ + 2 * b 0 + ∑ k : Fin n, b k.succ + ∑ k : Fin n, b k.succ := by
          rw [hi_compl, hj_compl]
      _ = 4 * a₀ + 2 * (b 0 + ∑ k : Fin n, b k.succ) := by
          rw [mul_add, two_mul (∑ k : Fin n, b k.succ)]; ac_rfl
  · have hoS : ¬ Even (vertexSupport (vertexOfSubset S)).card := by simpa using hS
    have hei : Even (vertexSupport (vertexOfSubset (insert i S))).card := by
      simp [h1, Nat.even_add_one, hS]
    have hej : Even (vertexSupport (vertexOfSubset (insert j S))).card := by
      simp [h2, Nat.even_add_one, hS]
    have hoij : ¬ Even (vertexSupport (vertexOfSubset (insert i (insert j S)))).card := by
      simpa [h3, Nat.even_add] using hS
    rw [coordHypercube_apply_odd _ _ hoS, coordHypercube_apply_even _ _ hei,
      coordHypercube_apply_even _ _ hej, coordHypercube_apply_odd _ _ hoij]
    simp only [vertexSupport_vertexOfSubset]
    have hS_compl := Finset.sum_add_sum_compl S (fun k ↦ b k.succ)
    have hij_compl := Finset.sum_add_sum_compl (insert i (insert j S)) (fun k ↦ b k.succ)
    rw [Finset.sum_insert hijS, Finset.sum_insert hj] at hij_compl
    rw [Finset.sum_insert hi, Finset.sum_insert hj, hsum_succ]
    calc
      a₀ + b 0 + ∑ k ∈ Sᶜ, b k.succ + (a₀ + (b i.succ + ∑ k ∈ S, b k.succ)) +
          (a₀ + (b j.succ + ∑ k ∈ S, b k.succ)) +
          (a₀ + b 0 + ∑ k ∈ (insert i (insert j S))ᶜ, b k.succ)
        = 4 * a₀ + 2 * b 0 + (∑ k ∈ S, b k.succ + ∑ k ∈ Sᶜ, b k.succ) +
            (b i.succ + (b j.succ + ∑ k ∈ S, b k.succ) +
              ∑ k ∈ (insert i (insert j S))ᶜ, b k.succ) := by
          rw [four_mul_eq_add, two_mul]; ac_rfl
      _ = 4 * a₀ + 2 * b 0 + ∑ k : Fin n, b k.succ + ∑ k : Fin n, b k.succ := by
          rw [hS_compl, hij_compl]
      _ = 4 * a₀ + 2 * (b 0 + ∑ k : Fin n, b k.succ) := by
          rw [mul_add, two_mul (∑ k : Fin n, b k.succ)]; ac_rfl

/-- Every coordinate hypercube `coordHypercube a₀ b` is face-magic. -/
theorem coordHypercube_isFaceMagic {n : ℕ} {R : Type*} [Semiring R]
    (a₀ : R) (b : Fin (n + 1) → R) :
    IsFaceMagic (coordHypercube a₀ b) :=
  (isFaceMagic_iff _).mpr ⟨4 * a₀ + 2 * ∑ k : Fin (n + 1), b k, coordHypercube_isFaceMagicWith a₀ b⟩

/-- Every face-magic hypercube over a ring in which `2` is a unit is represented by
`coordHypercube a₀ b` with matching magic constant `4 * a₀ + 2 * ∑ k, b k`. -/
theorem exists_coordHypercube_of_isFaceMagicWith {n : ℕ} {R : Type*} [Ring R]
    (h2 : IsUnit (2 : R)) {A : (Fin n → Bool) → R} {C : R} (hA : IsFaceMagicWith A C) :
    ∃ (a₀ : R) (b : Fin (n + 1) → R),
      A = coordHypercube a₀ b ∧ 4 * a₀ + 2 * ∑ k : Fin (n + 1), b k = C := by
  obtain ⟨u, hu⟩ := h2
  let inv2 : R := ↑u⁻¹
  have h2inv : 2 * inv2 = 1 := by
    change 2 * (↑u⁻¹ : R) = 1
    rw [← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  let a₀ : R := A (fun _ ↦ false)
  let s : R := inv2 * (C - 4 * a₀)
  let bSucc : Fin n → R := fun i ↦ s - (A (vertexOfSubset {i}) - a₀)
  let b : Fin (n + 1) → R := Fin.cases (s - ∑ i : Fin n, bSucc i) bSucc
  have hsum_b : ∑ k : Fin (n + 1), b k = s := by
    rw [Fin.sum_univ_succ]
    change (s - ∑ i : Fin n, bSucc i) + ∑ i : Fin n, bSucc i = s
    exact sub_add_cancel _ _
  have hC : 4 * a₀ + 2 * ∑ k : Fin (n + 1), b k = C := by
    rw [hsum_b]
    change 4 * a₀ + 2 * (inv2 * (C - 4 * a₀)) = C
    rw [← mul_assoc, h2inv, one_mul]
    abel
  refine ⟨a₀, b, ?_, hC⟩
  have hB : IsFaceMagicWith (coordHypercube a₀ b) C := by
    rw [← hC]; exact coordHypercube_isFaceMagicWith a₀ b
  suffices hsub : ∀ m : ℕ, ∀ S : Finset (Fin n), S.card = m →
      A (vertexOfSubset S) = coordHypercube a₀ b (vertexOfSubset S) by
    funext x
    rw [← vertexOfSubset_vertexSupport x]
    exact hsub (vertexSupport x).card (vertexSupport x) rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hcard
    by_cases h0 : m = 0
    · subst h0
      have hSe : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hSe
      rw [vertexOfSubset_empty, coordHypercube_const_false]
    · by_cases h1 : m = 1
      · subst h1
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
        have hodd : ¬ Even (vertexSupport (vertexOfSubset ({i} : Finset (Fin n)))).card := by simp
        rw [coordHypercube_apply_odd _ _ hodd]
        simp only [vertexSupport_vertexOfSubset]
        have hcompl : b i.succ + ∑ k ∈ ({i} : Finset (Fin n))ᶜ, b k.succ =
            ∑ k : Fin n, b k.succ := by
          simpa using Finset.sum_add_sum_compl ({i} : Finset (Fin n)) (fun k ↦ b k.succ)
        have hs : b 0 + ∑ k : Fin n, b k.succ = s := by
          simpa [Fin.sum_univ_succ] using hsum_b
        have hbi : b i.succ = s - (A (vertexOfSubset {i}) - a₀) := rfl
        rw [← hcompl, hbi] at hs
        apply sub_eq_zero.mp
        calc
          A (vertexOfSubset {i}) - (a₀ + b 0 + ∑ k ∈ ({i} : Finset (Fin n))ᶜ, b k.succ)
            = s - (b 0 + (s - (A (vertexOfSubset {i}) - a₀) +
                ∑ k ∈ ({i} : Finset (Fin n))ᶜ, b k.succ)) := by abel
          _ = 0 := by rw [hs, sub_self]
      · obtain ⟨i, hiS, j, hjS, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
        let T : Finset (Fin n) := (S.erase i).erase j
        have hiT : i ∉ T := by simp [T]
        have hjT : j ∉ T := by simp [T]
        have hS_eq : insert i (insert j T) = S := by
          ext k
          by_cases hki : k = i
          · subst hki; simp [hiS]
          · by_cases hkj : k = j
            · subst hkj; simp [hjS]
            · simp [T, hki, hkj]
        have hT_card : T.card + 2 = m := by
          have h2' : (insert i (insert j T)).card = T.card + 2 := by
            rw [Finset.card_insert_of_notMem (by simp [hij, hiT]),
              Finset.card_insert_of_notMem hjT]
          rw [hS_eq, hcard] at h2'; omega
        have hAT := ih T.card (by omega) T rfl
        have hAi := ih (insert i T).card (by rw [Finset.card_insert_of_notMem hiT]; omega)
          (insert i T) rfl
        have hAj := ih (insert j T).card (by rw [Finset.card_insert_of_notMem hjT]; omega)
          (insert j T) rfl
        have hA_face := (isFaceMagicWith_iff_subset A C).mp hA T i j hij hiT hjT
        have hB_face := (isFaceMagicWith_iff_subset (coordHypercube a₀ b) C).mp hB T i j hij
          hiT hjT
        rw [hS_eq, hAT, hAi, hAj] at hA_face
        rw [hS_eq] at hB_face
        exact add_left_cancel (hA_face.trans hB_face.symm)

/-- For `2 ≤ n` and `IsUnit (2 : R)`, the coordinate map `(a₀, b) ↦ coordHypercube a₀ b` is
injective. -/
theorem coordHypercube_injective {n : ℕ} (hn : 2 ≤ n) {R : Type*} [Ring R]
    (h2 : IsUnit (2 : R)) {a₀ a₀' : R} {b b' : Fin (n + 1) → R}
    (h : coordHypercube a₀ b = coordHypercube a₀' b') :
    a₀ = a₀' ∧ b = b' := by
  have ha0 : a₀ = a₀' := by
    have := congrFun h (fun _ ↦ false)
    simpa [coordHypercube_const_false] using this
  have hsum : ∑ k : Fin (n + 1), b k = ∑ k : Fin (n + 1), b' k := by
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have hne : i0 ≠ i1 := fun heq ↦ by simpa [i0, i1] using congrArg Fin.val heq
    have hf1 := (isFaceMagicWith_iff _ _).mp (coordHypercube_isFaceMagicWith a₀ b)
      (fun _ ↦ false) i0 i1 hne
    have hf2 := (isFaceMagicWith_iff _ _).mp (coordHypercube_isFaceMagicWith a₀' b')
      (fun _ ↦ false) i0 i1 hne
    rw [h] at hf1
    have hC : 4 * a₀ + 2 * ∑ k : Fin (n + 1), b k = 4 * a₀' + 2 * ∑ k : Fin (n + 1), b' k :=
      hf1.symm.trans hf2
    apply unit_two_cancel h2
    rw [ha0] at hC
    exact add_left_cancel hC
  have hbsucc : ∀ i : Fin n, b i.succ = b' i.succ := by
    intro i
    have hodd : ¬ Even (vertexSupport (vertexOfSubset ({i} : Finset (Fin n)))).card := by simp
    have hi := congrFun h (vertexOfSubset {i})
    rw [coordHypercube_apply_odd _ _ hodd, coordHypercube_apply_odd _ _ hodd] at hi
    simp only [vertexSupport_vertexOfSubset] at hi
    have hcompl1 : b i.succ + ∑ k ∈ ({i} : Finset (Fin n))ᶜ, b k.succ =
        ∑ k : Fin n, b k.succ := by
      simpa using Finset.sum_add_sum_compl ({i} : Finset (Fin n)) (fun k ↦ b k.succ)
    have hcompl2 : b' i.succ + ∑ k ∈ ({i} : Finset (Fin n))ᶜ, b' k.succ =
        ∑ k : Fin n, b' k.succ := by
      simpa using Finset.sum_add_sum_compl ({i} : Finset (Fin n)) (fun k ↦ b' k.succ)
    have hs1 : b 0 + ∑ k : Fin n, b k.succ = ∑ k : Fin (n + 1), b k := (Fin.sum_univ_succ b).symm
    have hs2 : b' 0 + ∑ k : Fin n, b' k.succ = ∑ k : Fin (n + 1), b' k :=
      (Fin.sum_univ_succ b').symm
    have heq :
        b i.succ + (a₀ + b 0 + ∑ k ∈ ({i} : Finset (Fin n))ᶜ, b k.succ) =
          b' i.succ + (a₀' + b' 0 + ∑ k ∈ ({i} : Finset (Fin n))ᶜ, b' k.succ) := by
      calc
        b i.succ + (a₀ + b 0 + ∑ k ∈ ({i} : Finset (Fin n))ᶜ, b k.succ)
          = a₀ + (b 0 + (b i.succ + ∑ k ∈ ({i} : Finset (Fin n))ᶜ, b k.succ)) := by abel
        _ = a₀ + ∑ k : Fin (n + 1), b k := by rw [hcompl1, hs1]
        _ = a₀' + ∑ k : Fin (n + 1), b' k := by rw [ha0, hsum]
        _ = a₀' + (b' 0 + (b' i.succ + ∑ k ∈ ({i} : Finset (Fin n))ᶜ, b' k.succ)) := by
            rw [← hs2, ← hcompl2]
        _ = b' i.succ + (a₀' + b' 0 + ∑ k ∈ ({i} : Finset (Fin n))ᶜ, b' k.succ) := by abel
    rw [hi] at heq
    exact add_right_cancel heq
  have hb0 : b 0 = b' 0 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
    have htail : ∑ i : Fin n, b i.succ = ∑ i : Fin n, b' i.succ :=
      Finset.sum_congr rfl fun i _ ↦ hbsucc i
    rw [htail] at hsum
    exact add_right_cancel hsum
  refine ⟨ha0, ?_⟩
  funext k
  exact Fin.cases hb0 hbsucc k

/-- Every face-magic hypercube of dimension `n ≥ 2` over a ring in which `2` is a unit
admits unique coordinates `(a₀, b)`. -/
theorem existsUnique_coordHypercube_of_isFaceMagic {n : ℕ} (hn : 2 ≤ n) {R : Type*} [Ring R]
    (h2 : IsUnit (2 : R)) {A : (Fin n → Bool) → R} (hA : IsFaceMagic A) :
    ∃! p : R × (Fin (n + 1) → R), A = coordHypercube p.1 p.2 := by
  rcases (isFaceMagic_iff A).mp hA with ⟨C, hAC⟩
  obtain ⟨a₀, b, hEq, _⟩ := exists_coordHypercube_of_isFaceMagicWith h2 hAC
  refine ⟨(a₀, b), hEq, ?_⟩
  rintro ⟨a₀', b'⟩ hEq'
  have ⟨ha, hb⟩ := coordHypercube_injective hn h2 (hEq'.symm.trans hEq)
  exact Prod.ext ha hb

/-- The linear equivalence `(Fin (n + 2) → F) ≃ₗ[F] faceMagicSubmodule n F` given by
`v ↦ coordHypercube (v 0) (fun k ↦ v k.succ)` for `2 ≤ n` and `(2 : F) ≠ 0`. -/
noncomputable def faceMagicLinearEquiv {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) :
    (Fin (n + 2) → F) ≃ₗ[F] faceMagicSubmodule n F :=
  LinearEquiv.ofBijective
    { toFun := fun v ↦
        ⟨coordHypercube (v 0) (fun k ↦ v k.succ),
          (mem_faceMagicSubmodule).mpr (coordHypercube_isFaceMagic _ _)⟩
      map_add' := fun v w ↦ by
        apply Subtype.ext
        exact coordHypercube_add (v 0) (w 0) (fun k ↦ v k.succ) (fun k ↦ w k.succ)
      map_smul' := fun c v ↦ by
        apply Subtype.ext
        exact coordHypercube_smul c (v 0) (fun k ↦ v k.succ) }
    ⟨by
      intro v w hvw
      have heq : coordHypercube (v 0) (fun k ↦ v k.succ) =
          coordHypercube (w 0) (fun k ↦ w k.succ) := congrArg Subtype.val hvw
      obtain ⟨h0, htail⟩ := coordHypercube_injective hn (isUnit_iff_ne_zero.mpr h2) heq
      funext k
      exact Fin.cases h0 (fun j ↦ congrFun htail j) k,
     by
      rintro ⟨A, hAmem⟩
      rcases (isFaceMagic_iff A).mp ((mem_faceMagicSubmodule).mp hAmem) with ⟨C, hAC⟩
      obtain ⟨a₀, b, hEq, _⟩ :=
        exists_coordHypercube_of_isFaceMagicWith (isUnit_iff_ne_zero.mpr h2) hAC
      refine ⟨Fin.cases a₀ b, Subtype.ext ?_⟩
      simpa using hEq.symm⟩

@[simp]
theorem faceMagicLinearEquiv_apply {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (v : Fin (n + 2) → F) :
    (faceMagicLinearEquiv hn h2 v : (Fin n → Bool) → F) =
      coordHypercube (v 0) (fun k ↦ v k.succ) := by
  rfl

/-- For `2 ≤ n` and any field `F` of characteristic not `2`, the subspace of face-magic
`n`-dimensional hypercubes has dimension `n + 2`. -/
theorem finrank_faceMagicSubmodule {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) :
    Module.finrank F (faceMagicSubmodule n F) = n + 2 := by
  rw [← (faceMagicLinearEquiv hn h2).finrank_eq, Module.finrank_fin_fun]

/-- The explicit coordinate basis of `faceMagicSubmodule n F` corresponding to the standard
basis vectors of `Fin (n + 2) → F`. -/
noncomputable def faceMagicBasis {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) :
    Module.Basis (Fin (n + 2)) F (faceMagicSubmodule n F) :=
  (Pi.basisFun F (Fin (n + 2))).map (faceMagicLinearEquiv hn h2)

@[simp]
theorem faceMagicBasis_apply {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (i : Fin (n + 2)) :
    (faceMagicBasis hn h2 i : (Fin n → Bool) → F) =
      coordHypercube ((Pi.single i (1 : F) : Fin (n + 2) → F) 0)
        (fun k ↦ (Pi.single i (1 : F) : Fin (n + 2) → F) k.succ) := by
  simp [faceMagicBasis]

/-- Low-dimensional boundary counterexample for `n = 0`: `faceMagicSubmodule 0 F` has dimension
`1` (not `0 + 2`), and `coordHypercube` is not injective at `n = 0`. -/
theorem not_finrank_faceMagicSubmodule_zero {F : Type*} [Field F] :
    Module.finrank F (faceMagicSubmodule 0 F) = 1 ∧
      coordHypercube (0 : F) ![1] = coordHypercube 0 ![0] := by
  constructor
  · have htop : faceMagicSubmodule 0 F = ⊤ := by
      ext A
      simp only [mem_faceMagicSubmodule, Submodule.mem_top, iff_true, isFaceMagic_iff,
        isFaceMagicWith_iff]
      exact ⟨0, fun _ i _ _ ↦ Fin.elim0 i⟩
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, pow_zero]
  · funext x
    have hsupp : vertexSupport x = ∅ := Finset.eq_empty_of_isEmpty _
    have hx : Even (vertexSupport x).card := by simp [hsupp]
    rw [coordHypercube_apply_even _ _ hx, coordHypercube_apply_even _ _ hx, hsupp]
    simp

/-- Low-dimensional boundary counterexample for `n = 1`: `faceMagicSubmodule 1 F` has dimension
`2` (not `1 + 2`), and `coordHypercube` is not injective at `n = 1`. -/
theorem not_finrank_faceMagicSubmodule_one {F : Type*} [Field F] :
    Module.finrank F (faceMagicSubmodule 1 F) = 2 ∧
      coordHypercube (0 : F) ![0, 1] = coordHypercube 0 ![0, 0] := by
  constructor
  · have htop : faceMagicSubmodule 1 F = ⊤ := by
      ext A
      simp only [mem_faceMagicSubmodule, Submodule.mem_top, iff_true, isFaceMagic_iff,
        isFaceMagicWith_iff]
      exact ⟨0, fun _ i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, pow_one]
  · funext x
    by_cases h : x 0 = true
    · have hsupp : vertexSupport x = {0} := by ext i; fin_cases i; simp [h]
      have hodd : ¬ Even (vertexSupport x).card := by simp [hsupp]
      have hcompl : (vertexSupport x)ᶜ = ∅ := by ext i; fin_cases i; simp [hsupp]
      rw [coordHypercube_apply_odd _ _ hodd, coordHypercube_apply_odd _ _ hodd, hcompl]
      simp
    · have hsupp : vertexSupport x = ∅ := by ext i; fin_cases i; simp [h]
      have hev : Even (vertexSupport x).card := by simp [hsupp]
      rw [coordHypercube_apply_even _ _ hev, coordHypercube_apply_even _ _ hev, hsupp]
      simp

/-! ### Antipodal sums, differences, and associativity in coordinates -/

/-- Antipodal sum formula for `coordHypercube` in even dimension. -/
theorem coordHypercube_add_antipode_even {n : ℕ} (hn : Even n) {R : Type*} [Semiring R]
    (a₀ : R) (b : Fin (n + 1) → R) (x : Fin n → Bool) :
    coordHypercube a₀ b x + coordHypercube a₀ b (antipode x) =
      if Even (vertexSupport x).card then
        2 * a₀ + ∑ i : Fin n, b i.succ
      else
        2 * a₀ + 2 * b 0 + ∑ i : Fin n, b i.succ := by
  have hcompl := Finset.sum_add_sum_compl (vertexSupport x) (fun i ↦ b i.succ)
  by_cases h : Even (vertexSupport x).card
  · have ha : Even (vertexSupport (antipode x)).card :=
      (even_card_vertexSupport_antipode_even hn x).mpr h
    simp only [h, ite_true]
    rw [coordHypercube_apply_even _ _ h, coordHypercube_apply_even _ _ ha, vertexSupport_antipode]
    calc
      a₀ + ∑ i ∈ vertexSupport x, b i.succ + (a₀ + ∑ i ∈ (vertexSupport x)ᶜ, b i.succ)
        = 2 * a₀ + (∑ i ∈ vertexSupport x, b i.succ + ∑ i ∈ (vertexSupport x)ᶜ, b i.succ) := by
          rw [two_mul]; ac_rfl
      _ = 2 * a₀ + ∑ i : Fin n, b i.succ := by rw [hcompl]
  · have ha : ¬ Even (vertexSupport (antipode x)).card := by
      rw [even_card_vertexSupport_antipode_even hn x]; exact h
    simp only [h, ite_false]
    rw [coordHypercube_apply_odd _ _ h, coordHypercube_apply_odd _ _ ha,
      vertexSupport_antipode, compl_compl]
    calc
      a₀ + b 0 + ∑ i ∈ (vertexSupport x)ᶜ, b i.succ +
          (a₀ + b 0 + ∑ i ∈ vertexSupport x, b i.succ)
        = 2 * a₀ + 2 * b 0 +
            (∑ i ∈ vertexSupport x, b i.succ + ∑ i ∈ (vertexSupport x)ᶜ, b i.succ) := by
          rw [two_mul, two_mul]; ac_rfl
      _ = 2 * a₀ + 2 * b 0 + ∑ i : Fin n, b i.succ := by rw [hcompl]

/-- In even dimension `n ≥ 1` with `IsUnit (2 : R)`, a coordinate hypercube is associative if and
only if `b 0 = 0`. -/
theorem coordHypercube_isAssociative_iff_even {n : ℕ} (hn : Even n) (hn1 : 1 ≤ n)
    {R : Type*} [Ring R] (h2 : IsUnit (2 : R))
    (a₀ : R) (b : Fin (n + 1) → R) :
    IsAssociative (coordHypercube a₀ b) ↔ b 0 = 0 := by
  rw [isAssociative_iff]
  constructor
  · rintro ⟨D, hD⟩
    rw [isAssociativeWith_iff] at hD
    have h0 := hD (fun _ ↦ false)
    rw [coordHypercube_add_antipode_even hn] at h0
    have hev0 : Even (vertexSupport (fun _ : Fin n ↦ false)).card := by simp
    simp only [hev0, ite_true] at h0
    let x1 : Fin n → Bool := flipBit ⟨0, hn1⟩ (fun _ ↦ false)
    have h1 := hD x1
    rw [coordHypercube_add_antipode_even hn] at h1
    have hodd1 : ¬ Even (vertexSupport x1).card := by
      rw [even_card_vertexSupport_flipBit]; simp
    simp only [hodd1, ite_false] at h1
    have hEq : 2 * a₀ + 2 * b 0 + ∑ i : Fin n, b i.succ = 2 * a₀ + ∑ i : Fin n, b i.succ :=
      h1.trans h0.symm
    apply unit_two_cancel h2
    rw [mul_zero]
    calc
      2 * b 0 = (2 * a₀ + 2 * b 0 + ∑ i : Fin n, b i.succ) -
          (2 * a₀ + ∑ i : Fin n, b i.succ) := by abel
      _ = 0 := by rw [hEq, sub_self]
  · intro hb0
    refine ⟨2 * a₀ + ∑ i : Fin n, b i.succ, (isAssociativeWith_iff _ _).mpr fun x ↦ ?_⟩
    rw [coordHypercube_add_antipode_even hn, hb0]
    split_ifs <;> simp

/-- Antipodal difference formula for `coordHypercube` in odd dimension. -/
theorem coordHypercube_sub_antipode_odd {n : ℕ} (hn : Odd n) {R : Type*} [Ring R]
    (a₀ : R) (b : Fin (n + 1) → R) (x : Fin n → Bool) :
    coordHypercube a₀ b (antipode x) - coordHypercube a₀ b x =
      if Even (vertexSupport x).card then b 0 else -b 0 := by
  by_cases h : Even (vertexSupport x).card
  · have ha : ¬ Even (vertexSupport (antipode x)).card := by
      rw [even_card_vertexSupport_antipode_odd hn x]; exact not_not.mpr h
    simp only [h, ite_true]
    rw [coordHypercube_apply_even _ _ h, coordHypercube_apply_odd _ _ ha,
      vertexSupport_antipode, compl_compl]
    abel
  · have ha : Even (vertexSupport (antipode x)).card :=
      (even_card_vertexSupport_antipode_odd hn x).mpr h
    simp only [h, ite_false]
    rw [coordHypercube_apply_odd _ _ h, coordHypercube_apply_even _ _ ha, vertexSupport_antipode]
    abel

/-! ### 4-cycles in folded and hierarchical folded hypercube graphs -/

private theorem flipBit_four_cycle_eq {n : ℕ} {i₀ i₁ i₂ i₃ : Fin n} {v₀ : Fin n → Bool}
    (h01 : i₀ ≠ i₁) (h12 : i₁ ≠ i₂) (h30 : i₃ ≠ i₀)
    (hcyc : flipBit i₃ (flipBit i₂ (flipBit i₁ (flipBit i₀ v₀))) = v₀) :
    i₂ = i₀ ∧ i₃ = i₁ := by
  have hi2 : i₂ = i₀ := by
    by_contra hne
    have hval := congrFun hcyc i₀
    rw [flipBit_apply_ne h30.symm, flipBit_apply_ne (Ne.symm hne), flipBit_apply_ne h01,
      flipBit_apply_same] at hval
    cases hx : v₀ i₀ <;> simp [hx] at hval
  subst hi2
  have hi3 : i₃ = i₁ := by
    by_contra hne
    have hval := congrFun hcyc i₁
    rw [flipBit_apply_ne (Ne.symm hne), flipBit_apply_ne h12, flipBit_apply_same,
      flipBit_apply_ne h01.symm] at hval
    cases hx : v₀ i₁ <;> simp [hx] at hval
  exact ⟨rfl, hi3⟩

private theorem flipBit_eq_of_flipBit_flipBit_eq {n : ℕ} {i j : Fin n} {v : Fin n → Bool}
    (h : flipBit j (flipBit i v) = v) : j = i := by
  by_contra hne
  have hval := congrFun h i
  rw [flipBit_apply_ne (Ne.symm hne), flipBit_apply_same] at hval
  cases hx : v i <;> simp [hx] at hval

private def invStep {n : ℕ} (τ : (Fin n → Bool) → (Fin n → Bool)) (s : Option (Fin n))
    (x : Fin n → Bool) : Fin n → Bool :=
  match s with
  | some i => flipBit i x
  | none => τ x

private theorem invStep_invStep {n : ℕ} {τ : (Fin n → Bool) → (Fin n → Bool)}
    (hτ_inv : ∀ x, τ (τ x) = x) (s : Option (Fin n)) (x : Fin n → Bool) :
    invStep τ s (invStep τ s x) = x := by
  cases s with
  | none => exact hτ_inv x
  | some i => exact flipBit_flipBit i x

private theorem involution_fourCycle_classification {n : ℕ}
    {G : SimpleGraph (Fin n → Bool)} {τ : (Fin n → Bool) → (Fin n → Bool)}
    (hτ_inv : ∀ x, τ (τ x) = x)
    (hτ_comm : ∀ i x, τ (flipBit i x) = flipBit i (τ x))
    (hτ_even : ∀ x, Even (vertexSupport (τ x)).card ↔ Even (vertexSupport x).card)
    (hstep : ∀ x y, G.Adj x y → ∃ s : Option (Fin n), y = invStep τ s x)
    {v₀ v₁ v₂ v₃ : Fin n → Bool} (hcyc : IsFourCycle G v₀ v₁ v₂ v₃) :
    (∃ i j : Fin n, i ≠ j ∧
      v₁ = flipBit i v₀ ∧ v₂ = flipBit j (flipBit i v₀) ∧ v₃ = flipBit j v₀) ∨
    (∃ i : Fin n,
      (v₁ = τ v₀ ∧ v₂ = τ (flipBit i v₀) ∧ v₃ = flipBit i v₀) ∨
      (v₁ = flipBit i v₀ ∧ v₂ = τ (flipBit i v₀) ∧ v₃ = τ v₀)) := by
  rw [isFourCycle_iff] at hcyc
  rcases hcyc with ⟨_, h02, _, _, h13, _, ha01, ha12, ha23, ha30⟩
  obtain ⟨s₀, hv1⟩ := hstep _ _ ha01
  obtain ⟨s₁, hv2⟩ := hstep _ _ ha12
  obtain ⟨s₂, hv3⟩ := hstep _ _ ha23
  obtain ⟨s₃, hv0⟩ := hstep _ _ ha30
  have hne01 : s₀ ≠ s₁ := fun h ↦ h02 (by rw [hv2, hv1, ← h, invStep_invStep hτ_inv])
  have hne12 : s₁ ≠ s₂ := fun h ↦ h13 (by rw [hv3, hv2, ← h, invStep_invStep hτ_inv])
  have hne23 : s₂ ≠ s₃ := fun h ↦ h02.symm (by rw [hv0, hv3, ← h, invStep_invStep hτ_inv])
  have hne30 : s₃ ≠ s₀ := fun h ↦ h13 (by rw [hv1, hv0, h, invStep_invStep hτ_inv])
  have hloop : invStep τ s₃ (invStep τ s₂ (invStep τ s₁ (invStep τ s₀ v₀))) = v₀ := by
    rw [← hv1, ← hv2, ← hv3, ← hv0]
  have hodd_absurd :
      (Even (vertexSupport v₀).card ↔ ¬ Even (vertexSupport v₀).card) → False := fun h ↦ by tauto
  cases s₀ with
  | none =>
    cases s₁ with
    | none => exact absurd rfl hne01
    | some i =>
      cases s₂ with
      | none =>
        cases s₃ with
        | none => exact absurd rfl hne23
        | some j =>
          have hloop' : flipBit j (flipBit i v₀) = v₀ := by
            simpa [invStep, hτ_comm, hτ_inv] using hloop
          have hji : j = i := flipBit_eq_of_flipBit_flipBit_eq hloop'
          subst j
          refine Or.inr ⟨i, Or.inl ⟨hv1, ?_, ?_⟩⟩
          · rw [hv2, hv1]; exact (hτ_comm i v₀).symm
          · rw [hv3, hv2, hv1]; simp [invStep, hτ_comm, hτ_inv]
      | some j =>
        cases s₃ with
        | none => exact absurd rfl hne30
        | some k =>
          exact absurd (by
            conv_lhs => rw [← hloop]
            simp [invStep, even_card_vertexSupport_flipBit, hτ_even]) hodd_absurd
  | some i =>
    cases s₁ with
    | none =>
      cases s₂ with
      | none => exact absurd rfl hne12
      | some j =>
        cases s₃ with
        | none =>
          have hloop' : flipBit j (flipBit i v₀) = v₀ := by
            simpa [invStep, hτ_comm, hτ_inv] using hloop
          have hji : j = i := flipBit_eq_of_flipBit_flipBit_eq hloop'
          subst j
          refine Or.inr ⟨i, Or.inr ⟨hv1, ?_, ?_⟩⟩
          · rw [hv2, hv1]; rfl
          · rw [hv3, hv2, hv1]; simp [invStep, hτ_comm, flipBit_flipBit]
        | some k =>
          exact absurd (by
            conv_lhs => rw [← hloop]
            simp [invStep, even_card_vertexSupport_flipBit, hτ_even]) hodd_absurd
    | some j =>
      cases s₂ with
      | none =>
        cases s₃ with
        | none => exact absurd rfl hne23
        | some k =>
          exact absurd (by
            conv_lhs => rw [← hloop]
            simp [invStep, even_card_vertexSupport_flipBit, hτ_even]) hodd_absurd
      | some k =>
        cases s₃ with
        | none =>
          exact absurd (by
            conv_lhs => rw [← hloop]
            simp [invStep, even_card_vertexSupport_flipBit, hτ_even]) hodd_absurd
        | some l =>
          have hij : i ≠ j := fun h ↦ hne01 (congrArg some h)
          have hjk : j ≠ k := fun h ↦ hne12 (congrArg some h)
          have hli : l ≠ i := fun h ↦ hne30 (congrArg some h)
          obtain ⟨hki, hlj⟩ := flipBit_four_cycle_eq hij hjk hli hloop
          subst k; subst l
          refine Or.inl ⟨i, j, hij, hv1, ?_, ?_⟩
          · rw [hv2, hv1]; rfl
          · rw [hv3, hv2, hv1]
            simp [invStep, flipBit_comm i j]

/-- Classification of 4-cycles in `foldedHypercubeGraph n` for even `n`: every 4-cycle is either
a standard hypercube 4-cycle or an antipodal folded 4-cycle. -/
theorem foldedHypercubeGraph_fourCycle_even {n : ℕ} (hn : Even n)
    {v₀ v₁ v₂ v₃ : Fin n → Bool}
    (hcyc : IsFourCycle (foldedHypercubeGraph n) v₀ v₁ v₂ v₃) :
    (∃ i j : Fin n, i ≠ j ∧
      v₁ = flipBit i v₀ ∧ v₂ = flipBit j (flipBit i v₀) ∧ v₃ = flipBit j v₀) ∨
    (∃ i : Fin n,
      (v₁ = antipode v₀ ∧ v₂ = antipode (flipBit i v₀) ∧ v₃ = flipBit i v₀) ∨
      (v₁ = flipBit i v₀ ∧ v₂ = antipode (flipBit i v₀) ∧ v₃ = antipode v₀)) :=
  involution_fourCycle_classification antipode_antipode antipode_flipBit
    (even_card_vertexSupport_antipode_even hn)
    (fun _ _ h ↦ by
      rw [foldedHypercubeGraph_adj, hypercubeGraph_adj_iff_flipBit] at h
      rcases h with ⟨i, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨some i, rfl⟩
      · exact ⟨none, rfl⟩)
    hcyc

/-- In even dimension, every coordinate hypercube is a face-magic folded hypercube. -/
theorem coordHypercube_isGraphFaceMagicWith_foldedHypercubeGraph {n : ℕ} (hn : Even n)
    {R : Type*} [Semiring R] (a₀ : R) (b : Fin (n + 1) → R) :
    IsGraphFaceMagicWith (foldedHypercubeGraph n) (coordHypercube a₀ b)
      (4 * a₀ + 2 * ∑ k : Fin (n + 1), b k) := by
  rw [isGraphFaceMagicWith_iff]
  intro v₀ v₁ v₂ v₃ hcyc
  have hfold_sum : ∀ (x : Fin n → Bool) (i : Fin n),
      coordHypercube a₀ b x + coordHypercube a₀ b (antipode x) +
        (coordHypercube a₀ b (flipBit i x) + coordHypercube a₀ b (antipode (flipBit i x))) =
        4 * a₀ + 2 * ∑ k : Fin (n + 1), b k := by
    intro x i
    rw [coordHypercube_add_antipode_even hn, coordHypercube_add_antipode_even hn,
      Fin.sum_univ_succ]
    by_cases h : Even (vertexSupport x).card
    · simp only [even_card_vertexSupport_flipBit, h, not_true_eq_false, ite_true, ite_false]
      rw [four_mul_eq_add, mul_add, two_mul a₀, two_mul (∑ k : Fin n, b k.succ)]
      ac_rfl
    · simp only [even_card_vertexSupport_flipBit, h, not_false_eq_true, ite_false, ite_true]
      rw [four_mul_eq_add, mul_add, two_mul a₀, two_mul (∑ k : Fin n, b k.succ)]
      ac_rfl
  rcases foldedHypercubeGraph_fourCycle_even hn hcyc with
    ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
  · have hf := (isFaceMagicWith_iff _ _).mp (coordHypercube_isFaceMagicWith a₀ b) v₀ i j hij
    rw [flipBit_comm j i]
    calc
      coordHypercube a₀ b v₀ + coordHypercube a₀ b (flipBit i v₀) +
          coordHypercube a₀ b (flipBit i (flipBit j v₀)) + coordHypercube a₀ b (flipBit j v₀)
        = coordHypercube a₀ b v₀ + coordHypercube a₀ b (flipBit i v₀) +
            coordHypercube a₀ b (flipBit j v₀) +
            coordHypercube a₀ b (flipBit i (flipBit j v₀)) := by ac_rfl
      _ = 4 * a₀ + 2 * ∑ k : Fin (n + 1), b k := hf
  · calc
      coordHypercube a₀ b v₀ + coordHypercube a₀ b (antipode v₀) +
          coordHypercube a₀ b (antipode (flipBit i v₀)) + coordHypercube a₀ b (flipBit i v₀)
        = coordHypercube a₀ b v₀ + coordHypercube a₀ b (antipode v₀) +
            (coordHypercube a₀ b (flipBit i v₀) +
              coordHypercube a₀ b (antipode (flipBit i v₀))) := by ac_rfl
      _ = 4 * a₀ + 2 * ∑ k : Fin (n + 1), b k := hfold_sum v₀ i
  · calc
      coordHypercube a₀ b v₀ + coordHypercube a₀ b (flipBit i v₀) +
          coordHypercube a₀ b (antipode (flipBit i v₀)) + coordHypercube a₀ b (antipode v₀)
        = coordHypercube a₀ b v₀ + coordHypercube a₀ b (antipode v₀) +
            (coordHypercube a₀ b (flipBit i v₀) +
              coordHypercube a₀ b (antipode (flipBit i v₀))) := by ac_rfl
      _ = 4 * a₀ + 2 * ∑ k : Fin (n + 1), b k := hfold_sum v₀ i

/-- Every face-magic hypercube of even dimension over a ring in which `2` is a unit is
automatically a face-magic folded hypercube with the same magic constant. -/
theorem isGraphFaceMagicWith_foldedHypercubeGraph_of_even {n : ℕ} (hn : Even n)
    {R : Type*} [Ring R] (h2 : IsUnit (2 : R))
    {A : (Fin n → Bool) → R} {C : R} (hA : IsFaceMagicWith A C) :
    IsGraphFaceMagicWith (foldedHypercubeGraph n) A C := by
  obtain ⟨a₀, b, rfl, rfl⟩ := exists_coordHypercube_of_isFaceMagicWith h2 hA
  exact coordHypercube_isGraphFaceMagicWith_foldedHypercubeGraph hn a₀ b

private def sliceAntipode {n : ℕ} (j : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  flipBit j (antipode x)

private theorem sliceAntipode_sliceAntipode {n : ℕ} (j : Fin n) (x : Fin n → Bool) :
    sliceAntipode j (sliceAntipode j x) = x := by
  simp [sliceAntipode, antipode_flipBit, flipBit_flipBit]

private theorem sliceAntipode_flipBit {n : ℕ} (j i : Fin n) (x : Fin n → Bool) :
    sliceAntipode j (flipBit i x) = flipBit i (sliceAntipode j x) := by
  simp [sliceAntipode, antipode_flipBit, flipBit_comm j i]

private theorem even_card_vertexSupport_sliceAntipode_odd {n : ℕ} (hn : Odd n) (j : Fin n)
    (x : Fin n → Bool) :
    Even (vertexSupport (sliceAntipode j x)).card ↔ Even (vertexSupport x).card := by
  rw [sliceAntipode, even_card_vertexSupport_flipBit,
    even_card_vertexSupport_antipode_odd hn x, not_not]

/-- Classification of 4-cycles in `hierarchicalFoldedHypercubeGraph n j` for odd `n`. -/
theorem hierarchicalFoldedHypercubeGraph_fourCycle_odd {n : ℕ} (hn : Odd n) (j : Fin n)
    {v₀ v₁ v₂ v₃ : Fin n → Bool}
    (hcyc : IsFourCycle (hierarchicalFoldedHypercubeGraph n j) v₀ v₁ v₂ v₃) :
    (∃ i k : Fin n, i ≠ k ∧
      v₁ = flipBit i v₀ ∧ v₂ = flipBit k (flipBit i v₀) ∧ v₃ = flipBit k v₀) ∨
    (∃ i : Fin n,
      (v₁ = flipBit j (antipode v₀) ∧
        v₂ = flipBit j (antipode (flipBit i v₀)) ∧ v₃ = flipBit i v₀) ∨
      (v₁ = flipBit i v₀ ∧
        v₂ = flipBit j (antipode (flipBit i v₀)) ∧ v₃ = flipBit j (antipode v₀))) :=
  involution_fourCycle_classification (sliceAntipode_sliceAntipode j) (sliceAntipode_flipBit j)
    (even_card_vertexSupport_sliceAntipode_odd hn j)
    (fun x y h ↦ by
      rw [hierarchicalFoldedHypercubeGraph_adj, hypercubeGraph_adj_iff_flipBit] at h
      rcases h with ⟨i, rfl⟩ | ⟨_, hj, hrest⟩
      · exact ⟨some i, rfl⟩
      · refine ⟨none, ?_⟩
        funext k
        by_cases hkj : k = j
        · subst hkj; simp [invStep, sliceAntipode, hj]
        · simp [invStep, sliceAntipode, hkj, hrest k hkj])
    hcyc

private theorem coordHypercube_add_sliceAntipode_odd {n : ℕ} (hn : Odd n)
    {R : Type*} [Semiring R] (a₀ : R) (b : Fin (n + 1) → R)
    (j : Fin n) (x : Fin n → Bool) :
    coordHypercube a₀ b x + coordHypercube a₀ b (sliceAntipode j x) =
      if Even (vertexSupport x).card then
        if x j = true then
          2 * a₀ + b j.succ + ∑ k : Fin n, b k.succ
        else
          2 * a₀ + ∑ k ∈ Finset.univ.erase j, b k.succ
      else
        if x j = true then
          2 * a₀ + 2 * b 0 + ∑ k ∈ Finset.univ.erase j, b k.succ
        else
          2 * a₀ + 2 * b 0 + b j.succ + ∑ k : Fin n, b k.succ := by
  have hcompl := Finset.sum_add_sum_compl (vertexSupport x) (fun k ↦ b k.succ)
  have hsupp_t : x j = true →
      vertexSupport (sliceAntipode j x) = insert j (vertexSupport x)ᶜ := fun hxj ↦ by
    rw [sliceAntipode, vertexSupport_flipBit_of_false (by simp [hxj]), vertexSupport_antipode]
  have hsupp_f : x j = false →
      vertexSupport (sliceAntipode j x) = (vertexSupport x)ᶜ.erase j := fun hxj ↦ by
    rw [sliceAntipode, vertexSupport_flipBit_of_true (by simp [hxj]), vertexSupport_antipode]
  by_cases hev : Even (vertexSupport x).card
  · have hsa := (even_card_vertexSupport_sliceAntipode_odd hn j x).mpr hev
    simp only [hev, ite_true]
    rw [coordHypercube_apply_even _ _ hev, coordHypercube_apply_even _ _ hsa]
    cases hxj : x j
    · simp only [Bool.false_eq_true, ite_false]
      rw [hsupp_f hxj]
      have hdisj : Disjoint (vertexSupport x) ((vertexSupport x)ᶜ.erase j) :=
        Finset.disjoint_left.mpr fun k hk1 hk2 ↦
          (Finset.mem_compl.mp (Finset.mem_of_mem_erase hk2)) hk1
      have hunion : vertexSupport x ∪ (vertexSupport x)ᶜ.erase j = Finset.univ.erase j := by
        ext k; by_cases hkj : k = j
        · subst hkj; simp [hxj]
        · simp [hkj]
      have hsum_eq : ∑ k ∈ vertexSupport x, b k.succ +
          ∑ k ∈ (vertexSupport x)ᶜ.erase j, b k.succ =
          ∑ k ∈ Finset.univ.erase j, b k.succ := by rw [← Finset.sum_union hdisj, hunion]
      calc
        a₀ + ∑ k ∈ vertexSupport x, b k.succ +
            (a₀ + ∑ k ∈ (vertexSupport x)ᶜ.erase j, b k.succ)
          = 2 * a₀ + (∑ k ∈ vertexSupport x, b k.succ +
              ∑ k ∈ (vertexSupport x)ᶜ.erase j, b k.succ) := by
            rw [two_mul]; ac_rfl
        _ = 2 * a₀ + ∑ k ∈ Finset.univ.erase j, b k.succ := by rw [hsum_eq]
    · simp only [ite_true]
      rw [hsupp_t hxj, Finset.sum_insert (by simp [hxj])]
      calc
        a₀ + ∑ k ∈ vertexSupport x, b k.succ +
            (a₀ + (b j.succ + ∑ k ∈ (vertexSupport x)ᶜ, b k.succ))
          = 2 * a₀ + b j.succ +
              (∑ k ∈ vertexSupport x, b k.succ + ∑ k ∈ (vertexSupport x)ᶜ, b k.succ) := by
            rw [two_mul]; ac_rfl
        _ = 2 * a₀ + b j.succ + ∑ k : Fin n, b k.succ := by rw [hcompl]
  · have hsa : ¬ Even (vertexSupport (sliceAntipode j x)).card := by
      rw [even_card_vertexSupport_sliceAntipode_odd hn j x]; exact hev
    simp only [hev, ite_false]
    rw [coordHypercube_apply_odd _ _ hev, coordHypercube_apply_odd _ _ hsa]
    cases hxj : x j
    · simp only [Bool.false_eq_true, ite_false]
      rw [hsupp_f hxj]
      have hce : ((vertexSupport x)ᶜ.erase j)ᶜ = insert j (vertexSupport x) := by
        ext k; by_cases hkj : k = j <;> simp [hkj]
      rw [hce, Finset.sum_insert (by simp [hxj])]
      calc
        a₀ + b 0 + ∑ k ∈ (vertexSupport x)ᶜ, b k.succ +
            (a₀ + b 0 + (b j.succ + ∑ k ∈ vertexSupport x, b k.succ))
          = 2 * a₀ + 2 * b 0 + b j.succ +
              (∑ k ∈ vertexSupport x, b k.succ + ∑ k ∈ (vertexSupport x)ᶜ, b k.succ) := by
            rw [two_mul, two_mul]; ac_rfl
        _ = 2 * a₀ + 2 * b 0 + b j.succ + ∑ k : Fin n, b k.succ := by rw [hcompl]
    · simp only [ite_true]
      rw [hsupp_t hxj]
      have hce : (insert j (vertexSupport x)ᶜ)ᶜ = (vertexSupport x).erase j := by
        ext k; by_cases hkj : k = j <;> simp [hkj]
      rw [hce]
      have hdisj : Disjoint (vertexSupport x)ᶜ ((vertexSupport x).erase j) :=
        Finset.disjoint_left.mpr fun k hk1 hk2 ↦
          (Finset.mem_compl.mp hk1) (Finset.mem_of_mem_erase hk2)
      have hunion : (vertexSupport x)ᶜ ∪ (vertexSupport x).erase j = Finset.univ.erase j := by
        ext k; by_cases hkj : k = j
        · subst hkj; simp [hxj]
        · simp [hkj]
      have hsum_eq : ∑ k ∈ (vertexSupport x)ᶜ, b k.succ +
          ∑ k ∈ (vertexSupport x).erase j, b k.succ =
          ∑ k ∈ Finset.univ.erase j, b k.succ := by rw [← Finset.sum_union hdisj, hunion]
      calc
        a₀ + b 0 + ∑ k ∈ (vertexSupport x)ᶜ, b k.succ +
            (a₀ + b 0 + ∑ k ∈ (vertexSupport x).erase j, b k.succ)
          = 2 * a₀ + 2 * b 0 + (∑ k ∈ (vertexSupport x)ᶜ, b k.succ +
              ∑ k ∈ (vertexSupport x).erase j, b k.succ) := by
            rw [two_mul, two_mul]; ac_rfl
        _ = 2 * a₀ + 2 * b 0 + ∑ k ∈ Finset.univ.erase j, b k.succ := by rw [hsum_eq]

/-- In odd dimension, a coordinate hypercube `coordHypercube a₀ b` with `b j.succ = 0` is
automatically a face-magic hierarchical folded hypercube in direction `j`. -/
theorem isGraphFaceMagicWith_hierarchicalFoldedHypercubeGraph_of_odd {n : ℕ} (hn : Odd n)
    {R : Type*} [Semiring R] (a₀ : R) (b : Fin (n + 1) → R) (j : Fin n)
    (hbj : b j.succ = 0) :
    IsGraphFaceMagicWith (hierarchicalFoldedHypercubeGraph n j) (coordHypercube a₀ b)
      (4 * a₀ + 2 * ∑ k : Fin (n + 1), b k) := by
  rw [isGraphFaceMagicWith_iff]
  intro v₀ v₁ v₂ v₃ hcyc
  have herase_univ : ∑ k ∈ Finset.univ.erase j, b k.succ = ∑ k : Fin n, b k.succ := by
    simpa [hbj] using Finset.add_sum_erase Finset.univ (fun k ↦ b k.succ) (Finset.mem_univ j)
  have hslice_sum : ∀ (x : Fin n → Bool) (i : Fin n),
      coordHypercube a₀ b x + coordHypercube a₀ b (sliceAntipode j x) +
        (coordHypercube a₀ b (flipBit i x) +
          coordHypercube a₀ b (sliceAntipode j (flipBit i x))) =
        4 * a₀ + 2 * ∑ k : Fin (n + 1), b k := by
    intro x i
    rw [coordHypercube_add_sliceAntipode_odd hn a₀ b j x,
      coordHypercube_add_sliceAntipode_odd hn a₀ b j (flipBit i x),
      Fin.sum_univ_succ, hbj, herase_univ]
    by_cases h : Even (vertexSupport x).card
    · simp only [even_card_vertexSupport_flipBit, h, not_true_eq_false, ite_true, ite_false]
      cases x j <;> cases flipBit i x j <;>
        simp [four_mul_eq_add, mul_add, two_mul] <;> ac_rfl
    · simp only [even_card_vertexSupport_flipBit, h, not_false_eq_true, ite_false, ite_true]
      cases x j <;> cases flipBit i x j <;>
        simp [four_mul_eq_add, mul_add, two_mul] <;> ac_rfl
  rcases hierarchicalFoldedHypercubeGraph_fourCycle_odd hn j hcyc with
    ⟨i, k, hik, rfl, rfl, rfl⟩ | ⟨i, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
  · have hf := (isFaceMagicWith_iff _ _).mp (coordHypercube_isFaceMagicWith a₀ b) v₀ i k hik
    rw [flipBit_comm k i]
    calc
      coordHypercube a₀ b v₀ + coordHypercube a₀ b (flipBit i v₀) +
          coordHypercube a₀ b (flipBit i (flipBit k v₀)) + coordHypercube a₀ b (flipBit k v₀)
        = coordHypercube a₀ b v₀ + coordHypercube a₀ b (flipBit i v₀) +
            coordHypercube a₀ b (flipBit k v₀) +
            coordHypercube a₀ b (flipBit i (flipBit k v₀)) := by ac_rfl
      _ = 4 * a₀ + 2 * ∑ m : Fin (n + 1), b m := hf
  · calc
      coordHypercube a₀ b v₀ + coordHypercube a₀ b (flipBit j (antipode v₀)) +
          coordHypercube a₀ b (flipBit j (antipode (flipBit i v₀))) +
          coordHypercube a₀ b (flipBit i v₀)
        = coordHypercube a₀ b v₀ + coordHypercube a₀ b (sliceAntipode j v₀) +
            (coordHypercube a₀ b (flipBit i v₀) +
              coordHypercube a₀ b (sliceAntipode j (flipBit i v₀))) := by
          simp only [sliceAntipode]; ac_rfl
      _ = 4 * a₀ + 2 * ∑ m : Fin (n + 1), b m := hslice_sum v₀ i
  · calc
      coordHypercube a₀ b v₀ + coordHypercube a₀ b (flipBit i v₀) +
          coordHypercube a₀ b (flipBit j (antipode (flipBit i v₀))) +
          coordHypercube a₀ b (flipBit j (antipode v₀))
        = coordHypercube a₀ b v₀ + coordHypercube a₀ b (sliceAntipode j v₀) +
            (coordHypercube a₀ b (flipBit i v₀) +
              coordHypercube a₀ b (sliceAntipode j (flipBit i v₀))) := by
          simp only [sliceAntipode]; ac_rfl
      _ = 4 * a₀ + 2 * ∑ m : Fin (n + 1), b m := hslice_sum v₀ i

/-- Converse in odd dimension `n ≥ 3`: if `coordHypercube a₀ b` is a face-magic hierarchical folded
hypercube in direction `j` with constant `4 * a₀ + 2 * ∑ k, b k` and `IsUnit (2 : R)`, then
`b j.succ = 0`. -/
theorem coordHypercube_b_eq_zero_of_isGraphFaceMagicWith_hierarchicalFoldedHypercubeGraph
    {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) {R : Type*} [Ring R] (h2 : IsUnit (2 : R))
    (a₀ : R) (b : Fin (n + 1) → R) (j : Fin n)
    (hG : IsGraphFaceMagicWith (hierarchicalFoldedHypercubeGraph n j) (coordHypercube a₀ b)
      (4 * a₀ + 2 * ∑ k : Fin (n + 1), b k)) :
    b j.succ = 0 := by
  let v₀ : Fin n → Bool := fun _ ↦ false
  let v₁ : Fin n → Bool := flipBit j v₀
  let v₂ : Fin n → Bool := sliceAntipode j v₁
  let v₃ : Fin n → Bool := sliceAntipode j v₀
  have hv2_eq : v₂ = antipode v₀ := by
    simp [v₂, v₁, sliceAntipode, antipode_flipBit, flipBit_flipBit]
  have hc0 : (vertexSupport v₀).card = 0 := by simp [v₀]
  have hc1 : (vertexSupport v₁).card = 1 := by
    have hsup : vertexSupport v₁ = insert j (vertexSupport v₀) :=
      vertexSupport_flipBit_of_false rfl
    rw [hsup, Finset.card_insert_of_notMem (by simp [v₀]), hc0]
  have hc2 : (vertexSupport v₂).card = n := by
    rw [hv2_eq, card_vertexSupport_antipode, hc0, Nat.sub_zero]
  have hc3 : (vertexSupport v₃).card = n - 1 := by
    have hsup : vertexSupport v₃ = (vertexSupport (antipode v₀)).erase j :=
      vertexSupport_flipBit_of_true (by simp [v₀])
    rw [hsup, Finset.card_erase_of_mem (by simp [v₀]), card_vertexSupport_antipode, hc0,
      Nat.sub_zero]
  have hne : ∀ {x y : Fin n → Bool},
      (vertexSupport x).card ≠ (vertexSupport y).card → x ≠ y := fun h hxy ↦ h (by rw [hxy])
  have h01 : v₀ ≠ v₁ := hne (by omega)
  have h02 : v₀ ≠ v₂ := hne (by omega)
  have h03 : v₀ ≠ v₃ := hne (by omega)
  have h12 : v₁ ≠ v₂ := hne (by omega)
  have h13 : v₁ ≠ v₃ := hne (by omega)
  have h23 : v₂ ≠ v₃ := hne (by omega)
  have ha01 : (hierarchicalFoldedHypercubeGraph n j).Adj v₀ v₁ :=
    hierarchicalFoldedHypercubeGraph_adj.mpr (Or.inl (hypercubeGraph_adj_iff_flipBit.mpr ⟨j, rfl⟩))
  have ha12 : (hierarchicalFoldedHypercubeGraph n j).Adj v₁ v₂ :=
    hierarchicalFoldedHypercubeGraph_adj.mpr (Or.inr ⟨h12, by simp [v₂, sliceAntipode],
      fun k hk ↦ by simp [v₂, sliceAntipode, hk]⟩)
  have ha23 : (hierarchicalFoldedHypercubeGraph n j).Adj v₂ v₃ :=
    hierarchicalFoldedHypercubeGraph_adj.mpr
      (Or.inl (hypercubeGraph_adj_iff_flipBit.mpr ⟨j, by rw [hv2_eq]; rfl⟩))
  have ha30 : (hierarchicalFoldedHypercubeGraph n j).Adj v₃ v₀ :=
    hierarchicalFoldedHypercubeGraph_adj.mpr (Or.inr ⟨h03.symm, by simp [v₃, sliceAntipode],
      fun k hk ↦ by simp [v₃, sliceAntipode, hk]⟩)
  have hcyc : IsFourCycle (hierarchicalFoldedHypercubeGraph n j) v₀ v₁ v₂ v₃ :=
    (isFourCycle_iff _ _ _ _ _).mpr ⟨h01, h02, h03, h12, h13, h23, ha01, ha12, ha23, ha30⟩
  have hsum := (isGraphFaceMagicWith_iff _ _ _).mp hG v₀ v₁ v₂ v₃ hcyc
  have hpair0 := coordHypercube_add_sliceAntipode_odd hn a₀ b j v₀
  have hpair1 := coordHypercube_add_sliceAntipode_odd hn a₀ b j v₁
  have hev0 : Even (vertexSupport v₀).card := by simp [hc0]
  have hodd1 : ¬ Even (vertexSupport v₁).card := by simp [hc1]
  have hv0j : v₀ j = false := rfl
  have hv1j : v₁ j = true := by simp [v₁, v₀]
  simp only [hev0, hv0j, Bool.false_eq_true, ite_true, ite_false] at hpair0
  simp only [hodd1, hv1j, ite_false, ite_true] at hpair1
  have htot :
      coordHypercube a₀ b v₀ + coordHypercube a₀ b v₁ +
        coordHypercube a₀ b v₂ + coordHypercube a₀ b v₃ =
      (coordHypercube a₀ b v₀ + coordHypercube a₀ b v₃) +
        (coordHypercube a₀ b v₁ + coordHypercube a₀ b v₂) := by abel
  rw [htot, hpair0, hpair1, Fin.sum_univ_succ] at hsum
  have herase := Finset.add_sum_erase Finset.univ (fun k ↦ b k.succ) (Finset.mem_univ j)
  have h4a : (4 : R) * a₀ = 2 * a₀ + 2 * a₀ := by
    rw [show (4 : R) = ((2 + 2 : ℕ) : R) by rfl, Nat.cast_add, add_mul]
    rfl
  rw [← herase, h4a, mul_add, mul_add, two_mul (∑ k ∈ Finset.univ.erase j, b k.succ)] at hsum
  apply unit_two_cancel h2
  rw [mul_zero]
  calc
    2 * b j.succ =
        (2 * a₀ + 2 * a₀ + (2 * b 0 + (2 * b j.succ +
          (∑ k ∈ Finset.univ.erase j, b k.succ + ∑ k ∈ Finset.univ.erase j, b k.succ)))) -
        ((2 * a₀ + ∑ k ∈ Finset.univ.erase j, b k.succ) +
          (2 * a₀ + 2 * b 0 + ∑ k ∈ Finset.univ.erase j, b k.succ)) := by abel
    _ = 0 := by rw [← hsum, sub_self]

end Papers.arxiv_2609_26762
