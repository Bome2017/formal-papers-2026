module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mario DeFranco, "On the leading and penultimate leading coefficients for NRS(2) applied to a cubic
polynomial", arXiv:2603.10728 (2026-03-11), https://arxiv.org/abs/2603.10728. Original paper
copyright (c) 2026 Mario DeFranco, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/
public import Papers.arxiv_2603_10728.Homogenization
public import Papers.arxiv_2603_10728.LeadingCoefficients

/-!
# Degree Bounds, Parity Purity, Non-Vanishing, and Bivariate Positivity

Completes the polynomial degree bounds, parity purity, non-vanishing at `X = 2`, bivariate
`ℤ[u₁, u₂]` coefficient nonnegativity, and general `n + 1` refutation of `LiteralLeadStepEq` for
Mario DeFranco, *On the leading and penultimate leading coefficients for NRS(2) applied to a cubic
polynomial* (`arXiv:2603.10728`), inside `Papers.«arxiv-2603.10728».ChebyshevShift`.

## Main declarations

- **Multiset upper bounds & parity purity**:
  - `Papers.«arxiv-2603.10728».ChebyshevShift.forall_le_leadMultiset`,
    `Papers.«arxiv-2603.10728».ChebyshevShift.forall_le_penMultiset`.
  - `Papers.«arxiv-2603.10728».ChebyshevShift.even_of_mem_leadMultiset`,
    `Papers.«arxiv-2603.10728».ChebyshevShift.odd_of_mem_penMultiset`.
- **Degree bounds & homogeneity**:
  - `Papers.«arxiv-2603.10728».ChebyshevShift.natDegree_proj_te_zero_le`,
    `Papers.«arxiv-2603.10728».ChebyshevShift.natDegree_proj_te_one_le`.
  - `Papers.«arxiv-2603.10728».ChebyshevShift.isHomogeneous_homogBivar_proj_te_zero_zero`,
    `Papers.«arxiv-2603.10728».ChebyshevShift.isHomogeneous_homogBivar_proj_te_one_zero`,
    `Papers.«arxiv-2603.10728».ChebyshevShift.isHomogeneous_homogBivar_proj_te_neg_one_zero`,
    `Papers.«arxiv-2603.10728».ChebyshevShift.isHomogeneous_homogBivar_proj_te_zero_one`,
    `Papers.«arxiv-2603.10728».ChebyshevShift.isHomogeneous_homogBivar_proj_te_one_one`,
    `Papers.«arxiv-2603.10728».ChebyshevShift.isHomogeneous_homogBivar_proj_te_neg_one_one`.
- **Bivariate `ℤ[u₁, u₂]` coefficient nonnegativity & non-vanishing**:
  - `Papers.«arxiv-2603.10728».ChebyshevShift.coeff_homogBivar_proj_te_zero_nonneg`,
    `Papers.«arxiv-2603.10728».ChebyshevShift.coeff_homogBivar_proj_te_one_nonneg`.
  - `Papers.«arxiv-2603.10728».ChebyshevShift.proj_te_zero_ne_zero`,
    `Papers.«arxiv-2603.10728».ChebyshevShift.proj_te_zero_neg_one_one_ne_zero`,
    `Papers.«arxiv-2603.10728».ChebyshevShift.proj_te_one_ne_zero_of_pos`.
  - `Papers.«arxiv-2603.10728».ChebyshevShift.homogBivar_proj_te_zero_ne_zero`,
    `Papers.«arxiv-2603.10728».ChebyshevShift.homogBivar_proj_te_neg_one_one_ne_zero`,
    `Papers.«arxiv-2603.10728».ChebyshevShift.homogBivar_proj_te_one_ne_zero_of_pos`.
- **General `n + 1` refutation of `\eqref{0 rec}` self-reference (`LiteralLeadStepEq`)**:
  - `Papers.«arxiv-2603.10728».ChebyshevShift.not_literalLeadStepEq_te_succ`.
-/

namespace Papers.arxiv_2603_10728

open Polynomial
open scoped Polynomial

public section

namespace ChebyshevShift

/-! ### 1. Upper bounds and parity purity on `leadMultiset` and `penMultiset` -/

section MultisetBoundsAndParity

private theorem forall_le_minkowskiAdd {d₁ d₂ : ℤ} {M₁ M₂ : Multiset ℤ}
    (h₁ : ∀ x ∈ M₁, x ≤ d₁) (h₂ : ∀ y ∈ M₂, y ≤ d₂) :
    ∀ z ∈ minkowskiAdd M₁ M₂, z ≤ d₁ + d₂ := by
  intro z hz
  rcases mem_minkowskiAdd.mp hz with ⟨a, ha, b, hb, rfl⟩
  exact add_le_add (h₁ a ha) (h₂ b hb)

private theorem forall_le_multisetShift {d k : ℤ} {M : Multiset ℤ}
    (h : ∀ x ∈ M, x ≤ d) : ∀ y ∈ multisetShift k M, y ≤ d + k := by
  intro y hy
  rw [multisetShift_eq_map, Multiset.mem_map] at hy
  rcases hy with ⟨x, hx, rfl⟩
  exact add_le_add (h x hx) le_rfl

/-- Upper bound `x ≤ 2 * 3^n` for every element `x ∈ leadMultiset n`. -/
theorem forall_le_leadMultiset (n : ℕ) : ∀ x ∈ leadMultiset n, x ≤ 2 * (3 ^ n : ℤ) := by
  induction n with
  | zero =>
    intro x hx
    rw [leadMultiset_zero, Multiset.mem_singleton] at hx
    subst hx
    norm_num
  | succ n ih =>
    intro x hx
    rw [leadMultiset_succ] at hx
    have hle := forall_le_liftConeMul ih (forall_le_minkowskiAdd ih ih) x hx
    rw [pow_succ]
    omega

/-- Upper bound `x ≤ 2 * 3^n - 1` for every element `x ∈ penMultiset n`. -/
theorem forall_le_penMultiset (n : ℕ) : ∀ x ∈ penMultiset n, x ≤ 2 * (3 ^ n : ℤ) - 1 := by
  induction n with
  | zero =>
    intro x hx
    rw [penMultiset_zero] at hx
    exact (Multiset.notMem_zero x hx).elim
  | succ n ih =>
    intro x hx
    rw [penMultiset_succ, two_nsmul] at hx
    have hlead := forall_le_leadMultiset n
    have h1 : ∀ z ∈ liftConeMul (leadMultiset n)
          (minkowskiAdd (leadMultiset n) (multisetShift (-1) (leadMultiset n))),
        z ≤ 2 * (3 ^ (n + 1) : ℤ) - 1 := fun z hz ↦ by
      have hle := forall_le_liftConeMul hlead
        (forall_le_minkowskiAdd hlead (forall_le_multisetShift hlead)) z hz
      rw [pow_succ]; omega
    have h2 : ∀ z ∈ liftConeMul (leadMultiset n)
          (minkowskiAdd (leadMultiset n) (penMultiset n)),
        z ≤ 2 * (3 ^ (n + 1) : ℤ) - 1 := fun z hz ↦ by
      have hle := forall_le_liftConeMul hlead (forall_le_minkowskiAdd hlead ih) z hz
      rw [pow_succ]; omega
    have h3 : ∀ z ∈ liftConeMul (penMultiset n)
          (minkowskiAdd (leadMultiset n) (leadMultiset n)),
        z ≤ 2 * (3 ^ (n + 1) : ℤ) - 1 := fun z hz ↦ by
      have hle := forall_le_liftConeMul ih (forall_le_minkowskiAdd hlead hlead) z hz
      rw [pow_succ]; omega
    rcases Multiset.mem_add.mp hx with hx12 | hx3
    · rcases Multiset.mem_add.mp hx12 with hx1 | hx2
      · exact h1 x hx1
      · rcases Multiset.mem_add.mp hx2 with hx2a | hx2b
        · exact h2 x hx2a
        · exact h2 x hx2b
    · exact h3 x hx3

private theorem mem_multiset_sum_map_iff {α β : Type*} (P : Multiset α) (f : α → Multiset β)
    (x : β) : x ∈ (P.map f).sum ↔ ∃ a ∈ P, x ∈ f a := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons a P ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.mem_add, Multiset.mem_cons, ih]
    constructor
    · rintro (hx | ⟨b, hb, hx⟩)
      · exact ⟨a, Or.inl rfl, hx⟩
      · exact ⟨b, Or.inr hb, hx⟩
    · rintro ⟨b, rfl | hb, hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨b, hb, hx⟩

private theorem even_of_mem_stepTwoInterval_symm {i : ℕ} (hi : Even (i : ℤ))
    {a : ℤ} (ha : a ∈ stepTwoInterval (-i) i) : Even a := by
  obtain ⟨_, _, hex, _⟩ := mem_stepTwoInterval.mp ha
  rw [Int.even_iff] at hi hex ⊢
  omega

private theorem odd_of_mem_stepTwoInterval_symm {i : ℕ} (hi : Odd (i : ℤ))
    {a : ℤ} (ha : a ∈ stepTwoInterval (-i) i) : Odd a := by
  obtain ⟨_, _, hex, _⟩ := mem_stepTwoInterval.mp ha
  rw [Int.odd_iff] at hi ⊢
  rw [Int.even_iff] at hex
  omega

private theorem even_of_mem_liftConeMul {M N : Multiset ℤ}
    (hM : ∀ x ∈ M, Even x) (hN : ∀ y ∈ N, Even y) :
    ∀ z ∈ liftConeMul M N, Even z := by
  intro z hz
  rw [liftConeMul_def, mem_multiset_sum_map_iff] at hz
  rcases hz with ⟨i, hi, hzJ⟩
  rcases mem_minkowskiAdd.mp hzJ with ⟨a, ha, b, hb, rfl⟩
  have haE := even_of_mem_stepTwoInterval_symm (hM (i : ℤ) (mem_posWitnessMultiset_imp_mem hi)) ha
  exact haE.add (hN b hb)

private theorem odd_of_mem_liftConeMul_even_odd {M N : Multiset ℤ}
    (hM : ∀ x ∈ M, Even x) (hN : ∀ y ∈ N, Odd y) :
    ∀ z ∈ liftConeMul M N, Odd z := by
  intro z hz
  rw [liftConeMul_def, mem_multiset_sum_map_iff] at hz
  rcases hz with ⟨i, hi, hzJ⟩
  rcases mem_minkowskiAdd.mp hzJ with ⟨a, ha, b, hb, rfl⟩
  have haE := even_of_mem_stepTwoInterval_symm (hM (i : ℤ) (mem_posWitnessMultiset_imp_mem hi)) ha
  exact haE.add_odd (hN b hb)

private theorem odd_of_mem_liftConeMul_odd_even {M N : Multiset ℤ}
    (hM : ∀ x ∈ M, Odd x) (hN : ∀ y ∈ N, Even y) :
    ∀ z ∈ liftConeMul M N, Odd z := by
  intro z hz
  rw [liftConeMul_def, mem_multiset_sum_map_iff] at hz
  rcases hz with ⟨i, hi, hzJ⟩
  rcases mem_minkowskiAdd.mp hzJ with ⟨a, ha, b, hb, rfl⟩
  have haO := odd_of_mem_stepTwoInterval_symm (hM (i : ℤ) (mem_posWitnessMultiset_imp_mem hi)) ha
  exact haO.add_even (hN b hb)

/-- Parity purity of `leadMultiset n`: every element of `leadMultiset n` is even. -/
theorem even_of_mem_leadMultiset (n : ℕ) : ∀ x ∈ leadMultiset n, Even x := by
  induction n with
  | zero =>
    intro x hx
    rw [leadMultiset_zero, Multiset.mem_singleton] at hx
    subst hx
    exact even_two
  | succ n ih =>
    intro x hx
    rw [leadMultiset_succ] at hx
    refine even_of_mem_liftConeMul ih ?_ x hx
    intro z hz
    rcases mem_minkowskiAdd.mp hz with ⟨a, ha, b, hb, rfl⟩
    exact (ih a ha).add (ih b hb)

/-- Parity purity of `penMultiset n`: every element of `penMultiset n` is odd. -/
theorem odd_of_mem_penMultiset (n : ℕ) : ∀ x ∈ penMultiset n, Odd x := by
  induction n with
  | zero =>
    intro x hx
    rw [penMultiset_zero] at hx
    exact (Multiset.notMem_zero x hx).elim
  | succ n ih =>
    intro x hx
    rw [penMultiset_succ, two_nsmul] at hx
    have hlead := even_of_mem_leadMultiset n
    have h1 : ∀ z ∈ liftConeMul (leadMultiset n)
          (minkowskiAdd (leadMultiset n) (multisetShift (-1) (leadMultiset n))), Odd z := by
      refine odd_of_mem_liftConeMul_even_odd hlead fun z hz ↦ ?_
      rcases mem_minkowskiAdd.mp hz with ⟨a, ha, b, hb, rfl⟩
      rw [multisetShift_eq_map, Multiset.mem_map] at hb
      rcases hb with ⟨c, hc, rfl⟩
      have haE := hlead a ha
      have hcE := hlead c hc
      rw [Int.even_iff] at haE hcE
      rw [Int.odd_iff]
      omega
    have h2 : ∀ z ∈ liftConeMul (leadMultiset n)
          (minkowskiAdd (leadMultiset n) (penMultiset n)), Odd z := by
      refine odd_of_mem_liftConeMul_even_odd hlead fun z hz ↦ ?_
      rcases mem_minkowskiAdd.mp hz with ⟨a, ha, b, hb, rfl⟩
      exact (hlead a ha).add_odd (ih b hb)
    have h3 : ∀ z ∈ liftConeMul (penMultiset n)
          (minkowskiAdd (leadMultiset n) (leadMultiset n)), Odd z := by
      refine odd_of_mem_liftConeMul_odd_even ih fun z hz ↦ ?_
      rcases mem_minkowskiAdd.mp hz with ⟨a, ha, b, hb, rfl⟩
      exact (hlead a ha).add (hlead b hb)
    rcases Multiset.mem_add.mp hx with hx12 | hx3
    · rcases Multiset.mem_add.mp hx12 with hx1 | hx2
      · exact h1 x hx1
      · rcases Multiset.mem_add.mp hx2 with hx2a | hx2b
        · exact h2 x hx2a
        · exact h2 x hx2b
    · exact h3 x hx3

end MultisetBoundsAndParity

/-! ### 2. Degree bounds and bivariate homogeneity -/

section DegreeBoundsAndHomogeneity

private theorem two_pow_succ_ge_two (n : ℕ) : (2 : ℤ) ≤ 2 ^ (n + 1) := by
  have : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  rw [pow_succ]; omega

/-- Degree bound `(proj ℤ (te n i 0)).natDegree ≤ 2 * 3 ^ n` for `i ∈ {-1, 0, 1}`. -/
theorem natDegree_proj_te_zero_le (n : ℕ) {i : ℤ} (hi : i ∈ ({-1, 0, 1} : Set ℤ)) :
    (proj ℤ (te n i 0)).natDegree ≤ 2 * 3 ^ n := by
  have hshift : (proj ℤ (shift ℤ (-1) (te n 0 0))).natDegree ≤ 2 * 3 ^ n := by
    rw [te_zero_zero_eq_tiMultiset, shift_tiMultiset]
    have hcone : ParityCone (2 ^ (n + 1) - 1) (multisetShift (-1) (leadMultiset n)) := by
      simpa [sub_eq_add_neg] using (leadMultiset_mem_parityCone n).multisetShift (-1)
    refine natDegree_proj_tiMultiset_le
      (by have := two_pow_succ_ge_two n; omega)
      hcone fun x hx ↦ ?_
    have hle := forall_le_multisetShift (forall_le_leadMultiset n) x hx
    push_cast
    omega
  rcases hi with rfl | rfl | rfl
  · rwa [te_neg_one_zero_eq, te_one_zero_eq_shift]
  · rw [te_zero_zero_eq_tiMultiset]
    refine natDegree_proj_tiMultiset_le (by positivity) (leadMultiset_mem_parityCone n)
      fun x hx ↦ ?_
    push_cast
    exact forall_le_leadMultiset n x hx
  · rwa [te_one_zero_eq_shift]

/-- Degree bound `(proj ℤ (te n i 1)).natDegree ≤ 2 * 3 ^ n - 1` for `i ∈ {-1, 0, 1}`. -/
theorem natDegree_proj_te_one_le (n : ℕ) {i : ℤ} (hi : i ∈ ({-1, 0, 1} : Set ℤ)) :
    (proj ℤ (te n i 1)).natDegree ≤ 2 * 3 ^ n - 1 := by
  have hpow : 1 ≤ 2 * 3 ^ n := by have : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by norm_num); omega
  have hcast : ((2 * 3 ^ n - 1 : ℕ) : ℤ) = 2 * (3 ^ n : ℤ) - 1 := by
    rw [Nat.cast_sub hpow]; push_cast; ring
  have hge1 : (0 : ℤ) ≤ 2 ^ (n + 1) - 1 := by have := two_pow_succ_ge_two n; omega
  have hge2 : (0 : ℤ) ≤ 2 ^ (n + 1) - 2 := by have := two_pow_succ_ge_two n; omega
  have h1 : (proj ℤ (shift ℤ (-1) (te n 0 1))).natDegree ≤ 2 * 3 ^ n - 1 := by
    rw [te_zero_one_eq_tiMultiset, shift_tiMultiset]
    refine natDegree_proj_tiMultiset_le hge2 (penMultiset_shift_neg_one_mem_parityCone n)
      fun x hx ↦ ?_
    have hle := forall_le_multisetShift (forall_le_penMultiset n) x hx
    rw [hcast]; omega
  rcases hi with rfl | rfl | rfl
  · rw [te_neg_one_one_eq, map_add]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le h1 ?_)
    rw [te_zero_zero_eq_tiMultiset, shift_tiMultiset]
    refine natDegree_proj_tiMultiset_le hge2 (leadMultiset_shift_neg_two_mem_parityCone n)
      fun x hx ↦ ?_
    have hle := forall_le_multisetShift (forall_le_leadMultiset n) x hx
    rw [hcast]; omega
  · rw [te_zero_one_eq_tiMultiset]
    refine natDegree_proj_tiMultiset_le hge1 (penMultiset_mem_parityCone n) fun x hx ↦ ?_
    rw [hcast]
    exact forall_le_penMultiset n x hx
  · rwa [te_one_one_eq_shift]

private theorem isHomogeneous_homogBivar_proj_tiMultiset {c : ℤ} {d : ℕ} {M : Multiset ℤ}
    (hc : 0 ≤ c) (hM : ParityCone c M) (hMd : ∀ x ∈ M, x ≤ (d : ℤ))
    (hpar : ∀ x ∈ M, (d : ℤ) % 2 = x % 2) :
    (homogBivar d (proj ℤ (tiMultiset M))).IsHomogeneous d := by
  rw [proj_tiMultiset_eq_posWitnessMultiset hc hM]
  suffices h : ∀ P : Multiset ℕ, (∀ i ∈ P, i ≤ d ∧ d % 2 = i % 2) →
      (homogBivar d ((P.map fun i : ℕ ↦ Polynomial.Chebyshev.S ℤ i).sum)).IsHomogeneous d from
    h (posWitnessMultiset M) fun i hi ↦ by
      have hmem := mem_posWitnessMultiset_imp_mem hi
      have hle := hMd (i : ℤ) hmem
      have hp := hpar (i : ℤ) hmem
      omega
  intro P hP
  induction P using Multiset.induction_on with
  | empty => simp [MvPolynomial.isHomogeneous_zero]
  | cons i P ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, homogBivar_add]
    have hi := hP i (Multiset.mem_cons_self i P)
    exact (isHomogeneous_homogBivar_chebyshevS_of_parity hi.1 hi.2).add
      (ih fun j hj ↦ hP j (Multiset.mem_cons_of_mem hj))

/-- `homogBivar (2 * 3 ^ n) (proj ℤ (te n 0 0))` is homogeneous of total degree `2 * 3 ^ n`. -/
theorem isHomogeneous_homogBivar_proj_te_zero_zero (n : ℕ) :
    (homogBivar (2 * 3 ^ n) (proj ℤ (te n 0 0))).IsHomogeneous (2 * 3 ^ n) := by
  rw [te_zero_zero_eq_tiMultiset]
  refine isHomogeneous_homogBivar_proj_tiMultiset (by positivity)
    (leadMultiset_mem_parityCone n) (fun x hx ↦ by push_cast; exact forall_le_leadMultiset n x hx)
    (fun x hx ↦ ?_)
  have hE := even_of_mem_leadMultiset n x hx
  rw [Int.even_iff] at hE
  push_cast
  omega

/-- `homogBivar (2 * 3 ^ n - 1) (proj ℤ (te n 1 0))` is homogeneous of degree `2 * 3 ^ n - 1`. -/
theorem isHomogeneous_homogBivar_proj_te_one_zero (n : ℕ) :
    (homogBivar (2 * 3 ^ n - 1) (proj ℤ (te n 1 0))).IsHomogeneous (2 * 3 ^ n - 1) := by
  have hpow : 1 ≤ 2 * 3 ^ n := by have : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by norm_num); omega
  have hcast : ((2 * 3 ^ n - 1 : ℕ) : ℤ) = 2 * (3 ^ n : ℤ) - 1 := by
    rw [Nat.cast_sub hpow]; push_cast; ring
  rw [te_one_zero_eq_shift, te_zero_zero_eq_tiMultiset, shift_tiMultiset]
  have hcone : ParityCone (2 ^ (n + 1) - 1) (multisetShift (-1) (leadMultiset n)) := by
    simpa [sub_eq_add_neg] using (leadMultiset_mem_parityCone n).multisetShift (-1)
  refine isHomogeneous_homogBivar_proj_tiMultiset
    (by have := two_pow_succ_ge_two n; omega)
    hcone
    (fun x hx ↦ by have hle :=
      forall_le_multisetShift (forall_le_leadMultiset n) x hx; rw [hcast]; omega)
    (fun x hx ↦ ?_)
  rw [multisetShift_eq_map, Multiset.mem_map] at hx
  rcases hx with ⟨y, hy, rfl⟩
  have hE := even_of_mem_leadMultiset n y hy
  rw [Int.even_iff] at hE
  rw [hcast]
  omega

/-- `homogBivar (2 * 3 ^ n - 1) (proj ℤ (te n (-1) 0))` is homogeneous of degree `2 * 3 ^ n - 1`. -/
theorem isHomogeneous_homogBivar_proj_te_neg_one_zero (n : ℕ) :
    (homogBivar (2 * 3 ^ n - 1) (proj ℤ (te n (-1) 0))).IsHomogeneous (2 * 3 ^ n - 1) := by
  rw [te_neg_one_zero_eq]
  exact isHomogeneous_homogBivar_proj_te_one_zero n

/-- `homogBivar (2 * 3 ^ n - 1) (proj ℤ (te n 0 1))` is homogeneous of degree `2 * 3 ^ n - 1`. -/
theorem isHomogeneous_homogBivar_proj_te_zero_one (n : ℕ) :
    (homogBivar (2 * 3 ^ n - 1) (proj ℤ (te n 0 1))).IsHomogeneous (2 * 3 ^ n - 1) := by
  have hpow : 1 ≤ 2 * 3 ^ n := by have : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by norm_num); omega
  have hcast : ((2 * 3 ^ n - 1 : ℕ) : ℤ) = 2 * (3 ^ n : ℤ) - 1 := by
    rw [Nat.cast_sub hpow]; push_cast; ring
  rw [te_zero_one_eq_tiMultiset]
  refine isHomogeneous_homogBivar_proj_tiMultiset
    (by have := two_pow_succ_ge_two n; omega)
    (penMultiset_mem_parityCone n)
    (fun x hx ↦ by rw [hcast]; exact forall_le_penMultiset n x hx)
    (fun x hx ↦ ?_)
  have hO := odd_of_mem_penMultiset n x hx
  rw [Int.odd_iff] at hO
  rw [hcast]
  omega

/-- `homogBivar (2 * 3 ^ n - 2) (proj ℤ (te n 1 1))` is homogeneous of degree `2 * 3 ^ n - 2`. -/
theorem isHomogeneous_homogBivar_proj_te_one_one (n : ℕ) :
    (homogBivar (2 * 3 ^ n - 2) (proj ℤ (te n 1 1))).IsHomogeneous (2 * 3 ^ n - 2) := by
  have hpow : 2 ≤ 2 * 3 ^ n := by have : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by norm_num); omega
  have hcast : ((2 * 3 ^ n - 2 : ℕ) : ℤ) = 2 * (3 ^ n : ℤ) - 2 := by
    rw [Nat.cast_sub hpow]; push_cast; ring
  rw [te_one_one_eq_shift, te_zero_one_eq_tiMultiset, shift_tiMultiset]
  refine isHomogeneous_homogBivar_proj_tiMultiset
    (by have := two_pow_succ_ge_two n; omega)
    (penMultiset_shift_neg_one_mem_parityCone n)
    (fun x hx ↦ by have hle :=
      forall_le_multisetShift (forall_le_penMultiset n) x hx; rw [hcast]; omega)
    (fun x hx ↦ ?_)
  rw [multisetShift_eq_map, Multiset.mem_map] at hx
  rcases hx with ⟨y, hy, rfl⟩
  have hO := odd_of_mem_penMultiset n y hy
  rw [Int.odd_iff] at hO
  rw [hcast]
  omega

/-- `homogBivar (2 * 3 ^ n - 2) (proj ℤ (te n (-1) 1))` is homogeneous of degree `2 * 3 ^ n - 2`. -/
theorem isHomogeneous_homogBivar_proj_te_neg_one_one (n : ℕ) :
    (homogBivar (2 * 3 ^ n - 2) (proj ℤ (te n (-1) 1))).IsHomogeneous (2 * 3 ^ n - 2) := by
  have hpow : 2 ≤ 2 * 3 ^ n := by have : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by norm_num); omega
  have hcast : ((2 * 3 ^ n - 2 : ℕ) : ℤ) = 2 * (3 ^ n : ℤ) - 2 := by
    rw [Nat.cast_sub hpow]; push_cast; ring
  have h1 := isHomogeneous_homogBivar_proj_te_one_one n
  rw [te_one_one_eq_shift] at h1
  rw [te_neg_one_one_eq, map_add, homogBivar_add]
  refine h1.add ?_
  rw [te_zero_zero_eq_tiMultiset, shift_tiMultiset]
  refine isHomogeneous_homogBivar_proj_tiMultiset
    (by have := two_pow_succ_ge_two n; omega)
    (leadMultiset_shift_neg_two_mem_parityCone n)
    (fun x hx ↦ by have hle :=
      forall_le_multisetShift (forall_le_leadMultiset n) x hx; rw [hcast]; omega)
    (fun x hx ↦ ?_)
  rw [multisetShift_eq_map, Multiset.mem_map] at hx
  rcases hx with ⟨y, hy, rfl⟩
  have hE := even_of_mem_leadMultiset n y hy
  rw [Int.even_iff] at hE
  rw [hcast]
  omega

end DegreeBoundsAndHomogeneity

/-! ### 3. Bivariate `ℤ[u₁, u₂]` coefficient nonnegativity & non-vanishing -/

section BivariatePositivity

/-- Nonnegativity of all bivariate `ℤ[u₁, u₂]` coefficients of the leading coefficients
`homogBivar (2 * 3 ^ n) (proj ℤ (te n i 0))` for `i ∈ {-1, 0, 1}`. -/
theorem coeff_homogBivar_proj_te_zero_nonneg (n : ℕ) {i : ℤ} (hi : i ∈ ({-1, 0, 1} : Set ℤ))
    (α : Fin 2 →₀ ℕ) :
    0 ≤ (homogBivar (2 * 3 ^ n) (proj ℤ (te n i 0))).coeff α :=
  coeff_homogBivar_nonneg_of_mem_chPos (proj_te_zero_mem_chPos n hi)
    (natDegree_proj_te_zero_le n hi) α

/-- Nonnegativity of all bivariate `ℤ[u₁, u₂]` coefficients of the penultimate leading coefficients
`homogBivar (2 * 3 ^ n - 1) (proj ℤ (te n i 1))` for `i ∈ {-1, 0, 1}`. -/
theorem coeff_homogBivar_proj_te_one_nonneg (n : ℕ) {i : ℤ} (hi : i ∈ ({-1, 0, 1} : Set ℤ))
    (α : Fin 2 →₀ ℕ) :
    0 ≤ (homogBivar (2 * 3 ^ n - 1) (proj ℤ (te n i 1))).coeff α :=
  coeff_homogBivar_nonneg_of_mem_chPos (proj_te_one_mem_chPos n hi)
    (natDegree_proj_te_one_le n hi) α

private theorem eval_two_nonneg_of_isCHPos {p : ℤ[X]} (hp : IsCHPos p) : 0 ≤ p.eval 2 := by
  rcases (isCHPos_iff_exists_multisetNat p).mp hp with ⟨M, rfl⟩
  clear hp
  induction M using Multiset.induction_on with
  | empty => simp
  | cons i M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Polynomial.eval_add,
      Polynomial.Chebyshev.S_eval_two, Int.cast_natCast]
    have hi : (0 : ℤ) ≤ (i : ℤ) + 1 := by omega
    exact add_nonneg hi ih

private theorem sum_map_stepTwo_range (a : ℤ) (k : ℕ) :
    ((Multiset.range (k + 1)).map fun j : ℕ ↦ a + 2 * (j : ℤ)).sum =
      ((k + 1 : ℕ) : ℤ) * (a + (k : ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Multiset.range_succ, Multiset.map_cons, Multiset.sum_cons, ih]; push_cast; ring

private theorem card_stepTwoInterval_symm (c n : ℤ) (hn : 1 ≤ n) :
    (stepTwoInterval (c - n) (c + n)).card = n.toNat + 1 := by
  rw [stepTwoInterval_def]
  have hle : c - n ≤ c + n := by omega
  have hev : Even (c + n - (c - n)) := ⟨n, by ring⟩
  simp only [hle, hev, and_self, ↓reduceIte, Multiset.card_map, Multiset.card_range]; omega

private theorem sum_stepTwoInterval_symm (c n : ℤ) (hn : 1 ≤ n) :
    (stepTwoInterval (c - n) (c + n)).sum =
      c * ((stepTwoInterval (c - n) (c + n)).card : ℤ) := by
  rw [card_stepTwoInterval_symm c n hn, stepTwoInterval_def]
  have hle : c - n ≤ c + n := by omega
  have hev : Even (c + n - (c - n)) := ⟨n, by ring⟩
  simp only [hle, hev, and_self, ↓reduceIte]
  rw [show (c + n - (c - n)).toNat / 2 = n.toNat by omega, sum_map_stepTwo_range]
  have hne : c - n + (n.toNat : ℤ) = c := by omega
  rw [hne]; ring

private theorem card_mul_le_sum_of_all_ge {c : ℤ} {M : Multiset ℤ} (hM : ∀ m ∈ M, c ≤ m) :
    c * (M.card : ℤ) ≤ M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons m M ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    have hm := hM m (Multiset.mem_cons_self m M)
    have hrest := ih fun x hx ↦ hM x (Multiset.mem_cons_of_mem hx)
    linarith

private theorem card_mul_le_sum_of_parityCone {c : ℤ} {M : Multiset ℤ}
    (hM : ParityCone c M) : c * (M.card : ℤ) ≤ M.sum := by
  obtain ⟨ms, ns, hms, hns, rfl⟩ := mem_parityCone_iff_exists_union.mp hM
  clear hM
  rw [Multiset.sum_add, Multiset.card_add, Nat.cast_add, mul_add]
  refine add_le_add (card_mul_le_sum_of_all_ge hms) ?_
  induction ns using Multiset.induction_on with
  | empty => simp
  | cons n ns ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_add, Multiset.card_add, Nat.cast_add,
      mul_add, sum_stepTwoInterval_symm c n (hns n (Multiset.mem_cons_self n ns))]
    have hrest := ih fun k hk ↦ hns k (Multiset.mem_cons_of_mem hk)
    linarith

private theorem eval_two_proj_tiMultiset (M : Multiset ℤ) :
    (proj ℤ (tiMultiset M)).eval 2 = M.sum + (M.card : ℤ) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [← Multiset.singleton_add, tiMultiset_add, tiMultiset_singleton, map_add,
      Polynomial.eval_add, proj_ti, Polynomial.Chebyshev.S_eval_two, Int.cast_id, ih,
      Multiset.sum_add, Multiset.sum_singleton, Multiset.card_add, Multiset.card_singleton,
      Nat.cast_add, Nat.cast_one]
    ring

private theorem eval_two_proj_shift_tiMultiset (k : ℤ) (M : Multiset ℤ) :
    (proj ℤ (shift ℤ k (tiMultiset M))).eval 2 = M.sum + (k + 1) * (M.card : ℤ) := by
  rw [shift_tiMultiset, eval_two_proj_tiMultiset, multisetShift_eq_map, Multiset.card_map]
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one]
    linarith

private theorem card_pos_of_eval_two_proj_tiMultiset_pos {M : Multiset ℤ}
    (h : 0 < (proj ℤ (tiMultiset M)).eval 2) : 1 ≤ M.card := by
  rw [eval_two_proj_tiMultiset] at h
  by_contra hle
  have hM0 : M = 0 := Multiset.card_eq_zero.mp (by omega)
  rw [hM0, Multiset.sum_zero, Multiset.card_zero] at h
  omega

private theorem eval_two_proj_shift_tiMultiset_pos {c k : ℤ} {M : Multiset ℤ}
    (hc : 1 ≤ c + k + 1) (hM : ParityCone c M) (hcard : 1 ≤ M.card) :
    0 < (proj ℤ (shift ℤ k (tiMultiset M))).eval 2 := by
  rw [eval_two_proj_shift_tiMultiset]
  have hsum := card_mul_le_sum_of_parityCone hM
  nlinarith

private theorem eval_two_proj_te_zero_zero_pos (n : ℕ) : 0 < (proj ℤ (te n 0 0)).eval 2 := by
  induction n with
  | zero =>
    rw [te_zero_zero_zero, proj_ti, Polynomial.Chebyshev.S_eval_two]
    norm_num
  | succ n ih =>
    rw [te_succ_zero_zero, proj_mul, map_sub, proj_mul, proj_mul, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul]
    have hcard : 1 ≤ (leadMultiset n).card :=
      card_pos_of_eval_two_proj_tiMultiset_pos (by rwa [← te_zero_zero_eq_tiMultiset])
    have hx : (proj ℤ (te n 0 0)).eval 2 =
        (leadMultiset n).sum + ((leadMultiset n).card : ℤ) := by
      rw [te_zero_zero_eq_tiMultiset, eval_two_proj_tiMultiset]
    have hy : (proj ℤ (te n 1 0)).eval 2 = (leadMultiset n).sum := by
      rw [te_one_zero_eq_shift, te_zero_zero_eq_tiMultiset, eval_two_proj_shift_tiMultiset]
      ring
    have hsum := card_mul_le_sum_of_parityCone (leadMultiset_mem_parityCone n)
    have htwo := two_pow_succ_ge_two n
    have hy_nonneg : 0 ≤ (proj ℤ (te n 1 0)).eval 2 := by rw [hy]; nlinarith
    have hdiff_pos : (proj ℤ (te n 1 0)).eval 2 < (proj ℤ (te n 0 0)).eval 2 := by omega
    have hsq :
        0 < (proj ℤ (te n 0 0)).eval 2 * (proj ℤ (te n 0 0)).eval 2 -
          (proj ℤ (te n 1 0)).eval 2 * (proj ℤ (te n 1 0)).eval 2 := by
      nlinarith
    exact mul_pos ih hsq

private theorem leadMultiset_card_pos (n : ℕ) : 1 ≤ (leadMultiset n).card :=
  card_pos_of_eval_two_proj_tiMultiset_pos
    (by rw [← te_zero_zero_eq_tiMultiset]; exact eval_two_proj_te_zero_zero_pos n)

private theorem eval_two_proj_te_one_zero_pos (n : ℕ) : 0 < (proj ℤ (te n 1 0)).eval 2 := by
  rw [te_one_zero_eq_shift, te_zero_zero_eq_tiMultiset]
  exact eval_two_proj_shift_tiMultiset_pos (by have := two_pow_succ_ge_two n; omega)
    (leadMultiset_mem_parityCone n) (leadMultiset_card_pos n)

/-- Non-vanishing of leading coefficients `proj ℤ (te n i 0)` for `i ∈ {-1, 0, 1}`. -/
theorem proj_te_zero_ne_zero (n : ℕ) {i : ℤ} (hi : i ∈ ({-1, 0, 1} : Set ℤ)) :
    proj ℤ (te n i 0) ≠ 0 := by
  have h1 := eval_two_proj_te_one_zero_pos n
  rcases hi with rfl | rfl | rfl
  · rw [te_neg_one_zero_eq]
    intro h0; rw [h0, Polynomial.eval_zero] at h1; omega
  · have h0pos := eval_two_proj_te_zero_zero_pos n
    intro h0; rw [h0, Polynomial.eval_zero] at h0pos; omega
  · intro h0; rw [h0, Polynomial.eval_zero] at h1; omega

/-- Non-vanishing of `proj ℤ (te n (-1) 1)` for all `n : ℕ`. -/
theorem proj_te_zero_neg_one_one_ne_zero (n : ℕ) : proj ℤ (te n (-1) 1) ≠ 0 := by
  have hpos : 0 < (proj ℤ (te n (-1) 1)).eval 2 := by
    rw [te_neg_one_one_eq, map_add, Polynomial.eval_add]
    have h1 : 0 ≤ (proj ℤ (shift ℤ (-1) (te n 0 1))).eval 2 := by
      rw [← te_one_one_eq_shift]
      exact eval_two_nonneg_of_isCHPos (proj_te_one_mem_chPos n (by simp))
    have h2 : 0 < (proj ℤ (shift ℤ (-2) (te n 0 0))).eval 2 := by
      rw [te_zero_zero_eq_tiMultiset]
      exact eval_two_proj_shift_tiMultiset_pos (by have := two_pow_succ_ge_two n; omega)
        (leadMultiset_mem_parityCone n) (leadMultiset_card_pos n)
    omega
  intro h0; rw [h0, Polynomial.eval_zero] at hpos; omega

/-- Non-vanishing of penultimate leading coefficients `proj ℤ (te n i 1)` for `1 ≤ n` and
`i ∈ {-1, 0, 1}`. -/
theorem proj_te_one_ne_zero_of_pos {n : ℕ} (hn : 1 ≤ n) {i : ℤ}
    (hi : i ∈ ({-1, 0, 1} : Set ℤ)) : proj ℤ (te n i 1) ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h0pos : 0 < (proj ℤ (te (m + 1) 0 1)).eval 2 := by
    rw [te_succ_zero_one_eq, two_zsmul]
    simp only [map_add, proj_smul_poly, Polynomial.eval_add, Polynomial.eval_mul]
    have hc0 : (0 : ℤ) ≤ 2 ^ (m + 1) := by positivity
    have hc1 : (0 : ℤ) ≤ 2 ^ (m + 1) - 1 := by have := two_pow_succ_ge_two m; omega
    have hc2 : (0 : ℤ) ≤ 2 ^ (m + 2) - 1 := by
      have : (1 : ℤ) ≤ 2 ^ (m + 2) := one_le_pow₀ (by norm_num)
      omega
    have hlead := leadMultiset_mem_parityCone m
    have hpen := penMultiset_mem_parityCone m
    have ht2 : 0 ≤ (proj ℤ (tiMultiset (leadMultiset m))).eval 2 *
        (proj ℤ (tiMultiset (minkowskiAdd (leadMultiset m) (penMultiset m)))).eval 2 := by
      refine mul_nonneg (eval_two_nonneg_of_isCHPos (proj_tiMultiset_mem_chPos hc0 hlead))
        (eval_two_nonneg_of_isCHPos (proj_tiMultiset_mem_chPos hc2 ?_))
      rw [show (2 : ℤ) ^ (m + 2) - 1 = 2 ^ (m + 1) + (2 ^ (m + 1) - 1) by ring]
      exact hlead.minkowskiAdd hpen
    have ht3 : 0 ≤ (proj ℤ (tiMultiset (penMultiset m))).eval 2 *
        (proj ℤ (tiMultiset (minkowskiAdd (leadMultiset m) (leadMultiset m)))).eval 2 := by
      refine mul_nonneg (eval_two_nonneg_of_isCHPos (proj_tiMultiset_mem_chPos hc1 hpen))
        (eval_two_nonneg_of_isCHPos (proj_tiMultiset_mem_chPos (c := 2 ^ (m + 2))
          (by positivity) ?_))
      rw [show (2 : ℤ) ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) by ring]
      exact hlead.minkowskiAdd hlead
    have ha1 : 0 < (proj ℤ (tiMultiset (leadMultiset m))).eval 2 := by
      rw [← te_zero_zero_eq_tiMultiset]; exact eval_two_proj_te_zero_zero_pos m
    have hb1 : 0 < (proj ℤ (tiMultiset (minkowskiAdd (leadMultiset m)
        (multisetShift (-1) (leadMultiset m))))).eval 2 := by
      have hcone : ParityCone (2 ^ (m + 2) - 1)
          (minkowskiAdd (leadMultiset m) (multisetShift (-1) (leadMultiset m))) := by
        rw [show (2 : ℤ) ^ (m + 2) - 1 = 2 ^ (m + 1) + (2 ^ (m + 1) + (-1)) by ring]
        exact hlead.minkowskiAdd (hlead.multisetShift (-1))
      have hcard_pos : 1 ≤ (minkowskiAdd (leadMultiset m)
          (multisetShift (-1) (leadMultiset m))).card := by
        have hm := leadMultiset_card_pos m
        obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < (leadMultiset m).card)
        refine Multiset.card_pos_iff_exists_mem.mpr ⟨a + (a - 1),
          mem_minkowskiAdd.mpr ⟨a, ha, a - 1, ?_, rfl⟩⟩
        rw [multisetShift_eq_map, Multiset.mem_map]
        exact ⟨a, ha, by ring⟩
      have hpos := eval_two_proj_shift_tiMultiset_pos (k := 0)
        (by have : (1 : ℤ) ≤ 2 ^ (m + 2) := one_le_pow₀ (by norm_num); omega) hcone hcard_pos
      simpa using hpos
    have hm1 := mul_pos ha1 hb1
    linarith
  rcases hi with rfl | rfl | rfl
  · exact proj_te_zero_neg_one_one_ne_zero (m + 1)
  · intro h0; rw [h0, Polynomial.eval_zero] at h0pos; omega
  · have h1pos : 0 < (proj ℤ (te (m + 1) 1 1)).eval 2 := by
      rw [te_one_one_eq_shift, te_zero_one_eq_tiMultiset]
      exact eval_two_proj_shift_tiMultiset_pos
        (by have := two_pow_succ_ge_two m; rw [pow_succ]; omega)
        (penMultiset_mem_parityCone (m + 1))
        (card_pos_of_eval_two_proj_tiMultiset_pos (by rwa [← te_zero_one_eq_tiMultiset]))
    intro h0; rw [h0, Polynomial.eval_zero] at h1pos; omega

/-- Non-vanishing of the bivariate leading polynomials
`homogBivar (2 * 3 ^ n) (proj ℤ (te n i 0))` for `i ∈ {-1, 0, 1}`. -/
theorem homogBivar_proj_te_zero_ne_zero (n : ℕ) {i : ℤ} (hi : i ∈ ({-1, 0, 1} : Set ℤ)) :
    homogBivar (2 * 3 ^ n) (proj ℤ (te n i 0)) ≠ 0 :=
  homogBivar_ne_zero_of_isCHPos_ne_zero (proj_te_zero_mem_chPos n hi)
    (proj_te_zero_ne_zero n hi) (natDegree_proj_te_zero_le n hi)

/-- Non-vanishing of the bivariate penultimate polynomial
`homogBivar (2 * 3 ^ n - 1) (proj ℤ (te n (-1) 1))` for all `n : ℕ`. -/
theorem homogBivar_proj_te_neg_one_one_ne_zero (n : ℕ) :
    homogBivar (2 * 3 ^ n - 1) (proj ℤ (te n (-1) 1)) ≠ 0 :=
  homogBivar_ne_zero_of_isCHPos_ne_zero (proj_te_one_mem_chPos n (by simp))
    (proj_te_zero_neg_one_one_ne_zero n) (natDegree_proj_te_one_le n (by simp))

/-- Non-vanishing of the bivariate penultimate polynomials
`homogBivar (2 * 3 ^ n - 1) (proj ℤ (te n i 1))` for `1 ≤ n` and `i ∈ {-1, 0, 1}`. -/
theorem homogBivar_proj_te_one_ne_zero_of_pos {n : ℕ} (hn : 1 ≤ n) {i : ℤ}
    (hi : i ∈ ({-1, 0, 1} : Set ℤ)) :
    homogBivar (2 * 3 ^ n - 1) (proj ℤ (te n i 1)) ≠ 0 :=
  homogBivar_ne_zero_of_isCHPos_ne_zero (proj_te_one_mem_chPos n hi)
    (proj_te_one_ne_zero_of_pos hn hi) (natDegree_proj_te_one_le n hi)

/-- Refutation of the self-referential relation `LiteralLeadStepEq` for the pair
`(te (n + 1) 0 0, te (n + 1) 1 0)` for every `n : ℕ`. -/
theorem not_literalLeadStepEq_te_succ (n : ℕ) :
    ¬ LiteralLeadStepEq (te (n + 1) 0 0) (te (n + 1) 1 0) := by
  intro h; rw [literalLeadStepEq_def] at h
  have hev := congrArg (fun g : ChebyshevShift ℤ ↦ (proj ℤ g).eval 2) h
  rw [proj_mul, map_sub, proj_mul, proj_mul, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_mul] at hev
  have hx := eval_two_proj_te_zero_zero_pos (n + 1)
  have hy := eval_two_proj_te_one_zero_pos (n + 1)
  have hxy : (proj ℤ (te (n + 1) 1 0)).eval 2 < (proj ℤ (te (n + 1) 0 0)).eval 2 := by
    rw [te_one_zero_eq_shift, te_zero_zero_eq_tiMultiset, eval_two_proj_tiMultiset,
      eval_two_proj_shift_tiMultiset]
    have hcard := leadMultiset_card_pos (n + 1); omega
  have hsq : 2 ≤ (proj ℤ (te (n + 1) 0 0)).eval 2 * (proj ℤ (te (n + 1) 0 0)).eval 2 -
      (proj ℤ (te (n + 1) 1 0)).eval 2 * (proj ℤ (te (n + 1) 1 0)).eval 2 := by nlinarith
  nlinarith

end BivariatePositivity

end ChebyshevShift

end

end Papers.arxiv_2603_10728
