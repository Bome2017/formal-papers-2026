module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olle Torstensson, "Weighted Alternating
   Tree Automata", arXiv:2608.24262, https://arxiv.org/abs/2608.24262, DOI:
   https://doi.org/10.4204/EPTCS.451.20. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24262.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Basic
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Boolean Polynomial Arithmetic and Max-Plus / Min-Plus Walk Cyclicity

This module provides the algebraic and combinatorial infrastructure for Example 5.2 and
Proposition 5.3 of Olle Torstensson, *Weighted Alternating Tree Automata* (`arXiv:2608.24262`,
Section 5.2, proving Grabolle 2023, Proposition 5.3 unconditionally under standard Lean axioms):

## Main definitions

- `BoolPoly`: the univariate Boolean polynomial semiring
  `Pol(𝔹, X_{[1]}) = MvPolynomial (Fin 1) BoolSemiring`.
- `expSupp`, `polyHi`, `polyLo`: the exponent support, highest degree, and lowest degree of a
  Boolean polynomial.
- `maxWalk`, `minWalk`: exact max-plus and min-plus dynamic programming recurrences on a finite
  directed graph with `ℕ`-weighted edges.

## Main results

- Exact support, maximum-degree, and minimum-degree identities for sums, products, and powers in
  `BoolPoly` (no cancellation over `BoolSemiring`).
- `maxWalk_eventually_quasilinear`, `minWalk_eventually_quasilinear`: along residue classes
  modulo `N!`, both `maxWalk` and `minWalk` are eventually affine in the step count.
-/

public section

namespace Papers.arxiv_2608_24262

/-! ### Arithmetic of `Pol(𝔹, X_{[1]})` -/

/-- The univariate polynomial semiring `Pol(𝔹, X_{[1]})` over the Boolean semiring `𝔹`. -/
abbrev BoolPoly : Type := MvPolynomial (Fin 1) BoolSemiring

/-- The distinguished indeterminate `x₁ ∈ Pol(𝔹, X_{[1]})`. -/
noncomputable def boolX : BoolPoly := MvPolynomial.X 0

/-- The finite set of exponents occurring in a polynomial `p ∈ Pol(𝔹, X_{[1]})`. -/
noncomputable def expSupp (p : BoolPoly) : Finset ℕ := by
  classical
  exact p.support.image (fun m : Fin 1 →₀ ℕ ↦ m 0)

/-- The highest exponent occurring in `p` (or `0` if `p = 0`). -/
noncomputable def polyHi (p : BoolPoly) : ℕ :=
  (expSupp p).sup id

/-- The lowest exponent occurring in `p` (or `0` if `p = 0`). -/
noncomputable def polyLo (p : BoolPoly) : ℕ := by
  classical
  exact if h : (expSupp p).Nonempty then (expSupp p).min' h else 0

private lemma fin1_finsupp_eq_single (m : Fin 1 →₀ ℕ) : m = Finsupp.single 0 (m 0) := by
  refine Finsupp.ext fun i ↦ ?_
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  simp

/-- Membership characterization for `expSupp`. -/
theorem mem_expSupp_iff (p : BoolPoly) (d : ℕ) :
    d ∈ expSupp p ↔ p.coeff (Finsupp.single 0 d) = 1 := by
  classical
  dsimp only [expSupp]
  rw [Finset.mem_image]
  constructor
  · rintro ⟨m, hm, rfl⟩
    have hm_ne : p.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    rw [← fin1_finsupp_eq_single m]
    rcases BoolSemiring.eq_zero_or_eq_one (p.coeff m) with h0 | h1
    · exact absurd h0 hm_ne
    · exact h1
  · intro h1
    refine ⟨Finsupp.single 0 d, MvPolynomial.mem_support_iff.mpr ?_, by simp⟩
    rw [h1]
    exact one_ne_zero

/-- `expSupp p = ∅` iff `p = 0`. -/
theorem expSupp_eq_empty_iff (p : BoolPoly) : expSupp p = ∅ ↔ p = 0 := by
  classical
  constructor
  · intro hemp
    apply MvPolynomial.ext_iff.mpr
    intro m
    rw [fin1_finsupp_eq_single m]
    rcases BoolSemiring.eq_zero_or_eq_one (p.coeff (Finsupp.single 0 (m 0))) with h0 | h1
    · simpa using h0
    · exfalso
      have hmem : m 0 ∈ expSupp p := (mem_expSupp_iff p (m 0)).mpr h1
      rw [hemp] at hmem
      exact Finset.notMem_empty _ hmem
  · rintro rfl
    simp [expSupp]

/-- `(expSupp p).Nonempty` iff `p ≠ 0`. -/
theorem expSupp_nonempty_iff (p : BoolPoly) : (expSupp p).Nonempty ↔ p ≠ 0 := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, expSupp_eq_empty_iff]

/-- `expSupp` is injective on `BoolPoly`. -/
theorem expSupp_injective : Function.Injective expSupp := by
  intro p q h
  apply MvPolynomial.ext_iff.mpr
  intro m
  rw [fin1_finsupp_eq_single m]
  have hiff : p.coeff (Finsupp.single 0 (m 0)) = 1 ↔ q.coeff (Finsupp.single 0 (m 0)) = 1 := by
    rw [← mem_expSupp_iff, ← mem_expSupp_iff, h]
  rcases BoolSemiring.eq_zero_or_eq_one (p.coeff (Finsupp.single 0 (m 0))) with hp | hp <;>
    rcases BoolSemiring.eq_zero_or_eq_one (q.coeff (Finsupp.single 0 (m 0))) with hq | hq
  · rw [hp, hq]
  · exact absurd (hiff.mpr hq) (by rw [hp]; exact zero_ne_one)
  · exact absurd (hiff.mp hp) (by rw [hq]; exact zero_ne_one)
  · rw [hp, hq]

theorem expSupp_zero : expSupp 0 = ∅ := (expSupp_eq_empty_iff 0).mpr rfl

theorem expSupp_one : expSupp 1 = {0} := by
  ext d
  rw [mem_expSupp_iff, Finset.mem_singleton]
  have h1 : (1 : BoolPoly) = MvPolynomial.C 1 := rfl
  rw [h1, MvPolynomial.coeff_C]
  split_ifs with h0
  · constructor
    · intro _; have := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h0; simpa using this.symm
    · intro _; rfl
  · constructor
    · intro h; exact absurd h zero_ne_one
    · intro hd; subst hd; exact absurd (by simp) h0

theorem expSupp_boolX_pow (n : ℕ) : expSupp (boolX ^ n) = {n} := by
  ext d
  rw [mem_expSupp_iff, Finset.mem_singleton]
  have hpow : boolX ^ n = MvPolynomial.monomial (Finsupp.single 0 n) (1 : BoolSemiring) := by
    dsimp only [boolX]
    rw [MvPolynomial.X_pow_eq_monomial]
  rw [hpow, MvPolynomial.coeff_monomial]
  split_ifs with heq
  · constructor
    · intro _; have := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) heq; simpa using this.symm
    · intro _; rfl
  · constructor
    · intro h; exact absurd h zero_ne_one
    · intro hd; subst hd; exact absurd rfl heq

/-- Addition in `BoolPoly` takes the union of exponent supports (zero cancellation). -/
theorem expSupp_add (p q : BoolPoly) : expSupp (p + q) = expSupp p ∪ expSupp q := by
  ext d
  have hadd : (p + q).coeff (Finsupp.single 0 d) =
      p.coeff (Finsupp.single 0 d) + q.coeff (Finsupp.single 0 d) :=
    DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) (Finsupp.single 0 d)
  rw [Finset.mem_union, mem_expSupp_iff, mem_expSupp_iff, mem_expSupp_iff, hadd]
  rcases BoolSemiring.eq_zero_or_eq_one (p.coeff (Finsupp.single 0 d)) with hp | hp <;>
    rcases BoolSemiring.eq_zero_or_eq_one (q.coeff (Finsupp.single 0 d)) with hq | hq <;>
    simp [hp, hq]

/-- `p + q = 0` iff `p = 0 ∧ q = 0` in `BoolPoly`. -/
theorem boolPoly_add_eq_zero_iff (p q : BoolPoly) : p + q = 0 ↔ p = 0 ∧ q = 0 := by
  rw [← expSupp_eq_empty_iff, ← expSupp_eq_empty_iff, ← expSupp_eq_empty_iff, expSupp_add,
    Finset.union_eq_empty]

/-- Multiplication in `BoolPoly` takes the Minkowski sum of exponent supports. -/
theorem expSupp_mul (p q : BoolPoly) :
    expSupp (p * q) = (expSupp p ×ˢ expSupp q).image (fun ab : ℕ × ℕ ↦ ab.1 + ab.2) := by
  classical
  ext d
  rw [mem_expSupp_iff, Finset.mem_image, MvPolynomial.coeff_mul]
  have hsum_eq1 : ∀ {ι : Type} (s : Finset ι) (f : ι → BoolSemiring),
      (∑ i ∈ s, f i) = 1 ↔ ∃ i ∈ s, f i = 1 := by
    intro ι s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      constructor
      · intro h
        rcases BoolSemiring.eq_zero_or_eq_one (f a) with hfa | hfa
        · rw [hfa, zero_add] at h
          rcases ih.mp h with ⟨i, hi, hfi⟩
          exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩
        · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
      · rintro ⟨i, hi, hfi⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · rw [hfi]
          rcases BoolSemiring.eq_zero_or_eq_one (∑ x ∈ s, f x) with hs | hs <;> simp [hs]
        · have hs1 := ih.mpr ⟨i, his, hfi⟩
          rw [hs1]
          rcases BoolSemiring.eq_zero_or_eq_one (f a) with hfa | hfa <;> simp [hfa]
  refine (hsum_eq1 _ _).trans ?_
  constructor
  · rintro ⟨⟨m₁, m₂⟩, hm, hprod⟩
    have hm_sum : m₁ + m₂ = Finsupp.single 0 d := Finset.mem_antidiagonal.mp hm
    have h1 : p.coeff m₁ = 1 ∧ q.coeff m₂ = 1 := by
      rcases BoolSemiring.eq_zero_or_eq_one (p.coeff m₁) with hp | hp <;>
        rcases BoolSemiring.eq_zero_or_eq_one (q.coeff m₂) with hq | hq <;>
        simp [hp, hq] at hprod ⊢
    refine ⟨(m₁ 0, m₂ 0), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [mem_expSupp_iff, ← fin1_finsupp_eq_single]; exact h1.1
    · rw [mem_expSupp_iff, ← fin1_finsupp_eq_single]; exact h1.2
    · have := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) hm_sum
      simpa using this
  · rintro ⟨⟨a, b⟩, hab, hsum⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    refine ⟨(Finsupp.single 0 a, Finsupp.single 0 b), Finset.mem_antidiagonal.mpr ?_, ?_⟩
    · rw [← Finsupp.single_add, hsum]
    · rw [(mem_expSupp_iff p a).mp ha, (mem_expSupp_iff q b).mp hb, mul_one]

/-- `p * q = 0` iff `p = 0 ∨ q = 0` in `BoolPoly`. -/
theorem boolPoly_mul_eq_zero_iff (p q : BoolPoly) : p * q = 0 ↔ p = 0 ∨ q = 0 := by
  rw [← expSupp_eq_empty_iff, ← expSupp_eq_empty_iff, ← expSupp_eq_empty_iff, expSupp_mul,
    Finset.image_eq_empty, Finset.product_eq_empty]

theorem boolPoly_pow_ne_zero {p : BoolPoly} (hp : p ≠ 0) (n : ℕ) : p ^ n ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ne_eq, boolPoly_mul_eq_zero_iff]
    push Not
    exact ⟨ih, hp⟩

theorem expSupp_sum {ι : Type*} (s : Finset ι) (f : ι → BoolPoly) :
    expSupp (∑ i ∈ s, f i) = s.biUnion (fun i ↦ expSupp (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expSupp_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.biUnion_insert, expSupp_add, ih]

theorem polyLo_mem_expSupp {p : BoolPoly} (hp : p ≠ 0) : polyLo p ∈ expSupp p := by
  classical
  have hne : (expSupp p).Nonempty := (expSupp_nonempty_iff p).mpr hp
  dsimp only [polyLo]
  simp only [hne, ↓reduceDIte]
  exact Finset.min'_mem _ hne

theorem polyHi_mem_expSupp {p : BoolPoly} (hp : p ≠ 0) : polyHi p ∈ expSupp p := by
  have hne : (expSupp p).Nonempty := (expSupp_nonempty_iff p).mpr hp
  have heq : polyHi p = (expSupp p).max' hne := by
    dsimp only [polyHi]
    apply le_antisymm
    · exact Finset.sup_le fun d hd ↦ Finset.le_max' _ d hd
    · exact Finset.le_sup (f := id) (Finset.max'_mem _ hne)
  rw [heq]
  exact Finset.max'_mem _ hne

theorem mem_expSupp_le_polyHi {p : BoolPoly} {d : ℕ} (hd : d ∈ expSupp p) : d ≤ polyHi p :=
  Finset.le_sup (f := id) hd

theorem polyLo_le_mem_expSupp {p : BoolPoly} {d : ℕ} (hd : d ∈ expSupp p) : polyLo p ≤ d := by
  classical
  have hne : (expSupp p).Nonempty := ⟨d, hd⟩
  dsimp only [polyLo]
  simp only [hne, ↓reduceDIte]
  exact Finset.min'_le _ d hd

theorem polyLo_le_polyHi (p : BoolPoly) : polyLo p ≤ polyHi p := by
  by_cases hp : p = 0
  · subst hp
    classical
    simp [polyLo, polyHi, expSupp_zero]
  · exact polyLo_le_mem_expSupp (polyHi_mem_expSupp hp)

theorem polyHi_add (p q : BoolPoly) : polyHi (p + q) = max (polyHi p) (polyHi q) := by
  dsimp only [polyHi]
  rw [expSupp_add, Finset.sup_union]

theorem polyLo_add {p q : BoolPoly} (hp : p ≠ 0) (hq : q ≠ 0) :
    polyLo (p + q) = min (polyLo p) (polyLo q) := by
  have hpq : p + q ≠ 0 := by
    intro h; exact hp ((boolPoly_add_eq_zero_iff p q).mp h).1
  apply le_antisymm
  · refine le_min ?_ ?_
    · exact polyLo_le_mem_expSupp
        (by rw [expSupp_add]; exact Finset.mem_union_left _ (polyLo_mem_expSupp hp))
    · exact polyLo_le_mem_expSupp
        (by rw [expSupp_add]; exact Finset.mem_union_right _ (polyLo_mem_expSupp hq))
  · have hmem := polyLo_mem_expSupp hpq
    rw [expSupp_add, Finset.mem_union] at hmem
    rcases hmem with h | h
    · exact le_trans (min_le_left _ _) (polyLo_le_mem_expSupp h)
    · exact le_trans (min_le_right _ _) (polyLo_le_mem_expSupp h)

theorem polyHi_mul {p q : BoolPoly} (hp : p ≠ 0) (hq : q ≠ 0) :
    polyHi (p * q) = polyHi p + polyHi q := by
  have hpq : p * q ≠ 0 := by
    intro h; rcases (boolPoly_mul_eq_zero_iff p q).mp h with h1 | h2
    · exact hp h1
    · exact hq h2
  apply le_antisymm
  · have hmem := polyHi_mem_expSupp hpq
    rw [expSupp_mul, Finset.mem_image] at hmem
    rcases hmem with ⟨⟨a, b⟩, hab, heq⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    rw [← heq]
    exact Nat.add_le_add (mem_expSupp_le_polyHi ha) (mem_expSupp_le_polyHi hb)
  · refine mem_expSupp_le_polyHi ?_
    rw [expSupp_mul, Finset.mem_image]
    exact ⟨(polyHi p, polyHi q),
      Finset.mem_product.mpr ⟨polyHi_mem_expSupp hp, polyHi_mem_expSupp hq⟩, rfl⟩

theorem polyLo_mul {p q : BoolPoly} (hp : p ≠ 0) (hq : q ≠ 0) :
    polyLo (p * q) = polyLo p + polyLo q := by
  have hpq : p * q ≠ 0 := by
    intro h; rcases (boolPoly_mul_eq_zero_iff p q).mp h with h1 | h2
    · exact hp h1
    · exact hq h2
  apply le_antisymm
  · refine polyLo_le_mem_expSupp ?_
    rw [expSupp_mul, Finset.mem_image]
    exact ⟨(polyLo p, polyLo q),
      Finset.mem_product.mpr ⟨polyLo_mem_expSupp hp, polyLo_mem_expSupp hq⟩, rfl⟩
  · have hmem := polyLo_mem_expSupp hpq
    rw [expSupp_mul, Finset.mem_image] at hmem
    rcases hmem with ⟨⟨a, b⟩, hab, heq⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    rw [← heq]
    exact Nat.add_le_add (polyLo_le_mem_expSupp ha) (polyLo_le_mem_expSupp hb)

theorem polyHi_zero : polyHi 0 = 0 := by simp [polyHi, expSupp_zero]

theorem polyHi_one : polyHi 1 = 0 := by simp [polyHi, expSupp_one]

theorem polyLo_one : polyLo 1 = 0 := by
  classical
  have hne : (expSupp 1).Nonempty := ⟨0, by simp [expSupp_one]⟩
  dsimp only [polyLo]
  simp only [hne, ↓reduceDIte]
  simp [expSupp_one]

theorem polyHi_pow {p : BoolPoly} (hp : p ≠ 0) (n : ℕ) : polyHi (p ^ n) = n * polyHi p := by
  induction n with
  | zero => simp [polyHi_one]
  | succ n ih =>
    rw [pow_succ, polyHi_mul (boolPoly_pow_ne_zero hp n) hp, ih, Nat.add_mul, one_mul]

theorem polyLo_pow {p : BoolPoly} (hp : p ≠ 0) (n : ℕ) : polyLo (p ^ n) = n * polyLo p := by
  induction n with
  | zero => simp [polyLo_one]
  | succ n ih =>
    rw [pow_succ, polyLo_mul (boolPoly_pow_ne_zero hp n) hp, ih, Nat.add_mul, one_mul]

theorem eq_one_of_ne_zero_of_polyHi_eq_zero {p : BoolPoly} (hp : p ≠ 0) (h0 : polyHi p = 0) :
    p = 1 := by
  apply expSupp_injective; rw [expSupp_one]; ext d; rw [Finset.mem_singleton]
  exact ⟨fun hd ↦ by have := mem_expSupp_le_polyHi hd; omega,
    fun h ↦ h ▸ h0 ▸ polyHi_mem_expSupp hp⟩

theorem expSupp_card_eq_one_of_polyLo_eq_polyHi {p : BoolPoly} (hp : p ≠ 0)
    (heq : polyLo p = polyHi p) : (expSupp p).card = 1 := by
  have hsub : expSupp p = {polyHi p} := by
    ext d; rw [Finset.mem_singleton]
    exact ⟨fun hd ↦ by have := polyLo_le_mem_expSupp hd; have := mem_expSupp_le_polyHi hd; omega,
      fun h ↦ h ▸ polyHi_mem_expSupp hp⟩
  rw [hsub, Finset.card_singleton]

/-! ### Max-Plus and Min-Plus Walk Cyclicity on Finite Weighted Graphs -/

/-- Exact max-plus recurrence on a finite graph `Adj` with edge weights `W` and initial values
`init`. -/
noncomputable def maxWalk {N : ℕ} (Adj : Fin N → Fin N → Prop) (W : Fin N → Fin N → ℕ)
    (init : Fin N → ℕ) : Fin N → ℕ → ℕ
  | u, 0 => init u
  | u, t + 1 => by
    classical
    exact ((Finset.univ : Finset (Fin N)).filter (fun v ↦ Adj u v)).sup
      (fun v ↦ W u v + maxWalk Adj W init v t)

/-- Exact min-plus recurrence on a finite graph `Adj` with edge weights `W` and initial values
`init` (requires every vertex to have at least one outgoing edge). -/
noncomputable def minWalk {N : ℕ} (Adj : Fin N → Fin N → Prop)
    (hOut : ∀ u : Fin N, ∃ v : Fin N, Adj u v)
    (W : Fin N → Fin N → ℕ) (init : Fin N → ℕ) : Fin N → ℕ → ℕ
  | u, 0 => init u
  | u, t + 1 => by
    classical
    have hne : ((Finset.univ : Finset (Fin N)).filter (fun v ↦ Adj u v)).Nonempty := by
      rcases hOut u with ⟨v, hv⟩
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    exact ((Finset.univ : Finset (Fin N)).filter (fun v ↦ Adj u v)).inf' hne
      (fun v ↦ W u v + minWalk Adj hOut W init v t)

theorem maxWalk_zero {N : ℕ} (Adj : Fin N → Fin N → Prop) (W : Fin N → Fin N → ℕ)
    (init : Fin N → ℕ) (u : Fin N) : maxWalk Adj W init u 0 = init u := by rfl

theorem minWalk_zero {N : ℕ} (Adj : Fin N → Fin N → Prop)
    (hOut : ∀ u : Fin N, ∃ v : Fin N, Adj u v) (W : Fin N → Fin N → ℕ)
    (init : Fin N → ℕ) (u : Fin N) : minWalk Adj hOut W init u 0 = init u := by rfl

theorem le_maxWalk_succ {N : ℕ} {Adj : Fin N → Fin N → Prop} {W : Fin N → Fin N → ℕ}
    {init : Fin N → ℕ} {u v : Fin N} (h : Adj u v) (t : ℕ) :
    W u v + maxWalk Adj W init v t ≤ maxWalk Adj W init u (t + 1) := by
  classical
  exact Finset.le_sup (f := fun v ↦ W u v + maxWalk Adj W init v t)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)

theorem maxWalk_succ_le {N : ℕ} {Adj : Fin N → Fin N → Prop} {W : Fin N → Fin N → ℕ}
    {init : Fin N → ℕ} {u : Fin N} {t M : ℕ}
    (h : ∀ v, Adj u v → W u v + maxWalk Adj W init v t ≤ M) :
    maxWalk Adj W init u (t + 1) ≤ M := by
  classical
  exact Finset.sup_le fun v hv ↦ h v (Finset.mem_filter.mp hv).2

theorem minWalk_succ_le {N : ℕ} {Adj : Fin N → Fin N → Prop}
    {hOut : ∀ u : Fin N, ∃ v : Fin N, Adj u v} {W : Fin N → Fin N → ℕ}
    {init : Fin N → ℕ} {u v : Fin N} (h : Adj u v) (t : ℕ) :
    minWalk Adj hOut W init u (t + 1) ≤ W u v + minWalk Adj hOut W init v t := by
  classical
  exact Finset.inf'_le (f := fun v ↦ W u v + minWalk Adj hOut W init v t)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)

theorem le_minWalk_succ {N : ℕ} {Adj : Fin N → Fin N → Prop}
    {hOut : ∀ u : Fin N, ∃ v : Fin N, Adj u v} {W : Fin N → Fin N → ℕ}
    {init : Fin N → ℕ} {u : Fin N} {t M : ℕ}
    (h : ∀ v, Adj u v → M ≤ W u v + minWalk Adj hOut W init v t) :
    M ≤ minWalk Adj hOut W init u (t + 1) := by
  classical
  dsimp only [minWalk]
  exact Finset.le_inf' _ _ fun v hv ↦ h v (Finset.mem_filter.mp hv).2

/-- Valid `Adj`-walk predicate on a list of vertices. -/
private def IsAdjWalk {N : ℕ} (Adj : Fin N → Fin N → Prop) : List (Fin N) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => Adj a b ∧ IsAdjWalk Adj (b :: rest)

/-- Additive edge weight of a vertex-list walk. -/
private def addWalkWt {N : ℕ} (W : Fin N → Fin N → ℕ) : List (Fin N) → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => W a b + addWalkWt W (b :: rest)

private lemma list_head_eq_of_eq' {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂)
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) : l₁.head h₁ = l₂.head h₂ := by
  subst h; rfl

private lemma list_getLast_eq_of_eq' {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂)
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) : l₁.getLast h₁ = l₂.getLast h₂ := by
  subst h; rfl

private lemma isAdjWalk_append_cons {N : ℕ} (Adj : Fin N → Fin N → Prop)
    (l₁ l₂ : List (Fin N)) (v : Fin N) :
    IsAdjWalk Adj (l₁ ++ v :: l₂) ↔ IsAdjWalk Adj (l₁ ++ [v]) ∧ IsAdjWalk Adj (v :: l₂) := by
  have hstep : ∀ x y zs, IsAdjWalk Adj (x :: y :: zs) = (Adj x y ∧ IsAdjWalk Adj (y :: zs)) :=
    fun _ _ _ ↦ rfl
  induction l₁ with
  | nil => simp [IsAdjWalk]
  | cons a rest ih =>
    cases rest with
    | nil => simp [IsAdjWalk]
    | cons b rest' =>
      have h1 : (a :: b :: rest') ++ v :: l₂ = a :: b :: (rest' ++ v :: l₂) := rfl
      have h2 : (a :: b :: rest') ++ [v] = a :: b :: (rest' ++ [v]) := rfl
      have h3 : b :: (rest' ++ v :: l₂) = (b :: rest') ++ v :: l₂ := rfl
      have h4 : b :: (rest' ++ [v]) = (b :: rest') ++ [v] := rfl
      rw [h1, h2, hstep, hstep, h3, h4, propext ih, and_assoc]

private lemma isAdjWalk_splice_closed {N : ℕ} (Adj : Fin N → Fin N → Prop)
    (l₁ mid l₂ : List (Fin N)) (v : Fin N) :
    IsAdjWalk Adj (l₁ ++ v :: mid ++ v :: l₂) ↔
      IsAdjWalk Adj (l₁ ++ v :: l₂) ∧ IsAdjWalk Adj (v :: mid ++ [v]) := by
  rw [isAdjWalk_append_cons Adj (l₁ ++ v :: mid) l₂ v, isAdjWalk_append_cons Adj l₁ l₂ v,
    List.append_assoc, List.cons_append, isAdjWalk_append_cons Adj l₁ (mid ++ [v]) v]
  tauto

private lemma addWalkWt_append_cons {N : ℕ} (W : Fin N → Fin N → ℕ)
    (l₁ l₂ : List (Fin N)) (v : Fin N) :
    addWalkWt W (l₁ ++ v :: l₂) = addWalkWt W (l₁ ++ [v]) + addWalkWt W (v :: l₂) := by
  have hstep : ∀ x y zs, addWalkWt W (x :: y :: zs) = W x y + addWalkWt W (y :: zs) :=
    fun _ _ _ ↦ rfl
  induction l₁ with
  | nil => simp [addWalkWt]
  | cons a rest ih =>
    cases rest with
    | nil => simp [addWalkWt]
    | cons b rest' =>
      have h1 : (a :: b :: rest') ++ v :: l₂ = a :: b :: (rest' ++ v :: l₂) := rfl
      have h2 : (a :: b :: rest') ++ [v] = a :: b :: (rest' ++ [v]) := rfl
      have h3 : b :: (rest' ++ v :: l₂) = (b :: rest') ++ v :: l₂ := rfl
      have h4 : b :: (rest' ++ [v]) = (b :: rest') ++ [v] := rfl
      rw [h1, h2, hstep, hstep, h3, h4, ih, Nat.add_assoc]

private lemma addWalkWt_splice_closed {N : ℕ} (W : Fin N → Fin N → ℕ)
    (l₁ mid l₂ : List (Fin N)) (v : Fin N) :
    addWalkWt W (l₁ ++ v :: mid ++ v :: l₂) =
      addWalkWt W (l₁ ++ v :: l₂) + addWalkWt W (v :: mid ++ [v]) := by
  rw [addWalkWt_append_cons W (l₁ ++ v :: mid) l₂ v, addWalkWt_append_cons W l₁ l₂ v,
    List.append_assoc, List.cons_append, addWalkWt_append_cons W l₁ (mid ++ [v]) v]
  omega

private structure AddCycle (N : ℕ) where
  lenPred : Fin N
  verts : Fin (lenPred.1 + 1) → Fin N
  deriving DecidableEq

private instance instFintypeAddCycle (N : ℕ) : Fintype (AddCycle N) :=
  Fintype.ofEquiv ((lenPred : Fin N) × (Fin (lenPred.1 + 1) → Fin N))
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun c ↦ ⟨c.lenPred, c.verts⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

private def AddCycle.toList {N : ℕ} (c : AddCycle N) : List (Fin N) :=
  (List.ofFn c.verts) ++ [c.verts 0]

private def AddCycle.edgeLen {N : ℕ} (c : AddCycle N) : ℕ :=
  c.lenPred.1 + 1

private def AddCycle.inSet {N : ℕ} (c : AddCycle N) (V : Finset (Fin N)) : Prop :=
  ∀ i : Fin (c.lenPred.1 + 1), c.verts i ∈ V

private def AddCycle.valid {N : ℕ} (Adj : Fin N → Fin N → Prop) (c : AddCycle N) : Prop :=
  IsAdjWalk Adj c.toList

private def AddCycle.wt {N : ℕ} (W : Fin N → Fin N → ℕ) (c : AddCycle N) : ℕ :=
  addWalkWt W c.toList

private lemma list_split_at' {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) :
    l = l.take i ++ l[i] :: l.drop (i + 1) := by
  have h1 : l = l.take i ++ l.drop i := (List.take_append_drop i l).symm
  have h2 : l.drop i = l[i] :: l.drop (i + 1) := List.drop_eq_getElem_cons hi
  rw [h2] at h1
  exact h1

private lemma splice_addCycle {N : ℕ} (Adj : Fin N → Fin N → Prop) (W : Fin N → Fin N → ℕ)
    {V : Finset (Fin N)} {p q : Fin N}
    (w : List (Fin N)) (hw_ne : w ≠ []) (hw_val : IsAdjWalk Adj w)
    (hw_head : w.head hw_ne = p) (hw_last : w.getLast hw_ne = q) (hw_V : w.toFinset = V)
    (c : AddCycle N) (hcV : c.inSet V) (hcVal : c.valid Adj) :
    ∃ (w' : List (Fin N)) (hw'_ne : w' ≠ []),
      IsAdjWalk Adj w' ∧
      w'.length = w.length + c.edgeLen ∧
      w'.head hw'_ne = p ∧
      w'.getLast hw'_ne = q ∧
      w'.toFinset = V ∧
      addWalkWt W w' = addWalkWt W w + c.wt W := by
  classical
  have hv_mem : c.verts 0 ∈ w := by
    have h1 : c.verts 0 ∈ V := hcV 0
    rw [← hw_V, List.mem_toFinset] at h1
    exact h1
  rcases List.append_of_mem hv_mem with ⟨l₁, l₂, hw_eq⟩
  let mid : List (Fin N) := (List.ofFn c.verts).tail
  have hc_list : c.toList = c.verts 0 :: mid ++ [c.verts 0] := by
    dsimp only [AddCycle.toList, mid]
    have hofFn : List.ofFn c.verts = c.verts 0 :: (List.ofFn c.verts).tail := by
      rw [List.ofFn_succ]; rfl
    conv_lhs => rw [hofFn]
  let w' : List (Fin N) := l₁ ++ c.verts 0 :: mid ++ c.verts 0 :: l₂
  have hw'_ne : w' ≠ [] := by
    intro h; have := congrArg List.length h; simp [w'] at this
  refine ⟨w', hw'_ne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isAdjWalk_splice_closed]
    exact ⟨hw_eq ▸ hw_val, hc_list ▸ hcVal⟩
  · have hlen_w : w.length = l₁.length + l₂.length + 1 := by rw [hw_eq]; simp; omega
    have hlen_mid : mid.length = c.lenPred.1 := by simp [mid]
    simp only [w', List.length_append, List.length_cons, hlen_mid, AddCycle.edgeLen]
    omega
  · have h1 : w'.head hw'_ne = w.head hw_ne := by
      cases l₁ with
      | nil =>
        have hw1 : w = c.verts 0 :: l₂ := by simpa using hw_eq
        simp [w', hw1]
      | cons a l₁' =>
        have hw1 : w = a :: (l₁' ++ c.verts 0 :: l₂) := by simpa using hw_eq
        simp [w', hw1]
    exact h1.trans hw_head
  · have h1 : w'.getLast hw'_ne = w.getLast hw_ne := by
      have hne2 : (c.verts 0 :: l₂) ≠ [] := List.cons_ne_nil _ _
      have hA : w'.getLast hw'_ne = (c.verts 0 :: l₂).getLast hne2 :=
        List.getLast_append_of_ne_nil _ hne2
      have hB : w.getLast hw_ne = (c.verts 0 :: l₂).getLast hne2 :=
        (list_getLast_eq_of_eq' hw_eq hw_ne (List.append_ne_nil_of_right_ne_nil l₁ hne2)).trans
          (List.getLast_append_of_ne_nil _ hne2)
      exact hA.trans hB.symm
    exact h1.trans hw_last
  · ext x
    rw [List.mem_toFinset, ← hw_V, List.mem_toFinset]
    constructor
    · intro hx
      simp only [w', List.mem_append, List.mem_cons] at hx
      rcases hx with (h1 | rfl | hmid) | (rfl | h2)
      · rw [hw_eq]; simp [h1]
      · exact hv_mem
      · have hx_ofFn : x ∈ List.ofFn c.verts := List.mem_of_mem_tail hmid
        rw [List.mem_ofFn] at hx_ofFn
        rcases hx_ofFn with ⟨i, rfl⟩
        have hV : c.verts i ∈ V := hcV i
        rw [← hw_V, List.mem_toFinset] at hV
        exact hV
      · exact hv_mem
      · rw [hw_eq]; simp [h2]
    · intro hx
      rw [hw_eq] at hx
      simp only [List.mem_append, List.mem_cons] at hx
      simp only [w', List.mem_append, List.mem_cons]
      rcases hx with h1 | rfl | h2
      · exact Or.inl (Or.inl h1)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h2)
  · have hwt := addWalkWt_splice_closed W l₁ mid l₂ (c.verts 0)
    rw [hwt, ← hw_eq, ← hc_list]
    rfl

private lemma splice_addMultiset {N : ℕ} (Adj : Fin N → Fin N → Prop) (W : Fin N → Fin N → ℕ)
    {V : Finset (Fin N)} {p q : Fin N}
    (cs : Multiset (AddCycle N)) (hcs : ∀ c ∈ cs, c.inSet V ∧ c.valid Adj)
    (w : List (Fin N)) (hw_ne : w ≠ []) (hw_val : IsAdjWalk Adj w)
    (hw_head : w.head hw_ne = p) (hw_last : w.getLast hw_ne = q) (hw_V : w.toFinset = V) :
    ∃ (w' : List (Fin N)) (hw'_ne : w' ≠ []),
      IsAdjWalk Adj w' ∧
      w'.length = w.length + (cs.map AddCycle.edgeLen).sum ∧
      w'.head hw'_ne = p ∧
      w'.getLast hw'_ne = q ∧
      w'.toFinset = V ∧
      addWalkWt W w' = addWalkWt W w + (cs.map (AddCycle.wt W)).sum := by
  induction cs using Multiset.induction_on generalizing w with
  | empty => exact ⟨w, hw_ne, hw_val, by simp, hw_head, hw_last, hw_V, by simp⟩
  | cons c cs ih =>
    have hc := hcs c (Multiset.mem_cons_self c cs)
    have hcs' : ∀ c' ∈ cs, c'.inSet V ∧ c'.valid Adj := fun c' hc' ↦
      hcs c' (Multiset.mem_cons_of_mem hc')
    rcases splice_addCycle Adj W w hw_ne hw_val hw_head hw_last hw_V c hc.1 hc.2 with
      ⟨w₁, hw₁_ne, hval₁, hlen₁, hhead₁, hlast₁, hV₁, hwt₁⟩
    rcases ih hcs' w₁ hw₁_ne hval₁ hhead₁ hlast₁ hV₁ with
      ⟨w₂, hw₂_ne, hval₂, hlen₂, hhead₂, hlast₂, hV₂, hwt₂⟩
    refine ⟨w₂, hw₂_ne, hval₂, ?_, hhead₂, hlast₂, hV₂, ?_⟩
    · simp only [Multiset.map_cons, Multiset.sum_cons]; omega
    · simp only [Multiset.map_cons, Multiset.sum_cons, hwt₂, hwt₁]; omega

private lemma addWalk_skeleton_decomp {N : ℕ} (Adj : Fin N → Fin N → Prop) (W : Fin N → Fin N → ℕ)
    {V : Finset (Fin N)} {p q : Fin N} :
    ∀ (L : ℕ) (w : List (Fin N)) (hw_ne : w ≠ []),
      w.length = L → IsAdjWalk Adj w → w.head hw_ne = p → w.getLast hw_ne = q →
      w.toFinset = V →
      ∃ (skel : List (Fin N)) (hskel_ne : skel ≠ []) (cs : Multiset (AddCycle N)),
        IsAdjWalk Adj skel ∧
        skel.length < (N + 3) * (N + 1) ∧
        skel.head hskel_ne = p ∧
        skel.getLast hskel_ne = q ∧
        skel.toFinset = V ∧
        (∀ c ∈ cs, c.inSet V ∧ c.valid Adj) ∧
        w.length = skel.length + (cs.map AddCycle.edgeLen).sum ∧
        addWalkWt W w = addWalkWt W skel + (cs.map (AddCycle.wt W)).sum := by
  classical
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro w hw_ne hL hw_val hw_head hw_last hw_V
    by_cases hshort : w.length < (N + 3) * (N + 1)
    · exact ⟨w, hw_ne, 0, hw_val, hshort, hw_head, hw_last, hw_V, by simp, by simp, by simp⟩
    · have hlong : (N + 3) * (N + 1) ≤ w.length := Nat.le_of_not_lt hshort
      have hidx : ∀ v : {v : Fin N // v ∈ V}, ∃ idx : ℕ, ∃ h : idx < w.length, w[idx] = v.1 := by
        intro ⟨v, hv⟩
        rw [← hw_V, List.mem_toFinset] at hv
        exact List.mem_iff_getElem.mp hv
      choose idx hidx_lt hidx_eq using hidx
      let F : Finset ℕ := insert 0 (insert (w.length - 1) (Finset.univ.image idx))
      have hF_card : F.card ≤ N + 2 := by
        have h1 : (Finset.univ.image idx).card ≤ Fintype.card {v : Fin N // v ∈ V} :=
          le_trans Finset.card_image_le (by simp)
        have h2 : Fintype.card {v : Fin N // v ∈ V} ≤ N := by
          simpa using Fintype.card_subtype_le (fun v : Fin N ↦ v ∈ V)
        have h3 : F.card ≤ (Finset.univ.image idx).card + 2 := by
          calc F.card ≤ (insert (w.length - 1) (Finset.univ.image idx)).card + 1 :=
                Finset.card_insert_le _ _
            _ ≤ ((Finset.univ.image idx).card + 1) + 1 :=
                Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ = (Finset.univ.image idx).card + 2 := by omega
        omega
      have hblock : ∃ b : Fin (N + 3), ∀ r : Fin (N + 1), b.1 * (N + 1) + r.1 ∉ F := by
        by_contra hall
        push Not at hall
        choose r hr using hall
        have hinj : Function.Injective (fun b : Fin (N + 3) ↦ b.1 * (N + 1) + (r b).1) := by
          intro b₁ b₂ heq
          have hdiv := congrArg (fun n ↦ n / (N + 1)) heq
          have h1 : (b₁.1 * (N + 1) + (r b₁).1) / (N + 1) = b₁.1 := by
            rw [mul_comm _ (N + 1), Nat.mul_add_div (Nat.succ_pos N),
              Nat.div_eq_of_lt (r b₁).2, add_zero]
          have h2 : (b₂.1 * (N + 1) + (r b₂).1) / (N + 1) = b₂.1 := by
            rw [mul_comm _ (N + 1), Nat.mul_add_div (Nat.succ_pos N),
              Nat.div_eq_of_lt (r b₂).2, add_zero]
          exact Fin.ext (by rw [← h1, ← h2, hdiv])
        have hle : N + 3 ≤ F.card := by
          calc N + 3 = (Finset.univ : Finset (Fin (N + 3))).card := by simp
            _ = ((Finset.univ : Finset (Fin (N + 3))).image
                  (fun b ↦ b.1 * (N + 1) + (r b).1)).card :=
                (Finset.card_image_of_injective _ hinj).symm
            _ ≤ F.card := Finset.card_le_card fun n hn ↦ by
                rcases Finset.mem_image.mp hn with ⟨b, _, rfl⟩
                exact hr b
        omega
      rcases hblock with ⟨b, hb⟩
      have hblt : ∀ r : Fin (N + 1), b.1 * (N + 1) + r.1 < w.length := by
        intro r
        have h1 : b.1 * (N + 1) + r.1 < (b.1 + 1) * (N + 1) := by
          rw [Nat.add_mul, one_mul]; omega
        have h2 : (b.1 + 1) * (N + 1) ≤ (N + 3) * (N + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        exact lt_of_lt_of_le h1 (le_trans h2 hlong)
      have hcard_lt : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by simp
      rcases Fintype.exists_ne_map_eq_of_card_lt
        (fun r : Fin (N + 1) ↦ w[b.1 * (N + 1) + r.1]'(hblt r)) hcard_lt with
        ⟨r₁, r₂, hrne, hreq⟩
      have hord : ∃ r_a r_b : Fin (N + 1), r_a.1 < r_b.1 ∧
          w[b.1 * (N + 1) + r_a.1]'(hblt r_a) = w[b.1 * (N + 1) + r_b.1]'(hblt r_b) := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hrne) with hlt | hgt
        · exact ⟨r₁, r₂, hlt, hreq⟩
        · exact ⟨r₂, r₁, hgt, hreq.symm⟩
      rcases hord with ⟨r_a, r_b, hrab, hveq⟩
      let i : ℕ := b.1 * (N + 1) + r_a.1
      let j : ℕ := b.1 * (N + 1) + r_b.1
      have hi_lt : i < w.length := hblt r_a
      have hj_lt : j < w.length := hblt r_b
      have hij : i < j := by dsimp only [i, j]; omega
      have hji_le : j - i ≤ N := by dsimp only [i, j]; omega
      have hi_pos : 0 < i := by
        by_contra h0
        have hi0 : i = 0 := by omega
        exact hb r_a (by change i ∈ F; rw [hi0]; exact Finset.mem_insert_self 0 _)
      have hj_lt_last : j < w.length - 1 := by
        by_contra hge
        have hjlast : j = w.length - 1 := by omega
        exact hb r_b (by
          change j ∈ F; rw [hjlast]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      let v : Fin N := w[i]'hi_lt
      let l₁ : List (Fin N) := w.take i
      let mid : List (Fin N) := (w.drop (i + 1)).take (j - i - 1)
      let l₂ : List (Fin N) := w.drop (j + 1)
      have hw_split : w = l₁ ++ v :: mid ++ v :: l₂ := by
        have h1 := list_split_at' w hi_lt
        have hdrop_len : j - i - 1 < (w.drop (i + 1)).length := by simp; omega
        have h2 := list_split_at' (w.drop (i + 1)) hdrop_len
        have hget : (w.drop (i + 1))[j - i - 1]'hdrop_len = v := by
          rw [List.getElem_drop]
          have hidx_eq' : i + 1 + (j - i - 1) = j := by omega
          simp only [hidx_eq']
          exact hveq.symm
        have hdrop2 : (w.drop (i + 1)).drop (j - i - 1 + 1) = l₂ := by
          rw [List.drop_drop]; dsimp only [l₂]; congr 1; omega
        rw [hget, hdrop2] at h2
        rw [h2] at h1
        simpa [l₁, mid, List.append_assoc] using h1
      let c : AddCycle N :=
        { lenPred := ⟨j - i - 1, by omega⟩
          verts := fun t ↦ w[i + t.1]'(by have ht := t.2; dsimp only at ht; omega) }
      have hc_edge : c.edgeLen = j - i := by dsimp only [AddCycle.edgeLen, c]; omega
      have hc_list : c.toList = v :: mid ++ [v] := by
        dsimp only [AddCycle.toList]
        have hfirst : c.verts 0 = v := by dsimp only [c, v]; simp
        rw [hfirst]
        congr 1
        apply List.ext_getElem
        · simp [c, mid]; omega
        · intro t ht1 ht2
          cases t with
          | zero => simp [c, v]
          | succ t' =>
            simp only [List.getElem_ofFn, List.getElem_cons_succ, mid, List.getElem_take,
              List.getElem_drop, c]
            congr 1; omega
      have hc_inV : c.inSet V := by
        intro t; rw [← hw_V, List.mem_toFinset]; exact List.getElem_mem _
      let w' : List (Fin N) := l₁ ++ v :: l₂
      have hw'_ne : w' ≠ [] := by
        intro h; have := congrArg List.length h; simp [w'] at this
      have hval_both : IsAdjWalk Adj w' ∧ c.valid Adj := by
        dsimp only [AddCycle.valid]
        rw [hc_list]
        exact (isAdjWalk_splice_closed Adj l₁ mid l₂ v).mp (hw_split ▸ hw_val)
      have hl₁_len : l₁.length = i := by simp [l₁]; omega
      have hl₂_len : l₂.length = w.length - (j + 1) := by simp [l₂]
      have hw'_len : w'.length = w.length - (j - i) := by
        simp only [w', List.length_append, List.length_cons, hl₁_len, hl₂_len]; omega
      have hw'_head : w'.head hw'_ne = p := by
        rw [← hw_head]
        have hl₁_ne : l₁ ≠ [] := by
          intro h; have := congrArg List.length h; simp [hl₁_len] at this; omega
        have h1 : w'.head hw'_ne = l₁.head hl₁_ne := List.head_append_of_ne_nil hl₁_ne
        have h2 : w.head hw_ne = l₁.head hl₁_ne := by
          have hw_eq' : w = l₁ ++ (v :: mid ++ v :: l₂) := by rw [hw_split, List.append_assoc]
          exact (list_head_eq_of_eq' hw_eq' hw_ne
            (List.append_ne_nil_of_left_ne_nil hl₁_ne _)).trans (List.head_append_of_ne_nil hl₁_ne)
        rw [h1, h2]
      have hw'_last : w'.getLast hw'_ne = q := by
        rw [← hw_last]
        have hl₂_ne : l₂ ≠ [] := by
          intro h; have := congrArg List.length h; simp [hl₂_len] at this; omega
        have h1 : w'.getLast hw'_ne = l₂.getLast hl₂_ne := by
          have hw'_eq' : w' = (l₁ ++ [v]) ++ l₂ := by simp [w']
          exact (list_getLast_eq_of_eq' hw'_eq' hw'_ne
            (List.append_ne_nil_of_right_ne_nil _ hl₂_ne)).trans
            (List.getLast_append_of_ne_nil _ hl₂_ne)
        have h2 : w.getLast hw_ne = l₂.getLast hl₂_ne := by
          have hw_eq' : w = (l₁ ++ v :: mid ++ [v]) ++ l₂ := by
            rw [hw_split]; simp [List.append_assoc]
          exact (list_getLast_eq_of_eq' hw_eq' hw_ne
            (List.append_ne_nil_of_right_ne_nil _ hl₂_ne)).trans
            (List.getLast_append_of_ne_nil _ hl₂_ne)
        rw [h1, h2]
      have hw'_V : w'.toFinset = V := by
        ext x
        rw [List.mem_toFinset]
        constructor
        · intro hx
          rw [← hw_V, List.mem_toFinset, hw_split]
          simp only [w', List.mem_append, List.mem_cons] at hx ⊢
          rcases hx with h1 | rfl | h2
          · exact Or.inl (Or.inl h1)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr h2)
        · intro hx
          let t := idx ⟨x, hx⟩
          have ht_lt : t < w.length := hidx_lt ⟨x, hx⟩
          have ht_eq : w[t]'ht_lt = x := hidx_eq ⟨x, hx⟩
          have ht_not_in : ¬ (i ≤ t ∧ t ≤ j) := by
            rintro ⟨h1, h2⟩
            have hmemF : t ∈ F :=
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem idx (Finset.mem_univ _)))
            have hr_lt : t - b.1 * (N + 1) < N + 1 := by dsimp only [i, j] at h1 h2; omega
            have hteq : b.1 * (N + 1) + (t - b.1 * (N + 1)) = t := by dsimp only [i] at h1; omega
            exact hb ⟨t - b.1 * (N + 1), hr_lt⟩ (by simpa [hteq] using hmemF)
          by_cases hti : t < i
          · have hmem : w[t]'ht_lt ∈ l₁ := by
              rw [List.mem_iff_getElem]
              exact ⟨t, by rw [hl₁_len]; exact hti, by simp [l₁]⟩
            rw [ht_eq] at hmem; simp [w', hmem]
          · have htj : j < t := by omega
            have hmem : w[t]'ht_lt ∈ l₂ := by
              rw [List.mem_iff_getElem]
              refine ⟨t - (j + 1), by rw [hl₂_len]; omega, ?_⟩
              simp only [l₂, List.getElem_drop]; congr 1; omega
            rw [ht_eq] at hmem; simp [w', hmem]
      have hwt_split : addWalkWt W w = addWalkWt W w' + c.wt W := by
        dsimp only [AddCycle.wt]; rw [hc_list]
        conv_lhs => rw [hw_split]
        exact addWalkWt_splice_closed W l₁ mid l₂ v
      have hw'_lt : w'.length < L := by rw [hw'_len, ← hL]; omega
      rcases ih w'.length hw'_lt w' hw'_ne rfl hval_both.1 hw'_head hw'_last hw'_V with
        ⟨skel, hskel_ne, cs, hskel_val, hskel_short, hskel_head, hskel_last, hskel_V,
          hcs_V, hlen', hwt'⟩
      refine ⟨skel, hskel_ne, c ::ₘ cs, hskel_val, hskel_short, hskel_head, hskel_last, hskel_V,
        ?_, ?_, ?_⟩
      · intro c' hc'
        rcases Multiset.mem_cons.mp hc' with rfl | hmem
        · exact ⟨hc_inV, hval_both.2⟩
        · exact hcs_V c' hmem
      · simp only [Multiset.map_cons, Multiset.sum_cons, hc_edge]; omega
      · simp only [Multiset.map_cons, Multiset.sum_cons, hwt_split, hwt']; omega

private noncomputable def adjWalkSet {N : ℕ} (Adj : Fin N → Fin N → Prop) (m : ℕ) (x : Fin N) :
    Finset (Fin (m + 1) → Fin N) := by
  classical
  exact Finset.univ.filter (fun f : Fin (m + 1) → Fin N ↦ f 0 = x ∧ IsAdjWalk Adj (List.ofFn f))

private lemma mem_adjWalkSet {N : ℕ} {Adj : Fin N → Fin N → Prop} {m : ℕ} {x : Fin N}
    {f : Fin (m + 1) → Fin N} :
    f ∈ adjWalkSet Adj m x ↔ f 0 = x ∧ IsAdjWalk Adj (List.ofFn f) := by
  classical
  simp [adjWalkSet]

private lemma adjWalk_nonempty {N : ℕ} (Adj : Fin N → Fin N → Prop)
    (hOut : ∀ u : Fin N, ∃ v : Fin N, Adj u v) (m : ℕ) (x : Fin N) :
    (adjWalkSet Adj m x).Nonempty := by
  choose nxt hnxt using hOut
  refine ⟨fun i ↦ Nat.iterate nxt i.1 x, mem_adjWalkSet.mpr ⟨rfl, ?_⟩⟩
  induction m generalizing x with
  | zero => simp [IsAdjWalk]
  | succ m ihm =>
    rw [List.ofFn_succ]
    have htail : List.ofFn (fun i : Fin (m + 1) ↦ Nat.iterate nxt i.succ.1 x) =
        List.ofFn (fun i : Fin (m + 1) ↦ Nat.iterate nxt i.1 (nxt x)) := rfl
    rw [htail, List.ofFn_succ]
    exact ⟨hnxt x, by simpa [List.ofFn_succ] using ihm (nxt x)⟩

/-- Characterization of `maxWalk` as the maximum weight over valid walks of length `t`. -/
private lemma maxWalk_eq_sup_walks {N : ℕ} (Adj : Fin N → Fin N → Prop)
    (hOut : ∀ u : Fin N, ∃ v : Fin N, Adj u v) (W : Fin N → Fin N → ℕ) (init : Fin N → ℕ)
    (u : Fin N) (t : ℕ) :
    maxWalk Adj W init u t =
      (adjWalkSet Adj t u).sup (fun f ↦ addWalkWt W (List.ofFn f) + init (f (Fin.last t))) := by
  classical
  induction t generalizing u with
  | zero =>
    apply le_antisymm
    · have hf0 : (fun _ : Fin 1 ↦ u) ∈ adjWalkSet Adj 0 u :=
        mem_adjWalkSet.mpr ⟨rfl, by simp [IsAdjWalk]⟩
      have hle := Finset.le_sup
        (f := fun f : Fin 1 → Fin N ↦ addWalkWt W (List.ofFn f) + init (f (Fin.last 0))) hf0
      simpa [maxWalk, addWalkWt] using hle
    · refine Finset.sup_le fun f hf ↦ ?_
      have hf0 : f 0 = u := (mem_adjWalkSet.mp hf).1
      simp [maxWalk, addWalkWt, hf0]
  | succ t ih =>
    apply le_antisymm
    · rw [maxWalk]
      refine Finset.sup_le fun v hv ↦ ?_
      have hadj : Adj u v := (Finset.mem_filter.mp hv).2
      rw [ih v]
      rcases Finset.exists_mem_eq_sup _ (adjWalk_nonempty Adj hOut t v)
        (fun g : Fin (t + 1) → Fin N ↦ addWalkWt W (List.ofFn g) + init (g (Fin.last t))) with
        ⟨g, hg, hsup⟩
      rw [hsup]
      let f : Fin (t + 2) → Fin N := Fin.cons u g
      have hf_mem : f ∈ adjWalkSet Adj (t + 1) u := by
        have hg' := mem_adjWalkSet.mp hg
        refine mem_adjWalkSet.mpr ⟨rfl, ?_⟩
        rw [List.ofFn_succ]
        have htail : List.ofFn (fun i : Fin (t + 1) ↦ f i.succ) = List.ofFn g := rfl
        rw [htail]
        have hlistg : List.ofFn g = v :: (List.ofFn g).tail := by
          rw [List.ofFn_succ, hg'.1]; rfl
        rw [hlistg]
        exact ⟨hadj, hlistg ▸ hg'.2⟩
      have hwt : W u v + (addWalkWt W (List.ofFn g) + init (g (Fin.last t))) =
          addWalkWt W (List.ofFn f) + init (f (Fin.last (t + 1))) := by
        have hg0 : g 0 = v := (mem_adjWalkSet.mp hg).1
        have hlistf : List.ofFn f = u :: List.ofFn g := by simp [f, List.ofFn_succ]
        have hlistg : List.ofFn g = v :: (List.ofFn g).tail := by
          rw [List.ofFn_succ, hg0]; rfl
        rw [hlistf, hlistg, addWalkWt]
        have hlastf : f (Fin.last (t + 1)) = g (Fin.last t) := rfl
        rw [hlastf, ← hlistg, Nat.add_assoc]
      rw [hwt]
      exact Finset.le_sup (f := fun f ↦ addWalkWt W (List.ofFn f) + init (f (Fin.last (t + 1))))
        hf_mem
    · refine Finset.sup_le fun f hf ↦ ?_
      have hf' := mem_adjWalkSet.mp hf
      let v : Fin N := f 1
      let g : Fin (t + 1) → Fin N := fun i ↦ f i.succ
      have hlistf : List.ofFn f = u :: v :: (List.ofFn g).tail := by
        rw [List.ofFn_succ, hf'.1]
        have htail : List.ofFn (fun i : Fin (t + 1) ↦ f i.succ) = List.ofFn g := rfl
        rw [htail, List.ofFn_succ]; rfl
      have hlistg : List.ofFn g = v :: (List.ofFn g).tail := by rw [List.ofFn_succ]; rfl
      have hval_pair : Adj u v ∧ IsAdjWalk Adj (List.ofFn g) := by
        have h1 := hf'.2
        rw [hlistf] at h1
        exact ⟨h1.1, hlistg.symm ▸ h1.2⟩
      have hwt : addWalkWt W (List.ofFn f) + init (f (Fin.last (t + 1))) =
          W u v + (addWalkWt W (List.ofFn g) + init (g (Fin.last t))) := by
        rw [hlistf, addWalkWt, ← hlistg, Nat.add_assoc]; rfl
      rw [hwt, maxWalk]
      have hle_v : W u v + (addWalkWt W (List.ofFn g) + init (g (Fin.last t))) ≤
          W u v + maxWalk Adj W init v t := by
        apply Nat.add_le_add_left
        rw [ih v]
        exact Finset.le_sup
          (f := fun g ↦ addWalkWt W (List.ofFn g) + init (g (Fin.last t)))
          (mem_adjWalkSet.mpr ⟨rfl, hval_pair.2⟩)
      exact le_trans hle_v (Finset.le_sup
        (f := fun v' ↦ W u v' + maxWalk Adj W init v' t)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hval_pair.1⟩))

/-- Characterization of `minWalk` as the minimum weight over valid walks of length `t`. -/
private lemma minWalk_eq_inf_walks {N : ℕ} (Adj : Fin N → Fin N → Prop)
    (hOut : ∀ u : Fin N, ∃ v : Fin N, Adj u v) (W : Fin N → Fin N → ℕ) (init : Fin N → ℕ)
    (u : Fin N) (t : ℕ) :
    ∃ hne : (adjWalkSet Adj t u).Nonempty,
      minWalk Adj hOut W init u t =
        (adjWalkSet Adj t u).inf' hne
          (fun f ↦ addWalkWt W (List.ofFn f) + init (f (Fin.last t))) := by
  classical
  refine ⟨adjWalk_nonempty Adj hOut t u, ?_⟩
  induction t generalizing u with
  | zero =>
    apply le_antisymm
    · refine Finset.le_inf' _ _ fun f hf ↦ ?_
      have hf0 : f 0 = u := (mem_adjWalkSet.mp hf).1
      simp [minWalk, addWalkWt, hf0]
    · have hf0 : (fun _ : Fin 1 ↦ u) ∈ adjWalkSet Adj 0 u :=
        mem_adjWalkSet.mpr ⟨rfl, by simp [IsAdjWalk]⟩
      have hle := Finset.inf'_le
        (f := fun f : Fin 1 → Fin N ↦ addWalkWt W (List.ofFn f) + init (f (Fin.last 0))) hf0
      rw [minWalk]
      exact le_trans hle (by simp [addWalkWt])
  | succ t ih =>
    apply le_antisymm
    · refine Finset.le_inf' _ _ fun f hf ↦ ?_
      have hf' := mem_adjWalkSet.mp hf
      let v : Fin N := f 1
      let g : Fin (t + 1) → Fin N := fun i ↦ f i.succ
      have hlistf : List.ofFn f = u :: v :: (List.ofFn g).tail := by
        rw [List.ofFn_succ, hf'.1]
        have htail : List.ofFn (fun i : Fin (t + 1) ↦ f i.succ) = List.ofFn g := rfl
        rw [htail, List.ofFn_succ]; rfl
      have hlistg : List.ofFn g = v :: (List.ofFn g).tail := by rw [List.ofFn_succ]; rfl
      have hval_pair : Adj u v ∧ IsAdjWalk Adj (List.ofFn g) := by
        have h1 := hf'.2
        rw [hlistf] at h1
        exact ⟨h1.1, hlistg.symm ▸ h1.2⟩
      have hwt : addWalkWt W (List.ofFn f) + init (f (Fin.last (t + 1))) =
          W u v + (addWalkWt W (List.ofFn g) + init (g (Fin.last t))) := by
        rw [hlistf, addWalkWt, ← hlistg, Nat.add_assoc]; rfl
      rw [hwt, minWalk]
      have hle1 :
          minWalk Adj hOut W init v t ≤ addWalkWt W (List.ofFn g) + init (g (Fin.last t)) := by
        rw [ih v]
        exact Finset.inf'_le
          (f := fun g ↦ addWalkWt W (List.ofFn g) + init (g (Fin.last t)))
          (mem_adjWalkSet.mpr ⟨rfl, hval_pair.2⟩)
      have hle2 := Finset.inf'_le
        (f := fun v' ↦ W u v' + minWalk Adj hOut W init v' t)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hval_pair.1⟩)
      exact le_trans hle2 (Nat.add_le_add_left hle1 _)
    · rw [minWalk]
      refine Finset.le_inf' _ _ fun v hv ↦ ?_
      have hadj : Adj u v := (Finset.mem_filter.mp hv).2
      rw [ih v]
      rcases Finset.exists_mem_eq_inf' (adjWalk_nonempty Adj hOut t v)
        (fun g : Fin (t + 1) → Fin N ↦ addWalkWt W (List.ofFn g) + init (g (Fin.last t))) with
        ⟨g, hg, hinf⟩
      rw [hinf]
      let f : Fin (t + 2) → Fin N := Fin.cons u g
      have hf_mem : f ∈ adjWalkSet Adj (t + 1) u := by
        have hg' := mem_adjWalkSet.mp hg
        refine mem_adjWalkSet.mpr ⟨rfl, ?_⟩
        rw [List.ofFn_succ]
        have htail : List.ofFn (fun i : Fin (t + 1) ↦ f i.succ) = List.ofFn g := rfl
        rw [htail]
        have hlistg : List.ofFn g = v :: (List.ofFn g).tail := by
          rw [List.ofFn_succ, hg'.1]; rfl
        rw [hlistg]
        exact ⟨hadj, hlistg ▸ hg'.2⟩
      have hwt : W u v + (addWalkWt W (List.ofFn g) + init (g (Fin.last t))) =
          addWalkWt W (List.ofFn f) + init (f (Fin.last (t + 1))) := by
        have hg0 : g 0 = v := (mem_adjWalkSet.mp hg).1
        have hlistf : List.ofFn f = u :: List.ofFn g := by simp [f, List.ofFn_succ]
        have hlistg : List.ofFn g = v :: (List.ofFn g).tail := by
          rw [List.ofFn_succ, hg0]; rfl
        rw [hlistf, hlistg, addWalkWt]
        have hlastf : f (Fin.last (t + 1)) = g (Fin.last t) := rfl
        rw [hlastf, ← hlistg, Nat.add_assoc]
      rw [hwt]
      exact Finset.inf'_le
        (f := fun f ↦ addWalkWt W (List.ofFn f) + init (f (Fin.last (t + 1)))) hf_mem

/-- The pointwise maximum of a nonempty finite family of affine functions `m ↦ a i * m + b i`
is eventually equal to one of them. -/
theorem sup_affine_eventually_affine {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a b : ι → ℕ) :
    ∃ (M₀ : ℕ) (i₀ : ι), i₀ ∈ s ∧
      ∀ m : ℕ, M₀ ≤ m → s.sup (fun i ↦ a i * m + b i) = a i₀ * m + b i₀ := by
  classical
  let aMax : ℕ := s.sup a
  let sTop : Finset ι := s.filter (fun i ↦ a i = aMax)
  have hsTop_ne : sTop.Nonempty := by
    rcases Finset.exists_mem_eq_sup s hs a with ⟨i, hi, heq⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, heq.symm⟩⟩
  rcases Finset.exists_mem_eq_sup sTop hsTop_ne b with ⟨i₀, hi₀, hbmax⟩
  have hi₀_s : i₀ ∈ s := (Finset.mem_filter.mp hi₀).1
  have hai₀ : a i₀ = aMax := (Finset.mem_filter.mp hi₀).2
  let M₀ : ℕ := s.sup b + 1
  refine ⟨M₀, i₀, hi₀_s, fun m hm ↦ ?_⟩
  apply le_antisymm
  · refine Finset.sup_le fun i hi ↦ ?_
    have hai_le : a i ≤ aMax := Finset.le_sup (f := a) hi
    by_cases heq : a i = aMax
    · have hi_top : i ∈ sTop := Finset.mem_filter.mpr ⟨hi, heq⟩
      have hbi : b i ≤ b i₀ := by rw [← hbmax]; exact Finset.le_sup (f := b) hi_top
      rw [heq, hai₀]; omega
    · have hlt : a i + 1 ≤ aMax := by omega
      have hbi : b i < M₀ := Nat.lt_succ_of_le (Finset.le_sup (f := b) hi)
      calc a i * m + b i ≤ a i * m + m := by omega
        _ = (a i + 1) * m := by rw [Nat.add_mul, one_mul]
        _ ≤ aMax * m := Nat.mul_le_mul_right m hlt
        _ = a i₀ * m := by rw [hai₀]
        _ ≤ a i₀ * m + b i₀ := Nat.le_add_right _ _
  · exact Finset.le_sup (f := fun i ↦ a i * m + b i) hi₀_s

/-- The pointwise minimum of a nonempty finite family of affine functions `m ↦ a i * m + b i`
is eventually equal to one of them. -/
theorem inf_affine_eventually_affine {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a b : ι → ℕ) :
    ∃ (M₀ : ℕ) (i₀ : ι), i₀ ∈ s ∧
      ∀ m : ℕ, M₀ ≤ m → s.inf' hs (fun i ↦ a i * m + b i) = a i₀ * m + b i₀ := by
  classical
  let aMin : ℕ := s.inf' hs a
  let sBot : Finset ι := s.filter (fun i ↦ a i = aMin)
  have hsBot_ne : sBot.Nonempty := by
    rcases Finset.exists_mem_eq_inf' hs a with ⟨i, hi, heq⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, heq.symm⟩⟩
  rcases Finset.exists_mem_eq_inf' hsBot_ne b with ⟨i₀, hi₀, hbmin⟩
  have hi₀_s : i₀ ∈ s := (Finset.mem_filter.mp hi₀).1
  have hai₀ : a i₀ = aMin := (Finset.mem_filter.mp hi₀).2
  let M₀ : ℕ := b i₀ + 1
  refine ⟨M₀, i₀, hi₀_s, fun m hm ↦ ?_⟩
  apply le_antisymm
  · exact Finset.inf'_le (f := fun i ↦ a i * m + b i) hi₀_s
  · refine Finset.le_inf' hs _ fun i hi ↦ ?_
    have hai_ge : aMin ≤ a i := Finset.inf'_le (f := a) hi
    by_cases heq : a i = aMin
    · have hi_bot : i ∈ sBot := Finset.mem_filter.mpr ⟨hi, heq⟩
      have hbi : b i₀ ≤ b i := by rw [← hbmin]; exact Finset.inf'_le (f := b) hi_bot
      rw [heq, hai₀]; omega
    · have hlt : aMin + 1 ≤ a i := by omega
      calc a i₀ * m + b i₀ ≤ aMin * m + m := by rw [hai₀]; omega
        _ = (aMin + 1) * m := by rw [Nat.add_mul, one_mul]
        _ ≤ a i * m := Nat.mul_le_mul_right m hlt
        _ ≤ a i * m + b i := Nat.le_add_right _ _

private lemma ofFn_ne_nil {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) : List.ofFn f ≠ [] := by
  intro h; have := congrArg List.length h; simp at this

private lemma ofFn_head_eq {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) :
    (List.ofFn f).head (ofFn_ne_nil f) = f 0 := by
  rw [List.head_eq_getElem_zero, List.getElem_ofFn]; rfl

private lemma ofFn_getLast_eq {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) :
    (List.ofFn f).getLast (ofFn_ne_nil f) = f (Fin.last n) := by
  rw [List.getLast_eq_getElem, List.getElem_ofFn]
  congr 1; apply Fin.ext; simp [Fin.last]

private noncomputable def walkSet {N : ℕ} (Adj : Fin N → Fin N → Prop)
    (u : Fin N) (V : Finset (Fin N)) (t : ℕ) : Finset (Fin (t + 1) → Fin N) := by
  classical
  exact Finset.univ.filter (fun f : Fin (t + 1) → Fin N ↦
    f 0 = u ∧ IsAdjWalk Adj (List.ofFn f) ∧ (List.ofFn f).toFinset = V)

private noncomputable def cycSet {N : ℕ} (Adj : Fin N → Fin N → Prop)
    (V : Finset (Fin N)) : Finset (AddCycle N) := by
  classical
  exact Finset.univ.filter (fun c : AddCycle N ↦ c.inSet V ∧ c.valid Adj)

private lemma addWalk_peel {N : ℕ} (Adj : Fin N → Fin N → Prop) (W : Fin N → Fin N → ℕ)
    (u : Fin N) (V : Finset (Fin N)) (t : ℕ)
    (ht : (N + 3) * (N + 1) + Fintype.card (AddCycle N) * N.factorial ≤ t)
    {f : Fin (t + N.factorial + 1) → Fin N} (hf : f ∈ walkSet Adj u V (t + N.factorial)) :
    ∃ g ∈ walkSet Adj u V t, ∃ c₀ ∈ cycSet Adj V,
      f (Fin.last (t + N.factorial)) = g (Fin.last t) ∧
      addWalkWt W (List.ofFn f) =
        addWalkWt W (List.ofFn g) + (N.factorial / c₀.edgeLen) * c₀.wt W := by
  classical
  let P : ℕ := N.factorial
  have hP_pos : 1 ≤ P := Nat.factorial_pos N
  let C_all : ℕ := Fintype.card (AddCycle N)
  have hdivP : ∀ c : AddCycle N, c.edgeLen ∣ P := fun c ↦
    Nat.dvd_factorial (Nat.succ_pos _) (by dsimp only [AddCycle.edgeLen]; omega)
  have hfm := (Finset.mem_filter.mp hf).2
  let w : List (Fin N) := List.ofFn f
  have hw_ne : w ≠ [] := ofFn_ne_nil f
  have hw_head : w.head hw_ne = u := (ofFn_head_eq f).trans hfm.1
  have hw_last : w.getLast hw_ne = f (Fin.last (t + P)) := ofFn_getLast_eq f
  rcases addWalk_skeleton_decomp Adj W w.length w hw_ne rfl hfm.2.1 hw_head hw_last hfm.2.2 with
    ⟨skel, hskel_ne, cs, hskel_val, hskel_short, hskel_head, hskel_last, hskel_V, hcs_V,
      hlen_eq, hwt_eq⟩
  have hw_len : w.length = t + P + 1 := by simp [w, P]
  have hsum_ge : C_all * P + 1 ≤ (cs.map AddCycle.edgeLen).sum := by
    dsimp only [C_all, P] at *; omega
  have hsum_count : (cs.map AddCycle.edgeLen).sum =
      ∑ c : AddCycle N, cs.count c * c.edgeLen := by
    clear hsum_ge hlen_eq hwt_eq hcs_V
    induction cs using Multiset.induction_on with
    | empty => simp
    | cons c cs ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ih]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)]
      conv_rhs =>
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c),
          Multiset.count_cons_self, Nat.add_mul, one_mul,
          Nat.add_comm (cs.count c * c.edgeLen) c.edgeLen, Nat.add_assoc]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun c' hc' ↦ ?_
      rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hc')]
  have hex_c : ∃ c₀ : AddCycle N, P ≤ cs.count c₀ * c₀.edgeLen := by
    by_contra hall
    push Not at hall
    have hsum_le : (∑ c : AddCycle N, cs.count c * c.edgeLen) ≤ C_all * P := by
      calc ∑ c : AddCycle N, cs.count c * c.edgeLen
          ≤ ∑ _c : AddCycle N, P := Finset.sum_le_sum fun c _ ↦ le_of_lt (hall c)
        _ = C_all * P := by simp [C_all]
    omega
  rcases hex_c with ⟨c₀, hc₀_ge⟩
  let mult : ℕ := P / c₀.edgeLen
  have hmult_mul : mult * c₀.edgeLen = P := Nat.div_mul_cancel (hdivP c₀)
  have hmult_le : mult ≤ cs.count c₀ := by
    have h1 : mult * c₀.edgeLen ≤ cs.count c₀ * c₀.edgeLen := by rw [hmult_mul]; exact hc₀_ge
    exact Nat.le_of_mul_le_mul_right h1 (Nat.succ_pos _)
  have hmult_pos : 0 < mult := by
    by_contra h0
    have hm0 : mult = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0, zero_mul] at hmult_mul; omega
  have hc₀_mem : c₀ ∈ cs := Multiset.count_pos.mp (by omega)
  have hc₀_V := hcs_V c₀ hc₀_mem
  have hrep_le : Multiset.replicate mult c₀ ≤ cs :=
    Multiset.le_iff_count.mpr fun c ↦ by
      by_cases hcc : c = c₀
      · subst hcc; simp [hmult_le]
      · simp only [Multiset.count_replicate, Ne.symm hcc, ↓reduceIte, Nat.zero_le]
  let cs' : Multiset (AddCycle N) := cs - Multiset.replicate mult c₀
  have hcs_eq : cs = Multiset.replicate mult c₀ + cs' := by
    ext c; rw [Multiset.count_add, Multiset.count_sub]
    have := Multiset.le_iff_count.mp hrep_le c; omega
  have hcs'_V : ∀ c ∈ cs', c.inSet V ∧ c.valid Adj := fun c hc ↦
    hcs_V c (Multiset.mem_of_le (Multiset.sub_le_self _ _) hc)
  rcases splice_addMultiset Adj W cs' hcs'_V skel hskel_ne hskel_val hskel_head hskel_last hskel_V
    with ⟨w', hw'_ne, hval', hlen', hhead', hlast', hV', hwt'⟩
  have hlen_w' : w'.length = t + 1 := by
    have hsum_split : (cs.map AddCycle.edgeLen).sum = P + (cs'.map AddCycle.edgeLen).sum := by
      rw [hcs_eq, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
        Multiset.sum_replicate, smul_eq_mul, hmult_mul]
    omega
  let g : Fin (t + 1) → Fin N := fun i ↦ w'[i.1]'(by rw [hlen_w']; exact i.2)
  have hofFn_g : List.ofFn g = w' := by
    apply List.ext_getElem
    · simp [hlen_w']
    · intro s _ _; rw [List.getElem_ofFn]
  have hg_last : g (Fin.last t) = f (Fin.last (t + P)) := by
    change w'[t]'(by omega) = f (Fin.last (t + P))
    have hlast_eq := List.getLast_eq_getElem hw'_ne
    have hidx' : w'.length - 1 = t := by omega
    simpa [hidx'] using hlast_eq.symm.trans hlast'
  refine ⟨g, ?_, c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₀_V⟩, hg_last.symm, ?_⟩
  · simp only [walkSet, Finset.mem_filter, Finset.mem_univ, true_and, hofFn_g]
    refine ⟨?_, hval', hV'⟩
    change w'[0]'(by rw [hlen_w']; exact Nat.succ_pos _) = u
    rw [← List.head_eq_getElem_zero hw'_ne]; exact hhead'
  · rw [hofFn_g, hwt']
    change addWalkWt W w = _
    rw [hwt_eq, hcs_eq, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
      Multiset.sum_replicate, smul_eq_mul]
    dsimp only [mult, P]; omega

private lemma addWalk_splice {N : ℕ} (Adj : Fin N → Fin N → Prop) (W : Fin N → Fin N → ℕ)
    (u : Fin N) (V : Finset (Fin N)) (t : ℕ)
    {g : Fin (t + 1) → Fin N} (hg : g ∈ walkSet Adj u V t)
    {c : AddCycle N} (hc : c ∈ cycSet Adj V) :
    ∃ f ∈ walkSet Adj u V (t + N.factorial),
      f (Fin.last (t + N.factorial)) = g (Fin.last t) ∧
      addWalkWt W (List.ofFn f) =
        addWalkWt W (List.ofFn g) + (N.factorial / c.edgeLen) * c.wt W := by
  classical
  let P : ℕ := N.factorial
  have hdivP : c.edgeLen ∣ P :=
    Nat.dvd_factorial (Nat.succ_pos _) (by dsimp only [AddCycle.edgeLen]; omega)
  have hgm := (Finset.mem_filter.mp hg).2
  have hcm := (Finset.mem_filter.mp hc).2
  let w : List (Fin N) := List.ofFn g
  have hw_ne : w ≠ [] := ofFn_ne_nil g
  have hw_head : w.head hw_ne = u := (ofFn_head_eq g).trans hgm.1
  have hw_last : w.getLast hw_ne = g (Fin.last t) := ofFn_getLast_eq g
  let mult : ℕ := P / c.edgeLen
  have hmult_mul : mult * c.edgeLen = P := Nat.div_mul_cancel hdivP
  rcases splice_addMultiset Adj W (Multiset.replicate mult c)
    (fun c' hc' ↦ by rw [Multiset.eq_of_mem_replicate hc']; exact hcm)
    w hw_ne hgm.2.1 hw_head hw_last hgm.2.2 with
    ⟨w', hw'_ne, hval', hlen', hhead', hlast', hV', hwt'⟩
  have hlen_w' : w'.length = t + P + 1 := by
    have hlen_w : w.length = t + 1 := by simp [w]
    rw [hlen', hlen_w, Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul, hmult_mul]
    omega
  let f : Fin (t + P + 1) → Fin N := fun i ↦ w'[i.1]'(by rw [hlen_w']; exact i.2)
  have hofFn_f : List.ofFn f = w' := by
    apply List.ext_getElem
    · simp [hlen_w']
    · intro s _ _; rw [List.getElem_ofFn]
  refine ⟨f, ?_, ?_, ?_⟩
  · simp only [walkSet, Finset.mem_filter, Finset.mem_univ, true_and, hofFn_f]
    refine ⟨?_, hval', hV'⟩
    change w'[0]'(by rw [hlen_w']; exact Nat.succ_pos _) = u
    rw [← List.head_eq_getElem_zero hw'_ne]; exact hhead'
  · change w'[t + P]'(by omega) = g (Fin.last t)
    have hlast_eq := List.getLast_eq_getElem hw'_ne
    have hidx' : w'.length - 1 = t + P := by omega
    simpa [hidx'] using hlast_eq.symm.trans hlast'
  · rw [hofFn_f, hwt', Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul]

/-- Both `maxWalk` and `minWalk` on a finite directed `ℕ`-weighted graph are eventually affine
along every residue class modulo `N!`. -/
theorem maxWalk_and_minWalk_eventually_quasilinear {N : ℕ}
    (Adj : Fin N → Fin N → Prop) (hOut : ∀ u : Fin N, ∃ v : Fin N, Adj u v)
    (W_max W_min : Fin N → Fin N → ℕ) (init_max init_min : Fin N → ℕ) :
    ∃ (T₀ : ℕ), ∀ (u : Fin N) (r : Fin N.factorial),
      ∃ (aMax bMax aMin bMin : ℕ), ∀ m : ℕ,
        maxWalk Adj W_max init_max u (T₀ + r.1 + m * N.factorial) = aMax * m + bMax ∧
        minWalk Adj hOut W_min init_min u (T₀ + r.1 + m * N.factorial) = aMin * m + bMin := by
  classical
  let P : ℕ := N.factorial
  let C_all : ℕ := Fintype.card (AddCycle N)
  let N₀ : ℕ := (N + 3) * (N + 1) + C_all * P
  have hcyc_ne_of_walk : ∀ (u : Fin N) (V : Finset (Fin N)) (t : ℕ), N₀ ≤ t →
      (walkSet Adj u V t).Nonempty → (cycSet Adj V).Nonempty := by
    intro u V t ht ⟨f, hf⟩
    have hfm := (Finset.mem_filter.mp hf).2
    let w : List (Fin N) := List.ofFn f
    have hw_ne : w ≠ [] := ofFn_ne_nil f
    have hw_head : w.head hw_ne = u := (ofFn_head_eq f).trans hfm.1
    have hw_last : w.getLast hw_ne = f (Fin.last t) := ofFn_getLast_eq f
    rcases addWalk_skeleton_decomp Adj W_max w.length w hw_ne rfl hfm.2.1 hw_head hw_last hfm.2.2
      with ⟨skel, _, cs, _, hskel_short, _, _, _, hcs_V, hlen_eq, _⟩
    have hw_len : w.length = t + 1 := by simp [w]
    have hcs_ne : cs ≠ 0 := by intro h0; rw [h0] at hlen_eq; simp at hlen_eq; omega
    rcases Multiset.exists_mem_of_ne_zero hcs_ne with ⟨c, hc⟩
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcs_V c hc⟩⟩
  have hne_iff_step : ∀ (u : Fin N) (V : Finset (Fin N)) (t : ℕ), N₀ ≤ t →
      ((walkSet Adj u V (t + P)).Nonempty ↔ (walkSet Adj u V t).Nonempty) := by
    intro u V t ht
    constructor
    · rintro ⟨f, hf⟩; rcases addWalk_peel Adj W_max u V t ht hf with ⟨g, hg, _⟩; exact ⟨g, hg⟩
    · rintro ⟨g, hg⟩
      rcases hcyc_ne_of_walk u V t ht ⟨g, hg⟩ with ⟨c, hc⟩
      rcases addWalk_splice Adj W_max u V t hg hc with ⟨f, hf, _⟩
      exact ⟨f, hf⟩
  have hne_iff_m : ∀ (u : Fin N) (V : Finset (Fin N)) (r : Fin P) (m : ℕ),
      ((walkSet Adj u V (N₀ + r.1 + m * P)).Nonempty ↔ (walkSet Adj u V (N₀ + r.1)).Nonempty) := by
    intro u V r m
    induction m with
    | zero => rw [zero_mul, add_zero]
    | succ m ih =>
      have hidx : N₀ + r.1 + (m + 1) * P = (N₀ + r.1 + m * P) + P := by
        rw [Nat.add_mul, one_mul]; omega
      rw [hidx, hne_iff_step u V (N₀ + r.1 + m * P) (by omega), ih]
  let muMax (V : Finset (Fin N)) : ℕ :=
    (cycSet Adj V).sup (fun c ↦ (P / c.edgeLen) * c.wt W_max)
  let muMin (V : Finset (Fin N)) : ℕ :=
    if h : (cycSet Adj V).Nonempty then
      (cycSet Adj V).inf' h (fun c ↦ (P / c.edgeLen) * c.wt W_min)
    else 0
  let supVal (u : Fin N) (V : Finset (Fin N)) (t : ℕ) : ℕ :=
    (walkSet Adj u V t).sup (fun f ↦ addWalkWt W_max (List.ofFn f) + init_max (f (Fin.last t)))
  let infVal (u : Fin N) (V : Finset (Fin N)) (t : ℕ) : ℕ :=
    if h : (walkSet Adj u V t).Nonempty then
      (walkSet Adj u V t).inf' h (fun f ↦ addWalkWt W_min (List.ofFn f) + init_min (f (Fin.last t)))
    else 0
  have hmax_V_step : ∀ (u : Fin N) (V : Finset (Fin N)) (t : ℕ), N₀ ≤ t →
      (walkSet Adj u V t).Nonempty → supVal u V (t + P) = supVal u V t + muMax V := by
    intro u V t ht hne
    dsimp only [supVal]
    apply le_antisymm
    · refine Finset.sup_le fun f hf ↦ ?_
      rcases addWalk_peel Adj W_max u V t ht hf with ⟨g, hg, c₀, hc₀, hlast, hwt⟩
      rw [hwt, hlast]
      have h1 := Finset.le_sup
        (f := fun g ↦ addWalkWt W_max (List.ofFn g) + init_max (g (Fin.last t))) hg
      have h2 : (P / c₀.edgeLen) * c₀.wt W_max ≤ muMax V :=
        Finset.le_sup (f := fun c ↦ (P / c.edgeLen) * c.wt W_max) hc₀
      dsimp only [P] at h2; omega
    · rcases Finset.exists_mem_eq_sup _ hne
        (fun g ↦ addWalkWt W_max (List.ofFn g) + init_max (g (Fin.last t))) with ⟨g, hg, hgsup⟩
      have hcyc_ne := hcyc_ne_of_walk u V t ht hne
      rcases Finset.exists_mem_eq_sup _ hcyc_ne
        (fun c ↦ (P / c.edgeLen) * c.wt W_max) with ⟨c, hc, hcsup⟩
      rw [hgsup, show muMax V = _ from hcsup]
      rcases addWalk_splice Adj W_max u V t hg hc with ⟨f, hf, hlast, hwt⟩
      have hle := Finset.le_sup
        (f := fun f ↦ addWalkWt W_max (List.ofFn f) + init_max (f (Fin.last (t + P)))) hf
      rw [hwt, hlast] at hle
      dsimp only [P] at hle ⊢; omega
  have hmin_V_step : ∀ (u : Fin N) (V : Finset (Fin N)) (t : ℕ), N₀ ≤ t →
      (walkSet Adj u V t).Nonempty → infVal u V (t + P) = infVal u V t + muMin V := by
    intro u V t ht hne
    have hneP : (walkSet Adj u V (t + P)).Nonempty := (hne_iff_step u V t ht).mpr hne
    have hcyc_ne := hcyc_ne_of_walk u V t ht hne
    have hmuMin_eq :
        muMin V = (cycSet Adj V).inf' hcyc_ne (fun c ↦ (P / c.edgeLen) * c.wt W_min) := by
      dsimp only [muMin]; simp only [hcyc_ne, ↓reduceDIte]
    dsimp only [infVal]
    simp only [hne, hneP, ↓reduceDIte]
    apply le_antisymm
    · rcases Finset.exists_mem_eq_inf' hne
        (fun g ↦ addWalkWt W_min (List.ofFn g) + init_min (g (Fin.last t))) with ⟨g, hg, hginf⟩
      rcases Finset.exists_mem_eq_inf' hcyc_ne
        (fun c ↦ (P / c.edgeLen) * c.wt W_min) with ⟨c, hc, hcinf⟩
      rw [hginf, hmuMin_eq, hcinf]
      rcases addWalk_splice Adj W_min u V t hg hc with ⟨f, hf, hlast, hwt⟩
      have hle := Finset.inf'_le
        (f := fun f ↦ addWalkWt W_min (List.ofFn f) + init_min (f (Fin.last (t + P)))) hf
      rw [hwt, hlast] at hle
      dsimp only [P] at hle ⊢; omega
    · refine Finset.le_inf' hneP _ fun f hf ↦ ?_
      rcases addWalk_peel Adj W_min u V t ht hf with ⟨g, hg, c₀, hc₀, hlast, hwt⟩
      rw [hwt, hlast, hmuMin_eq]
      have h1 := Finset.inf'_le
        (f := fun g ↦ addWalkWt W_min (List.ofFn g) + init_min (g (Fin.last t))) hg
      have h2 := Finset.inf'_le (f := fun c ↦ (P / c.edgeLen) * c.wt W_min) hc₀
      dsimp only [P] at h2 ⊢; omega
  have hper_ur : ∀ (u : Fin N) (r : Fin P),
      ∃ (M₀ aMax bMax aMin bMin : ℕ), ∀ m : ℕ, M₀ ≤ m →
        maxWalk Adj W_max init_max u (N₀ + r.1 + m * P) = aMax * m + bMax ∧
        minWalk Adj hOut W_min init_min u (N₀ + r.1 + m * P) = aMin * m + bMin := by
    intro u r
    let activeV : Finset (Finset (Fin N)) :=
      Finset.univ.filter (fun V ↦ (walkSet Adj u V (N₀ + r.1)).Nonempty)
    have hactive_ne : activeV.Nonempty := by
      rcases minWalk_eq_inf_walks Adj hOut W_min init_min u (N₀ + r.1) with ⟨⟨f, hf⟩, _⟩
      have hfm := mem_adjWalkSet.mp hf
      refine ⟨(List.ofFn f).toFinset, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨f, ?_⟩⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfm.1, hfm.2, rfl⟩
    have hmax_m : ∀ (V : Finset (Fin N)), V ∈ activeV → ∀ m : ℕ,
        supVal u V (N₀ + r.1 + m * P) = muMax V * m + supVal u V (N₀ + r.1) := by
      intro V hV m
      induction m with
      | zero => simp only [zero_mul, mul_zero, add_zero, zero_add]
      | succ m ih =>
        have hidx : N₀ + r.1 + (m + 1) * P = (N₀ + r.1 + m * P) + P := by
          rw [Nat.add_mul, one_mul]; omega
        rw [hidx, hmax_V_step u V (N₀ + r.1 + m * P) (by omega)
          ((hne_iff_m u V r m).mpr (Finset.mem_filter.mp hV).2), ih, Nat.mul_add, mul_one]; omega
    have hmin_m : ∀ (V : Finset (Fin N)), V ∈ activeV → ∀ m : ℕ,
        infVal u V (N₀ + r.1 + m * P) = muMin V * m + infVal u V (N₀ + r.1) := by
      intro V hV m
      induction m with
      | zero => simp only [zero_mul, mul_zero, add_zero, zero_add]
      | succ m ih =>
        have hidx : N₀ + r.1 + (m + 1) * P = (N₀ + r.1 + m * P) + P := by
          rw [Nat.add_mul, one_mul]; omega
        rw [hidx, hmin_V_step u V (N₀ + r.1 + m * P) (by omega)
          ((hne_iff_m u V r m).mpr (Finset.mem_filter.mp hV).2), ih, Nat.mul_add, mul_one]; omega
    have hmax_eq : ∀ m : ℕ,
        maxWalk Adj W_max init_max u (N₀ + r.1 + m * P) =
          activeV.sup (fun V ↦ muMax V * m + supVal u V (N₀ + r.1)) := by
      intro m
      rw [maxWalk_eq_sup_walks Adj hOut W_max init_max]; apply le_antisymm
      · refine Finset.sup_le fun f hf ↦ ?_
        have hfm := mem_adjWalkSet.mp hf
        let V := (List.ofFn f).toFinset
        have hfV : f ∈ walkSet Adj u V (N₀ + r.1 + m * P) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfm.1, hfm.2, rfl⟩
        have hV_act : V ∈ activeV :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hne_iff_m u V r m).mp ⟨f, hfV⟩⟩
        have h1 : addWalkWt W_max (List.ofFn f) + init_max (f (Fin.last (N₀ + r.1 + m * P))) ≤
            muMax V * m + supVal u V (N₀ + r.1) := by
          rw [← hmax_m V hV_act m]
          exact Finset.le_sup (f := fun f ↦
            addWalkWt W_max (List.ofFn f) + init_max (f (Fin.last (N₀ + r.1 + m * P)))) hfV
        exact le_trans h1 (Finset.le_sup (f := fun V ↦ muMax V * m + supVal u V (N₀ + r.1)) hV_act)
      · refine Finset.sup_le fun V hV ↦ by
          rw [← hmax_m V hV m]
          exact Finset.sup_le fun f hf ↦ Finset.le_sup
            (f := fun f ↦ addWalkWt W_max (List.ofFn f) +
              init_max (f (Fin.last (N₀ + r.1 + m * P))))
            (mem_adjWalkSet.mpr ⟨(Finset.mem_filter.mp hf).2.1, (Finset.mem_filter.mp hf).2.2.1⟩)
    have hmin_eq : ∀ m : ℕ,
        minWalk Adj hOut W_min init_min u (N₀ + r.1 + m * P) =
          activeV.inf' hactive_ne (fun V ↦ muMin V * m + infVal u V (N₀ + r.1)) := by
      intro m
      rcases minWalk_eq_inf_walks Adj hOut W_min init_min u (N₀ + r.1 + m * P) with ⟨hne_all, hinf⟩
      rw [hinf]; apply le_antisymm
      · refine Finset.le_inf' hactive_ne _ fun V hV ↦ ?_
        have hnem := (hne_iff_m u V r m).mpr (Finset.mem_filter.mp hV).2
        rw [← hmin_m V hV m]; dsimp only [infVal]; simp only [hnem, ↓reduceDIte]
        refine Finset.le_inf' hnem _ fun f hf ↦ Finset.inf'_le
          (f := fun f ↦ addWalkWt W_min (List.ofFn f) + init_min (f (Fin.last (N₀ + r.1 + m * P))))
          (mem_adjWalkSet.mpr ⟨(Finset.mem_filter.mp hf).2.1, (Finset.mem_filter.mp hf).2.2.1⟩)
      · refine Finset.le_inf' hne_all _ fun f hf ↦ ?_
        have hfm := mem_adjWalkSet.mp hf
        let V := (List.ofFn f).toFinset
        have hfV : f ∈ walkSet Adj u V (N₀ + r.1 + m * P) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfm.1, hfm.2, rfl⟩
        have hV_act : V ∈ activeV :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hne_iff_m u V r m).mp ⟨f, hfV⟩⟩
        have h1 : muMin V * m + infVal u V (N₀ + r.1) ≤
            addWalkWt W_min (List.ofFn f) + init_min (f (Fin.last (N₀ + r.1 + m * P))) := by
          rw [← hmin_m V hV_act m]; dsimp only [infVal]
          simp only [show (walkSet Adj u V (N₀ + r.1 + m * P)).Nonempty from ⟨f, hfV⟩, ↓reduceDIte]
          exact Finset.inf'_le (f := fun f ↦
            addWalkWt W_min (List.ofFn f) + init_min (f (Fin.last (N₀ + r.1 + m * P)))) hfV
        exact le_trans (Finset.inf'_le (f := fun V ↦ muMin V * m + infVal u V (N₀ + r.1)) hV_act) h1
    rcases sup_affine_eventually_affine activeV hactive_ne muMax
        (fun V ↦ supVal u V (N₀ + r.1)) with ⟨M₁, V₁, _, hM₁⟩
    rcases inf_affine_eventually_affine activeV hactive_ne muMin
        (fun V ↦ infVal u V (N₀ + r.1)) with ⟨M₂, V₂, _, hM₂⟩
    exact ⟨max M₁ M₂, muMax V₁, supVal u V₁ (N₀ + r.1), muMin V₂, infVal u V₂ (N₀ + r.1),
      fun m hm ↦ ⟨by rw [hmax_eq m, hM₁ m (le_trans (le_max_left _ _) hm)],
        by rw [hmin_eq m, hM₂ m (le_trans (le_max_right _ _) hm)]⟩⟩
  choose M₀ aMax bMax aMin bMin hfit using hper_ur
  let MMax : ℕ := Finset.univ.sup (fun ur : Fin N × Fin P ↦ M₀ ur.1 ur.2)
  refine ⟨N₀ + MMax * P, fun u r ↦
    ⟨aMax u r, aMax u r * MMax + bMax u r, aMin u r, aMin u r * MMax + bMin u r, fun m ↦ ?_⟩⟩
  have hM_le : M₀ u r ≤ MMax + m := le_trans
    (Finset.le_sup (f := fun ur : Fin N × Fin P ↦ M₀ ur.1 ur.2) (Finset.mem_univ (u, r)))
    (Nat.le_add_right _ _)
  have hidx : N₀ + MMax * P + r.1 + m * P = N₀ + r.1 + (MMax + m) * P := by rw [Nat.add_mul]; omega
  have hboth := hfit u r (MMax + m) hM_le
  rw [hidx]; exact ⟨by rw [hboth.1, Nat.mul_add]; omega, by rw [hboth.2, Nat.mul_add]; omega⟩

end Papers.arxiv_2608_24262
