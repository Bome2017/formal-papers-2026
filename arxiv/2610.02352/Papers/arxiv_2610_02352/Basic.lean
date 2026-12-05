module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Niedbala Giraudin, "The proportion of
   polynomials over F_2 with positive orthogonal multiplicity", arXiv:2610.02352,
   https://arxiv.org/abs/2610.02352. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp

import Mathlib.Data.Fintype.Card
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Base Carriers and Polynomial Helpers over $\mathbb{F}_2[T]$

Shared carriers (`F2Poly`, `F2RatFunc`, `ResidueFieldPoly`) and foundational arithmetic,
degree, factorization, derivative, and quotient-cardinality lemmas over $\mathbb{F}_2[T]$ used
across `Papers.«arxiv-2610.02352»`.

## Main declarations

- `Papers.«arxiv-2610.02352».F2Poly`: the univariate polynomial ring $\mathbb{F}_2[T]$.
- `Papers.«arxiv-2610.02352».F2RatFunc`: the rational function field $\mathbb{F}_2(T)$.
- `Papers.«arxiv-2610.02352».ResidueFieldPoly`: the quotient ring $\mathbb{F}_P =
  \mathbb{F}_2[T]/(P)$ realized via `AdjoinRoot P`.
- `Papers.«arxiv-2610.02352».derivative_ne_zero_of_irreducible`: every irreducible polynomial in
  $\mathbb{F}_2[T]$ has nonzero formal derivative.
- `Papers.«arxiv-2610.02352».card_adjoinRoot_of_monic`: $| \mathbb{F}_2[T]/(M) | = 2^{\deg M}$
  for monic $M$.
- `Papers.«arxiv-2610.02352».not_dvd_iff_isUnit_quot_mk_pow`: $P \nmid h \iff h \bmod P^e \in
  (\mathbb{F}_2[T]/(P^e))^{\times}$ for irreducible $P$ and $e \ge 1$.

## Source correspondence

Supports Sections 1–4 of David Niedbala Giraudin, *The proportion of polynomials over $\mathbb{F}_2$
with positive orthogonal multiplicity* (`arXiv:2610.02352`).
-/

public section

namespace Papers.arxiv_2610_02352

open Polynomial

/-- The univariate polynomial ring $\mathbb{F}_2[T] = (\mathbb{Z}/2\mathbb{Z})[X]$. -/
abbrev F2Poly := (ZMod 2)[X]

/-- The rational function field $\mathbb{F}_2(T) = \mathrm{Frac}((\mathbb{Z}/2\mathbb{Z})[X])$. -/
abbrev F2RatFunc := RatFunc (ZMod 2)

/-- The residue ring $\mathbb{F}_P = \mathbb{F}_2[T]/(P)$ realized canonically as `AdjoinRoot P`,
which carries a canonical `Field` structure when `Fact (Irreducible P)` holds. -/
abbrev ResidueFieldPoly (P : F2Poly) := AdjoinRoot P

/-- Every element of `ZMod 2` equals `0` or `1`. -/
theorem zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  rcases z with ⟨_ | _ | n, hlt⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd hlt (Nat.not_lt_of_ge (Nat.le_add_left 2 n))

/-- In `ZMod 2`, `a + b = 0` holds if and only if `a = b`. -/
theorem zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

/-- Over `ZMod 2`, squaring distributes over polynomial addition. -/
theorem f2Poly_add_sq (p q : F2Poly) : (p + q) ^ 2 = p ^ 2 + q ^ 2 := by
  calc (p + q) ^ 2 = p ^ 2 + (p * q + p * q) + q ^ 2 := by ring
    _ = p ^ 2 + q ^ 2 := by rw [CharTwo.add_self_eq_zero, add_zero]

/-- In `F2Poly`, `(X + 1) ^ 2 + (X + 1) = X ^ 2 + X`. -/
theorem X_add_one_sq_add : (X + 1 : F2Poly) ^ 2 + (X + 1) = X ^ 2 + X := by
  rw [f2Poly_add_sq, one_pow]
  calc X ^ 2 + 1 + (X + 1) = (X ^ 2 + X) + (1 + 1) := by ring
    _ = X ^ 2 + X := by rw [CharTwo.add_self_eq_zero (1 : F2Poly), add_zero]

/-- In `F2Poly`, `X + 1 ≠ 0`. -/
theorem X_add_one_ne_zero : (X + 1 : F2Poly) ≠ 0 := fun h ↦ by
  have hev := congrArg (eval 0) h
  simp at hev

/-- In `F2Poly`, `X ≠ X + 1`. -/
theorem X_ne_X_add_one : (X : F2Poly) ≠ X + 1 := fun h ↦ by
  have hev := congrArg (eval 0) h
  simp at hev

/-- For any `c : ZMod 2`, `X + C c` is monic of `natDegree` equal to `1`. -/
theorem monic_and_natDegree_X_add_C (c : ZMod 2) :
    (X + C c : F2Poly).Monic ∧ (X + C c : F2Poly).natDegree = 1 := by
  have hlt : (C c : F2Poly).degree < (X : F2Poly).degree := by
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp
  refine ⟨monic_X.add_of_left hlt, ?_⟩
  rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hlt),
    natDegree_X]

/-- Every nonzero polynomial in `F2Poly` is monic. -/
theorem f2Poly_monic_of_ne_zero {g : F2Poly} (hg : g ≠ 0) : g.Monic := by
  rw [Monic]
  exact (zmod2_eq_zero_or_one g.leadingCoeff).resolve_left (leadingCoeff_ne_zero.mpr hg)

/-- Normalization is the identity on `F2Poly`. -/
theorem normalize_f2Poly_eq_self (P : F2Poly) : normalize P = P := by
  rw [normalize_apply]
  have hu : ((normUnit P : F2Polyˣ) : F2Poly) = 1 :=
    Polynomial.eq_one_of_monic_natDegree_zero
      (f2Poly_monic_of_ne_zero (normUnit P).ne_zero)
      (Polynomial.natDegree_eq_zero_of_isUnit (normUnit P).isUnit)
  rw [hu, mul_one]

/-- If `r : F2Poly` is nonzero, its leading coefficient `r.coeff r.natDegree` equals `1`. -/
theorem coeff_natDegree_eq_one_of_ne_zero {r : F2Poly} (hr0 : r ≠ 0) :
    r.coeff r.natDegree = 1 :=
  (zmod2_eq_zero_or_one r.leadingCoeff).resolve_left (leadingCoeff_ne_zero.mpr hr0)

/-- Subtracting a monic polynomial `q` of the same `natDegree` from nonzero `p : F2Poly` yields `0`
or a polynomial of strictly smaller `natDegree`. -/
theorem natDegree_sub_monic_lt {p q : F2Poly} (hp0 : p ≠ 0) (hqm : q.Monic)
    (hdeg : q.natDegree = p.natDegree) : p - q = 0 ∨ (p - q).natDegree < p.natDegree := by
  by_cases hsub : p - q = 0
  · exact Or.inl hsub
  · right
    have hlt : (p - q).degree < (p.natDegree : WithBot ℕ) := by
      rw [Polynomial.degree_lt_iff_coeff_zero]; intro m hm; rw [coeff_sub]
      rcases eq_or_lt_of_le hm with rfl | hm_gt
      · rw [coeff_natDegree_eq_one_of_ne_zero hp0, ← hdeg, ← Polynomial.leadingCoeff,
          hqm.leadingCoeff, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hm_gt,
          Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ hm_gt), sub_self]
    rwa [Polynomial.degree_eq_natDegree hsub, Nat.cast_lt] at hlt

/-- Conversion from `A.degree < B.degree` to `A.natDegree < B.natDegree` when `0 < B.natDegree`. -/
theorem natDegree_lt_of_degree_lt_pos {A B : F2Poly}
    (hBpos : 0 < B.natDegree) (hdeg : A.degree < B.degree) :
    A.natDegree < B.natDegree := by
  by_cases hA0 : A = 0
  · simpa [hA0] using hBpos
  · exact (natDegree_lt_natDegree_iff hA0).mpr hdeg

/-- Conversion from `A.natDegree < B.natDegree` to `A.degree < B.degree` for monic `B` with
`0 < B.natDegree`. -/
theorem degree_lt_of_natDegree_lt_monic {A B : F2Poly} (hB : B.Monic)
    (hBpos : 0 < B.natDegree) (hdeg : A.natDegree < B.natDegree) :
    A.degree < B.degree := by
  by_cases hA0 : A = 0
  · rw [hA0, degree_zero]
    have hpos : (0 : WithBot ℕ) < B.degree := hB.degree_pos.mpr (by
      intro hB1
      rw [hB1, natDegree_one] at hBpos
      omega)
    exact lt_trans (WithBot.bot_lt_coe 0) hpos
  · exact (natDegree_lt_natDegree_iff hA0).mp hdeg

/-- If `a * b` and `b` are monic in `F2Poly`, then `a` is monic. -/
theorem monic_of_mul_monic_right {a b : F2Poly} (hb : b.Monic) (hab : (a * b).Monic) :
    a.Monic := by
  rw [Monic] at hb hab ⊢
  have hlc := leadingCoeff_mul a b
  rwa [hab, hb, mul_one, eq_comm] at hlc

/-- Adding a polynomial of strictly smaller `natDegree` to a positive-degree monic `A` preserves
monicity and `natDegree`. -/
theorem monic_add_of_natDegree_lt {A B : F2Poly} (hA : A.Monic)
    (hApos : 0 < A.natDegree) (hBA : B.natDegree < A.natDegree) :
    (A + B).Monic ∧ (A + B).natDegree = A.natDegree := by
  have hdeg : B.degree < A.degree := degree_lt_of_natDegree_lt_monic hA hApos hBA
  exact ⟨hA.add_of_left hdeg,
    Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hdeg)⟩

/-- Coefficient of a finite sum of polynomials in `F2Poly`. -/
theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (g : ι → F2Poly) (n : ℕ) :
    (∑ i ∈ s, g i).coeff n = ∑ i ∈ s, (g i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

/-- The factorization of an irreducible polynomial `P : F2Poly` is `Finsupp.single P 1`. -/
theorem factorization_irreducible_f2Poly {P : F2Poly} (hPirr : Irreducible P) :
    factorization P = Finsupp.single P 1 := by
  classical
  ext Q
  rw [factorization_eq_count, UniqueFactorizationMonoid.normalizedFactors_irreducible hPirr,
    normalize_f2Poly_eq_self P, Multiset.count_singleton, Finsupp.single_apply]
  by_cases h : Q = P
  · subst h; simp
  · have h' : P ≠ Q := Ne.symm h
    simp [h, h']

/-- Divisibility by a prime power `P ^ k` in `F2Poly` is equivalent to `k ≤ factorization f P`. -/
theorem pow_dvd_iff_le_factorization {P f : F2Poly}
    (hPirr : Irreducible P) (hf : f ≠ 0) (k : ℕ) :
    P ^ k ∣ f ↔ k ≤ factorization f P := by
  rw [pow_dvd_iff_le_emultiplicity,
    UniqueFactorizationMonoid.le_emultiplicity_iff_replicate_le_normalizedFactors hPirr hf,
    normalize_f2Poly_eq_self P, ← Multiset.le_count_iff_replicate_le, factorization_eq_count]

/-- Every prime power `P ^ (factorization f P)` divides nonzero `f : F2Poly`. -/
theorem pow_factorization_dvd {f : F2Poly} (hf : f ≠ 0) (P : F2Poly) :
    P ^ (factorization f P) ∣ f := by
  by_cases hk : factorization f P = 0
  · rw [hk, pow_zero]; exact one_dvd f
  · have hmem : P ∈ UniqueFactorizationMonoid.normalizedFactors f := by
      rw [← Multiset.mem_toFinset, ← support_factorization, Finsupp.mem_support_iff]
      exact hk
    have hPirr : Irreducible P :=
      UniqueFactorizationMonoid.irreducible_of_normalized_factor P hmem
    exact (pow_dvd_iff_le_factorization hPirr hf (factorization f P)).mpr le_rfl

/-- Every irreducible polynomial over $\mathbb{F}_2$ has nonzero formal derivative (since any
polynomial with zero derivative in characteristic `2` is a square). -/
theorem derivative_ne_zero_of_irreducible {P : F2Poly} (hP : Irreducible P) :
    derivative P ≠ 0 := by
  intro hd
  have hodd : ∀ k : ℕ, P.coeff (2 * k + 1) = 0 := by
    intro k
    have hc := congrArg (fun p : F2Poly ↦ p.coeff (2 * k)) hd
    rw [coeff_derivative, coeff_zero] at hc
    have hcast : ((2 * k : ℕ) : ZMod 2) + 1 = 1 := by
      push_cast
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [h2, zero_mul, zero_add]
    rwa [hcast, mul_one] at hc
  let Q : F2Poly := ∑ i ∈ Finset.range (P.natDegree / 2 + 1), monomial i (P.coeff (2 * i))
  have hmon_sq : ∀ i : ℕ,
      (monomial i (P.coeff (2 * i))) ^ 2 = monomial (2 * i) (P.coeff (2 * i)) := by
    intro i
    rw [monomial_pow, mul_comm i 2]
    congr 1
    rcases zmod2_eq_zero_or_one (P.coeff (2 * i)) with h0 | h1
    · rw [h0]; ring
    · rw [h1]; ring
  have hQ2 : Q ^ 2 = P := by
    have hsum_sq : ∀ s : Finset ℕ,
        (∑ i ∈ s, monomial i (P.coeff (2 * i))) ^ 2 =
          ∑ i ∈ s, (monomial i (P.coeff (2 * i))) ^ 2 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, add_pow_char, ih, Finset.sum_insert ha]
    rw [hsum_sq]
    ext n
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul, coeff_finset_sum]
      simp_rw [hmon_sq, coeff_monomial]
      by_cases hk : k ∈ Finset.range (P.natDegree / 2 + 1)
      · rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hne
          have : 2 * i ≠ 2 * k := by omega
          simp [this]
        · intro hnot; exact absurd hk hnot
      · rw [Finset.sum_eq_zero]
        · have hgt : P.natDegree < 2 * k := by
            rw [Finset.mem_range] at hk
            omega
          exact (coeff_eq_zero_of_natDegree_lt hgt).symm
        · intro i hi
          rw [Finset.mem_range] at hi hk
          have : 2 * i ≠ 2 * k := by omega
          simp [this]
    · rw [coeff_finset_sum]
      simp_rw [hmon_sq, coeff_monomial]
      rw [Finset.sum_eq_zero, hodd k]
      intro i _
      have : 2 * i ≠ 2 * k + 1 := by omega
      simp [this]
  have hQ_unit : IsUnit Q := (hP.isUnit_or_isUnit (by rw [← hQ2, sq])).elim id id
  exact hP.not_isUnit (by rw [← hQ2, sq]; exact hQ_unit.mul hQ_unit)

/-- An irreducible monic `P : F2Poly` does not divide its own derivative `derivative P`. -/
theorem not_dvd_derivative {P : F2Poly} (hP : P.Monic) (hPirr : Irreducible P) :
    ¬ (P ∣ derivative P) :=
  hP.not_dvd_of_natDegree_lt (derivative_ne_zero_of_irreducible hPirr)
    (natDegree_derivative_lt hPirr.natDegree_pos.ne')

/-- An irreducible polynomial `P : F2Poly` with `2 ≤ P.natDegree` cannot divide `X * (X + 1)`. -/
theorem not_dvd_X_mul_X_add_one {P : F2Poly} (hPirr : Irreducible P) (hdeg : 2 ≤ P.natDegree) :
    ¬ (P ∣ X * (X + 1)) := by
  intro hdvd
  rcases hPirr.prime.dvd_or_dvd hdvd with h1 | h2
  · have hle := natDegree_le_of_dvd h1 X_ne_zero
    rw [natDegree_X] at hle
    omega
  · have hle := natDegree_le_of_dvd h2 X_add_one_ne_zero
    have hdeg1 : (X + 1 : F2Poly).natDegree = 1 := by
      rw [← C_1, natDegree_X_add_C]
    omega

/-- For monic `M : F2Poly`, `AdjoinRoot M` is finite of cardinality `2 ^ M.natDegree`. -/
theorem card_adjoinRoot_of_monic {M : F2Poly} (hM : M.Monic) :
    Nat.card (AdjoinRoot M) = 2 ^ M.natDegree := by
  have hcard := Nat.card_congr (AdjoinRoot.powerBasis' hM).basis.equivFun.toEquiv
  rwa [Nat.card_fun, Nat.card_fin, Nat.card_zmod] at hcard

/-- For monic `M : F2Poly`, `AdjoinRoot M` is finite. -/
theorem finite_adjoinRoot_of_monic {M : F2Poly} (hM : M.Monic) :
    Finite (AdjoinRoot M) :=
  Nat.finite_of_card_ne_zero (by rw [card_adjoinRoot_of_monic hM]; positivity)

/-- Every element `x : AdjoinRoot P` satisfies `x + x = 0`. -/
theorem adjoinRoot_add_self (P : F2Poly) (x : AdjoinRoot P) : x + x = 0 := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective (g := P) x
  rw [← map_add, CharTwo.add_self_eq_zero, map_zero]

/-- For an irreducible `P : F2Poly` and `1 ≤ e`, `¬ (P ∣ h)` is equivalent to `h mod P ^ e` being
a unit in `F2Poly ⧸ Ideal.span {P ^ e}`. -/
theorem not_dvd_iff_isUnit_quot_mk_pow {P h : F2Poly}
    (hPirr : Irreducible P) {e : ℕ} (he : 1 ≤ e) :
    ¬ (P ∣ h) ↔ IsUnit (Ideal.Quotient.mk (Ideal.span {P ^ e}) h) := by
  constructor
  · intro hndvd
    have hcop : IsCoprime (P ^ e) h :=
      ((hPirr.prime.coprime_iff_not_dvd).mpr hndvd).pow_left
    obtain ⟨a, b, hab⟩ := hcop
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (Ideal.span {P ^ e}) b, ?_⟩
    have hz : Ideal.Quotient.mk (Ideal.span {P ^ e}) (a * P ^ e) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨a, mul_comm _ _⟩)
    rw [← map_mul, mul_comm, ← zero_add (Ideal.Quotient.mk _ (b * h)), ← hz, ← map_add,
      hab, map_one]
  · rintro ⟨u, hu⟩ hdvd
    obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective
      (u⁻¹ : (F2Poly ⧸ Ideal.span {P ^ e})ˣ).val
    have hmem : h * v - 1 ∈ Ideal.span {P ^ e} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, ← hu, hv,
        Units.mul_inv, sub_self]
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hmem
    have hPe_dvd : P ∣ P ^ e := dvd_pow_self P (by omega)
    have hP_dvd1 : P ∣ 1 := by
      have hd1 : P ∣ h * v - 1 := by rw [ha]; exact dvd_mul_of_dvd_left hPe_dvd a
      have hd2 : P ∣ h * v := dvd_mul_of_dvd_left hdvd v
      simpa using dvd_sub hd2 hd1
    exact hPirr.not_isUnit (isUnit_of_dvd_one hP_dvd1)

/-- Convert `(Finset.univ.filter p).card` to `Nat.card {x // p x}` for a finite type `α`. -/
theorem card_univ_filter_eq_natCard {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] :
    (Finset.univ.filter p).card = Nat.card {x : α // p x} := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }

end Papers.arxiv_2610_02352
