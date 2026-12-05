module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Askold Khovanskii,
"Galois theory for finite fields", arXiv:2604.08640 (v1),
https://arxiv.org/abs/2604.08640. Original paper copyright (c) 2026 Askold
Khovanskii, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2604_08640/README.md. -/

public import Mathlib.FieldTheory.Finite.Extension

import PaperLib.FieldTheory.Finite.SubfieldLattice
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Preliminaries, Multiplicative Groups, and Finite Extensions of Finite Fields

This module formalizes Sections 2, 6, and 7 of Askold Khovanskii, *Galois theory for finite
fields* (`arXiv:2604.08640v1`), under standard Lean axioms over `Mathlib`, `TauCeti`, and
`PaperLib.FieldTheory.Finite.SubfieldLattice`:

1. **Preliminaries on finite fields and Frobenius fixed loci**:
   prime characteristic, prime-field dimension, cardinality $p^n$, and $\mathbb{Z}_p$-algebra
   isomorphism to `GaloisField p n`; characterization of copies of $\mathbb{F}_{p^n}$ inside an
   arbitrary field $K$ as the root set of $X^{p^n} - X$ and as the fixed-point locus of the $n$-th
   iterate of `frobenius K p`; injectivity of `frobenius K p` over any field of characteristic $p$
   and surjectivity when $K$ is finite.
2. **Multiplicative groups, primitive generators, and subfield divisibility**:
   cyclicity and cardinality $q - 1$ of `Fˣ` and `(GaloisField p n)ˣ`; existence of a positive-power
   multiplicative generator; generation of any finite tuple in a commutative cyclic group by a
   single integer-power product $m_1^{k_1} \cdots m_n^{k_n}$ and consequent single-element
   generation of $\mathbb{Z}_p(m_1, \ldots, m_n)$ in a finite field; divisibility criteria
   $a^s - 1 \mid a^t - 1 \iff s \mid t$ over `ℤ` and `ℕ`; and subfield/embedding divisibility
   between `GaloisField p k` and `GaloisField p n`.
3. **Existence, uniqueness, splitting-field description, and intermediate fields of finite
   extensions**:
   existence of degree-$n$ extensions via `FiniteField.Extension K p n`, splitting-field uniqueness
   of $X^{q^n} - X$ over $K$, cardinality $p^{sn}$ and isomorphism to `GaloisField p (s * n)`, and
   unique existence of an intermediate field of degree $k$ for every divisor $k \mid [F : K]$.

## Main declarations

* `FiniteField.exists_prime_charP_and_algEquiv_galoisField`: prime characteristic $p$, degree
  $n > 0$, cardinality $p^n$, and `ZMod p`-algebra isomorphism to `GaloisField p n`.
* `FiniteField.subfield_coe_eq_setOf_pow_sub_eq_zero`,
  `FiniteField.exists_subfield_ringEquiv_galoisField_iff`: characterization of subfields isomorphic
  to `GaloisField p n` via roots of $x^{p^n} - x = 0$.
* `FiniteField.frobenius_injective`, `FiniteField.frobenius_surjective_of_finite`: injectivity of
  `frobenius K p` on any field of characteristic $p$ and surjectivity when $K$ is finite.
* `FiniteField.subfield_coe_eq_setOf_iterate_frobenius_eq`,
  `FiniteField.exists_subfield_ringEquiv_galoisField_iff_iterate_frobenius`,
  `FiniteField.iterate_frobenius_pow_card_counterexample`: repaired Frobenius-iterate subfield
  characterization via `(frobenius K p)^[n]` together with a concrete counterexample to the literal
  $q$-th iterate phrasing on `GaloisField 2 2`.
* `GaloisField.isCyclic_units_and_natCard`, `FiniteField.isCyclic_units_and_natCard`,
  `FiniteField.exists_pow_generator`: cyclicity, unit-group order $q - 1$, and positive-power
  generators of finite fields.
* `IsCyclic.exists_prod_zpow_generates_tuple`, `FiniteField.exists_prod_zpow_units_adjoin_eq`,
  `FiniteField.exists_prod_pow_adjoin_eq`: single-element generation of tuples in cyclic groups and
  finitely generated subextensions over `ZMod p`.
* `Int.pow_sub_one_dvd_pow_sub_one_iff`, `Nat.pow_sub_one_dvd_pow_sub_one_iff_dvd`,
  `GaloisField.nonempty_ringHom_iff_dvd`, `GaloisField.exists_subfield_ringEquiv_iff_dvd`:
  Mersenne-type divisibility $a^s - 1 \mid a^t - 1 \iff s \mid t$ and subfield divisibility
  $k \mid n$ for Galois fields.
* `FiniteField.finrank_extension_eq`, `FiniteField.nonempty_algEquiv_of_finrank_eq`,
  `FiniteField.nonempty_algEquiv_of_isSplittingField_X_pow_sub_X`,
  `FiniteField.natCard_and_algEquiv_galoisField_of_finrank_eq`: degree-$n$ extensions of finite
  fields as splitting fields of $X^{q^n} - X$ of cardinality $p^{sn}$.
* `FiniteField.existsUnique_intermediateField_of_finrank_dvd`,
  `FiniteField.exists_intermediateField_finrank_eq_iff_dvd`: existence and uniqueness of
  intermediate fields of prescribed divisor degree.

## Source correspondence

* `arXiv:2604.08640v1`, Section 2 (lines 72–83):
  * Item 1 (line 76): `FiniteField.exists_prime_charP_and_algEquiv_galoisField`
  * Item 2 (line 78): `FiniteField.subfield_coe_eq_setOf_pow_sub_eq_zero`,
    `FiniteField.exists_subfield_ringEquiv_galoisField_iff`
  * Item 3 (line 79): `FiniteField.frobenius_injective`,
    `FiniteField.frobenius_surjective_of_finite`
  * Item 4 (line 81): `FiniteField.subfield_coe_eq_setOf_iterate_frobenius_eq`,
    `FiniteField.exists_subfield_ringEquiv_galoisField_iff_iterate_frobenius`,
    `FiniteField.iterate_frobenius_pow_card_counterexample`
* `arXiv:2604.08640v1`, Section 6 (lines 217–271):
  * Theorem 6.1 (line 222): `GaloisField.isCyclic_units_and_natCard`,
    `FiniteField.isCyclic_units_and_natCard`
  * Corollary 6.2 (line 228): `FiniteField.exists_pow_generator`
  * Lemma 6.4 (line 243): `IsCyclic.exists_prod_zpow_generates_tuple`
  * Theorem 6.5 (line 246): `FiniteField.exists_prod_zpow_units_adjoin_eq`,
    `FiniteField.exists_prod_pow_adjoin_eq`
  * Lemma 6.6 (line 254): `GaloisField.nonempty_ringHom_iff_dvd`,
    `GaloisField.exists_subfield_ringEquiv_iff_dvd`
  * Lemma 6.7 (line 261): `Int.pow_sub_one_dvd_pow_sub_one_iff`,
    `Nat.pow_sub_one_dvd_pow_sub_one_iff_dvd`
* `arXiv:2604.08640v1`, Section 7 (lines 272–309):
  * Theorem 7.1 (line 281): `FiniteField.finrank_extension_eq`,
    `FiniteField.nonempty_algEquiv_of_finrank_eq`,
    `FiniteField.nonempty_algEquiv_of_isSplittingField_X_pow_sub_X`,
    `FiniteField.natCard_and_algEquiv_galoisField_of_finrank_eq`
  * Theorem 7.2 (line 300):
    `FiniteField.existsUnique_intermediateField_of_finrank_dvd`,
    `FiniteField.exists_intermediateField_finrank_eq_iff_dvd`
-/

public section

namespace Papers.arxiv_2604_08640

/-! ### 1. Preliminaries on Finite Fields and Frobenius Fixed Points -/

namespace FiniteField

/-- Every finite field `F` has prime characteristic `p` and positive dimension `n` over `ZMod p`,
cardinality `p ^ n`, and for any `ZMod p`-algebra structure on `F` is `ZMod p`-isomorphic to
`GaloisField p n`. -/
theorem exists_prime_charP_and_algEquiv_galoisField (F : Type*) [Field F] [Finite F] :
    ∃ (p n : ℕ) (hp : Fact p.Prime),
      0 < n ∧ CharP F p ∧ Nat.card F = p ^ n ∧
        ∀ [Algebra (ZMod p) F],
          Module.finrank (ZMod p) F = n ∧ Nonempty (F ≃ₐ[ZMod p] @GaloisField p hp n) := by
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' F
  have hfact : Fact p.Prime := ⟨hp⟩
  have hnat : Nat.card F = p ^ (n : ℕ) := Nat.card_eq_fintype_card.trans hcard
  refine ⟨p, n, hfact, n.pos, hchar, hnat, fun [Algebra (ZMod p) F] ↦ ?_⟩
  have hdeg : Module.finrank (ZMod p) F = n :=
    Nat.pow_right_injective hp.one_lt ((FiniteField.pow_finrank_eq_natCard p F).trans hnat)
  exact ⟨hdeg, ⟨GaloisField.algEquivGaloisField p n hnat⟩⟩

/-- Any subfield `E` of a field `K` that is ring-isomorphic to `GaloisField p n` (with `n ≠ 0`) has
underlying carrier equal to the root set `{x : K | x ^ p ^ n - x = 0}`. -/
theorem subfield_coe_eq_setOf_pow_sub_eq_zero {K : Type*} [Field K] (p n : ℕ) [Fact p.Prime]
    [NeZero n] (E : Subfield K) (hE : Nonempty (E ≃+* GaloisField p n)) :
    (E : Set K) = {x : K | x ^ p ^ n - x = 0} := by
  obtain ⟨e⟩ := hE
  have _ : Finite E := Finite.of_equiv _ e.symm.toEquiv
  have hcard : Nat.card E = p ^ n :=
    (Nat.card_congr e.toEquiv).trans (GaloisField.card p n (NeZero.ne n))
  ext x
  rw [SetLike.mem_coe, Set.mem_ofPred_eq, sub_eq_zero, ← hcard,
    TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap (K := E) (L := K)]
  exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩

/-- A field `K` contains a subfield ring-isomorphic to `GaloisField p n` (with `p` prime and
`n ≠ 0`) if and only if `K` has characteristic `p` and the equation `x ^ p ^ n - x = 0` has
exactly `p ^ n` solutions in `K`. -/
theorem exists_subfield_ringEquiv_galoisField_iff {K : Type*} [Field K] (p n : ℕ) [Fact p.Prime]
    [NeZero n] :
    (∃ E : Subfield K, Nonempty (E ≃+* GaloisField p n)) ↔
      CharP K p ∧ {x : K | x ^ p ^ n - x = 0}.ncard = p ^ n := by
  constructor
  · rintro ⟨E, ⟨e⟩⟩
    have hcharE : CharP E p := (RingHom.charP_iff e.toRingHom e.injective p).mpr inferInstance
    have hcharK : CharP K p := (RingHom.charP_iff E.subtype E.subtype_injective p).mp hcharE
    refine ⟨hcharK, ?_⟩
    rw [← subfield_coe_eq_setOf_pow_sub_eq_zero p n E ⟨e⟩, ← Nat.card_coe_set_eq]
    exact (Nat.card_congr e.toEquiv).trans (GaloisField.card p n (NeZero.ne n))
  · rintro ⟨hcharK, hncard⟩
    let _ : Algebra (ZMod p) K := ZMod.algebra K p
    let F : IntermediateField (ZMod p) K := IntermediateField.frobeniusPow (ZMod p) K n
    have hcoe : (F.toSubfield : Set K) = {x : K | x ^ p ^ n - x = 0} := by
      ext x
      rw [SetLike.mem_coe, IntermediateField.mem_toSubfield, IntermediateField.mem_frobeniusPow,
        Nat.card_zmod, Set.mem_ofPred_eq, sub_eq_zero]
    have hcard : Nat.card F.toSubfield = p ^ n := by
      change Nat.card ↥(F.toSubfield : Set K) = p ^ n
      rw [Nat.card_coe_set_eq, hcoe, hncard]
    have hpos : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
    have _ : Finite F.toSubfield := Nat.finite_of_card_ne_zero (hcard.trans_ne hpos.ne')
    let _ : Fintype F.toSubfield := Fintype.ofFinite F.toSubfield
    let _ : Fintype (GaloisField p n) := Fintype.ofFinite (GaloisField p n)
    refine ⟨F.toSubfield, ⟨FiniteField.ringEquivOfCardEq ?_⟩⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard,
      GaloisField.card p n (NeZero.ne n)]

/-- Over any field `K` of prime characteristic `p`, the Frobenius ring endomorphism
`frobenius K p` sending `x` to `x ^ p` is injective. -/
theorem frobenius_injective {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    Function.Injective (frobenius K p) :=
  (frobenius K p).injective

/-- Over any finite field `K` of prime characteristic `p`, the Frobenius ring endomorphism
`frobenius K p` is surjective. -/
theorem frobenius_surjective_of_finite {K : Type*} [Field K] [Finite K] (p : ℕ) [Fact p.Prime]
    [CharP K p] :
    Function.Surjective (frobenius K p) :=
  Finite.injective_iff_surjective.mp (frobenius_injective p)

private lemma frobenius_iterate_apply {R : Type*} [CommSemiring R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (k : ℕ) (x : R) :
    (frobenius R p)^[k] x = x ^ p ^ k := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, frobenius_def, ih, ← pow_mul, ← pow_succ']

/-- In a field `K` of prime characteristic `p`, any subfield `E` ring-isomorphic to
`GaloisField p n` (with `n ≠ 0`) coincides as a subset of `K` with the fixed-point set of the
`n`-th iterate `(frobenius K p)^[n]`. -/
theorem subfield_coe_eq_setOf_iterate_frobenius_eq {K : Type*} [Field K] (p n : ℕ) [Fact p.Prime]
    [NeZero n] [CharP K p] (E : Subfield K) (hE : Nonempty (E ≃+* GaloisField p n)) :
    (E : Set K) = {x : K | (frobenius K p)^[n] x = x} := by
  rw [subfield_coe_eq_setOf_pow_sub_eq_zero p n E hE]
  ext x
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, frobenius_iterate_apply, sub_eq_zero]

/-- A field `K` of prime characteristic `p` contains a subfield ring-isomorphic to
`GaloisField p n` (with `n ≠ 0`) if and only if the `n`-th iterate `(frobenius K p)^[n]` has
exactly `p ^ n` fixed points in `K`. -/
theorem exists_subfield_ringEquiv_galoisField_iff_iterate_frobenius {K : Type*} [Field K]
    (p n : ℕ) [Fact p.Prime] [NeZero n] [CharP K p] :
    (∃ E : Subfield K, Nonempty (E ≃+* GaloisField p n)) ↔
      {x : K | (frobenius K p)^[n] x = x}.ncard = p ^ n := by
  have hset : {x : K | (frobenius K p)^[n] x = x} = {x : K | x ^ p ^ n - x = 0} := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, frobenius_iterate_apply, sub_eq_zero]
  rw [exists_subfield_ringEquiv_galoisField_iff, hset, and_iff_right ‹CharP K p›]

/-- On `GaloisField 2 2` with `p = 2` and `n = 1` (`q = 2 ^ 1 = 2`), a subfield isomorphic to
`GaloisField 2 1` exists, while the `q`-th iterate `(frobenius (GaloisField 2 2) 2)^[2 ^ 1]` fixes
all `4` elements of `GaloisField 2 2` rather than `2 ^ 1 = 2` elements. -/
theorem iterate_frobenius_pow_card_counterexample :
    (∃ E : Subfield (GaloisField 2 2), Nonempty (E ≃+* GaloisField 2 1)) ∧
      {x : GaloisField 2 2 |
        (frobenius (GaloisField 2 2) 2)^[2 ^ 1] x = x}.ncard = 4 ∧
      {x : GaloisField 2 2 |
        (frobenius (GaloisField 2 2) 2)^[2 ^ 1] x = x}.ncard ≠ 2 ^ 1 := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  let _ : Fintype (GaloisField 2 1) := Fintype.ofFinite (GaloisField 2 1)
  have hcard22 : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 two_ne_zero
  have hsub : ∃ E : Subfield (GaloisField 2 2), Nonempty (E ≃+* GaloisField 2 1) := by
    let _ : Fintype (⊥ : Subfield (GaloisField 2 2)) :=
      Subfield.fintypeBot (GaloisField 2 2) 2
    refine ⟨⊥, ⟨FiniteField.ringEquivOfCardEq ?_⟩⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Subfield.card_bot (GaloisField 2 2) 2, GaloisField.card 2 1 one_ne_zero, pow_one]
  have huniv : {x : GaloisField 2 2 |
      (frobenius (GaloisField 2 2) 2)^[2 ^ 1] x = x} = Set.univ := by
    ext x
    rw [Set.mem_ofPred_eq, frobenius_iterate_apply]
    simp only [Set.mem_univ, iff_true]
    have hpow : (2 : ℕ) ^ 2 ^ 1 = Fintype.card (GaloisField 2 2) := by
      rw [← Nat.card_eq_fintype_card, hcard22]
      rfl
    rw [hpow]
    exact FiniteField.pow_card x
  have hncard : {x : GaloisField 2 2 |
      (frobenius (GaloisField 2 2) 2)^[2 ^ 1] x = x}.ncard = 4 := by
    rw [huniv, Set.ncard_univ, hcard22]
  exact ⟨hsub, hncard, by rw [hncard]; decide⟩

end FiniteField

/-! ### 2. Multiplicative Groups, Generators, and Subfield Divisibility -/

namespace GaloisField

/-- For every prime `p` and nonzero `n : ℕ`, the multiplicative group `(GaloisField p n)ˣ` is
cyclic of cardinality `p ^ n - 1`. -/
theorem isCyclic_units_and_natCard (p n : ℕ) [Fact p.Prime] [NeZero n] :
    IsCyclic (GaloisField p n)ˣ ∧ Nat.card (GaloisField p n)ˣ = p ^ n - 1 :=
  ⟨inferInstance, by rw [Nat.card_units, GaloisField.card p n (NeZero.ne n)]⟩

end GaloisField

namespace FiniteField

/-- The multiplicative group `Fˣ` of any finite field `F` is cyclic of cardinality
`Nat.card F - 1`. -/
theorem isCyclic_units_and_natCard (F : Type*) [Field F] [Finite F] :
    IsCyclic Fˣ ∧ Nat.card Fˣ = Nat.card F - 1 :=
  ⟨inferInstance, by rw [Nat.card_units]⟩

/-- Every finite field `F` contains an element `a` such that every nonzero element `b : F` can be
written as `b = a ^ m` for some positive natural number `m > 0`. -/
theorem exists_pow_generator (F : Type*) [Field F] [Finite F] :
    ∃ a : F, ∀ b : F, b ≠ 0 → ∃ m : ℕ, 0 < m ∧ b = a ^ m := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Fˣ)
  refine ⟨(u : F), fun b hb ↦ ?_⟩
  obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr (hu (Units.mk0 b hb))
  dsimp only at hk
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [pow_zero] at hk
    refine ⟨orderOf u, orderOf_pos u, ?_⟩
    have hu1 : u ^ orderOf u = Units.mk0 b hb := (pow_orderOf_eq_one u).trans hk
    simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using congrArg Units.val hu1.symm
  · refine ⟨k, Nat.pos_of_ne_zero hk0, ?_⟩
    simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using congrArg Units.val hk.symm

end FiniteField

namespace IsCyclic

private lemma exists_linear_combination_dvd_tuple :
    ∀ {n : ℕ} (e : Fin n → ℤ),
      ∃ (d : ℤ) (k : Fin n → ℤ),
        d = ∑ j : Fin n, e j * k j ∧ ∀ i : Fin n, d ∣ e i
  | 0, _ => ⟨0, 0, by simp, fun i ↦ Fin.elim0 i⟩
  | n + 1, e => by
    obtain ⟨d₀, k₀, hd₀, hdvd₀⟩ :=
      exists_linear_combination_dvd_tuple (fun j : Fin n ↦ e j.castSucc)
    let a := Int.gcdA d₀ (e (Fin.last n))
    let b := Int.gcdB d₀ (e (Fin.last n))
    let d : ℤ := Int.gcd d₀ (e (Fin.last n))
    let k : Fin (n + 1) → ℤ := Fin.snoc (fun j ↦ k₀ j * a) b
    refine ⟨d, k, ?_, ?_⟩
    · rw [Fin.sum_univ_castSucc]
      simp only [k, Fin.snoc_castSucc, Fin.snoc_last, ← mul_assoc, ← Finset.sum_mul, ← hd₀]
      exact Int.gcd_eq_gcd_ab d₀ (e (Fin.last n))
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · exact Int.gcd_dvd_right d₀ (e (Fin.last n))
      · exact dvd_trans (Int.gcd_dvd_left d₀ (e (Fin.last n))) (hdvd₀ j)

private lemma prod_zpow_eq_zpow_sum {G : Type*} [CommGroup G] {ι : Type*} (s : Finset ι) (g : G)
    (f : ι → ℤ) :
    (∏ j ∈ s, g ^ f j) = g ^ (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, zpow_add, ih]

/-- Given any `n`-tuple `m : Fin n → G` in a commutative cyclic group `G`, there exists an integer
exponent tuple `k : Fin n → ℤ` such that every `m i` is an integer power of the single product
`∏ j, m j ^ k j`. -/
theorem exists_prod_zpow_generates_tuple {G : Type*} [CommGroup G] [IsCyclic G] {n : ℕ}
    (m : Fin n → G) :
    ∃ k : Fin n → ℤ, ∀ i : Fin n, ∃ q : ℤ, m i = (∏ j : Fin n, m j ^ k j) ^ q := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_zpow_surjective (G := G)
  choose e he using fun i ↦ hg (m i)
  dsimp only at he
  obtain ⟨d, k, hd, hdvd⟩ := exists_linear_combination_dvd_tuple e
  refine ⟨k, fun i ↦ ?_⟩
  obtain ⟨q, hq⟩ := hdvd i
  refine ⟨q, ?_⟩
  have hprod : (∏ j : Fin n, m j ^ k j) = g ^ d := by
    have hterm : ∀ j : Fin n, m j ^ k j = g ^ (e j * k j) := fun j ↦ by
      rw [← he j, ← zpow_mul]
    simp_rw [hterm]
    rw [prod_zpow_eq_zpow_sum, ← hd]
  rw [hprod, ← zpow_mul, ← hq, he i]

end IsCyclic

namespace FiniteField

/-- For any tuple of units `m : Fin n → Fˣ` in a finite field `F` over `ZMod p`, the intermediate
field generated over `ZMod p` by the entries `(m j : F)` equals the simple extension generated by a
single integer-power product `∏ j, (m j : F) ^ k j`. -/
theorem exists_prod_zpow_units_adjoin_eq {F : Type*} [Field F] [Finite F] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) F] {n : ℕ} (m : Fin n → Fˣ) :
    ∃ k : Fin n → ℤ,
      IntermediateField.adjoin (ZMod p) (Set.range fun j ↦ (m j : F)) =
        IntermediateField.adjoin (ZMod p) {∏ j : Fin n, (m j : F) ^ k j} := by
  obtain ⟨k, hk⟩ := IsCyclic.exists_prod_zpow_generates_tuple m
  refine ⟨k, le_antisymm ?_ ?_⟩
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    obtain ⟨q, hq⟩ := hk i
    have hval : (m i : F) = (∏ j : Fin n, (m j : F) ^ k j) ^ q := by
      have hq' := congrArg Units.val hq
      simpa only [Units.val_zpow_eq_zpow_val, Units.coe_prod] using hq'
    dsimp only
    rw [SetLike.mem_coe, hval]
    exact zpow_mem (IntermediateField.mem_adjoin_simple_self (ZMod p) _) q
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    refine prod_mem fun j _ ↦ zpow_mem ?_ (k j)
    exact IntermediateField.subset_adjoin (ZMod p) (Set.range fun i ↦ (m i : F)) ⟨j, rfl⟩

/-- For any tuple `m : Fin n → F` in a finite field `F` over `ZMod p`, there exist natural-number
exponents `k : Fin n → ℕ` (with `k j = 0` whenever `m j = 0`) such that the intermediate field
generated over `ZMod p` by `Set.range m` equals the simple extension generated by the product
`∏ j, m j ^ k j`. -/
theorem exists_prod_pow_adjoin_eq {F : Type*} [Field F] [Finite F] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) F] {n : ℕ} (m : Fin n → F) :
    ∃ k : Fin n → ℕ, (∀ j, m j = 0 → k j = 0) ∧
      IntermediateField.adjoin (ZMod p) (Set.range m) =
        IntermediateField.adjoin (ZMod p) {∏ j : Fin n, m j ^ k j} := by
  classical
  let u : Fin n → Fˣ := fun j ↦ if hj : m j = 0 then 1 else Units.mk0 (m j) hj
  have hadj_u : IntermediateField.adjoin (ZMod p) (Set.range m) =
      IntermediateField.adjoin (ZMod p) (Set.range fun j ↦ (u j : F)) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe]
      by_cases hj : m j = 0
      · rw [hj]
        exact zero_mem _
      · have hu : m j = (u j : F) := by simp [u, hj]
        rw [hu]
        exact IntermediateField.subset_adjoin (ZMod p) _ ⟨j, rfl⟩
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe]
      by_cases hj : m j = 0
      · simp [u, hj, one_mem]
      · have hu : (u j : F) = m j := by simp [u, hj]
        dsimp only
        rw [hu]
        exact IntermediateField.subset_adjoin (ZMod p) (Set.range m) ⟨j, rfl⟩
  obtain ⟨k_int, hk_int⟩ := exists_prod_zpow_units_adjoin_eq p u
  let _ : Fintype Fˣ := Fintype.ofFinite Fˣ
  let N : ℕ := Fintype.card Fˣ
  have hNpos : (0 : ℤ) < N := Nat.cast_pos.mpr Fintype.card_pos
  let k : Fin n → ℕ := fun j ↦ if m j = 0 then 0 else (k_int j % (N : ℤ)).toNat
  refine ⟨k, fun j hj ↦ by simp [k, hj], ?_⟩
  have hterm : ∀ j : Fin n, m j ^ k j = (u j : F) ^ k_int j := by
    intro j
    by_cases hj : m j = 0
    · simp [k, u, hj]
    · have hk_eq : k j = (k_int j % (N : ℤ)).toNat := by simp [k, hj]
      have hu_eq : u j = Units.mk0 (m j) hj := by simp [u, hj]
      rw [hk_eq, hu_eq]
      have hnonneg : 0 ≤ k_int j % (N : ℤ) := Int.emod_nonneg (k_int j) hNpos.ne'
      have hu_pow :
          (Units.mk0 (m j) hj) ^ ((k_int j % (N : ℤ)).toNat) =
            (Units.mk0 (m j) hj) ^ (k_int j) := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg]
        conv_rhs => rw [← Int.emod_add_mul_ediv (k_int j) N]
        rw [zpow_add, zpow_mul, zpow_natCast, pow_card_eq_one, one_zpow, mul_one]
      simpa only [Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val, Units.val_mk0] using
        congrArg Units.val hu_pow
  rw [hadj_u, hk_int]
  simp_rw [hterm]

end FiniteField

namespace Nat

/-- For natural numbers `a, s, t` with `1 < a` and `0 < s`, `a ^ s - 1` divides `a ^ t - 1` if and
only if `s` divides `t`. -/
theorem pow_sub_one_dvd_pow_sub_one_iff_dvd {a s t : ℕ} (ha : 1 < a) (hs : 0 < s) :
    a ^ s - 1 ∣ a ^ t - 1 ↔ s ∣ t := by
  refine ⟨fun hdvd ↦ ?_, fun h ↦ Nat.pow_sub_one_dvd_pow_sub_one a h⟩
  let q := t / s
  let r := t % s
  have htr : s * q + r = t := Nat.div_add_mod t s
  have hid : (a ^ (s * q) - 1) * a ^ r + (a ^ r - 1) = a ^ t - 1 := by
    have h1 : 1 ≤ a ^ (s * q) := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ a ^ r := Nat.one_le_pow _ _ (by omega)
    have h3 : 1 ≤ a ^ t := Nat.one_le_pow _ _ (by omega)
    zify [h1, h2, h3]
    rw [← htr, pow_add]
    ring
  have hdvd_sq : a ^ s - 1 ∣ (a ^ (s * q) - 1) * a ^ r :=
    dvd_mul_of_dvd_left (Nat.pow_sub_one_dvd_pow_sub_one a (dvd_mul_right s q)) (a ^ r)
  have hdvd_r : a ^ s - 1 ∣ a ^ r - 1 := by
    rw [← hid] at hdvd
    exact (Nat.dvd_add_right hdvd_sq).mp hdvd
  have hr_lt : r < s := Nat.mod_lt t hs
  have hpow_lt : a ^ r - 1 < a ^ s - 1 :=
    Nat.sub_lt_sub_right (Nat.one_le_pow r a (by omega)) (Nat.pow_lt_pow_right ha hr_lt)
  have hr0 : a ^ r - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_r hpow_lt
  have har1 : a ^ r ≤ 1 := Nat.sub_eq_zero_iff_le.mp hr0
  have hr_eq : r = 0 := by
    by_contra hr_ne
    have hgt : 1 < a ^ r := Nat.one_lt_pow hr_ne ha
    omega
  exact Nat.dvd_of_mod_eq_zero hr_eq

end Nat

namespace Int

/-- For integers `a, s, t` with `1 < a`, `0 < s`, and `0 ≤ t`, `a ^ s.toNat - 1` divides
`a ^ t.toNat - 1` if and only if `t = k * s` for some nonnegative integer `k ≥ 0`. -/
theorem pow_sub_one_dvd_pow_sub_one_iff {a s t : ℤ} (ha : 1 < a) (hs : 0 < s) (ht : 0 ≤ t) :
    (a ^ s.toNat - 1) ∣ (a ^ t.toNat - 1) ↔ ∃ k : ℤ, 0 ≤ k ∧ t = k * s := by
  have ha_nat : 1 < a.toNat := by omega
  have hs_nat : 0 < s.toNat := by omega
  have ha_eq : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
  have h1s : 1 ≤ a.toNat ^ s.toNat := Nat.one_le_pow _ _ (by omega)
  have h1t : 1 ≤ a.toNat ^ t.toNat := Nat.one_le_pow _ _ (by omega)
  have hdvd_iff :
      (a ^ s.toNat - 1) ∣ (a ^ t.toNat - 1) ↔
        a.toNat ^ s.toNat - 1 ∣ a.toNat ^ t.toNat - 1 := by
    rw [← Int.natCast_dvd_natCast, Nat.cast_sub h1s, Nat.cast_sub h1t]
    simp [ha_eq]
  rw [hdvd_iff, Nat.pow_sub_one_dvd_pow_sub_one_iff_dvd ha_nat hs_nat]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, Nat.cast_nonneg k, ?_⟩
    have ht_eq : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht
    have hs_eq : (s.toNat : ℤ) = s := Int.toNat_of_nonneg hs.le
    have hk_int : (t.toNat : ℤ) = (k : ℤ) * (s.toNat : ℤ) := by
      rw [hk, Nat.cast_mul, mul_comm]
    rwa [ht_eq, hs_eq] at hk_int
  · rintro ⟨k, hk0, htk⟩
    refine ⟨k.toNat, ?_⟩
    have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
    have ht_eq : (t.toNat : ℤ) = (s.toNat : ℤ) * (k.toNat : ℤ) := by
      rw [Int.toNat_of_nonneg ht, Int.toNat_of_nonneg hs.le, hk_eq, mul_comm, htk]
    exact_mod_cast ht_eq

end Int

namespace GaloisField

/-- For prime `p` and nonzero `k, n : ℕ`, there exists a ring homomorphism
`GaloisField p k →+* GaloisField p n` if and only if `k ∣ n`. -/
theorem nonempty_ringHom_iff_dvd (p k n : ℕ) [Fact p.Prime] [NeZero k] [NeZero n] :
    Nonempty (GaloisField p k →+* GaloisField p n) ↔ k ∣ n := by
  have halg :
      Nonempty (GaloisField p k →+* GaloisField p n) ↔
        Nonempty (GaloisField p k →ₐ[ZMod p] GaloisField p n) := by
    constructor
    · rintro ⟨f⟩
      have hhom : f.comp (algebraMap (ZMod p) (GaloisField p k)) =
          algebraMap (ZMod p) (GaloisField p n) := Subsingleton.elim _ _
      exact ⟨{ toRingHom := f, commutes' := fun r ↦ DFunLike.congr_fun hhom r }⟩
    · rintro ⟨f⟩
      exact ⟨f.toRingHom⟩
  rw [halg, FiniteField.nonempty_algHom_iff_finrank_dvd, GaloisField.finrank p (NeZero.ne k),
    GaloisField.finrank p (NeZero.ne n)]

/-- For prime `p` and nonzero `k, n : ℕ`, `GaloisField p n` contains a subfield ring-isomorphic to
`GaloisField p k` if and only if `k ∣ n`. -/
theorem exists_subfield_ringEquiv_iff_dvd (p k n : ℕ) [Fact p.Prime] [NeZero k] [NeZero n] :
    (∃ E : Subfield (GaloisField p n), Nonempty (E ≃+* GaloisField p k)) ↔ k ∣ n := by
  rw [← nonempty_ringHom_iff_dvd p k n]
  constructor
  · rintro ⟨E, ⟨e⟩⟩
    exact ⟨E.subtype.comp e.symm.toRingHom⟩
  · rintro ⟨f⟩
    exact ⟨f.fieldRange,
      ⟨(RingEquiv.ofBijective f.rangeRestrictField (RingHom.rangeRestrictField_bijective f)).symm⟩⟩

end GaloisField

/-! ### 3. Finite Extensions of Finite Fields, Splitting Fields, and Intermediate Degrees -/

namespace FiniteField

/-- For any finite field `K` of prime characteristic `p` and nonzero `n : ℕ`,
`FiniteField.Extension K p n` has degree `n` over `K`, cardinality `Nat.card K ^ n`, and is a
splitting field of `X ^ Nat.card K ^ n - X` over `K`. -/
theorem finrank_extension_eq (K : Type*) [Field K] [Finite K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (n : ℕ) [NeZero n] :
    Module.finrank K (FiniteField.Extension K p n) = n ∧
      Nat.card (FiniteField.Extension K p n) = Nat.card K ^ n ∧
      Polynomial.IsSplittingField K (FiniteField.Extension K p n)
        (Polynomial.X ^ Nat.card K ^ n - Polynomial.X) :=
  ⟨FiniteField.finrank_extension K p n, FiniteField.natCard_extension K p n, inferInstance⟩

private lemma isSplittingField_X_pow_natCard_pow_sub_X_of_finrank_eq (K F : Type*) [Field K]
    [Finite K] [Field F] [Algebra K F] {n : ℕ} [NeZero n] (hF : Module.finrank K F = n) :
    Polynomial.IsSplittingField K F (Polynomial.X ^ Nat.card K ^ n - Polynomial.X) := by
  have _ : Module.Finite K F := Module.finite_of_finrank_pos (hF ▸ NeZero.pos n)
  have _ : Finite F := Module.finite_of_finite K
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = Nat.card K ^ n := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := K) (V := F), hF]
  rw [← hcard]
  exact FiniteField.isSplittingField_sub F K

/-- Any two extensions `F` and `F₁` of degree `n ≠ 0` over a finite field `K` are splitting fields
of `X ^ Nat.card K ^ n - X` over `K` and are `K`-algebra isomorphic. -/
theorem nonempty_algEquiv_of_finrank_eq (K F F₁ : Type*) [Field K] [Finite K] [Field F]
    [Algebra K F] [Field F₁] [Algebra K F₁] {n : ℕ} [NeZero n] (hF : Module.finrank K F = n)
    (hF₁ : Module.finrank K F₁ = n) :
    Polynomial.IsSplittingField K F (Polynomial.X ^ Nat.card K ^ n - Polynomial.X) ∧
      Nonempty (F ≃ₐ[K] F₁) := by
  have hsplitF := isSplittingField_X_pow_natCard_pow_sub_X_of_finrank_eq K F hF
  have hsplitF₁ := isSplittingField_X_pow_natCard_pow_sub_X_of_finrank_eq K F₁ hF₁
  refine ⟨hsplitF, ⟨(Polynomial.IsSplittingField.algEquiv F
      (Polynomial.X ^ Nat.card K ^ n - Polynomial.X)).trans
    (Polynomial.IsSplittingField.algEquiv F₁
      (Polynomial.X ^ Nat.card K ^ n - Polynomial.X)).symm⟩⟩

/-- Any two splitting fields `F` and `F₁` of `X ^ Nat.card K ^ n - X` over a field `K` are
isomorphic as `K`-algebras. -/
theorem nonempty_algEquiv_of_isSplittingField_X_pow_sub_X (K F F₁ : Type*) [Field K]
    [Field F] [Algebra K F] [Field F₁] [Algebra K F₁] (n : ℕ)
    [Polynomial.IsSplittingField K F (Polynomial.X ^ Nat.card K ^ n - Polynomial.X)]
    [Polynomial.IsSplittingField K F₁ (Polynomial.X ^ Nat.card K ^ n - Polynomial.X)] :
    Nonempty (F ≃ₐ[K] F₁) :=
  ⟨(Polynomial.IsSplittingField.algEquiv F
      (Polynomial.X ^ Nat.card K ^ n - Polynomial.X)).trans
    (Polynomial.IsSplittingField.algEquiv F₁
      (Polynomial.X ^ Nat.card K ^ n - Polynomial.X)).symm⟩

/-- If `K` is a field of cardinality `p ^ s` (`p` prime) and `F / K` has degree `n ≠ 0`, then `F`
has cardinality `(p ^ s) ^ n = p ^ (s * n)` and is `ZMod p`-algebra isomorphic to
`GaloisField p (s * n)` for any `ZMod p`-algebra structure on `F`. -/
theorem natCard_and_algEquiv_galoisField_of_finrank_eq {K F : Type*} [Field K] [Field F]
    [Algebra K F] (p s n : ℕ) [Fact p.Prime] [NeZero n] (hK : Nat.card K = p ^ s)
    (hF : Module.finrank K F = n) :
    Nat.card F = (p ^ s) ^ n ∧ Nat.card F = p ^ (s * n) ∧
      ∀ [Algebra (ZMod p) F], Nonempty (F ≃ₐ[ZMod p] GaloisField p (s * n)) := by
  have hpos_s : 0 < p ^ s := pow_pos (Fact.out : p.Prime).pos s
  have _ : Finite K := Nat.finite_of_card_ne_zero (hK.trans_ne hpos_s.ne')
  have _ : Module.Finite K F := Module.finite_of_finrank_pos (hF ▸ NeZero.pos n)
  have _ : Finite F := Module.finite_of_finite K
  have hcard1 : Nat.card F = (p ^ s) ^ n := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := F), hK, hF]
  have hcard2 : Nat.card F = p ^ (s * n) := hcard1.trans (pow_mul p s n).symm
  exact ⟨hcard1, hcard2,
    fun [Algebra (ZMod p) F] ↦ ⟨GaloisField.algEquivGaloisField p (s * n) hcard2⟩⟩

/-- In any extension of fields `F / K` with `F` finite, for every divisor `k` of
`Module.finrank K F` there exists a unique intermediate field `B : IntermediateField K F` of degree
`Module.finrank K B = k` over `K`. -/
theorem existsUnique_intermediateField_of_finrank_dvd {K F : Type*} [Field K] [Field F] [Finite F]
    [Algebra K F] {k : ℕ} (hk : k ∣ Module.finrank K F) :
    ∃! B : IntermediateField K F, Module.finrank K B = k := by
  have _ : Finite K := Finite.of_injective _ (algebraMap K F).injective
  refine ⟨IntermediateField.frobeniusPow K F k,
    IntermediateField.finrank_frobeniusPow_of_dvd hk, fun B hB ↦ ?_⟩
  exact IntermediateField.finrank_injective
    (hB.trans (IntermediateField.finrank_frobeniusPow_of_dvd hk).symm)

/-- In any extension of fields `F / K` with `F` finite, an intermediate field of degree `k` over
`K` exists if and only if `k` divides `Module.finrank K F`. -/
theorem exists_intermediateField_finrank_eq_iff_dvd {K F : Type*} [Field K] [Field F] [Finite F]
    [Algebra K F] (k : ℕ) :
    (∃ B : IntermediateField K F, Module.finrank K B = k) ↔ k ∣ Module.finrank K F := by
  refine ⟨fun ⟨B, hB⟩ ↦ ?_, fun hk ↦ (existsUnique_intermediateField_of_finrank_dvd hk).exists⟩
  rw [← hB, ← Module.finrank_mul_finrank K B F]
  exact dvd_mul_right _ _

end FiniteField

end Papers.arxiv_2604_08640
