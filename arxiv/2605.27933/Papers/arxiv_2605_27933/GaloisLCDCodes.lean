module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Somphong Jitman and Panthakan Boonsuriyatham,
"Good Integers: (T,k)-Subclasses and Applications to Galois Duality in Coding Theory",
arXiv:2605.27933 (v1), https://arxiv.org/abs/2605.27933. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.RingTheory.Multiplicity
public import Papers.arxiv_2605_27933.SimpleRootReciprocal

import Mathlib.FieldTheory.Perfect

/-!
# Galois LCD Cyclic Codes of Repeated-Root Length

For a finite field `F` of cardinality `q ^ k` with prime-power base `q = p ^ m` (`p` prime,
`0 < m`) and repeated-root code length `n = n₀ * p ^ r` (`gcd(n₀, p) = 1`), the ambient polynomial
factors as `X ^ (n₀ * p ^ r) - 1 = (X ^ n₀ - 1) ^ (p ^ r)`. Grouping the `q ^ k`-cyclotomic
factors of `X ^ n₀ - 1` along any transversal `Ω` of the `σ`-orbits (`σ(Q) = -q ^ T Q`) separates
the singleton-orbit `θ`-self-reciprocal irreducible factors `f_Q` (`Q ∈ Ω₁`) from the orbit
products `F_Q = ∏_{R ∈ O(Q)} f_R` (`Q ∈ Ω₂`), each of which is itself `θ`-self-reciprocal.

A cyclic code `⟨g(x)⟩` of length `n = n₀ * p ^ r` over `F` is `θ`-LCD if and only if `g(x)` is a
product of `f_Q(x) ^ (p ^ r)` over a subset `J₁ ⊆ Ω₁` and `F_Q(x) ^ (p ^ r)` over a subset
`J₂ ⊆ Ω₂` (equivalently, each `f_Q` for `Q ∈ Ω₁` and each `F_Q` for `Q ∈ Ω₂` enters `g(x)` with
exponent `0` or `p ^ r`). Consequently, there are `2 ^ (|Ω₁| + |Ω₂|)` Galois LCD cyclic codes of
length `n = n₀ * p ^ r` over `F`. Specializing to `GaloisField 2 4` (`q = 2`, `k = 4`, `T = 1`) at
length `34 = 17 * 2` yields the explicit `8` generator polynomials `(X - 1) ^ ε₀ A ^ ε₁ B ^ ε₂`
with `ε₀, ε₁, ε₂ ∈ {0, 2}`. All results are proved under standard Lean axioms.

## Main declarations

* `X_pow_mul_prime_pow_sub_one`, `X_pow_mul_prime_pow_sub_one_eq_prod_separate`: repeated-root
  identity `X ^ (n₀ * p ^ r) - 1 = (X ^ n₀ - 1) ^ (p ^ r)` and separated cyclotomic expansion.
* `orbitFactor`, `monic_orbitFactor`, `coeff_zero_orbitFactor_ne_zero`,
  `isGaloisSelfReciprocal_orbitFactor`, `galoisReciprocal_orbitFactor`,
  `X_pow_mul_prime_pow_sub_one_eq_prod_orbitFactor`: the orbit product
  `F_Q(x) = ∏_{R ∈ O(Q)} f_R(x)`, its `θ`-self-reciprocity, and the grouped factorization of
  `X ^ (n₀ * p ^ r) - 1`.
* `isGaloisLCD_cyclicCodeOfGenPoly_repeatedRoot_iff`,
  `isGaloisLCD_cyclicCodeOfGenPoly_repeatedRoot_iff_exponents`,
  `emultiplicity_of_isGaloisLCD_cyclicCodeOfGenPoly`, `card_isGaloisLCD_cyclicCodes`: generator
  characterizations and `2 ^ (|Ω₁| + |Ω₂|)` enumeration of Galois LCD cyclic codes.
* `z34_X_pow_34_sub_one_galoisLCD_eq`, `z34_isGaloisLCD_cyclicCodeOfGenPoly_T1_iff`,
  `z34_monic_dvd_isGaloisLCD_T1_of_mem`, `z34_isGaloisLCD_examples_T1`,
  `z34_card_isGaloisLCD_cyclicCodes_T1`: length-`34` `θ₁`-LCD cyclic codes over
  `GaloisField 2 4`.

## Source correspondence

Formalizes Section 5.3 of Somphong Jitman and Panthakan Boonsuriyatham, *Good Integers:
`(T,k)`-Subclasses and Applications to Galois Duality in Coding Theory*, `arXiv:2605.27933v1`:
* `\eqref{xn-1-expan}`, `\eqref{eq-xn-1}`: `X_pow_mul_prime_pow_sub_one`,
  `X_pow_mul_prime_pow_sub_one_eq_prod_separate`, `orbitFactor`,
  `isGaloisSelfReciprocal_orbitFactor`, `galoisReciprocal_orbitFactor`,
  `X_pow_mul_prime_pow_sub_one_eq_prod_orbitFactor`.
* `\label{thm:lcd-rr}`, `\eqref{gen-LCD}`, and the multiplicity consequence:
  `isGaloisLCD_cyclicCodeOfGenPoly_repeatedRoot_iff`,
  `isGaloisLCD_cyclicCodeOfGenPoly_repeatedRoot_iff_exponents`,
  `emultiplicity_of_isGaloisLCD_cyclicCodeOfGenPoly`, `card_isGaloisLCD_cyclicCodes`.
* Example 7 (`n = 34` over `F_{16}` for `T = 1`): `z34_X_pow_34_sub_one_galoisLCD_eq`,
  `z34_isGaloisLCD_cyclicCodeOfGenPoly_T1_iff`, `z34_monic_dvd_isGaloisLCD_T1_of_mem`,
  `z34_isGaloisLCD_examples_T1`, `z34_card_isGaloisLCD_cyclicCodes_T1`.
-/

public section

namespace Papers.arxiv_2605_27933

open Polynomial

/-! ### Repeated-root expansion and `θ`-self-reciprocal orbit factors `F_Q(x)` -/

private lemma ringChar_eq_of_card_eq_prime_pow {F : Type*} [Field F] [Fintype F] {p m q k : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hq_eq : q = p ^ m) (hF : Fintype.card F = q ^ k) :
    ringChar F = p := by
  have hq : IsPrimePow q := hq_eq ▸ hp.isPrimePow.pow hm.ne'
  obtain ⟨m', _, hpow⟩ := exists_ringChar_pow_eq hq hF
  have hdvd : p ∣ (ringChar F) ^ m' := by
    rw [hpow, hq_eq]
    exact dvd_pow_self p hm.ne'
  exact ((Nat.prime_dvd_prime_iff_eq hp (CharP.char_is_prime F (ringChar F))).mp
    (hp.dvd_of_dvd_pow hdvd)).symm

private lemma coprime_of_coprime_prime_pow {n₀ p m q : ℕ} (hq_eq : q = p ^ m)
    (hcop : Nat.Coprime n₀ p) : Nat.Coprime n₀ q :=
  hq_eq ▸ hcop.pow_right m

private lemma neZero_mul_prime_pow (n₀ : ℕ) [NeZero n₀] {p : ℕ} (hp : p.Prime) (r : ℕ) :
    NeZero (n₀ * p ^ r) :=
  ⟨Nat.mul_ne_zero (NeZero.ne n₀) (pow_ne_zero r hp.ne_zero)⟩

private lemma coprime_exponent_zmod_local {n₀ q : ℕ} [NeZero n₀] (hcop : Nat.Coprime n₀ q) :
    Nat.Coprime q (AddMonoid.exponent (ZMod n₀)) :=
  (coprime_card_iff_coprime_exponent (G := ZMod n₀)).mp (by simpa [ZMod.card] using hcop.symm)

private lemma coprime_of_isPrimitiveRoot_local {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {q k n₀ : ℕ} [NeZero n₀] (hq : IsPrimePow q) (hF : Fintype.card F = q ^ k)
    {ζ : E} (hζ : IsPrimitiveRoot ζ n₀) : Nat.Coprime n₀ q := by
  have hpF : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have hnE : NeZero (n₀ : E) := hζ.neZero'
  have hnF : (n₀ : F) ≠ 0 := fun h0 ↦
    hnE.out (by rw [← map_natCast (algebraMap F E), h0, map_zero])
  have hndvd : ¬ ringChar F ∣ n₀ := (CharP.cast_eq_zero_iff F (ringChar F) n₀).not.mp hnF
  obtain ⟨m, _, rfl⟩ := exists_ringChar_pow_eq hq hF
  exact ((hpF.coprime_iff_not_dvd.mpr hndvd).symm).pow_right m

/-- Over a finite field `F` of cardinality `q ^ k` with `q = p ^ m` (`p` prime, `0 < m`),
`X ^ (n₀ * p ^ r) - 1 = (X ^ n₀ - 1) ^ (p ^ r)`. -/
theorem X_pow_mul_prime_pow_sub_one {F : Type*} [Field F] [Fintype F] {p m q k : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hq_eq : q = p ^ m) (hF : Fintype.card F = q ^ k)
    (n₀ r : ℕ) :
    (X ^ (n₀ * p ^ r) - 1 : F[X]) = (X ^ n₀ - 1) ^ (p ^ r) := by
  have hchar : CharP F p := ringChar.eq_iff.mp (ringChar_eq_of_card_eq_prime_pow hp hm hq_eq hF)
  have hp_fact : Fact p.Prime := ⟨hp⟩
  rw [sub_pow_char_pow, one_pow, ← pow_mul]

/-- Separated cyclotomic expansion of `X ^ (n₀ * p ^ r) - 1` into singleton `σ`-orbits (`Ω₁`)
and nontrivial `σ`-orbits (`Ω₂`). -/
theorem X_pow_mul_prime_pow_sub_one_eq_prod_separate {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {p m q k T n₀ : ℕ} [NeZero n₀] (hp : p.Prime) (hm : 0 < m)
    (hq_eq : q = p ^ m) (hF : Fintype.card F = q ^ k) (r : ℕ) (hcop : Nat.Coprime n₀ p)
    {ζ : E} (hζ : IsPrimitiveRoot ζ n₀) {Ω : Finset (Finset (ZMod n₀))}
    (hΩ : IsSigmaOrbitTransversal q k T Ω) :
    (X ^ (n₀ * p ^ r) - 1 : F[X]) =
      (∏ Q ∈ Ω.filter (fun Q ↦ (sigmaOrbit q k T Q).card = 1),
        cyclotomicFactor F ζ Q ^ (p ^ r)) *
      (∏ Q ∈ Ω.filter (fun Q ↦ 1 < (sigmaOrbit q k T Q).card),
        ∏ R ∈ sigmaOrbit q k T Q, cyclotomicFactor F ζ R ^ (p ^ r)) := by
  rw [X_pow_mul_prime_pow_sub_one hp hm hq_eq hF n₀ r,
    X_pow_sub_one_eq_prod_separate hF (coprime_of_coprime_prime_pow hq_eq hcop) hζ hΩ,
    mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun _ _ ↦ ?_
  rw [← Finset.prod_pow]

/-- The `σ`-orbit product polynomial `F_Q(x) = ∏_{R ∈ O(Q)} f_R(x)` in `F[X]`. -/
noncomputable def orbitFactor (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    (q k T : ℕ) {n₀ : ℕ} [NeZero n₀] (ζ : E) (Q : Finset (ZMod n₀)) : F[X] :=
  ∏ R ∈ sigmaOrbit q k T Q, cyclotomicFactor F ζ R

theorem orbitFactor_def (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    (q k T : ℕ) {n₀ : ℕ} [NeZero n₀] (ζ : E) (Q : Finset (ZMod n₀)) :
    orbitFactor F q k T ζ Q = ∏ R ∈ sigmaOrbit q k T Q, cyclotomicFactor F ζ R := by rfl

/-- For `Q ∈ cyclotomicClasses (ZMod n₀) q k`, `orbitFactor F q k T ζ Q` is monic. -/
theorem monic_orbitFactor {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {q k T n₀ : ℕ} [NeZero n₀] (hF : Fintype.card F = q ^ k) {ζ : E}
    (hζ : IsPrimitiveRoot ζ n₀) {Q : Finset (ZMod n₀)}
    (hQ : Q ∈ cyclotomicClasses (ZMod n₀) q k) :
    (orbitFactor F q k T ζ Q).Monic := by
  rw [orbitFactor_def]
  exact monic_prod_of_monic _ _ fun R hR ↦
    monic_cyclotomicFactor hF hζ (sigmaOrbit_subset_cyclotomicClasses hQ hR)

/-- For `Q ∈ cyclotomicClasses (ZMod n₀) q k`, `orbitFactor F q k T ζ Q` has nonzero constant
coefficient. -/
theorem coeff_zero_orbitFactor_ne_zero {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {q k T n₀ : ℕ} [NeZero n₀] (hF : Fintype.card F = q ^ k) {ζ : E}
    (hζ : IsPrimitiveRoot ζ n₀) {Q : Finset (ZMod n₀)}
    (hQ : Q ∈ cyclotomicClasses (ZMod n₀) q k) :
    (orbitFactor F q k T ζ Q).coeff 0 ≠ 0 := by
  rw [orbitFactor_def, coeff_zero_eq_eval_zero, eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun R hR ↦ ?_
  rw [← coeff_zero_eq_eval_zero]
  exact coeff_zero_cyclotomicFactor_ne_zero hF hζ (sigmaOrbit_subset_cyclotomicClasses hQ hR)

/-- Every orbit product `orbitFactor F q k T ζ Q` (`Q ∈ cyclotomicClasses (ZMod n₀) q k`) is
`θ`-self-reciprocal, because `σ = negPowSmulClass q T` permutes `sigmaOrbit q k T Q`. -/
theorem isGaloisSelfReciprocal_orbitFactor {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {q k T n₀ : ℕ} [NeZero n₀] (hq : IsPrimePow q) (hF : Fintype.card F = q ^ k)
    {ζ : E} (hζ : IsPrimitiveRoot ζ n₀) {Q : Finset (ZMod n₀)}
    (hQ : Q ∈ cyclotomicClasses (ZMod n₀) q k) :
    (orbitFactor F q k T ζ Q).IsGaloisSelfReciprocal (galoisAut hq hF T) := by
  have hcop : Nat.Coprime n₀ q := coprime_of_isPrimitiveRoot_local hq hF hζ
  rw [isGaloisSelfReciprocal_iff]
  refine ⟨monic_orbitFactor hF hζ hQ, coeff_zero_orbitFactor_ne_zero hF hζ hQ, ?_⟩
  rw [orbitFactor_def, Polynomial.galoisReciprocal_prod (galoisAut hq hF T) _ _ fun R hR ↦
    coeff_zero_cyclotomicFactor_ne_zero hF hζ (sigmaOrbit_subset_cyclotomicClasses hQ hR)]
  have hcongr :
      (∏ R ∈ sigmaOrbit q k T Q,
          (cyclotomicFactor F ζ R).galoisReciprocal (galoisAut hq hF T)) =
        ∏ R ∈ sigmaOrbit q k T Q, cyclotomicFactor F ζ (negPowSmulClass q T R) :=
    Finset.prod_congr rfl fun R hR ↦
      galoisReciprocal_cyclotomicFactor hq hF T hζ (sigmaOrbit_subset_cyclotomicClasses hQ hR)
  rw [hcongr]
  have hbij := bijOn_negPowSmulClass_sigmaOrbit T hcop hQ
  exact Finset.prod_nbij (negPowSmulClass q T)
    (fun R hR ↦ hbij.mapsTo hR)
    (fun R₁ hR₁ R₂ hR₂ heq ↦ hbij.injOn hR₁ hR₂ heq)
    (fun R hR ↦ hbij.surjOn hR)
    (fun _ _ ↦ rfl)

/-- For `Q ∈ cyclotomicClasses (ZMod n₀) q k`, the `θ`-reciprocal of `orbitFactor F q k T ζ Q`
equals `orbitFactor F q k T ζ Q`. -/
theorem galoisReciprocal_orbitFactor {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {q k T n₀ : ℕ} [NeZero n₀] (hq : IsPrimePow q) (hF : Fintype.card F = q ^ k)
    {ζ : E} (hζ : IsPrimitiveRoot ζ n₀) {Q : Finset (ZMod n₀)}
    (hQ : Q ∈ cyclotomicClasses (ZMod n₀) q k) :
    (orbitFactor F q k T ζ Q).galoisReciprocal (galoisAut hq hF T) = orbitFactor F q k T ζ Q :=
  (isGaloisSelfReciprocal_iff.mp (isGaloisSelfReciprocal_orbitFactor hq hF hζ hQ)).2.2

/-- Factorization of `X ^ (n₀ * p ^ r) - 1` into `(p ^ r)`-th powers of singleton-orbit factors
`f_Q` (`Q ∈ Ω₁`) and orbit products `F_Q` (`Q ∈ Ω₂`). -/
theorem X_pow_mul_prime_pow_sub_one_eq_prod_orbitFactor {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {p m q k T n₀ : ℕ} [NeZero n₀] (hp : p.Prime) (hm : 0 < m)
    (hq_eq : q = p ^ m) (hF : Fintype.card F = q ^ k) (r : ℕ) (hcop : Nat.Coprime n₀ p)
    {ζ : E} (hζ : IsPrimitiveRoot ζ n₀) {Ω : Finset (Finset (ZMod n₀))}
    (hΩ : IsSigmaOrbitTransversal q k T Ω) :
    (X ^ (n₀ * p ^ r) - 1 : F[X]) =
      (∏ Q ∈ Ω.filter (fun Q ↦ (sigmaOrbit q k T Q).card = 1),
        cyclotomicFactor F ζ Q ^ (p ^ r)) *
      (∏ Q ∈ Ω.filter (fun Q ↦ 1 < (sigmaOrbit q k T Q).card),
        orbitFactor F q k T ζ Q ^ (p ^ r)) := by
  rw [X_pow_mul_prime_pow_sub_one_eq_prod_separate hp hm hq_eq hF r hcop hζ hΩ]
  congr 1
  refine Finset.prod_congr rfl fun Q _ ↦ ?_
  rw [orbitFactor_def, Finset.prod_pow]

/-! ### Exponent decomposition over pairwise coprime monic irreducibles -/

private lemma isCoprime_of_isRelPrime_irreducible {F : Type*} [Field F] {f g : F[X]}
    (hf : Irreducible f) (hrel : IsRelPrime f g) : IsCoprime f g := by
  classical
  exact (EuclideanDomain.dvd_or_coprime f g hf).resolve_left (hf.isRelPrime_iff_not_dvd.mp hrel)

private lemma exists_pow_mul_of_monic_dvd_pow_mul {F : Type*} [Field F] {f q g : F[X]}
    (hfm : f.Monic) (hfirr : Irreducible f) (hcop : IsCoprime f q) :
    ∀ {N : ℕ}, g.Monic → g ∣ f ^ N * q →
      ∃ e ≤ N, ∃ g₁ : F[X], g₁.Monic ∧ g₁ ∣ q ∧ g = f ^ e * g₁
  | 0, hgm, hdvd => ⟨0, le_rfl, g, hgm, by simpa using hdvd, by simp⟩
  | N + 1, hgm, hdvd => by
    classical
    rcases EuclideanDomain.dvd_or_coprime f g hfirr with ⟨g', rfl⟩ | hcop_fg
    · have hg'm : g'.Monic := hfm.of_mul_monic_left hgm
      have hdvd' : g' ∣ f ^ N * q :=
        (mul_dvd_mul_iff_left hfm.ne_zero).mp (by simpa [pow_succ', mul_assoc] using hdvd)
      obtain ⟨e, he, g₁, hg₁m, hg₁q, rfl⟩ :=
        exists_pow_mul_of_monic_dvd_pow_mul hfm hfirr hcop hg'm hdvd'
      exact ⟨e + 1, Nat.succ_le_succ he, g₁, hg₁m, hg₁q, by rw [pow_succ', mul_assoc]⟩
    · have hcop_pow : IsCoprime g (f ^ (N + 1)) := hcop_fg.pow_left.symm
      exact ⟨0, Nat.zero_le _, g, hgm, hcop_pow.dvd_of_dvd_mul_left hdvd, by simp⟩

private lemma exists_exponents_of_monic_dvd_prod_pow {F ι : Type*} [Field F] {S : Finset ι}
    {P : ι → F[X]} (hmon : ∀ i ∈ S, (P i).Monic) (hirr : ∀ i ∈ S, Irreducible (P i))
    (hcop : (S : Set ι).Pairwise fun i j ↦ IsCoprime (P i) (P j)) {N : ℕ} {g : F[X]}
    (hgm : g.Monic) (hdvd : g ∣ ∏ i ∈ S, P i ^ N) :
    ∃ a : ι → ℕ, (∀ i ∈ S, a i ≤ N) ∧ g = ∏ i ∈ S, P i ^ a i := by
  classical
  induction S using Finset.induction_on generalizing g with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    have hg1 : g = 1 := eq_one_of_monic_natDegree_zero hgm
      (Nat.eq_zero_of_le_zero (by simpa using natDegree_le_of_dvd hdvd one_ne_zero))
    exact ⟨fun _ ↦ 0, by simp, by simp [hg1]⟩
  | insert x s hx ih =>
    have hxS : x ∈ insert x s := Finset.mem_insert_self x s
    have hsS : (s : Set ι) ⊆ ((insert x s : Finset ι) : Set ι) :=
      Finset.coe_subset.mpr (Finset.subset_insert x s)
    have hcop_x : IsCoprime (P x) (∏ i ∈ s, P i ^ N) :=
      IsCoprime.prod_right fun i hi ↦
        (hcop hxS (hsS hi) (ne_of_mem_of_not_mem hi hx).symm).pow_right
    rw [Finset.prod_insert hx] at hdvd
    obtain ⟨e, he, g₁, hg₁m, hg₁dvd, rfl⟩ :=
      exists_pow_mul_of_monic_dvd_pow_mul (hmon x hxS) (hirr x hxS) hcop_x hgm hdvd
    obtain ⟨a', ha'le, rfl⟩ := ih (fun i hi ↦ hmon i (hsS hi)) (fun i hi ↦ hirr i (hsS hi))
      (hcop.mono hsS) hg₁m hg₁dvd
    refine ⟨Function.update a' x e, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · simpa using he
      · simpa [ne_of_mem_of_not_mem his hx] using ha'le i his
    · rw [Finset.prod_insert hx, Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hx)]

private lemma exp_le_of_pow_mul_eq {F : Type*} [Field F] {f u v : F[X]} (hfm : f.Monic)
    (hfirr : Irreducible f) (hcop : IsCoprime f u) {e₁ e₂ : ℕ}
    (heq : f ^ e₁ * u = f ^ e₂ * v) : e₂ ≤ e₁ := by
  by_contra hlt
  push Not at hlt
  have hsub : e₂ = e₁ + (e₂ - e₁) := (Nat.add_sub_of_le hlt.le).symm
  have heq' : f ^ e₁ * u = f ^ e₁ * (f ^ (e₂ - e₁) * v) := by
    rw [← mul_assoc, ← pow_add, ← hsub, heq]
  have hu : u = f ^ (e₂ - e₁) * v := mul_left_cancel₀ (hfm.pow e₁).ne_zero heq'
  have hfdvd : f ∣ u := by
    rw [hu, show e₂ - e₁ = 1 + (e₂ - e₁ - 1) by omega, pow_add, pow_one, mul_assoc]
    exact dvd_mul_right f _
  exact hfirr.not_isUnit (hcop.isRelPrime dvd_rfl hfdvd)

private lemma eq_exponents_of_prod_pow_eq {F ι : Type*} [Field F] {S : Finset ι} {P : ι → F[X]}
    (hmon : ∀ i ∈ S, (P i).Monic) (hirr : ∀ i ∈ S, Irreducible (P i))
    (hcop : (S : Set ι).Pairwise fun i j ↦ IsCoprime (P i) (P j)) {a b : ι → ℕ}
    (heq : (∏ i ∈ S, P i ^ a i) = ∏ i ∈ S, P i ^ b i) :
    ∀ i ∈ S, a i = b i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hxS : x ∈ insert x s := Finset.mem_insert_self x s
    have hsS : (s : Set ι) ⊆ ((insert x s : Finset ι) : Set ι) :=
      Finset.coe_subset.mpr (Finset.subset_insert x s)
    rw [Finset.prod_insert hx, Finset.prod_insert hx] at heq
    have hcop_a : IsCoprime (P x) (∏ i ∈ s, P i ^ a i) :=
      IsCoprime.prod_right fun i hi ↦
        (hcop hxS (hsS hi) (ne_of_mem_of_not_mem hi hx).symm).pow_right
    have hcop_b : IsCoprime (P x) (∏ i ∈ s, P i ^ b i) :=
      IsCoprime.prod_right fun i hi ↦
        (hcop hxS (hsS hi) (ne_of_mem_of_not_mem hi hx).symm).pow_right
    have hax : a x = b x := le_antisymm
      (exp_le_of_pow_mul_eq (hmon x hxS) (hirr x hxS) hcop_b heq.symm)
      (exp_le_of_pow_mul_eq (hmon x hxS) (hirr x hxS) hcop_a heq)
    rw [hax] at heq
    have heq_s := mul_left_cancel₀ ((hmon x hxS).pow (b x)).ne_zero heq
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hax
    · exact ih (fun j hj ↦ hmon j (hsS hj)) (fun j hj ↦ hirr j (hsS hj)) (hcop.mono hsS) heq_s i his

private lemma isRelPrime_prod_pow_iff {F ι : Type*} [Field F] {S : Finset ι} {P : ι → F[X]}
    (hirr : ∀ i ∈ S, Irreducible (P i))
    (hcop : (S : Set ι).Pairwise fun i j ↦ IsCoprime (P i) (P j)) {a b : ι → ℕ} :
    IsRelPrime (∏ i ∈ S, P i ^ a i) (∏ i ∈ S, P i ^ b i) ↔
      ∀ i ∈ S, a i = 0 ∨ b i = 0 := by
  constructor
  · intro hrel i hi
    by_contra hne
    push Not at hne
    obtain ⟨ha, hb⟩ := hne
    have hdvd_a : P i ∣ ∏ j ∈ S, P j ^ a j :=
      dvd_trans (dvd_pow_self _ ha) (Finset.dvd_prod_of_mem (fun j ↦ P j ^ a j) hi)
    have hdvd_b : P i ∣ ∏ j ∈ S, P j ^ b j :=
      dvd_trans (dvd_pow_self _ hb) (Finset.dvd_prod_of_mem (fun j ↦ P j ^ b j) hi)
    exact (hirr i hi).not_isUnit (hrel hdvd_a hdvd_b)
  · intro hor
    refine (IsCoprime.prod_left fun i hi ↦ IsCoprime.prod_right fun j hj ↦ ?_).isRelPrime
    by_cases hij : i = j
    · subst hij
      rcases hor i hi with ha | hb
      · rw [ha, pow_zero]; exact isCoprime_one_left
      · rw [hb, pow_zero]; exact isCoprime_one_right
    · exact (hcop hi hj hij).pow

private lemma emultiplicity_pow_mul_of_isCoprime {F : Type*} [Field F] {u v : F[X]}
    (hum : u.Monic) (hnu : ¬ IsUnit u) (hcop : IsCoprime u v) (e : ℕ) :
    emultiplicity u (u ^ e * v) = (e : ℕ) := by
  rw [emultiplicity_eq_coe]
  refine ⟨dvd_mul_right _ _, fun hdvd ↦ ?_⟩
  rw [pow_succ] at hdvd
  have huv : u ∣ v :=
    (mul_dvd_mul_iff_left (hum.pow e).ne_zero).mp (by simpa [mul_assoc] using hdvd)
  exact hnu (hcop.isRelPrime dvd_rfl huv)

/-! ### Generator characterization and enumeration of Galois LCD cyclic codes -/

private lemma step_back_sigmaOrbit {q k T n₀ N : ℕ} [NeZero n₀] {Q : Finset (ZMod n₀)}
    (hQ : Q ∈ cyclotomicClasses (ZMod n₀) q k) (hcop : Nat.Coprime n₀ q) (hN : 0 < N)
    {a : Finset (ZMod n₀) → ℕ}
    (hor : ∀ S ∈ sigmaOrbit q k T Q, a (negPowSmulClass q T S) = 0 ∨ a S = N) :
    ∀ d : ℕ, ∀ S ∈ sigmaOrbit q k T Q,
      0 < a ((negPowSmulClass q T)^[d + 1] S) → a S = N
  | 0, S, hS, hpos => (hor S hS).resolve_left (Nat.pos_iff_ne_zero.mp hpos)
  | d + 1, S, hS, hpos => by
    rw [Function.iterate_succ_apply] at hpos
    have hσS : negPowSmulClass q T S ∈ sigmaOrbit q k T Q :=
      negPowSmulClass_mem_sigmaOrbit hcop hQ hS
    have hN_σS : a (negPowSmulClass q T S) = N :=
      step_back_sigmaOrbit hQ hcop hN hor d (negPowSmulClass q T S) hσS hpos
    exact (hor S hS).resolve_left (hN_σS ▸ hN.ne')

private lemma orbit_exp_eq_of_pos {q k T n₀ N : ℕ} [NeZero n₀] {Q : Finset (ZMod n₀)}
    (hQ : Q ∈ cyclotomicClasses (ZMod n₀) q k) (hcop : Nat.Coprime n₀ q) (hN : 0 < N)
    {a : Finset (ZMod n₀) → ℕ}
    (hor : ∀ S ∈ sigmaOrbit q k T Q, a (negPowSmulClass q T S) = 0 ∨ a S = N)
    {R₀ R : Finset (ZMod n₀)} (hR₀ : R₀ ∈ sigmaOrbit q k T Q) (hpos : 0 < a R₀)
    (hR : R ∈ sigmaOrbit q k T Q) :
    a R = N := by
  have hσR : negPowSmulClass q T R ∈ sigmaOrbit q k T Q :=
    negPowSmulClass_mem_sigmaOrbit hcop hQ hR
  have hσR_cyc : negPowSmulClass q T R ∈ cyclotomicClasses (ZMod n₀) q k :=
    sigmaOrbit_subset_cyclotomicClasses hQ hσR
  have horb_eq : sigmaOrbit q k T (negPowSmulClass q T R) = sigmaOrbit q k T Q :=
    sigmaOrbit_eq_of_mem hcop hQ hσR
  obtain ⟨d, hd⟩ := (mem_sigmaOrbit_iff hcop hσR_cyc).mp (horb_eq.symm ▸ hR₀)
  rw [← Function.iterate_succ_apply] at hd
  exact step_back_sigmaOrbit hQ hcop hN hor d R hR (hd ▸ hpos)

private lemma disjoint_orbit_filters {q k T n₀ : ℕ} [NeZero n₀]
    (Ω : Finset (Finset (ZMod n₀))) :
    Disjoint (Ω.filter (fun Q ↦ (sigmaOrbit q k T Q).card = 1))
      (Ω.filter (fun Q ↦ 1 < (sigmaOrbit q k T Q).card)) :=
  Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega

private lemma union_orbit_filters {q k T n₀ : ℕ} [NeZero n₀]
    (Ω : Finset (Finset (ZMod n₀))) :
    Ω.filter (fun Q ↦ (sigmaOrbit q k T Q).card = 1) ∪
        Ω.filter (fun Q ↦ 1 < (sigmaOrbit q k T Q).card) = Ω := by
  ext Q
  simp only [Finset.mem_union, Finset.mem_filter]
  refine ⟨fun h ↦ h.elim And.left And.left, fun hQ ↦ ?_⟩
  have hpos := card_sigmaOrbit_pos q k T Q
  by_cases h1 : (sigmaOrbit q k T Q).card = 1
  · exact Or.inl ⟨hQ, h1⟩
  · exact Or.inr ⟨hQ, by omega⟩

private lemma lcdSubsetPoly_eq_prod_biUnion {F E : Type*} [Field F] [Field E] [Algebra F E]
    {q k T n₀ : ℕ} [NeZero n₀] {ζ : E} {Ω J₁ J₂ : Finset (Finset (ZMod n₀))}
    (hΩ : IsSigmaOrbitTransversal q k T Ω)
    (hJ₁ : J₁ ⊆ Ω.filter (fun Q ↦ (sigmaOrbit q k T Q).card = 1))
    (hJ₂ : J₂ ⊆ Ω.filter (fun Q ↦ 1 < (sigmaOrbit q k T Q).card)) (N : ℕ) :
    (∏ Q ∈ J₁, cyclotomicFactor F ζ Q ^ N) *
        (∏ Q ∈ J₂, orbitFactor F q k T ζ Q ^ N) =
      ∏ R ∈ (J₁ ∪ J₂).biUnion (sigmaOrbit q k T), cyclotomicFactor F ζ R ^ N := by
  classical
  obtain ⟨_, hdisjΩ, _⟩ := isSigmaOrbitTransversal_iff.mp hΩ
  have hdisjJ : (↑(J₁ ∪ J₂) : Set (Finset (ZMod n₀))).PairwiseDisjoint (sigmaOrbit q k T) :=
    hdisjΩ.subset (Finset.coe_subset.mpr (Finset.union_subset
      (hJ₁.trans (Finset.filter_subset _ _)) (hJ₂.trans (Finset.filter_subset _ _))))
  symm
  rw [Finset.prod_biUnion hdisjJ,
    Finset.prod_union (Disjoint.mono hJ₁ hJ₂ (disjoint_orbit_filters Ω))]
  congr 1
  · refine Finset.prod_congr rfl fun Q hQ ↦ ?_
    rw [sigmaOrbit_eq_singleton_of_card_eq_one (Finset.mem_filter.mp (hJ₁ hQ)).2,
      Finset.prod_singleton]
  · refine Finset.prod_congr rfl fun Q _ ↦ ?_
    rw [orbitFactor_def, ← Finset.prod_pow]

private lemma monic_dvd_and_isGaloisLCD_of_subsets {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {p m q k T n₀ : ℕ} [NeZero n₀] (hp : p.Prime) (hm : 0 < m)
    (hq_eq : q = p ^ m) (hF : Fintype.card F = q ^ k) (r : ℕ) (hcop : Nat.Coprime n₀ p)
    {ζ : E} (hζ : IsPrimitiveRoot ζ n₀) {Ω J₁ J₂ : Finset (Finset (ZMod n₀))}
    (hΩ : IsSigmaOrbitTransversal q k T Ω)
    (hJ₁ : J₁ ⊆ Ω.filter (fun Q ↦ (sigmaOrbit q k T Q).card = 1))
    (hJ₂ : J₂ ⊆ Ω.filter (fun Q ↦ 1 < (sigmaOrbit q k T Q).card)) :
    let g := (∏ Q ∈ J₁, cyclotomicFactor F ζ Q ^ (p ^ r)) *
      (∏ Q ∈ J₂, orbitFactor F q k T ζ Q ^ (p ^ r))
    g.Monic ∧ g ∣ X ^ (n₀ * p ^ r) - 1 ∧
      (TauCeti.cyclicCodeOfGenPoly (n₀ * p ^ r) g).IsGaloisLCD
        (galoisAut (hq_eq ▸ hp.isPrimePow.pow hm.ne') hF T).symm := by
  classical
  dsimp only
  have hn : NeZero (n₀ * p ^ r) := neZero_mul_prime_pow n₀ hp r
  have hq : IsPrimePow q := hq_eq ▸ hp.isPrimePow.pow hm.ne'
  have hcop_q : Nat.Coprime n₀ q := coprime_of_coprime_prime_pow hq_eq hcop
  obtain ⟨hsubΩ, hdisjΩ, _⟩ := isSigmaOrbitTransversal_iff.mp hΩ
  let Ω₁ := Ω.filter (fun Q ↦ (sigmaOrbit q k T Q).card = 1)
  let Ω₂ := Ω.filter (fun Q ↦ 1 < (sigmaOrbit q k T Q).card)
  let g := (∏ Q ∈ J₁, cyclotomicFactor F ζ Q ^ (p ^ r)) *
    (∏ Q ∈ J₂, orbitFactor F q k T ζ Q ^ (p ^ r))
  let h := (∏ Q ∈ Ω₁ \ J₁, cyclotomicFactor F ζ Q ^ (p ^ r)) *
    (∏ Q ∈ Ω₂ \ J₂, orbitFactor F q k T ζ Q ^ (p ^ r))
  have hgm : g.Monic := (monic_prod_of_monic _ _ fun Q hQ ↦
      (monic_cyclotomicFactor hF hζ (hsubΩ (Finset.filter_subset _ _ (hJ₁ hQ)))).pow _).mul
    (monic_prod_of_monic _ _ fun Q hQ ↦
      (monic_orbitFactor hF hζ (hsubΩ (Finset.filter_subset _ _ (hJ₂ hQ)))).pow _)
  have hgh : g * h = X ^ (n₀ * p ^ r) - 1 := by
    have h1 : (∏ Q ∈ J₁, cyclotomicFactor F ζ Q ^ (p ^ r)) *
        (∏ Q ∈ Ω₁ \ J₁, cyclotomicFactor F ζ Q ^ (p ^ r)) =
        ∏ Q ∈ Ω₁, cyclotomicFactor F ζ Q ^ (p ^ r) := by
      rw [mul_comm, Finset.prod_sdiff hJ₁]
    have h2 : (∏ Q ∈ J₂, orbitFactor F q k T ζ Q ^ (p ^ r)) *
        (∏ Q ∈ Ω₂ \ J₂, orbitFactor F q k T ζ Q ^ (p ^ r)) =
        ∏ Q ∈ Ω₂, orbitFactor F q k T ζ Q ^ (p ^ r) := by
      rw [mul_comm, Finset.prod_sdiff hJ₂]
    calc g * h
        = ((∏ Q ∈ J₁, cyclotomicFactor F ζ Q ^ (p ^ r)) *
            (∏ Q ∈ Ω₁ \ J₁, cyclotomicFactor F ζ Q ^ (p ^ r))) *
          ((∏ Q ∈ J₂, orbitFactor F q k T ζ Q ^ (p ^ r)) *
            (∏ Q ∈ Ω₂ \ J₂, orbitFactor F q k T ζ Q ^ (p ^ r))) := by ring
      _ = X ^ (n₀ * p ^ r) - 1 := by
          rw [h1, h2, ← X_pow_mul_prime_pow_sub_one_eq_prod_orbitFactor hp hm hq_eq hF r hcop hζ hΩ]
  have hdvd : g ∣ X ^ (n₀ * p ^ r) - 1 := ⟨h, hgh.symm⟩
  have hsr_h : h.IsGaloisSelfReciprocal (galoisAut hq hF T) := by
    refine (Polynomial.isGaloisSelfReciprocal_prod _ _ _ fun Q hQ ↦ ?_).mul
      (Polynomial.isGaloisSelfReciprocal_prod _ _ _ fun Q hQ ↦ ?_)
    · obtain ⟨hQ₁, _⟩ := Finset.mem_sdiff.mp hQ
      have hQ_cyc := hsubΩ (Finset.mem_filter.mp hQ₁).1
      exact ((isGaloisSelfReciprocal_cyclotomicFactor_iff_card_sigmaOrbit_eq_one hq hF hζ
        hQ_cyc).mpr (Finset.mem_filter.mp hQ₁).2).pow _
    · obtain ⟨hQ₂, _⟩ := Finset.mem_sdiff.mp hQ
      exact (isGaloisSelfReciprocal_orbitFactor hq hF hζ
        (hsubΩ (Finset.mem_filter.mp hQ₂).1)).pow _
  have hrel : IsRelPrime g h := by
    dsimp only [g, h]
    rw [lcdSubsetPoly_eq_prod_biUnion hΩ hJ₁ hJ₂ (p ^ r),
      lcdSubsetPoly_eq_prod_biUnion hΩ Finset.sdiff_subset Finset.sdiff_subset (p ^ r)]
    refine (IsCoprime.prod_left fun R₁ hR₁ ↦ IsCoprime.prod_right fun R₂ hR₂ ↦ ?_).isRelPrime
    obtain ⟨Q₁, hQ₁, hR₁Q₁⟩ := Finset.mem_biUnion.mp hR₁
    obtain ⟨Q₂, hQ₂, hR₂Q₂⟩ := Finset.mem_biUnion.mp hR₂
    have hQ₁Ω : Q₁ ∈ Ω := Finset.union_subset
      (hJ₁.trans (Finset.filter_subset _ _)) (hJ₂.trans (Finset.filter_subset _ _)) hQ₁
    have hQ₂Ω : Q₂ ∈ Ω := Finset.union_subset
      (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
      (Finset.sdiff_subset.trans (Finset.filter_subset _ _)) hQ₂
    have hQne : Q₁ ≠ Q₂ := by
      rintro rfl
      rcases Finset.mem_union.mp hQ₁ with h₁ | h₁ <;>
        rcases Finset.mem_union.mp hQ₂ with h₂ | h₂
      · exact (Finset.mem_sdiff.mp h₂).2 h₁
      · exact Finset.disjoint_left.mp (disjoint_orbit_filters Ω) (hJ₁ h₁) (Finset.sdiff_subset h₂)
      · exact Finset.disjoint_left.mp (disjoint_orbit_filters Ω) (Finset.sdiff_subset h₂) (hJ₂ h₁)
      · exact (Finset.mem_sdiff.mp h₂).2 h₁
    have hRne : R₁ ≠ R₂ := fun hEq ↦
      Finset.disjoint_left.mp (hdisjΩ hQ₁Ω hQ₂Ω hQne) hR₁Q₁ (hEq ▸ hR₂Q₂)
    have hR₁_cyc := sigmaOrbit_subset_cyclotomicClasses (hsubΩ hQ₁Ω) hR₁Q₁
    have hR₂_cyc := sigmaOrbit_subset_cyclotomicClasses (hsubΩ hQ₂Ω) hR₂Q₂
    exact (isCoprime_of_isRelPrime_irreducible (irreducible_cyclotomicFactor hF hζ hR₁_cyc)
      (pairwise_isRelPrime_cyclotomicFactor hF hcop_q hζ hR₁_cyc hR₂_cyc hRne)).pow
  refine ⟨hgm, hdvd, ?_⟩
  rw [isGaloisLCD_galoisAut_symm_cyclicCodeOfGenPoly_iff hq hF T hgh,
    (isGaloisSelfReciprocal_iff.mp hsr_h).2.2]
  exact hrel

/-- Characterization of Galois LCD cyclic codes of repeated-root length `n = n₀ * p ^ r`:
for a monic divisor `g` of `X ^ (n₀ * p ^ r) - 1`, `⟨g(x)⟩` is `θ`-LCD if and only if
`g(x) = (∏_{Q ∈ J₁} f_Q(x) ^ (p ^ r)) * (∏_{Q ∈ J₂} F_Q(x) ^ (p ^ r))` for subsets `J₁ ⊆ Ω₁`
and `J₂ ⊆ Ω₂`. -/
theorem isGaloisLCD_cyclicCodeOfGenPoly_repeatedRoot_iff {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {p m q k T n₀ : ℕ} [NeZero n₀] (hp : p.Prime) (hm : 0 < m)
    (hq_eq : q = p ^ m) (hF : Fintype.card F = q ^ k) (r : ℕ) (hcop : Nat.Coprime n₀ p)
    {ζ : E} (hζ : IsPrimitiveRoot ζ n₀) {Ω : Finset (Finset (ZMod n₀))}
    (hΩ : IsSigmaOrbitTransversal q k T Ω) {g : F[X]} (hgm : g.Monic)
    (hgdvd : g ∣ X ^ (n₀ * p ^ r) - 1) :
    (TauCeti.cyclicCodeOfGenPoly (n₀ * p ^ r) g).IsGaloisLCD
        (galoisAut (hq_eq ▸ hp.isPrimePow.pow hm.ne') hF T).symm ↔
      ∃ J₁ ⊆ Ω.filter (fun Q ↦ (sigmaOrbit q k T Q).card = 1),
      ∃ J₂ ⊆ Ω.filter (fun Q ↦ 1 < (sigmaOrbit q k T Q).card),
        g = (∏ Q ∈ J₁, cyclotomicFactor F ζ Q ^ (p ^ r)) *
          (∏ Q ∈ J₂, orbitFactor F q k T ζ Q ^ (p ^ r)) := by
  classical
  constructor
  · intro hlcd
    have hn : NeZero (n₀ * p ^ r) := neZero_mul_prime_pow n₀ hp r
    have hq : IsPrimePow q := hq_eq ▸ hp.isPrimePow.pow hm.ne'
    have hcop_q : Nat.Coprime n₀ q := coprime_of_coprime_prime_pow hq_eq hcop
    let S := cyclotomicClasses (ZMod n₀) q k
    have hmonS : ∀ R ∈ S, (cyclotomicFactor F ζ R).Monic :=
      fun _ hR ↦ monic_cyclotomicFactor hF hζ hR
    have hirrS : ∀ R ∈ S, Irreducible (cyclotomicFactor F ζ R) :=
      fun _ hR ↦ irreducible_cyclotomicFactor hF hζ hR
    have hcopS : (S : Set (Finset (ZMod n₀))).Pairwise
        fun R₁ R₂ ↦ IsCoprime (cyclotomicFactor F ζ R₁) (cyclotomicFactor F ζ R₂) :=
      fun R₁ hR₁ R₂ hR₂ hne ↦ isCoprime_of_isRelPrime_irreducible (hirrS R₁ hR₁)
        (pairwise_isRelPrime_cyclotomicFactor hF hcop_q hζ hR₁ hR₂ hne)
    have hamb : (∏ R ∈ S, cyclotomicFactor F ζ R ^ (p ^ r)) = X ^ (n₀ * p ^ r) - 1 := by
      rw [Finset.prod_pow, prod_cyclotomicClasses_cyclotomicFactor hF hcop_q hζ,
        ← X_pow_mul_prime_pow_sub_one hp hm hq_eq hF n₀ r]
    obtain ⟨a, hale, hga⟩ :=
      exists_exponents_of_monic_dvd_prod_pow hmonS hirrS hcopS hgm (hamb.symm ▸ hgdvd)
    let h : F[X] := ∏ R ∈ S, cyclotomicFactor F ζ R ^ (p ^ r - a R)
    have hgh : g * h = X ^ (n₀ * p ^ r) - 1 := by
      rw [hga, ← Finset.prod_mul_distrib, ← hamb]
      refine Finset.prod_congr rfl fun R hR ↦ ?_
      rw [← pow_add, Nat.add_sub_of_le (hale R hR)]
    have hrel : IsRelPrime g (h.galoisReciprocal (galoisAut hq hF T)) :=
      (isGaloisLCD_galoisAut_symm_cyclicCodeOfGenPoly_iff hq hF T hgh).mp hlcd
    have hbij := bijOn_negPowSmulClass_cyclotomicClasses (G := ZMod n₀) k T
      (coprime_exponent_zmod_local hcop_q)
    let inv : Finset (ZMod n₀) → Finset (ZMod n₀) := fun U ↦
      if hex : ∃ R ∈ S, negPowSmulClass q T R = U then hex.choose else ∅
    have hinv_spec : ∀ {U}, U ∈ S → inv U ∈ S ∧ negPowSmulClass q T (inv U) = U := by
      intro U hU
      obtain ⟨R, hRS, hRU⟩ := hbij.surjOn hU
      dsimp only [inv]
      split_ifs with hex
      · exact hex.choose_spec
      · exact absurd ⟨R, hRS, hRU⟩ hex
    have hinv_left : ∀ {R}, R ∈ S → inv (negPowSmulClass q T R) = R := fun {R} hR ↦
      hbij.injOn (hinv_spec (hbij.mapsTo hR)).1 hR (hinv_spec (hbij.mapsTo hR)).2
    have hrec : h.galoisReciprocal (galoisAut hq hF T) =
        ∏ U ∈ S, cyclotomicFactor F ζ U ^ (p ^ r - a (inv U)) := by
      rw [Polynomial.galoisReciprocal_prod (galoisAut hq hF T) S _ fun R hR ↦ by
        rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero]
        exact pow_ne_zero _ (coeff_zero_cyclotomicFactor_ne_zero hF hζ hR)]
      have hstep :
          (∏ R ∈ S,
              (cyclotomicFactor F ζ R ^ (p ^ r - a R)).galoisReciprocal (galoisAut hq hF T)) =
            ∏ R ∈ S, cyclotomicFactor F ζ (negPowSmulClass q T R) ^ (p ^ r - a R) := by
        refine Finset.prod_congr rfl fun R hR ↦ ?_
        rw [Polynomial.galoisReciprocal_pow _ (coeff_zero_cyclotomicFactor_ne_zero hF hζ hR),
          galoisReciprocal_cyclotomicFactor hq hF T hζ hR]
      rw [hstep]
      exact Finset.prod_nbij (negPowSmulClass q T)
        (fun R hR ↦ hbij.mapsTo hR)
        (fun R₁ hR₁ R₂ hR₂ heq ↦ hbij.injOn hR₁ hR₂ heq)
        (fun U hU ↦ hbij.surjOn hU)
        (fun R hR ↦ by rw [hinv_left hR])
    rw [hga, hrec, isRelPrime_prod_pow_iff hirrS hcopS] at hrel
    have horS : ∀ R ∈ S, a (negPowSmulClass q T R) = 0 ∨ a R = p ^ r := by
      intro R hR
      rcases hrel (negPowSmulClass q T R) (hbij.mapsTo hR) with h0 | hsub
      · exact Or.inl h0
      · rw [hinv_left hR] at hsub
        have hle := hale R hR
        exact Or.inr (by omega)
    obtain ⟨hsubΩ, _, hbiΩ⟩ := isSigmaOrbitTransversal_iff.mp hΩ
    have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
    let Ω₁ := Ω.filter (fun Q ↦ (sigmaOrbit q k T Q).card = 1)
    let Ω₂ := Ω.filter (fun Q ↦ 1 < (sigmaOrbit q k T Q).card)
    let J₁ := Ω₁.filter (fun Q ↦ a Q = p ^ r)
    let J₂ := Ω₂.filter (fun Q ↦ a Q = p ^ r)
    refine ⟨J₁, Finset.filter_subset _ _, J₂, Finset.filter_subset _ _, ?_⟩
    have hJU : J₁ ∪ J₂ = Ω.filter (fun Q ↦ a Q = p ^ r) := by
      ext Q
      simp only [J₁, J₂, Finset.mem_union, Finset.mem_filter]
      rw [← or_and_right, ← Finset.mem_union, union_orbit_filters Ω]
    rw [hga, lcdSubsetPoly_eq_prod_biUnion hΩ (Finset.filter_subset _ _)
      (Finset.filter_subset _ _) (p ^ r), hJU]
    have hsub_bi : (Ω.filter (fun Q ↦ a Q = p ^ r)).biUnion (sigmaOrbit q k T) ⊆ S := by
      intro R hR
      obtain ⟨Q, hQf, hRQ⟩ := Finset.mem_biUnion.mp hR
      dsimp only [S]
      rw [← hbiΩ]
      exact Finset.mem_biUnion.mpr ⟨Q, (Finset.mem_filter.mp hQf).1, hRQ⟩
    symm
    have hcongr_in :
        (∏ R ∈ (Ω.filter (fun Q ↦ a Q = p ^ r)).biUnion (sigmaOrbit q k T),
            cyclotomicFactor F ζ R ^ (p ^ r)) =
          ∏ R ∈ (Ω.filter (fun Q ↦ a Q = p ^ r)).biUnion (sigmaOrbit q k T),
            cyclotomicFactor F ζ R ^ a R := by
      refine Finset.prod_congr rfl fun R hR ↦ ?_
      obtain ⟨Q, hQfilt, hRQ⟩ := Finset.mem_biUnion.mp hR
      obtain ⟨hQΩ, haQ⟩ := Finset.mem_filter.mp hQfilt
      have hQ_cyc : Q ∈ S := hsubΩ hQΩ
      have haR : a R = p ^ r := orbit_exp_eq_of_pos hQ_cyc hcop_q hpr_pos
        (fun U hU ↦ horS U (sigmaOrbit_subset_cyclotomicClasses hQ_cyc hU))
        (self_mem_sigmaOrbit q k T Q) (haQ ▸ hpr_pos) hRQ
      rw [haR]
    rw [hcongr_in]
    refine Finset.prod_subset hsub_bi fun R hRS hRnot ↦ ?_
    have hRbi : R ∈ Ω.biUnion (sigmaOrbit q k T) := hbiΩ.symm ▸ hRS
    obtain ⟨Q, hQΩ, hRQ⟩ := Finset.mem_biUnion.mp hRbi
    have haR0 : a R = 0 := by
      by_contra hne0
      have hQ_cyc : Q ∈ S := hsubΩ hQΩ
      have haQ : a Q = p ^ r := orbit_exp_eq_of_pos hQ_cyc hcop_q hpr_pos
        (fun U hU ↦ horS U (sigmaOrbit_subset_cyclotomicClasses hQ_cyc hU))
        hRQ (Nat.pos_of_ne_zero hne0) (self_mem_sigmaOrbit q k T Q)
      exact hRnot (Finset.mem_biUnion.mpr ⟨Q, Finset.mem_filter.mpr ⟨hQΩ, haQ⟩, hRQ⟩)
    rw [haR0, pow_zero]
  · rintro ⟨J₁, hJ₁, J₂, hJ₂, rfl⟩
    exact (monic_dvd_and_isGaloisLCD_of_subsets hp hm hq_eq hF r hcop hζ hΩ hJ₁ hJ₂).2.2

/-- Exponent-form characterization of Galois LCD cyclic codes: `⟨g(x)⟩` is `θ`-LCD if and only if
each `f_Q` (`Q ∈ Ω₁`) and each orbit product `F_Q` (`Q ∈ Ω₂`) appears in `g(x)` with exponent
in `{0, p ^ r}`. -/
theorem isGaloisLCD_cyclicCodeOfGenPoly_repeatedRoot_iff_exponents {F E : Type*} [Field F]
    [Fintype F] [Field E] [Algebra F E] {p m q k T n₀ : ℕ} [NeZero n₀] (hp : p.Prime)
    (hm : 0 < m) (hq_eq : q = p ^ m) (hF : Fintype.card F = q ^ k) (r : ℕ)
    (hcop : Nat.Coprime n₀ p) {ζ : E} (hζ : IsPrimitiveRoot ζ n₀)
    {Ω : Finset (Finset (ZMod n₀))} (hΩ : IsSigmaOrbitTransversal q k T Ω) {g : F[X]}
    (hgm : g.Monic) (hgdvd : g ∣ X ^ (n₀ * p ^ r) - 1) :
    (TauCeti.cyclicCodeOfGenPoly (n₀ * p ^ r) g).IsGaloisLCD
        (galoisAut (hq_eq ▸ hp.isPrimePow.pow hm.ne') hF T).symm ↔
      ∃ ε : Finset (ZMod n₀) → ℕ,
        (∀ Q ∈ Ω.filter (fun Q ↦ (sigmaOrbit q k T Q).card = 1),
          ε Q ∈ ({0, p ^ r} : Finset ℕ)) ∧
        (∀ Q ∈ Ω.filter (fun Q ↦ 1 < (sigmaOrbit q k T Q).card),
          ε Q ∈ ({0, p ^ r} : Finset ℕ)) ∧
        g = (∏ Q ∈ Ω.filter (fun Q ↦ (sigmaOrbit q k T Q).card = 1),
              cyclotomicFactor F ζ Q ^ ε Q) *
            (∏ Q ∈ Ω.filter (fun Q ↦ 1 < (sigmaOrbit q k T Q).card),
              orbitFactor F q k T ζ Q ^ ε Q) := by
  classical
  rw [isGaloisLCD_cyclicCodeOfGenPoly_repeatedRoot_iff hp hm hq_eq hF r hcop hζ hΩ hgm hgdvd]
  let Ω₁ := Ω.filter (fun Q ↦ (sigmaOrbit q k T Q).card = 1)
  let Ω₂ := Ω.filter (fun Q ↦ 1 < (sigmaOrbit q k T Q).card)
  have hdisj : Disjoint Ω₁ Ω₂ := disjoint_orbit_filters Ω
  constructor
  · rintro ⟨J₁, hJ₁, J₂, hJ₂, rfl⟩
    refine ⟨fun Q ↦ if Q ∈ J₁ ∪ J₂ then p ^ r else 0, ?_, ?_, ?_⟩
    · intro Q _; dsimp only; split_ifs <;> simp
    · intro Q _; dsimp only; split_ifs <;> simp
    · have hJ₁_eq : J₁ = Ω₁.filter (· ∈ J₁) := by
        ext Q; simp only [Finset.mem_filter]; exact ⟨fun h ↦ ⟨hJ₁ h, h⟩, And.right⟩
      have hJ₂_eq : J₂ = Ω₂.filter (· ∈ J₂) := by
        ext Q; simp only [Finset.mem_filter]; exact ⟨fun h ↦ ⟨hJ₂ h, h⟩, And.right⟩
      congr 1
      · conv_lhs => rw [hJ₁_eq]
        rw [Finset.prod_filter]
        refine Finset.prod_congr rfl fun Q hQ₁ ↦ ?_
        have hnot₂ : Q ∉ J₂ := fun hQ₂ ↦ Finset.disjoint_left.mp hdisj hQ₁ (hJ₂ hQ₂)
        by_cases hQ : Q ∈ J₁ <;> simp [hQ, hnot₂]
      · conv_lhs => rw [hJ₂_eq]
        rw [Finset.prod_filter]
        refine Finset.prod_congr rfl fun Q hQ₂ ↦ ?_
        have hnot₁ : Q ∉ J₁ := fun hQ₁ ↦ Finset.disjoint_left.mp hdisj (hJ₁ hQ₁) hQ₂
        by_cases hQ : Q ∈ J₂ <;> simp [hQ, hnot₁]
  · rintro ⟨ε, hε₁, hε₂, rfl⟩
    refine ⟨Ω₁.filter (fun Q ↦ ε Q = p ^ r), Finset.filter_subset _ _,
      Ω₂.filter (fun Q ↦ ε Q = p ^ r), Finset.filter_subset _ _, ?_⟩
    congr 1
    · conv_rhs => rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun Q hQ₁ ↦ ?_
      rcases Finset.mem_insert.mp (hε₁ Q hQ₁) with h0 | hpr
      · simp [h0, (pow_ne_zero r hp.ne_zero).symm]
      · simp [Finset.mem_singleton.mp hpr]
    · conv_rhs => rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun Q hQ₂ ↦ ?_
      rcases Finset.mem_insert.mp (hε₂ Q hQ₂) with h0 | hpr
      · simp [h0, (pow_ne_zero r hp.ne_zero).symm]
      · simp [Finset.mem_singleton.mp hpr]

/-- In any Galois LCD cyclic code `⟨g(x)⟩` of length `n = n₀ * p ^ r`, every `θ`-self-reciprocal
irreducible factor `f_Q` (`Q ∈ Ω₁`) and every orbit product `F_Q` (`Q ∈ Ω₂`) occurs in `g(x)`
with multiplicity `0` or `p ^ r`. -/
theorem emultiplicity_of_isGaloisLCD_cyclicCodeOfGenPoly {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {p m q k T n₀ : ℕ} [NeZero n₀] (hp : p.Prime) (hm : 0 < m)
    (hq_eq : q = p ^ m) (hF : Fintype.card F = q ^ k) (r : ℕ) (hcop : Nat.Coprime n₀ p)
    {ζ : E} (hζ : IsPrimitiveRoot ζ n₀) {Ω : Finset (Finset (ZMod n₀))}
    (hΩ : IsSigmaOrbitTransversal q k T Ω) {g : F[X]} (hgm : g.Monic)
    (hgdvd : g ∣ X ^ (n₀ * p ^ r) - 1)
    (hlcd : (TauCeti.cyclicCodeOfGenPoly (n₀ * p ^ r) g).IsGaloisLCD
      (galoisAut (hq_eq ▸ hp.isPrimePow.pow hm.ne') hF T).symm) :
    (∀ Q ∈ Ω.filter (fun Q ↦ (sigmaOrbit q k T Q).card = 1),
        emultiplicity (cyclotomicFactor F ζ Q) g = 0 ∨
          emultiplicity (cyclotomicFactor F ζ Q) g = (p ^ r : ℕ)) ∧
      (∀ Q ∈ Ω.filter (fun Q ↦ 1 < (sigmaOrbit q k T Q).card),
        emultiplicity (orbitFactor F q k T ζ Q) g = 0 ∨
          emultiplicity (orbitFactor F q k T ζ Q) g = (p ^ r : ℕ)) := by
  classical
  have hcop_q : Nat.Coprime n₀ q := coprime_of_coprime_prime_pow hq_eq hcop
  obtain ⟨hsubΩ, hdisjΩ, _⟩ := isSigmaOrbitTransversal_iff.mp hΩ
  obtain ⟨ε, hε₁, hε₂, hg⟩ :=
    (isGaloisLCD_cyclicCodeOfGenPoly_repeatedRoot_iff_exponents hp hm hq_eq hF r hcop hζ hΩ
      hgm hgdvd).mp hlcd
  let Ω₁ := Ω.filter (fun Q ↦ (sigmaOrbit q k T Q).card = 1)
  let Ω₂ := Ω.filter (fun Q ↦ 1 < (sigmaOrbit q k T Q).card)
  have hdisj : Disjoint Ω₁ Ω₂ := disjoint_orbit_filters Ω
  have hcop_orbits : ∀ {Q₁ Q₂ : Finset (ZMod n₀)}, Q₁ ∈ Ω → Q₂ ∈ Ω → Q₁ ≠ Q₂ →
      ∀ {R₁}, R₁ ∈ sigmaOrbit q k T Q₁ → ∀ {R₂}, R₂ ∈ sigmaOrbit q k T Q₂ →
        IsCoprime (cyclotomicFactor F ζ R₁) (cyclotomicFactor F ζ R₂) := by
    intro Q₁ Q₂ hQ₁ hQ₂ hne R₁ hR₁ R₂ hR₂
    have hRne : R₁ ≠ R₂ := fun hEq ↦
      Finset.disjoint_left.mp (hdisjΩ hQ₁ hQ₂ hne) hR₁ (hEq ▸ hR₂)
    have hR₁_cyc := sigmaOrbit_subset_cyclotomicClasses (hsubΩ hQ₁) hR₁
    have hR₂_cyc := sigmaOrbit_subset_cyclotomicClasses (hsubΩ hQ₂) hR₂
    exact isCoprime_of_isRelPrime_irreducible (irreducible_cyclotomicFactor hF hζ hR₁_cyc)
      (pairwise_isRelPrime_cyclotomicFactor hF hcop_q hζ hR₁_cyc hR₂_cyc hRne)
  refine ⟨fun Q₀ hQ₀ ↦ ?_, fun Q₀ hQ₀ ↦ ?_⟩
  · have hQ₀Ω : Q₀ ∈ Ω := (Finset.mem_filter.mp hQ₀).1
    have hQ₀_cyc := hsubΩ hQ₀Ω
    have hsplit : g = cyclotomicFactor F ζ Q₀ ^ ε Q₀ *
        ((∏ Q ∈ Ω₁.erase Q₀, cyclotomicFactor F ζ Q ^ ε Q) *
          (∏ Q ∈ Ω₂, orbitFactor F q k T ζ Q ^ ε Q)) := by
      rw [hg, ← Finset.mul_prod_erase Ω₁ (fun Q ↦ cyclotomicFactor F ζ Q ^ ε Q) hQ₀, mul_assoc]
    have hcop_rest : IsCoprime (cyclotomicFactor F ζ Q₀)
        ((∏ Q ∈ Ω₁.erase Q₀, cyclotomicFactor F ζ Q ^ ε Q) *
          (∏ Q ∈ Ω₂, orbitFactor F q k T ζ Q ^ ε Q)) := by
      refine (IsCoprime.prod_right fun Q hQ ↦ ?_).mul_right
        (IsCoprime.prod_right fun Q hQ ↦ ?_)
      · obtain ⟨hne, hQ₁⟩ := Finset.mem_erase.mp hQ
        exact (hcop_orbits hQ₀Ω (Finset.mem_filter.mp hQ₁).1 hne.symm
          (self_mem_sigmaOrbit q k T Q₀) (self_mem_sigmaOrbit q k T Q)).pow_right
      · have hne : Q₀ ≠ Q := fun hEq ↦ Finset.disjoint_left.mp hdisj hQ₀ (hEq ▸ hQ)
        rw [orbitFactor_def]
        exact (IsCoprime.prod_right fun R hR ↦
          hcop_orbits hQ₀Ω (Finset.mem_filter.mp hQ).1 hne
            (self_mem_sigmaOrbit q k T Q₀) hR).pow_right
    have hem : emultiplicity (cyclotomicFactor F ζ Q₀) g = (ε Q₀ : ℕ) := by
      rw [hsplit]
      exact emultiplicity_pow_mul_of_isCoprime (monic_cyclotomicFactor hF hζ hQ₀_cyc)
        (irreducible_cyclotomicFactor hF hζ hQ₀_cyc).not_isUnit hcop_rest (ε Q₀)
    rcases Finset.mem_insert.mp (hε₁ Q₀ hQ₀) with h0 | hpr
    · exact Or.inl (by simp [hem, h0])
    · exact Or.inr (by simp [hem, Finset.mem_singleton.mp hpr])
  · have hQ₀Ω : Q₀ ∈ Ω := (Finset.mem_filter.mp hQ₀).1
    have hQ₀_cyc := hsubΩ hQ₀Ω
    have hsplit : g = orbitFactor F q k T ζ Q₀ ^ ε Q₀ *
        ((∏ Q ∈ Ω₁, cyclotomicFactor F ζ Q ^ ε Q) *
          (∏ Q ∈ Ω₂.erase Q₀, orbitFactor F q k T ζ Q ^ ε Q)) := by
      rw [hg, ← Finset.mul_prod_erase Ω₂ (fun Q ↦ orbitFactor F q k T ζ Q ^ ε Q) hQ₀]
      ring
    have hcop_rest : IsCoprime (orbitFactor F q k T ζ Q₀)
        ((∏ Q ∈ Ω₁, cyclotomicFactor F ζ Q ^ ε Q) *
          (∏ Q ∈ Ω₂.erase Q₀, orbitFactor F q k T ζ Q ^ ε Q)) := by
      rw [orbitFactor_def]
      refine IsCoprime.prod_left fun R₀ hR₀ ↦ (IsCoprime.prod_right fun Q hQ ↦ ?_).mul_right
        (IsCoprime.prod_right fun Q hQ ↦ ?_)
      · have hne : Q₀ ≠ Q := fun hEq ↦ Finset.disjoint_left.mp hdisj (hEq ▸ hQ) hQ₀
        exact (hcop_orbits hQ₀Ω (Finset.mem_filter.mp hQ).1 hne hR₀
          (self_mem_sigmaOrbit q k T Q)).pow_right
      · obtain ⟨hne, hQ₂⟩ := Finset.mem_erase.mp hQ
        rw [orbitFactor_def]
        exact (IsCoprime.prod_right fun R hR ↦
          hcop_orbits hQ₀Ω (Finset.mem_filter.mp hQ₂).1 hne.symm hR₀ hR).pow_right
    have hnu : ¬ IsUnit (orbitFactor F q k T ζ Q₀) := fun hu ↦
      (irreducible_cyclotomicFactor hF hζ hQ₀_cyc).not_isUnit (isUnit_of_dvd_unit
        (by rw [orbitFactor_def]; exact Finset.dvd_prod_of_mem _ (self_mem_sigmaOrbit q k T Q₀))
        hu)
    have hem : emultiplicity (orbitFactor F q k T ζ Q₀) g = (ε Q₀ : ℕ) := by
      rw [hsplit]
      exact emultiplicity_pow_mul_of_isCoprime (monic_orbitFactor hF hζ hQ₀_cyc)
        hnu hcop_rest (ε Q₀)
    rcases Finset.mem_insert.mp (hε₂ Q₀ hQ₀) with h0 | hpr
    · exact Or.inl (by simp [hem, h0])
    · exact Or.inr (by simp [hem, Finset.mem_singleton.mp hpr])

/-- The number of Galois LCD cyclic codes of length `n = n₀ * p ^ r` over `F` (`|F| = q ^ k`,
`q = p ^ m`, `gcd(n₀, p) = 1`) is `2 ^ (|Ω₁| + |Ω₂|)`. -/
theorem card_isGaloisLCD_cyclicCodes {F : Type*} [Field F] [Fintype F] {p m q k T n₀ : ℕ}
    [NeZero n₀] (hp : p.Prime) (hm : 0 < m) (hq_eq : q = p ^ m) (hF : Fintype.card F = q ^ k)
    (r : ℕ) (hcop : Nat.Coprime n₀ p) {Ω : Finset (Finset (ZMod n₀))}
    (hΩ : IsSigmaOrbitTransversal q k T Ω) :
    Nat.card { C : TauCeti.LinearCode F (Fin (n₀ * p ^ r)) //
        TauCeti.IsCyclicCode C ∧
          C.IsGaloisLCD (galoisAut (hq_eq ▸ hp.isPrimePow.pow hm.ne') hF T).symm } =
      2 ^ ((Ω.filter (fun Q ↦ (sigmaOrbit q k T Q).card = 1)).card +
        (Ω.filter (fun Q ↦ 1 < (sigmaOrbit q k T Q).card)).card) := by
  classical
  have hn : NeZero (n₀ * p ^ r) := neZero_mul_prime_pow n₀ hp r
  have hq : IsPrimePow q := hq_eq ▸ hp.isPrimePow.pow hm.ne'
  have hcop_q : Nat.Coprime n₀ q := coprime_of_coprime_prime_pow hq_eq hcop
  let ζ := splittingPrimitiveRoot hq hF hcop_q
  have hζ : IsPrimitiveRoot ζ n₀ := isPrimitiveRoot_splittingPrimitiveRoot hq hF hcop_q
  obtain ⟨hsubΩ, hdisjΩ, hbiΩ⟩ := isSigmaOrbitTransversal_iff.mp hΩ
  let Ω₁ := Ω.filter (fun Q ↦ (sigmaOrbit q k T Q).card = 1)
  let Ω₂ := Ω.filter (fun Q ↦ 1 < (sigmaOrbit q k T Q).card)
  have hdisj : Disjoint Ω₁ Ω₂ := disjoint_orbit_filters Ω
  let emb₁ : ↥Ω₁ ↪ Finset (ZMod n₀) := ⟨Subtype.val, Subtype.val_injective⟩
  let emb₂ : ↥Ω₂ ↪ Finset (ZMod n₀) := ⟨Subtype.val, Subtype.val_injective⟩
  let GenSub := { g : F[X] // g.Monic ∧ g ∣ X ^ (n₀ * p ^ r) - 1 ∧
    (TauCeti.cyclicCodeOfGenPoly (n₀ * p ^ r) g).IsGaloisLCD (galoisAut hq hF T).symm }
  let φ : Finset ↥Ω₁ × Finset ↥Ω₂ → GenSub := fun pJ ↦
    let J₁ := pJ.1.map emb₁
    let J₂ := pJ.2.map emb₂
    have hJ₁ : J₁ ⊆ Ω₁ := fun Q hQ ↦ by
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hQ; exact x.2
    have hJ₂ : J₂ ⊆ Ω₂ := fun Q hQ ↦ by
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hQ; exact x.2
    ⟨(∏ Q ∈ J₁, cyclotomicFactor F ζ Q ^ (p ^ r)) *
      (∏ Q ∈ J₂, orbitFactor F q k T ζ Q ^ (p ^ r)),
      monic_dvd_and_isGaloisLCD_of_subsets hp hm hq_eq hF r hcop hζ hΩ hJ₁ hJ₂⟩
  have hmem_bi_iff : ∀ {W : Finset (Finset (ZMod n₀))}, W ⊆ Ω → ∀ {Q}, Q ∈ Ω →
      (Q ∈ W.biUnion (sigmaOrbit q k T) ↔ Q ∈ W) := by
    intro W hW Q hQΩ
    refine ⟨fun hbi ↦ ?_, fun hQW ↦ Finset.mem_biUnion.mpr ⟨Q, hQW, self_mem_sigmaOrbit q k T Q⟩⟩
    obtain ⟨Q', hQ'W, hQQ'⟩ := Finset.mem_biUnion.mp hbi
    have hEq : Q = Q' := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisjΩ hQΩ (hW hQ'W) hne)
        (self_mem_sigmaOrbit q k T Q) hQQ'
    exact hEq ▸ hQ'W
  have hinj : Function.Injective φ := by
    intro pJ pK heq
    have hg_eq : (φ pJ).1 = (φ pK).1 := congrArg Subtype.val heq
    let J₁ := pJ.1.map emb₁
    let J₂ := pJ.2.map emb₂
    let K₁ := pK.1.map emb₁
    let K₂ := pK.2.map emb₂
    have hJ₁ : J₁ ⊆ Ω₁ := fun Q hQ ↦ by obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hQ; exact x.2
    have hJ₂ : J₂ ⊆ Ω₂ := fun Q hQ ↦ by obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hQ; exact x.2
    have hK₁ : K₁ ⊆ Ω₁ := fun Q hQ ↦ by obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hQ; exact x.2
    have hK₂ : K₂ ⊆ Ω₂ := fun Q hQ ↦ by obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hQ; exact x.2
    change (∏ Q ∈ J₁, cyclotomicFactor F ζ Q ^ (p ^ r)) *
        (∏ Q ∈ J₂, orbitFactor F q k T ζ Q ^ (p ^ r)) =
      (∏ Q ∈ K₁, cyclotomicFactor F ζ Q ^ (p ^ r)) *
        (∏ Q ∈ K₂, orbitFactor F q k T ζ Q ^ (p ^ r)) at hg_eq
    rw [lcdSubsetPoly_eq_prod_biUnion hΩ hJ₁ hJ₂ (p ^ r),
      lcdSubsetPoly_eq_prod_biUnion hΩ hK₁ hK₂ (p ^ r)] at hg_eq
    let S := cyclotomicClasses (ZMod n₀) q k
    let UJ := (J₁ ∪ J₂).biUnion (sigmaOrbit q k T)
    let UK := (K₁ ∪ K₂).biUnion (sigmaOrbit q k T)
    have hJU_Ω : J₁ ∪ J₂ ⊆ Ω := Finset.union_subset
      (hJ₁.trans (Finset.filter_subset _ _)) (hJ₂.trans (Finset.filter_subset _ _))
    have hKU_Ω : K₁ ∪ K₂ ⊆ Ω := Finset.union_subset
      (hK₁.trans (Finset.filter_subset _ _)) (hK₂.trans (Finset.filter_subset _ _))
    have hUJ_S : UJ ⊆ S := fun R hR ↦ by
      obtain ⟨Q, hQ, hRQ⟩ := Finset.mem_biUnion.mp hR
      dsimp only [S]; rw [← hbiΩ]
      exact Finset.mem_biUnion.mpr ⟨Q, hJU_Ω hQ, hRQ⟩
    have hUK_S : UK ⊆ S := fun R hR ↦ by
      obtain ⟨Q, hQ, hRQ⟩ := Finset.mem_biUnion.mp hR
      dsimp only [S]; rw [← hbiΩ]
      exact Finset.mem_biUnion.mpr ⟨Q, hKU_Ω hQ, hRQ⟩
    have hprod_ind : ∀ {U : Finset (Finset (ZMod n₀))}, U ⊆ S →
        (∏ R ∈ U, cyclotomicFactor F ζ R ^ (p ^ r)) =
          ∏ R ∈ S, cyclotomicFactor F ζ R ^ (if R ∈ U then p ^ r else 0) := fun {U} hUS ↦ by
      have hEqU : U = S.filter (· ∈ U) := by
        ext R; simp only [Finset.mem_filter]; exact ⟨fun h ↦ ⟨hUS h, h⟩, And.right⟩
      conv_lhs => rw [hEqU]
      rw [Finset.prod_filter]
      exact Finset.prod_congr rfl fun R _ ↦ by split_ifs <;> simp
    have hprod_eq :
        (∏ R ∈ S, cyclotomicFactor F ζ R ^ (if R ∈ UJ then p ^ r else 0)) =
          ∏ R ∈ S, cyclotomicFactor F ζ R ^ (if R ∈ UK then p ^ r else 0) := by
      rw [← hprod_ind hUJ_S, ← hprod_ind hUK_S]; exact hg_eq
    have hexp_eq := eq_exponents_of_prod_pow_eq
      (fun _ hR ↦ monic_cyclotomicFactor hF hζ hR)
      (fun _ hR ↦ irreducible_cyclotomicFactor hF hζ hR)
      (fun R₁ hR₁ R₂ hR₂ hne ↦ isCoprime_of_isRelPrime_irreducible
        (irreducible_cyclotomicFactor hF hζ hR₁)
        (pairwise_isRelPrime_cyclotomicFactor hF hcop_q hζ hR₁ hR₂ hne))
      hprod_eq
    have hU_eq : UJ = UK := by
      ext R
      refine ⟨fun hR ↦ ?_, fun hR ↦ ?_⟩
      · have h := hexp_eq R (hUJ_S hR); simp only [hR, ↓reduceIte] at h
        by_contra hnot; simp only [hnot, ↓reduceIte] at h; exact pow_ne_zero r hp.ne_zero h
      · have h := hexp_eq R (hUK_S hR); simp only [hR, ↓reduceIte] at h
        by_contra hnot; simp only [hnot, ↓reduceIte] at h; exact pow_ne_zero r hp.ne_zero h.symm
    have hJK_union : J₁ ∪ J₂ = K₁ ∪ K₂ := by
      ext Q
      refine ⟨fun hQ ↦ (hmem_bi_iff hKU_Ω (hJU_Ω hQ)).mp ?_,
        fun hQ ↦ (hmem_bi_iff hJU_Ω (hKU_Ω hQ)).mp ?_⟩
      · change Q ∈ UK; rw [← hU_eq]; exact (hmem_bi_iff hJU_Ω (hJU_Ω hQ)).mpr hQ
      · change Q ∈ UJ; rw [hU_eq]; exact (hmem_bi_iff hKU_Ω (hKU_Ω hQ)).mpr hQ
    refine Prod.ext (Finset.ext fun x ↦ ?_) (Finset.ext fun y ↦ ?_)
    · have hx_not_J₂ : x.1 ∉ J₂ := fun hx₂ ↦ Finset.disjoint_left.mp hdisj x.2 (hJ₂ hx₂)
      have hx_not_K₂ : x.1 ∉ K₂ := fun hx₂ ↦ Finset.disjoint_left.mp hdisj x.2 (hK₂ hx₂)
      have h := Finset.ext_iff.mp hJK_union x.1
      simp only [Finset.mem_union, hx_not_J₂, hx_not_K₂, or_false] at h
      simpa [J₁, K₁, emb₁] using h
    · have hy_not_J₁ : y.1 ∉ J₁ := fun hy₁ ↦ Finset.disjoint_left.mp hdisj (hJ₁ hy₁) y.2
      have hy_not_K₁ : y.1 ∉ K₁ := fun hy₁ ↦ Finset.disjoint_left.mp hdisj (hK₁ hy₁) y.2
      have h := Finset.ext_iff.mp hJK_union y.1
      simp only [Finset.mem_union, hy_not_J₁, hy_not_K₁, false_or] at h
      simpa [J₂, K₂, emb₂] using h
  have hsurj : Function.Surjective φ := by
    rintro ⟨g, hgm, hgdvd, hlcd⟩
    obtain ⟨J₁, hJ₁, J₂, hJ₂, rfl⟩ :=
      (isGaloisLCD_cyclicCodeOfGenPoly_repeatedRoot_iff hp hm hq_eq hF r hcop hζ hΩ
        hgm hgdvd).mp hlcd
    refine ⟨(Finset.univ.filter (fun x : ↥Ω₁ ↦ x.1 ∈ J₁),
      Finset.univ.filter (fun y : ↥Ω₂ ↦ y.1 ∈ J₂)), Subtype.ext ?_⟩
    have hmap₁ : (Finset.univ.filter (fun x : ↥Ω₁ ↦ x.1 ∈ J₁)).map emb₁ = J₁ := by
      ext Q; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb₁,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨x, hx, hQx⟩ ↦ hQx ▸ hx, fun hQ ↦ ⟨⟨Q, hJ₁ hQ⟩, hQ, rfl⟩⟩
    have hmap₂ : (Finset.univ.filter (fun y : ↥Ω₂ ↦ y.1 ∈ J₂)).map emb₂ = J₂ := by
      ext Q; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb₂,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨y, hy, hQy⟩ ↦ hQy ▸ hy, fun hQ ↦ ⟨⟨Q, hJ₂ hQ⟩, hQ, rfl⟩⟩
    change (∏ Q ∈ (Finset.univ.filter (fun x : ↥Ω₁ ↦ x.1 ∈ J₁)).map emb₁,
          cyclotomicFactor F ζ Q ^ (p ^ r)) *
        (∏ Q ∈ (Finset.univ.filter (fun y : ↥Ω₂ ↦ y.1 ∈ J₂)).map emb₂,
          orbitFactor F q k T ζ Q ^ (p ^ r)) =
      (∏ Q ∈ J₁, cyclotomicFactor F ζ Q ^ (p ^ r)) *
        (∏ Q ∈ J₂, orbitFactor F q k T ζ Q ^ (p ^ r))
    rw [hmap₁, hmap₂]
  let eGen : Finset ↥Ω₁ × Finset ↥Ω₂ ≃ GenSub := Equiv.ofBijective φ ⟨hinj, hsurj⟩
  let eCode : GenSub ≃ { C : TauCeti.LinearCode F (Fin (n₀ * p ^ r)) //
      TauCeti.IsCyclicCode C ∧ C.IsGaloisLCD (galoisAut hq hF T).symm } :=
    (((Equiv.subtypeEquivRight fun _ ↦ and_assoc.symm).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter
        (fun g : F[X] ↦ g.Monic ∧ g ∣ X ^ (n₀ * p ^ r) - 1)
        (fun g : F[X] ↦
          (TauCeti.cyclicCodeOfGenPoly (n₀ * p ^ r) g).IsGaloisLCD
            (galoisAut hq hF T).symm)).symm).trans
      (Equiv.subtypeEquiv (InformationTheory.cyclicCodeGenPolyEquiv F (n₀ * p ^ r)) fun g ↦ by
        rw [InformationTheory.cyclicCodeGenPolyEquiv_apply_coe])).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter
        (fun C : TauCeti.LinearCode F (Fin (n₀ * p ^ r)) ↦ TauCeti.IsCyclicCode C)
        (fun C : TauCeti.LinearCode F (Fin (n₀ * p ^ r)) ↦
          C.IsGaloisLCD (galoisAut hq hF T).symm))
  rw [← Nat.card_congr (eGen.trans eCode), Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_finset, Fintype.card_finset, Fintype.card_coe, Fintype.card_coe, ← pow_add]

/-! ### Example: Galois LCD cyclic codes of length `34` over `GaloisField 2 4` -/

private lemma z17Class_ne_of_lt {i j : ℕ} (hi : i < 9) (hj : j < 9) (hne : i ≠ j) :
    z17Class i ≠ z17Class j := fun h ↦
  hne (z17Class_injOn (Finset.mem_coe.mpr (Finset.mem_range.mpr hi))
    (Finset.mem_coe.mpr (Finset.mem_range.mpr hj)) h)

private lemma z17_orbitFactor_T1 {E : Type*} [Field E] [Algebra (GaloisField 2 4) E]
    {ζ : E} :
    let f := fun i ↦ cyclotomicFactor (GaloisField 2 4) ζ (z17Class i)
    orbitFactor (GaloisField 2 4) 2 4 1 ζ (z17Class 1) = f 1 * f 2 * f 4 * f 8 ∧
      orbitFactor (GaloisField 2 4) 2 4 1 ζ (z17Class 3) = f 3 * f 5 * f 6 * f 7 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · have horb : sigmaOrbit 2 4 1 (z17Class 1) =
        ({1, 2, 4, 8} : Finset ℕ).image z17Class := by
      simpa using z17_sigmaOrbits_T1.2.2.2.2.2.2.2.2.2.2.1
    rw [orbitFactor_def, horb,
      Finset.prod_image (z17Class_injOn.mono (Finset.coe_subset.mpr (by decide)))]
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
      not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
    ring
  · have horb : sigmaOrbit 2 4 1 (z17Class 3) =
        ({3, 5, 6, 7} : Finset ℕ).image z17Class := by
      simpa using z17_sigmaOrbits_T1.2.2.2.2.2.2.2.2.2.2.2.1
    rw [orbitFactor_def, horb,
      Finset.prod_image (z17Class_injOn.mono (Finset.coe_subset.mpr (by decide)))]
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
      not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
    ring

/-- Over `GaloisField 2 4` (`q = 2`, `k = 4`, `T = 1`), `θ₁(a) = a ^ 2`, the orbit products for
`Q_1` and `Q_3` equal `A = f_1 f_2 f_4 f_8` and `B = f_3 f_5 f_6 f_7`, and
`X ^ 34 - 1 = (X ^ 17 - 1) ^ 2 = (X - 1) ^ 2 * A ^ 2 * B ^ 2`. -/
theorem z34_X_pow_34_sub_one_galoisLCD_eq {E : Type*} [Field E] [Algebra (GaloisField 2 4) E]
    {ζ : E} (hζ : IsPrimitiveRoot ζ 17) :
    let f := fun i ↦ cyclotomicFactor (GaloisField 2 4) ζ (z17Class i)
    let A := f 1 * f 2 * f 4 * f 8
    let B := f 3 * f 5 * f 6 * f 7
    (∀ a : GaloisField 2 4,
        galoisAut Nat.prime_two.isPrimePow card_galoisField_two_four 1 a = a ^ 2) ∧
      orbitFactor (GaloisField 2 4) 2 4 1 ζ (z17Class 1) = A ∧
      orbitFactor (GaloisField 2 4) 2 4 1 ζ (z17Class 3) = B ∧
      (X ^ 34 - 1 : (GaloisField 2 4)[X]) = (X ^ 17 - 1) ^ 2 ∧
      (X ^ 34 - 1 : (GaloisField 2 4)[X]) = (X - 1) ^ 2 * A ^ 2 * B ^ 2 := by
  dsimp only
  obtain ⟨horb1, horb3⟩ := z17_orbitFactor_T1 (ζ := ζ)
  have hsq : (X ^ 34 - 1 : (GaloisField 2 4)[X]) = (X ^ 17 - 1) ^ 2 :=
    X_pow_mul_prime_pow_sub_one Nat.prime_two Nat.one_pos rfl card_galoisField_two_four 17 1
  refine ⟨fun a ↦ by simp [galoisAut_apply], horb1, horb3, hsq, ?_⟩
  rw [hsq, (z17_case_T1 hζ).1]
  ring

/-- Generator polynomial characterization of `θ₁`-LCD cyclic codes of length `34` over
`GaloisField 2 4`: a monic divisor `g` of `X ^ 34 - 1` generates a `θ₁`-LCD cyclic code if and
only if `g = (X - 1) ^ ε₀ * A ^ ε₁ * B ^ ε₂` with `ε₀, ε₁, ε₂ ∈ {0, 2}`. -/
theorem z34_isGaloisLCD_cyclicCodeOfGenPoly_T1_iff {E : Type*} [Field E]
    [Algebra (GaloisField 2 4) E] {ζ : E} (hζ : IsPrimitiveRoot ζ 17)
    {g : (GaloisField 2 4)[X]} (hgm : g.Monic) (hgdvd : g ∣ X ^ 34 - 1) :
    let f := fun i ↦ cyclotomicFactor (GaloisField 2 4) ζ (z17Class i)
    let A := f 1 * f 2 * f 4 * f 8
    let B := f 3 * f 5 * f 6 * f 7
    (TauCeti.cyclicCodeOfGenPoly 34 g).IsGaloisLCD
        (galoisAut Nat.prime_two.isPrimePow card_galoisField_two_four 1).symm ↔
      ∃ ε₀ ∈ ({0, 2} : Finset ℕ), ∃ ε₁ ∈ ({0, 2} : Finset ℕ), ∃ ε₂ ∈ ({0, 2} : Finset ℕ),
        g = (X - 1) ^ ε₀ * A ^ ε₁ * B ^ ε₂ := by
  classical
  dsimp only
  have hΩ := z17_sigmaOrbits_T1.2.2.2.2.2.2.2.2.2.2.2.2
  have hiff := isGaloisLCD_cyclicCodeOfGenPoly_repeatedRoot_iff_exponents (q := 2)
    Nat.prime_two Nat.one_pos (by norm_num) card_galoisField_two_four 1 (by decide) hζ hΩ hgm hgdvd
  change (TauCeti.cyclicCodeOfGenPoly 34 g).IsGaloisLCD
      (galoisAut Nat.prime_two.isPrimePow card_galoisField_two_four 1).symm ↔ _ at hiff
  rw [hiff, z17_filter_T1.1, z17_filter_T1.2]
  have hne01 := z17Class_ne_of_lt (i := 0) (j := 1) (by decide) (by decide) (by decide)
  have hne03 := z17Class_ne_of_lt (i := 0) (j := 3) (by decide) (by decide) (by decide)
  have hne13 := z17Class_ne_of_lt (i := 1) (j := 3) (by decide) (by decide) (by decide)
  obtain ⟨horb1, horb3⟩ := z17_orbitFactor_T1 (ζ := ζ)
  have hf0 : cyclotomicFactor (GaloisField 2 4) ζ (z17Class 0) = X - 1 := by
    rw [z17Class_explicit.1, cyclotomicFactor_zero]
  constructor
  · rintro ⟨ε, hε₁, hε₂, rfl⟩
    refine ⟨ε (z17Class 0), hε₁ (z17Class 0) (Finset.mem_singleton_self _),
      ε (z17Class 1), hε₂ (z17Class 1) (by simp),
      ε (z17Class 3), hε₂ (z17Class 3) (by simp), ?_⟩
    rw [Finset.prod_singleton, Finset.prod_pair hne13, hf0, horb1, horb3]
    ring
  · rintro ⟨ε₀, hε₀, ε₁, hε₁, ε₂, hε₂, rfl⟩
    let ε : Finset (ZMod 17) → ℕ := fun Q ↦
      if Q = z17Class 0 then ε₀ else if Q = z17Class 1 then ε₁ else ε₂
    have hval0 : ε (z17Class 0) = ε₀ := by simp [ε]
    have hval1 : ε (z17Class 1) = ε₁ := by simp [ε, hne01.symm]
    have hval3 : ε (z17Class 3) = ε₂ := by simp [ε, hne03.symm, hne13.symm]
    refine ⟨ε, ?_, ?_, ?_⟩
    · intro Q hQ; rw [Finset.mem_singleton.mp hQ, hval0]; exact hε₀
    · intro Q hQ
      rcases Finset.mem_insert.mp hQ with rfl | hQ3
      · rw [hval1]; exact hε₁
      · rw [Finset.mem_singleton.mp hQ3, hval3]; exact hε₂
    · rw [Finset.prod_singleton, Finset.prod_pair hne13, hf0, horb1, horb3, hval0, hval1, hval3]
      ring

/-- Every polynomial `(X - 1) ^ ε₀ * A ^ ε₁ * B ^ ε₂` with `ε₀, ε₁, ε₂ ∈ {0, 2}` is a monic
divisor of `X ^ 34 - 1` generating a `θ₁`-LCD cyclic code of length `34` over `GaloisField 2 4`. -/
theorem z34_monic_dvd_isGaloisLCD_T1_of_mem {E : Type*} [Field E]
    [Algebra (GaloisField 2 4) E] {ζ : E} (hζ : IsPrimitiveRoot ζ 17)
    {ε₀ ε₁ ε₂ : ℕ} (hε₀ : ε₀ ∈ ({0, 2} : Finset ℕ)) (hε₁ : ε₁ ∈ ({0, 2} : Finset ℕ))
    (hε₂ : ε₂ ∈ ({0, 2} : Finset ℕ)) :
    let f := fun i ↦ cyclotomicFactor (GaloisField 2 4) ζ (z17Class i)
    let A := f 1 * f 2 * f 4 * f 8
    let B := f 3 * f 5 * f 6 * f 7
    let g := (X - 1) ^ ε₀ * A ^ ε₁ * B ^ ε₂
    g.Monic ∧ g ∣ X ^ 34 - 1 ∧
      (TauCeti.cyclicCodeOfGenPoly 34 g).IsGaloisLCD
        (galoisAut Nat.prime_two.isPrimePow card_galoisField_two_four 1).symm := by
  dsimp only
  let f := fun i ↦ cyclotomicFactor (GaloisField 2 4) ζ (z17Class i)
  let A := f 1 * f 2 * f 4 * f 8
  let B := f 3 * f 5 * f 6 * f 7
  obtain ⟨horb1, horb3⟩ := z17_orbitFactor_T1 (ζ := ζ)
  have hAm : A.Monic := by
    dsimp only [A, f]; rw [← horb1]
    exact monic_orbitFactor card_galoisField_two_four hζ (z17Class_mem_cyclotomicClasses 1)
  have hBm : B.Monic := by
    dsimp only [B, f]; rw [← horb3]
    exact monic_orbitFactor card_galoisField_two_four hζ (z17Class_mem_cyclotomicClasses 3)
  have hgm : ((X - 1 : (GaloisField 2 4)[X]) ^ ε₀ * A ^ ε₁ * B ^ ε₂).Monic :=
    (((monic_X_sub_C (1 : GaloisField 2 4)).pow ε₀).mul (hAm.pow ε₁)).mul (hBm.pow ε₂)
  have hle0 : ε₀ ≤ 2 := by rcases Finset.mem_insert.mp hε₀ with rfl | h <;> simp_all
  have hle1 : ε₁ ≤ 2 := by rcases Finset.mem_insert.mp hε₁ with rfl | h <;> simp_all
  have hle2 : ε₂ ≤ 2 := by rcases Finset.mem_insert.mp hε₂ with rfl | h <;> simp_all
  have hdvd : (X - 1 : (GaloisField 2 4)[X]) ^ ε₀ * A ^ ε₁ * B ^ ε₂ ∣ X ^ 34 - 1 := by
    rw [(z34_X_pow_34_sub_one_galoisLCD_eq hζ).2.2.2.2]
    exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow _ hle0) (pow_dvd_pow _ hle1)) (pow_dvd_pow _ hle2)
  exact ⟨hgm, hdvd, (z34_isGaloisLCD_cyclicCodeOfGenPoly_T1_iff hζ hgm hdvd).mpr
    ⟨ε₀, hε₀, ε₁, hε₁, ε₂, hε₂, rfl⟩⟩

/-- Explicit `θ₁`-LCD cyclic codes of length `34` over `GaloisField 2 4` generated by
`(X - 1) ^ 2 * A ^ 2` and `A ^ 2 * B ^ 2`. -/
theorem z34_isGaloisLCD_examples_T1 {E : Type*} [Field E] [Algebra (GaloisField 2 4) E]
    {ζ : E} (hζ : IsPrimitiveRoot ζ 17) :
    let f := fun i ↦ cyclotomicFactor (GaloisField 2 4) ζ (z17Class i)
    let A := f 1 * f 2 * f 4 * f 8
    let B := f 3 * f 5 * f 6 * f 7
    ((X - 1) ^ 2 * A ^ 2).Monic ∧
      (X - 1) ^ 2 * A ^ 2 ∣ X ^ 34 - 1 ∧
      (TauCeti.cyclicCodeOfGenPoly 34 ((X - 1) ^ 2 * A ^ 2)).IsGaloisLCD
        (galoisAut Nat.prime_two.isPrimePow card_galoisField_two_four 1).symm ∧
      (A ^ 2 * B ^ 2).Monic ∧
      A ^ 2 * B ^ 2 ∣ X ^ 34 - 1 ∧
      (TauCeti.cyclicCodeOfGenPoly 34 (A ^ 2 * B ^ 2)).IsGaloisLCD
        (galoisAut Nat.prime_two.isPrimePow card_galoisField_two_four 1).symm := by
  dsimp only
  have hex₁ := z34_monic_dvd_isGaloisLCD_T1_of_mem hζ
    (by decide : 2 ∈ ({0, 2} : Finset ℕ))
    (by decide : 2 ∈ ({0, 2} : Finset ℕ))
    (by decide : 0 ∈ ({0, 2} : Finset ℕ))
  have hex₂ := z34_monic_dvd_isGaloisLCD_T1_of_mem hζ
    (by decide : 0 ∈ ({0, 2} : Finset ℕ))
    (by decide : 2 ∈ ({0, 2} : Finset ℕ))
    (by decide : 2 ∈ ({0, 2} : Finset ℕ))
  dsimp only at hex₁ hex₂
  rw [pow_zero, mul_one] at hex₁
  rw [pow_zero, one_mul] at hex₂
  exact ⟨hex₁.1, hex₁.2.1, hex₁.2.2, hex₂.1, hex₂.2.1, hex₂.2.2⟩

/-- There are `8` `θ₁`-LCD cyclic codes of length `34` over `GaloisField 2 4`. -/
theorem z34_card_isGaloisLCD_cyclicCodes_T1 :
    Nat.card { C : TauCeti.LinearCode (GaloisField 2 4) (Fin 34) //
        TauCeti.IsCyclicCode C ∧
          C.IsGaloisLCD
            (galoisAut Nat.prime_two.isPrimePow card_galoisField_two_four 1).symm } = 8 := by
  have hΩ := z17_sigmaOrbits_T1.2.2.2.2.2.2.2.2.2.2.2.2
  have hcard := card_isGaloisLCD_cyclicCodes (q := 2)
    Nat.prime_two Nat.one_pos (by norm_num) card_galoisField_two_four 1 (by decide) hΩ
  change Nat.card { C : TauCeti.LinearCode (GaloisField 2 4) (Fin 34) //
      TauCeti.IsCyclicCode C ∧
        C.IsGaloisLCD
          (galoisAut Nat.prime_two.isPrimePow card_galoisField_two_four 1).symm } = _ at hcard
  have hne13 := z17Class_ne_of_lt (i := 1) (j := 3) (by decide) (by decide) (by decide)
  rw [hcard, z17_filter_T1.1, z17_filter_T1.2, Finset.card_singleton, Finset.card_pair hne13]
  norm_num

end Papers.arxiv_2605_27933
