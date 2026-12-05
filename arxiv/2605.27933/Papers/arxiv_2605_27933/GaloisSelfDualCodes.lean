module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Somphong Jitman and Panthakan Boonsuriyatham,
"Good Integers: (T,k)-Subclasses and Applications to Galois Duality in Coding Theory",
arXiv:2605.27933 (v1), https://arxiv.org/abs/2605.27933. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2605_27933.SimpleRootReciprocal

/-!
# Galois Self-Dual Cyclic Codes

Theory and classification of Galois (`θ`-)self-dual cyclic codes over a finite field `F` of
cardinality `q ^ k` with respect to the `q ^ T`-power Galois automorphism `θ(a) = a ^ (q ^ T)`:

1. Existence and parity criterion: a `θ`-self-dual cyclic code of length `n` over `F` exists if and
   only if both `q` and `n` are even. In particular, simple-root (`gcd(n, q) = 1` or
   `gcd(n, char F) = 1`) `θ`-self-dual cyclic codes do not exist.
2. General repeated-root generator-polynomial characterization for `q = 2 ^ ν` (`ν ≥ 1`) and
   `n = n₀ * 2 ^ r` (`r ≥ 1`, `n₀` odd): a monic divisor `g(x)` of `x ^ n - 1` generates a
   `θ`-self-dual cyclic code if and only if every singleton-orbit factor `f_Q` (`Q ∈ Ω₁`) occurs
   with exponent `2 ^ (r - 1)` and every nontrivial-orbit factor `f_R` (`R ∈ O(Q)`, `Q ∈ Ω₂`)
   satisfies `a_{σ(R)} = 2 ^ r - a_R` (equivalently `a_R = 2 ^ r - a_{σ⁻¹(R)}`).
3. Orbit-parity consequences along a `σ`-orbit `O(Q) = {Q_0, ..., Q_{m - 1}}`: alternating
   complementary exponents `(b, 2 ^ r - b, ...)` when `m` is even, and forced half-multiplicity
   `2 ^ (r - 1)` across the entire orbit when `m` is odd.
4. Explicit generator-polynomial formula and exact code count `(2 ^ r + 1) ^ |Ω₂|` when
   `Q ↦ -q ^ T Q` is an involution on `q ^ k`-cyclotomic classes modulo `n₀`, together with worked
   classifications at length `34 = 17 * 2` over `GaloisField 2 4` for `T = 1` and `T = 2`.

All results are proved under standard Lean axioms.

## Main declarations

* `exists_isGaloisSelfDual_cyclicCode_iff`, `not_exists_isGaloisSelfDual_cyclicCode_of_coprime`,
  `not_exists_isGaloisSelfDual_cyclicCode_of_coprime_ringChar`: existence equivalence (`Even q` and
  `Even n`) and nonexistence of simple-root `θ`-self-dual cyclic codes.
* `isGaloisSelfDual_cyclicCodeOfGenPoly_repeatedRoot_iff`,
  `isGaloisSelfDual_cyclicCodeOfGenPoly_repeatedRoot_preimage_iff`: general repeated-root
  exponent characterizations of `θ`-self-dual cyclic codes.
* `orbit_exponent_step_iff`, `orbit_exponent_pred_iff`, `orbit_exponent_alternating`,
  `orbit_exponent_even_iff`, `orbit_exponent_eq_half_of_odd`: cyclic-index and orbit-parity
  analyses along `σ`-orbits.
* `card_sigmaOrbit_eq_two_of_involutive`, `isGaloisSelfDual_cyclicCodeOfGenPoly_of_involutive_iff`,
  `card_isGaloisSelfDual_cyclicCodes_of_involutive`: explicit generator-polynomial classification
  and `(2 ^ r + 1) ^ |Ω₂|` enumeration in the involutory regime.
* `z17_sigmaOrbits_T1_not_involutive`, `z17_length34_selfDual_T1`,
  `z17_length34_selfDual_T2_genPoly_iff`, `z17_length34_selfDual_T2_X_pow_17_sub_one`,
  `card_z17_length34_selfDual_T2`: concrete constructions, complete generator description, and the
  `81`-code count for length `34` over `GaloisField 2 4`.

## Source correspondence

Formalizes Section 5.4 of Somphong Jitman and Panthakan Boonsuriyatham, *Good Integers:
`(T,k)`-Subclasses and Applications to Galois Duality in Coding Theory*, `arXiv:2605.27933v1`:
* `\label{lem:selfdual-even}`: `exists_isGaloisSelfDual_cyclicCode_iff`,
  `not_exists_isGaloisSelfDual_cyclicCode_of_coprime`,
  `not_exists_isGaloisSelfDual_cyclicCode_of_coprime_ringChar`.
* `\label{thm:rr-selfdual-general}`: `isGaloisSelfDual_cyclicCodeOfGenPoly_repeatedRoot_iff`,
  `isGaloisSelfDual_cyclicCodeOfGenPoly_repeatedRoot_preimage_iff`.
* `\label{rem:orbit-parity}`: `orbit_exponent_step_iff`, `orbit_exponent_pred_iff`,
  `orbit_exponent_alternating`, `orbit_exponent_even_iff`, `orbit_exponent_eq_half_of_odd`.
* `\label{cor:rr-selfdual-involutory}`: `card_sigmaOrbit_eq_two_of_involutive`,
  `isGaloisSelfDual_cyclicCodeOfGenPoly_of_involutive_iff`,
  `card_isGaloisSelfDual_cyclicCodes_of_involutive`.
* `\label{ex:theta-selfdual-34-T1}`: `z17_sigmaOrbits_T1_not_involutive`,
  `z17_length34_selfDual_T1`.
* `\label{ex:theta-selfdual-34-T2}`: `z17_length34_selfDual_T2_genPoly_iff`,
  `z17_length34_selfDual_T2_X_pow_17_sub_one`, `card_z17_length34_selfDual_T2`.
-/

public section

namespace Papers.arxiv_2605_27933

open Polynomial

/-! ### Existence and parity criterion for `θ`-self-dual cyclic codes -/

private lemma exists_coprime_mul_prime_pow {p : ℕ} (hp : p.Prime) :
    ∀ {n : ℕ}, n ≠ 0 → ∃ n₀ r : ℕ, n₀ ≠ 0 ∧ Nat.Coprime n₀ p ∧ n = n₀ * p ^ r := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hdvd : p ∣ n
    · obtain ⟨m, rfl⟩ := hdvd
      have hm_ne : m ≠ 0 := right_ne_zero_of_mul hn
      have hm_lt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm_ne) hp.one_lt
      obtain ⟨n₀, r, hn₀, hcop, hm_eq⟩ := ih m hm_lt hm_ne
      exact ⟨n₀, r + 1, hn₀, hcop, by rw [hm_eq, pow_succ]; ring⟩
    · exact ⟨n, 0, hn, (hp.coprime_iff_not_dvd.mpr hdvd).symm, by simp⟩

private lemma rootMultiplicity_one_pow {F : Type*} [Field F] {f : F[X]} (hf : f ≠ 0) (m : ℕ) :
    rootMultiplicity 1 (f ^ m) = m * rootMultiplicity 1 f := by
  induction m with
  | zero => rw [pow_zero, zero_mul, rootMultiplicity_eq_zero (by simp)]
  | succ m ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero m hf) hf), ih, Nat.succ_mul,
      add_comm]

private lemma rootMultiplicity_one_X_pow_sub_one {F : Type*} [Field F] [Finite F] {n₀ r : ℕ}
    (hn₀ : n₀ ≠ 0) (hcop : Nat.Coprime n₀ (ringChar F)) :
    rootMultiplicity 1 (X ^ (n₀ * (ringChar F) ^ r) - 1 : F[X]) = (ringChar F) ^ r := by
  classical
  let p := ringChar F
  have hp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have hchar : CharP F p := ringChar.charP F
  have hpow : (X ^ (n₀ * p ^ r) - 1 : F[X]) = (X ^ n₀ - 1) ^ (p ^ r) := by
    rw [sub_pow_char_pow (X ^ n₀ : F[X]) 1 r (p := p), ← pow_mul, one_pow]
  let Q₀ : F[X] := ∑ j ∈ Finset.range n₀, X ^ j
  have hfac : (X ^ n₀ - 1 : F[X]) = Q₀ * (X - C 1) := by
    simpa [Q₀] using (geom_sum_mul (X : F[X]) n₀).symm
  have hndvd_p : ¬ p ∣ n₀ := fun hd ↦
    hp.out.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl)
  have hn₀F : (n₀ : F) ≠ 0 := mt (CharP.cast_eq_zero_iff F p n₀).mp hndvd_p
  have heval_Q₀ : Q₀.eval 1 ≠ 0 := by simpa [Q₀] using hn₀F
  have hQ₀_ne : Q₀ ≠ 0 := fun h0 ↦ heval_Q₀ (by simp [h0])
  have hX1_ne : (X - C (1 : F)) ≠ 0 := X_sub_C_ne_zero 1
  have hrm_X1 : rootMultiplicity 1 (X - C (1 : F)) = 1 := by
    rw [rootMultiplicity_X_sub_C]; simp
  have hrm_base : rootMultiplicity 1 (X ^ n₀ - 1 : F[X]) = 1 := by
    rw [hfac, rootMultiplicity_mul (mul_ne_zero hQ₀_ne hX1_ne),
      rootMultiplicity_eq_zero (show ¬ Q₀.IsRoot 1 from heval_Q₀), hrm_X1, zero_add]
  have hbase_ne : (X ^ n₀ - 1 : F[X]) ≠ 0 := by
    simpa using X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hn₀) (1 : F)
  change rootMultiplicity 1 (X ^ (n₀ * p ^ r) - 1 : F[X]) = p ^ r
  rw [hpow, rootMultiplicity_one_pow hbase_ne, hrm_base, mul_one]

private lemma eval_one_galoisReciprocal_eq_zero_iff {F : Type*} [Field F] (θ : F ≃+* F)
    {u : F[X]} (hu0 : u.coeff 0 ≠ 0) :
    (u.galoisReciprocal θ).eval 1 = 0 ↔ u.eval 1 = 0 := by
  have hθ0 : (θ (u.coeff 0))⁻¹ ≠ 0 := inv_ne_zero (mt θ.map_eq_zero_iff.mp hu0)
  have hrev : ((u.map θ.toRingHom).reverse).eval 1 = θ (u.eval 1) := by
    have haev :=
      TauCeti.aeval_reverse_eq_pow_mul (u.map θ.toRingHom) (one_ne_zero : (1 : F) ≠ 0)
    simpa [aeval_def, eval_map_apply] using haev
  rw [galoisReciprocal_def, eval_mul, eval_C, hrev, mul_eq_zero, or_iff_right hθ0,
    θ.map_eq_zero_iff]

private lemma rootMultiplicity_one_galoisReciprocal {F : Type*} [Field F] (θ : F ≃+* F)
    {h : F[X]} (hh0 : h.coeff 0 ≠ 0) :
    rootMultiplicity 1 (h.galoisReciprocal θ) = rootMultiplicity 1 h := by
  classical
  have hh_ne : h ≠ 0 := fun h0 ↦ hh0 (by simp [h0])
  set b := rootMultiplicity 1 h
  obtain ⟨u, hu_eq, hu_ndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd h hh_ne 1
  have hX1 : (X - C (1 : F)) = X - 1 := by simp
  rw [hX1] at hu_eq
  have hpow0 : ((X - 1 : F[X]) ^ b).coeff 0 ≠ 0 := by
    intro h0; apply hh0; rw [hu_eq, mul_coeff_zero, h0, zero_mul]
  have hu0 : u.coeff 0 ≠ 0 := by
    intro h0; apply hh0; rw [hu_eq, mul_coeff_zero, h0, mul_zero]
  have hrec : h.galoisReciprocal θ = (X - C 1) ^ b * u.galoisReciprocal θ := by
    rw [hu_eq, galoisReciprocal_mul θ hpow0 hu0,
      galoisReciprocal_pow θ (by simp : (X - 1 : F[X]).coeff 0 ≠ 0) b,
      galoisReciprocal_X_sub_one, hX1]
  have hu_nroot : ¬ u.IsRoot 1 := fun hr ↦ hu_ndvd (dvd_iff_isRoot.mpr hr)
  have hurec_nroot : ¬ (u.galoisReciprocal θ).IsRoot 1 := by
    rw [IsRoot.def, eval_one_galoisReciprocal_eq_zero_iff θ hu0]; exact hu_nroot
  have hurec_ne : u.galoisReciprocal θ ≠ 0 := fun h0 ↦ hurec_nroot (by simp [h0])
  have hXpow_ne : (X - C (1 : F)) ^ b ≠ 0 := pow_ne_zero b (X_sub_C_ne_zero 1)
  have hrm_X1 : rootMultiplicity 1 (X - C (1 : F)) = 1 := by
    rw [rootMultiplicity_X_sub_C]; simp
  rw [hrec, rootMultiplicity_mul (mul_ne_zero hXpow_ne hurec_ne),
    rootMultiplicity_one_pow (X_sub_C_ne_zero 1) b, hrm_X1,
    rootMultiplicity_eq_zero hurec_nroot, mul_one, add_zero]

/-- A `θ`-self-dual cyclic code of length `n` over a finite field `F` of cardinality `q ^ k`
exists if and only if both `q` and `n` are even. -/
theorem exists_isGaloisSelfDual_cyclicCode_iff {F : Type*} [Field F] [Fintype F]
    {q k n : ℕ} [NeZero n] (hq : IsPrimePow q) (hF : Fintype.card F = q ^ k) (T : ℕ) :
    (∃ C : TauCeti.LinearCode F (Fin n),
        TauCeti.IsCyclicCode C ∧ C.IsGaloisSelfDual (galoisAut hq hF T).symm) ↔
      Even q ∧ Even n := by
  set θ := galoisAut hq hF T
  constructor
  · rintro ⟨C, hC_cyc, hC_sd⟩
    obtain ⟨g, ⟨hgm, hgd, rfl⟩, -⟩ :=
      InformationTheory.existsUnique_monic_dvd_cyclicCodeOfGenPoly hC_cyc
    obtain ⟨h, hgh_eq⟩ := hgd
    have hgh : g * h = X ^ n - 1 := hgh_eq.symm
    have hg_eq : g = h.galoisReciprocal θ :=
      (isGaloisSelfDual_galoisAut_symm_cyclicCodeOfGenPoly_iff hq hF T hgm hgh).mp hC_sd
    let p := ringChar F
    have hp : p.Prime := CharP.char_is_prime F p
    obtain ⟨n₀, r, hn₀, hcop, hn_eq⟩ := exists_coprime_mul_prime_pow hp (NeZero.ne n)
    have hXn_ne : (X ^ n - 1 : F[X]) ≠ 0 := by
      simpa using X_pow_sub_C_ne_zero (NeZero.pos n) (1 : F)
    have hh0 : h.coeff 0 ≠ 0 := by
      simpa only [coeff_zero_eq_eval_zero] using
        TauCeti.eval_zero_ne_zero_of_dvd_X_pow_sub_one ⟨g, by rw [← hgh, mul_comm]⟩
    have hrm_sum : rootMultiplicity 1 g + rootMultiplicity 1 h = p ^ r := by
      rw [← rootMultiplicity_mul (hgh ▸ hXn_ne), hgh, hn_eq]
      exact rootMultiplicity_one_X_pow_sub_one hn₀ hcop
    have hrm_eq : rootMultiplicity 1 g = rootMultiplicity 1 h := by
      rw [hg_eq, rootMultiplicity_one_galoisReciprocal θ hh0]
    have htwo_mul : 2 * rootMultiplicity 1 h = p ^ r := by omega
    have h2_dvd_pow : 2 ∣ p ^ r := ⟨rootMultiplicity 1 h, htwo_mul.symm⟩
    have hp_eq_two : p = 2 :=
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
        (Nat.prime_two.dvd_of_dvd_pow h2_dvd_pow)).symm
    have hr_pos : 0 < r := by
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · simp at htwo_mul
      · exact hr_pos
    have heven_q : Even q := (even_iff_ringChar_eq_two hq hF).mpr hp_eq_two
    have heven_n : Even n := by
      rw [even_iff_two_dvd, hn_eq, hp_eq_two]
      exact dvd_mul_of_dvd_right (dvd_pow_self 2 hr_pos.ne') n₀
    exact ⟨heven_q, heven_n⟩
  · rintro ⟨heven_q, heven_n⟩
    have hp_two : ringChar F = 2 := (even_iff_ringChar_eq_two hq hF).mp heven_q
    have hchar : CharP F 2 := hp_two ▸ ringChar.charP F
    have hchar_poly : CharP F[X] 2 := Polynomial.charP
    obtain ⟨m, hm_eq⟩ := heven_n
    have hm_ne : m ≠ 0 := by have := NeZero.ne n; omega
    have : NeZero m := ⟨hm_ne⟩
    let g : F[X] := X ^ m - 1
    have hgm : g.Monic := by simpa using monic_X_pow_sub_C (1 : F) hm_ne
    have h2_zero : (2 : F[X]) = 0 := CharP.cast_eq_zero F[X] 2
    have hgg : g * g = X ^ n - 1 := by
      have hn_mul : n = m * 2 := by omega
      calc
        g * g = (X ^ m) ^ 2 - 2 * X ^ m + (2 - 1) := by dsimp [g]; ring
        _ = X ^ n - 1 := by rw [h2_zero, ← pow_mul, ← hn_mul]; ring
    have hgd : g ∣ X ^ n - 1 := ⟨g, hgg.symm⟩
    refine ⟨TauCeti.cyclicCodeOfGenPoly n g, TauCeti.isCyclicCode_cyclicCodeOfGenPoly hgd, ?_⟩
    rw [isGaloisSelfDual_galoisAut_symm_cyclicCodeOfGenPoly_iff hq hF T hgm hgg]
    exact (galoisReciprocal_X_pow_sub_one θ (n := m)).symm

/-- Simple-root (`gcd(n, q) = 1`) `θ`-self-dual cyclic codes of length `n` over `F` do not
exist. -/
theorem not_exists_isGaloisSelfDual_cyclicCode_of_coprime {F : Type*} [Field F] [Fintype F]
    {q k n : ℕ} [NeZero n] (hq : IsPrimePow q) (hF : Fintype.card F = q ^ k) (T : ℕ)
    (hcop : Nat.Coprime n q) :
    ¬ ∃ C : TauCeti.LinearCode F (Fin n),
        TauCeti.IsCyclicCode C ∧ C.IsGaloisSelfDual (galoisAut hq hF T).symm := by
  rw [exists_isGaloisSelfDual_cyclicCode_iff hq hF T]
  rintro ⟨heven_q, heven_n⟩
  exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2)
    (even_iff_two_dvd.mp heven_n) (even_iff_two_dvd.mp heven_q) hcop

/-- Simple-root (`gcd(n, ringChar F) = 1`) `θ`-self-dual cyclic codes of length `n` over `F` do
not exist. -/
theorem not_exists_isGaloisSelfDual_cyclicCode_of_coprime_ringChar {F : Type*} [Field F]
    [Fintype F] {q k n : ℕ} [NeZero n] (hq : IsPrimePow q) (hF : Fintype.card F = q ^ k)
    (T : ℕ) (hcop : Nat.Coprime n (ringChar F)) :
    ¬ ∃ C : TauCeti.LinearCode F (Fin n),
        TauCeti.IsCyclicCode C ∧ C.IsGaloisSelfDual (galoisAut hq hF T).symm := by
  obtain ⟨m, _, hm⟩ := exists_ringChar_pow_eq hq hF
  exact not_exists_isGaloisSelfDual_cyclicCode_of_coprime hq hF T (hm ▸ hcop.pow_right m)

/-! ### Repeated-root divisor exponents and general `θ`-self-dual characterization -/

private lemma exists_dvd_of_prime_dvd_prod {M α : Type*} [CommMonoidWithZero M] {p : M}
    (hp : Prime p) {s : Finset α} {g : α → M} (hdvd : p ∣ ∏ i ∈ s, g i) :
    ∃ i ∈ s, p ∣ g i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty] at hdvd; exact absurd (isUnit_of_dvd_one hdvd) hp.not_isUnit
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_or_dvd hdvd with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨i, hi, hpi⟩ := ih hps; exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

private lemma not_dvd_prod_pow_erase {F ι : Type*} [Field F] [DecidableEq ι] {S : Finset ι}
    {p : ι → F[X]} (hp_irr : ∀ i ∈ S, Irreducible (p i))
    (hp_rel : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsRelPrime (p i) (p j))
    {i : ι} (hi : i ∈ S) (c : ι → ℕ) :
    ¬ p i ∣ ∏ j ∈ S.erase i, p j ^ c j := by
  intro hdvd
  obtain ⟨j, hj_er, hpij_pow⟩ := exists_dvd_of_prime_dvd_prod (hp_irr i hi).prime hdvd
  obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hj_er
  have hpij : p i ∣ p j := (hp_irr i hi).prime.dvd_of_dvd_pow hpij_pow
  exact (hp_irr i hi).not_isUnit (hp_rel i hi j hj hji.symm dvd_rfl hpij)

private lemma eq_on_of_prod_pow_eq {F ι : Type*} [Field F] {S : Finset ι} {p : ι → F[X]}
    (hp_monic : ∀ i ∈ S, (p i).Monic) (hp_irr : ∀ i ∈ S, Irreducible (p i))
    (hp_rel : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsRelPrime (p i) (p j))
    {a b : ι → ℕ} (heq : ∏ i ∈ S, p i ^ a i = ∏ i ∈ S, p i ^ b i) :
    ∀ i ∈ S, a i = b i := by
  classical
  have hle : ∀ {u v : ι → ℕ}, ∏ k ∈ S, p k ^ u k = ∏ k ∈ S, p k ^ v k → ∀ i ∈ S, u i ≤ v i := by
    intro u v huv i hi
    by_contra hnot
    have hlt : v i < u i := Nat.lt_of_not_ge hnot
    rw [← Finset.mul_prod_erase S (fun k ↦ p k ^ u k) hi,
      ← Finset.mul_prod_erase S (fun k ↦ p k ^ v k) hi,
      show u i = v i + (u i - v i) by omega, pow_add, mul_assoc] at huv
    have hcancel := mul_left_cancel₀ ((hp_monic i hi).pow (v i)).ne_zero huv
    have hdvd : p i ∣ ∏ j ∈ S.erase i, p j ^ v j :=
      hcancel ▸ dvd_mul_of_dvd_left (dvd_pow_self (p i) (by omega)) _
    exact not_dvd_prod_pow_erase hp_irr hp_rel hi v hdvd
  exact fun i hi ↦ le_antisymm (hle heq i hi) (hle heq.symm i hi)

private lemma exists_exp_of_monic_dvd_prod_pow {F ι : Type*} [Field F] {S : Finset ι}
    {p : ι → F[X]} (hp_monic : ∀ i ∈ S, (p i).Monic) (hp_irr : ∀ i ∈ S, Irreducible (p i)) :
    ∀ (B : ι → ℕ) {g : F[X]}, g.Monic → g ∣ ∏ i ∈ S, p i ^ B i →
      ∃ a : ι → ℕ, (∀ i ∈ S, a i ≤ B i) ∧ g = ∏ i ∈ S, p i ^ a i := by
  classical
  intro B g hgm hgd
  suffices ∀ d : ℕ, ∀ (B : ι → ℕ) {g : F[X]}, g.natDegree = d → g.Monic →
      g ∣ ∏ i ∈ S, p i ^ B i → ∃ a : ι → ℕ, (∀ i ∈ S, a i ≤ B i) ∧ g = ∏ i ∈ S, p i ^ a i from
    this g.natDegree B rfl hgm hgd
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro B g hdeg hgm hgd
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · refine ⟨fun _ ↦ 0, fun _ _ ↦ Nat.zero_le _, ?_⟩
      simp [Polynomial.eq_one_of_monic_natDegree_zero hgm hdeg]
    · have hnu : ¬ IsUnit g := fun hu ↦
        (Nat.ne_of_gt hd_pos) (hdeg ▸ Polynomial.natDegree_eq_zero_of_isUnit hu)
      obtain ⟨q, hq_irr, hqg⟩ := WfDvdMonoid.exists_irreducible_factor hnu hgm.ne_zero
      obtain ⟨i₀, hi₀, hqi₀_pow⟩ :=
        exists_dvd_of_prime_dvd_prod hq_irr.prime (hqg.trans hgd)
      have hBi₀_pos : 0 < B i₀ := by
        rcases Nat.eq_zero_or_pos (B i₀) with h0 | hp
        · rw [h0, pow_zero] at hqi₀_pow
          exact absurd (isUnit_of_dvd_one hqi₀_pow) hq_irr.not_isUnit
        · exact hp
      have hqi₀ : q ∣ p i₀ := hq_irr.prime.dvd_of_dvd_pow hqi₀_pow
      obtain ⟨u, hu_eq⟩ := hqi₀
      have hu_unit : IsUnit u :=
        ((hp_irr i₀ hi₀).isUnit_or_isUnit hu_eq).resolve_left hq_irr.not_isUnit
      have hpi₀_q : p i₀ ∣ q := hu_eq ▸ (associated_mul_unit_right q u hu_unit).symm.dvd
      obtain ⟨g', rfl⟩ := hpi₀_q.trans hqg
      have hpi₀_monic : (p i₀).Monic := hp_monic i₀ hi₀
      have hg'_monic : g'.Monic := by
        have hlc : (p i₀ * g').leadingCoeff = 1 := hgm
        rw [leadingCoeff_mul, hpi₀_monic.leadingCoeff, one_mul] at hlc
        exact hlc
      have hpi₀_deg_pos : 0 < (p i₀).natDegree := by
        by_contra h0
        have h1 := Polynomial.eq_one_of_monic_natDegree_zero hpi₀_monic (Nat.eq_zero_of_not_pos h0)
        exact (hp_irr i₀ hi₀).not_isUnit (h1 ▸ isUnit_one)
      have hg'_deg_lt : g'.natDegree < d := by
        rw [← hdeg, natDegree_mul hpi₀_monic.ne_zero hg'_monic.ne_zero]
        omega
      let B' : ι → ℕ := Function.update B i₀ (B i₀ - 1)
      have hprod_B' : p i₀ * ∏ i ∈ S, p i ^ B' i = ∏ i ∈ S, p i ^ B i := by
        rw [← Finset.mul_prod_erase S (fun i ↦ p i ^ B' i) hi₀,
          ← Finset.mul_prod_erase S (fun i ↦ p i ^ B i) hi₀, ← mul_assoc,
          show p i₀ * p i₀ ^ B' i₀ = p i₀ ^ B i₀ by
            dsimp [B']; rw [Function.update_self, ← pow_succ', Nat.sub_add_cancel hBi₀_pos]]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        dsimp [B']; rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      have hg'_dvd : g' ∣ ∏ i ∈ S, p i ^ B' i :=
        (mul_dvd_mul_iff_left hpi₀_monic.ne_zero).mp (hprod_B'.symm ▸ hgd)
      obtain ⟨a', ha'_le, rfl⟩ := ih g'.natDegree hg'_deg_lt B' rfl hg'_monic hg'_dvd
      let a : ι → ℕ := Function.update a' i₀ (a' i₀ + 1)
      refine ⟨a, fun i hi ↦ ?_, ?_⟩
      · by_cases hi_eq : i = i₀
        · subst hi_eq
          have hle₀ := ha'_le i hi
          dsimp [a, B'] at hle₀ ⊢
          rw [Function.update_self] at hle₀ ⊢
          omega
        · dsimp [a]; rw [Function.update_of_ne hi_eq]
          have hle_i := ha'_le i hi
          dsimp [B'] at hle_i; rwa [Function.update_of_ne hi_eq] at hle_i
      · rw [← Finset.mul_prod_erase S (fun i ↦ p i ^ a' i) hi₀,
          ← Finset.mul_prod_erase S (fun i ↦ p i ^ a i) hi₀, ← mul_assoc,
          show p i₀ * p i₀ ^ a' i₀ = p i₀ ^ a i₀ by
            dsimp [a]; rw [Function.update_self, pow_succ']]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        dsimp [a]; rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private lemma coprime_of_odd_of_eq_two_pow {n₀ q ν : ℕ} (hn₀ : Odd n₀) (hq_eq : q = 2 ^ ν) :
    Nat.Coprime n₀ q :=
  hq_eq ▸ (Nat.prime_two.coprime_iff_not_dvd.mpr hn₀.not_two_dvd_nat).symm.pow_right ν

private lemma charP_two_of_eq_two_pow {F : Type*} [Field F] [Fintype F] {q ν k : ℕ}
    (hν : 0 < ν) (hq_eq : q = 2 ^ ν) (hF : Fintype.card F = q ^ k) : CharP F 2 := by
  have hq : IsPrimePow q := hq_eq ▸ Nat.prime_two.isPrimePow.pow hν.ne'
  have heven_q : Even q := even_iff_two_dvd.mpr (hq_eq ▸ dvd_pow_self 2 hν.ne')
  have hp2 : ringChar F = 2 := (even_iff_ringChar_eq_two hq hF).mp heven_q
  exact hp2 ▸ ringChar.charP F

private lemma X_pow_mul_two_pow_sub_one {R : Type*} [CommRing R] [CharP R 2] (n₀ r : ℕ) :
    (X ^ (n₀ * 2 ^ r) - 1 : R[X]) = (X ^ n₀ - 1) ^ (2 ^ r) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP R[X] 2 := Polynomial.charP
  rw [sub_pow_char_pow (X ^ n₀ : R[X]) 1 r (p := 2), ← pow_mul, one_pow]

private lemma prod_cyclotomicClasses_eq_separate {M : Type*} [CommMonoid M]
    {q k T n₀ : ℕ} [NeZero n₀] {Ω : Finset (Finset (ZMod n₀))}
    (hΩ : IsSigmaOrbitTransversal q k T Ω) (w : Finset (ZMod n₀) → M) :
    ∏ R ∈ cyclotomicClasses (ZMod n₀) q k, w R =
      (∏ Q ∈ Ω.filter (fun Q ↦ (sigmaOrbit q k T Q).card = 1), w Q) *
        (∏ Q ∈ Ω.filter (fun Q ↦ 1 < (sigmaOrbit q k T Q).card),
          ∏ R ∈ sigmaOrbit q k T Q, w R) := by
  obtain ⟨_, hdisj, hbi⟩ := isSigmaOrbitTransversal_iff.mp hΩ
  rw [← hbi, Finset.prod_biUnion hdisj,
    ← Finset.prod_filter_mul_prod_filter_not Ω (fun Q ↦ (sigmaOrbit q k T Q).card = 1)]
  congr 1
  · refine Finset.prod_congr rfl fun Q hQ ↦ ?_
    rw [sigmaOrbit_eq_singleton_of_card_eq_one (Finset.mem_filter.mp hQ).2, Finset.prod_singleton]
  · refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext Q; simp only [Finset.mem_filter]
    refine and_congr_right fun _ ↦ ?_
    have := card_sigmaOrbit_pos q k T Q; omega

private lemma X_pow_mul_two_pow_sub_one_eq_prod_cyclotomicClasses {F E : Type*} [Field F]
    [Fintype F] [Field E] [Algebra F E] {q ν k r n₀ : ℕ} [NeZero n₀] (hν : 0 < ν)
    (hq_eq : q = 2 ^ ν) (hn₀ : Odd n₀) (hF : Fintype.card F = q ^ k) {ζ : E}
    (hζ : IsPrimitiveRoot ζ n₀) :
    (X ^ (n₀ * 2 ^ r) - 1 : F[X]) =
      ∏ R ∈ cyclotomicClasses (ZMod n₀) q k, cyclotomicFactor F ζ R ^ (2 ^ r) := by
  have : CharP F 2 := charP_two_of_eq_two_pow hν hq_eq hF
  have hcop : Nat.Coprime n₀ q := coprime_of_odd_of_eq_two_pow hn₀ hq_eq
  rw [X_pow_mul_two_pow_sub_one, ← prod_cyclotomicClasses_cyclotomicFactor hF hcop hζ,
    Finset.prod_pow]

private lemma forall_cyclotomicClasses_iff_separate {q k T n₀ : ℕ} [NeZero n₀]
    {Ω : Finset (Finset (ZMod n₀))} (hΩ : IsSigmaOrbitTransversal q k T Ω)
    (P : Finset (ZMod n₀) → Prop) :
    (∀ R ∈ cyclotomicClasses (ZMod n₀) q k, P R) ↔
      (∀ Q ∈ Ω.filter (fun Q ↦ (sigmaOrbit q k T Q).card = 1), P Q) ∧
        (∀ Q ∈ Ω.filter (fun Q ↦ 1 < (sigmaOrbit q k T Q).card),
          ∀ R ∈ sigmaOrbit q k T Q, P R) := by
  obtain ⟨hsub, _, hbi⟩ := isSigmaOrbitTransversal_iff.mp hΩ
  constructor
  · intro hall
    refine ⟨fun Q hQ ↦ hall Q (hsub (Finset.mem_filter.mp hQ).1),
      fun Q hQ R hR ↦ hall R
        (sigmaOrbit_subset_cyclotomicClasses (hsub (Finset.mem_filter.mp hQ).1) hR)⟩
  · rintro ⟨h₁, h₂⟩ R hR
    obtain ⟨Q, hQΩ, hRQ⟩ := Finset.mem_biUnion.mp (hbi ▸ hR)
    by_cases hc1 : (sigmaOrbit q k T Q).card = 1
    · rw [sigmaOrbit_eq_singleton_of_card_eq_one hc1, Finset.mem_singleton] at hRQ
      exact hRQ ▸ h₁ Q (Finset.mem_filter.mpr ⟨hQΩ, hc1⟩)
    · have hc2 : 1 < (sigmaOrbit q k T Q).card := by
        have := card_sigmaOrbit_pos q k T Q; omega
      exact h₂ Q (Finset.mem_filter.mpr ⟨hQΩ, hc2⟩) R hRQ

/-- Generator-polynomial characterization of `θ`-self-dual repeated-root cyclic codes of length
`n = n₀ * 2 ^ r` (`r ≥ 1`, `n₀` odd) over `F` (`|F| = q ^ k`, `q = 2 ^ ν`, `ν ≥ 1`). -/
theorem isGaloisSelfDual_cyclicCodeOfGenPoly_repeatedRoot_iff {F E : Type*} [Field F]
    [Fintype F] [Field E] [Algebra F E] {q ν k T r n₀ : ℕ} [NeZero n₀]
    (hν : 0 < ν) (hq_eq : q = 2 ^ ν) (hr : 0 < r) (hn₀ : Odd n₀)
    (hF : Fintype.card F = q ^ k) {ζ : E} (hζ : IsPrimitiveRoot ζ n₀)
    {Ω : Finset (Finset (ZMod n₀))} (hΩ : IsSigmaOrbitTransversal q k T Ω)
    {a : Finset (ZMod n₀) → ℕ}
    (ha : ∀ R ∈ cyclotomicClasses (ZMod n₀) q k, a R ≤ 2 ^ r) :
    let Ω₁ := Ω.filter (fun Q ↦ (sigmaOrbit q k T Q).card = 1)
    let Ω₂ := Ω.filter (fun Q ↦ 1 < (sigmaOrbit q k T Q).card)
    let g := (∏ Q ∈ Ω₁, cyclotomicFactor F ζ Q ^ a Q) *
      (∏ Q ∈ Ω₂, ∏ R ∈ sigmaOrbit q k T Q, cyclotomicFactor F ζ R ^ a R)
    (TauCeti.cyclicCodeOfGenPoly (n₀ * 2 ^ r) g).IsGaloisSelfDual
        (galoisAut (hq_eq ▸ Nat.prime_two.isPrimePow.pow hν.ne') hF T).symm ↔
      (∀ Q ∈ Ω₁, a Q = 2 ^ (r - 1)) ∧
        (∀ Q ∈ Ω₂, ∀ R ∈ sigmaOrbit q k T Q, a (negPowSmulClass q T R) = 2 ^ r - a R) := by
  dsimp only
  let hq : IsPrimePow q := hq_eq ▸ Nat.prime_two.isPrimePow.pow hν.ne'
  set θ := galoisAut hq hF T
  set S := cyclotomicClasses (ZMod n₀) q k
  set Ω₁ := Ω.filter (fun Q ↦ (sigmaOrbit q k T Q).card = 1)
  set Ω₂ := Ω.filter (fun Q ↦ 1 < (sigmaOrbit q k T Q).card)
  have hcop : Nat.Coprime n₀ q := coprime_of_odd_of_eq_two_pow hn₀ hq_eq
  have hcop_exp : Nat.Coprime q (AddMonoid.exponent (ZMod n₀)) :=
    (coprime_card_iff_coprime_exponent (G := ZMod n₀)).mp (by simpa [ZMod.card] using hcop.symm)
  have : NeZero (n₀ * 2 ^ r) := ⟨Nat.mul_ne_zero (NeZero.ne n₀) (by positivity)⟩
  let g : F[X] := ∏ R ∈ S, cyclotomicFactor F ζ R ^ a R
  let h : F[X] := ∏ R ∈ S, cyclotomicFactor F ζ R ^ (2 ^ r - a R)
  have hg_sep : g = (∏ Q ∈ Ω₁, cyclotomicFactor F ζ Q ^ a Q) *
      (∏ Q ∈ Ω₂, ∏ R ∈ sigmaOrbit q k T Q, cyclotomicFactor F ζ R ^ a R) :=
    prod_cyclotomicClasses_eq_separate hΩ (fun R ↦ cyclotomicFactor F ζ R ^ a R)
  have hgm : g.Monic :=
    monic_prod_of_monic _ _ fun R hR ↦ (monic_cyclotomicFactor hF hζ hR).pow (a R)
  have hgh : g * h = X ^ (n₀ * 2 ^ r) - 1 := by
    rw [X_pow_mul_two_pow_sub_one_eq_prod_cyclotomicClasses hν hq_eq hn₀ hF hζ]
    dsimp [g, h]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun R hR ↦ ?_
    rw [← pow_add, Nat.add_sub_of_le (ha R hR)]
  have hbij := bijOn_negPowSmulClass_cyclotomicClasses (G := ZMod n₀) k T hcop_exp
  have hg_reidx : g =
      ∏ R ∈ S, cyclotomicFactor F ζ (negPowSmulClass q T R) ^ a (negPowSmulClass q T R) := by
    symm
    exact Finset.prod_bij (fun R _ ↦ negPowSmulClass q T R) (fun R hR ↦ hbij.mapsTo hR)
      (fun R₁ hR₁ R₂ hR₂ heq ↦ hbij.injOn hR₁ hR₂ heq)
      (fun U hU ↦ let ⟨R, hR, hRU⟩ := hbij.surjOn hU; ⟨R, hR, hRU⟩)
      (fun _ _ ↦ rfl)
  have hh_rec : h.galoisReciprocal θ =
      ∏ R ∈ S, cyclotomicFactor F ζ (negPowSmulClass q T R) ^ (2 ^ r - a R) := by
    dsimp [h]
    rw [galoisReciprocal_prod θ S _ fun R hR ↦ ?_]
    · refine Finset.prod_congr rfl fun R hR ↦ ?_
      rw [galoisReciprocal_pow θ (coeff_zero_cyclotomicFactor_ne_zero hF hζ hR),
        galoisReciprocal_cyclotomicFactor hq hF T hζ hR]
    · rw [coeff_zero_eq_eval_zero, eval_pow]
      exact pow_ne_zero _ (by
        simpa [← coeff_zero_eq_eval_zero] using coeff_zero_cyclotomicFactor_ne_zero hF hζ hR)
  rw [← hg_sep, isGaloisSelfDual_galoisAut_symm_cyclicCodeOfGenPoly_iff hq hF T hgm hgh,
    hg_reidx, hh_rec]
  have hp_monic : ∀ R ∈ S, (cyclotomicFactor F ζ (negPowSmulClass q T R)).Monic :=
    fun R hR ↦ monic_cyclotomicFactor hF hζ (hbij.mapsTo hR)
  have hp_irr : ∀ R ∈ S, Irreducible (cyclotomicFactor F ζ (negPowSmulClass q T R)) :=
    fun R hR ↦ irreducible_cyclotomicFactor hF hζ (hbij.mapsTo hR)
  have hp_rel : ∀ R₁ ∈ S, ∀ R₂ ∈ S, R₁ ≠ R₂ →
      IsRelPrime (cyclotomicFactor F ζ (negPowSmulClass q T R₁))
        (cyclotomicFactor F ζ (negPowSmulClass q T R₂)) :=
    fun R₁ hR₁ R₂ hR₂ hne ↦ pairwise_isRelPrime_cyclotomicFactor hF hcop hζ
      (hbij.mapsTo hR₁) (hbij.mapsTo hR₂) (fun heq ↦ hne (hbij.injOn hR₁ hR₂ heq))
  have heq_iff :
      (∏ R ∈ S, cyclotomicFactor F ζ (negPowSmulClass q T R) ^ a (negPowSmulClass q T R) =
          ∏ R ∈ S, cyclotomicFactor F ζ (negPowSmulClass q T R) ^ (2 ^ r - a R)) ↔
        ∀ R ∈ S, a (negPowSmulClass q T R) = 2 ^ r - a R :=
    ⟨eq_on_of_prod_pow_eq hp_monic hp_irr hp_rel,
      fun hall ↦ Finset.prod_congr rfl fun R hR ↦ by rw [hall R hR]⟩
  rw [heq_iff, forall_cyclotomicClasses_iff_separate hΩ]
  refine and_congr ?_ Iff.rfl
  refine forall₂_congr fun Q hQ₁ ↦ ?_
  obtain ⟨hQΩ, hcard1⟩ := Finset.mem_filter.mp hQ₁
  have hQ_mem : Q ∈ S := (isSigmaOrbitTransversal_iff.mp hΩ).1 hQΩ
  have hfix : negPowSmulClass q T Q = Q :=
    ((card_sigmaOrbit_eq_one_iff T hcop hQ_mem).mp hcard1).symm
  have h2pow : 2 ^ r = 2 * 2 ^ (r - 1) := by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    simp [pow_succ']
  rw [hfix, h2pow]
  omega

/-- Preimage (`σ⁻¹`) formulation of the repeated-root `θ`-self-dual characterization:
`a_R = 2 ^ r - a_{σ⁻¹(R)}` for every `R` in an orbit represented by `Q ∈ Ω₂`. -/
theorem isGaloisSelfDual_cyclicCodeOfGenPoly_repeatedRoot_preimage_iff {F E : Type*} [Field F]
    [Fintype F] [Field E] [Algebra F E] {q ν k T r n₀ : ℕ} [NeZero n₀]
    (hν : 0 < ν) (hq_eq : q = 2 ^ ν) (hr : 0 < r) (hn₀ : Odd n₀)
    (hF : Fintype.card F = q ^ k) {ζ : E} (hζ : IsPrimitiveRoot ζ n₀)
    {Ω : Finset (Finset (ZMod n₀))} (hΩ : IsSigmaOrbitTransversal q k T Ω)
    {a : Finset (ZMod n₀) → ℕ}
    (ha : ∀ R ∈ cyclotomicClasses (ZMod n₀) q k, a R ≤ 2 ^ r) :
    let Ω₁ := Ω.filter (fun Q ↦ (sigmaOrbit q k T Q).card = 1)
    let Ω₂ := Ω.filter (fun Q ↦ 1 < (sigmaOrbit q k T Q).card)
    let g := (∏ Q ∈ Ω₁, cyclotomicFactor F ζ Q ^ a Q) *
      (∏ Q ∈ Ω₂, ∏ R ∈ sigmaOrbit q k T Q, cyclotomicFactor F ζ R ^ a R)
    (TauCeti.cyclicCodeOfGenPoly (n₀ * 2 ^ r) g).IsGaloisSelfDual
        (galoisAut (hq_eq ▸ Nat.prime_two.isPrimePow.pow hν.ne') hF T).symm ↔
      (∀ Q ∈ Ω₁, a Q = 2 ^ (r - 1)) ∧
        (∀ Q ∈ Ω₂, ∀ R ∈ sigmaOrbit q k T Q, ∀ S ∈ sigmaOrbit q k T Q,
          negPowSmulClass q T S = R → a R = 2 ^ r - a S) := by
  dsimp only
  have hmain := isGaloisSelfDual_cyclicCodeOfGenPoly_repeatedRoot_iff hν hq_eq hr hn₀ hF hζ hΩ ha
  dsimp only at hmain
  rw [hmain]
  have hcop : Nat.Coprime n₀ q := coprime_of_odd_of_eq_two_pow hn₀ hq_eq
  obtain ⟨hsub, _, _⟩ := isSigmaOrbitTransversal_iff.mp hΩ
  refine and_congr_right fun _ ↦ forall₂_congr fun Q hQ₂ ↦ ?_
  have hQ : Q ∈ cyclotomicClasses (ZMod n₀) q k := hsub (Finset.mem_filter.mp hQ₂).1
  constructor
  · rintro hstep R _ S hS rfl; exact hstep S hS
  · intro hpre S hS
    exact hpre (negPowSmulClass q T S) (negPowSmulClass_mem_sigmaOrbit hcop hQ hS) S hS rfl

/-! ### Orbit-parity analysis along `σ`-orbits -/

private lemma iterate_mod_card_sigmaOrbit {q k T n₀ : ℕ} [NeZero n₀] (hcop : Nat.Coprime n₀ q)
    {Q : Finset (ZMod n₀)} (hQ : Q ∈ cyclotomicClasses (ZMod n₀) q k) (i : ℕ) :
    (negPowSmulClass q T)^[i % (sigmaOrbit q k T Q).card] Q = (negPowSmulClass q T)^[i] Q := by
  have hper := iterate_card_sigmaOrbit_eq_self T hcop hQ
  have hmul : ∀ t : ℕ, (negPowSmulClass q T)^[(sigmaOrbit q k T Q).card * t] Q = Q := by
    intro t; induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hper]
  conv_rhs => rw [← Nat.mod_add_div i (sigmaOrbit q k T Q).card]
  rw [Function.iterate_add_apply, hmul]

/-- Cyclic-index reformulation of the orbit exponent relation along
`O(Q) = {Q_0, Q_1, ..., Q_{m - 1}}` (`Q_i = σ^[i] Q`). -/
theorem orbit_exponent_step_iff {q k T r n₀ : ℕ} [NeZero n₀] (hcop : Nat.Coprime n₀ q)
    {Q : Finset (ZMod n₀)} (hQ : Q ∈ cyclotomicClasses (ZMod n₀) q k)
    (a : Finset (ZMod n₀) → ℕ) :
    (∀ R ∈ sigmaOrbit q k T Q, a (negPowSmulClass q T R) = 2 ^ r - a R) ↔
      ∀ i < (sigmaOrbit q k T Q).card,
        a ((negPowSmulClass q T)^[(i + 1) % (sigmaOrbit q k T Q).card] Q) =
          2 ^ r - a ((negPowSmulClass q T)^[i] Q) := by
  constructor
  · intro h i hi
    rw [iterate_mod_card_sigmaOrbit hcop hQ (i + 1), Function.iterate_succ_apply']
    exact h _ ((mem_sigmaOrbit_iff hcop hQ).mpr ⟨i, rfl⟩)
  · intro h R hR
    rw [sigmaOrbit_eq_image_range_card T hcop hQ, Finset.mem_image] at hR
    obtain ⟨i, hi_mem, rfl⟩ := hR
    rw [← Function.iterate_succ_apply' (negPowSmulClass q T) i Q,
      ← iterate_mod_card_sigmaOrbit hcop hQ (i + 1)]
    exact h i (Finset.mem_range.mp hi_mem)

/-- Predecessor-index (`i - 1 mod m`) reformulation `a_{Q_i} = 2 ^ r - a_{Q_{i - 1}}` along
`O(Q)`. -/
theorem orbit_exponent_pred_iff {q k T r n₀ : ℕ} [NeZero n₀] (hcop : Nat.Coprime n₀ q)
    {Q : Finset (ZMod n₀)} (hQ : Q ∈ cyclotomicClasses (ZMod n₀) q k)
    (a : Finset (ZMod n₀) → ℕ) :
    (∀ R ∈ sigmaOrbit q k T Q, a (negPowSmulClass q T R) = 2 ^ r - a R) ↔
      ∀ i < (sigmaOrbit q k T Q).card,
        a ((negPowSmulClass q T)^[i] Q) =
          2 ^ r - a ((negPowSmulClass q T)^[(i + (sigmaOrbit q k T Q).card - 1) %
            (sigmaOrbit q k T Q).card] Q) := by
  rw [orbit_exponent_step_iff hcop hQ a]
  set m := (sigmaOrbit q k T Q).card
  have hm_pos : 0 < m := card_sigmaOrbit_pos q k T Q
  constructor
  · intro h i hi
    let j := (i + m - 1) % m
    have hj_lt : j < m := Nat.mod_lt _ hm_pos
    have hj_succ : (j + 1) % m = i := by
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · dsimp [j]
        rw [Nat.zero_add, Nat.mod_eq_of_lt (show m - 1 < m by omega),
          Nat.sub_add_cancel hm_pos, Nat.mod_self]
      · have hj_eq : j = i - 1 := by
          dsimp [j]
          rw [show i + m - 1 = (i - 1) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (show i - 1 < m by omega)]
        rw [hj_eq, Nat.sub_add_cancel hi_pos, Nat.mod_eq_of_lt hi]
    simpa [j, hj_succ] using h j hj_lt
  · intro h j hj
    let i := (j + 1) % m
    have hi_lt : i < m := Nat.mod_lt _ hm_pos
    have hi_pred : (i + m - 1) % m = j := by
      by_cases hj1 : j + 1 < m
      · dsimp [i]
        rw [Nat.mod_eq_of_lt hj1, show j + 1 + m - 1 = j + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      · have hjeq : j + 1 = m := by omega
        dsimp [i]
        rw [hjeq, Nat.mod_self, Nat.zero_add,
          Nat.mod_eq_of_lt (show m - 1 < m by omega)]
        omega
    simpa [i, hi_pred] using h i hi_lt

/-- Along any `σ`-orbit satisfying `a_{σ(R)} = 2 ^ r - a_R` with `a_Q ≤ 2 ^ r`, the exponents
alternate between `a_Q` (at even indices) and `2 ^ r - a_Q` (at odd indices). -/
theorem orbit_exponent_alternating {q k T r n₀ : ℕ} [NeZero n₀] (hcop : Nat.Coprime n₀ q)
    {Q : Finset (ZMod n₀)} (hQ : Q ∈ cyclotomicClasses (ZMod n₀) q k)
    {a : Finset (ZMod n₀) → ℕ} (haQ : a Q ≤ 2 ^ r)
    (hstep : ∀ R ∈ sigmaOrbit q k T Q, a (negPowSmulClass q T R) = 2 ^ r - a R) (i : ℕ) :
    a ((negPowSmulClass q T)^[i] Q) = if Even i then a Q else 2 ^ r - a Q := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hmem : (negPowSmulClass q T)^[i] Q ∈ sigmaOrbit q k T Q :=
      (mem_sigmaOrbit_iff hcop hQ).mpr ⟨i, rfl⟩
    rw [Function.iterate_succ_apply', hstep _ hmem, ih]
    split_ifs with hev hev1 hev1
    · exfalso; exact (Nat.even_add_one.mp hev1) hev
    · rfl
    · omega
    · exfalso; exact hev1 (Nat.even_add_one.mpr hev)

/-- When `m = |O(Q)|` is even, `a_{σ(R)} = 2 ^ r - a_R` on `O(Q)` holds if and only if the orbit
exponents alternate between `b` and `2 ^ r - b` for some `b ≤ 2 ^ r`. -/
theorem orbit_exponent_even_iff {q k T r n₀ : ℕ} [NeZero n₀] (hcop : Nat.Coprime n₀ q)
    {Q : Finset (ZMod n₀)} (hQ : Q ∈ cyclotomicClasses (ZMod n₀) q k)
    (hm : Even (sigmaOrbit q k T Q).card) {a : Finset (ZMod n₀) → ℕ} (haQ : a Q ≤ 2 ^ r) :
    (∀ R ∈ sigmaOrbit q k T Q, a (negPowSmulClass q T R) = 2 ^ r - a R) ↔
      ∃ b ≤ 2 ^ r, ∀ i < (sigmaOrbit q k T Q).card,
        a ((negPowSmulClass q T)^[i] Q) = if Even i then b else 2 ^ r - b := by
  constructor
  · intro hstep
    exact ⟨a Q, haQ, fun i _ ↦ orbit_exponent_alternating hcop hQ haQ hstep i⟩
  · rintro ⟨b, hb, halt⟩
    rw [orbit_exponent_step_iff hcop hQ a]
    set m := (sigmaOrbit q k T Q).card
    intro i hi
    have hmod_lt : (i + 1) % m < m := Nat.mod_lt _ (card_sigmaOrbit_pos q k T Q)
    rw [halt _ hmod_lt, halt i hi]
    by_cases hi1 : i + 1 < m
    · rw [Nat.mod_eq_of_lt hi1]
      split_ifs with hev1 hev hev
      · exfalso; exact (Nat.even_add_one.mp hev1) hev
      · omega
      · rfl
      · exfalso; exact hev1 (Nat.even_add_one.mpr hev)
    · have hieq : i + 1 = m := by omega
      have hnot_ev : ¬ Even i := by
        intro hev
        exact (Nat.not_even_iff_odd.mpr (hieq ▸ hev.add_one)) hm
      rw [hieq, Nat.mod_self, ite_eq_left_iff.mpr fun h ↦ absurd Even.zero h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot_ev]
      omega

/-- When `m = |O(Q)|` is odd and `0 < r`, going once around the orbit forces `a_R = 2 ^ (r - 1)`
for every `R ∈ O(Q)`. -/
theorem orbit_exponent_eq_half_of_odd {q k T r n₀ : ℕ} [NeZero n₀] (hr : 0 < r)
    (hcop : Nat.Coprime n₀ q) {Q : Finset (ZMod n₀)}
    (hQ : Q ∈ cyclotomicClasses (ZMod n₀) q k) (hm : Odd (sigmaOrbit q k T Q).card)
    {a : Finset (ZMod n₀) → ℕ} (haQ : a Q ≤ 2 ^ r)
    (hstep : ∀ R ∈ sigmaOrbit q k T Q, a (negPowSmulClass q T R) = 2 ^ r - a R) :
    (∀ R ∈ sigmaOrbit q k T Q, a R = 2 ^ (r - 1)) ∧
      (∀ i < (sigmaOrbit q k T Q).card,
        a ((negPowSmulClass q T)^[i] Q) = 2 ^ (r - 1)) := by
  have hm_not_even : ¬ Even (sigmaOrbit q k T Q).card := Nat.not_even_iff_odd.mpr hm
  have hloop := orbit_exponent_alternating hcop hQ haQ hstep (sigmaOrbit q k T Q).card
  rw [iterate_card_sigmaOrbit_eq_self T hcop hQ, ite_eq_right_iff.mpr fun h ↦ absurd h hm_not_even]
    at hloop
  have h2pow : 2 ^ r = 2 * 2 ^ (r - 1) := by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    simp [pow_succ']
  have haQ_half : a Q = 2 ^ (r - 1) := by omega
  have hsub_half : 2 ^ r - a Q = 2 ^ (r - 1) := by omega
  have hall_i : ∀ i : ℕ, a ((negPowSmulClass q T)^[i] Q) = 2 ^ (r - 1) := fun i ↦ by
    rw [orbit_exponent_alternating hcop hQ haQ hstep i, hsub_half, haQ_half, ite_self]
  refine ⟨fun R hR ↦ ?_, fun i _ ↦ hall_i i⟩
  obtain ⟨i, rfl⟩ := (mem_sigmaOrbit_iff hcop hQ).mp hR
  exact hall_i i

/-! ### Involutory `σ`-action: explicit generator polynomial and code enumeration -/

private lemma sigmaOrbit_eq_pair_of_involutive {q k T n₀ : ℕ} [NeZero n₀]
    {Ω : Finset (Finset (ZMod n₀))} (hΩ : IsSigmaOrbitTransversal q k T Ω)
    (hinv : ∀ Q ∈ cyclotomicClasses (ZMod n₀) q k,
      negPowSmulClass q T (negPowSmulClass q T Q) = Q)
    {Q : Finset (ZMod n₀)}
    (hQ₂ : Q ∈ Ω.filter (fun Q ↦ 1 < (sigmaOrbit q k T Q).card)) :
    (sigmaOrbit q k T Q).card = 2 ∧
      sigmaOrbit q k T Q = {Q, negPowSmulClass q T Q} ∧
      Q ≠ negPowSmulClass q T Q := by
  obtain ⟨hQΩ, hlt1⟩ := Finset.mem_filter.mp hQ₂
  have hQ : Q ∈ cyclotomicClasses (ZMod n₀) q k := (isSigmaOrbitTransversal_iff.mp hΩ).1 hQΩ
  have hiter : ∀ m : ℕ, (negPowSmulClass q T)^[m] Q = Q ∨
      (negPowSmulClass q T)^[m] Q = negPowSmulClass q T Q := by
    intro m; induction m with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h
      · rw [h]; exact Or.inr rfl
      · rw [h, hinv Q hQ]; exact Or.inl rfl
  have hsub_pair : sigmaOrbit q k T Q ⊆ {Q, negPowSmulClass q T Q} := by
    intro R hR
    rw [sigmaOrbit_def, Finset.mem_image] at hR
    obtain ⟨m, _, rfl⟩ := hR
    rcases hiter m with h | h <;> simp [h]
  have hle_two : ({Q, negPowSmulClass q T Q} : Finset (Finset (ZMod n₀))).card ≤ 2 :=
    le_trans (Finset.card_insert_le _ _) (by simp)
  have hle_orb : (sigmaOrbit q k T Q).card ≤ 2 := le_trans (Finset.card_le_card hsub_pair) hle_two
  have hcard : (sigmaOrbit q k T Q).card = 2 := by omega
  have hcard_pair : ({Q, negPowSmulClass q T Q} : Finset (Finset (ZMod n₀))).card = 2 := by
    have := Finset.card_le_card hsub_pair; omega
  have heq_pair : sigmaOrbit q k T Q = {Q, negPowSmulClass q T Q} :=
    Finset.eq_of_subset_of_card_le hsub_pair (by omega)
  have hne : Q ≠ negPowSmulClass q T Q := by
    intro heq; rw [← heq] at hcard_pair; simp at hcard_pair
  exact ⟨hcard, heq_pair, hne⟩

/-- When `Q ↦ -q ^ T Q` is an involution on `cyclotomicClasses (ZMod n₀) q k`, every nontrivial
`σ`-orbit represented in `Ω₂` has cardinality `2`. -/
theorem card_sigmaOrbit_eq_two_of_involutive {q k T n₀ : ℕ} [NeZero n₀]
    {Ω : Finset (Finset (ZMod n₀))} (hΩ : IsSigmaOrbitTransversal q k T Ω)
    (hinv : ∀ Q ∈ cyclotomicClasses (ZMod n₀) q k,
      negPowSmulClass q T (negPowSmulClass q T Q) = Q)
    {Q : Finset (ZMod n₀)}
    (hQ₂ : Q ∈ Ω.filter (fun Q ↦ 1 < (sigmaOrbit q k T Q).card)) :
    (sigmaOrbit q k T Q).card = 2 :=
  (sigmaOrbit_eq_pair_of_involutive hΩ hinv hQ₂).1

private noncomputable def involutiveExp (q T r : ℕ) {n₀ : ℕ}
    (Ω₂ : Finset (Finset (ZMod n₀))) (b : Finset (ZMod n₀) → ℕ)
    (R : Finset (ZMod n₀)) : ℕ := by
  classical
  exact if R ∈ Ω₂ then b R
    else if negPowSmulClass q T R ∈ Ω₂ then 2 ^ r - b (negPowSmulClass q T R)
    else 2 ^ (r - 1)

private lemma involutiveExp_spec {q k T r n₀ : ℕ} [NeZero n₀] (hr : 0 < r)
    (hcop : Nat.Coprime n₀ q) {Ω : Finset (Finset (ZMod n₀))}
    (hΩ : IsSigmaOrbitTransversal q k T Ω)
    (hinv : ∀ Q ∈ cyclotomicClasses (ZMod n₀) q k,
      negPowSmulClass q T (negPowSmulClass q T Q) = Q)
    {b : Finset (ZMod n₀) → ℕ}
    (hb : ∀ Q ∈ Ω.filter (fun Q ↦ 1 < (sigmaOrbit q k T Q).card), b Q ≤ 2 ^ r) :
    let Ω₁ := Ω.filter (fun Q ↦ (sigmaOrbit q k T Q).card = 1)
    let Ω₂ := Ω.filter (fun Q ↦ 1 < (sigmaOrbit q k T Q).card)
    let a := involutiveExp q T r Ω₂ b
    (∀ R ∈ cyclotomicClasses (ZMod n₀) q k, a R ≤ 2 ^ r) ∧
      (∀ Q ∈ Ω₁, a Q = 2 ^ (r - 1)) ∧
      (∀ Q ∈ Ω₂, a Q = b Q ∧ a (negPowSmulClass q T Q) = 2 ^ r - b Q) ∧
      (∀ Q ∈ Ω₂, ∀ R ∈ sigmaOrbit q k T Q, a (negPowSmulClass q T R) = 2 ^ r - a R) := by
  classical
  dsimp only
  set Ω₁ := Ω.filter (fun Q ↦ (sigmaOrbit q k T Q).card = 1)
  set Ω₂ := Ω.filter (fun Q ↦ 1 < (sigmaOrbit q k T Q).card)
  obtain ⟨hsub, hdisj, _⟩ := isSigmaOrbitTransversal_iff.mp hΩ
  have ha_le : ∀ R ∈ cyclotomicClasses (ZMod n₀) q k, involutiveExp q T r Ω₂ b R ≤ 2 ^ r := by
    intro R _
    dsimp [involutiveExp]
    split_ifs with h1 h2
    · exact hb R h1
    · exact Nat.sub_le _ _
    · exact Nat.pow_le_pow_right (by decide) (by omega)
  have ha_Ω₁ : ∀ Q ∈ Ω₁, involutiveExp q T r Ω₂ b Q = 2 ^ (r - 1) := by
    intro Q hQ₁
    obtain ⟨hQΩ, hc1⟩ := Finset.mem_filter.mp hQ₁
    have hQ_mem : Q ∈ cyclotomicClasses (ZMod n₀) q k := hsub hQΩ
    have hfix : negPowSmulClass q T Q = Q :=
      ((card_sigmaOrbit_eq_one_iff T hcop hQ_mem).mp hc1).symm
    have hnot₂ : Q ∉ Ω₂ := fun h2 ↦ by have := (Finset.mem_filter.mp h2).2; omega
    dsimp [involutiveExp]
    rw [hfix, ite_eq_right_iff.mpr fun h ↦ absurd h hnot₂,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot₂]
  have ha_Ω₂ : ∀ Q ∈ Ω₂, involutiveExp q T r Ω₂ b Q = b Q ∧
      involutiveExp q T r Ω₂ b (negPowSmulClass q T Q) = 2 ^ r - b Q := by
    intro Q hQ₂
    obtain ⟨_, hpair, hne⟩ := sigmaOrbit_eq_pair_of_involutive hΩ hinv hQ₂
    have hQΩ : Q ∈ Ω := (Finset.mem_filter.mp hQ₂).1
    have hQ_mem : Q ∈ cyclotomicClasses (ZMod n₀) q k := hsub hQΩ
    have hσ_not : negPowSmulClass q T Q ∉ Ω₂ := by
      intro hσ₂
      have hσΩ : negPowSmulClass q T Q ∈ Ω := (Finset.mem_filter.mp hσ₂).1
      have hd := hdisj hQΩ hσΩ hne
      exact Finset.disjoint_left.mp hd
        (by rw [hpair]; simp) (self_mem_sigmaOrbit q k T _)
    refine ⟨?_, ?_⟩
    · dsimp [involutiveExp]; exact ite_eq_left_iff.mpr fun h ↦ absurd hQ₂ h
    · dsimp [involutiveExp]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hσ_not, hinv Q hQ_mem,
        ite_eq_left_iff.mpr fun h ↦ absurd hQ₂ h]
  refine ⟨ha_le, ha_Ω₁, ha_Ω₂, fun Q hQ₂ R hR ↦ ?_⟩
  obtain ⟨_, hpair, _⟩ := sigmaOrbit_eq_pair_of_involutive hΩ hinv hQ₂
  have hQ_mem : Q ∈ cyclotomicClasses (ZMod n₀) q k := hsub (Finset.mem_filter.mp hQ₂).1
  obtain ⟨haQ, haσQ⟩ := ha_Ω₂ Q hQ₂
  have hbQ := hb Q hQ₂
  rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hR
  rcases hR with rfl | rfl
  · rw [haσQ, haQ]
  · rw [hinv Q hQ_mem, haQ, haσQ]; omega

private lemma involutive_prod_eq {F E : Type*} [Field F] [Field E] [Algebra F E]
    {q k T r n₀ : ℕ} [NeZero n₀] {ζ : E} {Ω : Finset (Finset (ZMod n₀))}
    (hΩ : IsSigmaOrbitTransversal q k T Ω)
    (hinv : ∀ Q ∈ cyclotomicClasses (ZMod n₀) q k,
      negPowSmulClass q T (negPowSmulClass q T Q) = Q)
    {b : Finset (ZMod n₀) → ℕ} (hr : 0 < r) (hcop : Nat.Coprime n₀ q)
    (hb : ∀ Q ∈ Ω.filter (fun Q ↦ 1 < (sigmaOrbit q k T Q).card), b Q ≤ 2 ^ r) :
    let Ω₁ := Ω.filter (fun Q ↦ (sigmaOrbit q k T Q).card = 1)
    let Ω₂ := Ω.filter (fun Q ↦ 1 < (sigmaOrbit q k T Q).card)
    let a := involutiveExp q T r Ω₂ b
    (∏ Q ∈ Ω₁, cyclotomicFactor F ζ Q ^ (2 ^ (r - 1))) *
        (∏ Q ∈ Ω₂, cyclotomicFactor F ζ Q ^ b Q *
          cyclotomicFactor F ζ (negPowSmulClass q T Q) ^ (2 ^ r - b Q)) =
      ∏ R ∈ cyclotomicClasses (ZMod n₀) q k, cyclotomicFactor F ζ R ^ a R := by
  dsimp only
  set Ω₁ := Ω.filter (fun Q ↦ (sigmaOrbit q k T Q).card = 1)
  set Ω₂ := Ω.filter (fun Q ↦ 1 < (sigmaOrbit q k T Q).card)
  obtain ⟨_, ha₁, ha₂, _⟩ := involutiveExp_spec hr hcop hΩ hinv hb
  rw [prod_cyclotomicClasses_eq_separate hΩ
    (fun R ↦ cyclotomicFactor F ζ R ^ involutiveExp q T r Ω₂ b R)]
  congr 1
  · exact Finset.prod_congr rfl fun Q hQ₁ ↦ by rw [ha₁ Q hQ₁]
  · refine Finset.prod_congr rfl fun Q hQ₂ ↦ ?_
    obtain ⟨_, hpair, hne⟩ := sigmaOrbit_eq_pair_of_involutive hΩ hinv hQ₂
    obtain ⟨haQ, haσQ⟩ := ha₂ Q hQ₂
    rw [hpair, Finset.prod_pair hne, haQ, haσQ]

/-- Explicit generator-polynomial characterization of `θ`-self-dual repeated-root cyclic codes of
length `n = n₀ * 2 ^ r` when `Q ↦ -q ^ T Q` is an involution on
`cyclotomicClasses (ZMod n₀) q k`. -/
theorem isGaloisSelfDual_cyclicCodeOfGenPoly_of_involutive_iff {F E : Type*} [Field F]
    [Fintype F] [Field E] [Algebra F E] {q ν k T r n₀ : ℕ} [NeZero n₀]
    (hν : 0 < ν) (hq_eq : q = 2 ^ ν) (hr : 0 < r) (hn₀ : Odd n₀)
    (hF : Fintype.card F = q ^ k) {ζ : E} (hζ : IsPrimitiveRoot ζ n₀)
    {Ω : Finset (Finset (ZMod n₀))} (hΩ : IsSigmaOrbitTransversal q k T Ω)
    (hinv : ∀ Q ∈ cyclotomicClasses (ZMod n₀) q k,
      negPowSmulClass q T (negPowSmulClass q T Q) = Q)
    {g : F[X]} (hgm : g.Monic) (hgd : g ∣ X ^ (n₀ * 2 ^ r) - 1) :
    let Ω₁ := Ω.filter (fun Q ↦ (sigmaOrbit q k T Q).card = 1)
    let Ω₂ := Ω.filter (fun Q ↦ 1 < (sigmaOrbit q k T Q).card)
    (TauCeti.cyclicCodeOfGenPoly (n₀ * 2 ^ r) g).IsGaloisSelfDual
        (galoisAut (hq_eq ▸ Nat.prime_two.isPrimePow.pow hν.ne') hF T).symm ↔
      ∃ b : Finset (ZMod n₀) → ℕ, (∀ Q ∈ Ω₂, b Q ≤ 2 ^ r) ∧
        g = (∏ Q ∈ Ω₁, cyclotomicFactor F ζ Q ^ (2 ^ (r - 1))) *
          (∏ Q ∈ Ω₂, cyclotomicFactor F ζ Q ^ b Q *
            cyclotomicFactor F ζ (negPowSmulClass q T Q) ^ (2 ^ r - b Q)) := by
  dsimp only
  set S := cyclotomicClasses (ZMod n₀) q k
  set Ω₁ := Ω.filter (fun Q ↦ (sigmaOrbit q k T Q).card = 1)
  set Ω₂ := Ω.filter (fun Q ↦ 1 < (sigmaOrbit q k T Q).card)
  have hcop : Nat.Coprime n₀ q := coprime_of_odd_of_eq_two_pow hn₀ hq_eq
  constructor
  · intro hsd
    rw [X_pow_mul_two_pow_sub_one_eq_prod_cyclotomicClasses hν hq_eq hn₀ hF hζ] at hgd
    obtain ⟨a, ha_le, hg_eq⟩ := exists_exp_of_monic_dvd_prod_pow
      (fun R hR ↦ monic_cyclotomicFactor hF hζ hR)
      (fun R hR ↦ irreducible_cyclotomicFactor hF hζ hR)
      (fun _ ↦ 2 ^ r) hgm hgd
    have hg_sep : g = (∏ Q ∈ Ω₁, cyclotomicFactor F ζ Q ^ a Q) *
        (∏ Q ∈ Ω₂, ∏ R ∈ sigmaOrbit q k T Q, cyclotomicFactor F ζ R ^ a R) :=
      hg_eq.trans (prod_cyclotomicClasses_eq_separate hΩ (fun R ↦ cyclotomicFactor F ζ R ^ a R))
    have hmain :=
      isGaloisSelfDual_cyclicCodeOfGenPoly_repeatedRoot_iff hν hq_eq hr hn₀ hF hζ hΩ ha_le
    dsimp only at hmain
    rw [← hg_sep] at hmain
    obtain ⟨h₁, h₂⟩ := hmain.mp hsd
    refine ⟨a, fun Q hQ₂ ↦ ha_le Q ((isSigmaOrbitTransversal_iff.mp hΩ).1
      (Finset.mem_filter.mp hQ₂).1), ?_⟩
    rw [hg_sep]
    congr 1
    · exact Finset.prod_congr rfl fun Q hQ₁ ↦ by rw [h₁ Q hQ₁]
    · refine Finset.prod_congr rfl fun Q hQ₂ ↦ ?_
      obtain ⟨_, hpair, hne⟩ := sigmaOrbit_eq_pair_of_involutive hΩ hinv hQ₂
      rw [hpair, Finset.prod_pair hne, h₂ Q hQ₂ Q (self_mem_sigmaOrbit q k T Q)]
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨ha_le, ha₁, _, ha_step⟩ := involutiveExp_spec hr hcop hΩ hinv hb
    have hprod := involutive_prod_eq (F := F) (ζ := ζ) hΩ hinv hr hcop hb
    dsimp only at hprod
    rw [hprod, prod_cyclotomicClasses_eq_separate hΩ]
    have hmain :=
      isGaloisSelfDual_cyclicCodeOfGenPoly_repeatedRoot_iff hν hq_eq hr hn₀ hF hζ hΩ ha_le
    dsimp only at hmain
    exact hmain.mpr ⟨ha₁, ha_step⟩

/-- When `Q ↦ -q ^ T Q` is an involution on `cyclotomicClasses (ZMod n₀) q k`, the number of
`θ`-self-dual cyclic codes of length `n = n₀ * 2 ^ r` (`r ≥ 1`, `n₀` odd) over `F` (`|F| = q ^ k`,
`q = 2 ^ ν`, `ν ≥ 1`) equals `(2 ^ r + 1) ^ |Ω₂|`. -/
theorem card_isGaloisSelfDual_cyclicCodes_of_involutive {F : Type*} [Field F] [Fintype F]
    {q ν k T r n₀ : ℕ} [NeZero n₀] (hν : 0 < ν) (hq_eq : q = 2 ^ ν) (hr : 0 < r)
    (hn₀ : Odd n₀) (hF : Fintype.card F = q ^ k) {Ω : Finset (Finset (ZMod n₀))}
    (hΩ : IsSigmaOrbitTransversal q k T Ω)
    (hinv : ∀ Q ∈ cyclotomicClasses (ZMod n₀) q k,
      negPowSmulClass q T (negPowSmulClass q T Q) = Q) :
    Nat.card { C : TauCeti.LinearCode F (Fin (n₀ * 2 ^ r)) //
        TauCeti.IsCyclicCode C ∧
          C.IsGaloisSelfDual
            (galoisAut (hq_eq ▸ Nat.prime_two.isPrimePow.pow hν.ne') hF T).symm } =
      (2 ^ r + 1) ^ (Ω.filter (fun Q ↦ 1 < (sigmaOrbit q k T Q).card)).card := by
  classical
  let hq : IsPrimePow q := hq_eq ▸ Nat.prime_two.isPrimePow.pow hν.ne'
  have hcop : Nat.Coprime n₀ q := coprime_of_odd_of_eq_two_pow hn₀ hq_eq
  let ζ := splittingPrimitiveRoot hq hF hcop
  have hζ := isPrimitiveRoot_splittingPrimitiveRoot hq hF hcop
  set S := cyclotomicClasses (ZMod n₀) q k
  set Ω₁ := Ω.filter (fun Q ↦ (sigmaOrbit q k T Q).card = 1)
  set Ω₂ := Ω.filter (fun Q ↦ 1 < (sigmaOrbit q k T Q).card)
  have : NeZero (n₀ * 2 ^ r) := ⟨Nat.mul_ne_zero (NeZero.ne n₀) (by positivity)⟩
  let toExp : (∀ Q : Ω₂, Fin (2 ^ r + 1)) → Finset (ZMod n₀) → ℕ :=
    fun β Q ↦ if hQ : Q ∈ Ω₂ then (β ⟨Q, hQ⟩).1 else 0
  have htoExp_apply : ∀ (β : ∀ Q : Ω₂, Fin (2 ^ r + 1)) (Q : Finset (ZMod n₀)) (hQ : Q ∈ Ω₂),
      toExp β Q = (β ⟨Q, hQ⟩).1 := by
    intro β Q hQ; dsimp [toExp]; split_ifs; rfl
  have htoExp_le : ∀ (β : ∀ Q : Ω₂, Fin (2 ^ r + 1)) (Q : Finset (ZMod n₀)),
      Q ∈ Ω₂ → toExp β Q ≤ 2 ^ r := by
    intro β Q hQ; rw [htoExp_apply β Q hQ]; exact Nat.lt_succ_iff.mp (β ⟨Q, hQ⟩).2
  let genOf : (∀ Q : Ω₂, Fin (2 ^ r + 1)) → F[X] := fun β ↦
    (∏ Q ∈ Ω₁, cyclotomicFactor F ζ Q ^ (2 ^ (r - 1))) *
      (∏ Q ∈ Ω₂, cyclotomicFactor F ζ Q ^ toExp β Q *
        cyclotomicFactor F ζ (negPowSmulClass q T Q) ^ (2 ^ r - toExp β Q))
  have hgen_prod : ∀ β, genOf β =
      ∏ R ∈ S, cyclotomicFactor F ζ R ^ involutiveExp q T r Ω₂ (toExp β) R :=
    fun β ↦ involutive_prod_eq (F := F) (ζ := ζ) hΩ hinv hr hcop (htoExp_le β)
  have hgen_monic : ∀ β, (genOf β).Monic := fun β ↦ by
    rw [hgen_prod β]
    exact monic_prod_of_monic _ _ fun R hR ↦ (monic_cyclotomicFactor hF hζ hR).pow _
  have hgen_dvd : ∀ β, genOf β ∣ X ^ (n₀ * 2 ^ r) - 1 := fun β ↦ by
    obtain ⟨ha_le, _, _, _⟩ := involutiveExp_spec hr hcop hΩ hinv (htoExp_le β)
    rw [hgen_prod β, X_pow_mul_two_pow_sub_one_eq_prod_cyclotomicClasses hν hq_eq hn₀ hF hζ]
    refine ⟨∏ R ∈ S, cyclotomicFactor F ζ R ^ (2 ^ r - involutiveExp q T r Ω₂ (toExp β) R), ?_⟩
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun R hR ↦ by rw [← pow_add, Nat.add_sub_of_le (ha_le R hR)]
  have hgen_sd : ∀ β, (TauCeti.cyclicCodeOfGenPoly (n₀ * 2 ^ r) (genOf β)).IsGaloisSelfDual
      (galoisAut hq hF T).symm := fun β ↦ by
    have hiff := isGaloisSelfDual_cyclicCodeOfGenPoly_of_involutive_iff hν hq_eq hr hn₀ hF hζ
      hΩ hinv (hgen_monic β) (hgen_dvd β)
    dsimp only at hiff
    exact hiff.mpr ⟨toExp β, htoExp_le β, rfl⟩
  let Φ : (∀ Q : Ω₂, Fin (2 ^ r + 1)) →
      { C : TauCeti.LinearCode F (Fin (n₀ * 2 ^ r)) //
          TauCeti.IsCyclicCode C ∧ C.IsGaloisSelfDual (galoisAut hq hF T).symm } :=
    fun β ↦ ⟨TauCeti.cyclicCodeOfGenPoly (n₀ * 2 ^ r) (genOf β),
      TauCeti.isCyclicCode_cyclicCodeOfGenPoly (hgen_dvd β), hgen_sd β⟩
  have hinj : Function.Injective Φ := by
    intro β₁ β₂ heq
    have hge : genOf β₁ = genOf β₂ :=
      (InformationTheory.cyclicCodeOfGenPoly_eq_iff_eq_of_monic_dvd
        (hgen_monic β₁) (hgen_dvd β₁) (hgen_monic β₂) (hgen_dvd β₂)).mp (congrArg Subtype.val heq)
    rw [hgen_prod β₁, hgen_prod β₂] at hge
    have hall := eq_on_of_prod_pow_eq
      (fun R hR ↦ monic_cyclotomicFactor hF hζ hR)
      (fun R hR ↦ irreducible_cyclotomicFactor hF hζ hR)
      (fun R₁ hR₁ R₂ hR₂ hne ↦ pairwise_isRelPrime_cyclotomicFactor hF hcop hζ hR₁ hR₂ hne) hge
    funext ⟨Q, hQ₂⟩
    apply Fin.ext
    have hQ_mem : Q ∈ S := (isSigmaOrbitTransversal_iff.mp hΩ).1 (Finset.mem_filter.mp hQ₂).1
    have h₁ := (involutiveExp_spec hr hcop hΩ hinv (htoExp_le β₁)).2.2.1 Q hQ₂
    have h₂ := (involutiveExp_spec hr hcop hΩ hinv (htoExp_le β₂)).2.2.1 Q hQ₂
    have heqQ := hall Q hQ_mem
    rwa [h₁.1, h₂.1, htoExp_apply β₁ Q hQ₂, htoExp_apply β₂ Q hQ₂] at heqQ
  have hsurj : Function.Surjective Φ := by
    rintro ⟨C, hC_cyc, hC_sd⟩
    obtain ⟨g, ⟨hgm, hgd, rfl⟩, -⟩ :=
      InformationTheory.existsUnique_monic_dvd_cyclicCodeOfGenPoly hC_cyc
    have hiff :=
      isGaloisSelfDual_cyclicCodeOfGenPoly_of_involutive_iff hν hq_eq hr hn₀ hF hζ hΩ hinv hgm hgd
    dsimp only at hiff
    obtain ⟨b, hb, rfl⟩ := hiff.mp hC_sd
    let β : ∀ Q : Ω₂, Fin (2 ^ r + 1) := fun Q ↦ ⟨b Q.1, Nat.lt_succ_of_le (hb Q.1 Q.2)⟩
    refine ⟨β, Subtype.ext ?_⟩
    change TauCeti.cyclicCodeOfGenPoly (n₀ * 2 ^ r) (genOf β) =
      TauCeti.cyclicCodeOfGenPoly (n₀ * 2 ^ r) _
    congr 1; dsimp [genOf]
    congr 1
    refine Finset.prod_congr rfl fun Q hQ₂ ↦ ?_
    have hQ₂' : Q ∈ Ω₂ := hQ₂
    rw [htoExp_apply β Q hQ₂']
  rw [← Nat.card_congr (Equiv.ofBijective Φ ⟨hinj, hsurj⟩), Nat.card_eq_fintype_card,
    Fintype.card_pi]
  simp

/-! ### Worked examples at length `34` over `GaloisField 2 4` (`T = 1` and `T = 2`) -/

private lemma z17Class_injOn_subset {s : Finset ℕ} (hs : s ⊆ Finset.range 9) :
    Set.InjOn z17Class (s : Set ℕ) :=
  z17Class_injOn.mono (Finset.coe_subset.mpr hs)

private lemma z17Class_eq_iff {i j : ℕ} (hi : i < 9) (hj : j < 9) :
    z17Class i = z17Class j ↔ i = j :=
  ⟨fun h ↦ z17Class_injOn (Finset.mem_range.mpr hi) (Finset.mem_range.mpr hj) h,
    fun h ↦ h ▸ rfl⟩

/-- For `T = 1` over `GaloisField 2 4`, `θ(a) = a ^ 2` and the nontrivial `σ_1`-orbits on
`cyclotomicClasses (ZMod 17) 2 4` have size `4`, so `σ_1` is not an involution. -/
theorem z17_sigmaOrbits_T1_not_involutive :
    (∀ a : GaloisField 2 4,
        galoisAut Nat.prime_two.isPrimePow card_galoisField_two_four 1 a = a ^ 2) ∧
      (sigmaOrbit 2 4 1 (z17Class 1)).card = 4 ∧
      (sigmaOrbit 2 4 1 (z17Class 3)).card = 4 ∧
      ¬ (∀ Q ∈ cyclotomicClasses (ZMod 17) 2 4,
          negPowSmulClass 2 1 (negPowSmulClass 2 1 Q) = Q) := by
  have h1 : sigmaOrbit 2 4 1 (z17Class 1) = ({1, 2, 4, 8} : Finset ℕ).image z17Class := by
    simpa using z17_sigmaOrbits_T1.2.2.2.2.2.2.2.2.2.2.1
  have h3 : sigmaOrbit 2 4 1 (z17Class 3) = ({3, 5, 6, 7} : Finset ℕ).image z17Class := by
    simpa using z17_sigmaOrbits_T1.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨fun a ↦ by simp, ?_, ?_, ?_⟩
  · rw [h1, Finset.card_image_of_injOn (z17Class_injOn_subset (by decide))]; decide
  · rw [h3, Finset.card_image_of_injOn (z17Class_injOn_subset (by decide))]; decide
  · intro hinv
    have heq := hinv (z17Class 1) (z17Class_mem_cyclotomicClasses 1)
    rw [z17_sigmaOrbits_T1.2.1, z17_sigmaOrbits_T1.2.2.1] at heq
    have h41 : (4 : ℕ) = 1 :=
      z17Class_injOn (by decide : 4 ∈ (Finset.range 9 : Set ℕ))
        (by decide : 1 ∈ (Finset.range 9 : Set ℕ)) heq
    omega

/-- At `T = 1` over `GaloisField 2 4` and length `34 = 17 * 2`, `X ^ 34 - 1 = (X ^ 17 - 1) ^ 2 =
(X - 1) ^ 2 * A(x) ^ 2 * B(x) ^ 2`, and the alternating-exponent choice
`(a_1, a_2, a_4, a_8) = (0, 2, 0, 2)`, `(a_3, a_6, a_5, a_7) = (1, 1, 1, 1)` yields a
`θ_1`-self-dual cyclic code generated by `(X - 1) * f_2 ^ 2 * f_8 ^ 2 * f_3 * f_5 * f_6 * f_7`. -/
theorem z17_length34_selfDual_T1 {E : Type*} [Field E] [Algebra (GaloisField 2 4) E]
    {ζ : E} (hζ : IsPrimitiveRoot ζ 17) :
    let f := fun i ↦ cyclotomicFactor (GaloisField 2 4) ζ (z17Class i)
    let A := f 1 * f 2 * f 4 * f 8
    let B := f 3 * f 5 * f 6 * f 7
    let g := (X - 1) * f 2 ^ 2 * f 8 ^ 2 * f 3 * f 5 * f 6 * f 7
    (X ^ 34 - 1 : (GaloisField 2 4)[X]) = (X ^ 17 - 1) ^ 2 ∧
      (X ^ 34 - 1 : (GaloisField 2 4)[X]) = (X - 1) ^ 2 * A ^ 2 * B ^ 2 ∧
      g.Monic ∧ g ∣ X ^ 34 - 1 ∧
      TauCeti.IsCyclicCode (TauCeti.cyclicCodeOfGenPoly 34 g) ∧
      (TauCeti.cyclicCodeOfGenPoly 34 g).IsGaloisSelfDual
        (galoisAut Nat.prime_two.isPrimePow card_galoisField_two_four 1).symm := by
  have hinj14 : Set.InjOn z17Class (({1, 2, 4, 8} : Finset ℕ) : Set ℕ) :=
    z17Class_injOn_subset (by decide)
  have hinj37 : Set.InjOn z17Class (({3, 5, 6, 7} : Finset ℕ) : Set ℕ) :=
    z17Class_injOn_subset (by decide)
  classical
  dsimp only
  set f := fun i ↦ cyclotomicFactor (GaloisField 2 4) ζ (z17Class i)
  have hchar : CharP (GaloisField 2 4) 2 :=
    charP_two_of_eq_two_pow (ν := 1) (by decide) rfl card_galoisField_two_four
  have hsq : (X ^ 34 - 1 : (GaloisField 2 4)[X]) = (X ^ 17 - 1) ^ 2 := by
    simpa using X_pow_mul_two_pow_sub_one (R := GaloisField 2 4) 17 1
  have hAB : (X ^ 34 - 1 : (GaloisField 2 4)[X]) =
      (X - 1) ^ 2 * (f 1 * f 2 * f 4 * f 8) ^ 2 * (f 3 * f 5 * f 6 * f 7) ^ 2 := by
    rw [hsq, (z17_case_T1 hζ).1]; ring
  let a : Finset (ZMod 17) → ℕ := fun R ↦
    if R = z17Class 1 ∨ R = z17Class 4 then 0
    else if R = z17Class 2 ∨ R = z17Class 8 then 2
    else 1
  have ha_le : ∀ R ∈ cyclotomicClasses (ZMod 17) 2 4, a R ≤ 2 ^ 1 := by
    intro R _; dsimp [a]; split_ifs <;> decide
  have ha_vals : a (z17Class 0) = 1 ∧ a (z17Class 1) = 0 ∧ a (z17Class 2) = 2 ∧
      a (z17Class 3) = 1 ∧ a (z17Class 4) = 0 ∧ a (z17Class 5) = 1 ∧
      a (z17Class 6) = 1 ∧ a (z17Class 7) = 1 ∧ a (z17Class 8) = 2 := by
    dsimp [a]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      split_ifs <;> first | rfl | exfalso; simp_all [z17Class_eq_iff]
  have horb := z17_sigmaOrbits_T1
  have hfilt := z17_filter_T1
  have hmain := isGaloisSelfDual_cyclicCodeOfGenPoly_repeatedRoot_iff
    (F := GaloisField 2 4) (ν := 1) (q := 2) (k := 4) (T := 1) (r := 1) (n₀ := 17)
    (by decide) rfl (by decide) (by decide) card_galoisField_two_four hζ
    horb.2.2.2.2.2.2.2.2.2.2.2.2 ha_le
  dsimp only at hmain
  rw [hfilt.1, hfilt.2] at hmain
  have hprod_orb1 : ∏ R ∈ sigmaOrbit 2 4 1 (z17Class 1),
      cyclotomicFactor (GaloisField 2 4) ζ R ^ a R = f 2 ^ 2 * f 8 ^ 2 := by
    have heq : sigmaOrbit 2 4 1 (z17Class 1) = ({1, 2, 4, 8} : Finset ℕ).image z17Class := by
      simpa using horb.2.2.2.2.2.2.2.2.2.2.1
    rw [heq, Finset.prod_image hinj14]
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
      not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
    change f 1 ^ a (z17Class 1) * (f 2 ^ a (z17Class 2) *
      (f 4 ^ a (z17Class 4) * f 8 ^ a (z17Class 8))) = f 2 ^ 2 * f 8 ^ 2
    rw [ha_vals.2.1, ha_vals.2.2.1, ha_vals.2.2.2.2.1, ha_vals.2.2.2.2.2.2.2.2]; ring
  have hprod_orb3 : ∏ R ∈ sigmaOrbit 2 4 1 (z17Class 3),
      cyclotomicFactor (GaloisField 2 4) ζ R ^ a R = f 3 * f 5 * f 6 * f 7 := by
    have heq : sigmaOrbit 2 4 1 (z17Class 3) = ({3, 5, 6, 7} : Finset ℕ).image z17Class := by
      simpa using horb.2.2.2.2.2.2.2.2.2.2.2.1
    rw [heq, Finset.prod_image hinj37]
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
      not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
    change f 3 ^ a (z17Class 3) * (f 5 ^ a (z17Class 5) *
      (f 6 ^ a (z17Class 6) * f 7 ^ a (z17Class 7))) = f 3 * f 5 * f 6 * f 7
    rw [ha_vals.2.2.2.1, ha_vals.2.2.2.2.2.1, ha_vals.2.2.2.2.2.2.1, ha_vals.2.2.2.2.2.2.2.1]
    ring
  have h13_ne : z17Class 1 ≠ z17Class 3 := by
    intro h; have := (z17Class_eq_iff (by decide) (by decide)).mp h; omega
  have hg_prod :
      (∏ Q ∈ ({z17Class 0} : Finset (Finset (ZMod 17))),
          cyclotomicFactor (GaloisField 2 4) ζ Q ^ a Q) *
        (∏ Q ∈ ({z17Class 1, z17Class 3} : Finset (Finset (ZMod 17))),
          ∏ R ∈ sigmaOrbit 2 4 1 Q, cyclotomicFactor (GaloisField 2 4) ζ R ^ a R) =
        (X - 1) * f 2 ^ 2 * f 8 ^ 2 * f 3 * f 5 * f 6 * f 7 := by
    rw [Finset.prod_singleton, Finset.prod_pair h13_ne, ha_vals.1, z17Class_explicit.1,
      cyclotomicFactor_zero, hprod_orb1, hprod_orb3]
    ring
  let g := (X - 1) * f 2 ^ 2 * f 8 ^ 2 * f 3 * f 5 * f 6 * f 7
  have hfm : ∀ i, 1 ≤ i → i ≤ 8 → (f i).Monic :=
    fun i hi1 hi8 ↦ (z17_cyclotomicFactor_quadratic hζ hi1 hi8).1
  have hgm : g.Monic := by
    dsimp [g]
    have hX1 : (X - 1 : (GaloisField 2 4)[X]).Monic :=
      (isGaloisSelfReciprocal_X_sub_one (RingEquiv.refl (GaloisField 2 4))).1
    exact (((((hX1.mul ((hfm 2 (by decide) (by decide)).pow 2)).mul
      ((hfm 8 (by decide) (by decide)).pow 2)).mul (hfm 3 (by decide) (by decide))).mul
      (hfm 5 (by decide) (by decide))).mul (hfm 6 (by decide) (by decide))).mul
      (hfm 7 (by decide) (by decide))
  have hgd : g ∣ X ^ 34 - 1 := by
    refine ⟨(X - 1) * f 1 ^ 2 * f 4 ^ 2 * f 3 * f 5 * f 6 * f 7, ?_⟩
    rw [hAB]; dsimp [g]; ring
  have hsd : (TauCeti.cyclicCodeOfGenPoly 34 g).IsGaloisSelfDual
      (galoisAut Nat.prime_two.isPrimePow card_galoisField_two_four 1).symm := by
    change (TauCeti.cyclicCodeOfGenPoly (17 * 2 ^ 1) g).IsGaloisSelfDual _
    dsimp [g]; rw [← hg_prod]
    refine hmain.mpr ⟨?_, ?_⟩
    · intro Q hQ; rw [Finset.mem_singleton.mp hQ]; exact ha_vals.1
    · intro Q hQ R hR
      rw [Finset.mem_insert, Finset.mem_singleton] at hQ
      rcases hQ with rfl | rfl
      · rw [horb.2.2.2.2.2.2.2.2.2.2.1] at hR
        simp only [Finset.mem_insert, Finset.mem_singleton] at hR
        rcases hR with rfl | rfl | rfl | rfl
        · rw [horb.2.1, ha_vals.2.2.1, ha_vals.2.1]; rfl
        · rw [horb.2.2.1, ha_vals.2.2.2.2.1, ha_vals.2.2.1]; rfl
        · rw [horb.2.2.2.1, ha_vals.2.2.2.2.2.2.2.2, ha_vals.2.2.2.2.1]; rfl
        · rw [horb.2.2.2.2.1, ha_vals.2.1, ha_vals.2.2.2.2.2.2.2.2]; rfl
      · rw [horb.2.2.2.2.2.2.2.2.2.2.2.1] at hR
        simp only [Finset.mem_insert, Finset.mem_singleton] at hR
        rcases hR with rfl | rfl | rfl | rfl
        · rw [horb.2.2.2.2.2.1, ha_vals.2.2.2.2.2.2.1, ha_vals.2.2.2.1]; rfl
        · rw [horb.2.2.2.2.2.2.2.1, ha_vals.2.2.2.2.2.2.2.1, ha_vals.2.2.2.2.2.1]; rfl
        · rw [horb.2.2.2.2.2.2.1, ha_vals.2.2.2.2.2.1, ha_vals.2.2.2.2.2.2.1]; rfl
        · rw [horb.2.2.2.2.2.2.2.2.1, ha_vals.2.2.2.1, ha_vals.2.2.2.2.2.2.2.1]; rfl
  exact ⟨hsq, hAB, hgm, hgd, TauCeti.isCyclicCode_cyclicCodeOfGenPoly hgd, hsd⟩

/-- At `T = 2` over `GaloisField 2 4` and length `34 = 17 * 2`, a monic divisor `g` of `X ^ 34 - 1`
generates a `θ_2`-self-dual cyclic code if and only if
`g = (X - 1) * f_1 ^ b₁ * f_4 ^ (2 - b₁) * f_2 ^ b₂ * f_8 ^ (2 - b₂) * f_3 ^ b₃ * f_5 ^ (2 - b₃)
* f_6 ^ b₄ * f_7 ^ (2 - b₄)` for some `b₁, b₂, b₃, b₄ ≤ 2`. -/
theorem z17_length34_selfDual_T2_genPoly_iff {E : Type*} [Field E]
    [Algebra (GaloisField 2 4) E] {ζ : E} (hζ : IsPrimitiveRoot ζ 17)
    {g : (GaloisField 2 4)[X]} (hgm : g.Monic) (hgd : g ∣ X ^ 34 - 1) :
    let f := fun i ↦ cyclotomicFactor (GaloisField 2 4) ζ (z17Class i)
    (TauCeti.cyclicCodeOfGenPoly 34 g).IsGaloisSelfDual
        (galoisAut Nat.prime_two.isPrimePow card_galoisField_two_four 2).symm ↔
      ∃ b₁ b₂ b₃ b₄ : ℕ, b₁ ≤ 2 ∧ b₂ ≤ 2 ∧ b₃ ≤ 2 ∧ b₄ ≤ 2 ∧
        g = (X - 1) * f 1 ^ b₁ * f 4 ^ (2 - b₁) * f 2 ^ b₂ * f 8 ^ (2 - b₂) *
          f 3 ^ b₃ * f 5 ^ (2 - b₃) * f 6 ^ b₄ * f 7 ^ (2 - b₄) := by
  have hinj16 : Set.InjOn z17Class (({1, 2, 3, 6} : Finset ℕ) : Set ℕ) :=
    z17Class_injOn_subset (by decide)
  classical
  dsimp only
  set f := fun i ↦ cyclotomicFactor (GaloisField 2 4) ζ (z17Class i)
  have horb := z17_sigmaOrbits_T2
  have hfilt := z17_filter_T2
  have hiff := isGaloisSelfDual_cyclicCodeOfGenPoly_of_involutive_iff
    (F := GaloisField 2 4) (ν := 1) (q := 2) (k := 4) (T := 2) (r := 1) (n₀ := 17)
    (by decide) rfl (by decide) (by decide) card_galoisField_two_four hζ
    horb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 horb.1 hgm (by simpa using hgd)
  dsimp only at hiff
  rw [hfilt.1, hfilt.2] at hiff
  change (TauCeti.cyclicCodeOfGenPoly (17 * 2 ^ 1) g).IsGaloisSelfDual _ ↔ _
  rw [hiff]
  have hexpand : ∀ b : Finset (ZMod 17) → ℕ,
      (∏ Q ∈ ({z17Class 0} : Finset (Finset (ZMod 17))),
          cyclotomicFactor (GaloisField 2 4) ζ Q ^ (2 ^ (1 - 1))) *
        (∏ Q ∈ ({z17Class 1, z17Class 2, z17Class 3, z17Class 6} : Finset (Finset (ZMod 17))),
          cyclotomicFactor (GaloisField 2 4) ζ Q ^ b Q *
            cyclotomicFactor (GaloisField 2 4) ζ (negPowSmulClass 2 2 Q) ^ (2 ^ 1 - b Q)) =
        (X - 1) * f 1 ^ b (z17Class 1) * f 4 ^ (2 - b (z17Class 1)) *
          f 2 ^ b (z17Class 2) * f 8 ^ (2 - b (z17Class 2)) *
          f 3 ^ b (z17Class 3) * f 5 ^ (2 - b (z17Class 3)) *
          f 6 ^ b (z17Class 6) * f 7 ^ (2 - b (z17Class 6)) := by
    intro b
    have himg : ({z17Class 1, z17Class 2, z17Class 3, z17Class 6} : Finset (Finset (ZMod 17))) =
        ({1, 2, 3, 6} : Finset ℕ).image z17Class := by simp
    rw [Finset.prod_singleton, z17Class_explicit.1, cyclotomicFactor_zero, pow_zero, pow_one,
      himg, Finset.prod_image hinj16]
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
      not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
    rw [horb.2.2.1, horb.2.2.2.2.1, horb.2.2.2.2.2.2.1, horb.2.2.2.2.2.2.2.2.1]
    change (X - 1) * ((f 1 ^ b (z17Class 1) * f 4 ^ (2 - b (z17Class 1))) *
      ((f 2 ^ b (z17Class 2) * f 8 ^ (2 - b (z17Class 2))) *
        ((f 3 ^ b (z17Class 3) * f 5 ^ (2 - b (z17Class 3))) *
          (f 6 ^ b (z17Class 6) * f 7 ^ (2 - b (z17Class 6)))))) = _
    ring
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b (z17Class 1), b (z17Class 2), b (z17Class 3), b (z17Class 6),
      hb _ (by simp), hb _ (by simp), hb _ (by simp), hb _ (by simp), hexpand b⟩
  · rintro ⟨b₁, b₂, b₃, b₄, hb₁, hb₂, hb₃, hb₄, rfl⟩
    let b : Finset (ZMod 17) → ℕ := fun Q ↦
      if Q = z17Class 1 then b₁
      else if Q = z17Class 2 then b₂
      else if Q = z17Class 3 then b₃
      else b₄
    have hb_vals : b (z17Class 1) = b₁ ∧ b (z17Class 2) = b₂ ∧
        b (z17Class 3) = b₃ ∧ b (z17Class 6) = b₄ := by
      dsimp [b]
      refine ⟨by simp, ?_, ?_, ?_⟩ <;>
        split_ifs <;> first | rfl | exfalso; simp_all [z17Class_eq_iff]
    refine ⟨b, ?_, ?_⟩
    · intro Q hQ; dsimp [b]; split_ifs <;> assumption
    · rw [hexpand b, hb_vals.1, hb_vals.2.1, hb_vals.2.2.1, hb_vals.2.2.2]

/-- At `T = 2` over `GaloisField 2 4`, `θ(a) = a ^ 4`, `X ^ 34 - 1 = (X - 1) ^ 2 * ∏_{i = 1}^8
f_i ^ 2`, and setting `b₁ = b₂ = b₃ = b₄ = 1` yields the generator `X ^ 17 - 1` of a
`θ_2`-self-dual cyclic code of length `34`. -/
theorem z17_length34_selfDual_T2_X_pow_17_sub_one {E : Type*} [Field E]
    [Algebra (GaloisField 2 4) E] {ζ : E} (hζ : IsPrimitiveRoot ζ 17) :
    let f := fun i ↦ cyclotomicFactor (GaloisField 2 4) ζ (z17Class i)
    (∀ a : GaloisField 2 4,
        galoisAut Nat.prime_two.isPrimePow card_galoisField_two_four 2 a = a ^ 4) ∧
      (X ^ 34 - 1 : (GaloisField 2 4)[X]) =
        (X - 1) ^ 2 * ∏ i ∈ Finset.Icc 1 8, f i ^ 2 ∧
      (X - 1) * f 1 * f 4 * f 2 * f 8 * f 3 * f 5 * f 6 * f 7 =
        (X ^ 17 - 1 : (GaloisField 2 4)[X]) ∧
      TauCeti.IsCyclicCode
        (TauCeti.cyclicCodeOfGenPoly 34 (X ^ 17 - 1 : (GaloisField 2 4)[X])) ∧
      (TauCeti.cyclicCodeOfGenPoly 34 (X ^ 17 - 1 : (GaloisField 2 4)[X])).IsGaloisSelfDual
        (galoisAut Nat.prime_two.isPrimePow card_galoisField_two_four 2).symm := by
  dsimp only
  set f := fun i ↦ cyclotomicFactor (GaloisField 2 4) ζ (z17Class i)
  have hchar : CharP (GaloisField 2 4) 2 :=
    charP_two_of_eq_two_pow (ν := 1) (by decide) rfl card_galoisField_two_four
  have hsq : (X ^ 34 - 1 : (GaloisField 2 4)[X]) = (X ^ 17 - 1) ^ 2 := by
    simpa using X_pow_mul_two_pow_sub_one (R := GaloisField 2 4) 17 1
  have h34_prod : (X ^ 34 - 1 : (GaloisField 2 4)[X]) =
      (X - 1) ^ 2 * ∏ i ∈ Finset.Icc 1 8, f i ^ 2 := by
    rw [hsq, z17_X_pow_17_sub_one_eq hζ, mul_pow, Finset.prod_pow]
  have h17_eq : (X - 1) * f 1 * f 4 * f 2 * f 8 * f 3 * f 5 * f 6 * f 7 =
      (X ^ 17 - 1 : (GaloisField 2 4)[X]) := by
    rw [(z17_case_T2 hζ).1]; ring
  have hgm : (X ^ 17 - 1 : (GaloisField 2 4)[X]).Monic :=
    (isGaloisSelfReciprocal_X_pow_sub_one (RingEquiv.refl (GaloisField 2 4)) (n := 17)).1
  have hgd : (X ^ 17 - 1 : (GaloisField 2 4)[X]) ∣ X ^ 34 - 1 :=
    ⟨X ^ 17 - 1, by rw [hsq, sq]⟩
  have hsd :
      (TauCeti.cyclicCodeOfGenPoly 34 (X ^ 17 - 1 : (GaloisField 2 4)[X])).IsGaloisSelfDual
        (galoisAut Nat.prime_two.isPrimePow card_galoisField_two_four 2).symm := by
    have hiff := z17_length34_selfDual_T2_genPoly_iff hζ hgm hgd
    dsimp only at hiff
    refine hiff.mpr ⟨1, 1, 1, 1, by decide, by decide, by decide, by decide, ?_⟩
    simpa using h17_eq.symm
  exact ⟨fun a ↦ by simp, h34_prod, h17_eq,
    TauCeti.isCyclicCode_cyclicCodeOfGenPoly hgd, hsd⟩

/-- The number of `θ_2`-self-dual cyclic codes of length `34` over `GaloisField 2 4` is
`(2 ^ 1 + 1) ^ 4 = 81`. -/
theorem card_z17_length34_selfDual_T2 :
    Nat.card { C : TauCeti.LinearCode (GaloisField 2 4) (Fin 34) //
        TauCeti.IsCyclicCode C ∧
          C.IsGaloisSelfDual
            (galoisAut Nat.prime_two.isPrimePow card_galoisField_two_four 2).symm } = 81 := by
  have horb := z17_sigmaOrbits_T2
  have hcard := card_isGaloisSelfDual_cyclicCodes_of_involutive
    (F := GaloisField 2 4) (ν := 1) (q := 2) (k := 4) (T := 2) (r := 1) (n₀ := 17)
    (by decide) rfl (by decide) (by decide) card_galoisField_two_four
    horb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 horb.1
  have himg : ({z17Class 1, z17Class 2, z17Class 3, z17Class 6} : Finset (Finset (ZMod 17))) =
      ({1, 2, 3, 6} : Finset ℕ).image z17Class := by simp
  have hΩ₂_card :
      (({z17Class 0, z17Class 1, z17Class 2, z17Class 3, z17Class 6} :
          Finset (Finset (ZMod 17))).filter
        (fun Q ↦ 1 < (sigmaOrbit 2 4 2 Q).card)).card = 4 := by
    rw [z17_filter_T2.2, himg, Finset.card_image_of_injOn (z17Class_injOn_subset (by decide))]
    decide
  rw [hΩ₂_card] at hcard
  simpa using hcard

end Papers.arxiv_2605_27933
