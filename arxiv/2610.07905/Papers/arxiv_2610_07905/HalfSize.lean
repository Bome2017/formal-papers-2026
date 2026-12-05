module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gábor P. Nagy, Douglas S. McNeil, Attila Vajda,
"Carlet's cyclic-additive conjecture for the Kasami monomials", arXiv:2610.07905,
https://arxiv.org/abs/2610.07905. Original paper copyright (c) 2026 Gábor P. Nagy,
Douglas S. McNeil, Attila Vajda, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2610_07905.Defs

/-!
# Half-Size Property and Rational Parametrization of the Kasami Derivative

This module formalizes the sign function and multiplicative transform of a subset, the partial
Frobenius sum and Artin--Schreier rational parametrization of the normalized Kasami derivative, and
the half-size property `2 * (kasamiDerivSet K k).ncard = Fintype.card K` from Sections 2 and 6 of
Gábor P. Nagy, Douglas S. McNeil, and Attila Vajda, *Carlet's cyclic-additive conjecture for the
Kasami monomials* (`arXiv:2610.07905`).

## Main declarations

- Sign function and multiplicative transform:
  `kasamiSign`, `kasamiSignTransform`, `kasamiSign_def`, `kasamiSignTransform_def`,
  `kasamiSignTransform_eq_sum`.
- Partial Frobenius sum and Artin--Schreier rational parametrization:
  `partialFrobSum`, `partialFrobSum_bijective_of_odd`, `kasamiParamPk`,
  `kasamiParamPk_bijective_of_odd`, `kasamiSign_kasamiParamPk_of_odd`.
- Half-size property of the Kasami derivative image:
  `two_mul_ncard_kasamiDerivSet_eq_card`.

## Source correspondence

`conjecture-proof-v3.tex` (`arXiv:2610.07905`) under standard Lean
axioms:
- Section 2: `two_mul_ncard_kasamiDerivSet_eq_card`.
- Section 6: `kasamiSign`, `kasamiSignTransform`,
  `kasamiSignTransform_eq_sum`, `partialFrobSum`, `kasamiParamPk`,
  `kasamiParamPk_bijective_of_odd`, `kasamiSign_kasamiParamPk_of_odd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_07905

open FiniteField

attribute [local instance] ZMod.algebra

/-! ### Sign function of a subset and its multiplicative transform -/

/-- Sign function `F(x)` of a subset `Δ ⊆ K` on `K`, taking `+1` on `Δ` and `-1` outside `Δ`. -/
noncomputable def kasamiSign {K : Type*} (Δ : Set K) (x : K) : ℂ := by
  classical exact if x ∈ Δ then 1 else -1

lemma kasamiSign_def {K : Type*} (Δ : Set K) [DecidablePred (· ∈ Δ)] (x : K) :
    kasamiSign Δ x = if x ∈ Δ then 1 else -1 := by
  dsimp only [kasamiSign]; congr

@[simp, grind =]
lemma kasamiSign_of_mem {K : Type*} {Δ : Set K} {x : K} (hx : x ∈ Δ) :
    kasamiSign Δ x = 1 := by
  classical rw [kasamiSign_def, ite_eq_left hx]

@[simp, grind =]
lemma kasamiSign_of_notMem {K : Type*} {Δ : Set K} {x : K} (hx : x ∉ Δ) :
    kasamiSign Δ x = -1 := by
  classical rw [kasamiSign_def, ite_eq_right hx]

/-- Multiplicative transform `∑ᶠ x : Kˣ, F(x) * χ(x)` of the sign function of `Δ ⊆ K`. -/
noncomputable def kasamiSignTransform {K : Type*} [CommMonoid K] (Δ : Set K)
    (χ : MulChar K ℂ) : ℂ :=
  ∑ᶠ x : Kˣ, kasamiSign Δ (x : K) * χ (x : K)

lemma kasamiSignTransform_def {K : Type*} [CommMonoid K] (Δ : Set K) (χ : MulChar K ℂ) :
    kasamiSignTransform Δ χ = ∑ᶠ x : Kˣ, kasamiSign Δ (x : K) * χ (x : K) := rfl

/-- Finite-sum presentation of `kasamiSignTransform` when `[Fintype Kˣ]` holds. -/
theorem kasamiSignTransform_eq_sum {K : Type*} [CommMonoid K] [Fintype Kˣ] (Δ : Set K)
    (χ : MulChar K ℂ) :
    kasamiSignTransform Δ χ = ∑ x : Kˣ, kasamiSign Δ (x : K) * χ (x : K) :=
  finsum_eq_sum_of_fintype _

/-! ### Partial Frobenius sum, Artin--Schreier rational parametrization, and half-size -/

private lemma add_pow_two_pow {R : Type*} [CommSemiring R] [CharP R 2] (j : ℕ) (x y : R) :
    (x + y) ^ (2 ^ j) = x ^ (2 ^ j) + y ^ (2 ^ j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul]

private lemma sum_pow_two_pow {R ι : Type*} [CommSemiring R] [CharP R 2] (j : ℕ) (s : Finset ι)
    (f : ι → R) : (∑ i ∈ s, f i) ^ (2 ^ j) = ∑ i ∈ s, (f i) ^ (2 ^ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (Nat.two_pow_pos j).ne']
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_two_pow, ih]

private lemma char_two_eq_of_add_eq_zero {R : Type*} [Ring R] [CharP R 2] {x y : R}
    (h : x + y = 0) : x = y := by
  rwa [add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at h

private lemma char_two_add_eq_zero_iff {R : Type*} [Ring R] [CharP R 2] {x y : R} :
    x + y = 0 ↔ x = y :=
  ⟨char_two_eq_of_add_eq_zero, fun h ↦ by rw [h, CharTwo.add_self_eq_zero]⟩

/-- Partial Frobenius sum `∑ i ∈ Finset.range k, x ^ (2 ^ i)`. -/
def partialFrobSum {R : Type*} [Semiring R] (k : ℕ) (x : R) : R :=
  ∑ i ∈ Finset.range k, x ^ (2 ^ i)

lemma partialFrobSum_def {R : Type*} [Semiring R] (k : ℕ) (x : R) :
    partialFrobSum k x = ∑ i ∈ Finset.range k, x ^ (2 ^ i) := rfl

lemma partialFrobSum_zero_right {R : Type*} [Semiring R] (k : ℕ) :
    partialFrobSum k (0 : R) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ zero_pow (by positivity)

lemma partialFrobSum_add {R : Type*} [CommSemiring R] [CharP R 2] (k : ℕ) (x y : R) :
    partialFrobSum k (x + y) = partialFrobSum k x + partialFrobSum k y := by
  simp only [partialFrobSum, add_pow_two_pow, Finset.sum_add_distrib]

lemma partialFrobSum_one_of_odd {R : Type*} [CommRing R] [CharP R 2] {k : ℕ}
    (hk : Odd k) : partialFrobSum k (1 : R) = 1 := by
  rcases hk with ⟨r, rfl⟩
  simp only [partialFrobSum, one_pow, Finset.sum_const, Finset.card_range, nsmul_one,
    Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero, zero_mul, zero_add, Nat.cast_one]

private lemma partialFrobSum_sq_add_self {R : Type*} [CommRing R] [CharP R 2] (k : ℕ) (x : R) :
    (partialFrobSum k x) ^ 2 + partialFrobSum k x = x ^ (2 ^ k) + x := by
  induction k with
  | zero => simp [partialFrobSum, CharTwo.add_self_eq_zero]
  | succ k ih =>
    have hstep : partialFrobSum (k + 1) x = partialFrobSum k x + x ^ (2 ^ k) :=
      Finset.sum_range_succ _ k
    have hsq : (partialFrobSum (k + 1) x) ^ 2 = (partialFrobSum k x) ^ 2 + x ^ (2 ^ (k + 1)) := by
      rw [hstep, add_pow_char, ← pow_mul, show 2 ^ k * 2 = 2 ^ (k + 1) from (pow_succ 2 k).symm]
    calc (partialFrobSum (k + 1) x) ^ 2 + partialFrobSum (k + 1) x
        = ((partialFrobSum k x) ^ 2 + partialFrobSum k x) +
            (x ^ (2 ^ k) + x ^ (2 ^ (k + 1))) := by
          rw [hsq, hstep]; ring
      _ = x ^ (2 ^ (k + 1)) + x + (x ^ (2 ^ k) + x ^ (2 ^ k)) := by rw [ih]; ring
      _ = x ^ (2 ^ (k + 1)) + x := by rw [CharTwo.add_self_eq_zero, add_zero]

lemma partialFrobSum_sq_add_arg {R : Type*} [CommRing R] [CharP R 2] (k : ℕ) (b : R) :
    partialFrobSum k (b ^ 2 + b) = b ^ (2 ^ k) + b := by
  induction k with
  | zero => simp [partialFrobSum, CharTwo.add_self_eq_zero]
  | succ k ih =>
    rw [partialFrobSum, Finset.sum_range_succ, ← partialFrobSum, ih, add_pow_two_pow, ← pow_mul,
      mul_comm 2 (2 ^ k), ← pow_succ]
    calc (b ^ (2 ^ k) + b) + (b ^ (2 ^ (k + 1)) + b ^ (2 ^ k))
        = b ^ (2 ^ (k + 1)) + b + (b ^ (2 ^ k) + b ^ (2 ^ k)) := by ring
      _ = b ^ (2 ^ (k + 1)) + b := by rw [CharTwo.add_self_eq_zero, add_zero]

/-- Fundamental identity `(b ^ 2 + b) ^ (2 ^ k) * δ_k(b) = (b ^ (2 ^ k) + b) ^ (2 ^ k + 1)` in
characteristic `2`. -/
private lemma sq_add_pow_mul_kasamiDeriv {R : Type*} [CommRing R] [CharP R 2] (k : ℕ) (b : R) :
    (b ^ 2 + b) ^ (2 ^ k) * kasamiDeriv k b = (b ^ (2 ^ k) + b) ^ (2 ^ k + 1) := by
  set q := 2 ^ k
  have hdk1 : q + kasamiExp k = q ^ 2 + 1 := by
    have hle := two_pow_le_four_pow k
    have h4 : 4 ^ k = q ^ 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    rw [kasamiExp_def, h4]; omega
  have hfactor : b ^ 2 + b = b * (b + 1) := by ring
  have h1 : (b ^ 2 + b) ^ q = b ^ q * (b + 1) ^ q := by rw [hfactor, mul_pow]
  have hq2 : ∀ x : R, (x + 1) ^ (q ^ 2) = x ^ (q ^ 2) + 1 := fun x ↦ by
    have hpow : q ^ 2 = 2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
    rw [hpow, add_pow_two_pow, one_pow]
  have hq : (b + 1) ^ q = b ^ q + 1 := by rw [add_pow_two_pow k, one_pow]
  have hm1 : (b + 1) ^ q * (b + 1) ^ kasamiExp k = b ^ (q ^ 2) * b + b ^ (q ^ 2) + b + 1 := by
    rw [← pow_add, hdk1, pow_succ, hq2]; ring
  have hm2 : b ^ q * b ^ kasamiExp k = b ^ (q ^ 2) * b := by
    rw [← pow_add, hdk1, pow_succ]
  have hrhs : (b ^ q + b) ^ (q + 1) =
      b ^ (q ^ 2) * b ^ q + b ^ (q ^ 2) * b + b ^ q * b ^ q + b ^ q * b := by
    rw [pow_succ, show (b ^ q + b) ^ q = (b ^ q) ^ q + b ^ q from add_pow_two_pow k _ _,
      ← pow_mul, ← sq q]; ring
  rw [kasamiDeriv_def, h1, hrhs]
  calc b ^ q * (b + 1) ^ q * ((b + 1) ^ kasamiExp k + b ^ kasamiExp k + 1)
      = b ^ q * ((b + 1) ^ q * (b + 1) ^ kasamiExp k) +
          (b + 1) ^ q * (b ^ q * b ^ kasamiExp k) + b ^ q * (b + 1) ^ q := by ring
    _ = b ^ q * (b ^ (q ^ 2) * b + b ^ (q ^ 2) + b + 1) +
          (b ^ q + 1) * (b ^ (q ^ 2) * b) + b ^ q * (b ^ q + 1) := by rw [hm1, hm2, hq]
    _ = (b ^ (q ^ 2) * b ^ q + b ^ (q ^ 2) * b + b ^ q * b ^ q + b ^ q * b) +
          ((b ^ q * (b ^ (q ^ 2) * b) + b ^ q) + (b ^ q * (b ^ (q ^ 2) * b) + b ^ q)) := by ring
    _ = b ^ (q ^ 2) * b ^ q + b ^ (q ^ 2) * b + b ^ q * b ^ q + b ^ q * b := by
          rw [CharTwo.add_self_eq_zero, add_zero]

/-- If `x ^ (2 ^ a) = x` and `x ^ (2 ^ b) = x` in a field with `Nat.Coprime a b`, then
`x ^ 2 = x`. -/
private lemma pow_two_eq_self_of_pow_two_pow_eq {L : Type*} [Field L] {a b : ℕ}
    (hcop : Nat.Coprime a b) {x : L} (hxa : x ^ (2 ^ a) = x) (hxb : x ^ (2 ^ b) = x) :
    x ^ 2 = x := by
  by_cases hx : x = 0
  · rw [hx, zero_pow (by decide)]
  · let u : Lˣ := Units.mk0 x hx
    have hua : u ^ (2 ^ a - 1) = 1 := by
      apply mul_right_cancel (b := u)
      rw [one_mul, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_two_pow (n := a))]
      exact Units.ext (by simpa [u] using hxa)
    have hub : u ^ (2 ^ b - 1) = 1 := by
      apply mul_right_cancel (b := u)
      rw [one_mul, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_two_pow (n := b))]
      exact Units.ext (by simpa [u] using hxb)
    have hdvd : orderOf u ∣ Nat.gcd (2 ^ a - 1) (2 ^ b - 1) :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hua) (orderOf_dvd_of_pow_eq_one hub)
    rw [Nat.pow_sub_one_gcd_pow_sub_one, hcop.gcd_eq_one, pow_one] at hdvd
    have hu1 : u = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd)
    have hx1 : x = 1 := congrArg Units.val hu1
    rw [hx1, one_pow]

/-- Over a finite field `K` of characteristic `2` with `Fintype.card K = 2 ^ n`, `Odd k`, and
`Nat.Coprime k n`, the partial Frobenius sum `partialFrobSum k : K → K` has trivial kernel and is
bijective. -/
theorem partialFrobSum_bijective_of_odd {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {n k : ℕ} (hK : Fintype.card K = 2 ^ n) (hk : Odd k) (hcop : Nat.Coprime k n) :
    Function.Bijective (partialFrobSum k : K → K) := by
  have hinj : Function.Injective (partialFrobSum k : K → K) := by
    intro x y hxy
    have hdiff : partialFrobSum k (x + y) = 0 := by
      rw [partialFrobSum_add, hxy, CharTwo.add_self_eq_zero]
    set z := x + y
    have hzq : z ^ (2 ^ k) = z := by
      have h := partialFrobSum_sq_add_self k z
      rw [hdiff, zero_pow two_ne_zero, zero_add] at h
      exact char_two_add_eq_zero_iff.mp h.symm
    have hzn : z ^ (2 ^ n) = z := hK ▸ FiniteField.pow_card z
    have hz2 : z ^ 2 = z := pow_two_eq_self_of_pow_two_pow_eq hcop hzq hzn
    have hz01 : z = 0 ∨ z = 1 := by
      have hprod : z * (z + 1) = 0 := by
        calc z * (z + 1) = z ^ 2 + z := by ring
          _ = z + z := by rw [hz2]
          _ = 0 := CharTwo.add_self_eq_zero z
      rcases mul_eq_zero.mp hprod with hz0 | hz1
      · exact Or.inl hz0
      · exact Or.inr (char_two_eq_of_add_eq_zero hz1)
    rcases hz01 with hz0 | hz1
    · exact char_two_eq_of_add_eq_zero hz0
    · exfalso
      have h1 : partialFrobSum k (1 : K) = 0 := hz1 ▸ hdiff
      rw [partialFrobSum_one_of_odd hk] at h1
      exact one_ne_zero h1
  exact Finite.injective_iff_bijective.mp hinj

/-- Trace invariance `Tr(partialFrobSum k x) = Tr(x)` for odd `k` in characteristic `2`. -/
private lemma trace_partialFrobSum_of_odd {K : Type*} [Field K] [CharP K 2] {k : ℕ}
    (hk : Odd k) (x : K) :
    Algebra.trace (ZMod 2) K (partialFrobSum k x) = Algebra.trace (ZMod 2) K x := by
  have hchar : traceAddChar 2 K (partialFrobSum k x) = traceAddChar 2 K x := by
    rw [partialFrobSum]
    have hprod : ∀ s : Finset ℕ,
        traceAddChar 2 K (∑ i ∈ s, x ^ (2 ^ i)) = ∏ i ∈ s, traceAddChar 2 K x := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul,
          traceAddChar_two_pow_two_pow, ih]
    rw [hprod, Finset.prod_const, Finset.card_range]
    rcases hk with ⟨r, rfl⟩
    rw [pow_add, pow_mul, traceAddChar_two_sq_eq_one, one_pow, pow_one, one_mul]
  rcases traceAddChar_two_eq_one_or_neg_one x with hx1 | hxneg
  · have h1 := hchar.trans hx1
    rw [(traceAddChar_two_eq_one_iff_trace_eq_zero _).mp h1,
      (traceAddChar_two_eq_one_iff_trace_eq_zero _).mp hx1]
  · have hneg := hchar.trans hxneg
    rw [(traceAddChar_two_eq_neg_one_iff_trace_eq_one _).mp hneg,
      (traceAddChar_two_eq_neg_one_iff_trace_eq_one _).mp hxneg]

/-- Rational parametrization `P_k(T) = (partialFrobSum k T) ^ (2 ^ k + 1) / T ^ (2 ^ k)` on `K`. -/
noncomputable def kasamiParamPk {K : Type*} [Field K] (k : ℕ) (T : K) : K :=
  (partialFrobSum k T) ^ (2 ^ k + 1) / T ^ (2 ^ k)

lemma kasamiParamPk_def {K : Type*} [Field K] (k : ℕ) (T : K) :
    kasamiParamPk k T = (partialFrobSum k T) ^ (2 ^ k + 1) / T ^ (2 ^ k) := rfl

@[simp]
lemma kasamiParamPk_zero {K : Type*} [Field K] (k : ℕ) : kasamiParamPk k (0 : K) = 0 := by
  simp [kasamiParamPk]

private lemma kasamiDeriv_eq_kasamiParamPk {K : Type*} [Field K] [CharP K 2] (k : ℕ) {b : K}
    (hb : b ^ 2 + b ≠ 0) : kasamiDeriv k b = kasamiParamPk k (b ^ 2 + b) := by
  have hpow : (b ^ 2 + b) ^ (2 ^ k) ≠ 0 := pow_ne_zero _ hb
  rw [kasamiParamPk, partialFrobSum_sq_add_arg, eq_div_iff hpow, mul_comm]
  exact sq_add_pow_mul_kasamiDeriv k b

/-- Injectivity of `kasamiParamPk k` on `{T : K | T ≠ 0}` when `Odd k` and `Nat.Coprime k n`. -/
private lemma kasamiParamPk_injective_of_odd {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {n k : ℕ} (hK : Fintype.card K = 2 ^ n) (hk : Odd k) (hcop : Nat.Coprime k n) :
    Set.InjOn (kasamiParamPk k : K → K) {T : K | T ≠ 0} := by
  have hbijR := partialFrobSum_bijective_of_odd hK hk hcop
  set q := 2 ^ k
  intro T₀ hT₀ T₁ hT₁ heq
  dsimp only [Set.mem_ofPred_eq] at hT₀ hT₁
  have hU₀_ne : partialFrobSum k T₀ ≠ 0 := fun h0 ↦
    hT₀ (hbijR.injective (h0.trans (partialFrobSum_zero_right k).symm))
  have hU₁_ne : partialFrobSum k T₁ ≠ 0 := fun h0 ↦
    hT₁ (hbijR.injective (h0.trans (partialFrobSum_zero_right k).symm))
  set U₀ := partialFrobSum k T₀
  set U₁ := partialFrobSum k T₁
  set c := kasamiParamPk k T₀
  have hc_ne : c ≠ 0 := div_ne_zero (pow_ne_zero _ hU₀_ne) (pow_ne_zero _ hT₀)
  have hc0 : U₀ ^ (q + 1) = c * T₀ ^ q := (div_eq_iff (pow_ne_zero _ hT₀)).mp rfl
  have hc1 : U₁ ^ (q + 1) = c * T₁ ^ q := (div_eq_iff (pow_ne_zero _ hT₁)).mp heq.symm
  -- Linearized relation `L_c(U₀) = 1` and `L_c(U₁) = 1` in `K`.
  have hLc : ∀ {T U : K}, T ≠ 0 → partialFrobSum k T = U → U ^ (q + 1) = c * T ^ q →
      c⁻¹ ^ q * U ^ (q ^ 2) + U ^ q + c⁻¹ * U = 1 := by
    intro T U _ hTU hrel
    have hTq : T ^ q = c⁻¹ * U ^ (q + 1) := by
      rw [hrel, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
    have hTq2 : T ^ (q ^ 2) = c⁻¹ ^ q * (U ^ (q ^ 2) * U ^ q) := by
      have h := congrArg (· ^ q) hTq
      have hU : (U ^ (q + 1)) ^ q = U ^ (q ^ 2) * U ^ q := by
        rw [pow_succ, mul_pow, ← pow_mul, ← sq q]
      rw [← pow_mul, ← sq q, mul_pow, hU] at h
      exact h
    have hdiffT : T ^ (q ^ 2) + T ^ q = U ^ (2 * q) + U ^ q := by
      have h := congrArg (· ^ q) (partialFrobSum_sq_add_self k T)
      rw [hTU, add_pow_two_pow k, add_pow_two_pow k, ← pow_mul, ← pow_mul, ← sq q] at h
      exact h.symm
    have hsum : (c⁻¹ ^ q * U ^ (q ^ 2) + U ^ q + c⁻¹ * U) * U ^ q = U ^ q := by
      calc (c⁻¹ ^ q * U ^ (q ^ 2) + U ^ q + c⁻¹ * U) * U ^ q
          = c⁻¹ ^ q * (U ^ (q ^ 2) * U ^ q) + U ^ (2 * q) + c⁻¹ * U ^ (q + 1) := by
            rw [pow_succ, two_mul, pow_add]; ring
        _ = (T ^ (q ^ 2) + T ^ q) + U ^ (2 * q) := by rw [← hTq2, ← hTq]; ring
        _ = U ^ q + (U ^ (2 * q) + U ^ (2 * q)) := by rw [hdiffT]; ring
        _ = U ^ q := by rw [CharTwo.add_self_eq_zero, add_zero]
    have hUq_ne : U ^ q ≠ 0 := by
      intro h0
      have hU0 : U = 0 := (pow_eq_zero_iff (by positivity)).mp h0
      rw [hU0, zero_pow (by positivity), eq_comm, mul_eq_zero] at hrel
      rcases hrel with hc0' | hT0'
      · exact hc_ne hc0'
      · exact ‹T ≠ 0› ((pow_eq_zero_iff (by positivity)).mp hT0')
    exact mul_right_cancel₀ hUq_ne (hsum.trans (one_mul _).symm)
  set V := U₀ + U₁
  by_cases hV : V = 0
  · exact hbijR.injective (char_two_eq_of_add_eq_zero hV)
  · exfalso
    have hLc0 := hLc hT₀ rfl hc0
    have hLc1 := hLc hT₁ rfl hc1
    have hLcV : c⁻¹ ^ q * V ^ (q ^ 2) + V ^ q + c⁻¹ * V = 0 := by
      have hq2V : V ^ (q ^ 2) = U₀ ^ (q ^ 2) + U₁ ^ (q ^ 2) := by
        have hp2 : q ^ 2 = 2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
        rw [hp2, add_pow_two_pow]
      have hqV : V ^ q = U₀ ^ q + U₁ ^ q := add_pow_two_pow k U₀ U₁
      calc c⁻¹ ^ q * V ^ (q ^ 2) + V ^ q + c⁻¹ * V
          = (c⁻¹ ^ q * U₀ ^ (q ^ 2) + U₀ ^ q + c⁻¹ * U₀) +
              (c⁻¹ ^ q * U₁ ^ (q ^ 2) + U₁ ^ q + c⁻¹ * U₁) := by
            rw [hq2V, hqV]; dsimp only [V]; ring
        _ = 1 + 1 := by rw [hLc0, hLc1]
        _ = 0 := CharTwo.add_self_eq_zero 1
    set Z := c⁻¹ * (U₀ * V ^ q + U₀ ^ q * V)
    have hZq_add_Z : Z ^ q + Z = V ^ q := by
      have hZq : Z ^ q = c⁻¹ ^ q * (U₀ ^ q * V ^ (q ^ 2) + U₀ ^ (q ^ 2) * V ^ q) := by
        dsimp only [Z]
        rw [mul_pow, add_pow_two_pow k, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← sq q]
      have hVq2 : c⁻¹ ^ q * V ^ (q ^ 2) = V ^ q + c⁻¹ * V := by
        have h := congrArg (· + (V ^ q + c⁻¹ * V)) hLcV
        have hl : c⁻¹ ^ q * V ^ (q ^ 2) + V ^ q + c⁻¹ * V + (V ^ q + c⁻¹ * V) =
            c⁻¹ ^ q * V ^ (q ^ 2) + ((V ^ q + c⁻¹ * V) + (V ^ q + c⁻¹ * V)) := by ring
        rw [hl, CharTwo.add_self_eq_zero, add_zero, zero_add] at h
        exact h
      calc Z ^ q + Z
          = U₀ ^ q * (c⁻¹ ^ q * V ^ (q ^ 2)) + c⁻¹ ^ q * U₀ ^ (q ^ 2) * V ^ q +
              c⁻¹ * U₀ * V ^ q + c⁻¹ * U₀ ^ q * V := by rw [hZq]; dsimp only [Z]; ring
        _ = U₀ ^ q * (V ^ q + c⁻¹ * V) + c⁻¹ ^ q * U₀ ^ (q ^ 2) * V ^ q +
              c⁻¹ * U₀ * V ^ q + c⁻¹ * U₀ ^ q * V := by rw [hVq2]
        _ = (c⁻¹ ^ q * U₀ ^ (q ^ 2) + U₀ ^ q + c⁻¹ * U₀) * V ^ q +
              (c⁻¹ * U₀ ^ q * V + c⁻¹ * U₀ ^ q * V) := by ring
        _ = V ^ q := by rw [hLc0, one_mul, CharTwo.add_self_eq_zero, add_zero]
    set W := Z ^ 2 + c⁻¹ * V ^ (q + 1)
    have hT0_form : T₀ = c⁻¹ * U₀ ^ (q + 1) + U₀ ^ 2 + U₀ := by
      have h1 : T₀ ^ q = c⁻¹ * U₀ ^ (q + 1) := by
        rw [hc0, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
      have h2 := partialFrobSum_sq_add_self k T₀
      rw [show partialFrobSum k T₀ = U₀ from rfl, h1] at h2
      have h3 := congrArg (· + c⁻¹ * U₀ ^ (q + 1)) h2.symm
      have hl : c⁻¹ * U₀ ^ (q + 1) + T₀ + c⁻¹ * U₀ ^ (q + 1) =
          T₀ + (c⁻¹ * U₀ ^ (q + 1) + c⁻¹ * U₀ ^ (q + 1)) := by ring
      rw [hl, CharTwo.add_self_eq_zero, add_zero] at h3
      rw [h3]; ring
    have hT1_form : T₁ = c⁻¹ * U₁ ^ (q + 1) + U₁ ^ 2 + U₁ := by
      have h1 : T₁ ^ q = c⁻¹ * U₁ ^ (q + 1) := by
        rw [hc1, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
      have h2 := partialFrobSum_sq_add_self k T₁
      rw [show partialFrobSum k T₁ = U₁ from rfl, h1] at h2
      have h3 := congrArg (· + c⁻¹ * U₁ ^ (q + 1)) h2.symm
      have hl : c⁻¹ * U₁ ^ (q + 1) + T₁ + c⁻¹ * U₁ ^ (q + 1) =
          T₁ + (c⁻¹ * U₁ ^ (q + 1) + c⁻¹ * U₁ ^ (q + 1)) := by ring
      rw [hl, CharTwo.add_self_eq_zero, add_zero] at h3
      rw [h3]; ring
    have hdiffT : T₀ + T₁ = (Z ^ 2 + Z) + (V ^ 2 + V) + W := by
      have hU1_eq : U₁ = U₀ + V := by
        dsimp only [V]
        calc U₁ = U₁ + (U₀ + U₀) := by rw [CharTwo.add_self_eq_zero, add_zero]
          _ = U₀ + (U₀ + U₁) := by ring
      have hU1_qp1 : U₁ ^ (q + 1) = U₀ ^ (q + 1) + U₀ * V ^ q + U₀ ^ q * V + V ^ (q + 1) := by
        rw [hU1_eq, pow_succ, add_pow_two_pow k, pow_succ]; ring
      calc T₀ + T₁
          = c⁻¹ * (U₀ ^ (q + 1) + U₁ ^ (q + 1)) + (U₀ ^ 2 + U₁ ^ 2) + (U₀ + U₁) := by
            rw [hT0_form, hT1_form]; ring
        _ = Z + c⁻¹ * V ^ (q + 1) + V ^ 2 + V := by
            rw [hU1_qp1, ← add_pow_char]; dsimp only [Z, V]
            have hkill : U₀ ^ (q + 1) + (U₀ ^ (q + 1) + U₀ * (U₀ + U₁) ^ q +
                U₀ ^ q * (U₀ + U₁) + (U₀ + U₁) ^ (q + 1)) =
                (U₀ ^ (q + 1) + U₀ ^ (q + 1)) + U₀ * (U₀ + U₁) ^ q + U₀ ^ q * (U₀ + U₁) +
                  (U₀ + U₁) ^ (q + 1) := by ring
            rw [hkill, CharTwo.add_self_eq_zero, zero_add]; ring
        _ = (Z ^ 2 + Z) + (V ^ 2 + V) + W := by
            dsimp only [W]
            calc Z + c⁻¹ * V ^ (q + 1) + V ^ 2 + V
                = Z + c⁻¹ * V ^ (q + 1) + V ^ 2 + V + (Z ^ 2 + Z ^ 2) := by
                  rw [CharTwo.add_self_eq_zero, add_zero]
              _ = (Z ^ 2 + Z) + (V ^ 2 + V) + (Z ^ 2 + c⁻¹ * V ^ (q + 1)) := by ring
    have hW_eq_zero : W = 0 := by
      have hRk := congrArg (partialFrobSum k) hdiffT
      rw [partialFrobSum_add, show partialFrobSum k T₀ + partialFrobSum k T₁ = V from rfl,
        partialFrobSum_add, partialFrobSum_add, partialFrobSum_sq_add_arg, hZq_add_Z,
        partialFrobSum_sq_add_arg] at hRk
      have hRkW : partialFrobSum k W = 0 := by
        have hcancel : V ^ q + (V ^ q + V) + partialFrobSum k W =
            V + partialFrobSum k W + (V ^ q + V ^ q) := by ring
        rw [hcancel, CharTwo.add_self_eq_zero, add_zero] at hRk
        have h := congrArg (· + V) hRk.symm
        have hl : V + partialFrobSum k W + V = partialFrobSum k W + (V + V) := by ring
        rw [hl, CharTwo.add_self_eq_zero, add_zero] at h
        exact h
      exact hbijR.injective (hRkW.trans (partialFrobSum_zero_right k).symm)
    -- From `W = 0` (`Z² = c⁻¹ * V^{q+1}`), set `X := Z / V` to write `T₀` as `A² + A` with
    -- `A = (X + 1) * U₀`, forcing `R_k(T₀) = U₀ + 1`, contradicting `R_k(T₀) = U₀`.
    have hZ2 : Z ^ 2 = c⁻¹ * V ^ (q + 1) := by
      have h := congrArg (· + c⁻¹ * V ^ (q + 1)) hW_eq_zero
      dsimp only [W] at h
      rwa [zero_add, add_assoc, CharTwo.add_self_eq_zero, add_zero] at h
    have hZ_ne : Z ≠ 0 := fun hZ0 ↦ by
      have h0 : c⁻¹ * V ^ (q + 1) = 0 := by simpa [hZ0] using hZ2.symm
      rcases mul_eq_zero.mp h0 with hcinv0 | hV0
      · exact inv_ne_zero hc_ne hcinv0
      · exact hV ((pow_eq_zero_iff (by positivity)).mp hV0)
    set X := Z / V
    have hX_ne : X ≠ 0 := div_ne_zero hZ_ne hV
    have hZ_eq : Z = X * V := (div_mul_cancel₀ Z hV).symm
    have hXq1_Vq : (X ^ q + 1) * V ^ q = X * V := by
      have h := hZq_add_Z
      rw [hZ_eq, mul_pow] at h
      have h' : (X ^ q + 1) * V ^ q + X * V = 0 := by
        calc (X ^ q + 1) * V ^ q + X * V = (X ^ q * V ^ q + X * V) + V ^ q := by ring
          _ = V ^ q + V ^ q := by rw [h]
          _ = 0 := CharTwo.add_self_eq_zero _
      exact char_two_eq_of_add_eq_zero h'
    have hcinv_eq : c⁻¹ = X * (X ^ q + 1) := by
      have hmul : c⁻¹ * X * V ^ 2 = X * (X ^ q + 1) * X * V ^ 2 := by
        calc c⁻¹ * X * V ^ 2
            = c⁻¹ * V * (X * V) := by ring
          _ = c⁻¹ * V * ((X ^ q + 1) * V ^ q) := by rw [← hXq1_Vq]
          _ = (c⁻¹ * V ^ (q + 1)) * (X ^ q + 1) := by rw [pow_succ]; ring
          _ = Z ^ 2 * (X ^ q + 1) := by rw [hZ2]
          _ = X * (X ^ q + 1) * X * V ^ 2 := by rw [hZ_eq]; ring
      have hXV2 : X * V ^ 2 ≠ 0 := mul_ne_zero hX_ne (pow_ne_zero 2 hV)
      have hmul' : c⁻¹ * (X * V ^ 2) = X * (X ^ q + 1) * (X * V ^ 2) := by
        linear_combination hmul
      exact mul_right_cancel₀ hXV2 hmul'
    have hXU : X * U₀ + (X ^ q + 1) * U₀ ^ q = 1 := by
      have hmul : X * V * 1 = X * V * (X * U₀ + (X ^ q + 1) * U₀ ^ q) := by
        calc X * V * 1 = Z := by rw [mul_one, ← hZ_eq]
          _ = X * (X ^ q + 1) * (U₀ * V ^ q + U₀ ^ q * V) := by rw [← hcinv_eq]
          _ = X * U₀ * ((X ^ q + 1) * V ^ q) + X * V * ((X ^ q + 1) * U₀ ^ q) := by ring
          _ = X * U₀ * (X * V) + X * V * ((X ^ q + 1) * U₀ ^ q) := by rw [hXq1_Vq]
          _ = X * V * (X * U₀ + (X ^ q + 1) * U₀ ^ q) := by ring
      exact (mul_left_cancel₀ (mul_ne_zero hX_ne hV) hmul).symm
    have hT0_A : T₀ = ((X + 1) * U₀) ^ 2 + (X + 1) * U₀ := by
      have hXUq : (X ^ q + 1) * U₀ ^ q = 1 + X * U₀ := by
        calc (X ^ q + 1) * U₀ ^ q
            = ((X * U₀ + (X ^ q + 1) * U₀ ^ q) + X * U₀) := by
              have hl : (X * U₀ + (X ^ q + 1) * U₀ ^ q) + X * U₀ =
                  (X ^ q + 1) * U₀ ^ q + (X * U₀ + X * U₀) := by ring
              rw [hl, CharTwo.add_self_eq_zero, add_zero]
          _ = 1 + X * U₀ := by rw [hXU]
      have hterm : c⁻¹ * U₀ ^ (q + 1) = (X * U₀) ^ 2 + X * U₀ := by
        calc c⁻¹ * U₀ ^ (q + 1)
            = X * (X ^ q + 1) * (U₀ ^ q * U₀) := by rw [hcinv_eq, pow_succ]
          _ = (X * U₀) * ((X ^ q + 1) * U₀ ^ q) := by ring
          _ = (X * U₀) * (1 + X * U₀) := by rw [hXUq]
          _ = (X * U₀) ^ 2 + X * U₀ := by ring
      have hR : ((X + 1) * U₀) ^ 2 + (X + 1) * U₀ =
          (X ^ 2 + 1) * U₀ ^ 2 + (X + 1) * U₀ := by
        rw [mul_pow, add_pow_char, one_pow]
      rw [hT0_form, hterm, hR]; ring
    have hRkT0 := congrArg (partialFrobSum k) hT0_A
    rw [show partialFrobSum k T₀ = U₀ from rfl, partialFrobSum_sq_add_arg] at hRkT0
    have hRHS : ((X + 1) * U₀) ^ q + (X + 1) * U₀ = 1 + U₀ := by
      rw [mul_pow, add_pow_two_pow k, one_pow]
      calc (X ^ q + 1) * U₀ ^ q + (X + 1) * U₀
          = (X * U₀ + (X ^ q + 1) * U₀ ^ q) + U₀ := by ring
        _ = 1 + U₀ := by rw [hXU]
    rw [hRHS] at hRkT0
    have h10 : (1 : K) = 0 := by
      calc (1 : K) = (1 + U₀) + U₀ := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        _ = U₀ + U₀ := by rw [← hRkT0]
        _ = 0 := CharTwo.add_self_eq_zero U₀
    exact one_ne_zero h10

/-- Half-size property (odd-parameter core): when `Fintype.card K = 2 ^ n`, `1 ≤ k`, `k < n`,
`Odd k`, and `Nat.Coprime k n`, `2 * (kasamiDerivSet K k).ncard = Fintype.card K`. -/
private lemma two_mul_ncard_kasamiDerivSet_eq_card_of_odd {K : Type*} [Field K] [Fintype K]
    [CharP K 2] {n k : ℕ} (hK : Fintype.card K = 2 ^ n) (hk : Odd k) (hcop : Nat.Coprime k n) :
    2 * (kasamiDerivSet K k).ncard = Fintype.card K := by
  classical
  let f : K → K := fun b ↦ b ^ 2 + b
  have hfib : ∀ t ∈ Set.range f, (f ⁻¹' {t}).ncard = 2 := by
    rintro _ ⟨b, rfl⟩
    have hset : f ⁻¹' {f b} = {b, b + 1} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff, f]
      have hfac : (x ^ 2 + x) + (b ^ 2 + b) = (x + b) * (x + (b + 1)) := by
        calc (x ^ 2 + x) + (b ^ 2 + b)
            = (x + b) ^ 2 + (x + b) := by rw [add_pow_char]; ring
          _ = (x + b) * (x + (b + 1)) := by ring
      constructor
      · intro hx
        have h0 : (x ^ 2 + x) + (b ^ 2 + b) = 0 := by rw [hx, CharTwo.add_self_eq_zero]
        rw [hfac, mul_eq_zero] at h0
        rcases h0 with h1 | h2
        · exact Or.inl (char_two_eq_of_add_eq_zero h1)
        · exact Or.inr (char_two_eq_of_add_eq_zero h2)
      · rintro (rfl | rfl)
        · rfl
        · rw [add_pow_char, one_pow]
          calc (b ^ 2 + 1) + (b + 1) = (b ^ 2 + b) + (1 + 1) := by ring
            _ = b ^ 2 + b := by rw [CharTwo.add_self_eq_zero, add_zero]
    rw [hset, Set.ncard_pair]
    intro h
    have h01 : (0 : K) = 1 := by
      calc (0 : K) = b + b := (CharTwo.add_self_eq_zero b).symm
        _ = b + (b + 1) := by nth_rw 2 [h]
        _ = (b + b) + 1 := by ring
        _ = 1 := by rw [CharTwo.add_self_eq_zero, zero_add]
    exact zero_ne_one h01
  have hcard_range : 2 * (Set.range f).ncard = Fintype.card K := by
    let Rfin : Finset K := (Set.toFinite (Set.range f)).toFinset
    have hpart : (Finset.univ : Finset K) =
        Rfin.biUnion fun t ↦ Finset.univ.filter fun b ↦ f b = t := by
      ext b
      simp [Rfin]
    have hdisj : Set.PairwiseDisjoint (Rfin : Set K)
        (fun t ↦ Finset.univ.filter fun b ↦ f b = t) := by
      intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro b hb₁ hb₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
      exact hne (hb₁.symm.trans hb₂)
    have hsum : Fintype.card K = ∑ t ∈ Rfin, (Finset.univ.filter fun b ↦ f b = t).card := by
      conv_lhs => rw [← Finset.card_univ, hpart, Finset.card_biUnion hdisj]
    have hfib_card : ∀ t ∈ Rfin, (Finset.univ.filter fun b ↦ f b = t).card = 2 := by
      intro t ht
      have ht_mem : t ∈ Set.range f := (Set.Finite.mem_toFinset _).mp ht
      have hset : ((Finset.univ.filter fun b ↦ f b = t : Finset K) : Set K) = f ⁻¹' {t} := by
        ext b
        simp
      rw [← Set.ncard_coe_finset, hset]
      exact hfib t ht_mem
    rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul, mul_comm,
      ← Set.ncard_eq_toFinset_card _ (Set.toFinite _)] at hsum
    exact hsum.symm
  have h0_mem : (0 : K) ∈ Set.range f := ⟨0, by simp [f]⟩
  have hdiff_set : kasamiDerivSet K k \ {0} =
      kasamiParamPk k '' (Set.range f \ {0}) := by
    ext y
    simp only [Set.mem_sdiff, mem_kasamiDerivSet_iff, Set.mem_singleton_iff, Set.mem_image,
      Set.mem_range]
    constructor
    · rintro ⟨⟨b, rfl⟩, hne⟩
      have hb_ne : f b ≠ 0 := fun hb0 ↦ by
        have h01 : b = 0 ∨ b = 1 := by
          have hf0 : b * (b + 1) = 0 := by simpa [f, mul_add, sq] using hb0
          rcases mul_eq_zero.mp hf0 with rfl | hb1
          · exact Or.inl rfl
          · exact Or.inr (char_two_eq_of_add_eq_zero hb1)
        rcases h01 with rfl | rfl
        · exact hne (kasamiDeriv_zero k)
        · exact hne (kasamiDeriv_one k)
      exact ⟨f b, ⟨⟨b, rfl⟩, hb_ne⟩, (kasamiDeriv_eq_kasamiParamPk k hb_ne).symm⟩
    · rintro ⟨T, ⟨⟨b, rfl⟩, hT_ne⟩, rfl⟩
      refine ⟨⟨b, kasamiDeriv_eq_kasamiParamPk k hT_ne⟩, ?_⟩
      have hbijR := partialFrobSum_bijective_of_odd hK hk hcop
      have hU0 : partialFrobSum k (f b) ≠ 0 := fun hU ↦
        hT_ne (hbijR.injective (hU.trans (partialFrobSum_zero_right k).symm))
      exact div_ne_zero (pow_ne_zero _ hU0) (pow_ne_zero _ hT_ne)
  have hinj_sub : Set.InjOn (kasamiParamPk k : K → K) (Set.range f \ {0}) :=
    (kasamiParamPk_injective_of_odd hK hk hcop).mono fun _ hT ↦ hT.2
  have hnc_sdiff : (kasamiDerivSet K k \ {0}).ncard = (Set.range f \ {0}).ncard := by
    let gfin : Finset K := (Set.toFinite (Set.range f \ {0})).toFinset
    have himg : kasamiParamPk k '' (Set.range f \ {0}) =
        ((gfin.image (kasamiParamPk k) : Finset K) : Set K) := by
      ext y
      simp [gfin]
    rw [hdiff_set, himg, Set.ncard_coe_finset, Finset.card_image_of_injOn,
      Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    intro a ha b hb hab
    exact hinj_sub ((Set.Finite.mem_toFinset _).mp ha) ((Set.Finite.mem_toFinset _).mp hb) hab
  have hnc_lhs : (kasamiDerivSet K k \ {0}).ncard + 1 = (kasamiDerivSet K k).ncard :=
    Set.ncard_sdiff_singleton_add_one (zero_mem_kasamiDerivSet k) (Set.toFinite _)
  have hnc_rhs : (Set.range f \ {0}).ncard + 1 = (Set.range f).ncard :=
    Set.ncard_sdiff_singleton_add_one h0_mem (Set.toFinite _)
  have hcard_eq : (kasamiDerivSet K k).ncard = (Set.range f).ncard := by omega
  rw [hcard_eq, hcard_range]

/-- Half-size property of the normalized Kasami derivative image: when `Fintype.card K = 2 ^ n`,
`1 ≤ k`, `k < n`, and `Nat.Coprime k n`, `2 * (kasamiDerivSet K k).ncard = Fintype.card K`. -/
theorem two_mul_ncard_kasamiDerivSet_eq_card {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {n k : ℕ} (hK : Fintype.card K = 2 ^ n) (hk₁ : 1 ≤ k) (hkn : k < n)
    (hcop : Nat.Coprime k n) :
    2 * (kasamiDerivSet K k).ncard = Fintype.card K := by
  rcases Nat.even_or_odd k with hk_even | hk_odd
  · have hn_odd : Odd n := by
      rcases Nat.even_or_odd n with hn_even | hn_odd
      · exfalso
        have h2 : 2 ∣ Nat.gcd k n :=
          Nat.dvd_gcd (even_iff_two_dvd.mp hk_even) (even_iff_two_dvd.mp hn_even)
        rw [hcop] at h2
        omega
      · exact hn_odd
    have hsub_odd : Odd (n - k) := by
      rcases hn_odd with ⟨a, rfl⟩
      rcases hk_even with ⟨b, rfl⟩
      exact ⟨a - b, by omega⟩
    have hsub_cop : Nat.Coprime (n - k) n :=
      (Nat.coprime_self_sub_left hkn.le).mpr hcop
    rw [ncard_kasamiDerivSet_eq_sub hK hkn.le]
    exact two_mul_ncard_kasamiDerivSet_eq_card_of_odd hK hsub_odd hsub_cop
  · exact two_mul_ncard_kasamiDerivSet_eq_card_of_odd hK hk_odd hcop

/-! ### Dillon--Kashyap multiplicative phase formula and all-character Walsh formula -/

private lemma trace_eq_zero_iff_exists_sq_add {K : Type*} [Field K] [Finite K] [CharP K 2]
    (T : K) : Algebra.trace (ZMod 2) K T = 0 ↔ ∃ b : K, b ^ 2 + b = T := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  let f : K → K := fun b ↦ b ^ 2 + b
  have hsub : Set.range f ⊆ {U : K | Algebra.trace (ZMod 2) K U = 0} := by
    rintro _ ⟨b, rfl⟩
    have h2 := traceAddChar_two_pow_two_pow (K := K) 1 b
    rw [pow_one] at h2
    have hadd := AddChar.map_add_eq_mul (traceAddChar 2 K) (b ^ 2) b
    rw [h2, ← sq, traceAddChar_two_sq_eq_one] at hadd
    exact (traceAddChar_two_eq_one_iff_trace_eq_zero (b ^ 2 + b)).mp hadd
  have hcard_range : 2 * (Set.range f).ncard = Fintype.card K := by
    let Rfin : Finset K := (Set.toFinite (Set.range f)).toFinset
    have hfib : ∀ t ∈ Set.range f, (f ⁻¹' {t}).ncard = 2 := by
      rintro _ ⟨b, rfl⟩
      have hset : f ⁻¹' {f b} = {b, b + 1} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff, f]
        have hfac : (x ^ 2 + x) + (b ^ 2 + b) = (x + b) * (x + (b + 1)) := by
          calc (x ^ 2 + x) + (b ^ 2 + b)
              = (x + b) ^ 2 + (x + b) := by rw [add_pow_char]; ring
            _ = (x + b) * (x + (b + 1)) := by ring
        constructor
        · intro hx
          have h0 : (x ^ 2 + x) + (b ^ 2 + b) = 0 := by rw [hx, CharTwo.add_self_eq_zero]
          rw [hfac, mul_eq_zero] at h0
          rcases h0 with h1 | h2
          · exact Or.inl (char_two_eq_of_add_eq_zero h1)
          · exact Or.inr (char_two_eq_of_add_eq_zero h2)
        · rintro (rfl | rfl)
          · rfl
          · rw [add_pow_char, one_pow]
            calc (b ^ 2 + 1) + (b + 1) = (b ^ 2 + b) + (1 + 1) := by ring
              _ = b ^ 2 + b := by rw [CharTwo.add_self_eq_zero, add_zero]
      rw [hset, Set.ncard_pair]
      intro h
      have h01 : (0 : K) = 1 := by
        calc (0 : K) = b + b := (CharTwo.add_self_eq_zero b).symm
          _ = b + (b + 1) := by nth_rw 2 [h]
          _ = (b + b) + 1 := by ring
          _ = 1 := by rw [CharTwo.add_self_eq_zero, zero_add]
      exact zero_ne_one h01
    have hpart : (Finset.univ : Finset K) =
        Rfin.biUnion fun t ↦ Finset.univ.filter fun b ↦ f b = t := by
      ext b; simp [Rfin]
    have hdisj : Set.PairwiseDisjoint (Rfin : Set K)
        (fun t ↦ Finset.univ.filter fun b ↦ f b = t) := by
      intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro b hb₁ hb₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
      exact hne (hb₁.symm.trans hb₂)
    have hsum : Fintype.card K = ∑ t ∈ Rfin, (Finset.univ.filter fun b ↦ f b = t).card := by
      conv_lhs => rw [← Finset.card_univ, hpart, Finset.card_biUnion hdisj]
    have hfib_card : ∀ t ∈ Rfin, (Finset.univ.filter fun b ↦ f b = t).card = 2 := by
      intro t ht
      have ht_mem : t ∈ Set.range f := (Set.Finite.mem_toFinset _).mp ht
      have hset : ((Finset.univ.filter fun b ↦ f b = t : Finset K) : Set K) = f ⁻¹' {t} := by
        ext b; simp
      rw [← Set.ncard_coe_finset, hset]
      exact hfib t ht_mem
    rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul, mul_comm,
      ← Set.ncard_eq_toFinset_card _ (Set.toFinite _)] at hsum
    exact hsum.symm
  have hker_card : 2 * {U : K | Algebra.trace (ZMod 2) K U = 0}.ncard = Fintype.card K := by
    have hadd_pos : (∑ x : K, traceAddChar 2 K x) = 0 := AddChar.sum_eq_zero_of_ne_one
      (traceAddChar_ne_one 2 K)
    have hsplit : ∑ x : K, traceAddChar 2 K x =
        ∑ x : K, (if Algebra.trace (ZMod 2) K x = 0 then (1 : ℂ) else -1) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : Algebra.trace (ZMod 2) K x = 0
      · rw [ite_eq_left hx, (traceAddChar_two_eq_one_iff_trace_eq_zero x).mpr hx]
      · rw [ite_eq_right hx]
        have h01 : Algebra.trace (ZMod 2) K x = 0 ∨ Algebra.trace (ZMod 2) K x = 1 := by
          have hlt := ZMod.val_lt (Algebra.trace (ZMod 2) K x)
          have hcast : ((Algebra.trace (ZMod 2) K x).val : ZMod 2) = Algebra.trace (ZMod 2) K x :=
            ZMod.natCast_zmod_val _
          interval_cases (Algebra.trace (ZMod 2) K x).val <;> simp [← hcast]
        exact (traceAddChar_two_eq_neg_one_iff_trace_eq_one x).mpr (h01.resolve_left hx)
    rw [hsplit] at hadd_pos
    let S0 := Finset.univ.filter fun x : K ↦ Algebra.trace (ZMod 2) K x = 0
    have hcalc : ∑ x : K, (if Algebra.trace (ZMod 2) K x = 0 then (1 : ℂ) else -1) =
        2 * (S0.card : ℂ) - (Fintype.card K : ℂ) := by
      have hite : ∀ x : K, (if Algebra.trace (ZMod 2) K x = 0 then (1 : ℂ) else -1) =
          (if Algebra.trace (ZMod 2) K x = 0 then (2 : ℂ) else 0) - 1 := fun x ↦ by
        split_ifs <;> norm_num
      simp_rw [hite, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_one,
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm _ (2 : ℂ)]
      rfl
    rw [hcalc, sub_eq_zero] at hadd_pos
    have hnat : 2 * S0.card = Fintype.card K := by exact_mod_cast hadd_pos
    have hset : (S0 : Set K) = {U : K | Algebra.trace (ZMod 2) K U = 0} := by
      ext U; simp [S0]
    rw [← hset, Set.ncard_coe_finset]
    exact hnat
  have hnc_eq : (Set.range f).ncard = {U : K | Algebra.trace (ZMod 2) K U = 0}.ncard := by
    omega
  have heq : Set.range f = {U : K | Algebra.trace (ZMod 2) K U = 0} :=
    Set.eq_of_subset_of_ncard_le hsub hnc_eq.ge (Set.toFinite _)
  have hmem : T ∈ Set.range f ↔ T ∈ {U : K | Algebra.trace (ZMod 2) K U = 0} := by rw [heq]
  exact hmem.symm

/-- Bijectivity of `kasamiParamPk k` on `K` for odd `k` coprime to `n` when `#K = 2 ^ n`. -/
theorem kasamiParamPk_bijective_of_odd {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {n k : ℕ} (hK : Fintype.card K = 2 ^ n) (hk : Odd k) (hcop : Nat.Coprime k n) :
    Function.Bijective (kasamiParamPk k : K → K) := by
  have hbijR := partialFrobSum_bijective_of_odd hK hk hcop
  have hinj : Function.Injective (kasamiParamPk k : K → K) := by
    intro T₁ T₂ h
    by_cases h1 : T₁ = 0 <;> by_cases h2 : T₂ = 0
    · exact h1.trans h2.symm
    · exfalso
      have h01 : kasamiParamPk k T₁ = 0 := by simp [kasamiParamPk, h1]
      rw [h01] at h
      have hU2 : partialFrobSum k T₂ ≠ 0 := fun hU ↦
        h2 (hbijR.injective (hU.trans (partialFrobSum_zero_right k).symm))
      exact div_ne_zero (pow_ne_zero _ hU2) (pow_ne_zero _ h2) h.symm
    · exfalso
      have h02 : kasamiParamPk k T₂ = 0 := by simp [kasamiParamPk, h2]
      rw [h02] at h
      have hU1 : partialFrobSum k T₁ ≠ 0 := fun hU ↦
        h1 (hbijR.injective (hU.trans (partialFrobSum_zero_right k).symm))
      exact div_ne_zero (pow_ne_zero _ hU1) (pow_ne_zero _ h1) h
    · exact kasamiParamPk_injective_of_odd hK hk hcop h1 h2 h
  exact Finite.injective_iff_bijective.mp hinj

/-- Evaluation of `kasamiSign (kasamiDerivSet K k)` along `kasamiParamPk k` equals
`traceAddChar 2 K`. -/
theorem kasamiSign_kasamiParamPk_of_odd {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {n k : ℕ} (hK : Fintype.card K = 2 ^ n) (hk : Odd k) (hcop : Nat.Coprime k n) (T : K) :
    kasamiSign (kasamiDerivSet K k) (kasamiParamPk k T) = traceAddChar 2 K T := by
  have hbijP := kasamiParamPk_bijective_of_odd hK hk hcop
  have hiff : kasamiParamPk k T ∈ kasamiDerivSet K k ↔ Algebra.trace (ZMod 2) K T = 0 := by
    constructor
    · rintro ⟨b, hb⟩
      have hb' : kasamiParamPk k (b ^ 2 + b) = kasamiParamPk k T := by
        by_cases hbb : b ^ 2 + b = 0
        · have h01 : b = 0 ∨ b = 1 := by
            have hmul : b * (b + 1) = 0 := by simpa [mul_add, sq] using hbb
            rcases mul_eq_zero.mp hmul with rfl | hb1
            · exact Or.inl rfl
            · exact Or.inr (char_two_eq_of_add_eq_zero hb1)
          have hk0 : kasamiDeriv k b = 0 := by
            rcases h01 with rfl | rfl
            · exact kasamiDeriv_zero k
            · exact kasamiDeriv_one k
          rw [hbb, show kasamiParamPk k (0 : K) = 0 by simp [kasamiParamPk], ← hk0]
          exact hb
        · rw [← kasamiDeriv_eq_kasamiParamPk k hbb]
          exact hb
      rw [← hbijP.injective hb']
      exact (trace_eq_zero_iff_exists_sq_add _).mpr ⟨b, rfl⟩
    · intro htr
      obtain ⟨b, rfl⟩ := (trace_eq_zero_iff_exists_sq_add T).mp htr
      by_cases hbb : b ^ 2 + b = 0
      · rw [hbb, show kasamiParamPk k (0 : K) = 0 by simp [kasamiParamPk]]
        exact zero_mem_kasamiDerivSet k
      · rw [← kasamiDeriv_eq_kasamiParamPk k hbb]
        exact kasamiDeriv_mem_kasamiDerivSet k b
  by_cases hmem : kasamiParamPk k T ∈ kasamiDerivSet K k
  · rw [kasamiSign_of_mem hmem, (traceAddChar_two_eq_one_iff_trace_eq_zero T).mpr (hiff.mp hmem)]
  · rw [kasamiSign_of_notMem hmem]
    have htr_ne : Algebra.trace (ZMod 2) K T ≠ 0 := mt hiff.mpr hmem
    have h01 : Algebra.trace (ZMod 2) K T = 0 ∨ Algebra.trace (ZMod 2) K T = 1 := by
      have hlt := ZMod.val_lt (Algebra.trace (ZMod 2) K T)
      have hcast : ((Algebra.trace (ZMod 2) K T).val : ZMod 2) = Algebra.trace (ZMod 2) K T :=
        ZMod.natCast_zmod_val _
      interval_cases (Algebra.trace (ZMod 2) K T).val <;> simp [← hcast]
    exact ((traceAddChar_two_eq_neg_one_iff_trace_eq_one T).mpr (h01.resolve_left htr_ne)).symm


end Papers.arxiv_2610_07905
