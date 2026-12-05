module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Vinciguerra, "An Operator Approach
   to Register Programs for Catalytic Computing", arXiv:2609.18692,
   https://arxiv.org/abs/2609.18692. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Denominator Localization and Formal Polynomial Integration

This module provides two algebraic tools used in the construction and positive-characteristic
transport of the four-call register program in Section 4 and Appendix A of Antoine Vinciguerra,
*An Operator Approach to Register Programs for Catalytic Computing* (`arXiv:2609.18692`):

1. **Bounded-denominator subring `DenomLe N ⊆ ℚ`**: the localization `ℤ[1/N!]` of rationals whose
   reduced denominator has all prime factors at most `N`, together with the canonical reduction
   homomorphism `denomLeToField : DenomLe N →+* K` to any field `K` of characteristic `0` or
   `> N`.
2. **Formal univariate polynomial integration**: antiderivative `polyInt`, definite integral
   `defInt`, affine substitution, integration by parts, the Beta integral
   `∫₀ˣ tᵐ (t - x)ⁿ dt = (-1)ⁿ m! n! / (m + n + 1)! · xᵐ⁺ⁿ⁺¹`, and the formal derivation
   Leibniz rule `δ (∫_α^β E(s) ds) = E(β) δ(β) - E(α) δ(α) + ∫_α^β (δ E)(s) ds`.
-/

public section

namespace Papers.arxiv_2609_18692

/-! ### Bounded-denominator subring `DenomLe N ⊆ ℚ` -/

/-- The subring `ℤ[1/N!] ⊆ ℚ` of rational numbers whose reduced denominator has all prime
factors at most `N`. -/
def DenomLe (N : ℕ) : Subring ℚ where
  carrier := { q : ℚ | ∀ p : ℕ, p.Prime → p ∣ q.den → p ≤ N }
  mul_mem' {a b} ha hb p hp hpd := by
    have hdvd : (a * b).den ∣ a.den * b.den := Rat.mul_den_dvd a b
    rcases hp.dvd_mul.mp (hpd.trans hdvd) with hpa | hpb
    · exact ha p hp hpa
    · exact hb p hp hpb
  one_mem' p hp hpd := by
    simp only [Rat.den_ofNat] at hpd
    exact absurd (Nat.dvd_one.mp hpd) hp.ne_one
  add_mem' {a b} ha hb p hp hpd := by
    have hdvd : (a + b).den ∣ a.den * b.den := Rat.add_den_dvd a b
    rcases hp.dvd_mul.mp (hpd.trans hdvd) with hpa | hpb
    · exact ha p hp hpa
    · exact hb p hp hpb
  zero_mem' p hp hpd := by
    simp only [Rat.den_ofNat] at hpd
    exact absurd (Nat.dvd_one.mp hpd) hp.ne_one
  neg_mem' {a} ha p hp hpd := by
    rw [Rat.neg_den] at hpd
    exact ha p hp hpd

theorem mem_denomLe_iff {N : ℕ} {q : ℚ} :
    q ∈ DenomLe N ↔ ∀ p : ℕ, p.Prime → p ∣ q.den → p ≤ N :=
  Iff.rfl

theorem intCast_mem_denomLe (N : ℕ) (z : ℤ) : (z : ℚ) ∈ DenomLe N := by
  intro p hp hpd
  rw [Rat.den_intCast] at hpd
  exact absurd (Nat.dvd_one.mp hpd) hp.ne_one

theorem natCast_mem_denomLe (N : ℕ) (n : ℕ) : (n : ℚ) ∈ DenomLe N := by
  simpa only [Int.cast_natCast] using intCast_mem_denomLe N (n : ℤ)

theorem natCast_inv_mem_denomLe {N n : ℕ} (hn : n ≤ N) : ((n : ℚ)⁻¹) ∈ DenomLe N := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · intro p hp hpd
    have hdvd : ((n : ℚ)⁻¹).den ∣ n := by
      have h1 : (n : ℚ)⁻¹ = Rat.divInt 1 n := by
        rw [Rat.divInt_eq_div, Int.cast_one, Int.cast_natCast, one_div]
      rw [h1]
      exact Int.ofNat_dvd.mp (by simpa using Rat.den_dvd (1 : ℤ) (n : ℤ))
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (hpd.trans hdvd)).trans hn

theorem div_natCast_mem_denomLe {N n : ℕ} {q : ℚ} (hq : q ∈ DenomLe N) (hn : n ≤ N) :
    q / (n : ℚ) ∈ DenomLe N := by
  rw [div_eq_mul_inv]
  exact (DenomLe N).mul_mem hq (natCast_inv_mem_denomLe hn)

theorem denomLe_mono {M N : ℕ} (hMN : M ≤ N) {q : ℚ} (hq : q ∈ DenomLe M) : q ∈ DenomLe N :=
  fun p hp hpd => (hq p hp hpd).trans hMN

/-- In a field `K` of characteristic `0` or `> N`, the reduced denominator of any element of
`DenomLe N` is nonzero in `K`. -/
theorem denomLe_den_ne_zero {K : Type*} [Field K] {N : ℕ}
    (hK : ringChar K = 0 ∨ N < ringChar K) (q : DenomLe N) : (q.val.den : K) ≠ 0 := by
  intro h0
  have hdvd : ringChar K ∣ q.val.den := (ringChar.spec K q.val.den).mp h0
  rcases hK with hchar0 | hcharN
  · rw [hchar0, zero_dvd_iff] at hdvd
    exact q.val.den_nz hdvd
  · have hprime : (ringChar K).Prime := by
      rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0'
      · exact hp
      · omega
    have hle : ringChar K ≤ N := q.property (ringChar K) hprime hdvd
    omega

/-- The canonical ring homomorphism from `DenomLe N = ℤ[1/N!] ⊆ ℚ` to any field `K` of
characteristic `0` or `> N`. -/
noncomputable def denomLeToField {K : Type*} [Field K] {N : ℕ}
    (hK : ringChar K = 0 ∨ N < ringChar K) : DenomLe N →+* K where
  toFun q := (q.val.num : K) / (q.val.den : K)
  map_one' := by
    change ((1 : ℚ).num : K) / ((1 : ℚ).den : K) = 1
    simp
  map_mul' a b := by
    have ha := denomLe_den_ne_zero hK a
    have hb := denomLe_den_ne_zero hK b
    have hab : (((a.val * b.val).den : ℕ) : K) ≠ 0 := denomLe_den_ne_zero hK (a * b)
    have hrat : ((a.val * b.val).num : ℚ) * ((a.val.den : ℚ) * (b.val.den : ℚ)) =
        ((a.val.num : ℚ) * (b.val.num : ℚ)) * ((a.val * b.val).den : ℚ) := by
      have h1 := Rat.mul_den_eq_num a.val
      have h2 := Rat.mul_den_eq_num b.val
      have h3 := Rat.mul_den_eq_num (a.val * b.val)
      calc
        ((a.val * b.val).num : ℚ) * ((a.val.den : ℚ) * (b.val.den : ℚ))
          = (a.val * b.val * ((a.val * b.val).den : ℚ)) * ((a.val.den : ℚ) * (b.val.den : ℚ)) := by
            rw [h3]
        _ = (a.val * (a.val.den : ℚ)) * (b.val * (b.val.den : ℚ)) * ((a.val * b.val).den : ℚ) := by
            ring
        _ = ((a.val.num : ℚ) * (b.val.num : ℚ)) * ((a.val * b.val).den : ℚ) := by
            rw [h1, h2]
    have hint : (a.val * b.val).num * ((a.val.den : ℤ) * (b.val.den : ℤ)) =
        a.val.num * b.val.num * ((a.val * b.val).den : ℤ) := by
      exact_mod_cast hrat
    have hKeq : ((a.val * b.val).num : K) * ((a.val.den : K) * (b.val.den : K)) =
        (a.val.num : K) * (b.val.num : K) * ((a.val * b.val).den : K) := by
      have h := congrArg (Int.cast (R := K)) hint
      simpa [Int.cast_mul, Int.cast_natCast] using h
    change ((a.val * b.val).num : K) / ((a.val * b.val).den : K) =
      ((a.val.num : K) / (a.val.den : K)) * ((b.val.num : K) / (b.val.den : K))
    rw [div_mul_div_comm, div_eq_div_iff hab (mul_ne_zero ha hb)]
    exact hKeq
  map_zero' := by
    change ((0 : ℚ).num : K) / ((0 : ℚ).den : K) = 0
    simp
  map_add' a b := by
    have ha := denomLe_den_ne_zero hK a
    have hb := denomLe_den_ne_zero hK b
    have hab : (((a.val + b.val).den : ℕ) : K) ≠ 0 := denomLe_den_ne_zero hK (a + b)
    have hrat : ((a.val + b.val).num : ℚ) * ((a.val.den : ℚ) * (b.val.den : ℚ)) =
        ((a.val.num : ℚ) * (b.val.den : ℚ) + (a.val.den : ℚ) * (b.val.num : ℚ)) *
          ((a.val + b.val).den : ℚ) := by
      have h1 := Rat.mul_den_eq_num a.val
      have h2 := Rat.mul_den_eq_num b.val
      have h3 := Rat.mul_den_eq_num (a.val + b.val)
      calc
        ((a.val + b.val).num : ℚ) * ((a.val.den : ℚ) * (b.val.den : ℚ))
          = ((a.val + b.val) * ((a.val + b.val).den : ℚ)) *
              ((a.val.den : ℚ) * (b.val.den : ℚ)) := by rw [h3]
        _ = ((a.val * (a.val.den : ℚ)) * (b.val.den : ℚ) +
              (a.val.den : ℚ) * (b.val * (b.val.den : ℚ))) * ((a.val + b.val).den : ℚ) := by ring
        _ = ((a.val.num : ℚ) * (b.val.den : ℚ) + (a.val.den : ℚ) * (b.val.num : ℚ)) *
              ((a.val + b.val).den : ℚ) := by rw [h1, h2]
    have hint : (a.val + b.val).num * ((a.val.den : ℤ) * (b.val.den : ℤ)) =
        (a.val.num * (b.val.den : ℤ) + (a.val.den : ℤ) * b.val.num) *
          ((a.val + b.val).den : ℤ) := by
      exact_mod_cast hrat
    have hKeq : ((a.val + b.val).num : K) * ((a.val.den : K) * (b.val.den : K)) =
        ((a.val.num : K) * (b.val.den : K) + (a.val.den : K) * (b.val.num : K)) *
          ((a.val + b.val).den : K) := by
      have h := congrArg (Int.cast (R := K)) hint
      simpa [Int.cast_mul, Int.cast_add, Int.cast_natCast] using h
    change ((a.val + b.val).num : K) / ((a.val + b.val).den : K) =
      (a.val.num : K) / (a.val.den : K) + (b.val.num : K) / (b.val.den : K)
    rw [div_add_div _ _ ha hb, div_eq_div_iff hab (mul_ne_zero ha hb)]
    exact hKeq

@[simp] theorem denomLeToField_intCast {K : Type*} [Field K] {N : ℕ}
    (hK : ringChar K = 0 ∨ N < ringChar K) (z : ℤ) :
    denomLeToField hK ⟨(z : ℚ), intCast_mem_denomLe N z⟩ = (z : K) := by
  change (((z : ℚ).num : K) / ((z : ℚ).den : K)) = (z : K)
  simp

@[simp] theorem denomLeToField_natCast {K : Type*} [Field K] {N : ℕ}
    (hK : ringChar K = 0 ∨ N < ringChar K) (n : ℕ) :
    denomLeToField hK ⟨(n : ℚ), natCast_mem_denomLe N n⟩ = (n : K) := by
  simpa using denomLeToField_intCast hK (n : ℤ)

theorem denomLeToField_rat_eq_val {N : ℕ} (q : DenomLe N) :
    denomLeToField (K := ℚ) (Or.inl ringChar.eq_zero) q = q.val := by
  change (q.val.num : ℚ) / (q.val.den : ℚ) = q.val
  exact Rat.num_div_den q.val

/-- Predicate asserting that every coefficient of a multivariate rational polynomial lies in
`DenomLe N`. -/
def CoeffsInDenomLe {σ : Type*} (N : ℕ) (f : MvPolynomial σ ℚ) : Prop :=
  ∀ m, f.coeff m ∈ DenomLe N

theorem coeffsInDenomLe_zero {σ : Type*} (N : ℕ) : CoeffsInDenomLe N (0 : MvPolynomial σ ℚ) :=
  fun _ => by simp

theorem coeffsInDenomLe_one {σ : Type*} (N : ℕ) : CoeffsInDenomLe N (1 : MvPolynomial σ ℚ) := by
  intro m
  classical
  rw [MvPolynomial.coeff_one]
  split_ifs
  · exact (DenomLe N).one_mem
  · exact (DenomLe N).zero_mem

theorem coeffsInDenomLe_C {σ : Type*} {N : ℕ} {q : ℚ} (hq : q ∈ DenomLe N) :
    CoeffsInDenomLe N (MvPolynomial.C q : MvPolynomial σ ℚ) := by
  intro m
  classical
  rw [MvPolynomial.coeff_C]
  split_ifs
  · exact hq
  · exact (DenomLe N).zero_mem

theorem coeffsInDenomLe_X {σ : Type*} (N : ℕ) (i : σ) :
    CoeffsInDenomLe N (MvPolynomial.X i : MvPolynomial σ ℚ) := by
  intro m
  classical
  rw [MvPolynomial.coeff_X]
  split_ifs
  · exact (DenomLe N).one_mem
  · exact (DenomLe N).zero_mem

theorem coeffsInDenomLe_add {σ : Type*} {N : ℕ} {f g : MvPolynomial σ ℚ}
    (hf : CoeffsInDenomLe N f) (hg : CoeffsInDenomLe N g) : CoeffsInDenomLe N (f + g) :=
  fun m => by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact (DenomLe N).add_mem (hf m) (hg m)

theorem coeffsInDenomLe_neg {σ : Type*} {N : ℕ} {f : MvPolynomial σ ℚ}
    (hf : CoeffsInDenomLe N f) : CoeffsInDenomLe N (-f) :=
  fun m => by
    rw [MvPolynomial.coeff_neg]
    exact (DenomLe N).neg_mem (hf m)

theorem coeffsInDenomLe_sub {σ : Type*} {N : ℕ} {f g : MvPolynomial σ ℚ}
    (hf : CoeffsInDenomLe N f) (hg : CoeffsInDenomLe N g) : CoeffsInDenomLe N (f - g) :=
  fun m => by
    rw [MvPolynomial.coeff_sub]
    exact (DenomLe N).sub_mem (hf m) (hg m)

theorem coeffsInDenomLe_smul {σ : Type*} {N : ℕ} {q : ℚ} {f : MvPolynomial σ ℚ}
    (hq : q ∈ DenomLe N) (hf : CoeffsInDenomLe N f) : CoeffsInDenomLe N (q • f) :=
  fun m => by
    rw [MvPolynomial.coeff_smul, smul_eq_mul]
    exact (DenomLe N).mul_mem hq (hf m)

theorem coeffsInDenomLe_mul {σ : Type*} {N : ℕ} {f g : MvPolynomial σ ℚ}
    (hf : CoeffsInDenomLe N f) (hg : CoeffsInDenomLe N g) : CoeffsInDenomLe N (f * g) := by
  intro m
  classical
  rw [MvPolynomial.coeff_mul]
  exact (DenomLe N).sum_mem fun p _ => (DenomLe N).mul_mem (hf p.1) (hg p.2)

theorem coeffsInDenomLe_pow {σ : Type*} {N : ℕ} {f : MvPolynomial σ ℚ}
    (hf : CoeffsInDenomLe N f) (k : ℕ) : CoeffsInDenomLe N (f ^ k) := by
  induction k with
  | zero => simpa using coeffsInDenomLe_one (σ := σ) N
  | succ k ih => rw [pow_succ]; exact coeffsInDenomLe_mul ih hf

theorem coeffsInDenomLe_sum {σ ι : Type*} {N : ℕ} (s : Finset ι)
    {f : ι → MvPolynomial σ ℚ} (hf : ∀ i ∈ s, CoeffsInDenomLe N (f i)) :
    CoeffsInDenomLe N (∑ i ∈ s, f i) := by
  intro m
  rw [MvPolynomial.coeff_sum]
  exact (DenomLe N).sum_mem fun i hi => hf i hi m

theorem coeffsInDenomLe_aeval {σ τ : Type*} {N : ℕ} {f : MvPolynomial σ ℚ}
    (hf : CoeffsInDenomLe N f) {g : σ → MvPolynomial τ ℚ}
    (hg : ∀ i, CoeffsInDenomLe N (g i)) :
    CoeffsInDenomLe N (MvPolynomial.aeval g f) := by
  classical
  rw [MvPolynomial.as_sum f, map_sum]
  refine coeffsInDenomLe_sum _ fun m _ => ?_
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, map_finsuppProd]
  refine coeffsInDenomLe_smul (hf m) ?_
  rw [Finsupp.prod]
  induction m.support using Finset.induction_on with
  | empty => simpa using coeffsInDenomLe_one (σ := τ) N
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, map_pow, MvPolynomial.aeval_X]
    exact coeffsInDenomLe_mul (coeffsInDenomLe_pow (hg a) _) ih

/-- Lift a rational multivariate polynomial with coefficients in `DenomLe N` to a polynomial
over the subring `DenomLe N`. -/
noncomputable def liftDenomLe {σ : Type*} {N : ℕ} (f : MvPolynomial σ ℚ)
    (hf : CoeffsInDenomLe N f) : MvPolynomial σ (DenomLe N) :=
  ∑ m ∈ f.support, MvPolynomial.monomial m ⟨f.coeff m, hf m⟩

@[simp] theorem map_subtype_liftDenomLe {σ : Type*} {N : ℕ} (f : MvPolynomial σ ℚ)
    (hf : CoeffsInDenomLe N f) :
    MvPolynomial.map (DenomLe N).subtype (liftDenomLe f hf) = f := by
  rw [liftDenomLe, map_sum]
  conv_rhs => rw [MvPolynomial.as_sum f]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.map_monomial]
  rfl

theorem liftDenomLe_unique {σ : Type*} {N : ℕ} {f : MvPolynomial σ ℚ}
    {hf : CoeffsInDenomLe N f} {g : MvPolynomial σ (DenomLe N)}
    (hg : MvPolynomial.map (DenomLe N).subtype g = f) : g = liftDenomLe f hf := by
  apply MvPolynomial.ext
  intro m
  apply Subtype.ext
  have h1 : ((MvPolynomial.map (DenomLe N).subtype g).coeff m) = f.coeff m := by rw [hg]
  have h2 : ((MvPolynomial.map (DenomLe N).subtype (liftDenomLe f hf)).coeff m) = f.coeff m := by
    rw [map_subtype_liftDenomLe]
  rw [MvPolynomial.coeff_map] at h1 h2
  exact h1.trans h2.symm

/-- Transport a rational polynomial whose coefficients lie in `DenomLe N` to any field `K` of
characteristic `0` or `> N`. -/
noncomputable def toFieldDenomLe {σ K : Type*} [Field K] {N : ℕ}
    (hK : ringChar K = 0 ∨ N < ringChar K) (f : MvPolynomial σ ℚ) (hf : CoeffsInDenomLe N f) :
    MvPolynomial σ K :=
  MvPolynomial.map (denomLeToField hK) (liftDenomLe f hf)

theorem toFieldDenomLe_rat {σ : Type*} {N : ℕ} (f : MvPolynomial σ ℚ)
    (hf : CoeffsInDenomLe N f) :
    toFieldDenomLe (K := ℚ) (Or.inl ringChar.eq_zero) f hf = f := by
  rw [toFieldDenomLe]
  have hsub : denomLeToField (K := ℚ) (Or.inl ringChar.eq_zero) = (DenomLe N).subtype := by
    ext q
    exact denomLeToField_rat_eq_val q
  rw [hsub, map_subtype_liftDenomLe]

/-! ### Formal Univariate Polynomial Integration and Leibniz Rule -/

section FormalIntegration

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Formal antiderivative of a univariate polynomial over a `ℚ`-algebra, normalized to vanish at
`0`. -/
noncomputable def polyInt (p : Polynomial A) : Polynomial A :=
  ∑ i ∈ p.support,
    Polynomial.C (algebraMap ℚ A ((i + 1 : ℚ)⁻¹) * p.coeff i) * Polynomial.X ^ (i + 1)

theorem coeff_polyInt (p : Polynomial A) (n : ℕ) :
    (polyInt p).coeff n =
      if n = 0 then 0 else algebraMap ℚ A ((n : ℚ)⁻¹) * p.coeff (n - 1) := by
  classical
  have hsum : (polyInt p).coeff n =
      ∑ i ∈ p.support,
        (Polynomial.C (algebraMap ℚ A ((i + 1 : ℚ)⁻¹) * p.coeff i) *
          Polynomial.X ^ (i + 1)).coeff n := by
    simp [polyInt]
  rw [hsum]
  cases n with
  | zero =>
    simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hterm : ∀ i ∈ p.support,
        (Polynomial.C (algebraMap ℚ A ((i + 1 : ℚ)⁻¹) * p.coeff i) *
          Polynomial.X ^ (i + 1)).coeff (k + 1) =
        if i = k then algebraMap ℚ A ((k + 1 : ℚ)⁻¹) * p.coeff k else 0 := by
      intro i _
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with h1 h2 h2
      · subst h2; rfl
      · omega
      · omega
      · rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hk : k ∈ p.support
    · simp [hk]
    · have hk0 : p.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
      simp [hk, hk0]

@[simp] theorem polyInt_zero : polyInt (0 : Polynomial A) = 0 := by
  ext n; simp [coeff_polyInt]

theorem polyInt_add (p q : Polynomial A) : polyInt (p + q) = polyInt p + polyInt q := by
  ext n
  rw [Polynomial.coeff_add, coeff_polyInt, coeff_polyInt, coeff_polyInt]
  split_ifs
  · simp
  · rw [Polynomial.coeff_add, mul_add]

theorem polyInt_neg (p : Polynomial A) : polyInt (-p) = -polyInt p := by
  ext n
  rw [Polynomial.coeff_neg, coeff_polyInt, coeff_polyInt]
  split_ifs <;> simp

theorem polyInt_sub (p q : Polynomial A) : polyInt (p - q) = polyInt p - polyInt q := by
  rw [sub_eq_add_neg, polyInt_add, polyInt_neg, ← sub_eq_add_neg]

theorem polyInt_C_mul (c : A) (p : Polynomial A) :
    polyInt (Polynomial.C c * p) = Polynomial.C c * polyInt p := by
  ext n
  rw [Polynomial.coeff_C_mul, coeff_polyInt, coeff_polyInt]
  split_ifs
  · simp
  · rw [Polynomial.coeff_C_mul]
    ring

theorem polyInt_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial A) :
    polyInt (∑ i ∈ s, f i) = ∑ i ∈ s, polyInt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, polyInt_add, ih, Finset.sum_insert ha]

theorem polyInt_monomial (k : ℕ) (c : A) :
    polyInt (Polynomial.C c * Polynomial.X ^ k) =
      Polynomial.C (algebraMap ℚ A ((k + 1 : ℚ)⁻¹) * c) * Polynomial.X ^ (k + 1) := by
  ext n
  rw [coeff_polyInt, Polynomial.coeff_C_mul_X_pow]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h1 h2 h2
    · subst h1; push_cast; rfl
    · omega
    · omega
    · simp

@[simp] theorem eval_zero_polyInt (p : Polynomial A) : (polyInt p).eval 0 = 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_polyInt]
  simp

@[simp] theorem derivative_polyInt (p : Polynomial A) : (polyInt p).derivative = p := by
  ext n
  rw [Polynomial.coeff_derivative, coeff_polyInt]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  have h1 : algebraMap ℚ A (((n + 1 : ℕ) : ℚ)⁻¹) * ((n + 1 : ℕ) : A) = 1 := by
    rw [show ((n + 1 : ℕ) : A) = algebraMap ℚ A ((n + 1 : ℕ) : ℚ) by push_cast; rfl,
      ← map_mul, inv_mul_cancel₀ (by positivity : ((n + 1 : ℕ) : ℚ) ≠ 0), map_one]
  calc
    algebraMap ℚ A (((n + 1 : ℕ) : ℚ)⁻¹) * p.coeff n * ((n : A) + 1)
      = (algebraMap ℚ A (((n + 1 : ℕ) : ℚ)⁻¹) * ((n + 1 : ℕ) : A)) * p.coeff n := by
        push_cast; ring
    _ = p.coeff n := by rw [h1, one_mul]

theorem polyInt_derivative (p : Polynomial A) :
    polyInt p.derivative = p - Polynomial.C (p.eval 0) := by
  ext n
  rw [coeff_polyInt, Polynomial.coeff_sub, Polynomial.coeff_C]
  cases n with
  | zero =>
    simp [Polynomial.coeff_zero_eq_eval_zero]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Polynomial.coeff_derivative,
      sub_zero]
    have h1 : algebraMap ℚ A (((k + 1 : ℕ) : ℚ)⁻¹) * ((k + 1 : ℕ) : A) = 1 := by
      rw [show ((k + 1 : ℕ) : A) = algebraMap ℚ A ((k + 1 : ℕ) : ℚ) by push_cast; rfl,
        ← map_mul, inv_mul_cancel₀ (by positivity : ((k + 1 : ℕ) : ℚ) ≠ 0), map_one]
    calc
      algebraMap ℚ A (((k + 1 : ℕ) : ℚ)⁻¹) * (p.coeff (k + 1) * ((k : A) + 1))
        = (algebraMap ℚ A (((k + 1 : ℕ) : ℚ)⁻¹) * ((k + 1 : ℕ) : A)) * p.coeff (k + 1) := by
          push_cast; ring
      _ = p.coeff (k + 1) := by rw [h1, one_mul]

theorem eq_C_of_derivative_eq_zero {p : Polynomial A} (hp : p.derivative = 0) :
    p = Polynomial.C (p.eval 0) := by
  have h := polyInt_derivative p
  rw [hp, polyInt_zero] at h
  exact sub_eq_zero.mp h.symm

/-- Formal definite integral `∫_a^b p(t) dt := (polyInt p)(b) - (polyInt p)(a)`. -/
noncomputable def defInt (p : Polynomial A) (a b : A) : A :=
  (polyInt p).eval b - (polyInt p).eval a

@[simp] theorem defInt_zero (a b : A) : defInt (0 : Polynomial A) a b = 0 := by
  simp [defInt]

theorem defInt_add (p q : Polynomial A) (a b : A) :
    defInt (p + q) a b = defInt p a b + defInt q a b := by
  simp only [defInt, polyInt_add, Polynomial.eval_add]; ring

theorem defInt_neg (p : Polynomial A) (a b : A) :
    defInt (-p) a b = -defInt p a b := by
  simp only [defInt, polyInt_neg, Polynomial.eval_neg]; ring

theorem defInt_sub (p q : Polynomial A) (a b : A) :
    defInt (p - q) a b = defInt p a b - defInt q a b := by
  simp only [defInt, polyInt_sub, Polynomial.eval_sub]; ring

theorem defInt_C_mul (c : A) (p : Polynomial A) (a b : A) :
    defInt (Polynomial.C c * p) a b = c * defInt p a b := by
  simp only [defInt, polyInt_C_mul, Polynomial.eval_mul, Polynomial.eval_C]; ring

theorem defInt_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial A) (a b : A) :
    defInt (∑ i ∈ s, f i) a b = ∑ i ∈ s, defInt (f i) a b := by
  simp only [defInt, polyInt_sum]
  have hb : (∑ i ∈ s, polyInt (f i)).eval b = ∑ i ∈ s, (polyInt (f i)).eval b :=
    map_sum (Polynomial.evalRingHom b) (fun i => polyInt (f i)) s
  have ha : (∑ i ∈ s, polyInt (f i)).eval a = ∑ i ∈ s, (polyInt (f i)).eval a :=
    map_sum (Polynomial.evalRingHom a) (fun i => polyInt (f i)) s
  rw [hb, ha, Finset.sum_sub_distrib]

theorem defInt_derivative (p : Polynomial A) (a b : A) :
    defInt p.derivative a b = p.eval b - p.eval a := by
  simp only [defInt, polyInt_derivative, Polynomial.eval_sub, Polynomial.eval_C]; ring

theorem defInt_self (p : Polynomial A) (a : A) : defInt p a a = 0 :=
  sub_self _

theorem defInt_swap (p : Polynomial A) (a b : A) : defInt p a b = -defInt p b a := by
  simp only [defInt]; ring

theorem defInt_split (p : Polynomial A) (a b c : A) :
    defInt p a b + defInt p b c = defInt p a c := by
  simp only [defInt]; ring

theorem defInt_X_pow (k : ℕ) (a b : A) :
    defInt (Polynomial.X ^ k) a b =
      algebraMap ℚ A ((k + 1 : ℚ)⁻¹) * (b ^ (k + 1) - a ^ (k + 1)) := by
  have h := polyInt_monomial (A := A) k 1
  simp only [map_one, one_mul, mul_one] at h
  simp only [defInt, h, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  ring

/-- Affine substitution rule: `c · ∫_a^b p(c t + d) dt = ∫_{ca+d}^{cb+d} p(u) du`. -/
theorem defInt_comp_affine (p : Polynomial A) (c d a b : A) :
    c * defInt (p.comp (Polynomial.C c * Polynomial.X + Polynomial.C d)) a b =
      defInt p (c * a + d) (c * b + d) := by
  let q : Polynomial A := (polyInt p).comp (Polynomial.C c * Polynomial.X + Polynomial.C d)
  have hq : q.derivative =
      Polynomial.C c * (p.comp (Polynomial.C c * Polynomial.X + Polynomial.C d)) := by
    rw [Polynomial.derivative_comp, derivative_polyInt]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, Polynomial.derivative_X, mul_one, zero_add, add_zero]
  have h := defInt_derivative q a b
  rw [hq, defInt_C_mul] at h
  simpa only [q, defInt, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X] using h

theorem defInt_comp_shift (p : Polynomial A) (d a b : A) :
    defInt (p.comp (Polynomial.X + Polynomial.C d)) a b = defInt p (a + d) (b + d) := by
  have h := defInt_comp_affine p 1 d a b
  simpa using h

theorem defInt_comp_neg_shift (p : Polynomial A) (d a b : A) :
    defInt (p.comp (Polynomial.C d - Polynomial.X)) a b = defInt p (d - b) (d - a) := by
  have h := defInt_comp_affine p (-1) d a b
  have hlin : Polynomial.C (-1 : A) * Polynomial.X + Polynomial.C d =
      Polynomial.C d - Polynomial.X := by
    simp [sub_eq_add_neg, add_comm]
  rw [hlin] at h
  have hneg : -defInt (p.comp (Polynomial.C d - Polynomial.X)) a b =
      defInt p (d - a) (d - b) := by
    simpa [sub_eq_add_neg, add_comm] using h
  rw [defInt_swap p (d - b) (d - a), ← hneg, neg_neg]

/-- Integration by parts for formal polynomial definite integrals. -/
theorem defInt_by_parts (p q : Polynomial A) (a b : A) :
    defInt (p * q.derivative) a b =
      p.eval b * q.eval b - p.eval a * q.eval a - defInt (p.derivative * q) a b := by
  have h := defInt_derivative (p * q) a b
  rw [Polynomial.derivative_mul, defInt_add, Polynomial.eval_mul, Polynomial.eval_mul] at h
  exact eq_sub_of_add_eq' h

/-- Formal Beta integral: `∫₀ˣ tᵐ (t - x)ⁿ dt = (-1)ⁿ m! n! / (m + n + 1)! · xᵐ⁺ⁿ⁺¹`. -/
theorem defInt_pow_mul_sub_pow (m n : ℕ) (x : A) :
    defInt (Polynomial.X ^ m * (Polynomial.X - Polynomial.C x) ^ n) 0 x =
      algebraMap ℚ A
        ((-1 : ℚ) ^ n * ((m.factorial * n.factorial : ℕ) : ℚ) /
          (((m + n + 1).factorial : ℕ) : ℚ)) *
      x ^ (m + n + 1) := by
  induction n generalizing m with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, add_zero, one_mul,
      defInt_X_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
    congr 1
    apply congrArg (algebraMap ℚ A)
    have hm : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [Nat.factorial_succ]
    push_cast
    field_simp [hm]
  | succ n ih =>
    let q : Polynomial A :=
      Polynomial.C (algebraMap ℚ A ((m + 1 : ℚ)⁻¹)) * Polynomial.X ^ (m + 1)
    have hq_deriv : q.derivative = Polynomial.X ^ m := by
      simp only [q, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.derivative_X_pow]
      have h1 : algebraMap ℚ A ((m + 1 : ℚ)⁻¹) * ((m + 1 : ℕ) : A) = 1 := by
        rw [show ((m + 1 : ℕ) : A) = algebraMap ℚ A (m + 1 : ℚ) by push_cast; rfl,
          ← map_mul, inv_mul_cancel₀ (by positivity : (m + 1 : ℚ) ≠ 0), map_one]
      calc
        Polynomial.C (algebraMap ℚ A ((m + 1 : ℚ)⁻¹)) *
            (Polynomial.C ((m + 1 : ℕ) : A) * Polynomial.X ^ m)
          = Polynomial.C (algebraMap ℚ A ((m + 1 : ℚ)⁻¹) * ((m + 1 : ℕ) : A)) *
              Polynomial.X ^ m := by rw [← mul_assoc, ← map_mul]
        _ = Polynomial.X ^ m := by rw [h1, map_one, one_mul]
    have hparts := defInt_by_parts ((Polynomial.X - Polynomial.C x) ^ (n + 1)) q 0 x
    rw [hq_deriv, mul_comm ((Polynomial.X - Polynomial.C x) ^ (n + 1))] at hparts
    have hb : ((Polynomial.X - Polynomial.C x) ^ (n + 1)).eval x = 0 := by
      simp [zero_pow (Nat.succ_ne_zero n)]
    have ha : q.eval 0 = 0 := by
      simp [q, zero_pow (Nat.succ_ne_zero m)]
    rw [hb, ha, zero_mul, mul_zero, sub_zero, zero_sub] at hparts
    have hp_deriv : ((Polynomial.X - Polynomial.C x) ^ (n + 1)).derivative =
        Polynomial.C ((n + 1 : ℕ) : A) * (Polynomial.X - Polynomial.C x) ^ n := by
      rw [Polynomial.derivative_pow]
      simp [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C]
    rw [hp_deriv] at hparts
    have hprod :
        Polynomial.C ((n + 1 : ℕ) : A) * (Polynomial.X - Polynomial.C x) ^ n * q =
        Polynomial.C (algebraMap ℚ A (((n + 1 : ℚ) / (m + 1 : ℚ)))) *
          (Polynomial.X ^ (m + 1) * (Polynomial.X - Polynomial.C x) ^ n) := by
      simp only [q]
      rw [show ((n + 1 : ℕ) : A) = algebraMap ℚ A (n + 1 : ℚ) by push_cast; rfl,
        div_eq_mul_inv, map_mul, map_mul]
      ring
    rw [hprod, defInt_C_mul, ih (m + 1)] at hparts
    rw [hparts]
    have hexp : m + 1 + n + 1 = m + (n + 1) + 1 := by omega
    rw [hexp, ← mul_assoc, ← neg_mul, ← map_mul, ← map_neg]
    congr 1
    apply congrArg (algebraMap ℚ A)
    have hm1 : (m + 1 : ℚ) ≠ 0 := by positivity
    rw [Nat.factorial_succ m, Nat.factorial_succ n]
    push_cast
    field_simp [hm1]
    ring

omit [Algebra ℚ A] in
/-- Apply an additive map coefficientwise to a univariate polynomial. -/
noncomputable def polyMapAdd (f : A →+ A) (p : Polynomial A) : Polynomial A :=
  ∑ i ∈ p.support, Polynomial.C (f (p.coeff i)) * Polynomial.X ^ i

omit [Algebra ℚ A] in
theorem coeff_polyMapAdd (f : A →+ A) (p : Polynomial A) (n : ℕ) :
    (polyMapAdd f p).coeff n = f (p.coeff n) := by
  classical
  have hsum : (polyMapAdd f p).coeff n =
      ∑ i ∈ p.support, (Polynomial.C (f (p.coeff i)) * Polynomial.X ^ i).coeff n := by
    simp [polyMapAdd]
  rw [hsum]
  have hterm : ∀ i ∈ p.support,
      (Polynomial.C (f (p.coeff i)) * Polynomial.X ^ i).coeff n =
        if i = n then f (p.coeff i) else 0 := by
    intro i _
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h1 h2 h2
    · subst h2; rfl
    · omega
    · omega
    · rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hn : n ∈ p.support
  · simp [hn]
  · have hn0 : p.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
    simp [hn, hn0]

omit [Algebra ℚ A] in
@[simp] theorem polyMapAdd_zero (f : A →+ A) : polyMapAdd f 0 = 0 := by
  ext n; simp [coeff_polyMapAdd]

omit [Algebra ℚ A] in
theorem polyMapAdd_add (f : A →+ A) (p q : Polynomial A) :
    polyMapAdd f (p + q) = polyMapAdd f p + polyMapAdd f q := by
  ext n; simp [coeff_polyMapAdd]

omit [Algebra ℚ A] in
theorem polyMapAdd_neg (f : A →+ A) (p : Polynomial A) :
    polyMapAdd f (-p) = -polyMapAdd f p := by
  ext n; simp [coeff_polyMapAdd]

omit [Algebra ℚ A] in
theorem polyMapAdd_sub (f : A →+ A) (p q : Polynomial A) :
    polyMapAdd f (p - q) = polyMapAdd f p - polyMapAdd f q := by
  ext n; simp [coeff_polyMapAdd]

omit [Algebra ℚ A] in
theorem polyMapAdd_C_mul_X_pow (f : A →+ A) (c : A) (k : ℕ) :
    polyMapAdd f (Polynomial.C c * Polynomial.X ^ k) =
      Polynomial.C (f c) * Polynomial.X ^ k := by
  ext n
  rw [coeff_polyMapAdd, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
  split_ifs
  · rfl
  · exact map_zero f

/-- If `δ` is a `ℚ`-derivation on `A`, then `polyMapAdd δ.toAddMonoidHom` satisfies the Leibniz
rule on `Polynomial A`. -/
theorem polyMapAdd_derivation_mul (δ : Derivation ℚ A A) (p q : Polynomial A) :
    polyMapAdd δ.toAddMonoidHom (p * q) =
      polyMapAdd δ.toAddMonoidHom p * q + p * polyMapAdd δ.toAddMonoidHom q := by
  ext n
  rw [coeff_polyMapAdd, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul,
    Polynomial.coeff_mul, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij _ => ?_
  simp only [coeff_polyMapAdd]
  change δ (p.coeff ij.1 * q.coeff ij.2) =
    δ (p.coeff ij.1) * q.coeff ij.2 + p.coeff ij.1 * δ (q.coeff ij.2)
  rw [δ.leibniz]
  simp [smul_eq_mul, add_comm, mul_comm]

theorem polyMapAdd_derivation_pow (δ : Derivation ℚ A A) (p : Polynomial A) (k : ℕ) :
    polyMapAdd δ.toAddMonoidHom (p ^ k) =
      Polynomial.C (k : A) * p ^ (k - 1) * polyMapAdd δ.toAddMonoidHom p := by
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, map_zero, zero_mul]
    ext n
    rw [coeff_polyMapAdd, Polynomial.coeff_one, Polynomial.coeff_zero]
    split_ifs
    · exact δ.map_one_eq_zero
    · exact map_zero δ
  | succ k ih =>
    rw [pow_succ, polyMapAdd_derivation_mul, ih]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one]
      ring

/-- **Formal derivation Leibniz rule** for `defInt`: for any `ℚ`-derivation `δ` on `A`,
`δ (∫_α^β E(s) ds) = E(β) · δ(β) - E(α) · δ(α) + ∫_α^β (δ E)(s) ds`. -/
theorem derivation_defInt (δ : Derivation ℚ A A) (E : Polynomial A) (α β : A) :
    δ (defInt E α β) =
      E.eval β * δ β - E.eval α * δ α + defInt (polyMapAdd δ.toAddMonoidHom E) α β := by
  induction E using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [defInt_add, map_add, ihp, ihq, polyMapAdd_add, defInt_add, Polynomial.eval_add,
      Polynomial.eval_add]
    ring
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, defInt_C_mul, defInt_X_pow, polyMapAdd_C_mul_X_pow,
      defInt_C_mul, defInt_X_pow]
    have hδq : ∀ (q : ℚ) (x : A), δ (algebraMap ℚ A q * x) = algebraMap ℚ A q * δ x := by
      intro q x
      rw [← Algebra.smul_def, δ.map_smul, Algebra.smul_def]
    have hδpow : ∀ (x : A), δ (x ^ (k + 1)) = ((k + 1 : ℕ) : A) * x ^ k * δ x := by
      intro x
      rw [Derivation.leibniz_pow]
      simp only [smul_eq_mul, Nat.add_sub_cancel]
      push_cast
      ring
    have hcancel : algebraMap ℚ A ((k + 1 : ℚ)⁻¹) * ((k + 1 : ℕ) : A) = 1 := by
      rw [show ((k + 1 : ℕ) : A) = algebraMap ℚ A (k + 1 : ℚ) by push_cast; rfl,
        ← map_mul, inv_mul_cancel₀ (by positivity : (k + 1 : ℚ) ≠ 0), map_one]
    have hleib := δ.leibniz c (algebraMap ℚ A ((k + 1 : ℚ)⁻¹) * (β ^ (k + 1) - α ^ (k + 1)))
    simp only [smul_eq_mul] at hleib
    rw [hleib, hδq, map_sub, hδpow β, hδpow α]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    change c * (algebraMap ℚ A ((k + 1 : ℚ)⁻¹) *
          (((k + 1 : ℕ) : A) * β ^ k * δ β - ((k + 1 : ℕ) : A) * α ^ k * δ α)) +
        (algebraMap ℚ A ((k + 1 : ℚ)⁻¹) * (β ^ (k + 1) - α ^ (k + 1))) * δ c =
      c * β ^ k * δ β - c * α ^ k * δ α +
        δ c * (algebraMap ℚ A ((k + 1 : ℚ)⁻¹) * (β ^ (k + 1) - α ^ (k + 1)))
    have htermB :
        c * (algebraMap ℚ A ((k + 1 : ℚ)⁻¹) * (((k + 1 : ℕ) : A) * β ^ k * δ β)) =
        c * β ^ k * δ β := by
      calc
        c * (algebraMap ℚ A ((k + 1 : ℚ)⁻¹) * (((k + 1 : ℕ) : A) * β ^ k * δ β))
          = c * ((algebraMap ℚ A ((k + 1 : ℚ)⁻¹) * ((k + 1 : ℕ) : A)) * (β ^ k * δ β)) := by
            ring
        _ = c * β ^ k * δ β := by rw [hcancel, one_mul]; ring
    have htermA :
        c * (algebraMap ℚ A ((k + 1 : ℚ)⁻¹) * (((k + 1 : ℕ) : A) * α ^ k * δ α)) =
        c * α ^ k * δ α := by
      calc
        c * (algebraMap ℚ A ((k + 1 : ℚ)⁻¹) * (((k + 1 : ℕ) : A) * α ^ k * δ α))
          = c * ((algebraMap ℚ A ((k + 1 : ℚ)⁻¹) * ((k + 1 : ℕ) : A)) * (α ^ k * δ α)) := by
            ring
        _ = c * α ^ k * δ α := by rw [hcancel, one_mul]; ring
    rw [mul_sub, mul_sub, htermB, htermA]
    ring

/-- Univariate polynomial differentiation viewed as a `ℚ`-derivation on `Polynomial A`. -/
noncomputable def polyDerivDerivation : Derivation ℚ (Polynomial A) (Polynomial A) where
  toLinearMap :=
    { toFun := Polynomial.derivative
      map_add' := fun _ _ => Polynomial.derivative_add
      map_smul' := fun q p => by
        change Polynomial.derivative (q • p) = q • Polynomial.derivative p
        rw [Algebra.smul_def, Algebra.smul_def]
        have hC : algebraMap ℚ (Polynomial A) q = Polynomial.C (algebraMap ℚ A q) := rfl
        rw [hC, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add] }
  map_one_eq_zero' := Polynomial.derivative_one
  leibniz' p q := by
    change Polynomial.derivative (p * q) = p • Polynomial.derivative q + q • Polynomial.derivative p
    rw [Polynomial.derivative_mul]
    simp [smul_eq_mul, add_comm, mul_comm]

/-- **Formal Leibniz integral rule** for parameter-dependent univariate polynomials:
`(∫_{α(t)}^{β(t)} G(s, t) ds)' = G(β(t), t) β'(t) - G(α(t), t) α'(t) + ∫_{α(t)}^{β(t)} ∂_t G ds`. -/
theorem derivative_defInt (G : Polynomial (Polynomial A)) (α β : Polynomial A) :
    (defInt G α β).derivative =
      G.eval β * β.derivative - G.eval α * α.derivative +
        defInt (polyMapAdd (polyDerivDerivation (A := A)).toAddMonoidHom G) α β :=
  derivation_defInt (polyDerivDerivation (A := A)) G α β

/-- `defInt` commutes with `ℚ`-algebra homomorphisms. -/
theorem map_defInt {B : Type*} [CommRing B] [Algebra ℚ B] (φ : A →ₐ[ℚ] B)
    (p : Polynomial A) (a b : A) :
    φ (defInt p a b) = defInt (p.map φ.toRingHom) (φ a) (φ b) := by
  have hpoly : (polyInt p).map φ.toRingHom = polyInt (p.map φ.toRingHom) := by
    ext n
    rw [Polynomial.coeff_map, coeff_polyInt, coeff_polyInt]
    split_ifs
    · simp
    · rw [map_mul, Polynomial.coeff_map]
      exact congrArg (· * φ (p.coeff (n - 1))) (φ.commutes _)
  rw [defInt, defInt, map_sub, ← hpoly]
  have hev : ∀ x : A, φ ((polyInt p).eval x) = ((polyInt p).map φ.toRingHom).eval (φ x) := by
    intro x
    simpa [Polynomial.eval_map] using
      Polynomial.hom_eval₂ (polyInt p) (RingHom.id A) φ.toRingHom x
  rw [hev b, hev a]

/-- Denominator preservation for `polyInt`: if `p` has degree `< N` and coefficients in
`DenomLe N`, then `polyInt p` also has coefficients in `DenomLe N`. -/
theorem coeffsInDenomLe_polyInt {σ : Type*} {N : ℕ} (p : Polynomial (MvPolynomial σ ℚ))
    (hdeg : ∀ k ∈ p.support, k + 1 ≤ N)
    (hcoeff : ∀ k, CoeffsInDenomLe N (p.coeff k)) :
    ∀ n, CoeffsInDenomLe N ((polyInt p).coeff n) := by
  intro n
  rw [coeff_polyInt]
  split_ifs with hn
  · exact coeffsInDenomLe_zero N
  · by_cases hmem : n - 1 ∈ p.support
    · have hle : n ≤ N := by
        have := hdeg (n - 1) hmem
        omega
      have hinv : ((n : ℚ)⁻¹) ∈ DenomLe N := natCast_inv_mem_denomLe hle
      rw [← Algebra.smul_def]
      exact coeffsInDenomLe_smul hinv (hcoeff (n - 1))
    · have h0 : p.coeff (n - 1) = 0 := Polynomial.notMem_support_iff.mp hmem
      rw [h0, mul_zero]
      exact coeffsInDenomLe_zero N

end FormalIntegration

end Papers.arxiv_2609_18692
