module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilia Pirashvili, "n-ary elliptic groups,
   rings, and primes in arithmetic progressions", arXiv:2605.16974,
   https://arxiv.org/abs/2605.16974. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16974.StandardRing
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Arithmetic in `NEll n ℤ`, `∘ₙ`-Irreducibles, and Primes in Arithmetic Progressions

This module formalizes Sections 6 and 7 (`sec:arith_Z`, `sec:dirichlet`) of Ilia Pirashvili's
preprint `arXiv:2605.16974`:

- **Section 6.1 (`lem:units`, `cor:sharp`)**: Units in `NEll n ℤ` (`isCircUnit_int_iff`,
  `abs_sigmaVal_eq_one_iff_int`, `sigmaVal_ne_neg_one_int`), cancellativity
  (`isNaryCancellative_int`) and ACCP (`satisfiesACCP_int`), and nonemptiness of
  `liftIdeal n (Ideal.span {(q : ℤ)})` iff `q ∤ n + 1` (`liftIdeal_int_nonempty_iff_not_dvd`,
  from Sections 4.6 and 8.1).
- **Section 6.2 (`prop:prime_iff`, `pro:irred=prime`, `ex:main_counter_example`)**: `∘ₙ`-primes vs
  classical primes `|Σₙ(p)|` with `|Σₙ(p)| ≡ ±1 [MOD n + 1]` (`isNaryPrime_int_iff`,
  `isNaryPrime_int_spec`), non-prime irreducible counterexample `-1 ∈ NEll 4 ℤ`
  (`four_neg_one_isNaryIrreducible_not_isNaryPrime`, `not_exists_prime_prod_four_neg_one`),
  equivalence between `∘ₙ`-irreducibles and `∘ₙ`-primes iff `(ZMod (n + 1))ˣ ≅ {±1}` iff
  `n ∈ {2, 3, 5}` (`isNaryIrreducible_iff_isNaryPrime_iff`), and UFM criterion
  (`hasUniqueNaryFactorization_iff`, also related to Section 8.3).
- **Section 7.1 (`thm:euclid_irred`)**: Euclid-style elementary proof of factorization into and
  infinitude of `∘ₙ`-irreducibles in `NEll n ℤ` (`exists_irred_prod_int`,
  `infinite_isNaryIrreducible_int`), plus elementary infinitude of primes `q ≢ 1 [MOD n + 1]`
  (`exists_prime_gt_and_not_modEq_one`) and `q ≡ n [MOD n + 1]` for `n ∈ {2, 3, 5}`.
- **Section 7.2 (`thm:main`)**: Elementary equivalence between infinitely many `∘ₙ`-primes in
  `NEll n ℤ` and Dirichlet's theorem for `±1 + (n + 1)ℤ`
  (`infinite_isNaryPrime_iff_dirichlet_pm_one`), plus unconditional infinitude via Dirichlet
  (`infinite_isNaryPrime_pos_int`, `infinite_isNaryPrime_neg_int`, `infinite_isNaryPrime_int`).
-/

@[expose] public section

namespace Papers.arxiv_2605_16974

open NaryEllipticGroup NaryEllipticRing NEll

namespace IntArithmetic

/-! ### Units, Cancellativity, Factorization, and Primes in `NEll n ℤ` -/

/-- For `n ≥ 2`, the only `∘ₙ`-unit in `NEll n ℤ` is `0` (i.e. `NaryEllipticRing.one n`), because
`1 - (n + 1) * u = ±1` forces `u = 0` when `n + 1 ≥ 3`. Thus `(NEll n ℤ, ∘ₙ, 0)` is sharp. -/
theorem isCircUnit_int_iff {n : ℕ} [hn : Fact (2 ≤ n)] (u : NEll n ℤ) :
    IsCircUnit n u ↔ u = ⟨0⟩ := by
  rw [isCircUnit_iff_isUnit_sigmaVal, Int.isUnit_iff]
  constructor
  · rintro (h | h)
    · apply ext
      have h0 : ((n + 1 : ℕ) : ℤ) * u.val = 0 := by
        simp only [sigmaVal] at h
        linarith
      have hn0 : ((n + 1 : ℕ) : ℤ) ≠ 0 := by positivity
      exact (mul_eq_zero.mp h0).resolve_left hn0
    · exfalso
      have h2 : ((n + 1 : ℕ) : ℤ) * u.val = 2 := by
        simp only [sigmaVal] at h
        linarith
      have h3 : (3 : ℤ) ≤ ((n + 1 : ℕ) : ℤ) := by
        have := hn.out
        omega
      have hdvd : ((n + 1 : ℕ) : ℤ) ∣ 2 := ⟨u.val, h2.symm⟩
      have hle : ((n + 1 : ℕ) : ℤ) ≤ 2 := Int.le_of_dvd (by decide) hdvd
      omega
  · rintro rfl
    left
    exact sigmaVal_zero n

/-- Equivalently, `|Σₙ(a)| = 1` iff `a = ⟨0⟩`. -/
theorem abs_sigmaVal_eq_one_iff_int {n : ℕ} [Fact (2 ≤ n)] (a : NEll n ℤ) :
    |sigmaVal n a| = 1 ↔ a = ⟨0⟩ := by
  rw [← isCircUnit_int_iff a, isCircUnit_iff_isUnit_sigmaVal, Int.isUnit_iff]
  exact abs_eq (by decide)

/-- In particular, `Σₙ(a) ≠ -1` for every `a : NEll n ℤ` (`n ≥ 2`). -/
theorem sigmaVal_ne_neg_one_int {n : ℕ} [Fact (2 ≤ n)] (a : NEll n ℤ) :
    sigmaVal n a ≠ -1 := by
  intro h
  have h1 : |sigmaVal n a| = 1 := by rw [h]; decide
  have ha0 := (abs_sigmaVal_eq_one_iff_int a).mp h1
  rw [ha0, sigmaVal_zero] at h
  omega

/-- For `n ≥ 2`, no element of `NEll n ℤ` has norm `0` (`Σₙ(a) ≠ 0`). -/
theorem sigmaVal_ne_zero_int {n : ℕ} [hn : Fact (2 ≤ n)] (a : NEll n ℤ) : sigmaVal n a ≠ 0 := by
  intro h
  have hmul : ((n + 1 : ℕ) : ℤ) * a.val = 1 := by
    simp only [sigmaVal] at h
    linarith
  have hdvd : ((n + 1 : ℕ) : ℤ) ∣ 1 := ⟨a.val, hmul.symm⟩
  have hle : ((n + 1 : ℕ) : ℤ) ≤ 1 := Int.le_of_dvd (by decide) hdvd
  have := hn.out
  omega

theorem not_isAbsorbing_int {n : ℕ} [Fact (2 ≤ n)] (a : NEll n ℤ) : ¬ IsAbsorbing n a := by
  rw [← sigmaVal_eq_zero_iff_isAbsorbing]
  exact sigmaVal_ne_zero_int a

/-- `NEll n ℤ` is `∘ₙ`-cancellative for every `n ≥ 2`. -/
theorem isNaryCancellative_int (n : ℕ) [Fact (2 ≤ n)] :
    IsNaryCancellative n (NEll n ℤ) := by
  rw [isNaryCancellative_iff]
  intro a b _ ha hmul
  exact (mul_eq_zero.mp hmul).resolve_right ha

/-- `NEll n ℤ` satisfies ACCP on principal ideals (via the well-foundedness of
`|Σₙ(·)|`). -/
theorem satisfiesACCP_int (n : ℕ) [Fact (2 ≤ n)] :
    SatisfiesACCP n (NEll n ℤ) := by
  have hwf : WellFounded (fun a b : NEll n ℤ ↦
      (sigmaVal n a).natAbs < (sigmaVal n b).natAbs) :=
    InvImage.wf (fun a : NEll n ℤ ↦ (sigmaVal n a).natAbs) Nat.lt_wfRel.wf
  refine Subrelation.wf (r := fun a b : NEll n ℤ ↦
      (sigmaVal n a).natAbs < (sigmaVal n b).natAbs) ?_ hwf
  intro a b hlt
  have hle : NaryEllipticIdeal.principal n b ≤ NaryEllipticIdeal.principal n a := hlt.le
  have hne : NaryEllipticIdeal.principal n b ≠ NaryEllipticIdeal.principal n a := hlt.ne
  rw [NaryEllipticIdeal.principal_le_iff, circDvd_iff_sigmaVal_dvd] at hle
  rcases hle with ⟨k, hk⟩
  have ha0 : sigmaVal n a ≠ 0 := sigmaVal_ne_zero_int a
  have hb0 : sigmaVal n b ≠ 0 := sigmaVal_ne_zero_int b
  have hk0 : k ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hk; exact hb0 hk
  have hk_not_unit : ¬ IsUnit k := by
    intro hku
    apply hne
    apply le_antisymm hlt.le
    rw [NaryEllipticIdeal.principal_le_iff, circDvd_iff_sigmaVal_dvd]
    rcases hku with ⟨ku, hku_eq⟩
    refine ⟨(ku⁻¹ : ℤˣ), ?_⟩
    calc
      sigmaVal n a = sigmaVal n a * ((ku : ℤ) * (ku⁻¹ : ℤˣ)) := by
        rw [Units.mul_inv, mul_one]
      _ = (sigmaVal n a * k) * (ku⁻¹ : ℤˣ) := by rw [hku_eq]; ring
      _ = sigmaVal n b * (ku⁻¹ : ℤˣ) := by rw [← hk]
  have hk_gt : 1 < k.natAbs := by
    have hk_ne1 : k.natAbs ≠ 1 := fun h1 ↦ hk_not_unit (Int.isUnit_iff_natAbs_eq.mpr h1)
    have hk_ne0 : k.natAbs ≠ 0 := Int.natAbs_eq_zero.not.mpr hk0
    omega
  have hk_abs : (sigmaVal n b).natAbs = (sigmaVal n a).natAbs * k.natAbs := by
    rw [hk, Int.natAbs_mul]
  have ha_pos : 0 < (sigmaVal n a).natAbs := Int.natAbs_pos.mpr ha0
  nlinarith

/-- For `n ≥ 2` and `p : NEll n ℤ`, `p` is `∘ₙ`-prime in `NEll n ℤ` iff `|Σₙ(p)|` is prime
in `ℕ`. -/
theorem isNaryPrime_int_iff {n : ℕ} [hn : Fact (2 ≤ n)] (p : NEll n ℤ) :
    IsNaryPrime n p ↔ Nat.Prime (sigmaVal n p).natAbs := by
  have hnonunit : ¬ IsUnit ((n + 1 : ℕ) : ℤ) := by
    rw [Int.isUnit_iff]
    have := hn.out
    omega
  rw [isNaryPrime_iff_irreducible_sigmaVal hnonunit p, ← Int.prime_iff_natAbs_prime,
    ← UniqueFactorizationMonoid.irreducible_iff_prime]

/-- Every element `a : NEll n ℤ` satisfies `|Σₙ(a)| ≡ ±1 [MOD n + 1]`. -/
theorem abs_sigmaVal_modEq_pm_one {n : ℕ} (a : NEll n ℤ) :
    (sigmaVal n a).natAbs ≡ 1 [MOD (n + 1)] ∨ (sigmaVal n a).natAbs ≡ n [MOD (n + 1)] := by
  have hsig_z : ((sigmaVal n a : ℤ) : ZMod (n + 1)) = 1 := by simp [sigmaVal]
  rcases Int.natAbs_eq (sigmaVal n a) with h | h
  · left
    have hcast : ((sigmaVal n a).natAbs : ZMod (n + 1)) = ((1 : ℕ) : ZMod (n + 1)) := by
      have : (((sigmaVal n a).natAbs : ℕ) : ℤ) = sigmaVal n a := h.symm
      simpa [hsig_z] using congrArg (Int.cast : ℤ → ZMod (n + 1)) this
    exact (ZMod.natCast_eq_natCast_iff _ 1 (n + 1)).mp hcast
  · right
    have h0 : ((n + 1 : ℕ) : ZMod (n + 1)) = 0 := ZMod.natCast_self (n + 1)
    have hneg1 : (-1 : ZMod (n + 1)) = (n : ZMod (n + 1)) := by
      have hadd : (n : ZMod (n + 1)) + 1 = 0 := by exact_mod_cast h0
      exact (eq_neg_of_add_eq_zero_left hadd).symm
    have hcast : ((sigmaVal n a).natAbs : ZMod (n + 1)) = ((n : ℕ) : ZMod (n + 1)) := by
      have : (((sigmaVal n a).natAbs : ℕ) : ℤ) = -sigmaVal n a := by linarith
      simpa [hsig_z, hneg1] using congrArg (Int.cast : ℤ → ZMod (n + 1)) this
    exact (ZMod.natCast_eq_natCast_iff _ n (n + 1)).mp hcast

/-- Complete primality criterion in `NEll n ℤ`: `p` is `∘ₙ`-prime iff `|Σₙ(p)|` is prime and
`|Σₙ(p)| ≡ ±1 [MOD n + 1]`. -/
theorem isNaryPrime_int_spec {n : ℕ} [Fact (2 ≤ n)] (p : NEll n ℤ) :
    IsNaryPrime n p ↔
      Nat.Prime (sigmaVal n p).natAbs ∧
        ((sigmaVal n p).natAbs ≡ 1 [MOD (n + 1)] ∨
          (sigmaVal n p).natAbs ≡ n [MOD (n + 1)]) := by
  rw [isNaryPrime_int_iff]
  exact ⟨fun hp ↦ ⟨hp, abs_sigmaVal_modEq_pm_one p⟩, fun h ↦ h.1⟩

/-- Every integer prime `q ≡ 1 [MOD n + 1]` yields a `∘ₙ`-prime `-(q - 1) / (n + 1)`, and every
integer prime `q` with `n + 1 ∣ q + 1` yields `(q + 1) / (n + 1)`. -/
theorem isNaryPrime_of_nat_prime_mod_one {n q : ℕ} [Fact (2 ≤ n)] (hq : q.Prime)
    (hmod : q ≡ 1 [MOD (n + 1)]) :
    IsNaryPrime n (⟨-((q - 1 : ℤ) / (n + 1 : ℤ))⟩ : NEll n ℤ) := by
  rw [isNaryPrime_int_iff]
  have hdvd : (n + 1 : ℤ) ∣ (q : ℤ) - 1 := by
    rw [← Int.modEq_iff_dvd]
    exact (Int.natCast_modEq_iff.mpr hmod).symm
  have hsig : sigmaVal n (⟨-((q - 1 : ℤ) / (n + 1 : ℤ))⟩ : NEll n ℤ) = q := by
    simp only [sigmaVal, mul_neg, sub_neg_eq_add]
    have hmul := Int.mul_ediv_cancel' hdvd
    have : ((n + 1 : ℕ) : ℤ) * ((q - 1 : ℤ) / (n + 1 : ℤ)) = q - 1 := by
      simpa [Nat.cast_add, Nat.cast_one] using hmul
    linarith
  rw [hsig]
  simpa using hq

theorem isNaryPrime_of_nat_prime_mod_neg_one {n q : ℕ} [Fact (2 ≤ n)] (hq : q.Prime)
    (hdvd : (n + 1 : ℤ) ∣ (q : ℤ) + 1) :
    IsNaryPrime n (⟨((q + 1 : ℤ) / (n + 1 : ℤ))⟩ : NEll n ℤ) := by
  rw [isNaryPrime_int_iff]
  have hsig : sigmaVal n (⟨((q + 1 : ℤ) / (n + 1 : ℤ))⟩ : NEll n ℤ) = -(q : ℤ) := by
    simp only [sigmaVal]
    have hmul := Int.mul_ediv_cancel' hdvd
    have : ((n + 1 : ℕ) : ℤ) * ((q + 1 : ℤ) / (n + 1 : ℤ)) = q + 1 := by
      simpa [Nat.cast_add, Nat.cast_one] using hmul
    linarith
  rw [hsig, Int.natAbs_neg]
  simpa using hq

/-- Every `∘ₙ`-prime in `NEll n ℤ` is `∘ₙ`-irreducible, and for `n ∈ {2, 3, 5}` (`φ(n + 1) ≤ 2`),
the converse holds. -/
theorem isNaryPrime_imp_isNaryIrreducible_int {n : ℕ} [Fact (2 ≤ n)] {p : NEll n ℤ}
    (hp : IsNaryPrime n p) : IsNaryIrreducible n p :=
  IsNaryPrime.isNaryIrreducible (isNaryCancellative_int n) hp (not_isAbsorbing_int p)

private theorem zmod_units_eq_one_or_neg_one {m : ℕ} (hm : m = 3 ∨ m = 4 ∨ m = 6)
    (u : (ZMod m)ˣ) : (u : ZMod m) = 1 ∨ (u : ZMod m) = -1 := by
  rcases hm with rfl | rfl | rfl <;> revert u <;> decide

theorem isNaryIrreducible_iff_isNaryPrime_of_mem {n : ℕ}
    (hn : n = 2 ∨ n = 3 ∨ n = 5) (p : NEll n ℤ) :
    let _ : Fact (2 ≤ n) := ⟨by rcases hn with rfl | rfl | rfl <;> omega⟩
    IsNaryIrreducible n p ↔ IsNaryPrime n p := by
  have hn2 : Fact (2 ≤ n) := ⟨by rcases hn with rfl | rfl | rfl <;> omega⟩
  have hm : n + 1 = 3 ∨ n + 1 = 4 ∨ n + 1 = 6 := by
    rcases hn with rfl | rfl | rfl <;> simp
  constructor
  · intro hirr
    rw [isNaryPrime_int_iff]
    rw [isNaryIrreducible_iff_sigmaVal] at hirr
    rcases hirr with ⟨hnu, hirr_fac⟩
    have hp0 : sigmaVal n p ≠ 0 := sigmaVal_ne_zero_int p
    have hnat_ne1 : (sigmaVal n p).natAbs ≠ 1 := by
      intro h1
      apply hnu
      rcases Int.natAbs_eq_iff.mp h1 with h | h <;> rw [h] <;> simp
    have hnat_pos : 0 < (sigmaVal n p).natAbs := Int.natAbs_pos.mpr hp0
    refine Nat.prime_def_lt'.mpr ⟨by omega, fun d hd_ge hd_lt hdvd ↦ ?_⟩
    rcases hdvd with ⟨e, he⟩
    have hd1 : d ≠ 1 := by omega
    have he1 : e ≠ 1 := by
      intro h1
      rw [h1, mul_one] at he
      omega
    have hd0 : d ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at he; omega
    have he0 : e ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at he; omega
    have hcop_d : IsCoprime (d : ℤ) ((n + 1 : ℕ) : ℤ) := by
      have hcop := isCoprime_sigmaVal_natCast n p
      have hdiv : (d : ℤ) ∣ sigmaVal n p := by
        rcases Int.natAbs_eq (sigmaVal n p) with hp_eq | hp_eq
        · rw [hp_eq, he]; exact ⟨e, by push_cast; ring⟩
        · rw [hp_eq, he]; exact ⟨-e, by push_cast; ring⟩
      exact hcop.of_isCoprime_of_dvd_left hdiv
    have hcop_e : IsCoprime (e : ℤ) ((n + 1 : ℕ) : ℤ) := by
      have hcop := isCoprime_sigmaVal_natCast n p
      have hdiv : (e : ℤ) ∣ sigmaVal n p := by
        rcases Int.natAbs_eq (sigmaVal n p) with hp_eq | hp_eq
        · rw [hp_eq, he]; exact ⟨d, by push_cast; ring⟩
        · rw [hp_eq, he]; exact ⟨-d, by push_cast; ring⟩
      exact hcop.of_isCoprime_of_dvd_left hdiv
    have hd_u : IsUnit ((d : ℤ) : ZMod (n + 1)) :=
      (ZMod.isUnit_intCast_iff_isCoprime (d : ℤ) (n + 1)).mpr hcop_d.symm
    have he_u : IsUnit ((e : ℤ) : ZMod (n + 1)) :=
      (ZMod.isUnit_intCast_iff_isCoprime (e : ℤ) (n + 1)).mpr hcop_e.symm
    rcases hd_u with ⟨ud, hud⟩
    rcases he_u with ⟨ue, hue⟩
    have hud' := zmod_units_eq_one_or_neg_one hm ud
    have hue' := zmod_units_eq_one_or_neg_one hm ue
    rw [hud] at hud'
    rw [hue] at hue'
    have exists_lift (z : ℤ) (hz : (z : ZMod (n + 1)) = 1 ∨ (z : ZMod (n + 1)) = -1) :
        ∃ (ε : ℤ) (a : NEll n ℤ), (ε = 1 ∨ ε = -1) ∧ sigmaVal n a = ε * z := by
      rcases hz with hz1 | hzm1
      · have hdvd' : ((n + 1 : ℕ) : ℤ) ∣ z - 1 := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          simp [hz1]
        rcases hdvd' with ⟨t, ht⟩
        refine ⟨1, ⟨-t⟩, Or.inl rfl, ?_⟩
        simp only [sigmaVal, mul_neg, sub_neg_eq_add, one_mul]
        linarith
      · have hdvd' : ((n + 1 : ℕ) : ℤ) ∣ (-z) - 1 := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          simp [hzm1]
        rcases hdvd' with ⟨t, ht⟩
        refine ⟨-1, ⟨-t⟩, Or.inr rfl, ?_⟩
        simp only [sigmaVal, mul_neg, sub_neg_eq_add, neg_mul, one_mul]
        linarith
    rcases exists_lift (d : ℤ) hud' with ⟨εd, a, hεd, ha⟩
    rcases exists_lift (e : ℤ) hue' with ⟨εe, b, hεe, hb⟩
    have hd_abs1 : εd.natAbs = 1 := by rcases hεd with rfl | rfl <;> decide
    have he_abs1 : εe.natAbs = 1 := by rcases hεe with rfl | rfl <;> decide
    have hprod_abs : (sigmaVal n p).natAbs = (sigmaVal n a * sigmaVal n b).natAbs := by
      rw [ha, hb, he, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul]
      simp [hd_abs1, he_abs1]
    have hsig_zmod (x : NEll n ℤ) : ((sigmaVal n x : ℤ) : ZMod (n + 1)) = 1 := by
      simp [sigmaVal]
    have hmod_eq : ((sigmaVal n p : ℤ) : ZMod (n + 1)) = 1 := hsig_zmod p
    have hmod_ab : (((sigmaVal n a * sigmaVal n b : ℤ)) : ZMod (n + 1)) = 1 := by
      push_cast
      rw [hsig_zmod a, hsig_zmod b, mul_one]
    have hsig_eq : sigmaVal n p = sigmaVal n a * sigmaVal n b := by
      rcases Int.natAbs_eq_natAbs_iff.mp hprod_abs with h | h
      · exact h
      · exfalso
        have h2 : ((2 : ℤ) : ZMod (n + 1)) = 0 := by
          have hc : ((sigmaVal n p : ℤ) : ZMod (n + 1)) =
              -(((sigmaVal n a * sigmaVal n b : ℤ)) : ZMod (n + 1)) := by
            have := congrArg (Int.cast : ℤ → ZMod (n + 1)) h
            simpa using this
          rw [hmod_eq, hmod_ab] at hc
          have : (1 : ZMod (n + 1)) + 1 = 0 := by linear_combination hc
          simpa [one_add_one_eq_two] using this
        have hdvd2 : ((n + 1 : ℕ) : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 (n + 1)).mp h2
        have hle2 : ((n + 1 : ℕ) : ℤ) ≤ 2 := Int.le_of_dvd (by decide) hdvd2
        rcases hm with hm3 | hm4 | hm6 <;> omega
    rcases hirr_fac a b hsig_eq with hua | hub
    · have hua_abs := Int.isUnit_iff_natAbs_eq.mp hua
      rw [ha, Int.natAbs_mul, hd_abs1, one_mul, Int.natAbs_natCast] at hua_abs
      exact hd1 hua_abs
    · have hub_abs := Int.isUnit_iff_natAbs_eq.mp hub
      rw [hb, Int.natAbs_mul, he_abs1, one_mul, Int.natAbs_natCast] at hub_abs
      exact he1 hub_abs
  · exact isNaryPrime_imp_isNaryIrreducible_int

/-- For `m ≥ 5` with `m ≠ 6`, `(ZMod m)ˣ` contains an element `u ≠ ±1`. -/
theorem exists_zmod_unit_ne_pm1 {m : ℕ} (hm5 : 5 ≤ m) (hm6 : m ≠ 6) :
    ∃ u : (ZMod m)ˣ, (u : ZMod m) ≠ 1 ∧ (u : ZMod m) ≠ -1 := by
  have hm0 : NeZero m := ⟨by omega⟩
  suffices h : ∃ x : ℕ, 1 < x ∧ x + 1 < m ∧ x.Coprime m by
    rcases h with ⟨x, hx1, hxm, hcop⟩
    refine ⟨ZMod.unitOfCoprime x hcop, ?_, ?_⟩
    · simp only [ZMod.coe_unitOfCoprime]
      intro h1
      have h1' : (x : ZMod m) = ((1 : ℕ) : ZMod m) := by simpa using h1
      have hmod : x ≡ 1 [MOD m] := (ZMod.natCast_eq_natCast_iff x 1 m).mp h1'
      change x % m = 1 % m at hmod
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    · simp only [ZMod.coe_unitOfCoprime]
      intro hm1
      have h0 : ((x + 1 : ℕ) : ZMod m) = 0 := by
        push_cast; rw [hm1, neg_add_cancel]
      have hdvd : m ∣ x + 1 := (ZMod.natCast_eq_zero_iff (x + 1) m).mp h0
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
  by_cases hodd : m % 2 = 1
  · refine ⟨2, by decide, by omega, ?_⟩
    exact Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd)
  · have heven : m % 2 = 0 := by omega
    obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero heven
    have hk : 4 ≤ k := by omega
    by_cases hkodd : k % 2 = 1
    · have hk5 : 5 ≤ k := by omega
      refine ⟨k - 2, by omega, by omega, ?_⟩
      apply Nat.Coprime.mul_right
      · exact Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
      · rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        have hd : 1 < Nat.gcd (k - 2) k := by
          have hpos : 0 < Nat.gcd (k - 2) k := Nat.gcd_pos_of_pos_right _ (by omega)
          omega
        have hd1 : Nat.gcd (k - 2) k ∣ k - 2 := Nat.gcd_dvd_left _ _
        have hd2 : Nat.gcd (k - 2) k ∣ k := Nat.gcd_dvd_right _ _
        have hd_sub : Nat.gcd (k - 2) k ∣ 2 := by
          have : (k - 2) + 2 = k := by omega
          exact (Nat.dvd_add_right hd1).mp (this ▸ hd2)
        have hle2 := Nat.le_of_dvd (by decide) hd_sub
        have heq2 : Nat.gcd (k - 2) k = 2 := by omega
        rw [heq2] at hd2
        omega
    · have hkeven : k % 2 = 0 := by omega
      refine ⟨k - 1, by omega, by omega, ?_⟩
      apply Nat.Coprime.mul_right
      · exact Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
      · have : (k - 1) + 1 = k := by omega
        rw [← this]
        exact (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left (k - 1))).symm

/-- For `n ≥ 2`, `(ZMod (n + 1))ˣ = {±1}` iff `n ∈ {2, 3, 5}` (`φ(n + 1) ≤ 2`). -/
theorem forall_zmod_units_pm1_iff {n : ℕ} (hn : 2 ≤ n) :
    (∀ u : (ZMod (n + 1))ˣ, u = 1 ∨ u = -1) ↔ n = 2 ∨ n = 3 ∨ n = 5 := by
  constructor
  · intro hall
    by_contra hnot
    push Not at hnot
    obtain ⟨u, hu1, hum1⟩ := exists_zmod_unit_ne_pm1 (by omega : 5 ≤ n + 1) (by omega)
    rcases hall u with rfl | rfl
    · exact hu1 rfl
    · exact hum1 rfl
  · rintro (rfl | rfl | rfl) u
    · revert u; decide
    · revert u; decide
    · revert u; decide

private theorem exists_prime_mod_zmod_unit {n : ℕ} (hn : 2 ≤ n) (bound : ℕ)
    (u : (ZMod (n + 1))ˣ) :
    ∃ q : ℕ, bound < q ∧ q.Prime ∧ (q : ZMod (n + 1)) = (u : ZMod (n + 1)) := by
  have hn1_pos : n + 1 ≠ 0 := by omega
  have hne0 : NeZero (n + 1) := ⟨hn1_pos⟩
  have hcop : (u : ZMod (n + 1)).val.Coprime (n + 1) := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact u.isUnit
  obtain ⟨q, hq_gt, hq_prime, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq bound hn1_pos hcop
  have hqz : (q : ZMod (n + 1)) = (u : ZMod (n + 1)) := by
    have := (ZMod.natCast_eq_natCast_iff q (u : ZMod (n + 1)).val (n + 1)).mpr hq_mod
    simpa [ZMod.natCast_zmod_val] using this
  exact ⟨q, hq_gt, hq_prime, hqz⟩

private theorem mk_elem_of_zmod_inv {n q r : ℕ} {u : (ZMod (n + 1))ˣ}
    (hqz : (q : ZMod (n + 1)) = (u : ZMod (n + 1)))
    (hrz : (r : ZMod (n + 1)) = ((u⁻¹ : (ZMod (n + 1))ˣ) : ZMod (n + 1))) :
    ∃ p : NEll n ℤ, sigmaVal n p = (q : ℤ) * (r : ℤ) := by
  have hdvd : ((n + 1 : ℕ) : ℤ) ∣ ((q : ℤ) * (r : ℤ) - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hqz, hrz, Units.mul_inv, sub_self]
  rcases hdvd with ⟨t, ht⟩
  refine ⟨⟨-t⟩, ?_⟩
  simp only [sigmaVal, mul_neg, sub_neg_eq_add]
  linarith

private theorem irred_of_prime_mul_prime_mod {n q r : ℕ} [Fact (2 ≤ n)]
    {u : (ZMod (n + 1))ˣ} (hu1 : (u : ZMod (n + 1)) ≠ 1) (hum1 : (u : ZMod (n + 1)) ≠ -1)
    (hq : q.Prime) (hr : r.Prime) (hqz : (q : ZMod (n + 1)) = (u : ZMod (n + 1)))
    (p : NEll n ℤ) (hp : sigmaVal n p = (q : ℤ) * (r : ℤ)) :
    IsNaryIrreducible n p := by
  rw [isNaryIrreducible_iff_sigmaVal]
  refine ⟨?_, fun a b hab ↦ ?_⟩
  · intro hpu
    have hpu_abs := Int.isUnit_iff_natAbs_eq.mp hpu
    rw [hp, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at hpu_abs
    exact hq.ne_one (Nat.eq_one_of_mul_eq_one_right hpu_abs)
  · have hab' : (sigmaVal n a).natAbs * (sigmaVal n b).natAbs = q * r := by
      have := congrArg Int.natAbs hab
      rw [hp, Int.natAbs_mul, Int.natAbs_mul] at this
      simpa [Nat.cast_mul] using this.symm
    have hq_dvd : q ∣ (sigmaVal n a).natAbs ∨ q ∣ (sigmaVal n b).natAbs :=
      hq.dvd_mul.mp ⟨(sigmaVal n a).natAbs * (sigmaVal n b).natAbs / q, by
        have : q ∣ q * r := dvd_mul_right q r
        rw [← hab'] at this
        rcases this with ⟨m, hm⟩
        rw [hm, Nat.mul_div_cancel_left _ hq.pos]⟩
    have check_case (x y : NEll n ℤ) (hxy : (sigmaVal n x).natAbs * (sigmaVal n y).natAbs = q * r)
        (hxq : q ∣ (sigmaVal n x).natAbs) :
        IsUnit (sigmaVal n x) ∨ IsUnit (sigmaVal n y) := by
      rcases hxq with ⟨k, hk⟩
      have hkr : k * (sigmaVal n y).natAbs = r := by
        have : q * (k * (sigmaVal n y).natAbs) = q * r := by
          calc
            q * (k * (sigmaVal n y).natAbs) = (q * k) * (sigmaVal n y).natAbs := by ring
            _ = (sigmaVal n x).natAbs * (sigmaVal n y).natAbs := by rw [hk]
            _ = q * r := hxy
        exact mul_left_cancel₀ hq.ne_zero this
      rcases hr.eq_one_or_self_of_dvd _ ⟨k, by rw [mul_comm]; exact hkr.symm⟩ with hy1 | hyr
      · right
        exact Int.isUnit_iff_natAbs_eq.mpr hy1
      · exfalso
        have hk1 : k = 1 := by
          rw [hyr] at hkr
          have : k * r = 1 * r := by simpa using hkr
          exact mul_right_cancel₀ hr.ne_zero this
        rw [hk1, mul_one] at hk
        have hxm : ((sigmaVal n x : ℤ) : ZMod (n + 1)) = 1 := by
          simp [sigmaVal]
        rcases Int.natAbs_eq (sigmaVal n x) with hx_pos | hx_neg
        · have hq_eq : sigmaVal n x = q := by rw [hx_pos, hk]
          rw [hq_eq] at hxm
          exact hu1 (by rw [← hqz]; exact_mod_cast hxm)
        · have hq_eq : sigmaVal n x = -(q : ℤ) := by rw [hx_neg, hk]
          rw [hq_eq] at hxm
          have hqz1 : ((q : ℤ) : ZMod (n + 1)) = -1 := by
            have : -((q : ℤ) : ZMod (n + 1)) = 1 := by simpa using hxm
            linear_combination -this
          exact hum1 (by simpa [hqz] using hqz1)
    rcases hq_dvd with hqa | hqb
    · exact check_case a b hab' hqa
    · exact (check_case b a (by rw [mul_comm]; exact hab') hqb).symm

/-- For `n = 4`, `-1 : NEll 4 ℤ` is `∘₄`-irreducible (`Σ₄(-1) = 6 = 2 * 3`), yet not
`∘₄`-prime. -/
theorem four_neg_one_isNaryIrreducible_not_isNaryPrime :
    let _ : Fact (2 ≤ 4) := ⟨by decide⟩
    IsNaryIrreducible 4 (⟨-1⟩ : NEll 4 ℤ) ∧ ¬ IsNaryPrime 4 (⟨-1⟩ : NEll 4 ℤ) := by
  dsimp only
  let _ : Fact (2 ≤ 4) := ⟨by decide⟩
  let u : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by decide)
  have hu1 : (u : ZMod 5) ≠ 1 := by decide
  have hum1 : (u : ZMod 5) ≠ -1 := by decide
  refine ⟨irred_of_prime_mul_prime_mod (q := 2) (r := 3) hu1 hum1 (by decide) (by decide)
      (by decide) (⟨-1⟩ : NEll 4 ℤ) (by decide), ?_⟩
  rw [isNaryPrime_int_iff]
  decide

/-- `-1 : NEll 4 ℤ` admits no factorization into `∘₄`-primes. -/
theorem not_exists_prime_prod_four_neg_one :
    let _ : Fact (2 ≤ 4) := ⟨by decide⟩
    ¬ ∃ factors : List (NEll 4 ℤ),
      (∀ p ∈ factors, IsNaryPrime 4 p) ∧ (⟨-1⟩ : NEll 4 ℤ) = circProd 4 factors := by
  dsimp only
  let _ : Fact (2 ≤ 4) := ⟨by decide⟩
  rintro ⟨factors, hpr, heq⟩
  have hsig6 : sigmaVal 4 (circProd 4 factors) = 6 := by
    rw [← heq]; decide
  cases factors with
  | nil =>
    rw [circProd_nil] at hsig6
    change sigmaVal 4 (⟨0⟩ : NEll 4 ℤ) = 6 at hsig6
    rw [sigmaVal_zero] at hsig6
    omega
  | cons p ps =>
    have hp_spec := (isNaryPrime_int_spec p).mp (hpr p List.mem_cons_self)
    have hp_dvd : (sigmaVal 4 p).natAbs ∣ 6 := by
      have hdvd : sigmaVal 4 p ∣ sigmaVal 4 (circProd 4 (p :: ps)) := by
        rw [circProd_cons]
        exact ⟨sigmaVal 4 (circProd 4 ps), sigmaVal_circ 4 p _⟩
      rw [hsig6] at hdvd
      exact Int.natAbs_dvd_natAbs.mpr hdvd
    have hle : (sigmaVal 4 p).natAbs ≤ 6 := Nat.le_of_dvd (by decide) hp_dvd
    have hge := hp_spec.1.two_le
    have h46 : (sigmaVal 4 p).natAbs = 4 ∨ (sigmaVal 4 p).natAbs = 6 := by
      rcases hp_spec.2 with h | h <;>
        change (sigmaVal 4 p).natAbs % 5 = _ % 5 at h <;> omega
    rcases h46 with h4 | h6
    · rw [h4] at hp_dvd
      exact absurd hp_dvd (by decide)
    · have hpr6 := hp_spec.1
      rw [h6] at hpr6
      exact absurd hpr6 (by decide)

/-- Given `u ∈ (ZMod (n + 1))ˣ` with `u ≠ ±1`, Dirichlet primes `q ≡ u`, `r ≡ u⁻¹` produce a
`∘ₙ`-irreducible element `p : NEll n ℤ` with `Σₙ(p) = q * r`, which is not `∘ₙ`-prime. -/
theorem exists_irred_not_prime_of_unit_ne_pm1 {n : ℕ} [hn : Fact (2 ≤ n)]
    {u : (ZMod (n + 1))ˣ} (hu1 : (u : ZMod (n + 1)) ≠ 1) (hum1 : (u : ZMod (n + 1)) ≠ -1) :
    ∃ p : NEll n ℤ, IsNaryIrreducible n p ∧ ¬ IsNaryPrime n p := by
  obtain ⟨q, _, hq_prime, hqz⟩ := exists_prime_mod_zmod_unit hn.out (n + 1) u
  obtain ⟨r, _, hr_prime, hrz⟩ := exists_prime_mod_zmod_unit hn.out (n + 1) u⁻¹
  obtain ⟨p, hp⟩ := mk_elem_of_zmod_inv hqz hrz
  refine ⟨p, irred_of_prime_mul_prime_mod hu1 hum1 hq_prime hr_prime hqz p hp, ?_⟩
  rw [isNaryPrime_int_iff, hp, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  exact Nat.not_prime_mul hq_prime.ne_one hr_prime.ne_one

/-- `∘ₙ`-irreducibles agree with `∘ₙ`-primes in `NEll n ℤ` iff `(ZMod (n + 1))ˣ = {±1}`. -/
theorem isNaryIrreducible_iff_isNaryPrime_iff_units (n : ℕ) [hn : Fact (2 ≤ n)] :
    (∀ p : NEll n ℤ, IsNaryIrreducible n p ↔ IsNaryPrime n p) ↔
      (∀ u : (ZMod (n + 1))ˣ, u = 1 ∨ u = -1) := by
  constructor
  · intro heq
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨u, hu1, hum1⟩
    have hu1' : (u : ZMod (n + 1)) ≠ 1 := fun h ↦ hu1 (Units.ext h)
    have hum1' : (u : ZMod (n + 1)) ≠ -1 := fun h ↦ hum1 (Units.ext h)
    obtain ⟨p, hirr, hnpr⟩ := exists_irred_not_prime_of_unit_ne_pm1 hu1' hum1'
    exact hnpr ((heq p).mp hirr)
  · intro hall p
    have hmem := (forall_zmod_units_pm1_iff hn.out).mp hall
    exact isNaryIrreducible_iff_isNaryPrime_of_mem hmem p

/-- Equivalently, `∘ₙ`-irreducibles agree with `∘ₙ`-primes in `NEll n ℤ` iff `n ∈ {2, 3, 5}`. -/
theorem isNaryIrreducible_iff_isNaryPrime_iff (n : ℕ) [hn : Fact (2 ≤ n)] :
    (∀ p : NEll n ℤ, IsNaryIrreducible n p ↔ IsNaryPrime n p) ↔
      n = 2 ∨ n = 3 ∨ n = 5 :=
  (isNaryIrreducible_iff_isNaryPrime_iff_units n).trans (forall_zmod_units_pm1_iff hn.out)

/-! ### Infinitely Many `∘ₙ`-Irreducibles and `∘ₙ`-Primes -/

/-- Elementary Euclid-style theorem: for every `n ≥ 2` and `N : ℕ`, there exists a prime `q > N`
with `¬ (q ≡ 1 [MOD n + 1])`. -/
theorem exists_prime_gt_and_not_modEq_one {n : ℕ} (hn : 2 ≤ n) (N : ℕ) :
    ∃ q : ℕ, N < q ∧ q.Prime ∧ ¬ (q ≡ 1 [MOD (n + 1)]) := by
  let M : ℕ := (n + 1) * Nat.factorial (max N 1) - 1
  have hfac_pos : 1 ≤ Nat.factorial (max N 1) := Nat.factorial_pos _
  have hM_ge2 : 2 ≤ M := by
    have hmul : 3 ≤ (n + 1) * Nat.factorial (max N 1) := by nlinarith
    omega
  have hnot_all : ¬ ∀ q ∈ M.primeFactors, q ≡ 1 [MOD (n + 1)] := by
    intro hall
    have hprod_mod : (∏ q ∈ M.primeFactors, q ^ M.factorization q) ≡ 1 [MOD (n + 1)] := by
      refine Finset.prod_induction (fun q ↦ q ^ M.factorization q) (· ≡ 1 [MOD (n + 1)])
        (fun a b ha hb ↦ by simpa using ha.mul hb) (by simp [Nat.ModEq]) fun q hq ↦ ?_
      simpa using (hall q hq).pow (M.factorization q)
    have hM_eq : ∏ q ∈ M.primeFactors, q ^ M.factorization q = M := by
      have hne0 : M ≠ 0 := by omega
      exact Nat.prod_factorization_pow_eq_self hne0
    rw [hM_eq] at hprod_mod
    have hdvd : (n + 1 : ℤ) ∣ (M : ℤ) - 1 := by
      rw [← Int.modEq_iff_dvd]
      exact (Int.natCast_modEq_iff.mpr hprod_mod).symm
    have hM_int : (M : ℤ) = ((n + 1 : ℕ) : ℤ) * (Nat.factorial (max N 1) : ℤ) - 1 := by
      have h1 : 1 ≤ (n + 1) * Nat.factorial (max N 1) := by nlinarith
      simp only [M]
      omega
    have hdvd2 : (n + 1 : ℤ) ∣ 2 := by
      have heq : (2 : ℤ) = ((n + 1 : ℕ) : ℤ) * (Nat.factorial (max N 1) : ℤ) - ((M : ℤ) - 1) := by
        rw [hM_int]; ring
      rw [heq]
      exact dvd_sub (dvd_mul_right _ _) hdvd
    have hle : (n + 1 : ℤ) ≤ 2 := Int.le_of_dvd (by decide) hdvd2
    omega
  push Not at hnot_all
  rcases hnot_all with ⟨q, hq_mem, hq_nmod⟩
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_dvd_M : q ∣ M := Nat.dvd_of_mem_primeFactors hq_mem
  have hq_gt : N < q := by
    by_contra hle
    have hq_le : q ≤ max N 1 := le_trans (not_lt.mp hle) (le_max_left N 1)
    have hq_dvd_fac : q ∣ Nat.factorial (max N 1) := Nat.dvd_factorial hq_prime.pos hq_le
    have hq_dvd_mul : q ∣ (n + 1) * Nat.factorial (max N 1) := dvd_mul_of_dvd_right hq_dvd_fac _
    have h1 : q ∣ 1 := by
      have hadd : M + 1 = (n + 1) * Nat.factorial (max N 1) := by
        have h1 : 1 ≤ (n + 1) * Nat.factorial (max N 1) := by nlinarith
        simp only [M]
        omega
      exact (Nat.dvd_add_right hq_dvd_M).mp (hadd ▸ hq_dvd_mul)
    exact hq_prime.not_dvd_one h1
  exact ⟨q, hq_gt, hq_prime, hq_nmod⟩

/-- Corollary: Elementary infinitude of primes `q ≡ n [MOD n + 1]` for `n ∈ {2, 3, 5}`. -/
theorem exists_prime_gt_mod_eq_pred {n : ℕ} (hn : n = 2 ∨ n = 3 ∨ n = 5) (N : ℕ) :
    ∃ q : ℕ, N < q ∧ q.Prime ∧ q % (n + 1) = n := by
  have hn2 : 2 ≤ n := by rcases hn with rfl | rfl | rfl <;> omega
  obtain ⟨q, hq_gt, hq_prime, hq_nmod⟩ := exists_prime_gt_and_not_modEq_one hn2 (max N (n + 1))
  have hq_gtN : N < q := lt_of_le_of_lt (le_max_left N (n + 1)) hq_gt
  have hq_gt_n1 : n + 1 < q := lt_of_le_of_lt (le_max_right N (n + 1)) hq_gt
  have hmod1 : q % (n + 1) ≠ 1 := by
    intro h1
    apply hq_nmod
    change q % (n + 1) = 1 % (n + 1)
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  have hmod_res : q % (n + 1) = n := by
    rcases hn with rfl | rfl | rfl
    · have h0 : q % 3 ≠ 0 := fun h ↦ by
        have h3 : 3 ∣ q := Nat.dvd_of_mod_eq_zero h
        have h3q := (hq_prime.dvd_iff_eq (by decide)).mp h3
        omega
      omega
    · have h0 : q % 4 ≠ 0 := fun h ↦ by
        have h2 : 2 ∣ q := dvd_trans (by decide : 2 ∣ 4) (Nat.dvd_of_mod_eq_zero h)
        have h2q := (hq_prime.dvd_iff_eq (by decide)).mp h2
        omega
      have h2 : q % 4 ≠ 2 := fun h ↦ by
        have hd : 2 ∣ q := by omega
        have h2q := (hq_prime.dvd_iff_eq (by decide)).mp hd
        omega
      omega
    · have h0 : q % 6 ≠ 0 := fun h ↦ by
        have h2 : 2 ∣ q := dvd_trans (by decide : 2 ∣ 6) (Nat.dvd_of_mod_eq_zero h)
        have h2q := (hq_prime.dvd_iff_eq (by decide)).mp h2
        omega
      have h2 : q % 6 ≠ 2 := fun h ↦ by
        have hd : 2 ∣ q := by omega
        have h2q := (hq_prime.dvd_iff_eq (by decide)).mp hd
        omega
      have h3 : q % 6 ≠ 3 := fun h ↦ by
        have hd : 3 ∣ q := by omega
        have h3q := (hq_prime.dvd_iff_eq (by decide)).mp hd
        omega
      have h4 : q % 6 ≠ 4 := fun h ↦ by
        have hd : 2 ∣ q := by omega
        have h2q := (hq_prime.dvd_iff_eq (by decide)).mp hd
        omega
      omega
  exact ⟨q, hq_gtN, hq_prime, hmod_res⟩

private theorem circDvd_of_mem_circProd {n : ℕ} [Fact (2 ≤ n)] {p : NEll n ℤ}
    {l : List (NEll n ℤ)} (hp : p ∈ l) : CircDvd n p (circProd n l) := by
  induction l with
  | nil => cases hp
  | cons x xs ih =>
    rw [circProd_cons]
    rcases List.mem_cons.mp hp with rfl | hxs
    · exact ⟨circProd n xs, rfl⟩
    · rcases ih hxs with ⟨r, hr⟩
      refine ⟨circ n x r, ?_⟩
      rw [hr, circ_comm x (circ n p r), circ_assoc, circ_comm r x]

/-- Every nonzero element `a : NEll n ℤ` (`a ≠ ⟨0⟩`) factors as a nonempty `∘ₙ`-product of
`∘ₙ`-irreducible elements. -/
theorem exists_irred_prod_int {n : ℕ} [Fact (2 ≤ n)] {a : NEll n ℤ} (ha : a ≠ ⟨0⟩) :
    ∃ factors : List (NEll n ℤ), factors ≠ [] ∧
      (∀ p ∈ factors, IsNaryIrreducible n p) ∧ a = circProd n factors :=
  exists_irred_prod_of_accp_nonunit (isNaryCancellative_int n) not_isAbsorbing_int
    (satisfiesACCP_int n) ((isCircUnit_int_iff a).not.mpr ha)

/-- Euclid-style elementary proof that `NEll n ℤ` contains infinitely many
`∘ₙ`-irreducible elements for every `n ≥ 2`. -/
theorem infinite_isNaryIrreducible_int (n : ℕ) [hn : Fact (2 ≤ n)] :
    Set.Infinite { p : NEll n ℤ | IsNaryIrreducible n p } := by
  intro hfin
  let qs : List (NEll n ℤ) := hfin.toFinset.toList
  let N : NEll n ℤ := circProd n qs
  by_cases hM : (1 - N.val) = 0
  · have hN1 : N.val = 1 := by omega
    have h2_nu : ¬ IsCircUnit n (⟨2⟩ : NEll n ℤ) := by
      rw [isCircUnit_int_iff]
      intro h; cases h
    obtain ⟨fs, hfs_ne, hfs_irred, h2_eq⟩ :=
      exists_irred_prod_of_accp_nonunit (isNaryCancellative_int n) not_isAbsorbing_int
        (satisfiesACCP_int n) h2_nu
    rcases List.exists_mem_of_ne_nil fs hfs_ne with ⟨p, hp_mem⟩
    have hp_irred : IsNaryIrreducible n p := hfs_irred p hp_mem
    have hp_in_qs : p ∈ qs := Finset.mem_toList.mpr (hfin.mem_toFinset.mpr hp_irred)
    have hp_dvd_N : CircDvd n p N := circDvd_of_mem_circProd hp_in_qs
    have hp_dvd_2 : CircDvd n p (⟨2⟩ : NEll n ℤ) := by
      rw [h2_eq]
      exact circDvd_of_mem_circProd hp_mem
    have hsig_N : sigmaVal n p ∣ -(n : ℤ) := by
      have := (circDvd_iff_sigmaVal_dvd N p).mp hp_dvd_N
      have hN_sig : sigmaVal n N = -(n : ℤ) := by
        simp only [sigmaVal, hN1]; push_cast; ring
      rwa [hN_sig] at this
    have hsig_2 : sigmaVal n p ∣ -(2 * (n : ℤ) + 1) := by
      have := (circDvd_iff_sigmaVal_dvd ⟨2⟩ p).mp hp_dvd_2
      have h2_sig : sigmaVal n (⟨2⟩ : NEll n ℤ) = -(2 * (n : ℤ) + 1) := by
        simp only [sigmaVal]; push_cast; ring
      rwa [h2_sig] at this
    have hsig_1 : sigmaVal n p ∣ 1 := by
      have heq : (1 : ℤ) = 2 * (-(n : ℤ)) - (-(2 * (n : ℤ) + 1)) := by ring
      rw [heq]
      exact dvd_sub (dvd_mul_of_dvd_right hsig_N 2) hsig_2
    have hpu : IsCircUnit n p := (isCircUnit_iff_isUnit_sigmaVal p).mpr (isUnit_of_dvd_one hsig_1)
    exact hp_irred.1 hpu
  · let M : NEll n ℤ := ⟨1 - N.val⟩
    have hM_nu : ¬ IsCircUnit n M := by
      rw [isCircUnit_int_iff]
      intro h
      exact hM (congrArg NEll.val h)
    obtain ⟨fs, hfs_ne, hfs_irred, hM_eq⟩ :=
      exists_irred_prod_of_accp_nonunit (isNaryCancellative_int n) not_isAbsorbing_int
        (satisfiesACCP_int n) hM_nu
    rcases List.exists_mem_of_ne_nil fs hfs_ne with ⟨p, hp_mem⟩
    have hp_irred : IsNaryIrreducible n p := hfs_irred p hp_mem
    have hp_in_qs : p ∈ qs := Finset.mem_toList.mpr (hfin.mem_toFinset.mpr hp_irred)
    have hp_dvd_N : CircDvd n p N := circDvd_of_mem_circProd hp_in_qs
    have hp_dvd_M : CircDvd n p M := by
      rw [hM_eq]
      exact circDvd_of_mem_circProd hp_mem
    have hsig_N : sigmaVal n p ∣ sigmaVal n N := (circDvd_iff_sigmaVal_dvd N p).mp hp_dvd_N
    have hsig_M : sigmaVal n p ∣ sigmaVal n M := (circDvd_iff_sigmaVal_dvd M p).mp hp_dvd_M
    have hsig_sum : sigmaVal n p ∣ (1 - (n : ℤ)) := by
      rw [← sigmaVal_add_sigmaVal_one_sub n N]
      exact dvd_add hsig_N hsig_M
    have h_abs_le : (sigmaVal n p).natAbs ≤ n - 1 := by
      have hpos : 0 < (1 - (n : ℤ)).natAbs := by have := hn.out; omega
      have hdvd_nat : (sigmaVal n p).natAbs ∣ (1 - (n : ℤ)).natAbs :=
        Int.natAbs_dvd_natAbs.mpr hsig_sum
      have hle := Nat.le_of_dvd hpos hdvd_nat
      have : (1 - (n : ℤ)).natAbs = n - 1 := by have := hn.out; omega
      omega
    have h_p_ne0 : p.val ≠ 0 := by
      intro h0
      exact hp_irred.1 ((isCircUnit_int_iff p).mpr (ext h0))
    have h_abs_ge : n ≤ (sigmaVal n p).natAbs := by
      have : 2 ≤ n := hn.out
      simp only [sigmaVal]
      rcases le_or_gt 1 p.val with hp1 | hp0
      · have hmul_ge : ((n + 1 : ℕ) : ℤ) * 1 ≤ ((n + 1 : ℕ) : ℤ) * p.val :=
          mul_le_mul_of_nonneg_left hp1 (by positivity)
        have : (n + 1 : ℤ) ≤ ((n + 1 : ℕ) : ℤ) * p.val := by
          simpa [Nat.cast_add, Nat.cast_one] using hmul_ge
        omega
      · have hp_le : p.val ≤ -1 := by omega
        have hmul_le : ((n + 1 : ℕ) : ℤ) * p.val ≤ ((n + 1 : ℕ) : ℤ) * (-1) :=
          mul_le_mul_of_nonneg_left hp_le (by positivity)
        have : ((n + 1 : ℕ) : ℤ) * p.val ≤ -((n + 1 : ℕ) : ℤ) := by
          simpa using hmul_le
        omega
    have := hn.out
    omega

/-- Elementary equivalence: for every `n ≥ 2`, there are infinitely many `∘ₙ`-primes
in `NEll n ℤ` iff there are infinitely many classical primes `q ≡ ±1 [MOD n + 1]`. -/
theorem infinite_isNaryPrime_iff_dirichlet_pm_one (n : ℕ) [hn : Fact (2 ≤ n)] :
    Set.Infinite { p : NEll n ℤ | IsNaryPrime n p } ↔
      Set.Infinite { q : ℕ | q.Prime ∧ (q ≡ 1 [MOD (n + 1)] ∨ q ≡ n [MOD (n + 1)]) } := by
  let f : NEll n ℤ → ℕ := fun p ↦ (sigmaVal n p).natAbs
  have hf_inj : Function.Injective f := by
    intro a b hab
    rcases Int.natAbs_eq_natAbs_iff.mp hab with h | h
    · exact sigmaVal_injective (by
        intro x y hxy
        have hxy' : ((n + 1 : ℕ) : ℤ) * x = ((n + 1 : ℕ) : ℤ) * y := by
          simpa [nsmul_eq_mul] using hxy
        exact mul_left_cancel₀ (by positivity) hxy') h
    · exfalso
      have hza : ((sigmaVal n a : ℤ) : ZMod (n + 1)) = 1 := by simp [sigmaVal]
      have hzb : ((sigmaVal n b : ℤ) : ZMod (n + 1)) = 1 := by simp [sigmaVal]
      have hc := congrArg (Int.cast : ℤ → ZMod (n + 1)) h
      rw [hza, Int.cast_neg, hzb] at hc
      have h2 : ((2 : ℤ) : ZMod (n + 1)) = 0 := by
        have : (1 : ZMod (n + 1)) + 1 = 0 := by linear_combination hc
        simpa [one_add_one_eq_two] using this
      have hdvd : ((n + 1 : ℕ) : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 (n + 1)).mp h2
      have hle := Int.le_of_dvd (by decide) hdvd
      have := hn.out
      omega
  constructor
  · intro hinf
    refine (hinf.image fun _ _ _ _ h ↦ hf_inj h).mono ?_
    rintro q ⟨p, hp, rfl⟩
    exact (isNaryPrime_int_spec p).mp hp
  · intro hinf
    by_contra hfin
    have hfin' : { p : NEll n ℤ | IsNaryPrime n p }.Finite := Set.not_infinite.mp hfin
    have hsub : { q : ℕ | q.Prime ∧ (q ≡ 1 [MOD (n + 1)] ∨ q ≡ n [MOD (n + 1)]) } ⊆
        f '' { p : NEll n ℤ | IsNaryPrime n p } := by
      rintro q ⟨hq_prime, hq_mod | hq_mod⟩
      · refine ⟨⟨-((q - 1 : ℤ) / (n + 1 : ℤ))⟩,
          isNaryPrime_of_nat_prime_mod_one hq_prime hq_mod, ?_⟩
        have hdvd : (n + 1 : ℤ) ∣ (q : ℤ) - 1 := by
          rw [← Int.modEq_iff_dvd]
          exact (Int.natCast_modEq_iff.mpr hq_mod).symm
        have hsig : sigmaVal n (⟨-((q - 1 : ℤ) / (n + 1 : ℤ))⟩ : NEll n ℤ) = q := by
          simp only [sigmaVal, mul_neg, sub_neg_eq_add]
          have hmul := Int.mul_ediv_cancel' hdvd
          have : ((n + 1 : ℕ) : ℤ) * ((q - 1 : ℤ) / (n + 1 : ℤ)) = q - 1 := by
            simpa [Nat.cast_add, Nat.cast_one] using hmul
          linarith
        dsimp only [f]
        rw [hsig, Int.natAbs_natCast]
      · have hdvd : (n + 1 : ℤ) ∣ (q : ℤ) + 1 := by
          have hlt : n < n + 1 := Nat.lt_succ_self n
          have hmod_nat : q % (n + 1) = n := Eq.trans hq_mod (Nat.mod_eq_of_lt hlt)
          have hmod' : (q + 1) % (n + 1) = 0 := by rw [Nat.add_mod, hmod_nat]; simp
          exact Int.dvd_of_emod_eq_zero (by exact_mod_cast hmod')
        refine ⟨⟨((q + 1 : ℤ) / (n + 1 : ℤ))⟩,
          isNaryPrime_of_nat_prime_mod_neg_one hq_prime hdvd, ?_⟩
        have hsig : sigmaVal n (⟨((q + 1 : ℤ) / (n + 1 : ℤ))⟩ : NEll n ℤ) = -(q : ℤ) := by
          simp only [sigmaVal]
          have hmul := Int.mul_ediv_cancel' hdvd
          have : ((n + 1 : ℕ) : ℤ) * ((q + 1 : ℤ) / (n + 1 : ℤ)) = q + 1 := by
            simpa [Nat.cast_add, Nat.cast_one] using hmul
          linarith
        dsimp only [f]
        rw [hsig, Int.natAbs_neg, Int.natAbs_natCast]
    exact hinf ((hfin'.image f).subset hsub)

/-- Unconditional infinitude of `∘ₙ`-primes in `NEll n ℤ` (via Dirichlet's theorem
`Nat.forall_exists_prime_gt_and_modEq`): there are infinitely many `∘ₙ`-primes with positive
parameter (`Σₙ(p) = -q < 0`) as well as infinitely many with negative parameter (`Σₙ(p) = q > 0`).
-/
theorem infinite_isNaryPrime_pos_int (n : ℕ) [hn : Fact (2 ≤ n)] :
    Set.Infinite { p : NEll n ℤ | IsNaryPrime n p ∧ 0 < p.val } := by
  intro hfin
  let M : ℕ := hfin.toFinset.sup (fun p : NEll n ℤ ↦ p.val.natAbs)
  have hq : ∃ q > (n + 1) * (M + 1), q.Prime ∧ q ≡ n [MOD (n + 1)] := by
    have hcop : Nat.Coprime n (n + 1) := by simp
    exact Nat.forall_exists_prime_gt_and_modEq ((n + 1) * (M + 1)) (by omega) hcop
  rcases hq with ⟨q, hq_gt, hq_prime, hq_mod⟩
  have hdvd : (n + 1 : ℤ) ∣ (q : ℤ) + 1 := by
    have hlt : n < n + 1 := Nat.lt_succ_self n
    have hmod_nat : q % (n + 1) = n := by
      calc
        q % (n + 1) = n % (n + 1) := hq_mod
        _ = n := Nat.mod_eq_of_lt hlt
    have hmod' : (q + 1) % (n + 1) = 0 := by
      rw [Nat.add_mod, hmod_nat]
      simp
    exact Int.dvd_of_emod_eq_zero (by exact_mod_cast hmod')
  let p : NEll n ℤ := ⟨((q : ℤ) + 1) / (n + 1 : ℤ)⟩
  have hp_prime : IsNaryPrime n p := isNaryPrime_of_nat_prime_mod_neg_one hq_prime hdvd
  have hp_val_gt : (M : ℤ) < p.val := by
    have hmul : ((n + 1 : ℕ) : ℤ) * p.val = (q : ℤ) + 1 := by
      simpa [p, Nat.cast_add, Nat.cast_one] using Int.mul_ediv_cancel' hdvd
    have hq_int : ((n + 1 : ℕ) : ℤ) * ((M : ℤ) + 1) < (q : ℤ) := by exact_mod_cast hq_gt
    nlinarith
  have hp_mem : p ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hp_prime, by omega⟩
  have hp_le : p.val.natAbs ≤ M := Finset.le_sup (f := fun x : NEll n ℤ ↦ x.val.natAbs) hp_mem
  omega

theorem infinite_isNaryPrime_neg_int (n : ℕ) [Fact (2 ≤ n)] :
    Set.Infinite { p : NEll n ℤ | IsNaryPrime n p ∧ p.val < 0 } := by
  intro hfin
  let M : ℕ := hfin.toFinset.sup (fun p : NEll n ℤ ↦ p.val.natAbs)
  have hq : ∃ q > (n + 1) * (M + 1) + 1, q.Prime ∧ q ≡ 1 [MOD (n + 1)] :=
    Nat.forall_exists_prime_gt_and_modEq ((n + 1) * (M + 1) + 1) (by omega)
      (Nat.coprime_one_left _)
  rcases hq with ⟨q, hq_gt, hq_prime, hq_mod⟩
  let p : NEll n ℤ := ⟨-((q - 1 : ℤ) / (n + 1 : ℤ))⟩
  have hp_prime : IsNaryPrime n p := isNaryPrime_of_nat_prime_mod_one hq_prime hq_mod
  have hdvd : (n + 1 : ℤ) ∣ (q : ℤ) - 1 := by
    rw [← Int.modEq_iff_dvd]
    exact (Int.natCast_modEq_iff.mpr hq_mod).symm
  have hp_val_lt : p.val < -(M : ℤ) := by
    have hmul : ((n + 1 : ℕ) : ℤ) * (-p.val) = (q : ℤ) - 1 := by
      simpa [p, neg_neg, Nat.cast_add, Nat.cast_one] using Int.mul_ediv_cancel' hdvd
    have hq_int : ((n + 1 : ℕ) : ℤ) * ((M : ℤ) + 1) + 1 < (q : ℤ) := by exact_mod_cast hq_gt
    nlinarith
  have hp_mem : p ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hp_prime, by omega⟩
  have hp_le : p.val.natAbs ≤ M := Finset.le_sup (f := fun x : NEll n ℤ ↦ x.val.natAbs) hp_mem
  omega

theorem infinite_isNaryPrime_int (n : ℕ) [Fact (2 ≤ n)] :
    Set.Infinite { p : NEll n ℤ | IsNaryPrime n p } :=
  (infinite_isNaryPrime_pos_int n).mono (fun _ h ↦ by exact h.1)

/-! ### Unique Factorization Characterization (`n ∈ {2, 3, 5}`) -/

/-- Definition of unique factorization (up to units and permutation, matching `NEll n ℤ` where
the unique unit is `0`): any two lists of `∘ₙ`-irreducibles with the same `circProd` are
permutations of each other (since `0` is the only unit, `∘ₙ`-associates in `NEll n ℤ` are equal!).
-/
def HasUniqueNaryFactorization (n : ℕ) [Fact (2 ≤ n)] : Prop :=
  ∀ l₁ l₂ : List (NEll n ℤ),
    (∀ p ∈ l₁, IsNaryIrreducible n p) →
    (∀ p ∈ l₂, IsNaryIrreducible n p) →
    circProd n l₁ = circProd n l₂ →
    l₁.Perm l₂

/-- For `n ∈ {2, 3, 5}` (`φ(n + 1) ≤ 2`), `NEll n ℤ` has unique factorization into
`∘ₙ`-irreducibles (and hence into `∘ₙ`-primes). -/
theorem hasUniqueNaryFactorization_of_mem {n : ℕ} (hn : n = 2 ∨ n = 3 ∨ n = 5) :
    let _ : Fact (2 ≤ n) := ⟨by rcases hn with rfl | rfl | rfl <;> omega⟩
    HasUniqueNaryFactorization n := by
  have hn2 : Fact (2 ≤ n) := ⟨by rcases hn with rfl | rfl | rfl <;> omega⟩
  have hsig_inj : Function.Injective (sigmaVal n (R := ℤ)) :=
    sigmaVal_injective (by
      intro a b hab
      have hab' : (n + 1 : ℤ) * a = (n + 1 : ℤ) * b := by
        simpa [nsmul_eq_mul] using hab
      exact mul_left_cancel₀ (by positivity) hab')
  have hstep : ∀ l₁ l₂ : List (NEll n ℤ),
      (∀ p ∈ l₁, IsNaryIrreducible n p) →
      (∀ p ∈ l₂, IsNaryIrreducible n p) →
      circProd n l₁ = circProd n l₂ →
      l₁.Perm l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ _ hl₂ hprod
      cases l₂ with
      | nil => exact List.Perm.nil
      | cons b bs =>
        exfalso
        have hunit : IsCircUnit n (circProd n (b :: bs)) := by
          rw [← hprod]
          exact isCircUnit_one n
        rw [circProd_cons] at hunit
        rcases hunit with ⟨w, hw⟩
        have hb : IsCircUnit n b := ⟨circ n (circProd n bs) w, by
          rw [← circ_assoc]; exact hw⟩
        exact (hl₂ b List.mem_cons_self).1 hb
    | cons a as ih =>
      intro l₂ hl₁ hl₂ hprod
      have ha_irr : IsNaryIrreducible n a := hl₁ a List.mem_cons_self
      have ha_prime : IsNaryPrime n a :=
        (isNaryIrreducible_iff_isNaryPrime_of_mem hn a).mp ha_irr
      have hdvd : CircDvd n a (circProd n l₂) := by
        rw [← hprod, circProd_cons]
        exact ⟨circProd n as, rfl⟩
      have hex : ∃ b ∈ l₂, CircDvd n a b := by
        clear hprod ih
        induction l₂ with
        | nil =>
          exfalso
          rcases hdvd with ⟨r, hr⟩
          exact ha_irr.1 ⟨r, hr.symm⟩
        | cons b bs ih2 =>
          rw [circProd_cons] at hdvd
          rcases ((isNaryPrime_iff a).mp ha_prime).2 b (circProd n bs) hdvd with hab | hbs
          · exact ⟨b, List.mem_cons_self, hab⟩
          · rcases ih2 (fun x hx ↦ hl₂ x (List.mem_cons_of_mem b hx)) hbs with ⟨c, hcm, hcd⟩
            exact ⟨c, List.mem_cons_of_mem b hcm, hcd⟩
      rcases hex with ⟨b, hb_mem, hab⟩
      have hb_irr : IsNaryIrreducible n b := hl₂ b hb_mem
      have hab_eq : a = b := by
        rcases hab with ⟨r, hr⟩
        rcases hb_irr.2 a r hr with hau | hru
        · exact absurd hau ha_irr.1
        · rw [isCircUnit_int_iff] at hru
          subst hru
          change b = circ n a (NaryEllipticRing.one n) at hr
          rw [circ_one] at hr
          exact hr.symm
      subst hab_eq
      rcases List.append_of_mem hb_mem with ⟨l₂a, l₂b, rfl⟩
      have hl₂' : circProd n (l₂a ++ a :: l₂b) = circ n a (circProd n (l₂a ++ l₂b)) := by
        rw [circProd_append, circProd_cons, circProd_append,
          circ_comm (circProd n l₂a) (circ n a (circProd n l₂b)),
          circ_assoc, circ_comm (circProd n l₂b) (circProd n l₂a)]
      rw [circProd_cons, hl₂'] at hprod
      have htail : circProd n as = circProd n (l₂a ++ l₂b) :=
        (isNaryCancellative_int n).cancel_left (not_isAbsorbing_int a) hprod
      have hperm := ih (l₂a ++ l₂b)
        (fun x hx ↦ hl₁ x (List.mem_cons_of_mem a hx))
        (fun x hx ↦ hl₂ x (by
          rcases List.mem_append.mp hx with h | h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ (List.mem_cons_of_mem a h)))
        htail
      exact (List.Perm.cons a hperm).trans List.perm_middle.symm
  exact hstep

theorem not_hasUniqueNaryFactorization_of_not_mem {n : ℕ} [hn : Fact (2 ≤ n)]
    (hn2 : n ≠ 2) (hn3 : n ≠ 3) (hn5 : n ≠ 5) :
    ¬ HasUniqueNaryFactorization n := by
  have hm5 : 5 ≤ n + 1 := by have := hn.out; omega
  have hm6 : n + 1 ≠ 6 := by omega
  obtain ⟨u, hu1, hum1⟩ := exists_zmod_unit_ne_pm1 hm5 hm6
  obtain ⟨q₁, hq₁_gt, hq₁_prime, hq₁_z⟩ := exists_prime_mod_zmod_unit hn.out (n + 1) u
  obtain ⟨q₂, _, hq₂_prime, hq₂_z⟩ := exists_prime_mod_zmod_unit hn.out q₁ u
  obtain ⟨r₁, hr₁_gt, hr₁_prime, hr₁_z⟩ := exists_prime_mod_zmod_unit hn.out q₁ u⁻¹
  obtain ⟨r₂, _, hr₂_prime, hr₂_z⟩ := exists_prime_mod_zmod_unit hn.out r₁ u⁻¹
  obtain ⟨pa, hpa⟩ := mk_elem_of_zmod_inv hq₁_z hr₁_z
  obtain ⟨pb, hpb⟩ := mk_elem_of_zmod_inv hq₂_z hr₂_z
  obtain ⟨pc, hpc⟩ := mk_elem_of_zmod_inv hq₁_z hr₂_z
  obtain ⟨pd, hpd⟩ := mk_elem_of_zmod_inv hq₂_z hr₁_z
  have hpa_irred := irred_of_prime_mul_prime_mod hu1 hum1 hq₁_prime hr₁_prime hq₁_z pa hpa
  have hpb_irred := irred_of_prime_mul_prime_mod hu1 hum1 hq₂_prime hr₂_prime hq₂_z pb hpb
  have hpc_irred := irred_of_prime_mul_prime_mod hu1 hum1 hq₁_prime hr₂_prime hq₁_z pc hpc
  have hpd_irred := irred_of_prime_mul_prime_mod hu1 hum1 hq₂_prime hr₁_prime hq₂_z pd hpd
  have hsig_inj : Function.Injective (sigmaVal n (R := ℤ)) :=
    sigmaVal_injective (by
      intro a b hab
      have hab' : (n + 1 : ℤ) * a = (n + 1 : ℤ) * b := by
        simpa [nsmul_eq_mul] using hab
      exact mul_left_cancel₀ (by positivity) hab')
  have hprod : circProd n [pa, pb] = circProd n [pc, pd] := by
    apply hsig_inj
    change sigmaVal n (circFun n pa (circFun n pb ⟨0⟩)) =
      sigmaVal n (circFun n pc (circFun n pd ⟨0⟩))
    rw [sigmaVal_circ, sigmaVal_circ, sigmaVal_circ, sigmaVal_circ, sigmaVal_zero, mul_one, mul_one,
      hpa, hpb, hpc, hpd]
    ring
  intro hufm
  have hperm : ([pa, pb] : List (NEll n ℤ)).Perm [pc, pd] :=
    hufm [pa, pb] [pc, pd]
      (fun x hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption)
      (fun x hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption)
      hprod
  have hmem : pa ∈ ([pc, pd] : List (NEll n ℤ)) :=
    hperm.subset List.mem_cons_self
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h_ac | h_ad
  · have hsig_ac := congrArg (sigmaVal n) h_ac
    rw [hpa, hpc] at hsig_ac
    have hr12 : (r₁ : ℤ) = (r₂ : ℤ) :=
      mul_left_cancel₀ (by exact_mod_cast hq₁_prime.ne_zero) hsig_ac
    omega
  · have hsig_ad := congrArg (sigmaVal n) h_ad
    rw [hpa, hpd] at hsig_ad
    have hq12 : (q₁ : ℤ) = (q₂ : ℤ) :=
      mul_right_cancel₀ (by exact_mod_cast hr₁_prime.ne_zero) hsig_ad
    omega

/-- For `n ≥ 2`, `NEll n ℤ` has unique factorization into `∘ₙ`-irreducibles iff
`n ∈ {2, 3, 5}` (equivalently `φ(n + 1) ≤ 2`). -/
theorem hasUniqueNaryFactorization_iff (n : ℕ) [hn : Fact (2 ≤ n)] :
    HasUniqueNaryFactorization n ↔ n = 2 ∨ n = 3 ∨ n = 5 := by
  constructor
  · intro hufm
    by_contra hnot
    push Not at hnot
    exact not_hasUniqueNaryFactorization_of_not_mem hnot.1 hnot.2.1 hnot.2.2 hufm
  · intro hmem
    exact hasUniqueNaryFactorization_of_mem hmem

/-- Explicit small non-UFM witness (`n = 4`, `n + 1 = 5`). -/
theorem not_hasUniqueNaryFactorization_four :
    let _ : Fact (2 ≤ 4) := ⟨by decide⟩
    ¬ HasUniqueNaryFactorization 4 := by
  let _ : Fact (2 ≤ 4) := ⟨by decide⟩
  exact not_hasUniqueNaryFactorization_of_not_mem (by decide) (by decide) (by decide)

/-! ### Ideal Lift Nonemptiness for Integer Primes -/

/-- For any prime `q : ℕ`, `liftIdeal n (Ideal.span {(q : ℤ)})` is `⊥` iff `q ∣ n + 1`, and is
a nonempty `∘ₙ`-prime ideal iff `q ∤ n + 1`. -/
theorem liftIdeal_int_nonempty_iff_not_dvd {n q : ℕ} [Fact (2 ≤ n)] (hq : q.Prime) :
    (liftIdeal n (Ideal.span {(q : ℤ)}) : Set (NEll n ℤ)).Nonempty ↔ ¬ q ∣ n + 1 := by
  rw [liftIdeal_nonempty_iff]
  constructor
  · rintro ⟨t, ht⟩ hdvd
    rw [Ideal.mem_span_singleton] at ht
    have hq_int : (q : ℤ) ∣ (n + 1 : ℤ) := by exact_mod_cast hdvd
    have h1 : (q : ℤ) ∣ 1 := by
      have : (1 : ℤ) = (1 + ((n + 1 : ℕ) : ℤ) * t) - ((n + 1 : ℕ) : ℤ) * t := by ring
      rw [this]
      exact dvd_sub ht (dvd_mul_of_dvd_left (by simpa using hq_int) t)
    exact hq.not_dvd_one (by exact_mod_cast h1)
  · intro hndvd
    have hcop : Nat.Coprime q (n + 1) := hq.coprime_iff_not_dvd.mpr hndvd
    have hcopz : IsCoprime ((n + 1 : ℕ) : ℤ) (q : ℤ) :=
      (Nat.isCoprime_iff_coprime.mpr hcop.symm)
    rcases hcopz with ⟨u, v, huv⟩
    refine ⟨-u, Ideal.mem_span_singleton.mpr ⟨v, ?_⟩⟩
    linear_combination -huv

end IntArithmetic

end Papers.arxiv_2605_16974
