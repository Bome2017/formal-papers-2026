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

public import Papers.arxiv_2605_16974.LocalizationZ
import Mathlib.Tactic.FinCases

/-!
# Formal Disproofs of Source Statement Discrepancies

This module records compiling counterexamples on genuine carriers for the statement discrepancies
identified while formalizing Ilia Pirashvili's preprint *"n-ary elliptic groups, rings, and primes
in arithmetic progressions"* (`arXiv:2605.16974`), together with references to the repaired
statements proved in the main modules.

## Main declarations

- `erratum1_ring_descent_zero_distrib_fails`, `erratum1_ring_descent_distrib_fails_all`:
  Section 3 ring descent along `o : NEll 3 ℤ` fails `2`-ary distributivity over `∘₃` for every
  `o` (`descendNaryEllipticRing_distrib_iff` requires `IsAbsorbing`).
- `erratum2_not_satisfiesACCP_fun_int`, `erratum2_zmod18_accp_no_abs_no_irred`,
  `erratum2_rat_cancellative_accp_no_irred`: Section 3.3 (`pro:factorisation_irred`) fails without
  ACCP (`NEll 2 (ℕ → ℤ)`), without cancellativity even with ACCP and no absorbing elements
  (`NEll 2 (ZMod 18)`), and for absorbing elements even with cancellativity and ACCP (`NEll 2 ℚ`).
- `erratum3_rat_absorbing_prime_not_irreducible`,
  `erratum3_intLoc_zeroElem_prime_not_irreducible`,
  `erratum3_intLoc_prime_norm_not_nat_prime`: Section 3.4 and Section 9.2 prime-vs-irreducible
  counterexamples (`⟨1/3⟩ : NEll 2 ℚ`, `zeroElem` in `NEll n (IntLoc n)`, and unit-associated
  norms in `NEll 2 (IntLoc 2)`).
- `erratum4_sigmaVal_not_injective_zmod6`: Section 4.4 (`lem:sigma_image`) counterexample
  `R = ZMod 6`, `n = 2` showing `(n + 1 : R) ≠ 0` is insufficient for injectivity of `Σₙ`.
- `erratum5_powers_three_not_closed_under_circ`,
  `erratum5_no_equiv_localization_int_circ_to_intLoc3`: Section 4.5 localization discrepancy
  showing `Submonoid.powers 3` is not `∘₂`-closed and `NEll 2 (Localization.Away 3)` has an
  absorbing element whereas `@Localization (NEll 2 ℤ) _ U` never has one.
- `erratum6_naryPrime_not_nat_prime_four`,
  `erratum6_nat_prime_not_naryPrime_three_and_eleven`: Section 7.2 (`thm:main` sentence 1 & proof)
  counterexamples (`⟨4⟩` is `∘₄`-prime yet `4` is composite; `3` and `11 ≡ 1 [MOD 5]` are prime
  yet not `∘₄`-prime).
- `erratum7_no_classGroup_equiv_four`,
  `erratum7_liftIdeal_six_principal_class_nonzero_four`,
  `erratum7_bot_ideal_not_prod_liftIdeal_primes`: Section 8.1–8.3 class-group and prime-ideal
  factorization counterexamples (`EllipticClassGroup 4` is infinite; `[2] + [3] ∉
  principalSubgroup 4` even though `J((6)) = principal 4 ⟨-1⟩`; empty ideal `⊥` is not a product
  of nonempty prime lifts).
-/

@[expose] public section

namespace Papers.arxiv_2605_16974

open NaryEllipticGroup NaryEllipticRing NEll

namespace Errata

/-! ### Item 1: Section 3 Ring Descent Requires an Absorbing Basepoint -/

/-- On `NEll 3 ℤ`, descending `op` at the basepoint `⟨0⟩` fails `2`-ary distributivity over
`∘₃`. -/
theorem erratum1_ring_descent_zero_distrib_fails :
    let _ : Fact (2 ≤ 3) := ⟨by decide⟩
    let a : Fin 2 → NEll 3 ℤ := fun _ ↦ (⟨0⟩ : NEll 3 ℤ)
    let b : NEll 3 ℤ := ⟨1⟩
    NaryEllipticRing.circ 3 (descendOp (n := 3) (⟨0⟩ : NEll 3 ℤ) a) b ≠
      descendOp (n := 3) (⟨0⟩ : NEll 3 ℤ) (fun i ↦ NaryEllipticRing.circ 3 (a i) b) := by
  dsimp only
  intro h
  have hval := congrArg NEll.val h
  revert hval
  decide

/-- On `NEll 3 ℤ`, one-step descent along `o` fails `(n - 1)`-ary distributivity for every
choice of basepoint `o : NEll 3 ℤ`, since `NEll 3 ℤ` has no absorbing element. -/
theorem erratum1_ring_descent_distrib_fails_all (o : NEll 3 ℤ) :
    let _ : Fact (2 ≤ 3) := ⟨by decide⟩
    ¬ (∀ (a : Fin 2 → NEll 3 ℤ) (b : NEll 3 ℤ),
        NaryEllipticRing.circ 3 (descendOp (n := 3) o a) b =
          descendOp (n := 3) o (fun i ↦ NaryEllipticRing.circ 3 (a i) b)) := by
  dsimp only
  let _ : Fact (2 ≤ 3) := ⟨by decide⟩
  change ¬ (∀ (a : Fin (3 - 1) → NEll 3 ℤ) (b : NEll 3 ℤ),
      NaryEllipticRing.circ 3 (descendOp (n := 3) o a) b =
        descendOp (n := 3) o (fun i ↦ NaryEllipticRing.circ 3 (a i) b))
  rw [descendNaryEllipticRing_distrib_iff (n := 3) o]
  exact IntArithmetic.not_isAbsorbing_int o

/-! ### Item 2: Section 3.3 Factorization into Irreducibles (`pro:factorisation_irred`) -/

/-- `NEll 2 (ℕ → ℤ)` is a genuine standard `2`-ary elliptic ring that fails `SatisfiesACCP`. -/
theorem erratum2_not_satisfiesACCP_fun_int :
    let _ : Fact (2 ≤ 2) := ⟨by decide⟩
    ¬ SatisfiesACCP 2 (NEll 2 (ℕ → ℤ)) := by
  dsimp only
  let _ : Fact (2 ≤ 2) := ⟨by decide⟩
  intro hwf
  let a : ℕ → NEll 2 (ℕ → ℤ) := fun m ↦ ⟨fun k ↦ if k < m then 0 else -1⟩
  have hstep : ∀ m : ℕ,
      NaryEllipticIdeal.principal 2 (a m) < NaryEllipticIdeal.principal 2 (a (m + 1)) := by
    intro m
    refine lt_of_le_of_ne ?_ ?_
    · rw [NaryEllipticIdeal.principal_le_iff, circDvd_iff_sigmaVal_dvd]
      refine ⟨fun k ↦ if k = m then 4 else 1, ?_⟩
      ext k
      simp only [a, sigmaVal, Pi.mul_apply, Pi.sub_apply, Pi.ofNat_apply]
      by_cases hkm : k < m
      · have hkm1 : k < m + 1 := by omega
        have hkne : k ≠ m := by omega
        simp [hkm, hkm1, hkne]
      · by_cases hkeq : k = m
        · subst hkeq
          simp
        · have hkm1 : ¬ k < m + 1 := by omega
          simp [hkm, hkm1, hkeq]
    · intro heq
      have hle : NaryEllipticIdeal.principal 2 (a (m + 1)) ≤
          NaryEllipticIdeal.principal 2 (a m) := heq.ge
      rw [NaryEllipticIdeal.principal_le_iff, circDvd_iff_sigmaVal_dvd] at hle
      rcases hle with ⟨d, hd⟩
      have hm := congrFun hd m
      simp only [a, sigmaVal, Pi.mul_apply, Pi.sub_apply, Pi.ofNat_apply,
        lt_add_one, ↓reduceIte, lt_self_iff_false, mul_zero, sub_zero, mul_neg, mul_one,
        sub_neg_eq_add] at hm
      have h1 : (1 : ℤ) = (4 : ℤ) * d m := by norm_num at hm; exact hm
      omega
  have hcontra : ∀ x : NEll 2 (ℕ → ℤ),
      Acc (fun u v : NEll 2 (ℕ → ℤ) ↦
        NaryEllipticIdeal.principal 2 v < NaryEllipticIdeal.principal 2 u) x →
      ∀ m : ℕ, x = a m → False := by
    intro x hacc
    induction hacc with
    | intro x _ ih =>
      rintro m rfl
      exact ih (a (m + 1)) (hstep m) (m + 1) rfl
  exact hcontra (a 0) (hwf.apply (a 0)) 0 rfl

/-- `NEll 2 (ZMod 18)` satisfies ACCP (being finite) and has no absorbing elements, yet fails
`∘₂`-cancellativity, has zero `∘₂`-irreducible elements, and `⟨9⟩` is a non-unit with no
factorization into `∘₂`-irreducibles. -/
theorem erratum2_zmod18_accp_no_abs_no_irred :
    let _ : Fact (2 ≤ 2) := ⟨by decide⟩
    SatisfiesACCP 2 (NEll 2 (ZMod 18)) ∧
    (∀ z : NEll 2 (ZMod 18), ¬ IsAbsorbing 2 z) ∧
    (∀ p : NEll 2 (ZMod 18), ¬ IsNaryIrreducible 2 p) ∧
    ¬ IsCircUnit 2 (⟨9⟩ : NEll 2 (ZMod 18)) ∧
    NaryEllipticRing.circ 2 (⟨9⟩ : NEll 2 (ZMod 18)) ⟨9⟩ = ⟨9⟩ ∧
    ¬ ∃ factors : List (NEll 2 (ZMod 18)),
        (∀ p ∈ factors, IsNaryIrreducible 2 p) ∧
        (⟨9⟩ : NEll 2 (ZMod 18)) = circProd 2 factors := by
  dsimp only
  let _ : Fact (2 ≤ 2) := ⟨by decide⟩
  have hfin : Finite (NEll 2 (ZMod 18)) :=
    Finite.of_equiv (ZMod 18)
      { toFun := NEll.mk
        invFun := NEll.val
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_⟩ ↦ rfl }
  have haccp : SatisfiesACCP 2 (NEll 2 (ZMod 18)) := by
    let r : NEll 2 (ZMod 18) → NEll 2 (ZMod 18) → Prop :=
      fun a b ↦ NaryEllipticIdeal.principal 2 b < NaryEllipticIdeal.principal 2 a
    have htrans : IsTrans (NEll 2 (ZMod 18)) r := ⟨fun _ _ _ h₁ h₂ ↦ lt_trans h₂ h₁⟩
    have hirr : Std.Irrefl r := ⟨fun _ h ↦ lt_irrefl _ h⟩
    exact @Finite.wellFounded_of_trans_of_irrefl _ hfin r htrans hirr
  have hnoabs : ∀ z : NEll 2 (ZMod 18), ¬ IsAbsorbing 2 z := by
    intro ⟨z⟩ h
    have hz0 : sigmaVal 2 (⟨z⟩ : NEll 2 (ZMod 18)) = 0 :=
      (sigmaVal_eq_zero_iff_isAbsorbing ⟨z⟩).mpr h
    clear h
    revert z hz0
    decide
  have hunit_iff : ∀ a : NEll 2 (ZMod 18), IsCircUnit 2 a ↔ a.val.val % 2 = 0 := by
    rintro ⟨a⟩
    rw [isCircUnit_iff_isUnit_sigmaVal]
    fin_cases a <;> decide
  have hnoirred : ∀ p : NEll 2 (ZMod 18), ¬ IsNaryIrreducible 2 p := by
    rintro ⟨p⟩ hp
    have hnu : p.val % 2 ≠ 0 := fun hev ↦ hp.1 ((hunit_iff ⟨p⟩).mpr hev)
    have hmul : (⟨p⟩ : NEll 2 (ZMod 18)) = NaryEllipticRing.circ 2 ⟨9⟩ ⟨p⟩ := by
      clear hp
      revert p hnu
      decide
    rcases hp.2 ⟨9⟩ ⟨p⟩ hmul with h9 | hp'
    · exact absurd ((hunit_iff ⟨9⟩).mp h9) (by decide)
    · exact hnu ((hunit_iff ⟨p⟩).mp hp')
  have h9nu : ¬ IsCircUnit 2 (⟨9⟩ : NEll 2 (ZMod 18)) := by
    rw [hunit_iff]
    decide
  have h9sq : NaryEllipticRing.circ 2 (⟨9⟩ : NEll 2 (ZMod 18)) ⟨9⟩ = ⟨9⟩ := by decide
  refine ⟨haccp, hnoabs, hnoirred, h9nu, h9sq, ?_⟩
  rintro ⟨factors, hfac, heq⟩
  cases factors with
  | nil =>
    rw [circProd_nil] at heq
    have : (9 : ZMod 18) = 0 := congrArg NEll.val heq
    revert this
    decide
  | cons p _ =>
    exact hnoirred p (hfac p List.mem_cons_self)

/-- `NEll 2 ℚ` is `∘₂`-cancellative and satisfies ACCP, yet has no `∘₂`-irreducible elements
and its absorbing non-unit `⟨1/3⟩` admits no factorization into `∘₂`-irreducibles. -/
theorem erratum2_rat_cancellative_accp_no_irred :
    let _ : Fact (2 ≤ 2) := ⟨by decide⟩
    IsNaryCancellative 2 (NEll 2 ℚ) ∧
    SatisfiesACCP 2 (NEll 2 ℚ) ∧
    (∀ p : NEll 2 ℚ, ¬ IsNaryIrreducible 2 p) ∧
    ¬ IsCircUnit 2 (⟨1 / 3⟩ : NEll 2 ℚ) ∧
    ¬ ∃ factors : List (NEll 2 ℚ),
        (∀ p ∈ factors, IsNaryIrreducible 2 p) ∧
        (⟨1 / 3⟩ : NEll 2 ℚ) = circProd 2 factors := by
  dsimp only
  let _ : Fact (2 ≤ 2) := ⟨by decide⟩
  have hunit3 : IsUnit ((2 + 1 : ℕ) : ℚ) := by norm_num
  have hcan : IsNaryCancellative 2 (NEll 2 ℚ) :=
    (InvertibleCase.isNaryCancellative_iff_isDomain hunit3).mpr inferInstance
  have hlt_top : ∀ {a b : NEll 2 ℚ},
      NaryEllipticIdeal.principal 2 b < NaryEllipticIdeal.principal 2 a →
      IsCircUnit 2 a ∧ sigmaVal 2 b = 0 := by
    intro a b hlt
    have hnb_unit : ¬ IsCircUnit 2 b := by
      intro hb
      have htop : NaryEllipticIdeal.principal 2 b = ⊤ :=
        NaryEllipticIdeal.principal_eq_top_iff.mpr hb
      rw [htop] at hlt
      exact hlt.not_ge fun x _ ↦ NaryEllipticIdeal.mem_top
    have hb0 : sigmaVal 2 b = 0 := by
      by_contra hne
      exact hnb_unit ((isCircUnit_iff_isUnit_sigmaVal b).mpr (Ne.isUnit hne))
    have hna0 : sigmaVal 2 a ≠ 0 := by
      intro ha0
      have hsub : NaryEllipticIdeal.principal 2 a ≤ NaryEllipticIdeal.principal 2 b := by
        rw [NaryEllipticIdeal.principal_le_iff, circDvd_iff_sigmaVal_dvd, ha0, hb0]
      exact hlt.not_ge hsub
    exact ⟨(isCircUnit_iff_isUnit_sigmaVal a).mpr (Ne.isUnit hna0), hb0⟩
  have haccp : SatisfiesACCP 2 (NEll 2 ℚ) := by
    refine ⟨fun x ↦ Acc.intro x fun y hyx ↦ Acc.intro y fun z hzy ↦ ?_⟩
    exfalso
    have hyu := (hlt_top hyx).1
    have hy0 := (hlt_top hzy).2
    have hyne : sigmaVal 2 y ≠ 0 :=
      ((isCircUnit_iff_isUnit_sigmaVal y).mp hyu).ne_zero
    exact hyne hy0
  have hnoirred : ∀ p : NEll 2 ℚ, ¬ IsNaryIrreducible 2 p := by
    intro p hp
    have hp0 : sigmaVal 2 p = 0 := by
      by_contra hne
      exact hp.1 ((isCircUnit_iff_isUnit_sigmaVal p).mpr (Ne.isUnit hne))
    have hp_abs : IsAbsorbing 2 p := (sigmaVal_eq_zero_iff_isAbsorbing p).mp hp0
    rcases hp.2 p p (hp_abs p).symm with h | h <;> exact hp.1 h
  have h13_nu : ¬ IsCircUnit 2 (⟨1 / 3⟩ : NEll 2 ℚ) := by
    rw [isCircUnit_iff_isUnit_sigmaVal]
    have hsig : sigmaVal 2 (⟨1 / 3⟩ : NEll 2 ℚ) = 0 := by norm_num [sigmaVal]
    rw [hsig]
    exact not_isUnit_zero
  refine ⟨hcan, haccp, hnoirred, h13_nu, ?_⟩
  rintro ⟨factors, hfac, heq⟩
  cases factors with
  | nil =>
    rw [circProd_nil] at heq
    have : (1 / 3 : ℚ) = 0 := congrArg NEll.val heq
    norm_num at this
  | cons p _ =>
    exact hnoirred p (hfac p List.mem_cons_self)

/-! ### Item 3: Sections 3.4 & 9.2 Primes vs Irreducibles for Absorbing and Unit-Associated Norms -/

/-- In the `∘₂`-cancellative ring `NEll 2 ℚ`, `⟨1/3⟩` is `∘₂`-prime yet not
`∘₂`-irreducible. -/
theorem erratum3_rat_absorbing_prime_not_irreducible :
    let _ : Fact (2 ≤ 2) := ⟨by decide⟩
    IsNaryCancellative 2 (NEll 2 ℚ) ∧
    IsNaryPrime 2 (⟨1 / 3⟩ : NEll 2 ℚ) ∧
    ¬ IsNaryIrreducible 2 (⟨1 / 3⟩ : NEll 2 ℚ) := by
  dsimp only
  let _ : Fact (2 ≤ 2) := ⟨by decide⟩
  have hunit3 : IsUnit ((2 + 1 : ℕ) : ℚ) := by norm_num
  have hcan : IsNaryCancellative 2 (NEll 2 ℚ) :=
    (InvertibleCase.isNaryCancellative_iff_isDomain hunit3).mpr inferInstance
  have hsig0 : sigmaVal 2 (⟨1 / 3⟩ : NEll 2 ℚ) = 0 := by norm_num [sigmaVal]
  have hpr : IsNaryPrime 2 (⟨1 / 3⟩ : NEll 2 ℚ) := by
    rw [isNaryPrime_iff_sigmaVal, hsig0]
    refine ⟨not_isUnit_zero, fun s t _ _ hst ↦ ?_⟩
    rcases mul_eq_zero.mp (zero_dvd_iff.mp hst) with rfl | rfl
    · exact Or.inl dvd_rfl
    · exact Or.inr dvd_rfl
  have hnirr : ¬ IsNaryIrreducible 2 (⟨1 / 3⟩ : NEll 2 ℚ) := by
    intro hirr
    have habs : IsAbsorbing 2 (⟨1 / 3⟩ : NEll 2 ℚ) :=
      (sigmaVal_eq_zero_iff_isAbsorbing ⟨1 / 3⟩).mp hsig0
    rcases hirr.2 ⟨1 / 3⟩ ⟨1 / 3⟩ (habs ⟨1 / 3⟩).symm with hu | hu <;>
      exact hirr.1 hu
  exact ⟨hcan, hpr, hnirr⟩

/-- In the `∘ₙ`-cancellative ring `NEll n ℤ[1/(n+1)]`, `zeroElem` is `∘ₙ`-prime yet not
`∘ₙ`-irreducible. -/
theorem erratum3_intLoc_zeroElem_prime_not_irreducible (n : ℕ) [Fact (2 ≤ n)] :
    IsNaryCancellative n (NEll n (InvertibleCase.IntLoc n)) ∧
    IsNaryPrime n (InvertibleCase.zeroElem n (InvertibleCase.IntLoc n)
      (InvertibleCase.isUnit_intLoc n)) ∧
    ¬ IsNaryIrreducible n (InvertibleCase.zeroElem n (InvertibleCase.IntLoc n)
      (InvertibleCase.isUnit_intLoc n)) :=
  ⟨(InvertibleCase.isNaryCancellative_iff_isDomain (InvertibleCase.isUnit_intLoc n)).mpr
      inferInstance,
    InvertibleCase.isNaryPrime_zeroElem_intLoc n⟩

/-- In `NEll 2 ℤ[1/3]`, an element `p` with `Σ₂(p) = 15 = 3 * 5` is both `∘₂`-irreducible and
`∘₂`-prime (since `3` is a unit so `15` is associated to `5`), yet `Σ₂(p)` is not literally a
rational prime `q : ℕ`. -/
theorem erratum3_intLoc_prime_norm_not_nat_prime :
    let _ : Fact (2 ≤ 2) := ⟨by decide⟩
    let p : NEll 2 (InvertibleCase.IntLoc 2) :=
      (InvertibleCase.sigmaNormEquiv 2 (InvertibleCase.IntLoc 2)
        (InvertibleCase.isUnit_intLoc 2)).symm (15 : InvertibleCase.IntLoc 2)
    IsNaryIrreducible 2 p ∧
    IsNaryPrime 2 p ∧
    ¬ ∃ q : ℕ, q.Prime ∧ sigmaVal 2 p = (q : InvertibleCase.IntLoc 2) := by
  dsimp only
  let _ : Fact (2 ≤ 2) := ⟨by decide⟩
  let R := InvertibleCase.IntLoc 2
  let hU := InvertibleCase.isUnit_intLoc 2
  let p : NEll 2 R := (InvertibleCase.sigmaNormEquiv 2 R hU).symm (15 : R)
  have hinj : Function.Injective (algebraMap ℤ R) :=
    IsLocalization.injective (M := Submonoid.powers ((2 + 1 : ℕ) : ℤ)) R (by
      rintro z ⟨k, rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k (by positivity)))
  have hp_sig : sigmaVal 2 p = (15 : R) :=
    InvertibleCase.sigmaVal_sigmaNormEquiv_symm hU (15 : R)
  have hp0 : sigmaVal 2 p ≠ 0 := by
    rw [hp_sig]
    intro h0
    have hz : algebraMap ℤ R (15 : ℤ) = algebraMap ℤ R 0 := by simpa using h0
    have h15 : (15 : ℤ) = 0 := hinj hz
    omega
  have hassoc : Associated (sigmaVal 2 p) (5 : R) := by
    rw [hp_sig]
    refine ⟨hU.unit⁻¹, ?_⟩
    have h15 : (15 : R) = (5 : R) * ((2 + 1 : ℕ) : R) := by norm_num
    rw [h15, mul_assoc]
    change (5 : R) * ((hU.unit : R) * ((hU.unit⁻¹ : Rˣ) : R)) = (5 : R)
    rw [Units.mul_inv, mul_one]
  have hpr : IsNaryPrime 2 p :=
    (InvertibleCase.isNaryIrreducible_iff_isNaryPrime_iff_associated_prime_intLoc
      2 p hp0).2.mpr ⟨5, by decide, by decide, hassoc⟩
  have hirr : IsNaryIrreducible 2 p :=
    (InvertibleCase.isNaryIrreducible_iff_isNaryPrime_intLoc 2 p hp0).mpr hpr
  refine ⟨hirr, hpr, ?_⟩
  rintro ⟨q, hq, hqp⟩
  rw [hp_sig] at hqp
  have hq_alg : algebraMap ℤ R (15 : ℤ) = algebraMap ℤ R (q : ℤ) := by simpa using hqp
  have hq15 : (15 : ℤ) = (q : ℤ) := hinj hq_alg
  have h15 : q = 15 := by omega
  subst h15
  exact absurd hq (by decide)

/-! ### Item 4: Section 4.4 Injectivity of `Σₙ` (`lem:sigma_image`) -/

/-- For `R = ZMod 6` and `n = 2`, `(2 + 1 : ZMod 6) ≠ 0`, yet `Σ₂` is not injective since
`Σ₂(⟨0⟩) = 1 = Σ₂(⟨2⟩)`. -/
theorem erratum4_sigmaVal_not_injective_zmod6 :
    ((2 + 1 : ℕ) : ZMod 6) ≠ 0 ∧
    sigmaVal 2 (⟨0⟩ : NEll 2 (ZMod 6)) = sigmaVal 2 (⟨2⟩ : NEll 2 (ZMod 6)) ∧
    (⟨0⟩ : NEll 2 (ZMod 6)) ≠ ⟨2⟩ := by
  refine ⟨by decide, by decide, ?_⟩
  intro h
  have hv := congrArg NEll.val h
  revert hv
  decide

/-! ### Item 5: Section 4.5 Localization Under `∘ₙ` vs Classical Multiplication -/

/-- The classical multiplicative submonoid `Submonoid.powers (3 : ℤ)` is not closed under
`∘₂` in `NEll 2 ℤ` (`3 ∘₂ 3 = -21`), nor is `1` its `∘₂`-identity. -/
theorem erratum5_powers_three_not_closed_under_circ :
    let _ : Fact (2 ≤ 2) := ⟨by decide⟩
    let T : Submonoid ℤ := Submonoid.powers (3 : ℤ)
    (3 : ℤ) ∈ T ∧
    (NaryEllipticRing.circ 2 (⟨3⟩ : NEll 2 ℤ) ⟨3⟩).val ∉ T ∧
    (⟨1⟩ : NEll 2 ℤ) ≠ NaryEllipticRing.one 2 := by
  dsimp only
  let _ : Fact (2 ≤ 2) := ⟨by decide⟩
  refine ⟨⟨1, pow_one 3⟩, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    have hcirc : (NaryEllipticRing.circ 2 (⟨3⟩ : NEll 2 ℤ) ⟨3⟩).val = -21 := by decide
    rw [hcirc] at hk
    dsimp only at hk
    have hnonneg : (0 : ℤ) ≤ (3 : ℤ) ^ k := by positivity
    rw [hk] at hnonneg
    omega
  · intro h
    have hv := congrArg NEll.val h
    revert hv
    decide

/-- `NEll 2 (Localization.Away (3 : ℤ))` contains an absorbing element, whereas for every
`∘₂`-submonoid `U` of `(NEll 2 ℤ, ∘₂, ⟨0⟩)`, `Localization U` (under `locNaryEllipticRing`) has
no absorbing element and therefore cannot be isomorphic to `NEll 2 (Localization.Away 3)`. -/
theorem erratum5_no_equiv_localization_int_circ_to_intLoc3 :
    let _ : Fact (2 ≤ 2) := ⟨by decide⟩
    let _ := NaryEllipticRing.toCommMonoid 2 (NEll 2 ℤ)
    (∃ z : NEll 2 (Localization.Away (3 : ℤ)), IsAbsorbing 2 z) ∧
    (∀ U : Submonoid (NEll 2 ℤ),
      let _ := locNaryEllipticRing 2 ℤ U
      (¬ ∃ z : Localization U, IsAbsorbing 2 z) ∧
      ¬ Nonempty (NaryEllipticRingEquiv 2 (Localization U)
        (NEll 2 (Localization.Away (3 : ℤ))))) := by
  dsimp only
  let _ : Fact (2 ≤ 2) := ⟨by decide⟩
  let _ := NaryEllipticRing.toCommMonoid 2 (NEll 2 ℤ)
  have hunit3 : IsUnit ((2 + 1 : ℕ) : Localization.Away (3 : ℤ)) := by
    simpa [map_natCast] using
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (3 : ℤ)) (3 : ℤ)
  refine ⟨⟨InvertibleCase.zeroElem 2 (Localization.Away (3 : ℤ)) hunit3,
      (InvertibleCase.isZeroElement_zeroElem 2 (Localization.Away (3 : ℤ)) hunit3).1⟩, ?_⟩
  intro U
  let _ := locNaryEllipticRing 2 ℤ U
  have hno_abs : ¬ ∃ z : Localization U, IsAbsorbing 2 z := by
    rintro ⟨z, hz⟩
    let e := locToNEllEquiv 2 ℤ U
    let w := e z
    have hw_abs : IsAbsorbing 2 w := by
      intro b
      have heq := hz (e.symm b)
      have hmap := congrArg e heq
      change e (NaryEllipticRing.circ 2 z (e.toEquiv.symm b)) = e z at hmap
      rw [e.map_circ] at hmap
      have hinv : e (e.toEquiv.symm b) = b := e.toEquiv.apply_symm_apply b
      rw [hinv] at hmap
      exact hmap
    have hw0 : sigmaVal 2 w = 0 := (sigmaVal_eq_zero_iff_isAbsorbing w).mpr hw_abs
    obtain ⟨w_val⟩ := w
    induction w_val using Localization.induction_on with | H x =>
    rcases x with ⟨r, d⟩
    obtain ⟨u, _, hdu⟩ := d.2
    have hmul : ((3 : ℕ) : Localization (sigmaImageSubmonoid 2 ℤ U)) *
        Localization.mk r d = 1 := by
      have hsub : 1 - ((3 : ℕ) : Localization (sigmaImageSubmonoid 2 ℤ U)) *
          Localization.mk r d = 0 := hw0
      exact (sub_eq_zero.mp hsub).symm
    have h3 : ((3 : ℕ) : Localization (sigmaImageSubmonoid 2 ℤ U)) =
        Localization.mk (3 : ℤ) 1 := by
      simp [Localization.mk_one_eq_algebraMap]
    rw [h3, Localization.mk_mul, ← Localization.mk_one] at hmul
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hmul
    rcases hmul with ⟨⟨c, v, _, rfl⟩, hc⟩
    simp only [Submonoid.coe_one, sigmaHom_apply, one_mul, mul_one] at hc
    have hdvd : (3 : ℤ) ∣ sigmaVal 2 v * d.1 := ⟨sigmaVal 2 v * r, by linear_combination -hc⟩
    have hprime3 : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp (by decide)
    have hndvd : ∀ t : NEll 2 ℤ, ¬ (3 : ℤ) ∣ sigmaVal 2 t := by
      intro t ht
      have h1 : (3 : ℤ) ∣ 1 := by
        have heq : (1 : ℤ) = sigmaVal 2 t + (3 : ℤ) * t.val := by
          simp only [sigmaVal]; push_cast; ring
        rw [heq]
        exact dvd_add ht (dvd_mul_right _ _)
      exact hprime3.not_isUnit (isUnit_of_dvd_one h1)
    rcases hprime3.dvd_or_dvd hdvd with hv | hd
    · exact hndvd v hv
    · have hdu' : sigmaVal 2 u = d.1 := hdu
      rw [← hdu'] at hd
      exact hndvd u hd
  refine ⟨hno_abs, ?_⟩
  rintro ⟨e⟩
  let z0 := InvertibleCase.zeroElem 2 (Localization.Away (3 : ℤ)) hunit3
  have hz0 : IsAbsorbing 2 z0 :=
    (InvertibleCase.isZeroElement_zeroElem 2 (Localization.Away (3 : ℤ)) hunit3).1
  apply hno_abs
  refine ⟨e.symm z0, fun b ↦ ?_⟩
  apply e.injective
  change e (NaryEllipticRing.circ 2 (e.toEquiv.symm z0) b) = e (e.toEquiv.symm z0)
  rw [e.map_circ, show e (e.toEquiv.symm z0) = z0 from e.toEquiv.apply_symm_apply z0]
  exact hz0 (e b)

/-! ### Item 6: Section 7.2 Main Theorem (`thm:main` sentence 1 & proof) -/

/-- For `n = 4`, `⟨4⟩ : NEll 4 ℤ` is `∘₄`-prime (with `|Σ₄(4)| = 19` prime), whereas `4` is not
a classical prime. -/
theorem erratum6_naryPrime_not_nat_prime_four :
    let _ : Fact (2 ≤ 4) := ⟨by decide⟩
    IsNaryPrime 4 (⟨4⟩ : NEll 4 ℤ) ∧ ¬ Nat.Prime 4 ∧ ¬ Prime (4 : ℤ) := by
  dsimp only
  let _ : Fact (2 ≤ 4) := ⟨by decide⟩
  refine ⟨?_, by decide, ?_⟩
  · rw [IntArithmetic.isNaryPrime_int_iff]
    decide
  · rw [Int.prime_iff_natAbs_prime]
    decide

/-- For `n = 4`, both `3` and `11` (`11 ≡ 1 [MOD 5]`) are classical primes, yet neither
`⟨3⟩` nor `⟨11⟩` is `∘₄`-prime in `NEll 4 ℤ` (`|Σ₄(3)| = 14`, `|Σ₄(11)| = 54`). -/
theorem erratum6_nat_prime_not_naryPrime_three_and_eleven :
    let _ : Fact (2 ≤ 4) := ⟨by decide⟩
    Nat.Prime 3 ∧ ¬ IsNaryPrime 4 (⟨3⟩ : NEll 4 ℤ) ∧
    Nat.Prime 11 ∧ 11 ≡ 1 [MOD 5] ∧ ¬ IsNaryPrime 4 (⟨11⟩ : NEll 4 ℤ) := by
  dsimp only
  let _ : Fact (2 ≤ 4) := ⟨by decide⟩
  refine ⟨by decide, ?_, by decide, by decide, ?_⟩ <;>
  · rw [IntArithmetic.isNaryPrime_int_iff]
    decide

/-! ### Item 7: Section 8.1–8.3 Class Group Definition and Empty Ideal -/

/-- For `n = 4`, the prime-generated class group `ClassGroup.EllipticClassGroup 4` is not
isomorphic to `Additive ((ZMod 5)ˣ ⧸ {±1})` (being infinite while the unit quotient is finite). -/
theorem erratum7_no_classGroup_equiv_four :
    ¬ Nonempty (ClassGroup.EllipticClassGroup 4 ≃+ Additive (ClassGroup.zmodQuotGroup 4)) := by
  rintro ⟨e⟩
  have hfin_q : Finite (Additive (ClassGroup.zmodQuotGroup 4)) := inferInstance
  have hfin_cl : Finite (ClassGroup.EllipticClassGroup 4) := Finite.of_equiv _ e.symm.toEquiv
  exact ClassGroup.not_finite_ellipticClassGroup_four hfin_cl

/-- For `n = 4`, `J((6))` is the principal ideal `((-1))` in `NEll 4 ℤ`, yet its class in the
prime-generated class group `ClassGroup.EllipticClassGroup 4` is nonzero. -/
theorem erratum7_liftIdeal_six_principal_class_nonzero_four :
    let _ : Fact (2 ≤ 4) := ⟨by decide⟩
    have hm6 : 6 ∈ ClassGroup.idealMonoid 4 := ⟨by decide, by decide⟩
    liftIdeal 4 (Ideal.span {(6 : ℤ)}) = NaryEllipticIdeal.principal 4 (⟨-1⟩ : NEll 4 ℤ) ∧
    (QuotientAddGroup.mk (ClassGroup.ofNatIdeal 4 6 hm6) :
      ClassGroup.EllipticClassGroup 4) ≠ 0 := by
  dsimp only
  let _ : Fact (2 ≤ 4) := ⟨by decide⟩
  have hm6 : 6 ∈ ClassGroup.idealMonoid 4 := ⟨by decide, by decide⟩
  have hm2 : 2 ∈ ClassGroup.idealMonoid 4 := ⟨by decide, by decide⟩
  have hm3 : 3 ∈ ClassGroup.idealMonoid 4 := ⟨by decide, by decide⟩
  refine ⟨ClassGroup.liftIdeal_four_six_eq_principal_neg_one, ?_⟩
  have h23 : ClassGroup.ofNatIdeal 4 6 hm6 =
      FreeAbelianGroup.of ⟨2, by decide, by decide⟩ +
        FreeAbelianGroup.of ⟨3, by decide, by decide⟩ := by
    have hmul : ClassGroup.ofNatIdeal 4 (2 * 3) ((ClassGroup.idealMonoid 4).mul_mem hm2 hm3) =
        ClassGroup.ofNatIdeal 4 2 hm2 + ClassGroup.ofNatIdeal 4 3 hm3 :=
      ClassGroup.ofNatIdeal_mul 4 hm2 hm3
    rw [ClassGroup.ofNatIdeal_prime 4 hm2 (by decide),
      ClassGroup.ofNatIdeal_prime 4 hm3 (by decide)] at hmul
    exact hmul
  intro h0
  rw [QuotientAddGroup.eq_zero_iff, h23] at h0
  exact ClassGroup.two_add_three_notMem_principalSubgroup_four h0

/-- The empty `n`-ary elliptic ideal `⊥` of `NEll n ℤ` cannot be written as a finite product of
prime lifts `liftIdeal n (Ideal.span {(p : ℤ)})` with `p.Prime ∧ ¬ p ∣ n + 1`. -/
theorem erratum7_bot_ideal_not_prod_liftIdeal_primes (n : ℕ) [Fact (2 ≤ n)]
    (l : List ℕ) (hl : ∀ p ∈ l, p.Prime ∧ ¬ p ∣ n + 1) :
    (⊥ : NaryEllipticIdeal n (NEll n ℤ)) ≠
      (l.map fun p : ℕ ↦ liftIdeal n (Ideal.span {(p : ℤ)})).prod := by
  intro heq
  have hl_mem : ∀ p ∈ l, p ∈ ClassGroup.idealMonoid n := fun p hp ↦
    ⟨(hl p hp).1.pos, (hl p hp).1.coprime_iff_not_dvd.mpr (hl p hp).2⟩
  have hprod_mem : l.prod ∈ ClassGroup.idealMonoid n := by
    clear heq
    induction l with
    | nil => exact (ClassGroup.idealMonoid n).one_mem
    | cons p ps ih =>
      rw [List.prod_cons]
      exact (ClassGroup.idealMonoid n).mul_mem
        (hl_mem p List.mem_cons_self)
        (ih (fun q hq ↦ hl q (List.mem_cons_of_mem p hq))
          (fun q hq ↦ hl_mem q (List.mem_cons_of_mem p hq)))
  rw [← ClassGroup.liftIdeal_int_list_prod n l hl_mem] at heq
  obtain ⟨x, hx⟩ := ClassGroup.liftIdeal_int_nonempty_of_mem hprod_mem
  rw [← heq] at hx
  exact NaryEllipticIdeal.mem_bot hx

end Errata

end Papers.arxiv_2605_16974
