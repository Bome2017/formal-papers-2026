module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shihan Kanungo, "Classifying Groups of
   Certain Orders", arXiv:2606.25230 (v1), https://arxiv.org/abs/2606.25230. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25230.SemidirectProduct
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Totient

import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.ZGroup
import Mathlib.GroupTheory.Sylow
import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.Data.ZMod.Divisibility
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Subgroups

/-!
# Hölder's Enumeration Formula and Squarefree Group Bounds

This module formalizes Hölder's 1895 formula for the number of groups of squarefree order `n` and
the explicit upper bounds `f(n) ≤ φ(n)`, `f(n) ≤ n ^ 4`, `f(n) < n` (`n > 1`), and `f(n) < n / 2`
(even `n > 2`) from Section 7 of *Classifying Groups of Certain Orders* by Shihan Kanungo
(`arXiv:2606.25230v1`, lines 545–559). All proofs hold under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2606_25230.congrOnePrimeCount`, `Papers.arxiv_2606_25230.holderTerm`,
  `Papers.arxiv_2606_25230.holderFormula`: Hölder's 1895 enumeration sum over divisors `m ∣ n`.
- `Papers.arxiv_2606_25230.numGroups_eq_holderFormula`: Theorem 7.1 (Hölder, 1895), establishing
  `Group.numGroups n = holderFormula n` for every squarefree `n`.
- `Papers.arxiv_2606_25230.numGroups_le_totient_of_squarefree`,
  `Papers.arxiv_2606_25230.holderFormula_le_totient_of_squarefree`,
  `Papers.arxiv_2606_25230.numGroups_le_pow_four_of_squarefree`,
  `Papers.arxiv_2606_25230.numGroups_lt_self_of_squarefree`,
  `Papers.arxiv_2606_25230.numGroups_lt_half_of_even_squarefree`: totient, McIver–Neumann,
  sublinear, and half-order upper bounds for squarefree `n`.
- `Papers.arxiv_2606_25230.erratum_numGroups_two_eq_half`: boundary witness at `n = 2` where
  `Group.numGroups 2 = Nat.totient 2 = 2 / 2 = 1`.

## Source correspondence

- `groups.tex` Section 7
  (`\section{Further Results and Conjectures}`, lines 545–559): Theorem 7.1 (Hölder, 1895) and
  the squarefree bounds `f(n) ≤ n ^ 4`, `f(n) ≤ φ(n) < n` (`n > 1`), and `f(n) ≤ φ(n) < n / 2`
  (even `n > 2`).

## Formalization notes

- Section 7 (`groups.tex`, line 558) asserts `f(n) ≤ φ(n) < n / 2` for every even squarefree `n`.
  At `n = 2` (which is even and squarefree), `f(2) = φ(2) = 1 = 2 / 2`
  (`erratum_numGroups_two_eq_half`); the strict inequality `f(n) < n / 2` holds for all even
  squarefree `n > 2` (`numGroups_lt_half_of_even_squarefree`).
-/

public section

namespace Papers.arxiv_2606_25230

open scoped SemidirectProduct

/-! ### Hölder's 1895 Formula Definitions and Small Evaluations -/

/-- The number of prime divisors `q` of `m` satisfying `q ≡ 1 [MOD p]`. -/
@[expose] def congrOnePrimeCount (m p : ℕ) : ℕ :=
  (m.primeFactors.filter (fun q ↦ q ≡ 1 [MOD p])).card

/-- Definitional unfolding of `congrOnePrimeCount`. -/
theorem congrOnePrimeCount_def (m p : ℕ) :
    congrOnePrimeCount m p = (m.primeFactors.filter (fun q ↦ q ≡ 1 [MOD p])).card :=
  rfl

/-- `congrOnePrimeCount 1 p = 0` for every `p`. -/
@[simp]
theorem congrOnePrimeCount_one (p : ℕ) : congrOnePrimeCount 1 p = 0 := by
  simp [congrOnePrimeCount]

/-- `congrOnePrimeCount 0 p = 0` for every `p`. -/
@[simp]
theorem congrOnePrimeCount_zero (p : ℕ) : congrOnePrimeCount 0 p = 0 := by
  simp [congrOnePrimeCount]

/-- Evaluation of `congrOnePrimeCount` at a prime `q`. -/
theorem congrOnePrimeCount_prime {q p : ℕ} (hq : q.Prime) :
    congrOnePrimeCount q p = if q ≡ 1 [MOD p] then 1 else 0 := by
  rw [congrOnePrimeCount_def, hq.primeFactors, Finset.filter_singleton]
  split_ifs <;> simp

/-- The summand corresponding to divisor `m` in Hölder's 1895 formula for `n`:
`∏ p ∈ (n / m).primeFactors, (p ^ congrOnePrimeCount m p - 1) / (p - 1)`. -/
@[expose] def holderTerm (n m : ℕ) : ℕ :=
  ∏ p ∈ (n / m).primeFactors, (p ^ congrOnePrimeCount m p - 1) / (p - 1)

/-- Definitional unfolding of `holderTerm`. -/
theorem holderTerm_def (n m : ℕ) :
    holderTerm n m = ∏ p ∈ (n / m).primeFactors, (p ^ congrOnePrimeCount m p - 1) / (p - 1) :=
  rfl

/-- For `n ≠ 0`, `holderTerm n n = 1`. -/
@[simp]
theorem holderTerm_self {n : ℕ} (hn : n ≠ 0) : holderTerm n n = 1 := by
  simp [holderTerm, Nat.div_self (Nat.pos_of_ne_zero hn)]

/-- Hölder's 1895 formula for the number of groups of squarefree order `n`:
`∑ m ∈ n.divisors, ∏ p ∈ (n / m).primeFactors, (p ^ congrOnePrimeCount m p - 1) / (p - 1)`. -/
@[expose] def holderFormula (n : ℕ) : ℕ :=
  ∑ m ∈ n.divisors, holderTerm n m

/-- Definitional unfolding of `holderFormula`. -/
theorem holderFormula_def (n : ℕ) :
    holderFormula n = ∑ m ∈ n.divisors, holderTerm n m :=
  rfl

/-- `holderFormula 0 = 0`. -/
@[simp]
theorem holderFormula_zero : holderFormula 0 = 0 := by
  simp [holderFormula]

/-- `holderFormula 1 = 1`. -/
@[simp]
theorem holderFormula_one : holderFormula 1 = 1 := by
  simp [holderFormula]

/-- For every prime `p`, `holderFormula p = 1`. -/
@[simp]
theorem holderFormula_prime {p : ℕ} (hp : p.Prime) : holderFormula p = 1 := by
  rw [holderFormula_def, hp.divisors, Finset.sum_pair hp.one_lt.ne]
  have h1 : holderTerm p 1 = 0 := by
    rw [holderTerm_def, Nat.div_one, hp.primeFactors, Finset.prod_singleton,
      congrOnePrimeCount_one, pow_zero, Nat.sub_self, Nat.zero_div]
  rw [h1, holderTerm_self hp.ne_zero, zero_add]

private lemma primeFactors_six : (6 : ℕ).primeFactors = {2, 3} := by
  have h : (6 : ℕ) = 2 * 3 := rfl
  rw [h, Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.prime_two.primeFactors,
    Nat.prime_three.primeFactors]
  rfl

private lemma primeFactors_twenty_one : (21 : ℕ).primeFactors = {3, 7} := by
  have h : (21 : ℕ) = 3 * 7 := rfl
  rw [h, Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.prime_three.primeFactors,
    (by decide : Nat.Prime 7).primeFactors]
  rfl

/-- Concrete check `holderFormula 6 = 2`. -/
@[simp]
theorem holderFormula_six : holderFormula 6 = 2 := by
  have hdiv : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
  simp only [holderFormula_def, hdiv,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 6} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 6} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({6} : Finset ℕ)), Finset.sum_singleton]
  norm_num
  simp only [holderTerm_def, congrOnePrimeCount_def, Nat.div_one, primeFactors_six,
    Nat.prime_two.primeFactors, Nat.prime_three.primeFactors, Nat.primeFactors_one]
  decide

/-- Concrete check `holderFormula 21 = 2`. -/
@[simp]
theorem holderFormula_twenty_one : holderFormula 21 = 2 := by
  have hdiv : (21 : ℕ).divisors = {1, 3, 7, 21} := by decide
  have hp7 : (7 : ℕ).primeFactors = {7} := (by decide : Nat.Prime 7).primeFactors
  simp only [holderFormula_def, hdiv,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({3, 7, 21} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({7, 21} : Finset ℕ)),
    Finset.sum_insert (by decide : (7 : ℕ) ∉ ({21} : Finset ℕ)), Finset.sum_singleton]
  norm_num
  simp only [holderTerm_def, congrOnePrimeCount_def, Nat.div_one, primeFactors_twenty_one,
    Nat.prime_three.primeFactors, hp7, Nat.primeFactors_one]
  decide

/-! ### Finite Cyclic and Abelian Subgroup Counting Helpers -/

/-- In a finite cyclic group `C`, two elements of the same order generate the same cyclic
subgroup. -/
private lemma zpowers_eq_of_orderOf_eq {C : Type*} [Group C] [IsCyclic C] [Finite C]
    {a b : C} (hord : orderOf a = orderOf b) :
    Subgroup.zpowers a = Subgroup.zpowers b := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
  obtain ⟨i, hi⟩ := mem_powers_iff_mem_zpowers.mpr (hg a)
  obtain ⟨j, hj⟩ := mem_powers_iff_mem_zpowers.mpr (hg b)
  dsimp only at hi hj
  rw [← hi, ← hj, ← zpow_natCast, ← zpow_natCast, Subgroup.zpowers_eq_zpowers_iff',
    Int.gcd_natCast_natCast, Int.gcd_natCast_natCast, Nat.gcd_comm i, Nat.gcd_comm j]
  rw [← hi, ← hj, orderOf_pow, orderOf_pow] at hord
  have hpos : 0 < orderOf g := orderOf_pos g
  have hdiv1 : (orderOf g).gcd i ∣ orderOf g := Nat.gcd_dvd_left _ _
  have hdiv2 : (orderOf g).gcd j ∣ orderOf g := Nat.gcd_dvd_left _ _
  have h1 := Nat.div_mul_cancel hdiv1
  have h2 := Nat.div_mul_cancel hdiv2
  rw [hord] at h1
  exact mul_left_cancel₀ (Nat.div_pos (Nat.le_of_dvd hpos hdiv2)
    (Nat.gcd_pos_of_pos_left j hpos)).ne' (h1.trans h2.symm)

/-- In a finite cyclic group `C`, the number of solutions to `x ^ p = 1` for a prime `p` is `p`
if `p ∣ Nat.card C` and `1` otherwise. -/
private lemma card_prime_torsion_of_isCyclic {C : Type*} [Group C] [IsCyclic C] [Finite C]
    {p : ℕ} (hp : p.Prime) :
    Nat.card {x : C // x ^ p = 1} = if p ∣ Nat.card C then p else 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Fintype C := Fintype.ofFinite C
  split_ifs with hdvd
  · have hdvd' : p ∣ Fintype.card C := by rwa [← Nat.card_eq_fintype_card]
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card p hdvd'
    have hsub : {x : C // x ^ p = 1} ≃ Subgroup.zpowers a :=
      { toFun := fun x ↦ ⟨x.1, by
          by_cases hx1 : x.1 = 1
          · rw [hx1]
            exact (Subgroup.zpowers a).one_mem
          · have hordx : orderOf x.1 = p := orderOf_eq_prime x.2 hx1
            rw [← zpowers_eq_of_orderOf_eq (hordx.trans ha.symm)]
            exact Subgroup.mem_zpowers x.1⟩
        invFun := fun y ↦ ⟨y.1, by
          have hy : orderOf y.1 ∣ p := by
            have h1 := orderOf_dvd_natCard y
            rw [← Subgroup.orderOf_coe, Nat.card_zpowers, ha] at h1
            exact h1
          exact orderOf_dvd_iff_pow_eq_one.mp hy⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr hsub, Nat.card_zpowers, ha]
  · have huniq : Unique {x : C // x ^ p = 1} :=
      { default := ⟨1, one_pow p⟩
        uniq := fun x ↦ by
          apply Subtype.ext
          by_contra hx1
          have hord : orderOf x.1 = p := orderOf_eq_prime x.2 hx1
          exact hdvd (hord ▸ orderOf_dvd_natCard x.1) }
    exact Nat.card_unique

/-- For squarefree `m` and prime `p`, the `p`-torsion of `MulAut (Multiplicative (ZMod m))` has
cardinality `p ^ congrOnePrimeCount m p`. -/
private lemma card_prime_torsion_mulAut_zmod {m p : ℕ} (hsq : Squarefree m) (hp : p.Prime) :
    Nat.card {u : MulAut (Multiplicative (ZMod m)) // u ^ p = 1} = p ^ congrOnePrimeCount m p := by
  have hm : m ≠ 0 := hsq.ne_zero
  have : NeZero m := ⟨hm⟩
  let e : MulAut (Multiplicative (ZMod m)) ≃* Π q : m.primeFactors, (ZMod q.1)ˣ :=
    (mulAutZModMulEquivUnits m).trans ((ZMod.unitsEquivPi hm).trans
      (MulEquiv.piCongrRight fun q ↦ by
        have hq : q.1.Prime := Nat.prime_of_mem_primeFactors q.2
        have hfact : m.factorization q.1 = 1 := by
          have hle : m.factorization q.1 ≤ 1 := by
            by_contra hgt
            have h2 : 2 ≤ m.factorization q.1 := by omega
            have hdvd : q.1 ^ 2 ∣ m :=
              (hq.pow_dvd_iff_le_factorization hm).mpr h2
            exact hq.ne_one (Nat.isUnit_iff.mp (hsq q.1 (sq q.1 ▸ hdvd)))
          have hge : 1 ≤ m.factorization q.1 :=
            Nat.Prime.factorization_pos_of_dvd hq hm (Nat.dvd_of_mem_primeFactors q.2)
          omega
        exact Units.mapEquiv (ZMod.ringEquivCongr (by rw [hfact, pow_one])).toMulEquiv))
  let etor : {u : MulAut (Multiplicative (ZMod m)) // u ^ p = 1} ≃
      Π q : m.primeFactors, {x : (ZMod q.1)ˣ // x ^ p = 1} :=
    { toFun := fun u q ↦ ⟨e u.1 q, by
        have h := congrFun (map_pow e u.1 p) q
        rw [u.2, map_one, Pi.one_apply, Pi.pow_apply] at h
        exact h.symm⟩
      invFun := fun v ↦ ⟨e.symm (fun q ↦ (v q).1), by
        apply e.injective
        rw [map_pow, e.apply_symm_apply, map_one]
        ext q
        simp only [Pi.pow_apply, Pi.one_apply, Units.val_pow_eq_pow_val, Units.val_one]
        exact congrArg Units.val (v q).2⟩
      left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.1)
      right_inv := fun v ↦ by
        ext q
        exact congrArg Units.val (congrFun (e.apply_symm_apply (fun r ↦ (v r).1)) q) }
  rw [Nat.card_congr etor, Nat.card_pi]
  have hfac : ∀ q : m.primeFactors,
      Nat.card {x : (ZMod q.1)ˣ // x ^ p = 1} = if q.1 ≡ 1 [MOD p] then p else 1 := by
    intro q
    have hq : q.1.Prime := Nat.prime_of_mem_primeFactors q.2
    have : Fact q.1.Prime := ⟨hq⟩
    have : IsCyclic (ZMod q.1)ˣ := ZMod.isCyclic_units_prime hq
    rw [card_prime_torsion_of_isCyclic hp]
    have hcard : Nat.card (ZMod q.1)ˣ = q.1 - 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hq]
    rw [hcard]
    have hiff : p ∣ q.1 - 1 ↔ q.1 ≡ 1 [MOD p] := by
      rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' hq.one_lt.le]
    simp only [hiff]
  simp only [hfac]
  rw [Finset.prod_coe_sort m.primeFactors (fun q ↦ if q ≡ 1 [MOD p] then p else 1),
    Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, congrOnePrimeCount_def]

/-- The subgroup of elements `x ∈ A` satisfying `x ^ p = 1` in a commutative group `U`. -/
private def pTorsionSubgroup {U : Type*} [CommGroup U] (A : Subgroup U) (p : ℕ) : Subgroup U where
  carrier := {x : U | x ∈ A ∧ x ^ p = 1}
  mul_mem' {x y} hx hy := by
    refine ⟨A.mul_mem hx.1 hy.1, ?_⟩
    rw [mul_pow, hx.2, hy.2, mul_one]
  one_mem' := ⟨A.one_mem, one_pow p⟩
  inv_mem' {x} hx := by
    refine ⟨A.inv_mem hx.1, ?_⟩
    change x⁻¹ ^ p = 1
    rw [inv_pow, hx.2, inv_one]

/-- In a finite commutative group `U`, if the `p`-torsion has cardinality `p ^ c` (`p` prime),
then `U` has `(p ^ c - 1) / (p - 1)` subgroups of cardinality `p`. -/
private lemma card_subgroup_of_card_prime_eq {U : Type*} [CommGroup U] [Finite U]
    {p : ℕ} (hp : p.Prime) {c : ℕ}
    (htor : Nat.card {u : U // u ^ p = 1} = p ^ c) :
    Nat.card {P : Subgroup U // Nat.card P = p} = (p ^ c - 1) / (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Fintype U := Fintype.ofFinite U
  classical
  let T : Subgroup U :=
    { carrier := {u : U | u ^ p = 1}
      mul_mem' := fun {a b} ha hb ↦ by
        change (a * b) ^ p = 1
        rw [mul_pow, ha, hb, mul_one]
      one_mem' := one_pow p
      inv_mem' := fun {a} ha ↦ by
        change a⁻¹ ^ p = 1
        rw [inv_pow, ha, inv_one] }
  have hT_card : Nat.card T = p ^ c := htor
  let S := {u : T // u ≠ 1}
  let Q := {P : Subgroup U // Nat.card P = p}
  have hS_card : Fintype.card S = p ^ c - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card, hT_card]
  let φ : S → Q := fun u ↦
    ⟨Subgroup.zpowers u.1.1, by
      rw [Nat.card_zpowers]
      exact orderOf_eq_prime u.1.2 (Subtype.coe_ne_coe.mpr u.2)⟩
  have hfib : ∀ P : Q, Fintype.card {u : S // φ u = P} = p - 1 := by
    intro P
    let e : {u : S // φ u = P} ≃ {x : P.1 // x ≠ 1} :=
      { toFun := fun u ↦ ⟨⟨u.1.1.1, by
          have hmem : u.1.1.1 ∈ Subgroup.zpowers u.1.1.1 := Subgroup.mem_zpowers _
          have heq : Subgroup.zpowers u.1.1.1 = P.1 := congrArg Subtype.val u.2
          rwa [heq] at hmem⟩,
          fun hx ↦ u.1.2 (Subtype.ext (congrArg (Subtype.val : P.1 → U) hx))⟩
        invFun := fun x ↦
          have hx_pow : x.1.1 ^ p = 1 := by
            have hord : orderOf x.1 ∣ p := by
              have h1 := orderOf_dvd_natCard x.1
              rw [P.2] at h1
              exact h1
            exact orderOf_dvd_iff_pow_eq_one.mp (by simpa using hord)
          have hx_ne : x.1.1 ≠ 1 := Subtype.coe_ne_coe.mpr x.2
          ⟨⟨⟨x.1.1, hx_pow⟩, Subtype.coe_ne_coe.mp hx_ne⟩, by
            apply Subtype.ext
            have hle : Subgroup.zpowers x.1.1 ≤ P.1 :=
              Subgroup.zpowers_le.mpr x.1.2
            have hge : Nat.card P.1 ≤ Nat.card (Subgroup.zpowers x.1.1) := by
              rw [Nat.card_zpowers, orderOf_eq_prime hx_pow hx_ne, P.2]
            exact Subgroup.eq_of_le_of_card_ge hle hge⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card, P.2]
  have hsum : Fintype.card S = ∑ P : Q, Fintype.card {u : S // φ u = P} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv φ).symm
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  rw [hS_card] at hsum
  rw [Nat.card_eq_fintype_card]
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  exact Nat.eq_div_of_mul_eq_left hp1.ne' hsum.symm

/-- In a commutative group `U`, if `H ⊓ K = ⊥`, then
`Nat.card (H ⊔ K) = Nat.card H * Nat.card K`. -/
private lemma card_sup_of_inf_eq_bot {U : Type*} [CommGroup U] (H K : Subgroup U)
    (hinf : H ⊓ K = ⊥) :
    Nat.card (H ⊔ K : Subgroup U) = Nat.card H * Nat.card K := by
  let f : H × K →* U :=
    { toFun := fun p ↦ p.1.1 * p.2.1
      map_one' := mul_one 1
      map_mul' := fun p q ↦ mul_mul_mul_comm p.1.1 q.1.1 p.2.1 q.2.1 }
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    rintro ⟨a, b⟩ hab
    have hmem : a.1 ∈ H ⊓ K := by
      refine ⟨a.2, ?_⟩
      have ha_eq : a.1 = b.1⁻¹ := eq_inv_of_mul_eq_one_left hab
      rw [ha_eq]
      exact K.inv_mem b.2
    rw [hinf, Subgroup.mem_bot] at hmem
    have ha1 : a = 1 := Subtype.ext hmem
    subst ha1
    simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, OneMemClass.coe_one, one_mul] at hab
    exact Prod.ext rfl (Subtype.ext hab)
  have hfrange : f.range = H ⊔ K := by
    apply le_antisymm
    · rintro _ ⟨⟨a, b⟩, rfl⟩
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left a.2) (Subgroup.mem_sup_right b.2)
    · refine sup_le (fun a ha ↦ ⟨(⟨a, ha⟩, 1), mul_one a⟩) (fun b hb ↦ ⟨(1, ⟨b, hb⟩), one_mul b⟩)
  rw [← hfrange, Nat.card_congr (MonoidHom.ofInjective hfinj).symm.toEquiv, Nat.card_prod]

/-- In a finite commutative group `U`, any subgroup `A` of prime-divisible squarefree order `k` has
a unique subgroup of order `p` for each `p ∣ k`, equal to `pTorsionSubgroup A p`. -/
private lemma card_pTorsionSubgroup_eq_prime {U : Type*} [CommGroup U] [Finite U]
    {k p : ℕ} (hsq : Squarefree k) (hp : p.Prime) (hpk : p ∣ k)
    (A : Subgroup U) (hA : Nat.card A = k) :
    Nat.card (pTorsionSubgroup A p) = p := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Fintype A := Fintype.ofFinite A
  have hpk' : p ∣ Fintype.card A := by rwa [← Nat.card_eq_fintype_card, hA]
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card p hpk'
  have ha_ord : orderOf (a : U) = p := by simpa using ha
  have hle : Subgroup.zpowers (a : U) ≤ pTorsionSubgroup A p := by
    refine Subgroup.zpowers_le.mpr ⟨a.property, ?_⟩
    rw [← ha_ord, pow_orderOf_eq_one]
  have heq : Subgroup.zpowers (a : U) = pTorsionSubgroup A p := by
    refine le_antisymm hle fun y hy ↦ ?_
    by_contra hy_not
    have hy1 : y ≠ 1 := fun h1 ↦ hy_not (h1 ▸ (Subgroup.zpowers (a : U)).one_mem)
    have hy_ord : orderOf y = p := orderOf_eq_prime hy.2 hy1
    have hdisj : Subgroup.zpowers (a : U) ⊓ Subgroup.zpowers y = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      have hz_dvd : orderOf z ∣ p := by
        simpa [Nat.card_zpowers, ha_ord] using
          (orderOf_dvd_natCard (⟨z, hz.1⟩ : Subgroup.zpowers (a : U)))
      rcases (Nat.dvd_prime hp).mp hz_dvd with h1 | hp_eq
      · exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp h1)
      · exfalso
        have hz_gen : Subgroup.zpowers z = Subgroup.zpowers (a : U) :=
          Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hz.1)
            (by rw [Nat.card_zpowers, Nat.card_zpowers, hp_eq, ha_ord])
        have hy_gen : Subgroup.zpowers z = Subgroup.zpowers y :=
          Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hz.2)
            (by rw [Nat.card_zpowers, Nat.card_zpowers, hp_eq, hy_ord])
        rw [hz_gen] at hy_gen
        exact hy_not (hy_gen ▸ Subgroup.mem_zpowers y)
    have hsup_le : Subgroup.zpowers (a : U) ⊔ Subgroup.zpowers y ≤ A :=
      sup_le (Subgroup.zpowers_le.mpr a.property) (Subgroup.zpowers_le.mpr hy.1)
    have hsup_card : Nat.card (Subgroup.zpowers (a : U) ⊔ Subgroup.zpowers y : Subgroup U) =
        p ^ 2 := by
      rw [card_sup_of_inf_eq_bot _ _ hdisj, Nat.card_zpowers, Nat.card_zpowers, ha_ord, hy_ord, sq]
    have hdvd_sq : p ^ 2 ∣ k := by
      rw [← hA, ← hsup_card]
      exact Subgroup.card_dvd_of_le hsup_le
    exact hp.ne_one (Nat.isUnit_iff.mp (hsq p (sq p ▸ hdvd_sq)))
  rw [← heq, Nat.card_zpowers, ha_ord]

/-- In a commutative group `U`, the cardinality of the supremum `⨆ p ∈ s, P p` of subgroups
of distinct prime orders `p ∈ s` equals `∏ p ∈ s, p`. -/
private lemma card_iSup_prime_subgroups {U : Type*} [CommGroup U]
    (s : Finset ℕ) (P : ℕ → Subgroup U)
    (hs : ∀ p ∈ s, p.Prime) (hP : ∀ p ∈ s, Nat.card (P p) = p) :
    Nat.card (⨆ p ∈ s, P p : Subgroup U) = ∏ p ∈ s, p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have ha_prime : a.Prime := hs a (Finset.mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, p.Prime := fun p hp ↦ hs p (Finset.mem_insert_of_mem hp)
    have hPs : ∀ p ∈ s, Nat.card (P p) = p := fun p hp ↦ hP p (Finset.mem_insert_of_mem hp)
    rw [Finset.iSup_insert, Finset.prod_insert ha]
    have hcop : Nat.Coprime (Nat.card (P a)) (Nat.card (⨆ p ∈ s, P p : Subgroup U)) := by
      rw [hP a (Finset.mem_insert_self a s), ih hs_prime hPs]
      refine Nat.Coprime.prod_right fun p hp ↦ ?_
      exact (Nat.coprime_primes ha_prime (hs_prime p hp)).mpr (fun h ↦ ha (h ▸ hp))
    have hdisj : (P a) ⊓ (⨆ p ∈ s, P p : Subgroup U) = ⊥ :=
      disjoint_iff.mp (Subgroup.disjoint_of_coprime_natCard hcop)
    rw [card_sup_of_inf_eq_bot (P a) (⨆ p ∈ s, P p : Subgroup U) hdisj,
      hP a (Finset.mem_insert_self a s), ih hs_prime hPs]

/-- Bijection between subgroups of squarefree order `k` in a finite commutative group `U` and
tuples of prime-order subgroups for `p ∈ k.primeFactors`. -/
private def subgroupSquarefreeEquivPi {U : Type*} [CommGroup U] [Finite U]
    {k : ℕ} (hsq : Squarefree k) :
    {A : Subgroup U // Nat.card A = k} ≃
      Π p : k.primeFactors, {P : Subgroup U // Nat.card P = p.1} where
  toFun A p :=
    ⟨pTorsionSubgroup A.1 p.1,
     card_pTorsionSubgroup_eq_prime hsq (Nat.prime_of_mem_primeFactors p.2)
       (Nat.dvd_of_mem_primeFactors p.2) A.1 A.2⟩
  invFun f :=
    ⟨⨆ p : k.primeFactors, (f p).1, by
      have hiSup : (⨆ p : k.primeFactors, (f p).1) =
          ⨆ p ∈ k.primeFactors, if hp : p ∈ k.primeFactors then (f ⟨p, hp⟩).1 else ⊥ := by
        rw [iSup_subtype]
        refine iSup_congr fun p ↦ iSup_congr fun hp ↦ ?_
        simp [hp]
      rw [hiSup, card_iSup_prime_subgroups k.primeFactors
        (fun p ↦ if hp : p ∈ k.primeFactors then (f ⟨p, hp⟩).1 else ⊥)
        (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
        (fun p hp ↦ by simp [hp, (f ⟨p, hp⟩).2])]
      exact Nat.prod_primeFactors_of_squarefree hsq⟩
  left_inv A := by
    apply Subtype.ext
    have hle : (⨆ p : k.primeFactors, pTorsionSubgroup A.1 p.1) ≤ A.1 :=
      iSup_le fun p x hx ↦ hx.1
    have hcard_eq : Nat.card A.1 ≤
        Nat.card ((⨆ p : k.primeFactors, pTorsionSubgroup A.1 p.1) : Subgroup U) := by
      have hiSup : (⨆ p : k.primeFactors, pTorsionSubgroup A.1 p.1) =
          ⨆ p ∈ k.primeFactors,
            if p ∈ k.primeFactors then pTorsionSubgroup A.1 p else ⊥ := by
        rw [iSup_subtype]
        refine iSup_congr fun p ↦ iSup_congr fun hp ↦ ?_
        simp [hp]
      rw [hiSup, card_iSup_prime_subgroups k.primeFactors _
        (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
        (fun p hp ↦ by
          simp only [hp, ↓reduceIte]
          exact card_pTorsionSubgroup_eq_prime hsq (Nat.prime_of_mem_primeFactors hp)
            (Nat.dvd_of_mem_primeFactors hp) A.1 A.2),
        Nat.prod_primeFactors_of_squarefree hsq, A.2]
    exact Subgroup.eq_of_le_of_card_ge hle hcard_eq
  right_inv f := by
    ext p : 1
    apply Subtype.ext
    have hle : (f p).1 ≤ pTorsionSubgroup (⨆ q : k.primeFactors, (f q).1) p.1 := by
      intro x hx
      refine ⟨le_iSup (fun q : k.primeFactors ↦ (f q).1) p hx, ?_⟩
      have hord : orderOf (⟨x, hx⟩ : (f p).1) ∣ p.1 := by
        simpa [(f p).2] using orderOf_dvd_natCard (⟨x, hx⟩ : (f p).1)
      exact orderOf_dvd_iff_pow_eq_one.mp (by simpa using hord)
    have hge : Nat.card (pTorsionSubgroup (⨆ q : k.primeFactors, (f q).1) p.1) ≤
        Nat.card (f p).1 := by
      have hiSup : Nat.card ((⨆ q : k.primeFactors, (f q).1) : Subgroup U) = k := by
        have h1 : (⨆ q : k.primeFactors, (f q).1) =
            ⨆ q ∈ k.primeFactors, if hq : q ∈ k.primeFactors then (f ⟨q, hq⟩).1 else ⊥ := by
          rw [iSup_subtype]
          refine iSup_congr fun q ↦ iSup_congr fun hq ↦ ?_
          simp [hq]
        rw [h1, card_iSup_prime_subgroups k.primeFactors
          (fun q ↦ if hq : q ∈ k.primeFactors then (f ⟨q, hq⟩).1 else ⊥)
          (fun q hq ↦ Nat.prime_of_mem_primeFactors hq)
          (fun q hq ↦ by simp [hq, (f ⟨q, hq⟩).2])]
        exact Nat.prod_primeFactors_of_squarefree hsq
      rw [(f p).2, card_pTorsionSubgroup_eq_prime hsq (Nat.prime_of_mem_primeFactors p.2)
        (Nat.dvd_of_mem_primeFactors p.2) _ hiSup]
    exact (Subgroup.eq_of_le_of_card_ge hle hge).symm

/-- For squarefree `n` and `m ∈ n.divisors`, the number of subgroups of
`MulAut (Multiplicative (ZMod m))` of order `n / m` equals `holderTerm n m`. -/
private lemma card_mulAut_subgroups_eq_holderTerm {n m : ℕ} (hsq : Squarefree n)
    (hm : m ∈ n.divisors) :
    Nat.card {A : Subgroup (MulAut (Multiplicative (ZMod m))) // Nat.card A = n / m} =
      holderTerm n m := by
  have hm_dvd : m ∣ n := Nat.dvd_of_mem_divisors hm
  have hm_ne : m ≠ 0 := ne_zero_of_dvd_ne_zero hsq.ne_zero hm_dvd
  have : NeZero m := ⟨hm_ne⟩
  have hsq_m : Squarefree m := hsq.squarefree_of_dvd hm_dvd
  have hsq_k : Squarefree (n / m) := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hm_dvd)
  have hcomm : IsMulCommutative (MulAut (Multiplicative (ZMod m))) :=
    isMulCommutative_mulAut_zmod m
  have hpi : Nat.card {A : Subgroup (MulAut (Multiplicative (ZMod m))) // Nat.card A = n / m} =
      Nat.card (Π p : (n / m).primeFactors,
        {P : Subgroup (MulAut (Multiplicative (ZMod m))) // Nat.card P = p.1}) := by
    let _ : CommGroup (MulAut (Multiplicative (ZMod m))) :=
      { mul_comm := hcomm.is_comm.comm }
    exact Nat.card_congr (subgroupSquarefreeEquivPi hsq_k)
  rw [hpi, Nat.card_pi]
  have hfac : ∀ p : (n / m).primeFactors,
      Nat.card {P : Subgroup (MulAut (Multiplicative (ZMod m))) // Nat.card P = p.1} =
        (p.1 ^ congrOnePrimeCount m p.1 - 1) / (p.1 - 1) := by
    intro p
    have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    let _ : CommGroup (MulAut (Multiplicative (ZMod m))) :=
      { mul_comm := hcomm.is_comm.comm }
    exact card_subgroup_of_card_prime_eq hp (card_prime_torsion_mulAut_zmod hsq_m hp)
  simp only [hfac]
  rw [Finset.prod_coe_sort (n / m).primeFactors
    (fun p ↦ (p ^ congrOnePrimeCount m p - 1) / (p - 1))]
  rfl

/-! ### Indexing Data, Semidirect Model Groups, and Theorem 7.1 (Hölder, 1895) -/

/-- Canonical indexing parameters `(m, A)` for groups of squarefree order `n`: a divisor `m ∣ n`
together with a subgroup `A ≤ MulAut (Multiplicative (ZMod m))` of cardinality `n / m`. -/
private structure HolderData (n : ℕ) : Type where
  m : ℕ
  hm : m ∈ n.divisors
  A : Subgroup (MulAut (Multiplicative (ZMod m)))
  hA : Nat.card A = n / m

/-- Equivalence between `HolderData n` and the sigma type over `m ∈ n.divisors`. -/
private def holderDataEquivSigma (n : ℕ) :
    HolderData n ≃ Σ m : n.divisors,
      {A : Subgroup (MulAut (Multiplicative (ZMod m.1))) // Nat.card A = n / m.1} where
  toFun d := ⟨⟨d.m, d.hm⟩, ⟨d.A, d.hA⟩⟩
  invFun s := ⟨s.1.1, s.1.2, s.2.1, s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- For squarefree `n`, `Nat.card (HolderData n) = holderFormula n`. -/
private lemma card_holderData {n : ℕ} (hsq : Squarefree n) :
    Nat.card (HolderData n) = holderFormula n := by
  have hfin : ∀ m : n.divisors,
      Finite {A : Subgroup (MulAut (Multiplicative (ZMod m.1))) // Nat.card A = n / m.1} := by
    intro m
    have : NeZero m.1 := ⟨ne_zero_of_dvd_ne_zero hsq.ne_zero (Nat.dvd_of_mem_divisors m.2)⟩
    exact Subtype.finite
  rw [Nat.card_congr (holderDataEquivSigma n), Nat.card_sigma]
  simp_rw [card_mulAut_subgroups_eq_holderTerm hsq (Subtype.prop _), Finset.sum_coe_sort]
  rfl

/-- Every subgroup of `MulAut (Multiplicative (ZMod m))` of squarefree order is cyclic. -/
private lemma isCyclic_of_squarefree_mulAut {m : ℕ} (hm : m ≠ 0)
    (A : Subgroup (MulAut (Multiplicative (ZMod m)))) (hsqA : Squarefree (Nat.card A)) :
    IsCyclic A := by
  have : NeZero m := ⟨hm⟩
  have hcomm : IsMulCommutative (MulAut (Multiplicative (ZMod m))) :=
    isMulCommutative_mulAut_zmod m
  let _ : CommGroup A :=
    { mul_comm := fun a b ↦ Subtype.ext (hcomm.is_comm.comm a.1 b.1) }
  have : IsZGroup A := IsZGroup.of_squarefree hsqA
  exact inferInstance

/-- Chosen action homomorphism
`Multiplicative (ZMod (n / d.m)) →* MulAut (Multiplicative (ZMod d.m))` with image `d.A`. -/
private noncomputable def holderAction {n : ℕ} (hsq : Squarefree n) (d : HolderData n) :
    Multiplicative (ZMod (n / d.m)) →* MulAut (Multiplicative (ZMod d.m)) :=
  have hm_dvd : d.m ∣ n := Nat.dvd_of_mem_divisors d.hm
  have hm_ne : d.m ≠ 0 := ne_zero_of_dvd_ne_zero hsq.ne_zero hm_dvd
  have hk_ne : n / d.m ≠ 0 := ne_zero_of_dvd_ne_zero hsq.ne_zero (Nat.div_dvd_of_dvd hm_dvd)
  have : NeZero (n / d.m) := ⟨hk_ne⟩
  have : IsCyclic d.A :=
    isCyclic_of_squarefree_mulAut hm_ne d.A
      (d.hA ▸ hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hm_dvd))
  d.A.subtype.comp (mulEquivOfCyclicCardEq (by simp [d.hA])).toMonoidHom

/-- The action `holderAction hsq d` is injective. -/
private lemma holderAction_injective {n : ℕ} (hsq : Squarefree n) (d : HolderData n) :
    Function.Injective (holderAction hsq d) := by
  unfold holderAction
  exact d.A.subtype_injective.comp (MulEquiv.injective _)

/-- The range of `holderAction hsq d` equals `d.A`. -/
private lemma holderAction_range {n : ℕ} (hsq : Squarefree n) (d : HolderData n) :
    (holderAction hsq d).range = d.A := by
  unfold holderAction
  rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr (MulEquiv.surjective _),
    Subgroup.map_top, d.A.range_subtype]

/-- The canonical semidirect product model group
`Multiplicative (ZMod d.m) ⋊ Multiplicative (ZMod (n / d.m))` associated to `d : HolderData n`. -/
private abbrev holderGroup {n : ℕ} (hsq : Squarefree n) (d : HolderData n) : Type :=
  Multiplicative (ZMod d.m) ⋊[holderAction hsq d] Multiplicative (ZMod (n / d.m))

/-- Cardinality of `holderGroup hsq d` equals `n`. -/
private lemma card_holderGroup {n : ℕ} (hsq : Squarefree n) (d : HolderData n) :
    Nat.card (holderGroup hsq d) = n := by
  have hm_dvd : d.m ∣ n := Nat.dvd_of_mem_divisors d.hm
  have hm_ne : d.m ≠ 0 := ne_zero_of_dvd_ne_zero hsq.ne_zero hm_dvd
  have hk_ne : n / d.m ≠ 0 := ne_zero_of_dvd_ne_zero hsq.ne_zero (Nat.div_dvd_of_dvd hm_dvd)
  have : NeZero d.m := ⟨hm_ne⟩
  have : NeZero (n / d.m) := ⟨hk_ne⟩
  rw [card_semidirectProduct]
  change Nat.card (ZMod (n / d.m)) * Nat.card (ZMod d.m) = n
  rw [Nat.card_zmod, Nat.card_zmod, mul_comm]
  exact Nat.mul_div_cancel' hm_dvd

/-- Two semidirect products `Multiplicative (ZMod m) ⋊[ψ₁] Multiplicative (ZMod k)` and
`Multiplicative (ZMod m) ⋊[ψ₂] Multiplicative (ZMod k)` whose injective actions have the same
range are isomorphic. -/
private lemma nonempty_mulEquiv_of_injective_range_eq {m k : ℕ}
    {ψ₁ ψ₂ : Multiplicative (ZMod k) →* MulAut (Multiplicative (ZMod m))}
    (h₁ : Function.Injective ψ₁) (h₂ : Function.Injective ψ₂)
    (hrange : ψ₁.range = ψ₂.range) :
    Nonempty ((Multiplicative (ZMod m) ⋊[ψ₁] Multiplicative (ZMod k)) ≃*
      (Multiplicative (ZMod m) ⋊[ψ₂] Multiplicative (ZMod k))) := by
  let e₁ : Multiplicative (ZMod k) ≃* ψ₁.range := MonoidHom.ofInjective h₁
  let e₂ : Multiplicative (ZMod k) ≃* ψ₂.range := MonoidHom.ofInjective h₂
  let er : ψ₁.range ≃* ψ₂.range := MulEquiv.subgroupCongr hrange
  let β : Multiplicative (ZMod k) ≃* Multiplicative (ZMod k) := (e₁.trans er).trans e₂.symm
  have hcompat : ∀ g : Multiplicative (ZMod k),
      (ψ₁ g).trans (MulEquiv.refl _) = (MulEquiv.refl _).trans (ψ₂ (β g)) := by
    intro g
    ext y
    have hβ : ψ₂ (β g) = ψ₁ g := by
      have h1 : (e₂ (β g) : MulAut (Multiplicative (ZMod m))) =
          (er (e₁ g) : MulAut (Multiplicative (ZMod m))) :=
        congrArg Subtype.val (e₂.apply_symm_apply (er (e₁ g)))
      exact h1
    simp [hβ]
  exact ⟨SemidirectProduct.congr (MulEquiv.refl _) β hcompat⟩

/-- Every group `G` of squarefree order `n` is isomorphic to `holderGroup hsq d` for some
`d : HolderData n`. -/
private lemma holderGroup_surj {n : ℕ} (hsq : Squarefree n)
    (G : Type) [Group G] (hG : Nat.card G = n) :
    ∃ d : HolderData n, Nonempty (G ≃* holderGroup hsq d) := by
  have hn_ne : n ≠ 0 := hsq.ne_zero
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ hn_ne)
  have hZ : IsZGroup G := IsZGroup.of_squarefree (hG ▸ hsq)
  obtain ⟨N₀, H₀, φ₀, e₀, hH₀_cyc, hN₀_cyc, hcop₀⟩ := isZGroup_iff_exists_mulEquiv.mp hZ
  have : Finite (N₀ ⋊[φ₀] H₀) := Finite.of_equiv G e₀.toEquiv
  have hcard_prod₀ : Nat.card N₀ * Nat.card H₀ = n := by
    rw [← hG, Nat.card_congr e₀.toEquiv, SemidirectProduct.card]
  have hsq_H₀ : Squarefree (Nat.card H₀) :=
    hsq.squarefree_of_dvd ⟨Nat.card N₀, by linarith⟩
  let C : Subgroup H₀ := φ₀.ker
  let r : ℕ := Nat.card C
  let k : ℕ := Nat.card H₀ / r
  have hr_dvd : r ∣ Nat.card H₀ := Subgroup.card_subgroup_dvd_card C
  have hrk : r * k = Nat.card H₀ := Nat.mul_div_cancel' hr_dvd
  have hk_ne : k ≠ 0 := ne_zero_of_dvd_ne_zero hsq_H₀.ne_zero (Nat.div_dvd_of_dvd hr_dvd)
  have hk_dvd_H₀ : k ∣ Nat.card H₀ := Nat.div_dvd_of_dvd hr_dvd
  have hcop_rk : Nat.Coprime r k := by
    rw [← hrk] at hsq_H₀
    exact (Nat.squarefree_mul_iff.mp hsq_H₀).1
  let K' : Subgroup H₀ :=
    { carrier := {y : H₀ | y ^ k = 1}
      mul_mem' := fun {a b} ha hb ↦ by
        change (a * b) ^ k = 1
        have hcomm : Commute a b := (IsCyclic.commGroup (α := H₀)).mul_comm a b
        rw [hcomm.mul_pow, ha, hb, mul_one]
      one_mem' := one_pow k
      inv_mem' := fun {a} ha ↦ by
        change a⁻¹ ^ k = 1
        rw [inv_pow, ha, inv_one] }
  have hK'_card : Nat.card K' = k := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H₀)
    have hord_g : orderOf g = Nat.card H₀ := orderOf_eq_card_of_forall_mem_zpowers hg
    let b : H₀ := g ^ r
    have hord_b : orderOf b = k := by
      rw [orderOf_pow, hord_g, ← hrk, Nat.gcd_eq_right (dvd_mul_right r k),
        Nat.mul_div_cancel_left _
          (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hsq_H₀.ne_zero hr_dvd))]
    have heq_zp : Subgroup.zpowers b = K' := by
      refine le_antisymm (Subgroup.zpowers_le.mpr ?_) (fun y hy ↦ ?_)
      · change b ^ k = 1
        rw [← hord_b, pow_orderOf_eq_one]
      · by_cases hy1 : y = 1
        · subst hy1
          exact (Subgroup.zpowers b).one_mem
        · obtain ⟨i, hi⟩ := mem_powers_iff_mem_zpowers.mpr (hg y)
          dsimp only at hi
          have hy_pow : y ^ k = 1 := hy
          rw [← hi, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hord_g, ← hrk] at hy_pow
          have hr_dvd_i : r ∣ i :=
            Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_ne_zero hk_ne)
              (by simpa [mul_comm] using hy_pow)
          obtain ⟨j, rfl⟩ := hr_dvd_i
          rw [← hi, pow_mul]
          exact Subgroup.mem_zpowers_iff.mpr ⟨(j : ℤ), by simp [b]⟩
    rw [← heq_zp, Nat.card_zpowers, hord_b]
  have hCK'_disj : C ⊓ K' = ⊥ :=
    disjoint_iff.mp (Subgroup.disjoint_of_coprime_natCard (by rwa [hK'_card]))
  let N' : Subgroup (N₀ ⋊[φ₀] H₀) :=
    { carrier := {w : N₀ ⋊[φ₀] H₀ | w.right ∈ C}
      mul_mem' := fun {a b} ha hb ↦ C.mul_mem ha hb
      one_mem' := C.one_mem
      inv_mem' := fun {a} ha ↦ C.inv_mem ha }
  have hN'_normal : N'.Normal := by
    refine ⟨fun w hw g ↦ ?_⟩
    change (g * w * g⁻¹).right ∈ C
    rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right, SemidirectProduct.inv_right]
    have hcomm : g.right * w.right * g.right⁻¹ = w.right := by
      rw [(IsCyclic.commGroup (α := H₀)).mul_comm g.right w.right, mul_inv_cancel_right]
    rwa [hcomm]
  have hN'_comm : IsMulCommutative N' := by
    refine ⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩
    ext
    · simp only [Subgroup.coe_mul, SemidirectProduct.mul_left]
      have ha : φ₀ a.1.right = 1 := a.2
      have hb : φ₀ b.1.right = 1 := b.2
      rw [ha, hb, MulAut.one_apply, MulAut.one_apply]
      exact congrArg Subtype.val ((IsCyclic.commGroup (α := N₀)).mul_comm a.1.left b.1.left)
    · simp only [Subgroup.coe_mul, SemidirectProduct.mul_right]
      exact congrArg Subtype.val ((IsCyclic.commGroup (α := H₀)).mul_comm a.1.right b.1.right)
  have hN'_card : Nat.card N' = Nat.card N₀ * r := by
    let eN' : N' ≃ N₀ × C :=
      { toFun := fun w ↦ ⟨w.1.left, ⟨w.1.right, w.2⟩⟩
        invFun := fun p ↦ ⟨⟨p.1, p.2.1⟩, p.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eN', Nat.card_prod]
  let K'' : Subgroup (N₀ ⋊[φ₀] H₀) := K'.map SemidirectProduct.inr
  have hK''_card : Nat.card K'' = k := by
    rw [Subgroup.card_map_of_injective (f := SemidirectProduct.inr) SemidirectProduct.inr_injective,
      hK'_card]
  have hK''_cyc : IsCyclic K'' := by
    have : IsCyclic K' := Subgroup.isCyclic K'
    exact isCyclic_of_surjective _
      (SemidirectProduct.inr.subgroupMap_surjective K')
  have hN'K''_inf : N' ⊓ K'' = ⊥ := by
    rw [eq_bot_iff]
    rintro w ⟨hwN, y, hyK, rfl⟩
    have hyC : y ∈ C := hwN
    have hybot : y ∈ C ⊓ K' := ⟨hyC, hyK⟩
    rw [hCK'_disj, Subgroup.mem_bot] at hybot
    subst hybot
    simp
  have hprod_card' : Nat.card (N₀ ⋊[φ₀] H₀) = Nat.card N' * Nat.card K'' := by
    rw [SemidirectProduct.card, hN'_card, hK''_card, mul_assoc, hrk, hcard_prod₀]
  have hdisj' : Disjoint N' K'' := disjoint_iff.mpr hN'K''_inf
  have hcomp' : N'.IsComplement' K'' :=
    Subgroup.isComplement'_of_card_mul_and_disjoint hprod_card'.symm hdisj'
  let ψ' : K'' →* MulAut N' :=
    N'.normalizerMonoidHom.comp (Subgroup.inclusion (N'.normalizer_eq_top ▸ le_top))
  let e' : (N₀ ⋊[φ₀] H₀) ≃* N' ⋊[ψ'] K'' := (SemidirectProduct.mulEquivSubgroup hcomp').symm
  have hψ'_inj : Function.Injective ψ' := by
    rw [injective_iff_map_eq_one]
    rintro ⟨w, y, hyK, rfl⟩ h1
    apply Subtype.ext
    have hy_ker : y ∈ C := by
      dsimp only [C]
      rw [MonoidHom.mem_ker]
      ext x
      have hconj := congrArg
        (fun f : MulAut N' ↦ (f ⟨SemidirectProduct.inl x, C.one_mem⟩).1.left) h1
      change (SemidirectProduct.inr y * SemidirectProduct.inl x *
        (SemidirectProduct.inr y)⁻¹).left = x at hconj
      simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
        SemidirectProduct.inv_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
        SemidirectProduct.left_inr, SemidirectProduct.right_inr, one_mul, inv_one,
        map_one, mul_one] at hconj
      have hconj' : (φ₀ y) x = (1 : MulAut _) x := hconj
      exact congrArg (fun z ↦ z.1) hconj'
    have hybot : y ∈ C ⊓ K' := ⟨hy_ker, hyK⟩
    rw [hCK'_disj, Subgroup.mem_bot] at hybot
    subst hybot
    simp
  let m : ℕ := Nat.card N'
  have hm_dvd : m ∣ n :=
    ⟨k, by rw [← hK''_card, ← hprod_card', SemidirectProduct.card, hcard_prod₀]⟩
  have hm_mem : m ∈ n.divisors := Nat.mem_divisors.mpr ⟨hm_dvd, hn_ne⟩
  have hk_eq_div : k = n / m := by
    have hm_pos : 0 < m := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hn_ne hm_dvd)
    have hmul : m * k = n := by
      rw [← hK''_card, ← hprod_card', SemidirectProduct.card, hcard_prod₀]
    exact (Nat.mul_div_cancel_left k hm_pos).symm ▸ congrArg (· / m) hmul
  have hm_ne : m ≠ 0 := ne_zero_of_dvd_ne_zero hn_ne hm_dvd
  have : NeZero m := ⟨hm_ne⟩
  have : NeZero (n / m) := ⟨ne_zero_of_dvd_ne_zero hn_ne (Nat.div_dvd_of_dvd hm_dvd)⟩
  have hN'_cyc : IsCyclic N' := by
    let _ : CommGroup N' := { mul_comm := hN'_comm.is_comm.comm }
    have : IsZGroup N' := IsZGroup.of_squarefree (hsq.squarefree_of_dvd hm_dvd)
    exact inferInstance
  let eN_zmod : N' ≃* Multiplicative (ZMod m) := mulEquivOfCyclicCardEq (by simp [m])
  let eK_zmod : K'' ≃* Multiplicative (ZMod (n / m)) :=
    mulEquivOfCyclicCardEq (by simp [hK''_card, hk_eq_div])
  let ψ : Multiplicative (ZMod (n / m)) →* MulAut (Multiplicative (ZMod m)) :=
    (MulAut.congr eN_zmod).toMonoidHom.comp (ψ'.comp eK_zmod.symm.toMonoidHom)
  have hψ_inj : Function.Injective ψ :=
    fun x y hxy ↦ eK_zmod.symm.injective (hψ'_inj ((MulAut.congr eN_zmod).injective hxy))
  have hA_card : Nat.card ψ.range = n / m := by
    rw [Nat.card_congr (MonoidHom.ofInjective hψ_inj).symm.toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let d : HolderData n := ⟨m, hm_mem, ψ.range, hA_card⟩
  have hrange_eq : ψ.range = (holderAction hsq d).range :=
    (holderAction_range hsq d).symm
  obtain ⟨e_act⟩ := nonempty_mulEquiv_of_injective_range_eq hψ_inj (holderAction_injective hsq d)
    hrange_eq
  exact ⟨d, ⟨(e₀.trans e').trans ((SemidirectProduct.congr' eN_zmod eK_zmod).trans e_act)⟩⟩

/-- In `holderGroup hsq d`, every normal abelian subgroup lies inside the base subgroup
`SemidirectProduct.inl.range`. -/
private lemma le_inl_range_of_normal_comm {n : ℕ} (hsq : Squarefree n) (d : HolderData n)
    (M : Subgroup (holderGroup hsq d)) [M.Normal] (hM_comm : IsMulCommutative M) :
    M ≤ SemidirectProduct.inl.range := by
  have hm_dvd : d.m ∣ n := Nat.dvd_of_mem_divisors d.hm
  have hm_ne : d.m ≠ 0 := ne_zero_of_dvd_ne_zero hsq.ne_zero hm_dvd
  have hk_ne : n / d.m ≠ 0 := ne_zero_of_dvd_ne_zero hsq.ne_zero (Nat.div_dvd_of_dvd hm_dvd)
  have : NeZero d.m := ⟨hm_ne⟩
  have : NeZero (n / d.m) := ⟨hk_ne⟩
  have hcop : Nat.Coprime d.m (n / d.m) := by
    have hmul : d.m * (n / d.m) = n := Nat.mul_div_cancel' hm_dvd
    rw [← hmul] at hsq
    exact (Nat.squarefree_mul_iff.mp hsq).1
  rw [SemidirectProduct.range_inl_eq_ker_rightHom]
  intro x hx
  rw [MonoidHom.mem_ker]
  by_contra hx_right
  let M' : Subgroup (Multiplicative (ZMod (n / d.m))) := M.map SemidirectProduct.rightHom
  have hM'_ne : M' ≠ ⊥ := by
    intro hbot
    have hmem : SemidirectProduct.rightHom x ∈ M' := Subgroup.mem_map_of_mem _ hx
    rw [hbot, Subgroup.mem_bot] at hmem
    exact hx_right hmem
  have hM'_nontriv : Nontrivial M' := (Subgroup.nontrivial_iff_ne_bot M').mpr hM'_ne
  let _ : Fintype M' := Fintype.ofFinite M'
  obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card (α := M')).ne'
  have : Fact p.Prime := ⟨hp⟩
  have hp_dvd' : p ∣ Fintype.card M' := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨b, hb_ord⟩ := exists_prime_orderOf_dvd_card p hp_dvd'
  obtain ⟨g, hgM, hg_right⟩ := b.2
  have hp_dvd_k : p ∣ n / d.m := by
    have h1 : p ∣ Nat.card (Multiplicative (ZMod (n / d.m))) :=
      dvd_trans hp_dvd (Subgroup.card_subgroup_dvd_card M')
    simpa using h1
  have hp_not_dvd_m : ¬ p ∣ d.m := by
    intro hpm
    have h1 : p ∣ Nat.gcd d.m (n / d.m) := Nat.dvd_gcd hpm hp_dvd_k
    rw [hcop.gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  have hp_dvd_g : p ∣ orderOf g := by
    have hb1 : orderOf (b : Multiplicative (ZMod (n / d.m))) = p := by simpa using hb_ord
    rw [← hb1, ← hg_right]
    exact orderOf_map_dvd SemidirectProduct.rightHom g
  obtain ⟨r, hr⟩ := hp_dvd_g
  have : Finite (holderGroup hsq d) :=
    Finite.of_equiv (Multiplicative (ZMod d.m) × Multiplicative (ZMod (n / d.m)))
      ⟨fun p ↦ ⟨p.1, p.2⟩, fun x ↦ (x.left, x.right),
        fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let z : holderGroup hsq d := g ^ r
  have hzM : z ∈ M := M.pow_mem hgM r
  have hr_pos : 0 < r := by
    by_contra hr0
    have hr_eq : r = 0 := by omega
    rw [hr_eq, mul_zero] at hr
    exact (orderOf_pos g).ne' hr
  have hz_ord : orderOf z = p := by
    rw [orderOf_pow, hr, Nat.gcd_eq_right (dvd_mul_left r p), Nat.mul_div_cancel _ hr_pos]
  have hz_right : z.right ≠ 1 := by
    intro hz1
    have hz_ker : z ∈ (SemidirectProduct.rightHom : holderGroup hsq d →* _).ker := hz1
    rw [← SemidirectProduct.range_inl_eq_ker_rightHom] at hz_ker
    have hcard_inl : Nat.card (SemidirectProduct.inl :
        Multiplicative (ZMod d.m) →* holderGroup hsq d).range = d.m := by
      rw [Nat.card_congr (MonoidHom.ofInjective (f := SemidirectProduct.inl)
        SemidirectProduct.inl_injective).symm.toEquiv]
      simp
    have hdvd_m : p ∣ d.m := by
      let z' : (SemidirectProduct.inl : Multiplicative (ZMod d.m) →* holderGroup hsq d).range :=
        ⟨z, hz_ker⟩
      have h1 : orderOf z' ∣
          Nat.card (SemidirectProduct.inl :
            Multiplicative (ZMod d.m) →* holderGroup hsq d).range :=
        orderOf_dvd_natCard z'
      rw [← Subgroup.orderOf_coe, hz_ord, hcard_inl] at h1
      exact h1
    exact hp_not_dvd_m hdvd_m
  let R : Subgroup (holderGroup hsq d) := Subgroup.zpowers z
  have hR_le : R ≤ M := Subgroup.zpowers_le.mpr hzM
  have hR_card : Nat.card R = p := by rw [Nat.card_zpowers, hz_ord]
  have hR_normal : R.Normal := by
    refine ⟨fun w hw u ↦ ?_⟩
    have hconjM : u * w * u⁻¹ ∈ M := ‹M.Normal›.conj_mem w (hR_le hw) u
    have hsqM : Squarefree (Nat.card M) :=
      hsq.squarefree_of_dvd ((Subgroup.card_subgroup_dvd_card M).trans
        (by rw [card_holderGroup hsq d]))
    have hpM : p ∣ Nat.card M := by
      rw [← hR_card]
      exact Subgroup.card_dvd_of_le hR_le
    let _ : CommGroup M := { mul_comm := hM_comm.is_comm.comm }
    have hcardP := card_pTorsionSubgroup_eq_prime hsqM hp hpM (⊤ : Subgroup M)
      (by rw [Nat.card_congr Subgroup.topEquiv.toEquiv])
    have hR_sub : R.subgroupOf M ≤ pTorsionSubgroup (⊤ : Subgroup M) p := by
      intro x hx
      refine ⟨Subgroup.mem_top x, ?_⟩
      have hord : orderOf (⟨x, hx⟩ : R.subgroupOf M) ∣ p := by
        have h1 : Nat.card (R.subgroupOf M) = p := by
          rw [← hR_card]
          exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hR_le).toEquiv
        exact h1 ▸ orderOf_dvd_natCard _
      exact orderOf_dvd_iff_pow_eq_one.mp (by simpa using hord)
    have hR_eq : R.subgroupOf M = pTorsionSubgroup (⊤ : Subgroup M) p := by
      refine Subgroup.eq_of_le_of_card_ge hR_sub ?_
      rw [hcardP, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hR_le).toEquiv, hR_card]
    have hmem_tor : (⟨u * w * u⁻¹, hconjM⟩ : M) ∈ pTorsionSubgroup (⊤ : Subgroup M) p := by
      refine ⟨Subgroup.mem_top _, ?_⟩
      apply Subtype.ext
      have hw_pow : w ^ p = 1 := by
        rw [← hz_ord]
        have hord : orderOf (⟨w, hw⟩ : R) ∣ orderOf z := by
          rw [hz_ord, ← hR_card]
          exact orderOf_dvd_natCard _
        exact orderOf_dvd_iff_pow_eq_one.mp (by simpa using hord)
      simp [conj_pow, hw_pow]
    rw [← hR_eq] at hmem_tor
    exact hmem_tor
  have hN₀_normal : (SemidirectProduct.inl :
      Multiplicative (ZMod d.m) →* holderGroup hsq d).range.Normal := by
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  have hR_inf : R ⊓ (SemidirectProduct.inl :
      Multiplicative (ZMod d.m) →* holderGroup hsq d).range = ⊥ := by
    have hcop_pm : Nat.Coprime (Nat.card R) (Nat.card (SemidirectProduct.inl :
        Multiplicative (ZMod d.m) →* holderGroup hsq d).range) := by
      rw [hR_card, Nat.card_congr (MonoidHom.ofInjective (f := SemidirectProduct.inl)
        SemidirectProduct.inl_injective).symm.toEquiv,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      exact (hp.coprime_iff_not_dvd.mpr hp_not_dvd_m)
    exact disjoint_iff.mp (Subgroup.disjoint_of_coprime_natCard hcop_pm)
  have hact_triv : holderAction hsq d z.right = 1 := by
    ext a
    have hcomm_el : z * SemidirectProduct.inl a = SemidirectProduct.inl a * z := by
      have hcomm_mem : z * SemidirectProduct.inl a * z⁻¹ * (SemidirectProduct.inl a)⁻¹ ∈
          R ⊓ (SemidirectProduct.inl :
            Multiplicative (ZMod d.m) →* holderGroup hsq d).range := by
        refine ⟨?_, ?_⟩
        · have heq : z * SemidirectProduct.inl a * z⁻¹ * (SemidirectProduct.inl a)⁻¹ =
              z * (SemidirectProduct.inl a * z⁻¹ * (SemidirectProduct.inl a)⁻¹) := by group
          rw [heq]
          exact R.mul_mem (Subgroup.mem_zpowers z)
            (hR_normal.conj_mem _ (R.inv_mem (Subgroup.mem_zpowers z)) (SemidirectProduct.inl a))
        · exact (SemidirectProduct.inl :
            Multiplicative (ZMod d.m) →* holderGroup hsq d).range.mul_mem
            (hN₀_normal.conj_mem _ ⟨a, rfl⟩ z)
            ((SemidirectProduct.inl :
              Multiplicative (ZMod d.m) →* holderGroup hsq d).range.inv_mem ⟨a, rfl⟩)
      rw [hR_inf, Subgroup.mem_bot] at hcomm_mem
      calc z * SemidirectProduct.inl a
          = (z * SemidirectProduct.inl a * z⁻¹ * (SemidirectProduct.inl a)⁻¹) *
              (SemidirectProduct.inl a * z) := by group
        _ = SemidirectProduct.inl a * z := by rw [hcomm_mem, one_mul]
    have hleft := congrArg SemidirectProduct.left hcomm_el
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      map_one, MulAut.one_apply] at hleft
    have hcomm_m : z.left * a = a * z.left :=
      (IsCyclic.commGroup (α := Multiplicative (ZMod d.m))).mul_comm z.left a
    rw [← hcomm_m] at hleft
    exact mul_left_cancel (G := Multiplicative (ZMod d.m)) hleft
  exact hz_right (holderAction_injective hsq d (hact_triv.trans (map_one _).symm))

/-- Two model groups `holderGroup hsq d₁` and `holderGroup hsq d₂` are isomorphic only if
`d₁ = d₂`. -/
private lemma holderGroup_inj {n : ℕ} (hsq : Squarefree n) (d₁ d₂ : HolderData n)
    (h : Nonempty (holderGroup hsq d₁ ≃* holderGroup hsq d₂)) :
    d₁ = d₂ := by
  obtain ⟨Φ⟩ := h
  have hm₁_dvd : d₁.m ∣ n := Nat.dvd_of_mem_divisors d₁.hm
  have hm₂_dvd : d₂.m ∣ n := Nat.dvd_of_mem_divisors d₂.hm
  have hm₁_ne : d₁.m ≠ 0 := ne_zero_of_dvd_ne_zero hsq.ne_zero hm₁_dvd
  have hm₂_ne : d₂.m ≠ 0 := ne_zero_of_dvd_ne_zero hsq.ne_zero hm₂_dvd
  have : NeZero d₁.m := ⟨hm₁_ne⟩
  have : NeZero d₂.m := ⟨hm₂_ne⟩
  let N₁ : Subgroup (holderGroup hsq d₁) := SemidirectProduct.inl.range
  let N₂ : Subgroup (holderGroup hsq d₂) := SemidirectProduct.inl.range
  have hN₁_norm : N₁.Normal := by
    rw [show N₁ = SemidirectProduct.rightHom.ker from SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  have hN₂_norm : N₂.Normal := by
    rw [show N₂ = SemidirectProduct.rightHom.ker from SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  have hN₁_comm : IsMulCommutative N₁ := by
    refine ⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩
    obtain ⟨x, hx⟩ := a.2
    obtain ⟨y, hy⟩ := b.2
    rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hx, ← hy, ← map_mul, ← map_mul,
      (IsCyclic.commGroup (α := Multiplicative (ZMod d₁.m))).mul_comm x y]
  have hN₂_comm : IsMulCommutative N₂ := by
    refine ⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩
    obtain ⟨x, hx⟩ := a.2
    obtain ⟨y, hy⟩ := b.2
    rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hx, ← hy, ← map_mul, ← map_mul,
      (IsCyclic.commGroup (α := Multiplicative (ZMod d₂.m))).mul_comm x y]
  have hmap₁_norm : (N₁.map Φ.toMonoidHom).Normal :=
    Subgroup.Normal.map hN₁_norm Φ.toMonoidHom Φ.surjective
  have hmap₁_comm : IsMulCommutative (N₁.map Φ.toMonoidHom) :=
    ⟨⟨fun a b ↦ by
      obtain ⟨x, hx, hxa⟩ := a.2
      obtain ⟨y, hy, hyb⟩ := b.2
      apply Subtype.ext
      rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hxa, ← hyb, ← map_mul, ← map_mul]
      exact congrArg Φ (congrArg Subtype.val (hN₁_comm.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩))⟩⟩
  have hmap₂_norm : (N₂.map Φ.symm.toMonoidHom).Normal :=
    Subgroup.Normal.map hN₂_norm Φ.symm.toMonoidHom Φ.symm.surjective
  have hmap₂_comm : IsMulCommutative (N₂.map Φ.symm.toMonoidHom) :=
    ⟨⟨fun a b ↦ by
      obtain ⟨x, hx, hxa⟩ := a.2
      obtain ⟨y, hy, hyb⟩ := b.2
      apply Subtype.ext
      rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hxa, ← hyb, ← map_mul, ← map_mul]
      exact congrArg Φ.symm (congrArg Subtype.val (hN₂_comm.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩))⟩⟩
  have hle₁ : N₁.map Φ.toMonoidHom ≤ N₂ := le_inl_range_of_normal_comm hsq d₂ _ hmap₁_comm
  have hle₂ : N₂.map Φ.symm.toMonoidHom ≤ N₁ := le_inl_range_of_normal_comm hsq d₁ _ hmap₂_comm
  have hcardN₁ : Nat.card N₁ = d₁.m := by
    rw [Nat.card_congr (MonoidHom.ofInjective (f := SemidirectProduct.inl)
      SemidirectProduct.inl_injective).symm.toEquiv]
    simp
  have hcardN₂ : Nat.card N₂ = d₂.m := by
    rw [Nat.card_congr (MonoidHom.ofInjective (f := SemidirectProduct.inl)
      SemidirectProduct.inl_injective).symm.toEquiv]
    simp
  have hm_eq : d₁.m = d₂.m := by
    apply Nat.dvd_antisymm
    · rw [← hcardN₁, ← hcardN₂, ← Subgroup.card_map_of_injective (f := Φ.toMonoidHom) Φ.injective]
      exact Subgroup.card_dvd_of_le hle₁
    · rw [← hcardN₁, ← hcardN₂,
        ← Subgroup.card_map_of_injective (f := Φ.symm.toMonoidHom) Φ.symm.injective]
      exact Subgroup.card_dvd_of_le hle₂
  rcases d₁ with ⟨m, hm₁, A₁, hA₁⟩
  rcases d₂ with ⟨m₂, hm₂, A₂, hA₂⟩
  dsimp only at hm_eq
  subst hm_eq
  have hmap_eq : N₁.map Φ.toMonoidHom = N₂ :=
    Subgroup.eq_of_le_of_card_ge hle₁
      (by rw [Subgroup.card_map_of_injective (f := Φ.toMonoidHom) Φ.injective, hcardN₁, hcardN₂])
  have hk_ne : n / m ≠ 0 := ne_zero_of_dvd_ne_zero hsq.ne_zero (Nat.div_dvd_of_dvd hm₁_dvd)
  have : NeZero (n / m) := ⟨hk_ne⟩
  let α : MulAut (Multiplicative (ZMod m)) :=
    { toFun := fun a ↦ (Φ (SemidirectProduct.inl a)).left
      invFun := fun b ↦ (Φ.symm (SemidirectProduct.inl b)).left
      left_inv := fun a ↦ by
        dsimp only
        have ha : Φ (SemidirectProduct.inl a) ∈ N₂ := by
          rw [← hmap_eq]
          exact Subgroup.mem_map_of_mem _ ⟨a, rfl⟩
        obtain ⟨b, hb⟩ := ha
        have hb_left : (Φ (SemidirectProduct.inl a)).left = b := by
          rw [← hb, SemidirectProduct.left_inl]
        rw [hb_left, hb, Φ.symm_apply_apply, SemidirectProduct.left_inl]
      right_inv := fun b ↦ by
        dsimp only
        have hb : Φ.symm (SemidirectProduct.inl b) ∈ N₁ :=
          hle₂ (Subgroup.mem_map_of_mem _ ⟨b, rfl⟩)
        obtain ⟨a, ha⟩ := hb
        have ha_left : (Φ.symm (SemidirectProduct.inl b)).left = a := by
          rw [← ha, SemidirectProduct.left_inl]
        rw [ha_left, ha, Φ.apply_symm_apply, SemidirectProduct.left_inl]
      map_mul' := fun a₁ a₂ ↦ by
        dsimp only
        have ha₁ : Φ (SemidirectProduct.inl a₁) ∈ N₂ := by
          rw [← hmap_eq]
          exact Subgroup.mem_map_of_mem _ ⟨a₁, rfl⟩
        have ha₂ : Φ (SemidirectProduct.inl a₂) ∈ N₂ := by
          rw [← hmap_eq]
          exact Subgroup.mem_map_of_mem _ ⟨a₂, rfl⟩
        obtain ⟨b₁, hb₁⟩ := ha₁
        obtain ⟨b₂, hb₂⟩ := ha₂
        dsimp only [HolderData.m] at b₁ b₂ hb₁ hb₂
        have hmul : Φ (SemidirectProduct.inl (a₁ * a₂)) = SemidirectProduct.inl (b₁ * b₂) := by
          rw [map_mul, map_mul, ← hb₁, ← hb₂, ← map_mul]
        rw [hmul, ← hb₁, ← hb₂, SemidirectProduct.left_inl, SemidirectProduct.left_inl,
          SemidirectProduct.left_inl] }
  have hα : ∀ a : Multiplicative (ZMod m),
      Φ (SemidirectProduct.inl a) = SemidirectProduct.inl (α a) := by
    intro a
    have ha : Φ (SemidirectProduct.inl a) ∈ N₂ := by
      rw [← hmap_eq]
      exact Subgroup.mem_map_of_mem _ ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := ha
    have hαa : α a = b := by
      change (Φ (SemidirectProduct.inl a)).left = b
      rw [← hb, SemidirectProduct.left_inl]
    rw [hαa, ← hb]
  let β : Multiplicative (ZMod (n / m)) →* Multiplicative (ZMod (n / m)) :=
    { toFun := fun y ↦ (Φ (SemidirectProduct.inr y)).right
      map_one' := by simp
      map_mul' := fun y₁ y₂ ↦ by
        rw [map_mul, map_mul, SemidirectProduct.mul_right] }
  have hβ_surj : Function.Surjective β := by
    intro y
    refine ⟨(Φ.symm (SemidirectProduct.inr y)).right, ?_⟩
    set w := Φ.symm (SemidirectProduct.inr y)
    have hw_decomp : w = SemidirectProduct.inl w.left * SemidirectProduct.inr w.right := by
      ext <;> simp
    have hΦw : Φ w = SemidirectProduct.inr y := Φ.apply_symm_apply _
    rw [hw_decomp, map_mul, hα] at hΦw
    have hright := congrArg SemidirectProduct.right hΦw
    simpa [β] using hright
  have hact_eq : ∀ y : Multiplicative (ZMod (n / m)),
      holderAction hsq ⟨m, hm₂, A₂, hA₂⟩ (β y) = holderAction hsq ⟨m, hm₁, A₁, hA₁⟩ y := by
    intro y
    ext a
    have hconj1 : (SemidirectProduct.inr y * SemidirectProduct.inl a *
        (SemidirectProduct.inr y)⁻¹ : holderGroup hsq ⟨m, hm₁, A₁, hA₁⟩) =
        SemidirectProduct.inl (holderAction hsq ⟨m, hm₁, A₁, hA₁⟩ y a) := by
      ext <;> simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left]
    have hΦ_conj := congrArg Φ hconj1
    rw [map_mul, map_mul, map_inv, hα, hα] at hΦ_conj
    have hleft := congrArg SemidirectProduct.left hΦ_conj
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, SemidirectProduct.inv_left,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl, mul_one] at hleft
    set w := Φ (SemidirectProduct.inr y)
    have hact_cancel : holderAction hsq ⟨m, hm₂, A₂, hA₂⟩ w.right
        (holderAction hsq ⟨m, hm₂, A₂, hA₂⟩ w.right⁻¹ w.left⁻¹) = w.left⁻¹ := by
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
    rw [hact_cancel] at hleft
    have hcomm_m : Commute w.left (holderAction hsq ⟨m, hm₂, A₂, hA₂⟩ w.right (α a)) :=
      (IsCyclic.commGroup (α := Multiplicative (ZMod m))).mul_comm _ _
    rw [hcomm_m.eq, mul_inv_cancel_right] at hleft
    have hconj_aut :
        (α⁻¹ * holderAction hsq ⟨m, hm₂, A₂, hA₂⟩ (β y) * α) a =
          holderAction hsq ⟨m, hm₁, A₁, hA₁⟩ y a := by
      change α⁻¹ (holderAction hsq ⟨m, hm₂, A₂, hA₂⟩ w.right (α a)) = _
      rw [hleft, ← MulAut.mul_apply, inv_mul_cancel, MulAut.one_apply]
    have hcomm_aut : IsMulCommutative (MulAut (Multiplicative (ZMod m))) :=
      isMulCommutative_mulAut_zmod m
    have hc_aut : α⁻¹ * holderAction hsq ⟨m, hm₂, A₂, hA₂⟩ (β y) * α =
        holderAction hsq ⟨m, hm₂, A₂, hA₂⟩ (β y) := by
      rw [hcomm_aut.is_comm.comm α⁻¹ _, mul_assoc, inv_mul_cancel, mul_one]
    rwa [hc_aut] at hconj_aut
  have hA_eq : A₁ = A₂ := by
    change (⟨m, hm₁, A₁, hA₁⟩ : HolderData n).A = (⟨m, hm₂, A₂, hA₂⟩ : HolderData n).A
    rw [← holderAction_range hsq ⟨m, hm₁, A₁, hA₁⟩, ← holderAction_range hsq ⟨m, hm₂, A₂, hA₂⟩]
    ext f
    simp only [MonoidHom.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨β y, hact_eq y⟩
    · rintro ⟨y', rfl⟩
      obtain ⟨y, rfl⟩ := hβ_surj y'
      exact ⟨y, (hact_eq y).symm⟩
  subst hA_eq
  rfl

/-- **Theorem 7.1 (Hölder, 1895)** (`groups.tex`, lines 549–553): for every squarefree natural
number `n`, the number of isomorphism classes of groups of order `n` equals
`holderFormula n = ∑ m ∈ n.divisors, ∏ p ∈ (n / m).primeFactors, (p ^ c_m(p) - 1) / (p - 1)`. -/
theorem numGroups_eq_holderFormula {n : ℕ} (hsq : Squarefree n) :
    Group.numGroups n = holderFormula n := by
  rw [← card_holderData hsq]
  exact Group.numGroups_eq_card_of_family.{0, 0, 0} hsq.ne_zero
    (holderGroup hsq) (card_holderGroup hsq) (holderGroup_inj hsq) (holderGroup_surj hsq)

/-! ### Squarefree Upper Bounds and Erratum 4 (`groups.tex:555–559`) -/

/-- Construct a homomorphism `Multiplicative (ZMod d) →* MulAut (Multiplicative (ZMod m))`
sending `Multiplicative.ofAdd 1` to multiplication by a unit `v : (ZMod m)ˣ` with `v ^ d = 1`. -/
private def zmodActionOfUnitPowEqOne {m d : ℕ} [NeZero d]
    (v : (ZMod m)ˣ) (hv : v ^ d = 1) :
    Multiplicative (ZMod d) →* MulAut (Multiplicative (ZMod m)) :=
  (mulAutZModMulEquivUnits m).symm.toMonoidHom.comp
    { toFun := fun x ↦ v ^ x.toAdd.val
      map_one' := by simp
      map_mul' := fun x y ↦ by
        have hval : (x * y).toAdd.val = (x.toAdd.val + y.toAdd.val) % d := by
          change (x.toAdd + y.toAdd).val = _
          exact ZMod.val_add x.toAdd y.toAdd
        rw [hval, ← pow_add]
        have hdiv := Nat.div_add_mod (x.toAdd.val + y.toAdd.val) d
        conv_rhs => rw [← hdiv, pow_add, pow_mul, hv, one_pow, one_mul] }

/-- Evaluation of `zmodActionOfUnitPowEqOne` on `Multiplicative.ofAdd 1`. -/
private lemma zmodActionOfUnitPowEqOne_ofAdd_one {m d : ℕ} [NeZero d]
    (v : (ZMod m)ˣ) (hv : v ^ d = 1) :
    zmodActionOfUnitPowEqOne v hv (Multiplicative.ofAdd 1) =
      (mulAutZModMulEquivUnits m).symm v := by
  by_cases hd1 : d = 1
  · subst hd1
    have hv1 : v = 1 := by simpa using hv
    subst hv1
    ext x
    simp [zmodActionOfUnitPowEqOne]
  · have hd0 : d ≠ 0 := NeZero.ne d
    have : Fact (1 < d) := ⟨by omega⟩
    have h1val : (1 : ZMod d).val = 1 := ZMod.val_one d
    simp [zmodActionOfUnitPowEqOne, h1val]

/-- Every group of squarefree order `n` is isomorphic to a semidirect product parameterized by a
unit in `(ZMod n)ˣ`, yielding the upper bound `Group.numGroups n ≤ Nat.totient n`
(`groups.tex`, line 555). -/
theorem numGroups_le_totient_of_squarefree {n : ℕ} (hsq : Squarefree n) :
    Group.numGroups n ≤ Nat.totient n := by
  have hn : n ≠ 0 := hsq.ne_zero
  have : NeZero n := ⟨hn⟩
  let toClass : (ZMod n)ˣ → Group.IsoClass n := fun u ↦
    let d : ℕ := Nat.gcd n (orderOf u)
    let m : ℕ := n / d
    have hd_dvd_n : d ∣ n := Nat.gcd_dvd_left n (orderOf u)
    have hd_dvd_ord : d ∣ orderOf u := Nat.gcd_dvd_right n (orderOf u)
    have hm_dvd_n : m ∣ n := Nat.div_dvd_of_dvd hd_dvd_n
    have hd_ne : d ≠ 0 := ne_zero_of_dvd_ne_zero hn hd_dvd_n
    have hm_ne : m ≠ 0 := ne_zero_of_dvd_ne_zero hn hm_dvd_n
    have : NeZero d := ⟨hd_ne⟩
    have : NeZero m := ⟨hm_ne⟩
    let w : (ZMod n)ˣ := u ^ (orderOf u / d)
    have hw_pow : w ^ d = 1 := by
      dsimp [w]
      rw [← pow_mul, Nat.div_mul_cancel hd_dvd_ord, pow_orderOf_eq_one]
    let v : (ZMod m)ˣ := ZMod.unitsMap hm_dvd_n w
    have hv_pow : v ^ d = 1 := by
      dsimp [v]
      rw [← map_pow, hw_pow, map_one]
    let ψ := zmodActionOfUnitPowEqOne v hv_pow
    have hcard : Nat.card (Multiplicative (ZMod m) ⋊[ψ] Multiplicative (ZMod d)) = n := by
      rw [card_semidirectProduct]
      change Nat.card (ZMod d) * Nat.card (ZMod m) = n
      rw [Nat.card_zmod, Nat.card_zmod]
      exact Nat.mul_div_cancel' hd_dvd_n
    Group.IsoClass.ofGroupEq hcard hn
  have hsurj : Function.Surjective toClass := by
    intro c
    refine Group.IsoClass.induction_on.{0} (P := fun x ↦ ∃ u, toClass u = x) c
      fun G _ hG _ ↦ ?_
    obtain ⟨data, ⟨eG⟩⟩ := holderGroup_surj hsq G hG
    let m : ℕ := data.m
    let d : ℕ := n / m
    have hm_dvd : m ∣ n := Nat.dvd_of_mem_divisors data.hm
    have hm_ne : m ≠ 0 := ne_zero_of_dvd_ne_zero hn hm_dvd
    have hd_ne : d ≠ 0 := ne_zero_of_dvd_ne_zero hn (Nat.div_dvd_of_dvd hm_dvd)
    have : NeZero m := ⟨hm_ne⟩
    have : NeZero d := ⟨hd_ne⟩
    have hmd : m * d = n := Nat.mul_div_cancel' hm_dvd
    have hcop : Nat.Coprime m d := by
      have hsq_md : Squarefree (m * d) := hmd.symm ▸ hsq
      exact (Nat.squarefree_mul_iff.mp hsq_md).1
    have : IsCyclic data.A :=
      isCyclic_of_squarefree_mulAut hm_ne data.A
        (data.hA ▸ hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hm_dvd))
    obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := data.A)
    have hα_ord : orderOf α = d := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hα_gen, data.hA]
    let v₀ : (ZMod m)ˣ := mulAutZModMulEquivUnits m α.1
    have hv₀_ord : orderOf v₀ = d := by
      rw [MulEquiv.orderOf_eq]
      exact (orderOf_submonoid α).trans hα_ord
    let crtRing : ZMod n ≃+* ZMod m × ZMod d :=
      (ZMod.ringEquivCongr hmd.symm).trans (ZMod.chineseRemainder hcop)
    let crtUnits : (ZMod n)ˣ ≃* (ZMod m)ˣ × (ZMod d)ˣ :=
      (Units.mapEquiv crtRing.toMulEquiv).trans MulEquiv.prodUnits
    let u : (ZMod n)ˣ := crtUnits.symm (v₀, 1)
    have hu_ord : orderOf u = d := by
      rw [← crtUnits.orderOf_eq, crtUnits.apply_symm_apply, Prod.orderOf, hv₀_ord,
        orderOf_one, Nat.lcm_one_right]
    have hd_gcd : Nat.gcd n (orderOf u) = d := by
      rw [hu_ord]
      exact Nat.gcd_eq_right (Nat.div_dvd_of_dvd hm_dvd)
    have hm_div : n / Nat.gcd n (orderOf u) = m := by
      rw [hd_gcd]
      exact Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hd_ne) hmd.symm
    have hmap_u : ZMod.unitsMap hm_dvd u = v₀ := by
      apply Units.ext
      have h1 := congrArg Prod.fst (crtUnits.apply_symm_apply (v₀, (1 : (ZMod d)ˣ)))
      have h2 : (crtUnits u).1 = Units.map (ZMod.castHom hm_dvd (ZMod m)).toMonoidHom u := by
        apply Units.ext
        have h2' : ((crtUnits u).1 : ZMod m) = (crtRing (u : ZMod n)).1 := rfl
        rw [h2', Units.coe_map, RingHom.toMonoidHom_eq_coe]
        simp only [crtRing, RingEquiv.trans_apply, ZMod.chineseRemainder, RingEquiv.coe_mk]
        change (ZMod.cast ((ZMod.ringEquivCongr hmd.symm) (u : ZMod n)) : ZMod m × ZMod d).1 =
          (ZMod.cast (u : ZMod n) : ZMod m)
        rw [ZMod.cast_eq_val, Prod.fst_natCast, ZMod.ringEquivCongr_val, ZMod.cast_eq_val]
      rw [h2] at h1
      exact congrArg Units.val h1
    refine ⟨u, ?_⟩
    rw [Group.IsoClass.ofGroupEq_eq_iff _ hG hn]
    let d' : ℕ := Nat.gcd n (orderOf u)
    let m' : ℕ := n / d'
    have hm'_eq : m' = m := hm_div
    have hd'_eq : d' = d := hd_gcd
    have hm'_ne : m' ≠ 0 := by rw [hm'_eq]; exact hm_ne
    have hd'_ne : d' ≠ 0 := by rw [hd'_eq]; exact hd_ne
    have : NeZero m' := ⟨hm'_ne⟩
    have : NeZero d' := ⟨hd'_ne⟩
    have hm'_dvd : m' ∣ n := by rw [hm'_eq]; exact hm_dvd
    have hw_eq : u ^ (orderOf u / d') = u := by
      change u ^ (orderOf u / Nat.gcd n (orderOf u)) = u
      rw [hd_gcd, hu_ord, Nat.div_self (Nat.pos_of_ne_zero hd_ne), pow_one]
    let v' : (ZMod m')ˣ := ZMod.unitsMap hm'_dvd (u ^ (orderOf u / d'))
    have hv'_pow : v' ^ d' = 1 := by
      dsimp [v']
      rw [hw_eq, ← map_pow, show d' = d from hd_gcd, ← hu_ord, pow_orderOf_eq_one, map_one]
    have hv'_congr : (ZMod.ringEquivCongr hm_div) (v' : ZMod m') = (v₀ : ZMod m) := by
      rw [← hmap_u]
      dsimp [v']
      rw [hw_eq]
      dsimp [ZMod.unitsMap]
      apply ZMod.val_injective m
      rw [ZMod.ringEquivCongr_val]
      change ((u : ZMod n).cast : ZMod m').val = ((u : ZMod n).cast : ZMod m).val
      rw [ZMod.cast_eq_val, ZMod.cast_eq_val, ZMod.val_natCast, ZMod.val_natCast, hm'_eq]
    let ψ_u := zmodActionOfUnitPowEqOne v' hv'_pow
    have hψ_u_inj : Function.Injective ψ_u := by
      rw [injective_iff_map_eq_one]
      intro x hx
      have hgen_x : x ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod d')) := by
        refine ⟨(x.toAdd.cast : ℤ), ?_⟩
        apply Multiplicative.toAdd.injective
        simp
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hgen_x
      have hj : (ψ_u (Multiplicative.ofAdd 1)) ^ j = 1 := by
        simpa [map_zpow] using hx
      rw [zmodActionOfUnitPowEqOne_ofAdd_one, ← map_zpow, MulEquiv.map_eq_one_iff,
        ← orderOf_dvd_iff_zpow_eq_one] at hj
      have hv'_ord : orderOf v' = d' := by
        have h1 : v' = Units.mapEquiv (ZMod.ringEquivCongr hm_div.symm).toMulEquiv v₀ := by
          apply Units.ext
          have h2 := congrArg (ZMod.ringEquivCongr hm_div.symm) hv'_congr
          rw [ZMod.ringEquivCongr_ringEquivCongr_apply, ZMod.ringEquivCongr_refl_apply] at h2
          exact h2
        rw [h1, MulEquiv.orderOf_eq, hv₀_ord, hd'_eq]
      rw [hv'_ord] at hj
      apply Multiplicative.toAdd.injective
      rw [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, mul_one, toAdd_one,
        ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hj
    let em : Multiplicative (ZMod m') ≃* Multiplicative (ZMod m) :=
      AddEquiv.toMultiplicative (ZMod.ringEquivCongr hm_div).toAddEquiv
    let ed : Multiplicative (ZMod d') ≃* Multiplicative (ZMod d) :=
      AddEquiv.toMultiplicative (ZMod.ringEquivCongr hd_gcd).toAddEquiv
    let ψ_conj : Multiplicative (ZMod d) →* MulAut (Multiplicative (ZMod m)) :=
      (MulAut.congr em).toMonoidHom.comp (ψ_u.comp ed.symm.toMonoidHom)
    have hψ_conj_inj : Function.Injective ψ_conj :=
      fun x y hxy ↦ ed.symm.injective (hψ_u_inj ((MulAut.congr em).injective hxy))
    have hψ_conj_range : ψ_conj.range = (holderAction hsq data).range := by
      rw [holderAction_range hsq data]
      have hgen_one : ψ_conj (Multiplicative.ofAdd 1) = α.1 := by
        have hed1 : ed.symm (Multiplicative.ofAdd (1 : ZMod d)) =
            Multiplicative.ofAdd (1 : ZMod d') := by
          apply Multiplicative.toAdd.injective
          change (ZMod.ringEquivCongr hd_gcd).symm 1 = 1
          exact map_one _
        simp only [ψ_conj, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hed1]
        rw [zmodActionOfUnitPowEqOne_ofAdd_one]
        have hα_eq : (α.1 : MulAut (Multiplicative (ZMod m))) =
            (mulAutZModMulEquivUnits m).symm v₀ :=
          (MulEquiv.symm_apply_apply (mulAutZModMulEquivUnits m) α.1).symm
        rw [hα_eq]
        apply MulEquiv.ext
        intro x
        apply Multiplicative.toAdd.injective
        change (ZMod.ringEquivCongr hm_div) ((v' : ZMod m') *
          (ZMod.ringEquivCongr hm_div).symm x.toAdd) = (v₀ : ZMod m) * x.toAdd
        rw [map_mul, RingEquiv.apply_symm_apply]
        congr 1
      apply le_antisymm
      · rintro f ⟨x, rfl⟩
        have hgen_x : x ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod d)) := by
          refine ⟨(x.toAdd.cast : ℤ), ?_⟩
          apply Multiplicative.toAdd.injective
          simp
        obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hgen_x
        rw [map_zpow, hgen_one]
        exact data.A.zpow_mem α.2 j
      · intro f hf
        obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hα_gen ⟨f, hf⟩)
        refine ⟨(Multiplicative.ofAdd (1 : ZMod d)) ^ j, ?_⟩
        rw [map_zpow, hgen_one]
        exact congrArg Subtype.val hj
    obtain ⟨e_act⟩ := nonempty_mulEquiv_of_injective_range_eq hψ_conj_inj
      (holderAction_injective hsq data) hψ_conj_range
    exact ⟨((SemidirectProduct.congr' em ed).trans e_act).trans eG.symm⟩
  rw [Group.numGroups_def]
  obtain ⟨g, hg⟩ := Function.Surjective.hasRightInverse hsurj
  have hle : Nat.card (Group.IsoClass n) ≤ Nat.card (ZMod n)ˣ :=
    Nat.card_le_card_of_injective g hg.injective
  have hunits : Nat.card (ZMod n)ˣ = Nat.totient n := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  exact hle.trans_eq hunits

/-- For every squarefree natural number `n`, `holderFormula n ≤ Nat.totient n`
(`groups.tex`, line 555). -/
theorem holderFormula_le_totient_of_squarefree {n : ℕ} (hsq : Squarefree n) :
    holderFormula n ≤ Nat.totient n := by
  rw [← numGroups_eq_holderFormula hsq]
  exact numGroups_le_totient_of_squarefree hsq

/-- McIver–Neumann bound (`groups.tex`, line 555): for every squarefree `n`,
`Group.numGroups n ≤ n ^ 4`. -/
theorem numGroups_le_pow_four_of_squarefree {n : ℕ} (hsq : Squarefree n) :
    Group.numGroups n ≤ n ^ 4 := by
  have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hsq.ne_zero
  have h1 : Group.numGroups n ≤ Nat.totient n := numGroups_le_totient_of_squarefree hsq
  have h2 : Nat.totient n ≤ n := Nat.totient_le n
  have h3 : n ≤ n ^ 4 := Nat.le_self_pow (by norm_num) n
  omega

/-- For every squarefree `n > 1`, `Group.numGroups n < n` (`groups.tex`, line 556). -/
theorem numGroups_lt_self_of_squarefree {n : ℕ} (hsq : Squarefree n) (hn : 1 < n) :
    Group.numGroups n < n :=
  lt_of_le_of_lt (numGroups_le_totient_of_squarefree hsq) (Nat.totient_lt n hn)

/-- For every even squarefree `n > 2`, `Group.numGroups n < n / 2` (`groups.tex`, line 558). -/
theorem numGroups_lt_half_of_even_squarefree {n : ℕ} (hsq : Squarefree n)
    (heven : Even n) (hn : 2 < n) :
    Group.numGroups n < n / 2 := by
  obtain ⟨m, rfl⟩ := heven
  have hm_gt : 1 < m := by omega
  have hsq2m : Squarefree (2 * m) := by simpa [two_mul] using hsq
  have hcop : Nat.Coprime 2 m := (Nat.squarefree_mul_iff.mp hsq2m).1
  have htot : Nat.totient (m + m) = Nat.totient m := by
    rw [← two_mul, Nat.totient_mul hcop, Nat.totient_two, one_mul]
  have hhalf : (m + m) / 2 = m := by omega
  rw [hhalf]
  calc Group.numGroups (m + m)
      ≤ Nat.totient (m + m) := numGroups_le_totient_of_squarefree hsq
    _ = Nat.totient m := htot
    _ < m := Nat.totient_lt m hm_gt

/-- Erratum 4 (`groups.tex`, line 558): for `n = 2` (which is even and squarefree),
`Group.numGroups 2 = Nat.totient 2 = 2 / 2 = 1`, so strict inequality `f(n) < n / 2` requires
`n > 2`. -/
theorem erratum_numGroups_two_eq_half :
    Group.numGroups 2 = Nat.totient 2 ∧ Nat.totient 2 = 2 / 2 := by
  refine ⟨?_, by decide⟩
  rw [Group.numGroups_prime Nat.prime_two]
  decide

end Papers.arxiv_2606_25230

end
