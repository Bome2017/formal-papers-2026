/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, "On the Frobenius Number of
   Quotients of Numerical Semigroups", arXiv:2607.23076, https://arxiv.org/abs/2607.23076.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23076.QuotientSemigroup
public import Mathlib.Data.Nat.Prime.Basic

import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.Ring

/-!
# Parameter Domains, Consecutive-Generator Semigroups, and Elementary Quotient Properties

This module defines the parameter domains and semigroup invariants from Sections 1 and 2 of
Feihu Liu's *"On the Frobenius Number of Quotients of Numerical Semigroups"* (`arXiv:2607.23076`),
and establishes the elementary properties of two-generator semigroups, consecutive-generator
semigroups `S_a = ⟨a, a + 1⟩`, Strazzanti's residue-minimum formula, and Dirichlet's theorem on
primes in arithmetic progressions:

1. **Parameter domains and quotient Frobenius invariants**:
   - `Papers.arxiv_2607_23076.paramSetA` (`𝒜`),
     `Papers.arxiv_2607_23076.paramSetDAll` (`𝒟_all`),
     `Papers.arxiv_2607_23076.paramSetDPP` (`𝒟_pp`).
   - `Papers.arxiv_2607_23076.twoGenQuotFrob` (`g(⟨a, b⟩ / p)`),
     `Papers.arxiv_2607_23076.consecutiveSemigroup` (`S_a = ⟨a, a + 1⟩`),
     `Papers.arxiv_2607_23076.consecutiveQuotFrob` (`G(a, p) = g(S_a / p)`),
     `Papers.arxiv_2607_23076.consecutiveResidueMin` (`w(a, p)`).
2. **Elementary properties of quotient semigroups (Section 2)**:
   - `Papers.arxiv_2607_23076.mem_closure_pair_iff_unique_residue` (`lem:membership2`).
   - `Papers.arxiv_2607_23076.mem_consecutiveSemigroup_iff_div_mod` (`lem:membership`).
   - `Papers.arxiv_2607_23076.numericalGaps_consecutiveSemigroup` (`prop:gaps-consecutive`).
   - `Papers.arxiv_2607_23076.bijective_consecutiveGapReflection` (`prop:reflection-param`).
   - `Papers.arxiv_2607_23076.numericalFrobenius_quotientBy_eq` (`prop:quotient-residue`).
   - `Papers.arxiv_2607_23076.consecutiveQuotFrob_eq_sub_div` and
     `Papers.arxiv_2607_23076.consecutiveResidueMin_eq_sInf_triangle`
     (`cor:modular-minimization`).
   - `Papers.arxiv_2607_23076.dirichlet_infinite_primes_modEq_int` and
     `Papers.arxiv_2607_23076.dirichlet_infinite_primes_modEq` (`thm:Dirichlet`).

## Main declarations

- `Papers.arxiv_2607_23076.paramSetA`, `Papers.arxiv_2607_23076.paramSetA_def`,
  `Papers.arxiv_2607_23076.mem_paramSetA_iff`.
- `Papers.arxiv_2607_23076.paramSetDAll`, `Papers.arxiv_2607_23076.paramSetDAll_def`,
  `Papers.arxiv_2607_23076.mem_paramSetDAll_iff`.
- `Papers.arxiv_2607_23076.paramSetDPP`, `Papers.arxiv_2607_23076.paramSetDPP_def`,
  `Papers.arxiv_2607_23076.mem_paramSetDPP_iff`,
  `Papers.arxiv_2607_23076.paramSetDPP_subset_paramSetDAll`.
- `Papers.arxiv_2607_23076.twoGenQuotFrob`, `Papers.arxiv_2607_23076.twoGenQuotFrob_def`,
  `Papers.arxiv_2607_23076.twoGenQuotFrob_coe_eq_numericalFrobenius`,
  `Papers.arxiv_2607_23076.consecutiveSemigroup`,
  `Papers.arxiv_2607_23076.consecutiveSemigroup_def`,
  `Papers.arxiv_2607_23076.consecutiveQuotFrob`,
  `Papers.arxiv_2607_23076.consecutiveQuotFrob_def`,
  `Papers.arxiv_2607_23076.consecutiveQuotFrob_coe_eq_numericalFrobenius`,
  `Papers.arxiv_2607_23076.consecutiveResidueMin`,
  `Papers.arxiv_2607_23076.consecutiveResidueMin_def`.
- `Papers.arxiv_2607_23076.mem_closure_pair_iff_unique_residue`,
  `Papers.arxiv_2607_23076.mem_consecutiveSemigroup_iff_div_mod`,
  `Papers.arxiv_2607_23076.mem_consecutiveSemigroup_mul_add_iff`,
  `Papers.arxiv_2607_23076.numericalGaps_consecutiveSemigroup`,
  `Papers.arxiv_2607_23076.bijective_consecutiveGapReflection`,
  `Papers.arxiv_2607_23076.numericalFrobenius_quotientBy_eq`,
  `Papers.arxiv_2607_23076.consecutiveQuotFrob_eq_sub_div`,
  `Papers.arxiv_2607_23076.consecutiveResidueMin_eq_sInf_triangle`,
  `Papers.arxiv_2607_23076.dirichlet_infinite_primes_modEq_int`,
  `Papers.arxiv_2607_23076.dirichlet_infinite_primes_modEq`.

## Source correspondence

Source: `FNQuotientNoExist.tex` (`arXiv:2607.23076`).

- Section 1 (`\eqref{eq:Dall}`, `\eqref{eq:Dpp}`): `paramSetA`, `paramSetDAll`, `paramSetDPP`,
  `twoGenQuotFrob`, `consecutiveSemigroup`, `consecutiveQuotFrob`.
- `\label{lem:membership2}`: `mem_closure_pair_iff_unique_residue`.
- `\label{lem:membership}`: `mem_consecutiveSemigroup_iff_div_mod`,
  `mem_consecutiveSemigroup_mul_add_iff`.
- `\label{prop:gaps-consecutive}`: `numericalGaps_consecutiveSemigroup`.
- `\label{prop:reflection-param}`: `bijective_consecutiveGapReflection`.
- `\label{prop:quotient-residue}`: `numericalFrobenius_quotientBy_eq`.
- `\label{cor:modular-minimization}`: `consecutiveResidueMin`, `consecutiveQuotFrob_eq_sub_div`,
  `consecutiveResidueMin_eq_sInf_triangle`.
- `\label{thm:Dirichlet}`: `dirichlet_infinite_primes_modEq_int`,
  `dirichlet_infinite_primes_modEq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_23076

section ParameterDomainsAndInvariants

/-- The parameter set `𝒜 = {(a, b, p) ∈ ℤ_{>0}^3 : 2 < p < a < b, p and a prime, gcd(a, b) = 1,
p ∤ b}` from Section 1. -/
def paramSetA : Set (ℕ × ℕ × ℕ) :=
  {t : ℕ × ℕ × ℕ |
    2 < t.2.2 ∧ t.2.2 < t.1 ∧ t.1 < t.2.1 ∧
      Nat.Prime t.2.2 ∧ Nat.Prime t.1 ∧ Nat.Coprime t.1 t.2.1 ∧ ¬ t.2.2 ∣ t.2.1}

/-- Definitional unfolding of `paramSetA`. -/
theorem paramSetA_def :
    paramSetA =
      {t : ℕ × ℕ × ℕ |
        2 < t.2.2 ∧ t.2.2 < t.1 ∧ t.1 < t.2.1 ∧
          Nat.Prime t.2.2 ∧ Nat.Prime t.1 ∧ Nat.Coprime t.1 t.2.1 ∧ ¬ t.2.2 ∣ t.2.1} := by
  rfl

/-- Membership characterization for `paramSetA`. -/
@[simp, grind =]
theorem mem_paramSetA_iff {a b p : ℕ} :
    (a, b, p) ∈ paramSetA ↔
      2 < p ∧ p < a ∧ a < b ∧ Nat.Prime p ∧ Nat.Prime a ∧ Nat.Coprime a b ∧ ¬ p ∣ b := by
  rfl

/-- The parameter set `𝒟_all = {(a, p) ∈ ℤ_{>0}^2 : p is prime and p < a}`. -/
def paramSetDAll : Set (ℕ × ℕ) :=
  {t : ℕ × ℕ | Nat.Prime t.2 ∧ t.2 < t.1}

/-- Definitional unfolding of `paramSetDAll`. -/
theorem paramSetDAll_def :
    paramSetDAll = {t : ℕ × ℕ | Nat.Prime t.2 ∧ t.2 < t.1} := by
  rfl

/-- Membership characterization for `paramSetDAll`. -/
@[simp, grind =]
theorem mem_paramSetDAll_iff {a p : ℕ} :
    (a, p) ∈ paramSetDAll ↔ Nat.Prime p ∧ p < a := by
  rfl

/-- The parameter set `𝒟_pp = {(a, p) ∈ ℤ_{>0}^2 : a, p are prime and 2 < p < a}`. -/
def paramSetDPP : Set (ℕ × ℕ) :=
  {t : ℕ × ℕ | Nat.Prime t.1 ∧ Nat.Prime t.2 ∧ 2 < t.2 ∧ t.2 < t.1}

/-- Definitional unfolding of `paramSetDPP`. -/
theorem paramSetDPP_def :
    paramSetDPP = {t : ℕ × ℕ | Nat.Prime t.1 ∧ Nat.Prime t.2 ∧ 2 < t.2 ∧ t.2 < t.1} := by
  rfl

/-- Membership characterization for `paramSetDPP`. -/
@[simp, grind =]
theorem mem_paramSetDPP_iff {a p : ℕ} :
    (a, p) ∈ paramSetDPP ↔ Nat.Prime a ∧ Nat.Prime p ∧ 2 < p ∧ p < a := by
  rfl

/-- Every pair in `𝒟_pp` belongs to `𝒟_all`. -/
theorem paramSetDPP_subset_paramSetDAll : paramSetDPP ⊆ paramSetDAll :=
  fun _ h ↦ ⟨h.2.1, h.2.2.2⟩

/-- The Frobenius number `g(⟨a, b⟩ / p)` of the quotient of `⟨a, b⟩` by `p`. -/
noncomputable def twoGenQuotFrob (a b p : ℕ) : ℕ :=
  (quotientBy (AddSubmonoid.closure ({a, b} : Set ℕ)) p).numericalFrobenius.toNat

/-- Definitional unfolding of `twoGenQuotFrob`. -/
theorem twoGenQuotFrob_def (a b p : ℕ) :
    twoGenQuotFrob a b p =
      (quotientBy (AddSubmonoid.closure ({a, b} : Set ℕ)) p).numericalFrobenius.toNat := by
  rfl

/-- On the intended domain (`0 < p < a < b` and `gcd(a, b) = 1`), the `ℕ`-valued `twoGenQuotFrob`
agrees with the `ℤ`-valued `numericalFrobenius` without truncation. -/
theorem twoGenQuotFrob_coe_eq_numericalFrobenius {a b p : ℕ} (hp : 0 < p) (hpa : p < a)
    (hab : a < b) (hcop : a.Coprime b) :
    (twoGenQuotFrob a b p : ℤ) =
      (quotientBy (AddSubmonoid.closure ({a, b} : Set ℕ)) p).numericalFrobenius := by
  have hS : (AddSubmonoid.closure ({a, b} : Set ℕ)).IsNumericalSemigroup :=
    (AddSubmonoid.isNumericalSemigroup_closure_pair_iff a b).mpr hcop
  have hSq := isNumericalSemigroup_quotientBy hS hp
  have hp_not : p ∉ AddSubmonoid.closure ({a, b} : Set ℕ) := by
    rw [AddSubmonoid.mem_closure_pair]
    rintro ⟨u, v, huv⟩
    simp only [smul_eq_mul] at huv
    rcases u with _ | u
    · rcases v with _ | v
      · simp at huv; omega
      · have : b ≤ (v + 1) * b := Nat.le_mul_of_pos_left b (Nat.succ_pos v)
        omega
    · have : a ≤ (u + 1) * a := Nat.le_mul_of_pos_left a (Nat.succ_pos u)
      omega
  have hne := quotientBy_ne_top_of_notMem hp_not
  rw [twoGenQuotFrob_def]
  exact Int.toNat_of_nonneg (AddSubmonoid.numericalFrobenius_nonneg hSq hne)

/-- The consecutive-generator numerical semigroup `S_a = ⟨a, a + 1⟩` (`a ≥ 2`). -/
def consecutiveSemigroup (a : ℕ) : AddSubmonoid ℕ :=
  AddSubmonoid.closure ({a, a + 1} : Set ℕ)

/-- Definitional unfolding of `consecutiveSemigroup`. -/
theorem consecutiveSemigroup_def (a : ℕ) :
    consecutiveSemigroup a = AddSubmonoid.closure ({a, a + 1} : Set ℕ) := by
  rfl

/-- The Frobenius number `G(a, p) = g(S_a / p)` of the quotient `⟨a, a + 1⟩ / p`. -/
noncomputable def consecutiveQuotFrob (a p : ℕ) : ℕ :=
  (quotientBy (consecutiveSemigroup a) p).numericalFrobenius.toNat

/-- Definitional unfolding of `consecutiveQuotFrob`. -/
theorem consecutiveQuotFrob_def (a p : ℕ) :
    consecutiveQuotFrob a p =
      (quotientBy (consecutiveSemigroup a) p).numericalFrobenius.toNat := by
  rfl

/-- The residue minimum `w(a, p) = min {s ∈ ⟨a, a + 1⟩ : s ≡ F_a [MOD p]}`. -/
noncomputable def consecutiveResidueMin (a p : ℕ) : ℕ :=
  residueMin (consecutiveSemigroup a) p

/-- Definitional unfolding of `consecutiveResidueMin`. -/
theorem consecutiveResidueMin_def (a p : ℕ) :
    consecutiveResidueMin a p = residueMin (consecutiveSemigroup a) p := by
  rfl

private lemma coprime_self_add_one (a : ℕ) : Nat.Coprime a (a + 1) :=
  Nat.coprime_self_add_right.mpr (Nat.coprime_one_right a)

/-- `consecutiveQuotFrob a p` coincides with `twoGenQuotFrob a (a + 1) p`. -/
theorem consecutiveQuotFrob_eq_twoGenQuotFrob (a p : ℕ) :
    consecutiveQuotFrob a p = twoGenQuotFrob a (a + 1) p := by
  rfl

/-- On the intended domain (`1 ≤ p < a`), `consecutiveQuotFrob a p` agrees with the `ℤ`-valued
`numericalFrobenius` without truncation. -/
theorem consecutiveQuotFrob_coe_eq_numericalFrobenius {a p : ℕ} (hp : 1 ≤ p) (hpa : p < a) :
    (consecutiveQuotFrob a p : ℤ) =
      (quotientBy (consecutiveSemigroup a) p).numericalFrobenius := by
  rw [consecutiveQuotFrob_eq_twoGenQuotFrob, consecutiveSemigroup_def]
  exact twoGenQuotFrob_coe_eq_numericalFrobenius (by omega) hpa (Nat.lt_succ_self a)
    (coprime_self_add_one a)

/-- For every `a`, `consecutiveSemigroup a` is a numerical semigroup. -/
theorem isNumericalSemigroup_consecutiveSemigroup (a : ℕ) :
    (consecutiveSemigroup a).IsNumericalSemigroup :=
  (AddSubmonoid.isNumericalSemigroup_closure_pair_iff a (a + 1)).mpr (coprime_self_add_one a)

/-- For `a ≥ 2`, `consecutiveSemigroup a` is a proper submonoid of `ℕ`. -/
theorem consecutiveSemigroup_ne_top {a : ℕ} (ha : 2 ≤ a) :
    consecutiveSemigroup a ≠ ⊤ := by
  intro htop
  have h1 : (1 : ℕ) ∈ consecutiveSemigroup a := htop ▸ trivial
  rw [consecutiveSemigroup_def, mem_closure_consecutive_iff ha] at h1
  rw [Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)] at h1
  omega

/-- For `a ≥ 2`, `consecutiveSemigroup a` is symmetric. -/
theorem isSymmetricNumerical_consecutiveSemigroup {a : ℕ} (ha : 2 ≤ a) :
    (consecutiveSemigroup a).IsSymmetricNumerical :=
  isSymmetricNumerical_closure_pair (by omega) (by omega) (coprime_self_add_one a)

/-- For `a ≥ 2`, the Frobenius number of `consecutiveSemigroup a` is `F_a = a ^ 2 - a - 1`. -/
theorem numericalFrobenius_toNat_consecutiveSemigroup {a : ℕ} (ha : 2 ≤ a) :
    (consecutiveSemigroup a).numericalFrobenius.toNat = a ^ 2 - a - 1 := by
  rw [consecutiveSemigroup_def,
    numericalFrobenius_toNat_closure_pair (by omega) (by omega)
      (coprime_self_add_one a)]
  have hsq : a * (a + 1) = a ^ 2 + a := by ring
  omega

end ParameterDomainsAndInvariants

section SectionTwoProperties

/-- **Two-generator membership (`lem:membership2`)**: for `a, b ∈ ℤ_{>0}` with `gcd(a, b) = 1`
and `n ∈ ℕ`, there is a unique `r ∈ {0, 1, …, a - 1}` such that `n ≡ r * b [MOD a]`, and for
this `r`, `n ∈ ⟨a, b⟩ ↔ r * b ≤ n`. -/
theorem mem_closure_pair_iff_unique_residue {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (n : ℕ) :
    (∃! r : ℕ, r < a ∧ n ≡ r * b [MOD a]) ∧
      (∀ r : ℕ, r < a → n ≡ r * b [MOD a] →
        (n ∈ AddSubmonoid.closure ({a, b} : Set ℕ) ↔ r * b ≤ n)) := by
  refine ⟨existsUnique_modEq_mul_of_coprime ha hab n, fun r hr hmod ↦ ?_⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hb) with rfl | _
  · have hr_eq : r = n % a := by
      have hmod' : n % a = (r * Nat.succ 0) % a := hmod
      simpa [Nat.mod_eq_of_lt hr] using hmod'.symm
    have hle : r * Nat.succ 0 ≤ n := by
      rw [hr_eq, Nat.mul_one]
      exact Nat.mod_le n a
    refine iff_of_true ?_ hle
    rw [← mul_one n, ← smul_eq_mul]
    exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_insert_of_mem a rfl)) n
  · exact mem_closure_pair_iff_modEq hab hr hmod

/-- **Euclidean membership criterion (`lem:membership`)**: for `a ≥ 2` and `n ∈ ℕ`,
`n ∈ ⟨a, a + 1⟩ ↔ n % a ≤ n / a`. -/
theorem mem_consecutiveSemigroup_iff_div_mod {a : ℕ} (ha : 2 ≤ a) (n : ℕ) :
    n ∈ consecutiveSemigroup a ↔ n % a ≤ n / a :=
  mem_closure_consecutive_iff ha n

/-- Quotient-remainder form of `lem:membership`: for `a ≥ 2` and `0 ≤ j ≤ a - 1`,
`q * a + j ∈ ⟨a, a + 1⟩ ↔ j ≤ q`. -/
theorem mem_consecutiveSemigroup_mul_add_iff {a : ℕ} (ha : 2 ≤ a) {q j : ℕ} (hj : j < a) :
    q * a + j ∈ consecutiveSemigroup a ↔ j ≤ q :=
  mem_closure_consecutive_mul_add_iff ha hj

/-- **Gap set of `⟨a, a + 1⟩` (`prop:gaps-consecutive`)**: for `a ≥ 2`,
`Gap(⟨a, a + 1⟩) = {q * a + j : 0 ≤ q ≤ a - 2, q + 1 ≤ j ≤ a - 1}`. -/
theorem numericalGaps_consecutiveSemigroup {a : ℕ} (ha : 2 ≤ a) :
    (consecutiveSemigroup a).numericalGaps =
      {n : ℕ | ∃ q j : ℕ, q ≤ a - 2 ∧ q + 1 ≤ j ∧ j ≤ a - 1 ∧ n = q * a + j} :=
  numericalGaps_closure_consecutive ha

/-- **Gap reflection parametrization (`prop:reflection-param`)**: for `a ≥ 2`, the map
`(i, j) ↦ a ^ 2 - a - 1 - i * a - j` is a bijection from `{(i, j) ∈ ℕ^2 : j ≤ i ≤ a - 2}` onto
`Gap(⟨a, a + 1⟩)`. -/
theorem bijective_consecutiveGapReflection {a : ℕ} (ha : 2 ≤ a) :
    Set.BijOn (consecutiveGapReflection a)
      {p : ℕ × ℕ | p.2 ≤ p.1 ∧ p.1 ≤ a - 2}
      (consecutiveSemigroup a).numericalGaps :=
  bijective_consecutiveGapReflection_closure ha

/-- **Strazzanti's residue-minimum formula (`prop:quotient-residue`)**: for a symmetric numerical
semigroup `S ≠ ⊤` and `p ∈ ℤ_{>0}` with `S / p ≠ ⊤`, `ω_p(S) ≤ F(S)`, `p ∣ F(S) - ω_p(S)`, and
`F(S / p) = (F(S) - ω_p(S)) / p`. -/
theorem numericalFrobenius_quotientBy_eq {S : AddSubmonoid ℕ}
    (hsym : S.IsSymmetricNumerical) (hne : S ≠ ⊤) {p : ℕ} (hp : 0 < p)
    (hq : quotientBy S p ≠ ⊤) :
    residueMin S p ≤ S.numericalFrobenius.toNat ∧
      p ∣ S.numericalFrobenius.toNat - residueMin S p ∧
      (quotientBy S p).numericalFrobenius.toNat =
        (S.numericalFrobenius.toNat - residueMin S p) / p :=
  ⟨residueMin_le_numericalFrobenius hsym hne hp hq,
    dvd_numericalFrobenius_sub_residueMin hsym hne hp hq,
    numericalFrobenius_quotientBy_toNat_eq hsym hne hp hq⟩

/-- **Modular minimization formula (`cor:modular-minimization`, first part)**: for `a > p ≥ 1`,
`w(a, p) ≤ a ^ 2 - a - 1`, `p ∣ a ^ 2 - a - 1 - w(a, p)`, and
`G(a, p) = (a ^ 2 - a - 1 - w(a, p)) / p`. -/
theorem consecutiveQuotFrob_eq_sub_div {a p : ℕ} (hp : 1 ≤ p) (hpa : p < a) :
    consecutiveResidueMin a p ≤ a ^ 2 - a - 1 ∧
      p ∣ a ^ 2 - a - 1 - consecutiveResidueMin a p ∧
      consecutiveQuotFrob a p = (a ^ 2 - a - 1 - consecutiveResidueMin a p) / p := by
  have ha : 2 ≤ a := by omega
  have hsym := isSymmetricNumerical_consecutiveSemigroup ha
  have hne := consecutiveSemigroup_ne_top ha
  have hFa := numericalFrobenius_toNat_consecutiveSemigroup ha
  have hp_not : p ∉ consecutiveSemigroup a := by
    rw [mem_consecutiveSemigroup_iff_div_mod ha, Nat.mod_eq_of_lt hpa, Nat.div_eq_of_lt hpa]
    omega
  have hq : quotientBy (consecutiveSemigroup a) p ≠ ⊤ :=
    quotientBy_ne_top_of_notMem hp_not
  have hres := numericalFrobenius_quotientBy_eq hsym hne (by omega) hq
  rw [hFa] at hres
  exact hres

/-- **Triangle minimization formula (`cor:modular-minimization`, second part)**: for `a > p ≥ 1`,
`w(a, p) = min {i * a + j : 0 ≤ j ≤ i ≤ a - 2, i * a + j ≡ a ^ 2 - a - 1 [MOD p]}`. -/
theorem consecutiveResidueMin_eq_sInf_triangle {a p : ℕ} (hp : 1 ≤ p) (hpa : p < a) :
    consecutiveResidueMin a p =
      sInf {s : ℕ | ∃ i j : ℕ, j ≤ i ∧ i ≤ a - 2 ∧
        s = i * a + j ∧ i * a + j ≡ a ^ 2 - a - 1 [MOD p]} := by
  have ha : 2 ≤ a := by omega
  have ha0 : 0 < a := by omega
  have hS := isNumericalSemigroup_consecutiveSemigroup a
  have hsym := isSymmetricNumerical_consecutiveSemigroup ha
  have hne := consecutiveSemigroup_ne_top ha
  have hFa := numericalFrobenius_toNat_consecutiveSemigroup ha
  have hp_not : p ∉ consecutiveSemigroup a := by
    rw [mem_consecutiveSemigroup_iff_div_mod ha, Nat.mod_eq_of_lt hpa, Nat.div_eq_of_lt hpa]
    omega
  have hq : quotientBy (consecutiveSemigroup a) p ≠ ⊤ :=
    quotientBy_ne_top_of_notMem hp_not
  let T : Set ℕ := {s : ℕ | ∃ i j : ℕ, j ≤ i ∧ i ≤ a - 2 ∧
    s = i * a + j ∧ i * a + j ≡ a ^ 2 - a - 1 [MOD p]}
  have hsub : T ⊆ {s : ℕ | s ∈ consecutiveSemigroup a ∧
      s ≡ (consecutiveSemigroup a).numericalFrobenius.toNat [MOD p]} := by
    rintro s ⟨i, j, hji, hi, rfl, hmod⟩
    rw [Set.mem_ofPred_eq, hFa]
    refine ⟨?_, hmod⟩
    exact (mem_consecutiveSemigroup_mul_add_iff ha (by omega : j < a)).mpr hji
  have hw_mem_S : consecutiveResidueMin a p ∈ consecutiveSemigroup a :=
    (residueMin_mem_and_modEq hS (by omega)).1
  have hw_mod : consecutiveResidueMin a p ≡ a ^ 2 - a - 1 [MOD p] := by
    rw [← hFa]
    exact (residueMin_mem_and_modEq hS (by omega)).2
  have hw_lt : consecutiveResidueMin a p < a ^ 2 - a - 1 := by
    have hle := residueMin_add_le_numericalFrobenius hsym hne (by omega) hq
    rw [hFa] at hle
    rw [consecutiveResidueMin_def]
    omega
  have hw_in_T : consecutiveResidueMin a p ∈ T := by
    let w := consecutiveResidueMin a p
    let i := w / a
    let j := w % a
    have hw_eq : w = i * a + j := (Nat.div_add_mod w a).symm.trans (by rw [mul_comm])
    have hji : j ≤ i := (mem_consecutiveSemigroup_iff_div_mod ha w).mp hw_mem_S
    have hFa_decomp : a ^ 2 - a - 1 = (a - 2) * a + (a - 1) := by
      have hsq : (a - 2) * a + 2 * a = a ^ 2 := by
        calc (a - 2) * a + 2 * a = (a - 2 + 2) * a := (add_mul (a - 2) 2 a).symm
          _ = a * a := by congr 1; omega
          _ = a ^ 2 := (sq a).symm
      omega
    have hi_le : i ≤ a - 2 := by
      by_contra! hgt
      have hi1 : a - 1 ≤ i := by omega
      have hmul : (a - 1) * a ≤ i * a := Nat.mul_le_mul_right a hi1
      have hge_Fa : a ^ 2 - a - 1 < (a - 1) * a := by
        rw [hFa_decomp]
        have hstep : (a - 2) * a + a = (a - 1) * a := by
          calc (a - 2) * a + a = (a - 2 + 1) * a := by rw [add_mul, one_mul]
            _ = (a - 1) * a := by congr 1; omega
        omega
      omega
    exact ⟨i, j, hji, hi_le, hw_eq, hw_eq ▸ hw_mod⟩
  refine le_antisymm ?_ ?_
  · exact le_csInf ⟨consecutiveResidueMin a p, hw_in_T⟩ fun s hs ↦
      residueMin_le_of_mem_of_modEq (hsub hs).1 (hsub hs).2
  · exact Nat.sInf_le hw_in_T

/-- **Dirichlet's theorem on primes in arithmetic progressions (`thm:Dirichlet`, integer residue)**:
for `q ≥ 2` and `r : ℤ` with `Int.gcd r q = 1`, there are infinitely many primes
`p ≡ r [ZMOD q]`. -/
theorem dirichlet_infinite_primes_modEq_int {q : ℕ} {r : ℤ} (hq : 2 ≤ q)
    (hrq : Int.gcd r (q : ℤ) = 1) :
    {p : ℕ | Nat.Prime p ∧ (p : ℤ) ≡ r [ZMOD (q : ℤ)]}.Infinite := by
  have hq0 : (q : ℤ) ≠ 0 := by omega
  let r₀ : ℕ := (r % (q : ℤ)).toNat
  have hr₀_nonneg : 0 ≤ r % (q : ℤ) := Int.emod_nonneg r hq0
  have hr₀_coe : (r₀ : ℤ) = r % (q : ℤ) := Int.toNat_of_nonneg hr₀_nonneg
  have hr₀_cop : r₀.Coprime q := by
    rw [Nat.Coprime]
    have h1 : Int.gcd (r % (q : ℤ)) (q : ℤ) = Int.gcd r (q : ℤ) := Int.gcd_emod r (q : ℤ)
    have h2 : Int.gcd (r₀ : ℤ) (q : ℤ) = Nat.gcd r₀ q := Int.gcd_natCast_natCast r₀ q
    rw [← h2, hr₀_coe, h1, hrq]
  refine Set.infinite_of_forall_exists_gt fun n ↦ ?_
  obtain ⟨p, hgt, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq n (by omega : q ≠ 0) hr₀_cop
  refine ⟨p, ⟨hp, ?_⟩, hgt⟩
  have hz : (p : ℤ) ≡ (r₀ : ℤ) [ZMOD (q : ℤ)] := Int.natCast_modEq_iff.mpr hmod
  exact hz.trans (by rw [hr₀_coe]; exact Int.mod_modEq r (q : ℤ))

/-- **Dirichlet's theorem on primes in arithmetic progressions (`thm:Dirichlet`, natural residue)**:
for `q ≥ 2` and `r : ℕ` with `gcd(r, q) = 1`, there are infinitely many primes `p ≡ r [MOD q]`. -/
theorem dirichlet_infinite_primes_modEq {q r : ℕ} (hq : 2 ≤ q) (hrq : r.Coprime q) :
    {p : ℕ | Nat.Prime p ∧ p ≡ r [MOD q]}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun n ↦ ?_
  obtain ⟨p, hgt, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq n (by omega : q ≠ 0) hrq
  exact ⟨p, ⟨hp, hmod⟩, hgt⟩

end SectionTwoProperties

end Papers.arxiv_2607_23076
