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

public import PaperLib.AlgebraicGeometry.Singularity.WeierstrassSemigroup
public import PaperLib.NumberTheory.NumericalSemigroup.Apery
public import Mathlib.Data.Nat.ModEq

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Quotients of Numerical Semigroups, Symmetry, and Residue-Minimum Formulas

This module develops the theory of quotients `S / p = {n ∈ ℕ | p * n ∈ S}` of additive
submonoids and numerical semigroups `S : AddSubmonoid ℕ` by positive integers `p`, together with
two-generator membership, Sylvester's Frobenius number formula, symmetry of two-generator
numerical semigroups, Strazzanti's residue-minimum formula, and the gap reflection bijection for
consecutive-generator semigroups `⟨a, a + 1⟩` used in Section 2 of Feihu Liu's *"On the Frobenius
Number of Quotients of Numerical Semigroups"* (`arXiv:2607.23076`):

1. **Quotient submonoids (`quotientBy`)**: closure under addition and `0`, inclusion
   `S ≤ quotientBy S p`, preservation of `IsNumericalSemigroup` for `0 < p`, characterization
   `quotientBy S p = ⊤ ↔ p ∈ S`, composition `quotientBy (quotientBy S p) q = quotientBy S (p * q)`,
   and divisor reduction `quotientBy (closure {a, b}) p = closure {a / p, b}` when `0 < p`,
   `p ∣ a`, and `p.Coprime b`.
2. **Two-generator membership, Frobenius number, and symmetry**: residue-class membership
   criterion `n ∈ closure {a, b} ↔ r * b ≤ n` where `r < a` satisfies `n ≡ r * b [MOD a]`,
   Sylvester's Frobenius number formula for `closure {a, b}`, and symmetry
   `(closure {a, b}).IsSymmetricNumerical` for coprime positive integers `a, b` (`prop:symmetry`).
3. **Strazzanti's residue-minimum formula (`prop:quotient-residue`)**: for a proper symmetric
   numerical semigroup `S ≠ ⊤` and `p > 0` with `quotientBy S p ≠ ⊤`, the residue minimum
   `residueMin S p = sInf {s ∈ S | s ≡ S.numericalFrobenius.toNat [MOD p]}` satisfies
   `residueMin S p + p ≤ S.numericalFrobenius.toNat`,
   `p ∣ S.numericalFrobenius.toNat - residueMin S p`, and
   `(quotientBy S p).numericalFrobenius.toNat = (S.numericalFrobenius.toNat - residueMin S p) / p`.
4. **Consecutive-generator semigroups `⟨a, a + 1⟩`**: Euclidean division membership criterion
   `n ∈ closure {a, a + 1} ↔ n % a ≤ n / a`, explicit gap set description, and reflection
   bijection `(i, j) ↦ a ^ 2 - a - 1 - i * a - j` from `{(i, j) | j ≤ i ∧ i ≤ a - 2}` onto
   `(closure {a, a + 1}).numericalGaps`, together with positive and non-symmetric negative
   witnesses.

## Main declarations

- `Papers.arxiv_2607_23076.quotientBy`, `Papers.arxiv_2607_23076.quotientBy_def`,
  `Papers.arxiv_2607_23076.mem_quotientBy_iff`, `Papers.arxiv_2607_23076.le_quotientBy`,
  `Papers.arxiv_2607_23076.isNumericalSemigroup_quotientBy`,
  `Papers.arxiv_2607_23076.quotientBy_eq_top_iff`,
  `Papers.arxiv_2607_23076.quotientBy_ne_top_of_notMem`,
  `Papers.arxiv_2607_23076.quotientBy_one`, `Papers.arxiv_2607_23076.quotientBy_mul`,
  `Papers.arxiv_2607_23076.quotientBy_closure_pair_dvd`.
- `Papers.arxiv_2607_23076.existsUnique_modEq_mul_of_coprime`,
  `Papers.arxiv_2607_23076.mem_closure_pair_iff_modEq`,
  `Papers.arxiv_2607_23076.numericalFrobenius_closure_pair`,
  `Papers.arxiv_2607_23076.numericalFrobenius_toNat_closure_pair`,
  `Papers.arxiv_2607_23076.isSymmetricNumerical_closure_pair`,
  `Papers.arxiv_2607_23076.isSymmetricNumerical_mem_iff_sub_notMem`.
- `Papers.arxiv_2607_23076.residueMin`, `Papers.arxiv_2607_23076.residueMin_def`,
  `Papers.arxiv_2607_23076.residueMin_mem_and_modEq`,
  `Papers.arxiv_2607_23076.residueMin_le_of_mem_of_modEq`,
  `Papers.arxiv_2607_23076.residueMin_eq_of_mem_of_forall_le`,
  `Papers.arxiv_2607_23076.residueMin_add_le_numericalFrobenius`,
  `Papers.arxiv_2607_23076.residueMin_le_numericalFrobenius`,
  `Papers.arxiv_2607_23076.dvd_numericalFrobenius_sub_residueMin`,
  `Papers.arxiv_2607_23076.numericalFrobenius_quotientBy_toNat_eq`.
- `Papers.arxiv_2607_23076.mem_closure_consecutive_iff`,
  `Papers.arxiv_2607_23076.mem_closure_consecutive_mul_add_iff`,
  `Papers.arxiv_2607_23076.numericalGaps_closure_consecutive`,
  `Papers.arxiv_2607_23076.consecutiveGapReflection`,
  `Papers.arxiv_2607_23076.consecutiveGapReflection_def`,
  `Papers.arxiv_2607_23076.bijective_consecutiveGapReflection_closure`.

## Source correspondence

Source: `FNQuotientNoExist.tex` (`arXiv:2607.23076`), Section 2.

- `\label{lem:membership2}`: `existsUnique_modEq_mul_of_coprime`, `mem_closure_pair_iff_modEq`.
- `\label{lem:membership}`: `mem_closure_consecutive_iff`, `mem_closure_consecutive_mul_add_iff`.
- `\label{prop:gaps-consecutive}`: `numericalGaps_closure_consecutive`.
- `\label{prop:reflection-param}`: `consecutiveGapReflection`,
  `bijective_consecutiveGapReflection_closure`.
- `\label{prop:symmetry}`: `isSymmetricNumerical_closure_pair`.
- `\label{prop:quotient-residue}`: `residueMin`, `residueMin_le_numericalFrobenius`,
  `dvd_numericalFrobenius_sub_residueMin`, `numericalFrobenius_quotientBy_toNat_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_23076

open AddSubmonoid

section QuotientBasic

/-- The quotient `S / p = {n ∈ ℕ | p * n ∈ S}` of an additive submonoid `S ≤ ℕ` by `p : ℕ`. -/
def quotientBy (S : AddSubmonoid ℕ) (p : ℕ) : AddSubmonoid ℕ where
  carrier := {n : ℕ | p * n ∈ S}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    have hmul : p * (x + y) = p * x + p * y := Nat.mul_add p x y
    rw [Set.mem_ofPred_eq, hmul]
    exact S.add_mem hx hy

/-- Definitional unfolding of `quotientBy`. -/
theorem quotientBy_def (S : AddSubmonoid ℕ) (p : ℕ) :
    (quotientBy S p : Set ℕ) = {n : ℕ | p * n ∈ S} := rfl

/-- Membership characterization of `quotientBy S p`. -/
@[simp, grind =]
theorem mem_quotientBy_iff {S : AddSubmonoid ℕ} {p n : ℕ} :
    n ∈ quotientBy S p ↔ p * n ∈ S :=
  Iff.rfl

/-- Every additive submonoid `S ≤ ℕ` is contained in `quotientBy S p`. -/
theorem le_quotientBy (S : AddSubmonoid ℕ) (p : ℕ) : S ≤ quotientBy S p := by
  intro n hn
  rw [mem_quotientBy_iff, ← smul_eq_mul]
  exact nsmul_mem hn p

/-- The quotient `quotientBy S p` equals `⊤` if and only if `p ∈ S`. -/
@[simp, grind =]
theorem quotientBy_eq_top_iff (S : AddSubmonoid ℕ) (p : ℕ) :
    quotientBy S p = ⊤ ↔ p ∈ S := by
  constructor
  · intro htop
    have h1 : (1 : ℕ) ∈ quotientBy S p := htop ▸ trivial
    simpa [mem_quotientBy_iff] using h1
  · intro hp
    refine top_unique fun n _ ↦ ?_
    rw [mem_quotientBy_iff, mul_comm, ← smul_eq_mul]
    exact nsmul_mem hp n

/-- If `p ∉ S`, then `quotientBy S p` is a proper submonoid of `ℕ`. -/
theorem quotientBy_ne_top_of_notMem {S : AddSubmonoid ℕ} {p : ℕ} (hp : p ∉ S) :
    quotientBy S p ≠ ⊤ :=
  (quotientBy_eq_top_iff S p).not.mpr hp

/-- If `S` is a numerical semigroup and `0 < p`, then `quotientBy S p` is a numerical semigroup. -/
theorem isNumericalSemigroup_quotientBy {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {p : ℕ} (hp : 0 < p) : (quotientBy S p).IsNumericalSemigroup := by
  rw [isNumericalSemigroup_def]
  refine (Set.finite_lt_nat S.numericalConductor).subset fun n hn ↦ ?_
  rw [Set.mem_compl_iff, SetLike.mem_coe, mem_quotientBy_iff] at hn
  rw [Set.mem_ofPred_eq]
  have hle : n ≤ p * n := Nat.le_mul_of_pos_left n hp
  by_contra! hge
  exact hn (mem_of_numericalConductor_le hS (hge.trans hle))

/-- Taking the quotient by `1` leaves `S` unchanged. -/
@[simp, grind =]
theorem quotientBy_one (S : AddSubmonoid ℕ) : quotientBy S 1 = S := by
  ext n
  simp [mem_quotientBy_iff]

/-- Iterated quotients satisfy `quotientBy (quotientBy S p) q = quotientBy S (p * q)`. -/
theorem quotientBy_mul (S : AddSubmonoid ℕ) (p q : ℕ) :
    quotientBy (quotientBy S p) q = quotientBy S (p * q) := by
  ext n
  simp [mem_quotientBy_iff, mul_assoc]

/-- Divisor reduction for two-generator submonoids: if `0 < p`, `p ∣ a`, and `p.Coprime b`, then
`quotientBy (closure {a, b}) p = closure {a / p, b}`. -/
theorem quotientBy_closure_pair_dvd {a b p : ℕ} (hp : 0 < p) (hpa : p ∣ a)
    (hpb : p.Coprime b) :
    quotientBy (AddSubmonoid.closure ({a, b} : Set ℕ)) p =
      AddSubmonoid.closure ({a / p, b} : Set ℕ) := by
  obtain ⟨d, rfl⟩ := hpa
  have hd : p * d / p = d := Nat.mul_div_right d hp
  rw [hd]
  ext n
  simp only [mem_quotientBy_iff, mem_closure_pair, smul_eq_mul]
  constructor
  · rintro ⟨u, v, huv⟩
    have hdvd_vb : p ∣ v * b := by
      refine ⟨n - u * d, ?_⟩
      have hle : u * (p * d) ≤ p * n := by omega
      have hsub : p * n - u * (p * d) = v * b := by omega
      have hmul_sub : p * (n - u * d) = p * n - p * (u * d) := Nat.mul_sub_left_distrib p n (u * d)
      have hassoc : p * (u * d) = u * (p * d) := by ring
      omega
    have hdvd_v : p ∣ v := hpb.dvd_of_dvd_mul_right hdvd_vb
    obtain ⟨q, rfl⟩ := hdvd_v
    refine ⟨u, q, ?_⟩
    have hmul : p * (u * d + q * b) = p * n := by
      calc p * (u * d + q * b) = u * (p * d) + p * q * b := by ring
        _ = p * n := huv
    exact Nat.eq_of_mul_eq_mul_left hp hmul
  · rintro ⟨u, v, rfl⟩
    exact ⟨u, p * v, by ring⟩

end QuotientBasic

section TwoGeneratorAndSymmetry

/-- Unique residue representation `n ≡ r * b [MOD a]` with `r < a` for coprime `a, b` with
`0 < a`. -/
theorem existsUnique_modEq_mul_of_coprime {a b : ℕ} (ha : 0 < a) (hab : a.Coprime b) (n : ℕ) :
    ∃! r : ℕ, r < a ∧ n ≡ r * b [MOD a] := by
  have : NeZero a := ⟨ha.ne'⟩
  have hunit : IsUnit (b : ZMod a) := (ZMod.isUnit_iff_coprime b a).mpr hab.symm
  let r0 : ZMod a := (n : ZMod a) * hunit.unit⁻¹
  refine ⟨r0.val, ⟨ZMod.val_lt r0, ?_⟩, ?_⟩
  · rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    simp [r0, mul_assoc]
  · rintro r ⟨hra, hmod⟩
    rw [← ZMod.natCast_eq_natCast_iff] at hmod
    push_cast at hmod
    have hmul_inv : (b : ZMod a) * hunit.unit⁻¹ = 1 := hunit.mul_val_inv
    have hr_eq : (r : ZMod a) = r0 := by
      calc (r : ZMod a) = (r : ZMod a) * 1 := (mul_one _).symm
        _ = (r : ZMod a) * ((b : ZMod a) * hunit.unit⁻¹) := by rw [hmul_inv]
        _ = (r : ZMod a) * (b : ZMod a) * hunit.unit⁻¹ := (mul_assoc _ _ _).symm
        _ = (n : ZMod a) * hunit.unit⁻¹ := by rw [← hmod]
        _ = r0 := rfl
    have hval := congrArg ZMod.val hr_eq
    simpa [ZMod.val_natCast_of_lt hra] using hval

/-- Membership criterion for `⟨a, b⟩`: for `a.Coprime b` and `r < a` with
`n ≡ r * b [MOD a]`, one has `n ∈ closure {a, b} ↔ r * b ≤ n`. -/
theorem mem_closure_pair_iff_modEq {a b : ℕ} (hab : a.Coprime b)
    {n r : ℕ} (hr : r < a) (hmod : n ≡ r * b [MOD a]) :
    n ∈ AddSubmonoid.closure ({a, b} : Set ℕ) ↔ r * b ≤ n := by
  rw [mem_closure_pair]
  simp only [smul_eq_mul]
  constructor
  · rintro ⟨u, v, rfl⟩
    have hvb : v * b ≡ r * b [MOD a] := by
      have h1 : u * a + v * b ≡ 0 + v * b [MOD a] :=
        Nat.ModEq.add_right (v * b) (Nat.modEq_zero_iff_dvd.mpr ⟨u, mul_comm u a⟩)
      rw [zero_add] at h1
      exact h1.symm.trans hmod
    have hv_mod : v ≡ r [MOD a] := Nat.ModEq.cancel_right_of_coprime hab.gcd_eq_one hvb
    have hv_ge : r ≤ v := by
      by_contra! hlt
      have hmod_eq : v % a = r % a := hv_mod
      rw [Nat.mod_eq_of_lt (hlt.trans hr), Nat.mod_eq_of_lt hr] at hmod_eq
      omega
    exact le_add_of_le_right (Nat.mul_le_mul_right b hv_ge)
  · intro hle
    have hdvd : a ∣ n - r * b := (Nat.modEq_iff_dvd' hle).mp hmod.symm
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨q, r, ?_⟩
    have hcomm : a * q = q * a := mul_comm a q
    omega

/-- Sylvester's Frobenius number formula in `ℤ` for `closure {a, b}` with `1 < a`, `1 < b`,
and `a.Coprime b`. -/
theorem numericalFrobenius_closure_pair {a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hab : a.Coprime b) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalFrobenius = (a : ℤ) * b - a - b := by
  have hnat : (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalFrobenius = (a * b - a - b : ℕ) := by
    rw [numericalFrobenius_eq_natCast_iff]
    simpa using frobeniusNumber_iff.mp (frobeniusNumber_pair hab ha hb)
  have hle : a + b ≤ a * b := Nat.add_le_mul ha hb
  rw [hnat]
  omega

/-- Sylvester's Frobenius number formula in `ℕ` for `closure {a, b}` with `1 < a`, `1 < b`,
and `a.Coprime b`. -/
theorem numericalFrobenius_toNat_closure_pair {a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hab : a.Coprime b) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalFrobenius.toNat = a * b - a - b := by
  rw [numericalFrobenius_closure_pair ha hb hab]
  have hle : a + b ≤ a * b := Nat.add_le_mul ha hb
  omega

/-- **Symmetry of `⟨a, b⟩` (`prop:symmetry`)**: every two-generator numerical semigroup
`closure {a, b}` (`0 < a`, `0 < b`, `a.Coprime b`) is symmetric (`c(S) = 2 * g(S)`). -/
theorem isSymmetricNumerical_closure_pair {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).IsSymmetricNumerical := by
  by_cases ha1 : a = 1
  · subst ha1
    have htop : AddSubmonoid.closure ({1, b} : Set ℕ) = ⊤ := by
      refine top_unique fun n _ ↦ ?_
      rw [← mul_one n, ← smul_eq_mul]
      exact nsmul_mem (subset_closure (by simp)) n
    rw [htop]
    exact isSymmetricNumerical_top
  by_cases hb1 : b = 1
  · subst hb1
    have htop : AddSubmonoid.closure ({a, 1} : Set ℕ) = ⊤ := by
      refine top_unique fun n _ ↦ ?_
      rw [← mul_one n, ← smul_eq_mul]
      exact nsmul_mem (subset_closure (by simp)) n
    rw [htop]
    exact isSymmetricNumerical_top
  have ha1' : 1 < a := by omega
  have hb1' : 1 < b := by omega
  rw [isSymmetricNumerical_iff]
  refine ⟨(isNumericalSemigroup_closure_pair_iff a b).mpr hab, ?_⟩
  have hF := numericalFrobenius_closure_pair ha1' hb1' hab
  have hadd := numericalFrobenius_add_one (AddSubmonoid.closure ({a, b} : Set ℕ))
  have hg := numericalGenus_closure_pair ha hb hab
  have hle : a + b ≤ a * b := Nat.add_le_mul ha1' hb1'
  have hc : (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalConductor = a * b - a - b + 1 := by
    omega
  have hprod : (a - 1) * (b - 1) + a + b = a * b + 1 := by
    zify [ha, hb]
    ring
  have heven : 2 ∣ (a - 1) * (b - 1) := by
    by_cases ha2 : 2 ∣ a
    · have hb2 : ¬ 2 ∣ b := fun hb2 ↦ by
        have h2 : 2 ∣ Nat.gcd a b := Nat.dvd_gcd ha2 hb2
        rw [hab.gcd_eq_one] at h2
        omega
      exact dvd_mul_of_dvd_right (by omega) (a - 1)
    · exact dvd_mul_of_dvd_left (by omega) (b - 1)
  rw [hc, hg]
  omega

/-- Gap-reflection duality in terms of `S.numericalFrobenius.toNat` for a proper symmetric
numerical semigroup `S ≠ ⊤`. -/
theorem isSymmetricNumerical_mem_iff_sub_notMem {S : AddSubmonoid ℕ}
    (hsym : S.IsSymmetricNumerical) (hne : S ≠ ⊤) {n : ℕ}
    (hn : n ≤ S.numericalFrobenius.toNat) :
    n ∈ S ↔ S.numericalFrobenius.toNat - n ∉ S := by
  have hS : S.IsNumericalSemigroup := ((isSymmetricNumerical_iff S).mp hsym).1
  have hadd := numericalFrobenius_add_one S
  have hnonneg := numericalFrobenius_nonneg hS hne
  have hsub : S.numericalConductor - 1 = S.numericalFrobenius.toNat := by omega
  have hlt : n < S.numericalConductor := by omega
  have hiff := (isSymmetricNumerical_iff_forall_mem_iff_notMem hS).mp hsym n hlt
  rwa [hsub] at hiff

end TwoGeneratorAndSymmetry

section StrazzantiResidueMin

/-- Strazzanti's residue minimum `ω_p(S) = min {s ∈ S | s ≡ F(S) [MOD p]}` for an additive
submonoid `S ≤ ℕ` and modulus `p : ℕ`. -/
noncomputable def residueMin (S : AddSubmonoid ℕ) (p : ℕ) : ℕ :=
  sInf {s : ℕ | s ∈ S ∧ s ≡ S.numericalFrobenius.toNat [MOD p]}

/-- Definitional unfolding of `residueMin`. -/
theorem residueMin_def (S : AddSubmonoid ℕ) (p : ℕ) :
    residueMin S p = sInf {s : ℕ | s ∈ S ∧ s ≡ S.numericalFrobenius.toNat [MOD p]} := rfl

/-- When `S` is a numerical semigroup and `0 < p`, the congruence class `{s ∈ S | s ≡ F(S) [MOD p]}`
is nonempty, so `residueMin S p` belongs to `S` and is congruent to `S.numericalFrobenius.toNat`
modulo `p`. -/
theorem residueMin_mem_and_modEq {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {p : ℕ} (hp : 0 < p) :
    residueMin S p ∈ S ∧ residueMin S p ≡ S.numericalFrobenius.toNat [MOD p] := by
  let F := S.numericalFrobenius.toNat
  let k := S.numericalConductor
  have hk_mem : F + k * p ∈ S := by
    apply mem_of_numericalConductor_le hS
    have h1 : 1 ≤ p := hp
    have h2 : k ≤ k * p := Nat.le_mul_of_pos_right k hp
    omega
  have hk_mod : F + k * p ≡ F [MOD p] := by
    rw [Nat.modEq_iff_dvd]
    exact ⟨-(k : ℤ), by push_cast; ring⟩
  exact Nat.sInf_mem (s := {s : ℕ | s ∈ S ∧ s ≡ F [MOD p]}) ⟨F + k * p, hk_mem, hk_mod⟩

/-- Any element `s ∈ S` congruent to `S.numericalFrobenius.toNat` modulo `p` bounds
`residueMin S p` from above. -/
theorem residueMin_le_of_mem_of_modEq {S : AddSubmonoid ℕ} {p s : ℕ}
    (hs : s ∈ S) (hmod : s ≡ S.numericalFrobenius.toNat [MOD p]) :
    residueMin S p ≤ s :=
  Nat.sInf_le (s := {s : ℕ | s ∈ S ∧ s ≡ S.numericalFrobenius.toNat [MOD p]}) ⟨hs, hmod⟩

/-- Characterization of `residueMin S p` by admissibility and minimality. -/
theorem residueMin_eq_of_mem_of_forall_le {S : AddSubmonoid ℕ} {p c : ℕ}
    (hcS : c ∈ S) (hcMod : c ≡ S.numericalFrobenius.toNat [MOD p])
    (hmin : ∀ s ∈ S, s ≡ S.numericalFrobenius.toNat [MOD p] → c ≤ s) :
    residueMin S p = c :=
  le_antisymm (residueMin_le_of_mem_of_modEq hcS hcMod)
    (le_csInf ⟨c, hcS, hcMod⟩ fun _ hs ↦ hmin _ hs.1 hs.2)

/-- For a proper symmetric numerical semigroup `S ≠ ⊤` and `0 < p` with `quotientBy S p ≠ ⊤`,
`residueMin S p + p ≤ S.numericalFrobenius.toNat`. -/
theorem residueMin_add_le_numericalFrobenius {S : AddSubmonoid ℕ}
    (hsym : S.IsSymmetricNumerical) (hne : S ≠ ⊤) {p : ℕ} (hp : 0 < p)
    (hq : quotientBy S p ≠ ⊤) :
    residueMin S p + p ≤ S.numericalFrobenius.toNat := by
  have hp_not : p ∉ S := fun hpS ↦ hq ((quotientBy_eq_top_iff S p).mpr hpS)
  have hS : S.IsNumericalSemigroup := ((isSymmetricNumerical_iff S).mp hsym).1
  have hp_le : p ≤ S.numericalFrobenius.toNat := by
    by_contra! hgt
    have hadd := numericalFrobenius_add_one S
    have hnonneg := numericalFrobenius_nonneg hS hne
    exact hp_not (mem_of_numericalFrobenius_lt hS (by omega))
  have hF_sub_mem : S.numericalFrobenius.toNat - p ∈ S := by
    have hiff := isSymmetricNumerical_mem_iff_sub_notMem hsym hne hp_le
    exact not_not.mp (hiff.not.mp hp_not)
  have hsub_lt : S.numericalFrobenius.toNat - p < S.numericalFrobenius.toNat :=
    Nat.sub_lt (by omega) hp
  have hF_sub_mod : S.numericalFrobenius.toNat - p ≡ S.numericalFrobenius.toNat [MOD p] := by
    rw [Nat.modEq_iff_dvd' hsub_lt.le]
    exact ⟨1, by omega⟩
  have hle := residueMin_le_of_mem_of_modEq hF_sub_mem hF_sub_mod
  omega

/-- For a proper symmetric numerical semigroup `S ≠ ⊤` and `0 < p` with `quotientBy S p ≠ ⊤`,
`residueMin S p ≤ S.numericalFrobenius.toNat`. -/
theorem residueMin_le_numericalFrobenius {S : AddSubmonoid ℕ}
    (hsym : S.IsSymmetricNumerical) (hne : S ≠ ⊤) {p : ℕ} (hp : 0 < p)
    (hq : quotientBy S p ≠ ⊤) :
    residueMin S p ≤ S.numericalFrobenius.toNat :=
  le_trans (Nat.le_add_right _ p) (residueMin_add_le_numericalFrobenius hsym hne hp hq)

/-- Exact divisibility `p ∣ S.numericalFrobenius.toNat - residueMin S p`. -/
theorem dvd_numericalFrobenius_sub_residueMin {S : AddSubmonoid ℕ}
    (hsym : S.IsSymmetricNumerical) (hne : S ≠ ⊤) {p : ℕ} (hp : 0 < p)
    (hq : quotientBy S p ≠ ⊤) :
    p ∣ S.numericalFrobenius.toNat - residueMin S p := by
  have hle := residueMin_le_numericalFrobenius hsym hne hp hq
  have hS : S.IsNumericalSemigroup := ((isSymmetricNumerical_iff S).mp hsym).1
  exact (Nat.modEq_iff_dvd' hle).mp (residueMin_mem_and_modEq hS hp).2

/-- **Strazzanti's formula (`[Str15, Corollary 4.4]`)**: for any proper symmetric numerical
semigroup `S ≠ ⊤` and positive integer `p` with `quotientBy S p ≠ ⊤`, the Frobenius number of
`quotientBy S p` equals `(S.numericalFrobenius.toNat - residueMin S p) / p`. -/
theorem numericalFrobenius_quotientBy_toNat_eq {S : AddSubmonoid ℕ}
    (hsym : S.IsSymmetricNumerical) (hne : S ≠ ⊤) {p : ℕ} (hp : 0 < p)
    (hq : quotientBy S p ≠ ⊤) :
    (quotientBy S p).numericalFrobenius.toNat =
      (S.numericalFrobenius.toNat - residueMin S p) / p := by
  have hS : S.IsNumericalSemigroup := ((isSymmetricNumerical_iff S).mp hsym).1
  have hSq : (quotientBy S p).IsNumericalSemigroup := isNumericalSemigroup_quotientBy hS hp
  let F := S.numericalFrobenius.toNat
  let ω := residueMin S p
  let m := (F - ω) / p
  have hω_le : ω ≤ F := residueMin_le_numericalFrobenius hsym hne hp hq
  have hdvd : p ∣ F - ω := dvd_numericalFrobenius_sub_residueMin hsym hne hp hq
  have hpm : p * m = F - ω := Nat.mul_div_cancel' hdvd
  have hω_mem : ω ∈ S := (residueMin_mem_and_modEq hS hp).1
  have hF_nat : (quotientBy S p).numericalFrobenius = (m : ℕ) := by
    rw [numericalFrobenius_eq_natCast_iff]
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [mem_quotientBy_iff, hpm]
      exact (isSymmetricNumerical_mem_iff_sub_notMem hsym hne hω_le).mp hω_mem
    · rw [mem_quotientBy_iff]
      by_cases hpk : F < p * k
      · have hadd := numericalFrobenius_add_one S
        have hnonneg := numericalFrobenius_nonneg hS hne
        exact mem_of_numericalFrobenius_lt hS (by omega)
      · have hpk_le : p * k ≤ F := not_lt.mp hpk
        have hgt_pm : p * m < p * k := Nat.mul_lt_mul_of_pos_left hk hp
        have hsub_lt : F - p * k < ω := by omega
        have hsub_le : F - p * k ≤ F := Nat.sub_le F (p * k)
        have hsub_mod : F - p * k ≡ F [MOD p] := by
          rw [Nat.modEq_iff_dvd' hsub_le]
          exact ⟨k, by omega⟩
        have hsub_not : F - p * k ∉ S := fun hmem ↦
          not_le_of_gt hsub_lt (residueMin_le_of_mem_of_modEq hmem hsub_mod)
        have hdbl : F - (F - p * k) = p * k := by omega
        have hiff := isSymmetricNumerical_mem_iff_sub_notMem hsym hne hsub_le
        rw [hdbl] at hiff
        exact not_not.mp (hiff.not.mp hsub_not)
  rw [hF_nat, Int.toNat_natCast]

end StrazzantiResidueMin

section ConsecutiveGenerators

/-- Euclidean division membership criterion for `⟨a, a + 1⟩` (`a ≥ 2`): `n ∈ closure {a, a + 1}`
if and only if `n % a ≤ n / a`. -/
theorem mem_closure_consecutive_iff {a : ℕ} (ha : 2 ≤ a) (n : ℕ) :
    n ∈ AddSubmonoid.closure ({a, a + 1} : Set ℕ) ↔ n % a ≤ n / a := by
  have ha0 : 0 < a := by omega
  rw [mem_closure_pair]
  simp only [smul_eq_mul]
  constructor
  · rintro ⟨x, y, rfl⟩
    let u := y / a
    let j := y % a
    have hy : y = u * a + j := (Nat.div_add_mod y a).symm.trans (by rw [mul_comm])
    have hj : j < a := Nat.mod_lt y ha0
    have hrew : x * a + y * (a + 1) = a * (x + y + u) + j := by
      calc x * a + y * (a + 1) = x * a + (u * a + j) * (a + 1) := by rw [← hy]
        _ = a * (x + (u * a + j) + u) + j := by ring
        _ = a * (x + y + u) + j := by rw [hy]
    rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hj,
      Nat.mul_add_div ha0, Nat.div_eq_of_lt hj, add_zero]
    exact (Nat.mod_le y a).trans ((Nat.le_add_left y x).trans (Nat.le_add_right (x + y) u))
  · intro hle
    refine ⟨n / a - n % a, n % a, ?_⟩
    have hdiv := Nat.div_add_mod n a
    have hsub : (n / a - n % a) * a + n % a * (a + 1) = a * (n / a) + n % a := by
      have : n % a ≤ n / a := hle
      zify [this]
      ring
    omega

/-- Quotient-remainder form of membership in `⟨a, a + 1⟩`: for `2 ≤ a` and `j < a`,
`q * a + j ∈ closure {a, a + 1} ↔ j ≤ q`. -/
theorem mem_closure_consecutive_mul_add_iff {a : ℕ} (ha : 2 ≤ a) {q j : ℕ} (hj : j < a) :
    q * a + j ∈ AddSubmonoid.closure ({a, a + 1} : Set ℕ) ↔ j ≤ q := by
  have ha0 : 0 < a := by omega
  rw [mem_closure_consecutive_iff ha, mul_comm q a, Nat.mul_add_mod, Nat.mod_eq_of_lt hj,
    Nat.mul_add_div ha0, Nat.div_eq_of_lt hj, add_zero]

/-- Explicit characterization of the gap set of `⟨a, a + 1⟩` for `a ≥ 2`:
`Gap(⟨a, a + 1⟩) = {q * a + j | q ≤ a - 2 ∧ q + 1 ≤ j ∧ j ≤ a - 1}`. -/
theorem numericalGaps_closure_consecutive {a : ℕ} (ha : 2 ≤ a) :
    (AddSubmonoid.closure ({a, a + 1} : Set ℕ)).numericalGaps =
      {n : ℕ | ∃ q j : ℕ, q ≤ a - 2 ∧ q + 1 ≤ j ∧ j ≤ a - 1 ∧ n = q * a + j} := by
  have ha0 : 0 < a := by omega
  ext n
  rw [mem_numericalGaps, mem_closure_consecutive_iff ha, not_le, Set.mem_ofPred_eq]
  constructor
  · intro hlt
    refine ⟨n / a, n % a, ?_, ?_, ?_, ?_⟩
    · have hj : n % a ≤ a - 1 := by
        have := Nat.mod_lt n ha0
        omega
      omega
    · omega
    · have := Nat.mod_lt n ha0
      omega
    · have hdiv := Nat.div_add_mod n a
      have hcomm : (n / a) * a = a * (n / a) := mul_comm _ _
      omega
  · rintro ⟨q, j, hq, hqj, hj, rfl⟩
    have hj_lt : j < a := by omega
    rw [mul_comm q a, Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt,
      Nat.mul_add_div ha0, Nat.div_eq_of_lt hj_lt, add_zero]
    omega

/-- Reflection map `(i, j) ↦ a ^ 2 - a - 1 - i * a - j` from the index triangle
`{(i, j) | j ≤ i ∧ i ≤ a - 2}` to `Gap(⟨a, a + 1⟩)`. -/
def consecutiveGapReflection (a : ℕ) (p : ℕ × ℕ) : ℕ :=
  a ^ 2 - a - 1 - p.1 * a - p.2

/-- Definitional unfolding of `consecutiveGapReflection`. -/
theorem consecutiveGapReflection_def (a : ℕ) (p : ℕ × ℕ) :
    consecutiveGapReflection a p = a ^ 2 - a - 1 - p.1 * a - p.2 := rfl

/-- Bijectivity of `consecutiveGapReflection a` from
`{p : ℕ × ℕ | p.2 ≤ p.1 ∧ p.1 ≤ a - 2}` onto `(closure {a, a + 1}).numericalGaps` for `a ≥ 2`. -/
theorem bijective_consecutiveGapReflection_closure {a : ℕ} (ha : 2 ≤ a) :
    Set.BijOn (consecutiveGapReflection a)
      {p : ℕ × ℕ | p.2 ≤ p.1 ∧ p.1 ≤ a - 2}
      (AddSubmonoid.closure ({a, a + 1} : Set ℕ)).numericalGaps := by
  rw [numericalGaps_closure_consecutive ha]
  have ha0 : 0 < a := by omega
  have hFa : a ^ 2 - a - 1 = (a - 2) * a + (a - 1) := by
    have hsq : (a - 2) * a + 2 * a = a ^ 2 := by
      calc (a - 2) * a + 2 * a = (a - 2 + 2) * a := (add_mul (a - 2) 2 a).symm
        _ = a * a := by congr 1; omega
        _ = a ^ 2 := (sq a).symm
    omega
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, j⟩ ⟨hji, hi⟩
    dsimp only at hji hi
    refine ⟨a - 2 - i, a - 1 - j, by omega, by omega, by omega, ?_⟩
    rw [consecutiveGapReflection_def, hFa]
    dsimp only
    have hmul : (a - 2 - i) * a + i * a = (a - 2) * a := by
      rw [← add_mul, Nat.sub_add_cancel hi]
    omega
  · rintro ⟨i₁, j₁⟩ ⟨hji₁, hi₁⟩ ⟨i₂, j₂⟩ ⟨hji₂, hi₂⟩ heq
    dsimp only at hji₁ hi₁ hji₂ hi₂
    rw [consecutiveGapReflection_def, consecutiveGapReflection_def, hFa] at heq
    dsimp only at heq
    have hmul1 : (a - 2 - i₁) * a + i₁ * a = (a - 2) * a := by
      rw [← add_mul, Nat.sub_add_cancel hi₁]
    have hmul2 : (a - 2 - i₂) * a + i₂ * a = (a - 2) * a := by
      rw [← add_mul, Nat.sub_add_cancel hi₂]
    have h1 : (a - 2) * a + (a - 1) - i₁ * a - j₁ = a * (a - 2 - i₁) + (a - 1 - j₁) := by
      rw [mul_comm a (a - 2 - i₁)]
      omega
    have h2 : (a - 2) * a + (a - 1) - i₂ * a - j₂ = a * (a - 2 - i₂) + (a - 1 - j₂) := by
      rw [mul_comm a (a - 2 - i₂)]
      omega
    rw [h1, h2] at heq
    have hj1_lt : a - 1 - j₁ < a := by omega
    have hj2_lt : a - 1 - j₂ < a := by omega
    have hmod := congrArg (· % a) heq
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj1_lt,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hj2_lt] at hmod
    have hdiv := congrArg (· / a) heq
    rw [Nat.mul_add_div ha0, Nat.div_eq_of_lt hj1_lt, add_zero,
      Nat.mul_add_div ha0, Nat.div_eq_of_lt hj2_lt, add_zero] at hdiv
    ext <;> dsimp <;> omega
  · rintro n ⟨q, r, hq, hqr, hr, rfl⟩
    refine ⟨(a - 2 - q, a - 1 - r), ⟨by omega, by omega⟩, ?_⟩
    rw [consecutiveGapReflection_def, hFa]
    dsimp only
    have hmul : (a - 2 - (a - 2 - q)) * a + (a - 2 - q) * a = (a - 2) * a := by
      rw [← add_mul, Nat.sub_add_cancel (by omega : a - 2 - q ≤ a - 2)]
    have hq_eq : a - 2 - (a - 2 - q) = q := by omega
    rw [hq_eq] at hmul
    omega

end ConsecutiveGenerators

section Witnesses

private theorem mem_closure_four_five_six_seven_iff (n : ℕ) :
    n ∈ AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ) ↔ n = 0 ∨ 4 ≤ n := by
  constructor
  · intro hn
    induction hn using closure_induction with
    | mem x hx => rcases hx with rfl | rfl | rfl | rfl <;> omega
    | zero => exact Or.inl rfl
    | add x y _ _ ihx ihy => omega
  · rintro (rfl | hn)
    · exact zero_mem _
    · induction n using Nat.strong_induction_on with
      | ind k ih =>
        rcases le_or_gt k 7 with hk7 | hk7
        · interval_cases k <;> exact subset_closure (by simp)
        · have hmem := add_mem (ih (k - 4) (by omega) (by omega))
            (subset_closure (by simp : 4 ∈ ({4, 5, 6, 7} : Set ℕ)))
          simpa [Nat.sub_add_cancel (by omega : 4 ≤ k)] using hmem

/-- Positive intended-domain witness: `quotientBy (closure {11, 28}) 5` has Frobenius number
`46`. -/
example :
    (quotientBy (AddSubmonoid.closure ({11, 28} : Set ℕ)) 5).numericalFrobenius.toNat = 46 := by
  have h11 : 1 < 11 := by decide
  have h28 : 1 < 28 := by decide
  have hcop : Nat.Coprime 11 28 := by decide
  have hsym := isSymmetricNumerical_closure_pair (by omega) (by omega) hcop
  have hne : AddSubmonoid.closure ({11, 28} : Set ℕ) ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : ℕ) ∈ AddSubmonoid.closure ({11, 28} : Set ℕ) := htop ▸ trivial
    rw [mem_closure_pair] at h1
    rcases h1 with ⟨u, v, huv⟩
    simp only [smul_eq_mul] at huv
    omega
  have hq : quotientBy (AddSubmonoid.closure ({11, 28} : Set ℕ)) 5 ≠ ⊤ := by
    apply quotientBy_ne_top_of_notMem
    rw [mem_closure_pair]
    rintro ⟨u, v, huv⟩
    simp only [smul_eq_mul] at huv
    omega
  have hF : (AddSubmonoid.closure ({11, 28} : Set ℕ)).numericalFrobenius.toNat = 269 := by
    rw [numericalFrobenius_toNat_closure_pair h11 h28 hcop]
  have hω : residueMin (AddSubmonoid.closure ({11, 28} : Set ℕ)) 5 = 39 := by
    apply residueMin_eq_of_mem_of_forall_le
    · rw [mem_closure_pair]; exact ⟨1, 1, by norm_num⟩
    · rw [hF]; decide
    · intro s hs hmod
      rw [hF] at hmod
      rw [mem_closure_pair] at hs
      rcases hs with ⟨u, v, rfl⟩
      simp only [smul_eq_mul] at hmod ⊢
      rcases v with _ | _ | v
      · have hmod' : u * 11 % 5 = 269 % 5 := hmod
        omega
      · have hmod' : (u * 11 + 1 * 28) % 5 = 269 % 5 := hmod
        omega
      · omega
  rw [numericalFrobenius_quotientBy_toNat_eq hsym hne (by decide) hq, hF, hω]

/-- Negative witness: `S = closure {4, 5, 6, 7}` is not symmetric (`F(S) = 3`, `g(S) = 3`,
`c(S) = 4 ≠ 6`), and Strazzanti's formula fails for `quotientBy S 2 = {0, 2, 3, ...}`
(`ω_2(S) = 5 > F(S)` and `F(S / 2) = 1 ≠ (3 - 5) / 2 = 0`). -/
example :
    (AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ)).IsNumericalSemigroup ∧
      ¬ (AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ)).IsSymmetricNumerical ∧
      (AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ)).numericalFrobenius.toNat <
        residueMin (AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ)) 2 ∧
      (quotientBy (AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ)) 2).numericalFrobenius.toNat = 1 ∧
      ((AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ)).numericalFrobenius.toNat -
        residueMin (AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ)) 2) / 2 = 0 := by
  let S : AddSubmonoid ℕ := AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ)
  have hS : S.IsNumericalSemigroup := by
    rw [isNumericalSemigroup_def]
    refine (Set.finite_lt_nat 4).subset fun n hn ↦ ?_
    dsimp only [S] at hn
    rw [Set.mem_compl_iff, SetLike.mem_coe, mem_closure_four_five_six_seven_iff] at hn
    rw [Set.mem_ofPred_eq]
    omega
  have hF : S.numericalFrobenius.toNat = 3 := by
    have hF_int : S.numericalFrobenius = (3 : ℕ) := by
      rw [numericalFrobenius_eq_natCast_iff]
      dsimp only [S]
      refine ⟨?_, fun k hk ↦ ?_⟩
      · rw [mem_closure_four_five_six_seven_iff]
        omega
      · rw [mem_closure_four_five_six_seven_iff]
        omega
    rw [hF_int, Int.toNat_natCast]
  have hnot_sym : ¬ S.IsSymmetricNumerical := by
    intro hsym
    have hne : S ≠ ⊤ := fun htop ↦ by
      have h1 : (1 : ℕ) ∈ S := htop ▸ trivial
      dsimp only [S] at h1
      rw [mem_closure_four_five_six_seven_iff] at h1
      omega
    have hiff := isSymmetricNumerical_mem_iff_sub_notMem hsym hne (n := 1) (by omega)
    rw [hF] at hiff
    have h1 : (1 : ℕ) ∉ S := by
      dsimp only [S]
      rw [mem_closure_four_five_six_seven_iff]
      omega
    have h2 : (2 : ℕ) ∉ S := by
      dsimp only [S]
      rw [mem_closure_four_five_six_seven_iff]
      omega
    exact h2 (not_not.mp (hiff.not.mp h1))
  have hFq : (quotientBy S 2).numericalFrobenius.toNat = 1 := by
    have hFq_int : (quotientBy S 2).numericalFrobenius = (1 : ℕ) := by
      rw [numericalFrobenius_eq_natCast_iff]
      dsimp only [S]
      simp only [mem_quotientBy_iff, mem_closure_four_five_six_seven_iff]
      refine ⟨by omega, fun k hk ↦ Or.inr (by omega)⟩
    rw [hFq_int, Int.toNat_natCast]
  have hω : residueMin S 2 = 5 := by
    apply residueMin_eq_of_mem_of_forall_le
    · dsimp only [S]; rw [mem_closure_four_five_six_seven_iff]; omega
    · rw [hF]; decide
    · intro s hs hmod
      rw [hF] at hmod
      dsimp only [S] at hs
      rw [mem_closure_four_five_six_seven_iff] at hs
      have hmod' : s % 2 = 3 % 2 := hmod
      rcases hs with rfl | hs4 <;> omega
  refine ⟨hS, hnot_sym, ?_, hFq, ?_⟩
  · rw [hF, hω]; omega
  · rw [hF, hω]

end Witnesses

end Papers.arxiv_2607_23076
