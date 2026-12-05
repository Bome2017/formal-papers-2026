module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Chadaphorn Kodsueb, "Diagonal Condition in Multiplication
Table of Z[i] / (α)", arXiv:2606.02975 (2026-06-02),
https://arxiv.org/abs/2606.02975. Original paper copyright (c) 2026 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See
Papers/arxiv_2606_02975/README.md. -/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.ZMod
import Mathlib.Tactic.TFAE

/-!
# Diagonal Condition on Multiplication Tables and Cubes

General algebraic theory of the diagonal multiplication table condition `HasDiagonalMulTable`
and the cube diagonal condition `HasCubeDiagonalMulTable`, together with the Section 1
integer-residue and polynomial-ring characterizations from `arXiv:2606.02975` (2026-06-02).

## Main declarations

- **General diagonal condition**:
  - `HasDiagonalMulTable`, `hasDiagonalMulTable_iff`,
    `instHasDiagonalMulTableOfSubsingleton`, `instHasDiagonalMulTableProd`,
    `hasDiagonalMulTable_prod_iff`, `instHasDiagonalMulTablePi`,
    `hasDiagonalMulTable_pi_iff`.
  - `mulEquiv_hasDiagonalMulTable_iff`, `ringEquiv_hasDiagonalMulTable_iff`.
  - `HasDiagonalMulTable.sq_eq_one_of_isUnit`,
    `HasDiagonalMulTable.units_sq_eq_one`,
    `hasDiagonalMulTable_iff_isUnit_sq_eq_one`,
    `hasDiagonalMulTable_iff_units_sq_eq_one`.
  - `not_hasDiagonalMulTable_of_three_le_orderOf_unit`,
    `not_hasDiagonalMulTable_of_isCyclic_units`,
    `dvd_sq_sub_one_of_hasDiagonalMulTable_quotient`,
    `not_hasDiagonalMulTable_quotient_pow_of_not_quotient_prime`.
- **Cube diagonal condition**:
  - `HasCubeDiagonalMulTable`, `hasCubeDiagonalMulTable_iff`.
- **Section 1 benchmarks and theorems (`ZMod`, `MvPolynomial`)**:
  - `hasDiagonalMulTable_zmod_two`, `hasDiagonalMulTable_zmod_three`,
    `hasDiagonalMulTable_zmod_four`, `hasDiagonalMulTable_zmod_eight`,
    `not_hasDiagonalMulTable_zmod_five`.
  - `tfae_hasDiagonalMulTable_zmod`, `hasDiagonalMulTable_zmod_iff_dvd_twentyFour`.
  - `hasDiagonalMulTable_mvPolynomial_zmod_iff_dvd_twelve`,
    `hasDiagonalMulTable_mvPolynomial_fin_zmod_iff_dvd_twelve`.
  - `hasCubeDiagonalMulTable_zmod_iff_dvd_four_or_dvd_six`.

## Source correspondence

All references are to `arXiv:2606.02975` (2026-06-02):
- Abstract and Section 1 (lines 69, 82): `HasDiagonalMulTable`,
  `hasDiagonalMulTable_zmod_two`, `hasDiagonalMulTable_zmod_three`,
  `hasDiagonalMulTable_zmod_four`, `hasDiagonalMulTable_zmod_eight`,
  `not_hasDiagonalMulTable_zmod_five`.
- Section 1, Theorem 1.1 (lines 84–90): `tfae_hasDiagonalMulTable_zmod`.
- Section 1, Chebolu's divisors-of-24 theorem (line 92):
  `hasDiagonalMulTable_zmod_iff_dvd_twentyFour`.
- Section 1, Chebolu–Mayers divisors-of-12 theorem (line 94):
  `hasDiagonalMulTable_mvPolynomial_zmod_iff_dvd_twelve`,
  `hasDiagonalMulTable_mvPolynomial_fin_zmod_iff_dvd_twelve`.
- Section 1, Genzlinger–Lockridge multiplication cube theorem (lines 98–99):
  `HasCubeDiagonalMulTable`, `hasCubeDiagonalMulTable_zmod_iff_dvd_four_or_dvd_six`.
- Section 3, Remark 3.3 (repaired, lines 279–280):
  `not_hasDiagonalMulTable_of_three_le_orderOf_unit`,
  `not_hasDiagonalMulTable_of_isCyclic_units`. Note that $\mathbb{Z}[i]/((1 + i)^2)$ has
  cardinality $4 \ge 3$ while satisfying the diagonal condition; the obstruction applies to the
  multiplicative order of a unit (or the cardinality of a cyclic unit group) being at least $3$.
-/

@[expose] public section

namespace Papers.arxiv_2606_02975

/-! ### 1. General Diagonal and Cube Diagonal Conditions -/

/-- A unital magma `(M, *, 1)` satisfies the **diagonal multiplication table condition** if `1`
occurs only on the main diagonal of its multiplication table, i.e. `a * b = 1` forces `a = b`. -/
class HasDiagonalMulTable (M : Type*) [MulOneClass M] : Prop where
  /-- Any left-right inverse pair `a * b = 1` satisfies `a = b`. -/
  eq_of_mul_eq_one : ∀ {a b : M}, a * b = 1 → a = b

/-- Characterization of `Monoid.HasDiagonalMulTable M` in terms of `a * b = 1 → a = b`. -/
@[grind =]
theorem hasDiagonalMulTable_iff {M : Type*} [MulOneClass M] :
    HasDiagonalMulTable M ↔ ∀ a b : M, a * b = 1 → a = b :=
  ⟨fun h _ _ hab ↦ h.eq_of_mul_eq_one hab, fun h ↦ ⟨fun hab ↦ h _ _ hab⟩⟩

/-- Every subsingleton unital magma satisfies the diagonal multiplication table condition. -/
instance instHasDiagonalMulTableOfSubsingleton {M : Type*} [MulOneClass M] [Subsingleton M] :
    HasDiagonalMulTable M where
  eq_of_mul_eq_one _ := Subsingleton.elim _ _

/-- Binary products of unital magmas with the diagonal condition satisfy the diagonal condition. -/
instance instHasDiagonalMulTableProd {M N : Type*} [MulOneClass M] [MulOneClass N]
    [HasDiagonalMulTable M] [HasDiagonalMulTable N] : HasDiagonalMulTable (M × N) where
  eq_of_mul_eq_one h :=
    Prod.ext
      (HasDiagonalMulTable.eq_of_mul_eq_one (congrArg Prod.fst h))
      (HasDiagonalMulTable.eq_of_mul_eq_one (congrArg Prod.snd h))

/-- A binary product `M × N` satisfies the diagonal condition iff both factors do. -/
@[simp, grind =]
theorem hasDiagonalMulTable_prod_iff {M N : Type*} [MulOneClass M] [MulOneClass N] :
    HasDiagonalMulTable (M × N) ↔ HasDiagonalMulTable M ∧ HasDiagonalMulTable N := by
  refine ⟨fun h ↦ ⟨⟨fun {a b} hab ↦ ?_⟩, ⟨fun {a b} hab ↦ ?_⟩⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
  · have h1 : (a, (1 : N)) * (b, (1 : N)) = 1 := Prod.ext hab (mul_one (1 : N))
    exact congrArg Prod.fst (h.eq_of_mul_eq_one h1)
  · have h1 : ((1 : M), a) * ((1 : M), b) = 1 := Prod.ext (mul_one (1 : M)) hab
    exact congrArg Prod.snd (h.eq_of_mul_eq_one h1)

/-- Arbitrary dependent products of unital magmas with the diagonal condition satisfy it. -/
instance instHasDiagonalMulTablePi {ι : Type*} {M : ι → Type*}
    [∀ i, MulOneClass (M i)] [∀ i, HasDiagonalMulTable (M i)] :
    HasDiagonalMulTable (∀ i, M i) where
  eq_of_mul_eq_one h := funext fun i ↦ HasDiagonalMulTable.eq_of_mul_eq_one (congrFun h i)

/-- A dependent product `∀ i, M i` satisfies the diagonal condition iff each factor does. -/
@[simp]
theorem hasDiagonalMulTable_pi_iff {ι : Type*} {M : ι → Type*} [∀ i, MulOneClass (M i)] :
    HasDiagonalMulTable (∀ i, M i) ↔ ∀ i, HasDiagonalMulTable (M i) := by
  classical
  refine ⟨fun h i ↦ ⟨fun {a b} hab ↦ ?_⟩, fun _ ↦ inferInstance⟩
  let f : ∀ j, M j := Function.update (fun _ ↦ 1) i a
  let g : ∀ j, M j := Function.update (fun _ ↦ 1) i b
  have hfg : f * g = 1 := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [f, g, hab]
    · simp [f, g, hj]
  simpa [f, g] using congrFun (h.eq_of_mul_eq_one hfg) i

private lemma hasDiagonalMulTable_of_mulEquiv {M N : Type*} [MulOneClass M] [MulOneClass N]
    (e : M ≃* N) [hM : HasDiagonalMulTable M] : HasDiagonalMulTable N where
  eq_of_mul_eq_one {a b} hab := by
    apply e.symm.injective
    apply hM.eq_of_mul_eq_one
    rw [← map_mul, hab, map_one]

/-- Multiplicative isomorphisms preserve and reflect `HasDiagonalMulTable`. -/
theorem mulEquiv_hasDiagonalMulTable_iff {M N : Type*} [MulOneClass M] [MulOneClass N]
    (e : M ≃* N) : HasDiagonalMulTable M ↔ HasDiagonalMulTable N :=
  ⟨fun _ ↦ hasDiagonalMulTable_of_mulEquiv e, fun _ ↦ hasDiagonalMulTable_of_mulEquiv e.symm⟩

/-- Semiring isomorphisms preserve and reflect `HasDiagonalMulTable`. -/
theorem ringEquiv_hasDiagonalMulTable_iff {R S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) : HasDiagonalMulTable R ↔ HasDiagonalMulTable S :=
  mulEquiv_hasDiagonalMulTable_iff e.toMulEquiv

/-- In a monoid with the diagonal multiplication table condition, every unit squares to `1`. -/
theorem HasDiagonalMulTable.sq_eq_one_of_isUnit {M : Type*} [Monoid M]
    [HasDiagonalMulTable M] {a : M} (ha : IsUnit a) : a ^ 2 = 1 := by
  obtain ⟨u, rfl⟩ := ha
  have h : (u : M) = (u⁻¹ : Mˣ) := HasDiagonalMulTable.eq_of_mul_eq_one u.mul_inv
  rw [sq]
  conv_lhs => rhs; rw [h]
  exact u.mul_inv

/-- In a monoid with the diagonal multiplication table condition, every `u : Mˣ` satisfies
`u ^ 2 = 1`. -/
theorem HasDiagonalMulTable.units_sq_eq_one {M : Type*} [Monoid M]
    [HasDiagonalMulTable M] (u : Mˣ) : u ^ 2 = 1 :=
  Units.ext (by push_cast; exact HasDiagonalMulTable.sq_eq_one_of_isUnit u.isUnit)

/-- A commutative monoid satisfies `Monoid.HasDiagonalMulTable` iff every unit squares to `1`. -/
theorem hasDiagonalMulTable_iff_isUnit_sq_eq_one {M : Type*} [CommMonoid M] :
    HasDiagonalMulTable M ↔ ∀ a : M, IsUnit a → a ^ 2 = 1 := by
  refine ⟨fun _ _ ha ↦ HasDiagonalMulTable.sq_eq_one_of_isUnit ha, fun h ↦ ⟨fun {a b} hab ↦ ?_⟩⟩
  have hua : IsUnit a := ⟨⟨a, b, hab, mul_comm a b ▸ hab⟩, rfl⟩
  have ha2 : a * a = 1 := by simpa [sq] using h a hua
  calc
    a = a * (a * b) := by rw [hab, mul_one]
    _ = (a * a) * b := by rw [mul_assoc]
    _ = b := by rw [ha2, one_mul]

/-- A commutative monoid satisfies `Monoid.HasDiagonalMulTable` iff `u ^ 2 = 1` for all
`u : Mˣ`. -/
theorem hasDiagonalMulTable_iff_units_sq_eq_one {M : Type*} [CommMonoid M] :
    HasDiagonalMulTable M ↔ ∀ u : Mˣ, u ^ 2 = 1 :=
  hasDiagonalMulTable_iff_isUnit_sq_eq_one.trans
    ⟨fun h u ↦ Units.ext (by simpa using h u u.isUnit),
      fun h a ⟨u, hu⟩ ↦ by subst hu; exact congrArg Units.val (h u)⟩

/-- Any monoid possessing a unit of multiplicative order at least `3` (including `0` for infinite
order is excluded by `3 ≤ orderOf u`) fails `Monoid.HasDiagonalMulTable`. -/
theorem not_hasDiagonalMulTable_of_three_le_orderOf_unit {M : Type*} [Monoid M] {u : Mˣ}
    (hu : 3 ≤ orderOf u) : ¬ HasDiagonalMulTable M := by
  intro hM
  have hdvd : orderOf u ∣ 2 := orderOf_dvd_of_pow_eq_one (HasDiagonalMulTable.units_sq_eq_one u)
  have hle : orderOf u ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- Any monoid whose unit group is cyclic of cardinality at least `3` fails
`Monoid.HasDiagonalMulTable`. -/
theorem not_hasDiagonalMulTable_of_isCyclic_units {M : Type*} [Monoid M] [IsCyclic Mˣ]
    (hcard : 3 ≤ Nat.card Mˣ) : ¬ HasDiagonalMulTable M := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Mˣ)
  exact not_hasDiagonalMulTable_of_three_le_orderOf_unit (hu := hcard.trans_eq hu.symm)

/-- If `R ⧸ Ideal.span {m}` satisfies the diagonal condition and `a` is coprime to `m` in `R`,
then `m ∣ a ^ 2 - 1`. -/
theorem dvd_sq_sub_one_of_hasDiagonalMulTable_quotient {R : Type*} [CommRing R] {m a : R}
    [HasDiagonalMulTable (R ⧸ Ideal.span {m})] (hc : IsCoprime a m) : m ∣ a ^ 2 - 1 := by
  obtain ⟨u, v, huv⟩ := hc
  let q : R →+* R ⧸ Ideal.span {m} := Ideal.Quotient.mk (Ideal.span {m})
  have hqm : q m = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hqu : q a * q u = 1 := by
    rw [← map_mul, mul_comm, show u * a = 1 - v * m from eq_sub_of_add_eq huv,
      map_sub, map_one, map_mul, hqm, mul_zero, sub_zero]
  have hua : IsUnit (q a) := ⟨⟨q a, q u, hqu, mul_comm (q a) (q u) ▸ hqu⟩, rfl⟩
  have hsq : q (a ^ 2 - 1) = 0 := by
    rw [map_sub, map_pow, map_one, HasDiagonalMulTable.sq_eq_one_of_isUnit hua, sub_self]
  exact (Ideal.Quotient.eq_zero_iff_dvd m (a ^ 2 - 1)).mp hsq

/-- Over a principal ideal domain `R`, if `π` is prime and `R ⧸ Ideal.span {π}` fails the diagonal
condition, then `R ⧸ Ideal.span {π ^ n}` also fails it for every `n ≥ 1`. -/
theorem not_hasDiagonalMulTable_quotient_pow_of_not_quotient_prime
    {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {π : R} (hπ : Prime π) {n : ℕ} (hn : 1 ≤ n)
    (hnot : ¬ HasDiagonalMulTable (R ⧸ Ideal.span {π})) :
    ¬ HasDiagonalMulTable (R ⧸ Ideal.span {π ^ n}) := by
  intro hpow
  apply hnot
  rw [hasDiagonalMulTable_iff_isUnit_sq_eq_one]
  intro u hu
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
  have hne_top : Ideal.span {π} ≠ ⊤ := Ideal.span_singleton_eq_top.not.mpr hπ.not_isUnit
  have hnt : Nontrivial (R ⧸ Ideal.span {π}) := Ideal.Quotient.nontrivial_iff.mpr hne_top
  have hndvd : ¬ π ∣ x := by
    intro hdvd
    have hz : Ideal.Quotient.mk (Ideal.span {π}) x = 0 :=
      (Ideal.Quotient.eq_zero_iff_dvd π x).mpr hdvd
    rw [hz] at hu
    exact not_isUnit_zero hu
  have hcop : IsCoprime x (π ^ n) :=
    (hπ.coprime_iff_not_dvd.mpr hndvd).symm.pow_right
  have hdvd_pow : π ^ n ∣ x ^ 2 - 1 :=
    dvd_sq_sub_one_of_hasDiagonalMulTable_quotient (R := R) (m := π ^ n) (a := x) hcop
  have hdvd_pi : π ∣ x ^ 2 - 1 := (dvd_pow_self π (by omega : n ≠ 0)).trans hdvd_pow
  have hzero : Ideal.Quotient.mk (Ideal.span {π}) (x ^ 2 - 1) = 0 :=
    (Ideal.Quotient.eq_zero_iff_dvd π (x ^ 2 - 1)).mpr hdvd_pi
  rw [map_sub, map_pow, map_one, sub_eq_zero] at hzero
  exact hzero

/-- A unital magma `(M, *, 1)` satisfies the **cube diagonal multiplication table condition** if
every triple product `a * b * c = 1` lies either on the main diagonal `a = b = c` or on one of the
three coordinate planes `a = 1`, `b = 1`, or `c = 1`. -/
class HasCubeDiagonalMulTable (M : Type*) [MulOneClass M] : Prop where
  /-- Any triple `a * b * c = 1` satisfies `a = b ∧ b = c` or `a = 1 ∨ b = 1 ∨ c = 1`. -/
  eq_or_eq_one_of_mul_mul_eq_one :
    ∀ {a b c : M}, a * b * c = 1 → (a = b ∧ b = c) ∨ a = 1 ∨ b = 1 ∨ c = 1

/-- Characterization of `HasCubeDiagonalMulTable M`. -/
@[grind =]
theorem hasCubeDiagonalMulTable_iff {M : Type*} [MulOneClass M] :
    HasCubeDiagonalMulTable M ↔
      ∀ a b c : M, a * b * c = 1 → (a = b ∧ b = c) ∨ a = 1 ∨ b = 1 ∨ c = 1 :=
  ⟨fun h _ _ _ habc ↦ h.eq_or_eq_one_of_mul_mul_eq_one habc, fun h ↦ ⟨fun habc ↦ h _ _ _ habc⟩⟩

/-! ### 2. Concrete Benchmarks, Theorem 1.1, and Divisors-of-24 in `ZMod` -/

/-- `ZMod 2` satisfies the diagonal multiplication table condition. -/
theorem hasDiagonalMulTable_zmod_two : HasDiagonalMulTable (ZMod 2) := by
  rw [hasDiagonalMulTable_iff]
  decide

/-- `ZMod 3` satisfies the diagonal multiplication table condition. -/
theorem hasDiagonalMulTable_zmod_three : HasDiagonalMulTable (ZMod 3) := by
  rw [hasDiagonalMulTable_iff]
  decide

/-- `ZMod 4` satisfies the diagonal multiplication table condition. -/
theorem hasDiagonalMulTable_zmod_four : HasDiagonalMulTable (ZMod 4) := by
  rw [hasDiagonalMulTable_iff]
  decide

/-- `ZMod 8` satisfies the diagonal multiplication table condition. -/
theorem hasDiagonalMulTable_zmod_eight : HasDiagonalMulTable (ZMod 8) := by
  rw [hasDiagonalMulTable_iff]
  decide

/-- `ZMod 5` fails the diagonal multiplication table condition (`2 * 3 = 1` with `2 ≠ 3`). -/
theorem not_hasDiagonalMulTable_zmod_five : ¬ HasDiagonalMulTable (ZMod 5) := by
  rw [hasDiagonalMulTable_iff]
  decide

private lemma hasDiagonalMulTable_zmod_twentyFour : HasDiagonalMulTable (ZMod 24) := by
  have he : ZMod 24 ≃+* ZMod 8 × ZMod 3 :=
    ZMod.chineseRemainder (by decide : Nat.Coprime 8 3)
  rw [ringEquiv_hasDiagonalMulTable_iff he, hasDiagonalMulTable_prod_iff]
  exact ⟨hasDiagonalMulTable_zmod_eight, hasDiagonalMulTable_zmod_three⟩

private lemma hasDiagonalMulTable_zmod_of_dvd_twentyFour {n : ℕ} (hdvd : n ∣ 24) :
    HasDiagonalMulTable (ZMod n) := by
  have h24 : HasDiagonalMulTable (ZMod 24) := hasDiagonalMulTable_zmod_twentyFour
  rw [hasDiagonalMulTable_iff_units_sq_eq_one]
  intro u
  obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective hdvd u
  rw [← hv, ← map_pow, HasDiagonalMulTable.units_sq_eq_one v, map_one]

private lemma dvd_twentyFour_of_prime_not_dvd_sq_sub_one {n : ℕ} (hn : 0 < n)
    (h : ∀ p : ℕ, p.Prime → ¬ (p ∣ n) → (n : ℤ) ∣ (p : ℤ) ^ 2 - 1) : n ∣ 24 := by
  by_cases h2 : 2 ∣ n
  · by_cases h3 : 3 ∣ n
    · by_cases h5 : 5 ∣ n
      · exfalso
        let m : ℕ := ordCompl[2] n
        let K : ℕ := ordCompl[5] m
        have hm_pos : 0 < m := Nat.ordCompl_pos 2 hn.ne'
        have hK_pos : 0 < K := Nat.ordCompl_pos 5 hm_pos.ne'
        have hK_dvd_m : K ∣ m := Nat.ordCompl_dvd m 5
        have h2m : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
        have h2K : ¬ 2 ∣ K := fun hd ↦ h2m (hd.trans hK_dvd_m)
        have h5K : ¬ 5 ∣ K := Nat.not_dvd_ordCompl Nat.prime_five hm_pos.ne'
        have hcop10K : Nat.Coprime 10 K := by
          rw [show (10 : ℕ) = 2 * 5 from rfl]
          exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2K).mul_left
            (Nat.prime_five.coprime_iff_not_dvd.mpr h5K)
        let x := Nat.chineseRemainder hcop10K 3 1
        have hx10 : x.1 ≡ 3 [MOD 10] := x.2.1
        have hxK : x.1 ≡ 1 [MOD K] := x.2.2
        have hx_ne : x.1 ≠ 0 := by
          intro hx0
          have hmod : 0 ≡ 3 [MOD 10] := hx0 ▸ hx10
          exact (by decide : ¬ 0 ≡ 3 [MOD 10]) hmod
        have hcop_xn : Nat.Coprime x.1 n := by
          apply Nat.coprime_of_dvd
          intro p hp hpx hpn
          by_cases hp2 : p = 2
          · subst hp2
            have hx2 : x.1 ≡ 3 [MOD 2] := hx10.of_dvd (by decide : 2 ∣ 10)
            have hx_mod2 : x.1 % 2 = 0 := Nat.mod_eq_zero_of_dvd hpx
            simp [Nat.ModEq, hx_mod2] at hx2
          by_cases hp5 : p = 5
          · subst hp5
            have hx5 : x.1 ≡ 3 [MOD 5] := hx10.of_dvd (by decide : 5 ∣ 10)
            have hx_mod5 : x.1 % 5 = 0 := Nat.mod_eq_zero_of_dvd hpx
            simp [Nat.ModEq, hx_mod5] at hx5
          have hpm : p ∣ m := by
            have hmul : ordProj[2] n * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
            rw [← hmul] at hpn
            rcases hp.dvd_mul.mp hpn with hproj | hm'
            · exact absurd (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two |>.mp
                (hp.dvd_of_dvd_pow hproj)) hp2
            · exact hm'
          have hpK : p ∣ K := by
            have hmul : ordProj[5] m * K = m := Nat.ordProj_mul_ordCompl_eq_self m 5
            rw [← hmul] at hpm
            rcases hp.dvd_mul.mp hpm with hproj | hK'
            · exact absurd (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five |>.mp
                (hp.dvd_of_dvd_pow hproj)) hp5
            · exact hK'
          have hx1 : x.1 ≡ 1 [MOD p] := hxK.of_dvd hpK
          have hx_modp : x.1 % p = 0 := Nat.mod_eq_zero_of_dvd hpx
          have h1p : 1 % p = 0 := by simpa [Nat.ModEq, hx_modp] using hx1.symm
          have hp1 : p ∣ 1 := Nat.dvd_of_mod_eq_zero h1p
          exact hp.not_dvd_one hp1
        have hprime_sq : ∀ p ∈ x.1.primeFactors, (p : ZMod 5) ^ 2 = 1 := by
          intro p hmem
          have hp : p.Prime := Nat.prime_of_mem_primeFactors hmem
          have hpx : p ∣ x.1 := Nat.dvd_of_mem_primeFactors hmem
          have hp_ndvd : ¬ p ∣ n := fun hpn ↦ hp.not_dvd_one (hcop_xn ▸ Nat.dvd_gcd hpx hpn)
          have hdvd_int : (n : ℤ) ∣ (p : ℤ) ^ 2 - 1 := h p hp hp_ndvd
          have h5_int : (5 : ℤ) ∣ (p : ℤ) ^ 2 - 1 :=
            dvd_trans (Int.natCast_dvd_natCast.mpr h5) hdvd_int
          have hzero : (((p : ℤ) ^ 2 - 1 : ℤ) : ZMod 5) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h5_int
          push_cast at hzero
          exact sub_eq_zero.mp hzero
        have hx_sq : (x.1 : ZMod 5) ^ 2 = 1 := by
          have hfact : x.1 = ∏ p ∈ x.1.primeFactors, p ^ x.1.factorization p :=
            Nat.prod_primeFactors_pow_factorization hx_ne
          conv_lhs => rw [hfact]
          push_cast
          rw [← Finset.prod_pow]
          apply Finset.prod_eq_one
          intro p hmem
          rw [← pow_mul, mul_comm, pow_mul, hprime_sq p hmem, one_pow]
        have hx5 : (x.1 : ZMod 5) = 3 := by
          rw [show (3 : ZMod 5) = ((3 : ℕ) : ZMod 5) from rfl, ZMod.natCast_eq_natCast_iff]
          exact hx10.of_dvd (by decide : 5 ∣ 10)
        rw [hx5] at hx_sq
        exact (by decide : (3 : ZMod 5) ^ 2 ≠ 1) hx_sq
      · have hdvd : (n : ℤ) ∣ (5 : ℤ) ^ 2 - 1 := h 5 Nat.prime_five h5
        exact Int.natCast_dvd_natCast.mp hdvd
    · have hdvd : (n : ℤ) ∣ (3 : ℤ) ^ 2 - 1 := h 3 Nat.prime_three h3
      have h8 : n ∣ 8 := Int.natCast_dvd_natCast.mp hdvd
      exact h8.trans (by decide : 8 ∣ 24)
  · have hdvd : (n : ℤ) ∣ (2 : ℤ) ^ 2 - 1 := h 2 Nat.prime_two h2
    have h3 : n ∣ 3 := Int.natCast_dvd_natCast.mp hdvd
    exact h3.trans (by decide : 3 ∣ 24)

/-- Four-way `List.TFAE` characterization of `HasDiagonalMulTable (ZMod n)` for `n > 0`. -/
theorem tfae_hasDiagonalMulTable_zmod {n : ℕ} (hn : 0 < n) :
    List.TFAE [
      HasDiagonalMulTable (ZMod n),
      ∀ a : ZMod n, IsUnit a → a ^ 2 = 1,
      ∀ a : ℤ, IsCoprime a (n : ℤ) → (n : ℤ) ∣ a ^ 2 - 1,
      ∀ p : ℕ, p.Prime → ¬ (p ∣ n) → (n : ℤ) ∣ (p : ℤ) ^ 2 - 1
    ] := by
  tfae_have 1 ↔ 2 := hasDiagonalMulTable_iff_isUnit_sq_eq_one
  tfae_have 2 → 3
  | h, a, ha => by
    have hua : IsUnit (a : ZMod n) := (ZMod.isUnit_intCast_iff_isCoprime a n).mpr ha.symm
    have hsq := h (a : ZMod n) hua
    have hz : (((a ^ 2 - 1 : ℤ) : ZMod n)) = 0 := by
      push_cast
      exact sub_eq_zero.mpr hsq
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 - 1) n).mp hz
  tfae_have 3 → 4
  | h, p, hp, hndvd => by
    have hcop : IsCoprime (p : ℤ) (n : ℤ) := (hp.coprime_iff_not_dvd.mpr hndvd).cast
    exact h p hcop
  tfae_have 4 → 1
  | h =>
    hasDiagonalMulTable_zmod_of_dvd_twentyFour (dvd_twentyFour_of_prime_not_dvd_sq_sub_one hn h)
  tfae_finish

/-- For positive `n : ℕ`, `ZMod n` satisfies the diagonal condition iff `n ∣ 24`. -/
theorem hasDiagonalMulTable_zmod_iff_dvd_twentyFour {n : ℕ} (hn : 0 < n) :
    HasDiagonalMulTable (ZMod n) ↔ n ∣ 24 := by
  refine ⟨fun h ↦ ?_, hasDiagonalMulTable_zmod_of_dvd_twentyFour⟩
  exact dvd_twentyFour_of_prime_not_dvd_sq_sub_one hn
    (((tfae_hasDiagonalMulTable_zmod hn).out 1 4).mp h)

/-! ### 3. Polynomial Ring `MvPolynomial σ (ZMod n)` (Divisors-of-12 Theorem) -/

section MvPolynomial

open MvPolynomial

private lemma hasDiagonalMulTable_of_isReduced {σ R : Type*} [CommRing R] [IsReduced R]
    [HasDiagonalMulTable R] : HasDiagonalMulTable (MvPolynomial σ R) := by
  rw [hasDiagonalMulTable_iff_isUnit_sq_eq_one]
  intro f hf
  obtain ⟨r, hr, rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hf
  rw [← map_pow, HasDiagonalMulTable.sq_eq_one_of_isUnit hr, map_one]

private lemma hasDiagonalMulTable_zmod_four_poly (σ : Type*) :
    HasDiagonalMulTable (MvPolynomial σ (ZMod 4)) := by
  rw [hasDiagonalMulTable_iff_isUnit_sq_eq_one]
  intro f hf
  let π : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
  have hu2 : IsUnit (MvPolynomial.map π f) := hf.map (MvPolynomial.map π)
  have hred2 : IsReduced (ZMod 2) := isReduced_zmod.mpr (Or.inl Nat.squarefree_two)
  obtain ⟨r, hr, hmap⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu2
  have hr1 : r = 1 := Units.val_eq_one.mpr (Subsingleton.elim hr.unit 1)
  subst hr1
  rw [map_one] at hmap
  have hsub : MvPolynomial.map π (f - 1) = 0 := by
    rw [map_sub, map_one, hmap, sub_self]
  have hchar : ∀ r' : ZMod 4, π r' = 0 ↔ (2 : ZMod 4) ∣ r' := by
    intro r'
    fin_cases r'
    · exact ⟨fun _ ↦ dvd_zero 2, fun _ ↦ rfl⟩
    · refine ⟨fun h ↦ absurd h (by decide), fun ⟨k, hk⟩ ↦ ?_⟩
      exfalso
      have hk' : (k : ZMod 4) * 2 = 1 := by rw [mul_comm, ← hk]; rfl
      fin_cases k <;> exact absurd hk' (by decide)
    · exact ⟨fun _ ↦ dvd_refl 2, fun _ ↦ rfl⟩
    · refine ⟨fun h ↦ absurd h (by decide), fun ⟨k, hk⟩ ↦ ?_⟩
      exfalso
      have hk' : (k : ZMod 4) * 2 = 3 := by rw [mul_comm, ← hk]; rfl
      fin_cases k <;> exact absurd hk' (by decide)
  have hdvd : C (2 : ZMod 4) ∣ f - 1 :=
    (MvPolynomial.C_dvd_iff_map_hom_eq_zero π 2 hchar (f - 1)).mpr hsub
  obtain ⟨h, hh⟩ := hdvd
  have hf_eq : f = 1 + C (2 : ZMod 4) * h := eq_add_of_sub_eq' hh
  have h4 : (C (2 : ZMod 4) : MvPolynomial σ (ZMod 4)) ^ 2 = 0 := by
    rw [← map_pow]
    have : (2 : ZMod 4) ^ 2 = 0 := by decide
    rw [this, map_zero]
  have h2_add : C (2 : ZMod 4) + C (2 : ZMod 4) = (0 : MvPolynomial σ (ZMod 4)) := by
    rw [← map_add]
    have : (2 : ZMod 4) + 2 = 0 := by decide
    rw [this, map_zero]
  rw [hf_eq, add_sq, one_pow, mul_one, mul_pow, h4, zero_mul, add_zero,
    show (2 : MvPolynomial σ (ZMod 4)) * (C (2 : ZMod 4) * h) =
      (C (2 : ZMod 4) + C (2 : ZMod 4)) * h by ring, h2_add, zero_mul, add_zero]

private lemma hasDiagonalMulTable_of_injective_ringHom {A B : Type*} [Semiring A] [Semiring B]
    (φ : A →+* B) (hφ : Function.Injective φ) [hB : HasDiagonalMulTable B] :
    HasDiagonalMulTable A where
  eq_of_mul_eq_one {a b} hab := by
    apply hφ
    apply hB.eq_of_mul_eq_one
    rw [← map_mul, hab, map_one]

private lemma hasDiagonalMulTable_zmod_twelve_poly (σ : Type*) :
    HasDiagonalMulTable (MvPolynomial σ (ZMod 12)) := by
  have he : ZMod 12 ≃+* ZMod 4 × ZMod 3 :=
    ZMod.chineseRemainder (by decide : Nat.Coprime 4 3)
  let φ : MvPolynomial σ (ZMod 12) →+* MvPolynomial σ (ZMod 4) × MvPolynomial σ (ZMod 3) :=
    RingHom.prod
      (MvPolynomial.map ((RingHom.fst (ZMod 4) (ZMod 3)).comp he.toRingHom))
      (MvPolynomial.map ((RingHom.snd (ZMod 4) (ZMod 3)).comp he.toRingHom))
  have hφ : Function.Injective φ := by
    intro p q hpq
    ext d
    have h1 := congrArg (fun x ↦ x.1.coeff d) hpq
    have h2 := congrArg (fun x ↦ x.2.coeff d) hpq
    simp only [φ, RingHom.prod_apply] at h1 h2
    rw [coeff_map, coeff_map] at h1
    rw [coeff_map, coeff_map] at h2
    exact he.injective (Prod.ext h1 h2)
  have h4 : HasDiagonalMulTable (MvPolynomial σ (ZMod 4)) :=
    hasDiagonalMulTable_zmod_four_poly σ
  have hred3 : IsReduced (ZMod 3) := isReduced_zmod.mpr (Or.inl Nat.prime_three.squarefree)
  have h3d : HasDiagonalMulTable (ZMod 3) := hasDiagonalMulTable_zmod_three
  have h3 : HasDiagonalMulTable (MvPolynomial σ (ZMod 3)) :=
    hasDiagonalMulTable_of_isReduced
  exact hasDiagonalMulTable_of_injective_ringHom φ hφ

private lemma not_hasDiagonalMulTable_zmod_eight_poly {σ : Type*} (i₀ : σ) :
    ¬ HasDiagonalMulTable (MvPolynomial σ (ZMod 8)) := by
  intro h
  classical
  let f : MvPolynomial σ (ZMod 8) := 1 + C 2 * X i₀
  let g : MvPolynomial σ (ZMod 8) := 1 - C 2 * X i₀ + C 4 * X i₀ ^ 2
  have hfg : f * g = 1 := by
    have h8 : (C (2 : ZMod 8) : MvPolynomial σ (ZMod 8)) ^ 3 = 0 := by
      rw [← map_pow]
      have : (2 : ZMod 8) ^ 3 = 0 := by decide
      rw [this, map_zero]
    have h4 : (C (4 : ZMod 8) : MvPolynomial σ (ZMod 8)) = C (2 : ZMod 8) ^ 2 := by
      rw [← map_pow]; rfl
    calc
      f * g = 1 + C (2 : ZMod 8) ^ 3 * X i₀ ^ 3 := by
        simp only [f, g, h4]
        ring
      _ = 1 := by rw [h8, zero_mul, add_zero]
  have heq : f = g := h.eq_of_mul_eq_one hfg
  have hc := congrArg (fun p : MvPolynomial σ (ZMod 8) ↦ p.coeff (Finsupp.single i₀ 2)) heq
  have hd0 : Finsupp.single i₀ 2 ≠ (0 : σ →₀ ℕ) := by
    intro h0
    have := congrArg (fun d : σ →₀ ℕ ↦ d i₀) h0
    simp at this
  have hd1 : Finsupp.single i₀ 1 ≠ Finsupp.single i₀ 2 := by
    intro h1
    have := congrArg (fun d : σ →₀ ℕ ↦ d i₀) h1
    simp at this
  have hc1 : (1 : MvPolynomial σ (ZMod 8)).coeff (Finsupp.single i₀ 2) = 0 := by
    rw [show (1 : MvPolynomial σ (ZMod 8)) = C 1 from rfl, coeff_C_of_ne_zero hd0]
  have hcX : (X i₀ : MvPolynomial σ (ZMod 8)).coeff (Finsupp.single i₀ 2) = 0 := by
    rw [X, coeff_monomial, ite_eq_right hd1]
  have hcX2 : (X i₀ ^ 2 : MvPolynomial σ (ZMod 8)).coeff (Finsupp.single i₀ 2) = 1 := by
    rw [X_pow_eq_monomial, coeff_monomial, ite_eq_left rfl]
  simp only [f, g, AddMonoidAlgebra.coeff_add, coeff_sub, Finsupp.add_apply, coeff_C_mul,
    hc1, hcX, hcX2, mul_zero, mul_one, add_zero, sub_zero, zero_add] at hc
  exact (by decide : (0 : ZMod 8) ≠ 4) hc

private lemma not_hasDiagonalMulTable_zmod_twentyFour_poly {σ : Type*} (i₀ : σ) :
    ¬ HasDiagonalMulTable (MvPolynomial σ (ZMod 24)) := by
  intro h
  classical
  let f : MvPolynomial σ (ZMod 24) := 1 + C 6 * X i₀
  let g : MvPolynomial σ (ZMod 24) := 1 - C 6 * X i₀ + C 12 * X i₀ ^ 2
  have hfg : f * g = 1 := by
    have h216 : (C (6 : ZMod 24) : MvPolynomial σ (ZMod 24)) ^ 3 = 0 := by
      rw [← map_pow]
      have : (6 : ZMod 24) ^ 3 = 0 := by decide
      rw [this, map_zero]
    have h12 : (C (12 : ZMod 24) : MvPolynomial σ (ZMod 24)) = C (6 : ZMod 24) ^ 2 := by
      rw [← map_pow]
      have : (6 : ZMod 24) ^ 2 = 12 := by decide
      rw [this]
    calc
      f * g = 1 + C (6 : ZMod 24) ^ 3 * X i₀ ^ 3 := by
        simp only [f, g, h12]
        ring
      _ = 1 := by rw [h216, zero_mul, add_zero]
  have heq : f = g := h.eq_of_mul_eq_one hfg
  have hc := congrArg (fun p : MvPolynomial σ (ZMod 24) ↦ p.coeff (Finsupp.single i₀ 2)) heq
  have hd0 : Finsupp.single i₀ 2 ≠ (0 : σ →₀ ℕ) := by
    intro h0
    have := congrArg (fun d : σ →₀ ℕ ↦ d i₀) h0
    simp at this
  have hd1 : Finsupp.single i₀ 1 ≠ Finsupp.single i₀ 2 := by
    intro h1
    have := congrArg (fun d : σ →₀ ℕ ↦ d i₀) h1
    simp at this
  have hc1 : (1 : MvPolynomial σ (ZMod 24)).coeff (Finsupp.single i₀ 2) = 0 := by
    rw [show (1 : MvPolynomial σ (ZMod 24)) = C 1 from rfl, coeff_C_of_ne_zero hd0]
  have hcX : (X i₀ : MvPolynomial σ (ZMod 24)).coeff (Finsupp.single i₀ 2) = 0 := by
    rw [X, coeff_monomial, ite_eq_right hd1]
  have hcX2 : (X i₀ ^ 2 : MvPolynomial σ (ZMod 24)).coeff (Finsupp.single i₀ 2) = 1 := by
    rw [X_pow_eq_monomial, coeff_monomial, ite_eq_left rfl]
  simp only [f, g, AddMonoidAlgebra.coeff_add, coeff_sub, Finsupp.add_apply, coeff_C_mul,
    hc1, hcX, hcX2, mul_zero, mul_one, add_zero, sub_zero, zero_add] at hc
  exact (by decide : (0 : ZMod 24) ≠ 12) hc

/-- For any nonempty variable type `σ` and positive integer `n`, the polynomial ring
`MvPolynomial σ (ZMod n)` satisfies the diagonal multiplication table condition iff `n ∣ 12`. -/
theorem hasDiagonalMulTable_mvPolynomial_zmod_iff_dvd_twelve
    {σ : Type*} [Nonempty σ] {n : ℕ} (hn : 0 < n) :
    HasDiagonalMulTable (MvPolynomial σ (ZMod n)) ↔ n ∣ 12 := by
  constructor
  · intro h
    have hz : HasDiagonalMulTable (ZMod n) :=
      hasDiagonalMulTable_of_injective_ringHom C (C_injective σ (ZMod n))
    have h24 : n ∣ 24 := (hasDiagonalMulTable_zmod_iff_dvd_twentyFour hn).mp hz
    by_contra h12
    have hmem : n ∈ Finset.Icc 1 24 := Finset.mem_Icc.mpr ⟨hn, Nat.le_of_dvd (by decide) h24⟩
    have hcases : ∀ k ∈ Finset.Icc 1 24, k ∣ 24 → ¬ k ∣ 12 → k = 8 ∨ k = 24 := by decide
    obtain ⟨i₀⟩ := ‹Nonempty σ›
    rcases hcases n hmem h24 h12 with rfl | rfl
    · exact not_hasDiagonalMulTable_zmod_eight_poly i₀ h
    · exact not_hasDiagonalMulTable_zmod_twentyFour_poly i₀ h
  · intro h12
    have hmem : n ∈ Finset.Icc 1 12 := Finset.mem_Icc.mpr ⟨hn, Nat.le_of_dvd (by decide) h12⟩
    have hcases : ∀ k ∈ Finset.Icc 1 12, k ∣ 12 →
        k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 6 ∨ k = 12 := by decide
    rcases hcases n hmem h12 with rfl | rfl | rfl | rfl | rfl | rfl
    · have hsub : Subsingleton (MvPolynomial σ (ZMod 1)) :=
        ⟨fun p q ↦ MvPolynomial.ext _ _ fun m ↦ Subsingleton.elim _ _⟩
      infer_instance
    · have hred2 : IsReduced (ZMod 2) := isReduced_zmod.mpr (Or.inl Nat.squarefree_two)
      have hd2 : HasDiagonalMulTable (ZMod 2) := hasDiagonalMulTable_zmod_two
      exact hasDiagonalMulTable_of_isReduced
    · have hred3 : IsReduced (ZMod 3) := isReduced_zmod.mpr (Or.inl Nat.prime_three.squarefree)
      have hd3 : HasDiagonalMulTable (ZMod 3) := hasDiagonalMulTable_zmod_three
      exact hasDiagonalMulTable_of_isReduced
    · exact hasDiagonalMulTable_zmod_four_poly σ
    · have hsq6 : Squarefree 6 := by
        rw [show (6 : ℕ) = 2 * 3 from rfl]
        exact Nat.squarefree_mul (by decide : Nat.Coprime 2 3) |>.mpr
          ⟨Nat.squarefree_two, Nat.prime_three.squarefree⟩
      have hred6 : IsReduced (ZMod 6) := isReduced_zmod.mpr (Or.inl hsq6)
      have hd6 : HasDiagonalMulTable (ZMod 6) :=
        (hasDiagonalMulTable_zmod_iff_dvd_twentyFour (by decide)).mpr (by decide)
      exact hasDiagonalMulTable_of_isReduced
    · exact hasDiagonalMulTable_zmod_twelve_poly σ

/-- Specialization of `hasDiagonalMulTable_mvPolynomial_zmod_iff_dvd_twelve` to
finitely many variables `Fin m` with `0 < m`. -/
theorem hasDiagonalMulTable_mvPolynomial_fin_zmod_iff_dvd_twelve
    {m : ℕ} (hm : 0 < m) {n : ℕ} (hn : 0 < n) :
    HasDiagonalMulTable (MvPolynomial (Fin m) (ZMod n)) ↔ n ∣ 12 := by
  have hne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact hasDiagonalMulTable_mvPolynomial_zmod_iff_dvd_twelve hn

end MvPolynomial

/-! ### 4. Multiplication Cube Theorem in `ZMod` -/

private lemma hasCubeDiagonalMulTable_of_card_units_le_two {n : ℕ} [NeZero n]
    (hcard : Fintype.card (ZMod n)ˣ ≤ 2) : HasCubeDiagonalMulTable (ZMod n) := by
  refine ⟨fun {a b c} habc ↦ ?_⟩
  by_cases ha : a = 1
  · exact Or.inr (Or.inl ha)
  by_cases hb : b = 1
  · exact Or.inr (Or.inr (Or.inl hb))
  by_cases hc : c = 1
  · exact Or.inr (Or.inr (Or.inr hc))
  have hua : IsUnit a := ⟨⟨a, b * c, by rw [← mul_assoc, habc],
    by rw [mul_comm, ← mul_assoc, habc]⟩, rfl⟩
  have hub : IsUnit b := ⟨⟨b, a * c,
    by rw [← habc]; ring,
    by rw [← habc]; ring⟩, rfl⟩
  have huc : IsUnit c := ⟨⟨c, a * b,
    by rw [← habc]; ring,
    habc⟩, rfl⟩
  have huniq : ∀ u v : (ZMod n)ˣ, u ≠ 1 → v ≠ 1 → u = v := by
    intro u v hu hv
    by_contra huv
    have hsub : ({1, u, v} : Finset (ZMod n)ˣ).card ≤ Fintype.card (ZMod n)ˣ :=
      Finset.card_le_univ _
    have hcard3 : ({1, u, v} : Finset (ZMod n)ˣ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair huv]
      simp [hu.symm, hv.symm]
    omega
  have hab : hua.unit = hub.unit := huniq hua.unit hub.unit
    (fun h ↦ ha (by simpa using congrArg Units.val h))
    (fun h ↦ hb (by simpa using congrArg Units.val h))
  have hbc : hub.unit = huc.unit := huniq hub.unit huc.unit
    (fun h ↦ hb (by simpa using congrArg Units.val h))
    (fun h ↦ hc (by simpa using congrArg Units.val h))
  exact Or.inl ⟨congrArg Units.val hab, congrArg Units.val hbc⟩

private lemma card_units_le_three_of_hasCubeDiagonalMulTable {n : ℕ} [NeZero n]
    (h : HasCubeDiagonalMulTable (ZMod n)) : Fintype.card (ZMod n)ˣ ≤ 3 := by
  by_contra hlt
  have h4 : 4 ≤ Fintype.card (ZMod n)ˣ := by omega
  have hne1 : ∃ u : (ZMod n)ˣ, u ≠ 1 := by
    by_contra hall
    push Not at hall
    have hsub : Subsingleton (ZMod n)ˣ := subsingleton_of_forall_eq 1 hall
    have hle1 : Fintype.card (ZMod n)ˣ ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  obtain ⟨u, hu1⟩ := hne1
  let S : Finset (ZMod n)ˣ := {1, u, u⁻¹}
  have hS_lt : S.card < (Finset.univ : Finset (ZMod n)ˣ).card := by
    have hS_le : S.card ≤ 3 := by
      refine (Finset.card_insert_le _ _).trans ?_
      exact Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))
    rw [Finset.card_univ]
    omega
  obtain ⟨v, _, hvS⟩ := Finset.exists_mem_notMem_of_card_lt_card hS_lt
  have hv1 : v ≠ 1 := fun hv ↦ hvS (by simp [S, hv])
  have hvu : v ≠ u := fun hv ↦ hvS (by simp [S, hv])
  have hvu_inv : v ≠ u⁻¹ := fun hv ↦ hvS (by simp [S, hv])
  have hmul : (u : ZMod n) * (v : ZMod n) * ((u * v)⁻¹ : (ZMod n)ˣ) = 1 := by
    rw [← Units.val_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  rcases h.eq_or_eq_one_of_mul_mul_eq_one hmul with ⟨hab, _⟩ | ha | hb | hc
  · exact hvu (Units.ext hab.symm)
  · exact hu1 (Units.ext ha)
  · exact hv1 (Units.ext hb)
  · have huv1 : u * v = 1 := inv_eq_one.mp (Units.ext hc)
    exact hvu_inv (eq_inv_of_mul_eq_one_right huv1)

private lemma dvd_twelve_of_totient_le_two {n : ℕ} (hn : 0 < n) (htot : n.totient ≤ 2) :
    n ∣ 12 := by
  rw [← Nat.ordProj_dvd_ordProj_iff_dvd hn.ne' (by decide : 12 ≠ 0)]
  intro p
  by_cases hp : p.Prime
  · by_cases hpn : p ∣ n
    · have hk : 0 < n.factorization p := hp.factorization_pos_of_dvd hn.ne' hpn
      have hcop : Nat.Coprime (ordProj[p] n) (ordCompl[p] n) :=
        (Nat.coprime_ordCompl hp hn.ne').pow_left (n.factorization p)
      have hmul : n.totient = (ordProj[p] n).totient * (ordCompl[p] n).totient := by
        rw [← Nat.totient_mul hcop, Nat.ordProj_mul_ordCompl_eq_self]
      have hcpos : 0 < (ordCompl[p] n).totient :=
        Nat.totient_pos.mpr (Nat.ordCompl_pos p hn.ne')
      have hptot : (p ^ n.factorization p).totient ≤ 2 := by
        nlinarith [hmul, hcpos]
      rw [Nat.totient_prime_pow hp hk] at hptot
      have hpow_pos : 1 ≤ p ^ (n.factorization p - 1) := Nat.one_le_pow _ _ hp.pos
      have hp_le : p - 1 ≤ 2 := by nlinarith
      have hp23 : p = 2 ∨ p = 3 := by
        have := hp.two_le
        omega
      have hdvd12 : p ^ n.factorization p ∣ 12 := by
        rcases hp23 with rfl | rfl
        · have hpow_le : 2 ^ (n.factorization 2 - 1) ≤ 2 := by simpa using hptot
          have hk_le : n.factorization 2 ≤ 2 := by
            by_contra hkgt
            have hge2 : 2 ≤ n.factorization 2 - 1 := by omega
            have : 4 ≤ 2 ^ (n.factorization 2 - 1) :=
              le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hge2)
            omega
          exact (Nat.pow_dvd_pow 2 hk_le).trans (by decide : 2 ^ 2 ∣ 12)
        · have hpow_le : 3 ^ (n.factorization 3 - 1) * 2 ≤ 2 := by simpa using hptot
          have hk_le : n.factorization 3 ≤ 1 := by
            by_contra hkgt
            have hge1 : 1 ≤ n.factorization 3 - 1 := by omega
            have : 3 ≤ 3 ^ (n.factorization 3 - 1) :=
              le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hge1)
            omega
          exact (Nat.pow_dvd_pow 3 hk_le).trans (by decide : 3 ^ 1 ∣ 12)
      exact (hp.pow_dvd_iff_dvd_ordProj (by decide : 12 ≠ 0)).mp hdvd12
    · rw [Nat.factorization_eq_zero_of_not_dvd hpn, pow_zero]
      exact one_dvd _
  · rw [Nat.ordProj_of_not_prime n p hp]
    exact one_dvd _

/-- For positive `n : ℕ`, `ZMod n` satisfies the cube diagonal multiplication table condition iff
`n ∣ 4 ∨ n ∣ 6`. -/
theorem hasCubeDiagonalMulTable_zmod_iff_dvd_four_or_dvd_six {n : ℕ} (hn : 0 < n) :
    HasCubeDiagonalMulTable (ZMod n) ↔ n ∣ 4 ∨ n ∣ 6 := by
  have hne : NeZero n := ⟨hn.ne'⟩
  constructor
  · intro h
    have hcard : n.totient ≤ 3 := by
      simpa [ZMod.card_units_eq_totient] using card_units_le_three_of_hasCubeDiagonalMulTable h
    by_cases hn2 : n ≤ 2
    · interval_cases n
      · exact Or.inl (by decide)
      · exact Or.inl (by decide)
    · have hgt2 : 2 < n := by omega
      have heven : Even n.totient := Nat.totient_even hgt2
      have htot2 : n.totient ≤ 2 := by
        obtain ⟨k, hk⟩ := heven
        omega
      have h12 : n ∣ 12 := dvd_twelve_of_totient_le_two hn htot2
      have hne12 : n ≠ 12 := by
        rintro rfl
        exact (by decide : ¬ (12 : ℕ).totient ≤ 2) htot2
      have hmem : n ∈ Finset.Icc 1 12 := Finset.mem_Icc.mpr ⟨hn, Nat.le_of_dvd (by decide) h12⟩
      have hcases : ∀ k ∈ Finset.Icc 1 12, k ∣ 12 → k ≠ 12 → k ∣ 4 ∨ k ∣ 6 := by decide
      exact hcases n hmem h12 hne12
  · intro h
    have hle6 : n ≤ 6 := by
      rcases h with h4 | h6
      · exact (Nat.le_of_dvd (by decide) h4).trans (by decide)
      · exact Nat.le_of_dvd (by decide) h6
    have hmem : n ∈ Finset.Icc 1 6 := Finset.mem_Icc.mpr ⟨hn, hle6⟩
    have htot_le : ∀ k ∈ Finset.Icc 1 6, (k ∣ 4 ∨ k ∣ 6) → k.totient ≤ 2 := by decide
    apply hasCubeDiagonalMulTable_of_card_units_le_two
    rw [ZMod.card_units_eq_totient]
    exact htot_le n hmem h

end Papers.arxiv_2606_02975

end
