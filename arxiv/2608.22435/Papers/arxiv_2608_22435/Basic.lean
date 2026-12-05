module

/- Source paper attribution (adapted work):
   Adapted from: Lucas Colucci, Mathuzalem Ferreira de Lima, and Kaique Matias de Andrade Roberto,
   "Marshall Quotients of the Rings $\mathbb Z/n\mathbb Z$", arXiv:2608.22435 (2026-08-23),
   https://arxiv.org/abs/2608.22435.
   Copyright (c) 2026 Lucas Colucci, Mathuzalem Ferreira de Lima, and Kaique Matias de Andrade
   Roberto, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import PaperLib.Algebra.Hyperstructure.MarshallQuotient
public import Mathlib.Data.ZMod.QuotientRing

/-!
# The Marshall Quotient `M(n)` of `ℤ / nℤ`: Arithmetic Model and CRT Decomposition

This module constructs the Marshall quotient `M(n) = Papers.arxiv_2608_22435.MarshallQuotient n`
of the finite residue ring `ZMod n` modulo its subgroup of unit squares `Sₙ = (ZMod n)ˣ ^ 2`,
establishes its arithmetic congruence description and GCD invariance, proves its Chinese Remainder
decomposition into prime-power factors, and characterizes its unit group and invertible part `U(n)`.

## Main declarations

- `Papers.arxiv_2608_22435.sqUnitsSubgroup`, `Papers.arxiv_2608_22435.mem_sqUnitsSubgroup_iff`,
  `Papers.arxiv_2608_22435.mem_nonZeroDivisors_iff_isUnit`,
  `Papers.arxiv_2608_22435.sq_inter_nonZeroDivisors_eq_sqUnits`,
  `Papers.arxiv_2608_22435.sqUnitsSubmonoid`,
  `Papers.arxiv_2608_22435.mem_sqUnitsSubmonoid_iff`: subgroup `Sₙ` of squares of units in
  `(ZMod n)ˣ`, identification of non-zero-divisors in `ZMod n` (`n ≠ 0`) with units, and
  verification that `A² ∩ nzd(A) = Sₙ`.
- `Papers.arxiv_2608_22435.MarshallQuotient`, `Papers.arxiv_2608_22435.MarshallQuotient.mk`,
  `Papers.arxiv_2608_22435.MarshallQuotient.mk_def`,
  `Papers.arxiv_2608_22435.MarshallQuotient.ind`,
  `Papers.arxiv_2608_22435.MarshallQuotient.ind₂`,
  `Papers.arxiv_2608_22435.MarshallQuotient.ind₃`,
  `Papers.arxiv_2608_22435.MarshallQuotient.mk_surjective`,
  `Papers.arxiv_2608_22435.MarshallQuotient.instCommKrasnerHyperring`,
  `Papers.arxiv_2608_22435.MarshallQuotient.instFinite`,
  `Papers.arxiv_2608_22435.MarshallQuotient.instNontrivial`,
  `Papers.arxiv_2608_22435.MarshallQuotient.nontrivial_iff`,
  `Papers.arxiv_2608_22435.MarshallQuotient.nontrivial_of_two_le`: the Marshall quotient carrier
  `M(n)` as a `CommKrasnerHyperring` (and `Multiring`), with elimination principles, finiteness
  (`NeZero n`), and nontriviality (`n ≠ 1`).
- `Papers.arxiv_2608_22435.MarshallQuotient.mk_eq_mk_iff`,
  `Papers.arxiv_2608_22435.MarshallQuotient.mk_eq_mk_iff'`,
  `Papers.arxiv_2608_22435.MarshallQuotient.mem_hadd_mk_iff`,
  `Papers.arxiv_2608_22435.MarshallQuotient.mk_add_mem_hadd`: arithmetic characterization of
  equality and hyperaddition modulo `n`.
- `Papers.arxiv_2608_22435.MarshallQuotient.gcd_val_eq_of_mk_eq`,
  `Papers.arxiv_2608_22435.MarshallQuotient.int_gcd_eq_of_mk_eq`: invariance of `gcd(a, n)` on
  classes of `M(n)`.
- `Papers.arxiv_2608_22435.MarshallQuotient.crtProdEquiv`,
  `Papers.arxiv_2608_22435.MarshallQuotient.crtPiEquiv`: Chinese Remainder `KrasnerEquiv`
  decompositions of `M(∏ i, m i)` and `M(n)` (`n ≠ 0`) into products over prime powers.
- `Papers.arxiv_2608_22435.MarshallQuotient.isUnit_mk_iff`,
  `Papers.arxiv_2608_22435.MarshallQuotient.unitPart`,
  `Papers.arxiv_2608_22435.MarshallQuotient.mem_unitPart_iff`,
  `Papers.arxiv_2608_22435.MarshallQuotient.mem_unitPart_mk_iff`: characterization of invertible
  elements in `M(n)` and closure properties of `U(n)`.

## Source correspondence

- Source paper: `new-version.tex` (`arXiv:2608.22435`):
  - `\label{defn:Mn}` (lines 109, 272–283): `Papers.arxiv_2608_22435.sqUnitsSubgroup`,
    `Papers.arxiv_2608_22435.mem_nonZeroDivisors_iff_isUnit`,
    `Papers.arxiv_2608_22435.sq_inter_nonZeroDivisors_eq_sqUnits`,
    `Papers.arxiv_2608_22435.sqUnitsSubmonoid`, `Papers.arxiv_2608_22435.MarshallQuotient`,
    `Papers.arxiv_2608_22435.MarshallQuotient.mk`.
  - `\label{lem:basic-description}`: `Papers.arxiv_2608_22435.MarshallQuotient.mk_eq_mk_iff`,
    `Papers.arxiv_2608_22435.MarshallQuotient.mk_eq_mk_iff'`,
    `Papers.arxiv_2608_22435.MarshallQuotient.mem_hadd_mk_iff`,
    `Papers.arxiv_2608_22435.MarshallQuotient.mk_add_mem_hadd`.
  - `\label{cor:gcd-invariant}`:
    `Papers.arxiv_2608_22435.MarshallQuotient.gcd_val_eq_of_mk_eq`,
    `Papers.arxiv_2608_22435.MarshallQuotient.int_gcd_eq_of_mk_eq`.
  - `\label{prop:crt-Mn}`: `Papers.arxiv_2608_22435.MarshallQuotient.crtProdEquiv`,
    `Papers.arxiv_2608_22435.MarshallQuotient.crtPiEquiv`.
  - `\label{lem:units-Mn}`: `Papers.arxiv_2608_22435.MarshallQuotient.isUnit_mk_iff`,
    `Papers.arxiv_2608_22435.MarshallQuotient.unitPart`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_22435

/-! ### Section 1: Square-Class Subgroup and Non-Zero-Divisors in `ZMod n` -/

/-- The subgroup `Sₙ = (ZMod n)ˣ ^ 2` of squares of units in `ZMod n`. -/
def sqUnitsSubgroup (n : ℕ) : Subgroup (ZMod n)ˣ :=
  (powMonoidHom 2).range

/-- Definitional unfolding of `sqUnitsSubgroup`. -/
lemma sqUnitsSubgroup_def (n : ℕ) : sqUnitsSubgroup n = (powMonoidHom 2).range := rfl

/-- Membership in `sqUnitsSubgroup n`: a unit `u` lies in `Sₙ` iff `u = v ^ 2` for some
unit `v : (ZMod n)ˣ`. -/
@[simp, grind =] theorem mem_sqUnitsSubgroup_iff {n : ℕ} {u : (ZMod n)ˣ} :
    u ∈ sqUnitsSubgroup n ↔ ∃ v : (ZMod n)ˣ, v ^ 2 = u := Iff.rfl

/-- For `n ≠ 0`, the non-zero-divisors of `ZMod n` coincide with its units. -/
theorem mem_nonZeroDivisors_iff_isUnit {n : ℕ} [NeZero n] (a : ZMod n) :
    a ∈ nonZeroDivisors (ZMod n) ↔ IsUnit a :=
  isUnit_iff_mem_nonZeroDivisors_of_finite.symm

/-- For `n ≠ 0`, the squares of `ZMod n` that are non-zero-divisors are precisely the squares of
units in `(ZMod n)ˣ`. -/
theorem sq_inter_nonZeroDivisors_eq_sqUnits (n : ℕ) [NeZero n] :
    {x : ZMod n | IsSquare x} ∩ (nonZeroDivisors (ZMod n) : Set (ZMod n)) =
      {x : ZMod n | ∃ u : (ZMod n)ˣ, (u : ZMod n) ^ 2 = x} := by
  ext x
  simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_nonZeroDivisors_iff_isUnit,
    Set.mem_ofPred_eq, isSquare_iff_exists_sq]
  constructor
  · rintro ⟨⟨r, rfl⟩, hx⟩
    have hr : IsUnit r := (IsUnit.mul_iff.mp (by simpa only [sq] using hx)).1
    exact ⟨hr.unit, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨⟨(u : ZMod n), rfl⟩, u.isUnit.pow 2⟩

/-- The submonoid of `DiscreteHyper (ZMod n)` corresponding to `sqUnitsSubgroup n`. -/
def sqUnitsSubmonoid (n : ℕ) : Submonoid (DiscreteHyper (ZMod n)) :=
  (sqUnitsSubgroup n).toDiscreteHyperSubmonoid

/-- Definitional unfolding of `sqUnitsSubmonoid`. -/
lemma sqUnitsSubmonoid_def (n : ℕ) :
    sqUnitsSubmonoid n = (sqUnitsSubgroup n).toDiscreteHyperSubmonoid := rfl

/-- Membership in `sqUnitsSubmonoid n` holds iff `x.val` is the square of a unit in `ZMod n`. -/
@[simp, grind =] theorem mem_sqUnitsSubmonoid_iff {n : ℕ} {x : DiscreteHyper (ZMod n)} :
    x ∈ sqUnitsSubmonoid n ↔ ∃ u : (ZMod n)ˣ, x.val = (u : ZMod n) ^ 2 := by
  rw [sqUnitsSubmonoid_def, Subgroup.mem_toDiscreteHyperSubmonoid_iff]
  constructor
  · rintro ⟨v, hv, hxv⟩
    obtain ⟨u, rfl⟩ := mem_sqUnitsSubgroup_iff.mp hv
    exact ⟨u, by simpa only [Units.val_pow_eq_pow_val] using hxv⟩
  · rintro ⟨u, hxu⟩
    exact ⟨u ^ 2, mem_sqUnitsSubgroup_iff.mpr ⟨u, rfl⟩,
      by simpa only [Units.val_pow_eq_pow_val] using hxu⟩

/-! ### Section 2: The Marshall Quotient `M(n)` Carrier and Core API -/

/-- The Marshall quotient `M(n) = (ZMod n) /_m Sₙ` of `ZMod n` modulo unit squares. -/
abbrev MarshallQuotient (n : ℕ) : Type :=
  _root_.MarshallQuotient (sqUnitsSubmonoid n)

namespace MarshallQuotient

/-- Commutative Krasner hyperring structure on `MarshallQuotient n`, sharing the underlying
`AddCanonicalHypergroup` and `CommMonoidWithZero` instances of `MarshallQuotient.instMultiring`
without typeclass diamonds. -/
instance instCommKrasnerHyperring (n : ℕ) : CommKrasnerHyperring (MarshallQuotient n) :=
  { _root_.MarshallQuotient.instAddCanonicalHypergroup (sqUnitsSubmonoid n),
    _root_.MarshallQuotient.instCommMonoidWithZero (sqUnitsSubmonoid n) with
    mul_hadd := (_root_.MarshallQuotient.instCommKrasnerHyperringOfUnitSubgroup
      (sqUnitsSubgroup n)).mul_hadd
    hadd_mul := (_root_.MarshallQuotient.instCommKrasnerHyperringOfUnitSubgroup
      (sqUnitsSubgroup n)).hadd_mul }

/-- Canonical projection from `ZMod n` onto the Marshall quotient `MarshallQuotient n`. -/
def mk (n : ℕ) (a : ZMod n) : MarshallQuotient n :=
  _root_.MarshallQuotient.mk (sqUnitsSubmonoid n) ⟨a⟩

/-- Definitional unfolding of `MarshallQuotient.mk`. -/
lemma mk_def (n : ℕ) (a : ZMod n) :
    mk n a = _root_.MarshallQuotient.mk (sqUnitsSubmonoid n) ⟨a⟩ := rfl

/-- Unary elimination principle for `MarshallQuotient n` along `mk n`. -/
@[elab_as_elim] protected theorem ind {n : ℕ} {P : MarshallQuotient n → Prop}
    (h : ∀ a : ZMod n, P (mk n a)) (q : MarshallQuotient n) : P q :=
  _root_.MarshallQuotient.ind (fun ⟨a⟩ ↦ h a) q

/-- Binary elimination principle for `MarshallQuotient n` along `mk n`. -/
@[elab_as_elim] protected theorem ind₂ {n : ℕ}
    {P : MarshallQuotient n → MarshallQuotient n → Prop}
    (h : ∀ a b : ZMod n, P (mk n a) (mk n b)) (q₁ q₂ : MarshallQuotient n) : P q₁ q₂ :=
  _root_.MarshallQuotient.ind₂ (fun ⟨a⟩ ⟨b⟩ ↦ h a b) q₁ q₂

/-- Ternary elimination principle for `MarshallQuotient n` along `mk n`. -/
@[elab_as_elim] protected theorem ind₃ {n : ℕ}
    {P : MarshallQuotient n → MarshallQuotient n → MarshallQuotient n → Prop}
    (h : ∀ a b c : ZMod n, P (mk n a) (mk n b) (mk n c)) (q₁ q₂ q₃ : MarshallQuotient n) :
    P q₁ q₂ q₃ :=
  _root_.MarshallQuotient.ind₃ (fun ⟨a⟩ ⟨b⟩ ⟨c⟩ ↦ h a b c) q₁ q₂ q₃

/-- The projection `MarshallQuotient.mk n : ZMod n → MarshallQuotient n` is surjective. -/
theorem mk_surjective (n : ℕ) : Function.Surjective (mk n) :=
  fun q ↦ MarshallQuotient.ind (fun a ↦ ⟨a, rfl⟩) q

/-- The class of `0` in `MarshallQuotient n` is `0`. -/
@[simp, grind =] theorem mk_zero (n : ℕ) : mk n 0 = 0 := rfl

/-- The class of `1` in `MarshallQuotient n` is `1`. -/
@[simp, grind =] theorem mk_one (n : ℕ) : mk n 1 = 1 := rfl

/-- Negation commutes with `MarshallQuotient.mk`. -/
@[simp, grind =] theorem neg_mk (n : ℕ) (a : ZMod n) : -mk n a = mk n (-a) := rfl

/-- Multiplication commutes with `MarshallQuotient.mk`. -/
@[simp, grind =] theorem mk_mul (n : ℕ) (a b : ZMod n) : mk n a * mk n b = mk n (a * b) := rfl

/-- Natural-number powers commute with `MarshallQuotient.mk`. -/
@[simp, grind =] theorem mk_pow (n : ℕ) (a : ZMod n) (k : ℕ) : mk n a ^ k = mk n (a ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, ih, mk_mul]

/-- The zero class in `MarshallQuotient n` is `{0}`: `mk n a = 0 ↔ a = 0`. -/
@[simp, grind =] theorem mk_eq_zero_iff {n : ℕ} {a : ZMod n} : mk n a = 0 ↔ a = 0 :=
  _root_.MarshallQuotient.mk_eq_zero_iff_of_unitSubgroup (N := sqUnitsSubgroup n)

/-- For `n ≠ 0`, `MarshallQuotient n` is finite. -/
instance instFinite (n : ℕ) [NeZero n] : Finite (MarshallQuotient n) :=
  Finite.of_surjective (mk n) (mk_surjective n)

/-- Whenever `ZMod n` is nontrivial, `MarshallQuotient n` is nontrivial. -/
instance instNontrivial (n : ℕ) [Nontrivial (ZMod n)] : Nontrivial (MarshallQuotient n) :=
  ⟨⟨1, 0, fun h ↦ one_ne_zero (mk_eq_zero_iff.mp h)⟩⟩

/-- Whenever `n ≥ 2` (`Nat.AtLeastTwo n`), `MarshallQuotient n` is nontrivial. -/
instance instNontrivialOfAtLeastTwo (n : ℕ) [Nat.AtLeastTwo n] :
    Nontrivial (MarshallQuotient n) :=
  ⟨⟨1, 0, fun h ↦
    Nat.ne_of_gt Nat.AtLeastTwo.one_lt (ZMod.one_eq_zero_iff.mp (mk_eq_zero_iff.mp h))⟩⟩

/-- `MarshallQuotient n` is a subsingleton if and only if `n = 1`. -/
theorem subsingleton_iff {n : ℕ} : Subsingleton (MarshallQuotient n) ↔ n = 1 := by
  constructor
  · intro hs
    exact ZMod.one_eq_zero_iff.mp (mk_eq_zero_iff.mp (Subsingleton.elim (1 : MarshallQuotient n) 0))
  · rintro rfl
    refine ⟨MarshallQuotient.ind₂ fun a b ↦ ?_⟩
    rw [Subsingleton.elim a b]

/-- `MarshallQuotient n` is nontrivial if and only if `n ≠ 1`. -/
theorem nontrivial_iff {n : ℕ} : Nontrivial (MarshallQuotient n) ↔ n ≠ 1 := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_iff]

/-- For every `n ≥ 2`, `MarshallQuotient n` is nontrivial. -/
theorem nontrivial_of_two_le {n : ℕ} (hn : 2 ≤ n) : Nontrivial (MarshallQuotient n) :=
  nontrivial_iff.mpr (by omega)

/-! ### Section 3: Arithmetic Description and GCD Invariance -/

/-- Arithmetic equality criterion in `M(n)`: `mk n a = mk n b ↔ ∃ u : (ZMod n)ˣ, a = b * u ^ 2`. -/
theorem mk_eq_mk_iff {n : ℕ} {a b : ZMod n} :
    mk n a = mk n b ↔ ∃ u : (ZMod n)ˣ, a = b * (u : ZMod n) ^ 2 := by
  rw [eq_comm]
  refine _root_.MarshallQuotient.mk_eq_mk_iff_of_unitSubgroup.trans ?_
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨u, rfl⟩ := mem_sqUnitsSubgroup_iff.mp hv
    exact ⟨u, by simp only [Units.val_pow_eq_pow_val]⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u ^ 2, mem_sqUnitsSubgroup_iff.mpr ⟨u, rfl⟩,
      by simp only [Units.val_pow_eq_pow_val]⟩

/-- Symmetric arithmetic equality criterion in `M(n)`:
`mk n a = mk n b ↔ ∃ u : (ZMod n)ˣ, b = a * u ^ 2`. -/
theorem mk_eq_mk_iff' {n : ℕ} {a b : ZMod n} :
    mk n a = mk n b ↔ ∃ u : (ZMod n)ˣ, b = a * (u : ZMod n) ^ 2 := by
  rw [eq_comm, mk_eq_mk_iff]

/-- Arithmetic characterization of hyperaddition in `M(n)`:
`mk n c ∈ mk n a + mk n b` iff `c * w ^ 2 = a * u ^ 2 + b * v ^ 2` for units
`u, v, w : (ZMod n)ˣ`. -/
theorem mem_hadd_mk_iff {n : ℕ} {a b c : ZMod n} :
    mk n c ∈ HyperAdd.hadd (mk n a) (mk n b) ↔
      ∃ u v w : (ZMod n)ˣ, c * (w : ZMod n) ^ 2 = a * (u : ZMod n) ^ 2 + b * (v : ZMod n) ^ 2 := by
  refine (_root_.MarshallQuotient.mem_hadd_mk_iff_of_unitSubgroup
    (N := sqUnitsSubgroup n)).trans ?_
  constructor
  · rintro ⟨su, hsu, sv, hsv, sw, hsw, h⟩
    obtain ⟨u, rfl⟩ := mem_sqUnitsSubgroup_iff.mp hsu
    obtain ⟨v, rfl⟩ := mem_sqUnitsSubgroup_iff.mp hsv
    obtain ⟨w, rfl⟩ := mem_sqUnitsSubgroup_iff.mp hsw
    exact ⟨u, v, w, by simpa only [Units.val_pow_eq_pow_val] using h⟩
  · rintro ⟨u, v, w, h⟩
    refine ⟨u ^ 2, mem_sqUnitsSubgroup_iff.mpr ⟨u, rfl⟩,
      v ^ 2, mem_sqUnitsSubgroup_iff.mpr ⟨v, rfl⟩,
      w ^ 2, mem_sqUnitsSubgroup_iff.mpr ⟨w, rfl⟩, ?_⟩
    simpa only [Units.val_pow_eq_pow_val] using h

/-- The class of an ordinary sum `a + b` belongs to the hypersum `mk n a + mk n b` in `M(n)`. -/
theorem mk_add_mem_hadd (n : ℕ) (a b : ZMod n) :
    mk n (a + b) ∈ HyperAdd.hadd (mk n a) (mk n b) :=
  mem_hadd_mk_iff.mpr ⟨1, 1, 1, by simp⟩

/-- Equality in `M(n)` preserves `Nat.gcd a.val n`. -/
theorem gcd_val_eq_of_mk_eq {n : ℕ} {a b : ZMod n} (h : mk n a = mk n b) :
    Nat.gcd a.val n = Nat.gcd b.val n := by
  obtain ⟨u, rfl⟩ := mk_eq_mk_iff.mp h
  have hcop : Nat.Coprime ((u ^ 2 : (ZMod n)ˣ) : ZMod n).val n :=
    ZMod.val_coe_unit_coprime (u ^ 2)
  rw [← Units.val_pow_eq_pow_val, ZMod.val_mul, (Nat.gcd_rec n _).symm.trans (Nat.gcd_comm _ _)]
  exact hcop.gcd_mul_right_cancel b.val

/-- Equality of integer classes in `M(n)` preserves `Int.gcd a n` for every `n : ℕ`. -/
theorem int_gcd_eq_of_mk_eq {n : ℕ} {a b : ℤ}
    (h : mk n (a : ZMod n) = mk n (b : ZMod n)) : Int.gcd a n = Int.gcd b n := by
  rcases eq_or_ne n 0 with rfl | hn
  · obtain ⟨u, hu⟩ := mk_eq_mk_iff.mp h
    have hu_cases : (u : ZMod 0) = 1 ∨ (u : ZMod 0) = -1 := by
      rcases Int.units_eq_one_or u with h1 | h1
      · exact .inl (congrArg Units.val h1)
      · exact .inr (congrArg Units.val h1)
    rcases hu_cases with hu1 | hu1 <;>
      · have hab : a = b := by simpa [hu1] using hu
        rw [hab]
  · have : NeZero n := ⟨hn⟩
    have hval : ∀ k : ℤ, Int.gcd k n = Nat.gcd (k : ZMod n).val n := fun k ↦ by
      rw [← Int.gcd_emod k n, ← ZMod.val_intCast k, Int.gcd_natCast_natCast]
    rw [hval a, hval b]
    exact gcd_val_eq_of_mk_eq h

/-! ### Section 4: Chinese Remainder Decomposition -/

private lemma sqUnits_pi_iff {R : Type*} [CommRing R] {ι : Type*} {Rᵢ : ι → Type*}
    [∀ i, CommRing (Rᵢ i)] (e : R ≃+* ∀ i, Rᵢ i) (u : R) :
    (∃ v : Rˣ, u = (v : R) ^ 2) ↔ ∀ i, ∃ vᵢ : (Rᵢ i)ˣ, e u i = (vᵢ : Rᵢ i) ^ 2 := by
  classical
  constructor
  · rintro ⟨v, rfl⟩ i
    let φ : R →+* Rᵢ i := (Pi.evalRingHom Rᵢ i).comp e.toRingHom
    refine ⟨Units.map φ.toMonoidHom v, ?_⟩
    change e ((v : R) ^ 2) i = (e (v : R) i) ^ 2
    rw [map_pow, Pi.pow_apply]
  · intro h
    choose v hv using h
    let w : (∀ i, Rᵢ i)ˣ :=
      { val := fun i ↦ (v i : Rᵢ i)
        inv := fun i ↦ (((v i)⁻¹ : (Rᵢ i)ˣ) : Rᵢ i)
        val_inv := funext fun i ↦ (v i).mul_inv
        inv_val := funext fun i ↦ (v i).inv_mul }
    refine ⟨Units.map (e.symm.toMulEquiv : (∀ i, Rᵢ i) →* R) w, ?_⟩
    apply e.injective
    ext i
    have hw : ((Units.map (e.symm.toMulEquiv : (∀ i, Rᵢ i) →* R) w : Rˣ) : R) =
        e.symm fun j ↦ (v j : Rᵢ j) := rfl
    rw [hw, map_pow, RingEquiv.apply_symm_apply, Pi.pow_apply]
    exact hv i

open scoped Function in
/-- Chinese Remainder decomposition of `M(∏ i, m i)` for any finite family of pairwise coprime
moduli `m : ι → ℕ`. -/
noncomputable def crtProdEquiv {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hm : Pairwise (Nat.Coprime on m)) :
    KrasnerEquiv (MarshallQuotient (∏ i, m i)) (∀ i, MarshallQuotient (m i)) :=
  _root_.MarshallQuotient.piEquiv (ZMod.prodEquivPi m hm)
    (sqUnitsSubmonoid (∏ i, m i)) (fun i ↦ sqUnitsSubmonoid (m i))
    fun u ↦ by
      simp only [mem_sqUnitsSubmonoid_iff]
      exact sqUnits_pi_iff (ZMod.prodEquivPi m hm) u

open scoped Function in
/-- Forward evaluation of `MarshallQuotient.crtProdEquiv` on a class `mk (∏ i, m i) a`. -/
@[simp, grind =] theorem crtProdEquiv_mk {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hm : Pairwise (Nat.Coprime on m)) (a : ZMod (∏ i, m i)) :
    crtProdEquiv m hm (mk (∏ i, m i) a) = fun i ↦ mk (m i) (ZMod.cast a) := by
  change _root_.MarshallQuotient.piEquiv (ZMod.prodEquivPi m hm) _ _ _
      (_root_.MarshallQuotient.mk (sqUnitsSubmonoid (∏ i, m i)) ⟨a⟩) = _
  rw [_root_.MarshallQuotient.piEquiv_mk]
  ext i
  simp only [ZMod.prodEquivPi_apply, ZMod.castHom_apply]
  rfl

open scoped Function in
/-- Inverse evaluation of `MarshallQuotient.crtProdEquiv` on a family of quotient classes. -/
@[simp, grind .] theorem crtProdEquiv_symm_apply {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hm : Pairwise (Nat.Coprime on m)) (f : ∀ i, ZMod (m i)) :
    (crtProdEquiv m hm).symm (fun i ↦ mk (m i) (f i)) =
      mk (∏ i, m i) ((ZMod.prodEquivPi m hm).symm f) :=
  _root_.MarshallQuotient.piEquiv_symm_apply (ZMod.prodEquivPi m hm)
    (sqUnitsSubmonoid (∏ i, m i)) (fun i ↦ sqUnitsSubmonoid (m i)) _ f

open scoped Function in
/-- `MarshallQuotient.crtProdEquiv` preserves `1`. -/
theorem crtProdEquiv_one {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hm : Pairwise (Nat.Coprime on m)) : crtProdEquiv m hm 1 = 1 :=
  KrasnerEquiv.map_one _

/-- Prime-power Chinese Remainder decomposition `M(n) ≃ ∏ p ∣ n, M(p ^ v_p(n))` for `n ≠ 0`. -/
noncomputable def crtPiEquiv (n : ℕ) [NeZero n] :
    KrasnerEquiv (MarshallQuotient n)
      (∀ p : n.primeFactors, MarshallQuotient ((p : ℕ) ^ n.factorization p)) :=
  _root_.MarshallQuotient.piEquiv (ZMod.equivPi n (NeZero.ne n))
    (sqUnitsSubmonoid n) (fun p ↦ sqUnitsSubmonoid ((p : ℕ) ^ n.factorization p))
    fun u ↦ by
      simp only [mem_sqUnitsSubmonoid_iff]
      exact sqUnits_pi_iff (ZMod.equivPi n (NeZero.ne n)) u

/-- Forward evaluation of `MarshallQuotient.crtPiEquiv` on a class `mk n a`. -/
@[simp, grind =] theorem crtPiEquiv_mk (n : ℕ) [NeZero n] (a : ZMod n) :
    crtPiEquiv n (mk n a) =
      fun p : n.primeFactors ↦ mk ((p : ℕ) ^ n.factorization p) (ZMod.cast a) := by
  change _root_.MarshallQuotient.piEquiv (ZMod.equivPi n (NeZero.ne n)) _ _ _
      (_root_.MarshallQuotient.mk (sqUnitsSubmonoid n) ⟨a⟩) = _
  rw [_root_.MarshallQuotient.piEquiv_mk]
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
  ext p
  have hmap : ZMod.equivPi n (NeZero.ne n) (k : ZMod n) p =
      (k : ZMod ((p : ℕ) ^ n.factorization p)) :=
    congrFun (map_intCast (ZMod.equivPi n (NeZero.ne n)) k) p
  rw [hmap, ZMod.cast_intCast (Nat.ordProj_dvd n (p : ℕ)) k]
  rfl

/-- Inverse evaluation of `MarshallQuotient.crtPiEquiv` on a prime-power tuple of classes. -/
@[simp, grind .] theorem crtPiEquiv_symm_apply (n : ℕ) [NeZero n]
    (f : ∀ p : n.primeFactors, ZMod ((p : ℕ) ^ n.factorization p)) :
    (crtPiEquiv n).symm (fun p ↦ mk ((p : ℕ) ^ n.factorization p) (f p)) =
      mk n ((ZMod.equivPi n (NeZero.ne n)).symm f) :=
  _root_.MarshallQuotient.piEquiv_symm_apply (ZMod.equivPi n (NeZero.ne n))
    (sqUnitsSubmonoid n) (fun p ↦ sqUnitsSubmonoid ((p : ℕ) ^ n.factorization p)) _ f

/-- `MarshallQuotient.crtPiEquiv` preserves `1`. -/
theorem crtPiEquiv_one (n : ℕ) [NeZero n] : crtPiEquiv n 1 = 1 :=
  KrasnerEquiv.map_one _

/-! ### Section 5: Units and the Invertible Part `U(n)` -/

/-- A class `mk n a` is invertible in `MarshallQuotient n` iff `a` is a unit in `ZMod n`. -/
theorem isUnit_mk_iff {n : ℕ} {a : ZMod n} : IsUnit (mk n a) ↔ IsUnit a :=
  _root_.MarshallQuotient.isUnit_mk_iff_of_unitSubgroup (N := sqUnitsSubgroup n)

/-- The invertible-plus-zero subset `U(n) = M(n)ˣ ∪ {0}` inside `MarshallQuotient n`. -/
def unitPart (n : ℕ) : Set (MarshallQuotient n) :=
  {q | IsUnit q} ∪ {0}

/-- Definitional unfolding of `MarshallQuotient.unitPart`. -/
lemma unitPart_def (n : ℕ) : unitPart n = {q | IsUnit q} ∪ {0} := rfl

/-- Membership characterization for `MarshallQuotient.unitPart n`. -/
@[simp, grind =] theorem mem_unitPart_iff {n : ℕ} {q : MarshallQuotient n} :
    q ∈ unitPart n ↔ IsUnit q ∨ q = 0 := Iff.rfl

/-- Membership in `MarshallQuotient.unitPart n` for a residue class `mk n a`. -/
theorem mem_unitPart_mk_iff {n : ℕ} {a : ZMod n} :
    mk n a ∈ unitPart n ↔ IsUnit a ∨ a = 0 := by
  rw [mem_unitPart_iff, isUnit_mk_iff, mk_eq_zero_iff]

/-- Zero belongs to `MarshallQuotient.unitPart n`. -/
theorem zero_mem_unitPart (n : ℕ) : (0 : MarshallQuotient n) ∈ unitPart n :=
  mem_unitPart_iff.mpr (.inr rfl)

/-- One belongs to `MarshallQuotient.unitPart n`. -/
theorem one_mem_unitPart (n : ℕ) : (1 : MarshallQuotient n) ∈ unitPart n :=
  mem_unitPart_iff.mpr (.inl isUnit_one)

/-- `MarshallQuotient.unitPart n` is closed under negation. -/
theorem neg_mem_unitPart {n : ℕ} {q : MarshallQuotient n} (hq : q ∈ unitPart n) :
    -q ∈ unitPart n := by
  rcases mem_unitPart_iff.mp hq with h | rfl
  · exact mem_unitPart_iff.mpr (.inl h.neg)
  · rw [Polygroup.neg_zero]
    exact zero_mem_unitPart n

/-- `MarshallQuotient.unitPart n` is closed under multiplication. -/
theorem mul_mem_unitPart {n : ℕ} {q₁ q₂ : MarshallQuotient n}
    (hq₁ : q₁ ∈ unitPart n) (hq₂ : q₂ ∈ unitPart n) : q₁ * q₂ ∈ unitPart n := by
  rcases mem_unitPart_iff.mp hq₁ with h₁ | rfl
  · rcases mem_unitPart_iff.mp hq₂ with h₂ | rfl
    · exact mem_unitPart_iff.mpr (.inl (h₁.mul h₂))
    · rw [mul_zero]
      exact zero_mem_unitPart n
  · rw [zero_mul]
    exact zero_mem_unitPart n

end MarshallQuotient
end Papers.arxiv_2608_22435

end
