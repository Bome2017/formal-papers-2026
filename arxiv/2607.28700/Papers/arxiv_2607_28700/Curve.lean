module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sefik Serengil, Alper Ozpinar, "Bridging
   the Gap Between PHE and FHE: A Performance and Trade-off Analysis of The Somewhat Homomorphic
   BGN Cryptosystem", arXiv:2607.28700, https://arxiv.org/abs/2607.28700. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Sylow
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.RootsOfUnity
import TauCeti.GroupTheory.FiniteAbelian.PrimePowerRank

/-!
# Supersingular Elliptic Curve Foundations for BGN (`arXiv:2607.28700`, Section 2.1)

This module formalizes the supersingular elliptic curve `E(𝔽_p) : y² = x³ + x` used by the
Boneh–Goh–Nissim (BGN) cryptosystem in Section 2.1 ("Key Generation and Curve Constraints",
Equations (1)–(3)) of Sefik Serengil and Alper Ozpinar, *Bridging the Gap Between PHE and FHE:
A Performance and Trade-off Analysis of The Somewhat Homomorphic BGN Cryptosystem*
(`arXiv:2607.28700`, `main.tex:161-185`).

## Main definitions

* `Papers.arxiv_2607_28700.bgnCurve`: the short Weierstrass curve `y² = x³ + x` (`a = 1, b = 0`,
  Equation (3)).

## Main results

* `Papers.arxiv_2607_28700.isElliptic_bgnCurve`: `bgnCurve K` is an elliptic curve over any
  field of characteristic not `2` (discriminant `Δ = -64`).
* `Papers.arxiv_2607_28700.card_bgnCurve_point`: `#E(𝔽_p) = p + 1` for every prime
  `p ≡ 3 (mod 4)` (Equation (3), `main.tex:177`).
* `Papers.arxiv_2607_28700.frobeniusTrace_bgnCurve`: the Frobenius trace is `0` when
  `p ≡ 3 (mod 4)`.
* `Papers.arxiv_2607_28700.isSupersingular_bgnCurve_iff`: for any odd prime `p`,
  `bgnCurve (ZMod p)` is supersingular if and only if `p ≡ 3 (mod 4)` (`main.tex:172`).
* `Papers.arxiv_2607_28700.exists_cofactor_generator`: for distinct odd primes `q₁, q₂`,
  `n = q₁ * q₂`, cofactor `l > 0` with `4 ∣ l`, and prime `p = n * l - 1`, scaling a suitable
  point `Q ∈ E(𝔽_p)` by `l` produces a generator `G = l • Q` of exact order `n`, and
  `E(𝔽_p)[n] = ⟨G⟩` (`main.tex:178`).
-/

public section

namespace Papers.arxiv_2607_28700

open WeierstrassCurve

/-- The BGN supersingular Weierstrass curve `E : y² = x³ + x` (`a₁ = a₂ = a₃ = a₆ = 0, a₄ = 1`),
Equation (3) of `arXiv:2607.28700` (`main.tex:175`). -/
@[expose]
def bgnCurve (R : Type*) [CommRing R] : WeierstrassCurve R :=
  ⟨0, 0, 0, 1, 0⟩

/-- Coefficient `a₁ = 0` of `bgnCurve`. -/
@[simp]
theorem bgnCurve_a₁ (R : Type*) [CommRing R] : (bgnCurve R).a₁ = 0 := rfl

/-- Coefficient `a₂ = 0` of `bgnCurve`. -/
@[simp]
theorem bgnCurve_a₂ (R : Type*) [CommRing R] : (bgnCurve R).a₂ = 0 := rfl

/-- Coefficient `a₃ = 0` of `bgnCurve`. -/
@[simp]
theorem bgnCurve_a₃ (R : Type*) [CommRing R] : (bgnCurve R).a₃ = 0 := rfl

/-- Coefficient `a₄ = 1` of `bgnCurve`. -/
@[simp]
theorem bgnCurve_a₄ (R : Type*) [CommRing R] : (bgnCurve R).a₄ = 1 := rfl

/-- Coefficient `a₆ = 0` of `bgnCurve`. -/
@[simp]
theorem bgnCurve_a₆ (R : Type*) [CommRing R] : (bgnCurve R).a₆ = 0 := rfl

/-- Base-changing `bgnCurve R` along any ring homomorphism yields `bgnCurve S`. -/
@[simp]
theorem bgnCurve_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (bgnCurve R).map f = bgnCurve S := by
  ext <;> simp [bgnCurve]

/-- The affine equation of `bgnCurve R` is `y² = x³ + x`. -/
theorem bgnCurve_equation_iff {R : Type*} [CommRing R] (x y : R) :
    (bgnCurve R).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + x := by
  simp [WeierstrassCurve.Affine.equation_iff, bgnCurve]

/-- The discriminant of `bgnCurve R` is `-64`. -/
theorem bgnCurve_Δ (R : Type*) [CommRing R] : (bgnCurve R).Δ = -64 := by
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, bgnCurve]
  norm_num

/-- Over any field in which `2 ≠ 0`, `bgnCurve K` is an elliptic curve (`Δ = -64 ≠ 0`). -/
theorem isElliptic_bgnCurve {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (bgnCurve K).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [bgnCurve_Δ]
  have h64 : (-64 : K) = -(2 : K) ^ 6 := by norm_num
  rw [h64]
  exact neg_ne_zero.mpr (pow_ne_zero 6 h2)

/-- Over `ZMod p` for an odd prime `p`, `bgnCurve (ZMod p)` is an elliptic curve. -/
theorem isElliptic_bgnCurve_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (bgnCurve (ZMod p)).IsElliptic := by
  apply isElliptic_bgnCurve
  intro h2
  have h2' : ((2 : ℕ) : ZMod p) = 0 := by simpa using h2
  rw [ZMod.natCast_eq_zero_iff] at h2'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h2')

/-- Key-generation congruence (Equations (1)–(2), `main.tex:166-172`): if `q₁, q₂` are primes,
`l > 0` is a multiple of `4`, and `p = q₁ * q₂ * l - 1`, then `p + 1 = q₁ * q₂ * l` and
`p ≡ 3 (mod 4)`. -/
theorem mod_four_eq_three_of_bgn_params {q₁ q₂ l p : ℕ}
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hl_pos : 0 < l) (h4l : 4 ∣ l)
    (hp_eq : p = q₁ * q₂ * l - 1) :
    p + 1 = q₁ * q₂ * l ∧ p % 4 = 3 := by
  have hnl_pos : 1 ≤ q₁ * q₂ * l :=
    Nat.mul_pos (Nat.mul_pos hq₁.pos hq₂.pos) hl_pos
  have hp1 : p + 1 = q₁ * q₂ * l := by omega
  refine ⟨hp1, ?_⟩
  have h4 : 4 ∣ p + 1 := by
    rw [hp1]
    exact dvd_mul_of_dvd_right h4l (q₁ * q₂)
  obtain ⟨m, hm⟩ := h4
  omega

/-- Auxiliary fiber count: the number of affine points on `bgnCurve (ZMod p)` equals the sum over
`x : ZMod p` of the number of square roots of `x³ + x`. -/
private lemma card_affine_bgnCurve_eq_sum (p : ℕ) [Fact p.Prime] :
    Nat.card {pt : ZMod p × ZMod p // (bgnCurve (ZMod p)).toAffine.Equation pt.1 pt.2} =
      ∑ x : ZMod p, (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = x ^ 3 + x).card := by
  classical
  rw [Nat.card_eq_fintype_card]
  have e :
      {pt : ZMod p × ZMod p // (bgnCurve (ZMod p)).toAffine.Equation pt.1 pt.2} ≃
        Σ x : ZMod p, {y : ZMod p // y ^ 2 = x ^ 3 + x} :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ ↦ ⟨x, ⟨y, (bgnCurve_equation_iff x y).mp h⟩⟩
      invFun := fun ⟨x, ⟨y, h⟩⟩ ↦ ⟨⟨x, y⟩, (bgnCurve_equation_iff x y).mpr h⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Fintype.card_subtype]

/-- Each fiber `{y : ZMod p | y² = x³ + x}` has cardinality `legendreSym p (x³ + x) + 1`. -/
private lemma card_sqrts_eq_legendreSym {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (x : ZMod p) :
    ((Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = x ^ 3 + x).card : ℤ) =
      legendreSym p ((x.val : ℤ) ^ 3 + (x.val : ℤ)) + 1 := by
  classical
  have h := legendreSym.card_sqrts p hp2 ((x.val : ℤ) ^ 3 + (x.val : ℤ))
  have hcast : (((x.val : ℤ) ^ 3 + (x.val : ℤ) : ℤ) : ZMod p) = x ^ 3 + x := by
    push_cast
    simp
  have hset :
      ({y : ZMod p | y ^ 2 = (((x.val : ℤ) ^ 3 + (x.val : ℤ) : ℤ) : ZMod p)}).toFinset =
        Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = x ^ 3 + x := by
    ext y
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and,
      hcast]
  rw [hset] at h
  exact h

/-- Equation (3) (`main.tex:177`): for every prime `p ≡ 3 (mod 4)`, `bgnCurve (ZMod p)` has exact
point count `p + 1`. -/
theorem pointCount_bgnCurve {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) :
    (bgnCurve (ZMod p)).pointCount = p + 1 := by
  classical
  have hp2 : p ≠ 2 := by omega
  rw [WeierstrassCurve.pointCount_def, card_affine_bgnCurve_eq_sum]
  suffices hsum :
      ((∑ x : ZMod p, (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = x ^ 3 + x).card : ℕ) : ℤ) =
        p by
    have hnat : (∑ x : ZMod p,
        (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = x ^ 3 + x).card) = p := by
      exact_mod_cast hsum
    rw [hnat]
  have hleg : ∀ x : ZMod p,
      ((Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = x ^ 3 + x).card : ℤ) =
        legendreSym p ((x.val : ℤ) ^ 3 + (x.val : ℤ)) + 1 :=
    fun x ↦ card_sqrts_eq_legendreSym hp2 x
  rw [Nat.cast_sum]
  simp_rw [hleg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, mul_one]
  suffices hzero : ∑ x : ZMod p, legendreSym p ((x.val : ℤ) ^ 3 + (x.val : ℤ)) = 0 by
    rw [hzero, zero_add]
  have hχ : ZMod.χ₄ p = -1 := by
    rw [ZMod.χ₄_nat_three_mod_four hp3]
  have hneg : ∀ x : ZMod p,
      legendreSym p ((((-x).val : ℤ) ^ 3 + ((-x).val : ℤ))) =
        -legendreSym p ((x.val : ℤ) ^ 3 + (x.val : ℤ)) := by
    intro x
    have hmod : ((((-x).val : ℤ) ^ 3 + ((-x).val : ℤ) : ℤ) : ZMod p) =
        ((-((x.val : ℤ) ^ 3 + (x.val : ℤ)) : ℤ) : ZMod p) := by
      push_cast
      simp only [ZMod.natCast_zmod_val]
      ring
    have heq : legendreSym p (((-x).val : ℤ) ^ 3 + ((-x).val : ℤ)) =
        legendreSym p (-((x.val : ℤ) ^ 3 + (x.val : ℤ))) := by
      rw [legendreSym.mod p (((-x).val : ℤ) ^ 3 + ((-x).val : ℤ)),
        legendreSym.mod p (-((x.val : ℤ) ^ 3 + (x.val : ℤ)))]
      congr 1
      have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hmod.symm
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
    rw [heq, legendreSym.at_neg hp2, hχ, neg_one_mul]
  have hbij :
      ∑ x : ZMod p, legendreSym p ((x.val : ℤ) ^ 3 + (x.val : ℤ)) =
        ∑ x : ZMod p, legendreSym p (((-x).val : ℤ) ^ 3 + ((-x).val : ℤ)) := by
    refine Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun x ↦ ?_
    simp [Equiv.neg_apply]
  rw [Finset.sum_congr rfl fun x _ ↦ hneg x, Finset.sum_neg_distrib] at hbij
  linarith

/-- Equation (3) (`main.tex:177`): for every prime `p ≡ 3 (mod 4)`, `#E(𝔽_p) = p + 1`. -/
theorem card_bgnCurve_point {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) :
    Nat.card (bgnCurve (ZMod p)).toAffine.Point = p + 1 := by
  let _ : (bgnCurve (ZMod p)).IsElliptic := isElliptic_bgnCurve_zmod (by omega)
  rw [← WeierstrassCurve.pointCount_eq_card_point, pointCount_bgnCurve hp3]

/-- For every prime `p ≡ 3 (mod 4)`, the Frobenius trace of `bgnCurve (ZMod p)` vanishes. -/
theorem frobeniusTrace_bgnCurve {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) :
    (bgnCurve (ZMod p)).frobeniusTrace = 0 := by
  rw [WeierstrassCurve.frobeniusTrace_def, pointCount_bgnCurve hp3, Nat.card_zmod]
  omega

/-- Power sum in `ZMod p`: when `¬ (p - 1 ∣ r)`, `∑ x : ZMod p, x ^ r = 0`. -/
private lemma sum_pow_eq_zero_of_not_dvd {p : ℕ} [Fact p.Prime] {r : ℕ}
    (hdvd : ¬ (p - 1 ∣ r)) :
    ∑ x : ZMod p, x ^ r = 0 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hgr_ne : g ^ r ≠ 1 := by
    intro h1
    exact hdvd (hord ▸ orderOf_dvd_of_pow_eq_one h1)
  have hval_ne : ((g : ZMod p) ^ r) ≠ 1 := by
    intro h1
    apply hgr_ne
    ext
    simpa using h1
  have hmul : (g : ZMod p) ^ r * ∑ x : ZMod p, x ^ r = ∑ x : ZMod p, x ^ r := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft₀ (g : ZMod p) g.ne_zero) _ _ fun x ↦ ?_
    simp [mul_pow]
  have hsub : ((g : ZMod p) ^ r - 1) * ∑ x : ZMod p, x ^ r = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hval_ne)

/-- Power sum in `ZMod p`: for `r = p - 1`, `∑ x : ZMod p, x ^ (p - 1) = -1`. -/
private lemma sum_pow_sub_one_eq_neg_one {p : ℕ} [Fact p.Prime] :
    ∑ x : ZMod p, x ^ (p - 1) = -1 := by
  classical
  have hp_pos : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : Nat.Prime p).one_lt
  have hterm : ∀ x : ZMod p, x ^ (p - 1) = if x = 0 then 0 else 1 := by
    intro x
    split_ifs with hx
    · subst hx
      exact zero_pow (Nat.ne_of_gt hp_pos)
    · exact ZMod.pow_card_sub_one_eq_one hx
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  have hcard : (Finset.univ.filter (fun x : ZMod p ↦ x ≠ 0)).card = p - 1 := by
    have hf : Finset.univ.filter (fun x : ZMod p ↦ x ≠ 0) = Finset.univ.erase 0 := by
      ext x
      simp
    rw [hf, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
  rw [hcard, Nat.cast_sub (Fact.out : Nat.Prime p).one_lt.le, Nat.cast_one, ZMod.natCast_self,
    zero_sub]

/-- For an odd prime `p ≡ 1 (mod 4)`, `bgnCurve (ZMod p)` is ordinary (not supersingular): its
Hasse invariant `binom((p-1)/2, (p-1)/4)` is nonzero mod `p`. -/
private lemma not_isSupersingular_bgnCurve_of_mod_four_eq_one {p : ℕ} [Fact p.Prime]
    (hp1 : p % 4 = 1) :
    ¬ (bgnCurve (ZMod p)).IsSupersingular p := by
  classical
  have hp2 : p ≠ 2 := by omega
  let _ : (bgnCurve (ZMod p)).IsElliptic := isElliptic_bgnCurve_zmod hp2
  rw [WeierstrassCurve.isSupersingular_iff_card_point_modEq_one]
  rw [← WeierstrassCurve.pointCount_eq_card_point, WeierstrassCurve.pointCount_def,
    card_affine_bgnCurve_eq_sum]
  set k : ℕ := (p - 1) / 4 with hk_def
  have hp_eq : p = 4 * k + 1 := by omega
  have hk_pos : 0 < k := by
    have : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
    omega
  have hp_div2 : p / 2 = 2 * k := by omega
  have hmod :
      ((∑ x : ZMod p, (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = x ^ 3 + x).card : ℕ) :
        ZMod p) = ∑ x : ZMod p, (x ^ 3 + x) ^ (2 * k) := by
    have hpoint : ∀ x : ZMod p,
        (((Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = x ^ 3 + x).card : ℕ) : ZMod p) =
          (x ^ 3 + x) ^ (2 * k) + 1 := by
      intro x
      have h := congrArg (fun z : ℤ ↦ (z : ZMod p)) (card_sqrts_eq_legendreSym hp2 x)
      simp only [Int.cast_natCast, Int.cast_add, Int.cast_one] at h
      rw [h, legendreSym.eq_pow, hp_div2]
      push_cast
      simp
    rw [Nat.cast_sum]
    simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one, ZMod.natCast_self, add_zero]
  have hbinom :
      ∑ x : ZMod p, (x ^ 3 + x) ^ (2 * k) = -(((2 * k).choose k : ℕ) : ZMod p) := by
    have hexp : ∀ x : ZMod p,
        (x ^ 3 + x) ^ (2 * k) =
          ∑ j ∈ Finset.range (2 * k + 1),
            (((2 * k).choose j : ℕ) : ZMod p) * x ^ (2 * k + 2 * j) := by
      intro x
      have hfac : x ^ 3 + x = x * (x ^ 2 + 1) := by ring
      rw [hfac, mul_pow, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [one_pow, mul_one, ← pow_mul]
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hterm : ∀ j ∈ Finset.range (2 * k + 1),
        (∑ x : ZMod p, (((2 * k).choose j : ℕ) : ZMod p) * x ^ (2 * k + 2 * j)) =
          if j = k then -(((2 * k).choose k : ℕ) : ZMod p) else 0 := by
      intro j hj
      rw [← Finset.mul_sum]
      have hj_le : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      split_ifs with hjk
      · subst hjk
        have hex : 2 * k + 2 * k = p - 1 := by omega
        rw [hex, sum_pow_sub_one_eq_neg_one, mul_neg_one]
      · have hndvd : ¬ (p - 1 ∣ 2 * k + 2 * j) := by
          rintro ⟨m, hm⟩
          have hp1' : p - 1 = 4 * k := by omega
          rw [hp1'] at hm
          rcases m with _ | _ | m
          · omega
          · omega
          · nlinarith
        rw [sum_pow_eq_zero_of_not_dvd hndvd, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have hk_mem : k ∈ Finset.range (2 * k + 1) := Finset.mem_range.mpr (by omega)
    simp [hk_mem]
  have hchoose_ne : (((2 * k).choose k : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have hfac := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    have hmul_dvd : p ∣ (2 * k).factorial := by
      rw [← hfac]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
    have hle : p ≤ 2 * k := (Nat.Prime.dvd_factorial Fact.out).mp hmul_dvd
    omega
  intro hcong
  have hz :
      ((∑ x : ZMod p, (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = x ^ 3 + x).card + 1 : ℕ) :
        ZMod p) = ((1 : ℕ) : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hcong
  rw [Nat.cast_add, Nat.cast_one, hmod, hbinom] at hz
  have hneg_zero : -(((2 * k).choose k : ℕ) : ZMod p) = 0 := by
    simpa using hz
  exact hchoose_ne (neg_eq_zero.mp hneg_zero)

/-- Section 2.1 (`main.tex:172`): for any odd prime `p`, `bgnCurve (ZMod p)` (`y² = x³ + x`) is
supersingular if and only if `p ≡ 3 (mod 4)`. -/
theorem isSupersingular_bgnCurve_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (bgnCurve (ZMod p)).IsSupersingular p ↔ p % 4 = 3 := by
  let _ : (bgnCurve (ZMod p)).IsElliptic := isElliptic_bgnCurve_zmod hp2
  constructor
  · intro hss
    have hodd : p % 2 = 1 := ((Fact.out : Nat.Prime p).eq_two_or_odd).resolve_left hp2
    have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hmod4 with hp1 | hp3
    · exact absurd hss (not_isSupersingular_bgnCurve_of_mod_four_eq_one hp1)
    · exact hp3
  · intro hp3
    rw [WeierstrassCurve.isSupersingular_iff_card_point_modEq_one, card_bgnCurve_point hp3]
    change (p + 1) % p = 1 % p
    rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]

/-- `Nat.card (AddSubgroup.torsionBy W.toAffine.Point n)` is independent of the `DecidableEq`
instance on the base field. -/
private lemma natCard_torsionBy_point_congr {F : Type*} [Field F] (W : WeierstrassCurve F)
    (n : ℤ) (d₁ d₂ : DecidableEq F) :
    (let _ := d₁; Nat.card (AddSubgroup.torsionBy W.toAffine.Point n)) =
      (let _ := d₂; Nat.card (AddSubgroup.torsionBy W.toAffine.Point n)) := by
  cases Subsingleton.elim d₁ d₂
  rfl

/-- For an odd prime `q` dividing `p + 1` (with `p` prime, `p ≡ 3 (mod 4)`), the `q`-torsion
subgroup `E(𝔽_p)[q]` has exact cardinality `q`. -/
theorem natCard_bgnCurve_torsionBy_prime {p q : ℕ} [Fact p.Prime]
    (hp3 : p % 4 = 3) (hq : q.Prime) (hq2 : q ≠ 2) (hqp1 : q ∣ p + 1) :
    Nat.card (AddSubgroup.torsionBy (bgnCurve (ZMod p)).toAffine.Point (q : ℤ)) = q := by
  classical
  have hp2 : p ≠ 2 := by omega
  let _ : (bgnCurve (ZMod p)).IsElliptic := isElliptic_bgnCurve_zmod hp2
  let W := bgnCurve (ZMod p)
  have hcardE : Nat.card W.toAffine.Point = p + 1 := card_bgnCurve_point hp3
  have hp_ndvd_q : ¬ p ∣ q := by
    intro hpq
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq Fact.out hq).mp hpq
    have h1 : q ∣ 1 := (Nat.dvd_add_right (heq ▸ dvd_rfl)).mp hqp1
    exact hq.not_dvd_one h1
  have hq_ne_zero : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hp_ndvd_q
  let K := SeparableClosure (ZMod p)
  have hqK : ((q : ℤ) : K) ≠ 0 := by
    have h1 : (q : K) ≠ 0 := by rwa [← map_natCast (algebraMap (ZMod p) K), map_ne_zero]
    simpa using h1
  have hcardK :
      Nat.card (AddSubgroup.torsionBy (W.baseChange K).toAffine.Point (q : ℤ)) = q ^ 2 := by
    have h1 := (W.baseChange K).natCard_torsionBy hqK
    rw [Int.natAbs_natCast] at h1
    exact (natCard_torsionBy_point_congr (W.baseChange K) (q : ℤ) _ _).trans h1
  have hinj : Function.Injective (W.torsionMapAlong (algebraMap (ZMod p) K) (q : ℤ)) :=
    W.torsionMapAlong_injective (algebraMap (ZMod p) K) (q : ℤ)
  have hcard_dvd_q2 : Nat.card (AddSubgroup.torsionBy W.toAffine.Point (q : ℤ)) ∣ q ^ 2 := by
    have hrange :
        Nat.card (AddSubgroup.torsionBy W.toAffine.Point (q : ℤ)) =
          Nat.card (W.torsionMapAlong (algebraMap (ZMod p) K) (q : ℤ)).range := by
      have h1 := Nat.card_congr (Equiv.ofInjective _ hinj)
      convert h1
      exact Iff.rfl
    rw [hrange, ← hcardK]
    exact AddSubgroup.card_addSubgroup_dvd_card _
  have hq_dvd_card : q ∣ Nat.card (AddSubgroup.torsionBy W.toAffine.Point (q : ℤ)) := by
    have hq_dvd_E : q ∣ Nat.card W.toAffine.Point := hcardE.symm ▸ hqp1
    have _ : Finite W.toAffine.Point := Nat.finite_of_card_ne_zero (by omega)
    have _ : Fintype W.toAffine.Point := Fintype.ofFinite _
    have _ : Fact q.Prime := ⟨hq⟩
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card (G := W.toAffine.Point) q
      (by rwa [← Nat.card_eq_fintype_card])
    have hx_mem : x ∈ AddSubgroup.torsionBy W.toAffine.Point (q : ℤ) := by
      rw [show x ∈ AddSubgroup.torsionBy W.toAffine.Point (q : ℤ) ↔ (q : ℤ) • x = 0 from
        Submodule.mem_torsionBy_iff (q : ℤ) x, ← hx]
      exact_mod_cast addOrderOf_nsmul_eq_zero x
    let x' : AddSubgroup.torsionBy W.toAffine.Point (q : ℤ) := ⟨x, hx_mem⟩
    have hx'_ord : addOrderOf x' = q := by
      have hsub := addOrderOf_injective
        (AddSubgroup.subtype (AddSubgroup.torsionBy W.toAffine.Point (q : ℤ)))
        Subtype.val_injective x'
      change addOrderOf x = addOrderOf x' at hsub
      rw [← hsub, hx]
    calc q = addOrderOf x' := hx'_ord.symm
      _ ∣ Nat.card (AddSubgroup.torsionBy W.toAffine.Point (q : ℤ)) := addOrderOf_dvd_natCard x'
  have hne_q2 : Nat.card (AddSubgroup.torsionBy W.toAffine.Point (q : ℤ)) ≠ q ^ 2 := by
    intro hEq
    have _ : NeZero q := ⟨hq.ne_zero⟩
    obtain ⟨ζ, hζ⟩ := WeierstrassCurve.exists_isPrimitiveRoot_of_natCard_torsionBy W hq_ne_zero hEq
    have hζ_ne : ζ ≠ 0 := hζ.ne_zero hq.ne_zero
    let u : (ZMod p)ˣ := Units.mk0 ζ hζ_ne
    have hu_ord : orderOf u = q := by
      have h1 : orderOf ζ = q := hζ.eq_orderOf.symm
      rw [← h1]
      exact orderOf_units.symm
    have hq_dvd_pm1 : q ∣ p - 1 := by
      have hdvd := orderOf_dvd_card (x := u)
      rwa [hu_ord, ZMod.card_units] at hdvd
    have hq_dvd_two : q ∣ 2 := by
      have hsub : (p + 1) - (p - 1) = 2 := by omega
      rw [← hsub]
      exact Nat.dvd_sub hqp1 hq_dvd_pm1
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq_dvd_two)
  obtain ⟨d, hd⟩ := hq_dvd_card
  rw [hd] at hcard_dvd_q2 hne_q2
  have hd_dvd : d ∣ q := by
    rw [sq] at hcard_dvd_q2
    exact (mul_dvd_mul_iff_left hq.ne_zero).mp hcard_dvd_q2
  rcases hq.eq_one_or_self_of_dvd d hd_dvd with rfl | rfl
  · simpa using hd
  · exact absurd (by rw [sq]) hne_q2

/-- In any finite abelian group `A` and prime `q`, the `q^k`-torsion subgroup (where `k = v_q(#A)`)
has exact cardinality `q ^ k`. -/
private lemma natCard_torsionBy_primePow_eq {A : Type*} [AddCommGroup A] [Finite A]
    {q : ℕ} (hq : q.Prime) :
    Nat.card (AddSubgroup.torsionBy A ((q ^ (Nat.card A).factorization q : ℕ) : ℤ)) =
      q ^ (Nat.card A).factorization q := by
  classical
  have _ : Fact q.Prime := ⟨hq⟩
  have _ : Fintype A := Fintype.ofFinite A
  set k := (Nat.card A).factorization q
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow q (Multiplicative A)))
  have hcardP : Nat.card P = q ^ k := by
    rw [Sylow.card_eq_multiplicity]
    have hcard_eq : Nat.card (Multiplicative A) = Nat.card A :=
      Nat.card_congr Multiplicative.ofAdd.symm
    rw [hcard_eq]
  have hmem : ∀ x : A,
      x ∈ AddSubgroup.torsionBy A ((q ^ k : ℕ) : ℤ) ↔ Multiplicative.ofAdd x ∈ P := by
    intro x
    change ((q ^ k : ℕ) : ℤ) • x = 0 ↔ Multiplicative.ofAdd x ∈ P
    rw [natCast_zsmul]
    constructor
    · intro hx
      have hpow : (Multiplicative.ofAdd x) ^ (q ^ k) = 1 := by
        rw [← ofAdd_nsmul, hx, ofAdd_zero]
      have hpg : IsPGroup q (Subgroup.zpowers (Multiplicative.ofAdd x)) := by
        intro y
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp y.2
        refine ⟨k, ?_⟩
        apply Subtype.ext
        rw [Subgroup.coe_pow, Subgroup.coe_one, ← hm, ← zpow_natCast, ← zpow_mul, mul_comm m,
          zpow_mul, zpow_natCast, hpow, one_zpow]
      obtain ⟨Q, hQ⟩ := hpg.exists_le_sylow
      have hQP : Q = P := by
        obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (Multiplicative A) P Q
        rw [Sylow.smul_eq_iff_mem_normalizer]
        intro z
        simp
      rw [hQP] at hQ
      exact hQ (Subgroup.mem_zpowers _)
    · intro hx
      have hpow : (⟨Multiplicative.ofAdd x, hx⟩ : P) ^ (q ^ k) = 1 := by
        rw [← hcardP, Nat.card_eq_fintype_card]
        exact pow_card_eq_one
      have hval := congrArg (fun y : P ↦ Multiplicative.toAdd (y : Multiplicative A)) hpow
      simpa using hval
  have e : AddSubgroup.torsionBy A ((q ^ k : ℕ) : ℤ) ≃ P :=
    { toFun := fun x ↦ ⟨Multiplicative.ofAdd x.1, (hmem x.1).mp x.2⟩
      invFun := fun y ↦ ⟨Multiplicative.toAdd y.1, (hmem (Multiplicative.toAdd y.1)).mpr y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, hcardP]

/-- If a finite abelian group `A` has `#A[q] = q` for a prime `q`, then `A` contains an element of
exact additive order `q ^ v_q(#A)`. -/
private lemma exists_addOrderOf_primePow_of_torsionBy_eq {A : Type*} [AddCommGroup A] [Finite A]
    {q : ℕ} (hq : q.Prime) (hcardq : Nat.card (AddSubgroup.torsionBy A (q : ℤ)) = q) :
    ∃ x : A, addOrderOf x = q ^ (Nat.card A).factorization q := by
  classical
  set k := (Nat.card A).factorization q with hk_def
  set P := AddSubgroup.torsionBy A ((q ^ k : ℕ) : ℤ)
  have hcardP : Nat.card P = q ^ k := natCard_torsionBy_primePow_eq hq
  have hpowP : ∀ x : P, q ^ k • x = 0 := by
    intro x
    apply Subtype.ext
    have hx : ((q ^ k : ℕ) : ℤ) • x.1 = 0 := x.2
    rw [natCast_zsmul] at hx
    exact hx
  have hcardPq : Nat.card (AddSubgroup.torsionBy P (q : ℤ)) = q ^ 1 := by
    have e : AddSubgroup.torsionBy P (q : ℤ) ≃ AddSubgroup.torsionBy A (q : ℤ) :=
      { toFun := fun x ↦ ⟨x.1.1, by
          have hx : (q : ℤ) • x.1 = 0 := x.2
          exact congrArg Subtype.val hx⟩
        invFun := fun y ↦
          ⟨⟨y.1, by
            change ((q ^ k : ℕ) : ℤ) • y.1 = 0
            rcases hk : k with _ | k'
            · exfalso
              have hq_dvd_A : q ∣ Nat.card A := by
                rw [← hcardq]
                exact AddSubgroup.card_addSubgroup_dvd_card _
              have hk_pos : 0 < (Nat.card A).factorization q :=
                hq.factorization_pos_of_dvd Nat.card_pos.ne' hq_dvd_A
              rw [← hk_def, hk] at hk_pos
              exact lt_irrefl 0 hk_pos
            · rw [pow_succ, Nat.cast_mul, mul_zsmul]
              have hy : (q : ℤ) • y.1 = 0 := y.2
              rw [hy, smul_zero]⟩,
          by
            change (q : ℤ) • (⟨y.1, _⟩ : P) = 0
            apply Subtype.ext
            exact y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, pow_one, hcardq]
  obtain ⟨φ⟩ := TauCeti.AddCommGroup.nonempty_addEquiv_pi_zmod_primePow (G := P) hq hpowP
    (by simpa [one_mul] using hcardP) hcardPq
  have _ : NeZero (q ^ k) := ⟨pow_ne_zero k hq.ne_zero⟩
  let g : P := φ.symm (fun _ ↦ (1 : ZMod (q ^ k)))
  refine ⟨g.1, ?_⟩
  have hsub := addOrderOf_injective (AddSubgroup.subtype P) Subtype.val_injective g
  change addOrderOf (g : A) = addOrderOf g at hsub
  rw [hsub, ← φ.addOrderOf_eq g]
  have happly : φ g = fun _ : Fin 1 ↦ (1 : ZMod (q ^ k)) := φ.apply_symm_apply _
  rw [happly]
  have h1 : addOrderOf (fun _ : Fin 1 ↦ (1 : ZMod (q ^ k))) = addOrderOf (1 : ZMod (q ^ k)) := by
    let e1 : (Fin 1 → ZMod (q ^ k)) ≃+ ZMod (q ^ k) := AddEquiv.funUnique (Fin 1) (ZMod (q ^ k))
    rw [← e1.addOrderOf_eq]
    rfl
  rw [h1, ZMod.addOrderOf_one]

/-- Step 4 of Section 2.1 (`main.tex:178`): scaling any curve point `Q ∈ E(𝔽_p)` by the cofactor
`l` produces an `n`-torsion point (`n • (l • Q) = 0`). -/
theorem cofactor_nsmul_mem_torsion {q₁ q₂ l p : ℕ} [Fact p.Prime]
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hl_pos : 0 < l) (h4l : 4 ∣ l)
    (hp_eq : p = q₁ * q₂ * l - 1)
    (Q : (bgnCurve (ZMod p)).toAffine.Point) :
    (q₁ * q₂) • (l • Q) = 0 := by
  have ⟨hp1, hp3⟩ := mod_four_eq_three_of_bgn_params hq₁ hq₂ hl_pos h4l hp_eq
  let _ : (bgnCurve (ZMod p)).IsElliptic := isElliptic_bgnCurve_zmod (by omega)
  have hcard : Nat.card (bgnCurve (ZMod p)).toAffine.Point = q₁ * q₂ * l := by
    rw [card_bgnCurve_point hp3, hp1]
  have hcard_ne : Nat.card (bgnCurve (ZMod p)).toAffine.Point ≠ 0 := by
    rw [hcard]
    exact (Nat.mul_pos (Nat.mul_pos hq₁.pos hq₂.pos) hl_pos).ne'
  have _ : Finite (bgnCurve (ZMod p)).toAffine.Point := Nat.finite_of_card_ne_zero hcard_ne
  rw [← mul_smul, ← hcard]
  exact card_nsmul_eq_zero' (x := Q)

/-- Step 4 of Section 2.1 (`main.tex:178`): for any valid BGN prime parameters
`(q₁, q₂, l, p = q₁ * q₂ * l - 1)`, there exists a curve point `Q ∈ E(𝔽_p)` whose cofactor
multiple `G = l • Q` has exact additive order `n = q₁ * q₂`. -/
theorem exists_cofactor_generator {q₁ q₂ l p : ℕ} [Fact p.Prime]
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq₁2 : q₁ ≠ 2) (hq₂2 : q₂ ≠ 2) (hne : q₁ ≠ q₂)
    (hl_pos : 0 < l) (h4l : 4 ∣ l) (hp_eq : p = q₁ * q₂ * l - 1) :
    ∃ Q : (bgnCurve (ZMod p)).toAffine.Point, addOrderOf (l • Q) = q₁ * q₂ := by
  have ⟨hp1, hp3⟩ := mod_four_eq_three_of_bgn_params hq₁ hq₂ hl_pos h4l hp_eq
  let _ : (bgnCurve (ZMod p)).IsElliptic := isElliptic_bgnCurve_zmod (by omega)
  let A := (bgnCurve (ZMod p)).toAffine.Point
  have hcard : Nat.card A = q₁ * q₂ * l := by
    rw [card_bgnCurve_point hp3, hp1]
  have hcard_ne : Nat.card A ≠ 0 := by
    rw [hcard]
    exact (Nat.mul_pos (Nat.mul_pos hq₁.pos hq₂.pos) hl_pos).ne'
  have _ : Finite A := Nat.finite_of_card_ne_zero hcard_ne
  have hq₁p1 : q₁ ∣ p + 1 := by rw [hp1]; exact dvd_mul_of_dvd_left (dvd_mul_right q₁ q₂) l
  have hq₂p1 : q₂ ∣ p + 1 := by rw [hp1]; exact dvd_mul_of_dvd_left (dvd_mul_left q₂ q₁) l
  have ht₁ := natCard_bgnCurve_torsionBy_prime hp3 hq₁ hq₁2 hq₁p1
  have ht₂ := natCard_bgnCurve_torsionBy_prime hp3 hq₂ hq₂2 hq₂p1
  obtain ⟨Q₁, hQ₁⟩ := exists_addOrderOf_primePow_of_torsionBy_eq hq₁ ht₁
  obtain ⟨Q₂, hQ₂⟩ := exists_addOrderOf_primePow_of_torsionBy_eq hq₂ ht₂
  set k₁ := (Nat.card A).factorization q₁
  set k₂ := (Nat.card A).factorization q₂
  have hq₂_fac_q₁ : q₂.factorization q₁ = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h ↦
      hne ((Nat.prime_dvd_prime_iff_eq hq₁ hq₂).mp h)
  have hq₁_fac_q₂ : q₁.factorization q₂ = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h ↦
      hne.symm ((Nat.prime_dvd_prime_iff_eq hq₂ hq₁).mp h)
  have hk₁ : k₁ = 1 + l.factorization q₁ := by
    simp only [k₁, hcard]
    rw [Nat.factorization_mul (Nat.mul_pos hq₁.pos hq₂.pos).ne' hl_pos.ne',
      Nat.factorization_mul hq₁.ne_zero hq₂.ne_zero]
    simp [hq₁.factorization_self, hq₂_fac_q₁]
  have hk₂ : k₂ = 1 + l.factorization q₂ := by
    simp only [k₂, hcard]
    rw [Nat.factorization_mul (Nat.mul_pos hq₁.pos hq₂.pos).ne' hl_pos.ne',
      Nat.factorization_mul hq₁.ne_zero hq₂.ne_zero]
    simp [hq₂.factorization_self, hq₁_fac_q₂]
  have hlQ₁ : addOrderOf (l • Q₁) = q₁ := by
    rw [addOrderOf_nsmul' Q₁ hl_pos.ne', hQ₁]
    have hgcd : (q₁ ^ k₁).gcd l = q₁ ^ l.factorization q₁ := by
      rw [Nat.gcd_comm]
      have h1 : q₁ ^ l.factorization q₁ ∣ l := Nat.ordProj_dvd l q₁
      have h2 : q₁ ^ l.factorization q₁ ∣ q₁ ^ k₁ := Nat.pow_dvd_pow q₁ (by omega)
      refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd h1 h2)
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hq₁).mp (Nat.gcd_dvd_right l (q₁ ^ k₁))
      rw [hj]
      apply Nat.pow_dvd_pow q₁
      have hjl : q₁ ^ j ∣ l := hj ▸ Nat.gcd_dvd_left l (q₁ ^ k₁)
      exact (hq₁.pow_dvd_iff_le_factorization hl_pos.ne').mp hjl
    rw [hgcd, hk₁, pow_add, pow_one, mul_comm q₁, Nat.mul_div_cancel_left _ (pow_pos hq₁.pos _)]
  have hlQ₂ : addOrderOf (l • Q₂) = q₂ := by
    rw [addOrderOf_nsmul' Q₂ hl_pos.ne', hQ₂]
    have hgcd : (q₂ ^ k₂).gcd l = q₂ ^ l.factorization q₂ := by
      rw [Nat.gcd_comm]
      have h1 : q₂ ^ l.factorization q₂ ∣ l := Nat.ordProj_dvd l q₂
      have h2 : q₂ ^ l.factorization q₂ ∣ q₂ ^ k₂ := Nat.pow_dvd_pow q₂ (by omega)
      refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd h1 h2)
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hq₂).mp (Nat.gcd_dvd_right l (q₂ ^ k₂))
      rw [hj]
      apply Nat.pow_dvd_pow q₂
      have hjl : q₂ ^ j ∣ l := hj ▸ Nat.gcd_dvd_left l (q₂ ^ k₂)
      exact (hq₂.pow_dvd_iff_le_factorization hl_pos.ne').mp hjl
    rw [hgcd, hk₂, pow_add, pow_one, mul_comm q₂, Nat.mul_div_cancel_left _ (pow_pos hq₂.pos _)]
  refine ⟨Q₁ + Q₂, ?_⟩
  rw [smul_add]
  have hcop : (addOrderOf (l • Q₁)).Coprime (addOrderOf (l • Q₂)) := by
    rw [hlQ₁, hlQ₂]
    exact (Nat.coprime_primes hq₁ hq₂).mpr hne
  have hmul := AddCommute.addOrderOf_add_eq_mul_addOrderOf_of_coprime (AddCommute.all _ _) hcop
  rw [hmul, hlQ₁, hlQ₂]

/-- Every `n`-torsion point of `E(𝔽_p)` belongs to the cyclic subgroup generated by any point `G`
of exact order `n = q₁ * q₂`. -/
theorem torsionBy_eq_zmultiples_of_addOrderOf {q₁ q₂ l p : ℕ} [Fact p.Prime]
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq₁2 : q₁ ≠ 2) (hq₂2 : q₂ ≠ 2) (hne : q₁ ≠ q₂)
    (hl_pos : 0 < l) (h4l : 4 ∣ l) (hp_eq : p = q₁ * q₂ * l - 1)
    {G : (bgnCurve (ZMod p)).toAffine.Point} (hG : addOrderOf G = q₁ * q₂) :
    AddSubgroup.torsionBy (bgnCurve (ZMod p)).toAffine.Point ((q₁ * q₂ : ℕ) : ℤ) =
      AddSubgroup.zmultiples G := by
  classical
  have ⟨hp1, hp3⟩ := mod_four_eq_three_of_bgn_params hq₁ hq₂ hl_pos h4l hp_eq
  let _ : (bgnCurve (ZMod p)).IsElliptic := isElliptic_bgnCurve_zmod (by omega)
  let A := (bgnCurve (ZMod p)).toAffine.Point
  have hcard : Nat.card A = q₁ * q₂ * l := by
    rw [card_bgnCurve_point hp3, hp1]
  have hcard_ne : Nat.card A ≠ 0 := by
    rw [hcard]
    exact (Nat.mul_pos (Nat.mul_pos hq₁.pos hq₂.pos) hl_pos).ne'
  have _ : Finite A := Nat.finite_of_card_ne_zero hcard_ne
  have hq₁p1 : q₁ ∣ p + 1 := by rw [hp1]; exact dvd_mul_of_dvd_left (dvd_mul_right q₁ q₂) l
  have hq₂p1 : q₂ ∣ p + 1 := by rw [hp1]; exact dvd_mul_of_dvd_left (dvd_mul_left q₂ q₁) l
  have ht₁ := natCard_bgnCurve_torsionBy_prime hp3 hq₁ hq₁2 hq₁p1
  have ht₂ := natCard_bgnCurve_torsionBy_prime hp3 hq₂ hq₂2 hq₂p1
  have hle : AddSubgroup.zmultiples G ≤ AddSubgroup.torsionBy A ((q₁ * q₂ : ℕ) : ℤ) := by
    rw [AddSubgroup.zmultiples_le]
    change ((q₁ * q₂ : ℕ) : ℤ) • G = 0
    rw [← hG]
    exact_mod_cast addOrderOf_nsmul_eq_zero G
  have hcop : q₁.Coprime q₂ := (Nat.coprime_primes hq₁ hq₂).mpr hne
  let a : ℤ := q₁.gcdA q₂
  let b : ℤ := q₁.gcdB q₂
  have hab : (1 : ℤ) = (q₁ : ℤ) * a + (q₂ : ℤ) * b := by
    have h := Nat.gcd_eq_gcd_ab q₁ q₂
    rw [hcop.gcd_eq_one] at h
    simpa [a, b] using h
  have hcard_n : Nat.card (AddSubgroup.torsionBy A ((q₁ * q₂ : ℕ) : ℤ)) = q₁ * q₂ := by
    let f : AddSubgroup.torsionBy A (q₁ : ℤ) × AddSubgroup.torsionBy A (q₂ : ℤ) →
        AddSubgroup.torsionBy A ((q₁ * q₂ : ℕ) : ℤ) :=
      fun ⟨x, y⟩ ↦ ⟨x.1 + y.1, by
        change ((q₁ * q₂ : ℕ) : ℤ) • (x.1 + y.1) = 0
        have hx : (q₁ : ℤ) • x.1 = 0 := x.2
        have hy : (q₂ : ℤ) • y.1 = 0 := y.2
        rw [Nat.cast_mul, smul_add, mul_comm (q₁ : ℤ) (q₂ : ℤ), mul_zsmul, hx, smul_zero,
          zero_add, mul_comm (q₂ : ℤ) (q₁ : ℤ), mul_zsmul, hy, smul_zero]⟩
    have hf_bij : Function.Bijective f := by
      constructor
      · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hxy
        have hsum : x₁.1 + y₁.1 = x₂.1 + y₂.1 := congrArg Subtype.val hxy
        have hdiff : x₁.1 - x₂.1 = y₂.1 - y₁.1 := by
          rw [sub_eq_sub_iff_add_eq_add, add_comm y₂.1, hsum]
        have hx₁ : (q₁ : ℤ) • x₁.1 = 0 := x₁.2
        have hx₂ : (q₁ : ℤ) • x₂.1 = 0 := x₂.2
        have hy₁ : (q₂ : ℤ) • y₁.1 = 0 := y₁.2
        have hy₂ : (q₂ : ℤ) • y₂.1 = 0 := y₂.2
        have hq1_zero : (q₁ : ℤ) • (x₁.1 - x₂.1) = 0 := by
          rw [smul_sub, hx₁, hx₂, sub_self]
        have hq2_zero : (q₂ : ℤ) • (x₁.1 - x₂.1) = 0 := by
          rw [hdiff, smul_sub, hy₂, hy₁, sub_self]
        have hzero : x₁.1 - x₂.1 = 0 := by
          calc x₁.1 - x₂.1 = (1 : ℤ) • (x₁.1 - x₂.1) := (one_zsmul _).symm
            _ = ((q₁ : ℤ) * a + (q₂ : ℤ) * b) • (x₁.1 - x₂.1) := by rw [← hab]
            _ = a • ((q₁ : ℤ) • (x₁.1 - x₂.1)) + b • ((q₂ : ℤ) • (x₁.1 - x₂.1)) := by
                rw [add_smul, mul_comm (q₁ : ℤ), mul_zsmul, mul_comm (q₂ : ℤ), mul_zsmul]
            _ = 0 := by rw [hq1_zero, hq2_zero, smul_zero, smul_zero, add_zero]
        have hx : x₁ = x₂ := Subtype.ext (sub_eq_zero.mp hzero)
        have hy : y₁ = y₂ := Subtype.ext (sub_eq_zero.mp (hdiff ▸ hzero)).symm
        exact Prod.ext hx hy
      · intro z
        have hz : ((q₁ * q₂ : ℕ) : ℤ) • z.1 = 0 := z.2
        refine ⟨⟨⟨((q₂ : ℤ) * b) • z.1, ?_⟩, ⟨((q₁ : ℤ) * a) • z.1, ?_⟩⟩, ?_⟩
        · change (q₁ : ℤ) • (((q₂ : ℤ) * b) • z.1) = 0
          rw [← mul_zsmul]
          have : (q₁ : ℤ) * ((q₂ : ℤ) * b) = b * ((q₁ * q₂ : ℕ) : ℤ) := by push_cast; ring
          rw [this, mul_zsmul, hz, smul_zero]
        · change (q₂ : ℤ) • (((q₁ : ℤ) * a) • z.1) = 0
          rw [← mul_zsmul]
          have : (q₂ : ℤ) * ((q₁ : ℤ) * a) = a * ((q₁ * q₂ : ℕ) : ℤ) := by push_cast; ring
          rw [this, mul_zsmul, hz, smul_zero]
        · apply Subtype.ext
          change ((q₂ : ℤ) * b) • z.1 + ((q₁ : ℤ) * a) • z.1 = z.1
          rw [← add_smul, add_comm, ← hab, one_zsmul]
    rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_prod, ht₁, ht₂]
  have hcard_G : Nat.card (AddSubgroup.zmultiples G) = q₁ * q₂ := by
    rw [Nat.card_zmultiples, hG]
  have hcard_eq : Nat.card (AddSubgroup.zmultiples G) =
      Nat.card (AddSubgroup.torsionBy A ((q₁ * q₂ : ℕ) : ℤ)) := by
    rw [hcard_G, hcard_n]
  exact (AddSubgroup.eq_of_le_of_card_ge hle hcard_eq.ge).symm

end Papers.arxiv_2607_28700
