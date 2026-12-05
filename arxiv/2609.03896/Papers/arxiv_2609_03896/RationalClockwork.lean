
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael T. M. Emmerich, "The Prime
   Clockwork: A Dynamic Representation of Modular and Multiplicative Arithmetic",
   arXiv:2609.03896, https://arxiv.org/abs/2609.03896v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Order.Star.Rat
public import Papers.arxiv_2609_03896.UniqueFactorization

/-!
# Signed Valuation Vectors and Rational Clock Motion

This module formalizes Section 4 ("From integers to rational numbers") of Michael T. M. Emmerich,
*The Prime Clockwork: A Dynamic Representation of Modular and Multiplicative Arithmetic*
(`arXiv:2609.03896v1`).

## Main declarations

- `PosNat`, `PosRat`: subtypes `{n : ℕ // 0 < n}` and `{q : ℚ // 0 < q}`.
- `posPairRel`, `pairValuationVector`: equivalence relation `a * d = b * c` on positive-integer
  pairs and signed valuation vector `V([a, b]) = V(a) - V(b)` (`eq:rational-pair-vector`).
- `pairValuationVector_eq_of_rel`, `posPairRel_of_pairValuationVector_eq`,
  `exists_posPair_pairValuationVector_eq`: well-definedness, additive injectivity, and Jordan-split
  surjectivity (`eq:rational-clock-bijection`).
- `ratValuationVector`, `ratValuationVector_mul`, `ratValuationVector_inv`, `ratReconstruction`:
  signed prime-exponent coordinates on `PosRat`, multiplicativity `V(x * y) = V(x) + V(y)`,
  inversion `V(x⁻¹) = -V(x)`, and reconstruction `x = ∏_p p^{ν_p(x)}` (`eq:reconstruction`,
  `eq:linear`).
- `posRatAddEquivValuationVector`: the group isomorphism `Additive PosRat ≃+ (Nat.Primes →₀ ℤ)`
  (`eq:rational-clock-bijection`).
- `rationalResidue`, `rationalStepPerm`, `rationalResidue_add`,
  `ratValuationVector_neg_iff_den_dvd`: rational seconds residues `R_p(a/b) = a * b⁻¹ (mod p)`,
  rational-step permutations `T_{p, q}`, local additivity `R_p(x + y) = R_p(x) + R_p(y)`, and the
  obstruction `ν_p(x) < 0 ↔ p ∣ den(x)` (`eq:rational-step`, `eq:rational-residue`,
  `eq:negative-missing`).

## Source correspondence

- Equations `(28)`–`(34)`: `eq:rational-pair-vector`, `eq:rational-clock-bijection`,
  `eq:rational-step`, `eq:rational-residue`, `eq:negative-missing`, `eq:reconstruction`,
  `eq:linear`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_03896

/-- Positive natural numbers `ℕ_{>0}`. -/
abbrev PosNat : Type :=
  {n : ℕ // 0 < n}

/-- Positive rational numbers `ℚ_{>0}`. -/
def PosRat : Type :=
  {q : ℚ // 0 < q}

instance : CoeOut PosRat ℚ :=
  ⟨Subtype.val⟩

/-- Multiplicative identity `1` on positive rationals `PosRat`. -/
scoped instance : One PosRat :=
  ⟨⟨1, zero_lt_one⟩⟩

/-- Multiplication on positive rationals `PosRat`. -/
scoped instance : Mul PosRat :=
  ⟨fun x y ↦ ⟨x.1 * y.1, mul_pos x.2 y.2⟩⟩

/-- Multiplicative inverse on positive rationals `PosRat`. -/
scoped instance : Inv PosRat :=
  ⟨fun x ↦ ⟨x.1⁻¹, inv_pos.mpr x.2⟩⟩

/-- Division on positive rationals `PosRat`. -/
scoped instance : Div PosRat :=
  ⟨fun x y ↦ ⟨x.1 / y.1, div_pos x.2 y.2⟩⟩

/-- Commutative group structure on positive rationals `PosRat`. -/
scoped instance : CommGroup PosRat where
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  npow n a := ⟨a.1 ^ n, pow_pos a.2 n⟩
  npow_zero a := Subtype.ext (pow_zero a.1)
  npow_succ n a := Subtype.ext (pow_succ a.1 n)
  inv_mul_cancel a := Subtype.ext (inv_mul_cancel₀ a.2.ne')
  mul_comm a b := Subtype.ext (mul_comm a.1 b.1)

@[simp]
theorem PosRat.coe_one : ((1 : PosRat) : ℚ) = 1 :=
  rfl

@[simp]
theorem PosRat.coe_mul (x y : PosRat) : ((x * y : PosRat) : ℚ) = (x : ℚ) * (y : ℚ) :=
  rfl

@[simp]
theorem PosRat.coe_inv (x : PosRat) : ((x⁻¹ : PosRat) : ℚ) = (x : ℚ)⁻¹ :=
  rfl

/-- Equivalence relation `(a, b) ~ (c, d) ↔ a * d = b * c` on pairs of positive integers
(L795-798). -/
def posPairRel (u v : PosNat × PosNat) : Prop :=
  u.1.1 * v.2.1 = v.1.1 * u.2.1

/-- Lift a nonnegative integer valuation vector `Nat.Primes →₀ ℕ` to `Nat.Primes →₀ ℤ`. -/
noncomputable def natVecToIntVec (v : Nat.Primes →₀ ℕ) : Nat.Primes →₀ ℤ :=
  v.mapRange Int.ofNat rfl

@[simp]
theorem natVecToIntVec_apply (v : Nat.Primes →₀ ℕ) (p : Nat.Primes) :
    natVecToIntVec v p = (v p : ℤ) :=
  rfl

@[simp]
theorem natVecToIntVec_zero : natVecToIntVec 0 = 0 := by
  ext p
  simp

theorem natVecToIntVec_add (u v : Nat.Primes →₀ ℕ) :
    natVecToIntVec (u + v) = natVecToIntVec u + natVecToIntVec v := by
  ext p
  simp

theorem natVecToIntVec_injective : Function.Injective natVecToIntVec := by
  intro u v h
  ext p
  have hp := congrFun (congrArg DFunLike.coe h) p
  exact Int.ofNat.inj hp

/-- Signed valuation vector `V([a, b]) = V(a) - V(b)` of a pair of positive integers
(`eq:rational-pair-vector`). -/
noncomputable def pairValuationVector (u : PosNat × PosNat) : Nat.Primes →₀ ℤ :=
  natVecToIntVec (valuationVector u.1.1) - natVecToIntVec (valuationVector u.2.1)

theorem pairValuationVector_def (u : PosNat × PosNat) :
    pairValuationVector u =
      natVecToIntVec (valuationVector u.1.1) - natVecToIntVec (valuationVector u.2.1) :=
  rfl

/-- Well-definedness of `pairValuationVector` under `(a, b) ~ (c, d)` (L804-808). -/
theorem pairValuationVector_eq_of_rel {u v : PosNat × PosNat} (h : posPairRel u v) :
    pairValuationVector u = pairValuationVector v := by
  have had : valuationVector (u.1.1 * v.2.1) = valuationVector (v.1.1 * u.2.1) :=
    congrArg valuationVector h
  rw [valuationVector_mul u.1.2 v.2.2, valuationVector_mul v.1.2 u.2.2] at had
  have had_z := congrArg natVecToIntVec had
  rw [natVecToIntVec_add, natVecToIntVec_add] at had_z
  simp only [pairValuationVector_def, sub_eq_sub_iff_add_eq_add]
  exact had_z

/-- Additive injectivity of `pairValuationVector` (`V([a, b]) = V([c, d]) → a * d = b * c`,
L810-822). -/
theorem posPairRel_of_pairValuationVector_eq {u v : PosNat × PosNat}
    (h : pairValuationVector u = pairValuationVector v) : posPairRel u v := by
  simp only [pairValuationVector_def, sub_eq_sub_iff_add_eq_add] at h
  rw [← natVecToIntVec_add, ← natVecToIntVec_add] at h
  have hnat : valuationVector u.1.1 + valuationVector v.2.1 =
      valuationVector v.1.1 + valuationVector u.2.1 :=
    natVecToIntVec_injective h
  rw [← valuationVector_mul u.1.2 v.2.2, ← valuationVector_mul v.1.2 u.2.2] at hnat
  exact valuationVector_injective (Nat.mul_pos u.1.2 v.2.2) (Nat.mul_pos v.1.2 u.2.2) hnat

/-- Surjectivity of `pairValuationVector` via Jordan decomposition `z = z⁺ - z⁻` (L824-829). -/
theorem exists_posPair_pairValuationVector_eq (z : Nat.Primes →₀ ℤ) :
    ∃ u : PosNat × PosNat, pairValuationVector u = z := by
  let zPos : Nat.Primes →₀ ℕ := z.mapRange Int.toNat rfl
  let zNeg : Nat.Primes →₀ ℕ := (-z).mapRange Int.toNat rfl
  let a : PosNat := ⟨synthesizeNat zPos, synthesizeNat_pos zPos⟩
  let b : PosNat := ⟨synthesizeNat zNeg, synthesizeNat_pos zNeg⟩
  refine ⟨(a, b), ?_⟩
  ext p
  dsimp only [pairValuationVector, a, b]
  simp only [Finsupp.sub_apply, natVecToIntVec_apply, valuationVector_synthesizeNat]
  dsimp only [zPos, zNeg]
  simp only [Finsupp.mapRange_apply, Finsupp.neg_apply]
  omega

/-- The signed prime-valuation vector `V(x) : Nat.Primes →₀ ℤ` of a positive rational `x`
(`eq:reconstruction`). -/
noncomputable def ratValuationVector (x : PosRat) : Nat.Primes →₀ ℤ :=
  natVecToIntVec (valuationVector x.1.num.natAbs) - natVecToIntVec (valuationVector x.1.den)

theorem ratValuationVector_def (x : PosRat) :
    ratValuationVector x =
      natVecToIntVec (valuationVector x.1.num.natAbs) - natVecToIntVec (valuationVector x.1.den) :=
  rfl

/-- Positivity of `x.1.num.natAbs` for `x : PosRat`. -/
theorem PosRat.num_natAbs_pos (x : PosRat) : 0 < x.1.num.natAbs := by
  have hnum : 0 < x.1.num := Rat.num_pos.mpr x.2
  omega

/-- Connection between `ratValuationVector x` and `pairValuationVector (a, b)` whenever
`x = a / b` with `a, b > 0`. -/
theorem ratValuationVector_eq_pairValuationVector {x : PosRat} {a b : PosNat}
    (hx : (x.1 : ℚ) = (a.1 : ℚ) / (b.1 : ℚ)) :
    ratValuationVector x = pairValuationVector (a, b) := by
  have hb_ne : (b.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.2.ne'
  have h1 : (x.1 : ℚ) * (x.1.den : ℚ) = (x.1.num : ℚ) := Rat.mul_den_eq_num x.1
  have h2 : (x.1 : ℚ) * (b.1 : ℚ) = (a.1 : ℚ) := (eq_div_iff hb_ne).mp hx
  have hq : (x.1.num : ℚ) * (b.1 : ℚ) = (a.1 : ℚ) * (x.1.den : ℚ) := by
    calc (x.1.num : ℚ) * (b.1 : ℚ)
      _ = ((x.1 : ℚ) * (x.1.den : ℚ)) * (b.1 : ℚ) := by rw [h1]
      _ = ((x.1 : ℚ) * (b.1 : ℚ)) * (x.1.den : ℚ) := by ring
      _ = (a.1 : ℚ) * (x.1.den : ℚ) := by rw [h2]
  have hq' : ((x.1.num * (b.1 : ℤ) : ℤ) : ℚ) = (((a.1 : ℤ) * (x.1.den : ℤ) : ℤ) : ℚ) := by
    push_cast
    exact hq
  have hint : x.1.num * (b.1 : ℤ) = (a.1 : ℤ) * (x.1.den : ℤ) := Int.cast_injective hq'
  have habs : (x.1.num * (b.1 : ℤ)).natAbs = ((a.1 : ℤ) * (x.1.den : ℤ)).natAbs :=
    congrArg Int.natAbs hint
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at habs
  exact pairValuationVector_eq_of_rel
    (u := (⟨x.1.num.natAbs, x.num_natAbs_pos⟩, ⟨x.1.den, x.1.den_pos⟩))
    (v := (a, b)) habs

@[simp]
theorem ratValuationVector_one : ratValuationVector 1 = 0 := by
  ext p
  simp [ratValuationVector_def]

/-- Equation `(34)` (`eq:linear`): `V(x * y) = V(x) + V(y)` for positive rationals `x, y`. -/
theorem ratValuationVector_mul (x y : PosRat) :
    ratValuationVector (x * y) = ratValuationVector x + ratValuationVector y := by
  let a : PosNat := ⟨x.1.num.natAbs * y.1.num.natAbs,
    Nat.mul_pos x.num_natAbs_pos y.num_natAbs_pos⟩
  let b : PosNat := ⟨x.1.den * y.1.den, Nat.mul_pos x.1.den_pos y.1.den_pos⟩
  have hxnum : ((x.1.num.natAbs : ℕ) : ℚ) = (x.1.num : ℚ) := by
    rw [Nat.cast_natAbs, abs_of_pos (Rat.num_pos.mpr x.2)]
  have hynum : ((y.1.num.natAbs : ℕ) : ℚ) = (y.1.num : ℚ) := by
    rw [Nat.cast_natAbs, abs_of_pos (Rat.num_pos.mpr y.2)]
  have hxy : ((x * y : PosRat).1 : ℚ) = (a.1 : ℚ) / (b.1 : ℚ) := by
    simp only [PosRat.coe_mul, a, b, Nat.cast_mul, hxnum, hynum]
    conv_lhs => rw [← Rat.num_div_den x.1, ← Rat.num_div_den y.1]
    ring
  rw [ratValuationVector_eq_pairValuationVector hxy]
  simp only [pairValuationVector_def, ratValuationVector_def, a, b,
    valuationVector_mul x.num_natAbs_pos y.num_natAbs_pos,
    valuationVector_mul x.1.den_pos y.1.den_pos, natVecToIntVec_add]
  abel

/-- Equation `(34)` (`eq:linear`): `V(x⁻¹) = -V(x)` for a positive rational `x`. -/
theorem ratValuationVector_inv (x : PosRat) :
    ratValuationVector x⁻¹ = -ratValuationVector x := by
  have h := ratValuationVector_mul x x⁻¹
  rw [mul_inv_cancel, ratValuationVector_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- Equation `(33)` (`eq:reconstruction`): unique prime-power reconstruction
`x = ∏_p p^{ν_p(x)}` for every positive rational `x`. -/
theorem ratReconstruction (x : PosRat) :
    (x.1 : ℚ) = (ratValuationVector x).prod (fun p e ↦ ((p : ℕ) : ℚ) ^ e) := by
  have hnum_eq : ((x.1.num.natAbs : ℕ) : ℚ) = (x.1.num : ℚ) := by
    rw [Nat.cast_natAbs, abs_of_pos (Rat.num_pos.mpr x.2)]
  have hsyn_num : ((synthesizeNat (valuationVector x.1.num.natAbs) : ℕ) : ℚ) = (x.1.num : ℚ) := by
    rw [synthesizeNat_valuationVector x.num_natAbs_pos, hnum_eq]
  have hsyn_den : ((synthesizeNat (valuationVector x.1.den) : ℕ) : ℚ) = (x.1.den : ℚ) := by
    rw [synthesizeNat_valuationVector x.1.den_pos]
  let u := natVecToIntVec (valuationVector x.1.num.natAbs)
  let v := natVecToIntVec (valuationVector x.1.den)
  have hu_prod : u.prod (fun p e ↦ ((p : ℕ) : ℚ) ^ e) =
      ((synthesizeNat (valuationVector x.1.num.natAbs) : ℕ) : ℚ) := by
    rw [synthesizeNat_def, Finsupp.prod, Finsupp.prod, Nat.cast_prod]
    have hsupp : u.support = (valuationVector x.1.num.natAbs).support := by
      ext p
      simp [u]
    rw [hsupp]
    refine Finset.prod_congr rfl (fun p _ ↦ ?_)
    simp [u]
  have hv_prod : v.prod (fun p e ↦ ((p : ℕ) : ℚ) ^ e) =
      ((synthesizeNat (valuationVector x.1.den) : ℕ) : ℚ) := by
    rw [synthesizeNat_def, Finsupp.prod, Finsupp.prod, Nat.cast_prod]
    have hsupp : v.support = (valuationVector x.1.den).support := by
      ext p
      simp [v]
    rw [hsupp]
    refine Finset.prod_congr rfl (fun p _ ↦ ?_)
    simp [v]
  have huv_prod : (u - v).prod (fun p e ↦ ((p : ℕ) : ℚ) ^ e) *
      v.prod (fun p e ↦ ((p : ℕ) : ℚ) ^ e) =
      u.prod (fun p e ↦ ((p : ℕ) : ℚ) ^ e) := by
    have hsum : u - v + v = u := sub_add_cancel u v
    conv_rhs => rw [← hsum]
    exact (Finsupp.prod_add_index' (fun _ ↦ zpow_zero _)
      (fun p m n ↦ zpow_add₀ (Nat.cast_ne_zero.mpr p.2.ne_zero) m n)).symm
  have hv_ne : v.prod (fun p e ↦ ((p : ℕ) : ℚ) ^ e) ≠ 0 := by
    rw [hv_prod, hsyn_den]
    exact Nat.cast_ne_zero.mpr x.1.den_nz
  rw [ratValuationVector_def]
  rw [← eq_div_iff hv_ne] at huv_prod
  exact (Rat.num_div_den x.1).symm.trans
    (by rw [← hsyn_num, ← hsyn_den, ← hu_prod, ← hv_prod, ← huv_prod])

/-- Equation `(29)` (`eq:rational-clock-bijection`): the group isomorphism
`Additive PosRat ≃+ (Nat.Primes →₀ ℤ)` (`ℚ_{>0}^× ≅ ⨁_p ℤ`). -/
noncomputable def posRatAddEquivValuationVector : Additive PosRat ≃+ (Nat.Primes →₀ ℤ) :=
  AddEquiv.ofBijective
    ({ toFun := fun x ↦ ratValuationVector (Additive.toMul x)
       map_zero' := ratValuationVector_one
       map_add' := fun x y ↦ ratValuationVector_mul (Additive.toMul x)
         (Additive.toMul y) } : Additive PosRat →+ (Nat.Primes →₀ ℤ))
    ⟨by
      intro x y h
      change ratValuationVector (Additive.toMul x) = ratValuationVector (Additive.toMul y) at h
      have hx := ratReconstruction (Additive.toMul x)
      have hy := ratReconstruction (Additive.toMul y)
      rw [h, ← hy] at hx
      exact Additive.toMul.injective (Subtype.ext hx),
     by
      intro z
      obtain ⟨⟨a, b⟩, hab⟩ := exists_posPair_pairValuationVector_eq z
      let x : PosRat := ⟨(a.1 : ℚ) / (b.1 : ℚ),
        div_pos (Nat.cast_pos.mpr a.2) (Nat.cast_pos.mpr b.2)⟩
      refine ⟨Additive.ofMul x, ?_⟩
      change ratValuationVector x = z
      rw [ratValuationVector_eq_pairValuationVector (x := x) (a := a) (b := b) rfl, hab]⟩

/-- Backward unit tick `x ↦ x - 1` on the cyclic `p`-seconds clock (L844). -/
def zmodClockBackwardTick (p : ℕ) (x : ZMod p) : ZMod p :=
  x - 1

/-- Rational seconds residue `R_p(a/b) = a * b⁻¹ (mod p)` (`eq:rational-residue`). -/
def rationalResidue (p : ℕ) (q : ℚ) : ZMod p :=
  (q.num : ZMod p) * (q.den : ZMod p)⁻¹

theorem rationalResidue_def (p : ℕ) (q : ℚ) :
    rationalResidue p q = (q.num : ZMod p) * (q.den : ZMod p)⁻¹ :=
  rfl

/-- Rational-step permutation `T_{p, q}(x) = x + a * b⁻¹ (mod p)` on the cyclic `p`-clock
(`eq:rational-step`). -/
def rationalStepPerm (p : ℕ) (q : ℚ) : Equiv.Perm (ZMod p) :=
  Equiv.addRight (rationalResidue p q)

@[simp]
theorem rationalStepPerm_apply (p : ℕ) (q : ℚ) (x : ZMod p) :
    rationalStepPerm p q x = x + rationalResidue p q :=
  rfl

/-- Helper: for prime `p`, `(n : ZMod p) ≠ 0` when `¬ p ∣ n`. -/
private theorem natCast_zmod_ne_zero_of_not_dvd {p n : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ n) :
    (n : ZMod p) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rwa [ne_eq, ZMod.natCast_eq_zero_iff]

/-- Local additivity `R_p(x + y) = R_p(x) + R_p(y)` on any prime clock `p` where both
denominators are prime to `p` (L871-873). -/
theorem rationalResidue_add {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : ¬ p ∣ x.den) (hy : ¬ p ∣ y.den) :
    ¬ p ∣ (x + y).den ∧ rationalResidue p (x + y) = rationalResidue p x + rationalResidue p y := by
  have : Fact p.Prime := ⟨hp⟩
  have hx_ne : (x.den : ZMod p) ≠ 0 := natCast_zmod_ne_zero_of_not_dvd hp hx
  have hy_ne : (y.den : ZMod p) ≠ 0 := natCast_zmod_ne_zero_of_not_dvd hp hy
  have hdvd_mul : (x + y).den ∣ x.den * y.den := Rat.add_den_dvd x y
  have hxy_ndvd : ¬ p ∣ (x + y).den := fun h ↦
    (hp.dvd_mul.mp (dvd_trans h hdvd_mul)).elim hx hy
  have hxy_ne : ((x + y).den : ZMod p) ≠ 0 := natCast_zmod_ne_zero_of_not_dvd hp hxy_ndvd
  refine ⟨hxy_ndvd, ?_⟩
  have hq : ((x + y).num : ℚ) * (x.den : ℚ) * (y.den : ℚ) =
      (x.num * (y.den : ℤ) + y.num * (x.den : ℤ)) * ((x + y).den : ℚ) := by
    have h1 : (x + y : ℚ) * ((x + y).den : ℚ) * (x.den : ℚ) * (y.den : ℚ) =
        (x * (x.den : ℚ) * (y.den : ℚ) + y * (y.den : ℚ) * (x.den : ℚ)) * ((x + y).den : ℚ) := by
      ring
    rwa [Rat.mul_den_eq_num, Rat.mul_den_eq_num, Rat.mul_den_eq_num] at h1
  have hint : (x + y).num * (x.den : ℤ) * (y.den : ℤ) =
      (x.num * (y.den : ℤ) + y.num * (x.den : ℤ)) * ((x + y).den : ℤ) := by
    exact_mod_cast hq
  have hz : (((x + y).num : ZMod p) * (x.den : ZMod p) * (y.den : ZMod p)) =
      ((x.num : ZMod p) * (y.den : ZMod p) + (y.num : ZMod p) * (x.den : ZMod p)) *
        ((x + y).den : ZMod p) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) hint
  have hx_inv : (x.den : ZMod p)⁻¹ * (x.den : ZMod p) = 1 := by
    rw [mul_comm]
    exact ZMod.coe_mul_inv_eq_one x.den (hp.coprime_iff_not_dvd.mpr hx).symm
  have hy_inv : (y.den : ZMod p)⁻¹ * (y.den : ZMod p) = 1 := by
    rw [mul_comm]
    exact ZMod.coe_mul_inv_eq_one y.den (hp.coprime_iff_not_dvd.mpr hy).symm
  have hxy_inv : ((x + y).den : ZMod p)⁻¹ * ((x + y).den : ZMod p) = 1 := by
    rw [mul_comm]
    exact ZMod.coe_mul_inv_eq_one (x + y).den (hp.coprime_iff_not_dvd.mpr hxy_ndvd).symm
  have hz' := congrArg (fun t : ZMod p ↦
    t * (((x + y).den : ZMod p)⁻¹ * (x.den : ZMod p)⁻¹ * (y.den : ZMod p)⁻¹)) hz
  simp only [rationalResidue_def]
  calc ((x + y).num : ZMod p) * ((x + y).den : ZMod p)⁻¹
    _ = ((x + y).num : ZMod p) * ((x + y).den : ZMod p)⁻¹ *
          ((x.den : ZMod p)⁻¹ * (x.den : ZMod p)) *
          ((y.den : ZMod p)⁻¹ * (y.den : ZMod p)) := by
          rw [hx_inv, hy_inv, mul_one, mul_one]
    _ = ((x + y).num : ZMod p) * (x.den : ZMod p) * (y.den : ZMod p) *
          (((x + y).den : ZMod p)⁻¹ * (x.den : ZMod p)⁻¹ * (y.den : ZMod p)⁻¹) := by ring
    _ = ((x.num : ZMod p) * (y.den : ZMod p) + (y.num : ZMod p) * (x.den : ZMod p)) *
          ((x + y).den : ZMod p) *
          (((x + y).den : ZMod p)⁻¹ * (x.den : ZMod p)⁻¹ * (y.den : ZMod p)⁻¹) := hz'
    _ = (x.num : ZMod p) * (x.den : ZMod p)⁻¹ *
          ((y.den : ZMod p)⁻¹ * (y.den : ZMod p)) *
          (((x + y).den : ZMod p)⁻¹ * ((x + y).den : ZMod p)) +
        (y.num : ZMod p) * (y.den : ZMod p)⁻¹ *
          ((x.den : ZMod p)⁻¹ * (x.den : ZMod p)) *
          (((x + y).den : ZMod p)⁻¹ * ((x + y).den : ZMod p)) := by ring
    _ = (x.num : ZMod p) * (x.den : ZMod p)⁻¹ + (y.num : ZMod p) * (y.den : ZMod p)⁻¹ := by
          rw [hx_inv, hy_inv, hxy_inv]
          ring

/-- Equation `(32)` (`eq:negative-missing`): for a positive rational `x` and prime `p`,
`V(x) p < 0` if and only if `p ∣ x.den` (the exact obstruction to a finite `p`-residue). -/
theorem ratValuationVector_neg_iff_den_dvd (x : PosRat) (p : Nat.Primes) :
    ratValuationVector x p < 0 ↔ p.1 ∣ x.1.den := by
  simp only [ratValuationVector_def, Finsupp.sub_apply, natVecToIntVec_apply,
    valuationVector_apply]
  constructor
  · intro hlt
    have hpos : 0 < x.1.den.factorization p.1 := by omega
    exact Nat.dvd_of_factorization_pos hpos.ne'
  · intro hdvd
    have hden_pos : 0 < x.1.den.factorization p.1 :=
      p.2.factorization_pos_of_dvd x.1.den_nz hdvd
    have hndvd_num : ¬ p.1 ∣ x.1.num.natAbs := by
      intro hnum_dvd
      have hcop := x.1.reduced
      have hdvd_gcd : p.1 ∣ Nat.gcd x.1.num.natAbs x.1.den := Nat.dvd_gcd hnum_dvd hdvd
      rw [hcop] at hdvd_gcd
      exact p.2.not_dvd_one hdvd_gcd
    have hnum_zero : x.1.num.natAbs.factorization p.1 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hndvd_num
    omega

end Papers.arxiv_2609_03896
