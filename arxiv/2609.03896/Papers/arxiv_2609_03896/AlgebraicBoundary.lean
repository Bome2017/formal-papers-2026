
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

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2609_03896.RationalClockwork

/-!
# Rational Valuation Levels and Natural Algebraic Boundary

This module formalizes Section 5 ("Algebraic numbers": `Rational valuation levels` and
`sec:natural-boundary`) of Michael T. M. Emmerich, *The Prime Clockwork: A Dynamic Representation
of Modular and Multiplicative Arithmetic* (`arXiv:2609.03896v1`).

## Main declarations

- `rationalPowProd`: evaluation map `q ↦ ∏_p p^{q_p}` from `Nat.Primes →₀ ℚ` to `ℝ_{>0}`.
- `RationalValuationReach`: the multiplicative subgroup `𝒢 = Set.range rationalPowProd ⊂ ℝ_{>0}`
  of positive real numbers with finite-support rational prime exponents (`eq:G`).
- `rationalPowProd_injective`: uniqueness of the rational exponent vector `V_ℚ(x)`.
- `realRatValuation`, `realRatValuation_mul`, `realRatValuation_rpow`: the coordinate map
  `V_ℚ : 𝒢 → (Nat.Primes →₀ ℚ)` satisfying `V_ℚ(x * y) = V_ℚ(x) + V_ℚ(y)` and
  `V_ℚ(x^r) = r • V_ℚ(x)` (`eq:fractional-linear`).
- `mem_RationalValuationReach_iff`: for `x > 0`, `x ∈ 𝒢 ↔ ∃ N ≥ 1, x^N ∈ ℚ_{>0}`, together
  with uniqueness of the rational exponent vector (`prop:Gcharacterization`,
  `eq:Gcharacterization`).
- `sqrt_two_mem_RationalValuationReach`, `rpow_twelve_third_mem_RationalValuationReach`,
  `sqrt_three_fifths_mem_RationalValuationReach`: concrete examples `√2`, `12^{1/3}`, `√(3/5)`
  in `𝒢` (L975-983).
- `one_add_sqrt_two_not_mem_RationalValuationReach`,
  `goldenRatio_not_mem_RationalValuationReach`: neither `1 + √2` nor the golden ratio
  `φ = (1 + √5) / 2` belongs to `𝒢` (`sec:natural-boundary`, Proposition at L1008-1014).

## Source correspondence

- Equations `(35)`–`(37)`: `eq:G`, `eq:fractional-linear`, `eq:Gcharacterization`.
- Proposition `prop:Gcharacterization` (`prime_clockwork_arxiv_v33__4_.tex:960-968`).
- Proposition (`prime_clockwork_arxiv_v33__4_.tex:1008-1014`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_03896

/-- Evaluation `q ↦ ∏_p p^{q_p}` sending a finite-support rational prime-exponent vector to a
positive real number (`eq:G`). -/
noncomputable def rationalPowProd (q : Nat.Primes →₀ ℚ) : ℝ :=
  q.prod (fun p e ↦ (p.1 : ℝ) ^ (e : ℝ))

theorem rationalPowProd_def (q : Nat.Primes →₀ ℚ) :
    rationalPowProd q = q.prod (fun p e ↦ (p.1 : ℝ) ^ (e : ℝ)) :=
  rfl

/-- Positivity of `rationalPowProd q`. -/
theorem rationalPowProd_pos (q : Nat.Primes →₀ ℚ) : 0 < rationalPowProd q := by
  rw [rationalPowProd_def, Finsupp.prod]
  exact Finset.prod_pos (fun p _ ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr p.2.pos) _)

@[simp]
theorem rationalPowProd_zero : rationalPowProd 0 = 1 := by
  simp [rationalPowProd]

/-- Additivity of exponents: `rationalPowProd (u + v) = rationalPowProd u * rationalPowProd v`. -/
theorem rationalPowProd_add (u v : Nat.Primes →₀ ℚ) :
    rationalPowProd (u + v) = rationalPowProd u * rationalPowProd v := by
  rw [rationalPowProd_def, rationalPowProd_def, rationalPowProd_def]
  exact Finsupp.prod_add_index' (fun _ ↦ by simp [Real.rpow_zero])
    (fun p b₁ b₂ ↦ by rw [Rat.cast_add, Real.rpow_add (Nat.cast_pos.mpr p.2.pos)])

/-- Negation of exponents: `rationalPowProd (-u) = (rationalPowProd u)⁻¹`. -/
theorem rationalPowProd_neg (u : Nat.Primes →₀ ℚ) :
    rationalPowProd (-u) = (rationalPowProd u)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← rationalPowProd_add, neg_add_cancel, rationalPowProd_zero]

/-- Rational scalar multiplication: `rationalPowProd (r • u) = (rationalPowProd u) ^ (r : ℝ)`. -/
theorem rationalPowProd_smul (r : ℚ) (u : Nat.Primes →₀ ℚ) :
    rationalPowProd (r • u) = (rationalPowProd u) ^ (r : ℝ) := by
  induction u using Finsupp.induction with
  | zero =>
    simp [Real.one_rpow]
  | single_add p e w hp _ ih =>
    rw [smul_add, rationalPowProd_add, rationalPowProd_add,
      Real.mul_rpow (rationalPowProd_pos _).le (rationalPowProd_pos w).le, ih,
      Finsupp.smul_single, smul_eq_mul, rationalPowProd_def, rationalPowProd_def,
      Finsupp.prod_single_index (by simp [Real.rpow_zero]),
      Rat.cast_mul, mul_comm (r : ℝ), Real.rpow_mul (Nat.cast_nonneg p.1) (e : ℝ) (r : ℝ)]
    simp [rationalPowProd_def, Real.rpow_zero]

/-- Lift an integer valuation vector `Nat.Primes →₀ ℤ` to `Nat.Primes →₀ ℚ`. -/
noncomputable def intVecToRatVec (z : Nat.Primes →₀ ℤ) : Nat.Primes →₀ ℚ :=
  z.mapRange Int.cast rfl

@[simp]
theorem intVecToRatVec_apply (z : Nat.Primes →₀ ℤ) (p : Nat.Primes) :
    intVecToRatVec z p = (z p : ℚ) :=
  rfl

/-- Agreement of `rationalPowProd (intVecToRatVec z)` with the rational reconstruction of `z`. -/
theorem rationalPowProd_intVecToRatVec (z : Nat.Primes →₀ ℤ) :
    rationalPowProd (intVecToRatVec z) =
      ((z.prod (fun p e ↦ (p.1 : ℚ) ^ e) : ℚ) : ℝ) := by
  rw [rationalPowProd_def, Finsupp.prod, Finsupp.prod, Rat.cast_prod]
  have hsupp : (intVecToRatVec z).support = z.support := by
    ext p
    simp [intVecToRatVec]
  rw [hsupp]
  refine Finset.prod_congr rfl (fun p _ ↦ ?_)
  simp [intVecToRatVec, Real.rpow_intCast]

/-- Uniqueness of the rational prime-exponent vector (`prop:Gcharacterization`, L967):
`rationalPowProd` is injective. -/
theorem rationalPowProd_injective : Function.Injective rationalPowProd := by
  intro u v huv
  suffices hw : u - v = 0 from sub_eq_zero.mp hw
  set w := u - v
  have hw1 : rationalPowProd w = 1 := by
    rw [show w = u + -v from sub_eq_add_neg u v, rationalPowProd_add, rationalPowProd_neg, huv,
      mul_inv_cancel₀ (rationalPowProd_pos v).ne']
  let N : ℕ := ∏ p ∈ w.support, (w p).den
  have hN_pos : 0 < N := Finset.prod_pos (fun p _ ↦ (w p).den_pos)
  have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hdvd_N : ∀ p : Nat.Primes, (w p).den ∣ N := by
    intro p
    by_cases hp : p ∈ w.support
    · exact Finset.dvd_prod_of_mem _ hp
    · rw [Finsupp.notMem_support_iff.mp hp]
      simp
  let z : Nat.Primes →₀ ℤ :=
    { support := w.support
      toFun := fun p ↦ (w p).num * ((N / (w p).den : ℕ) : ℤ)
      mem_support_toFun := by
        intro p
        simp only [Finsupp.mem_support_iff, ne_eq, mul_eq_zero, Rat.num_eq_zero, Int.ofNat_eq_zero]
        constructor
        · intro hp
          refine not_or.mpr ⟨hp, ?_⟩
          have hle : (w p).den ≤ N := Nat.le_of_dvd hN_pos (hdvd_N p)
          exact (Nat.div_pos hle (w p).den_pos).ne'
        · intro h
          exact (not_or.mp h).1 }
  have hNw : (N : ℚ) • w = intVecToRatVec z := by
    ext p
    simp only [Finsupp.smul_apply, smul_eq_mul, intVecToRatVec_apply, z, Finsupp.coe_mk,
      Int.cast_mul, Int.cast_natCast]
    have hmul : (N : ℚ) = ((w p).den : ℚ) * ((N / (w p).den : ℕ) : ℚ) := by
      exact_mod_cast (Nat.mul_div_cancel' (hdvd_N p)).symm
    rw [hmul, mul_comm ((w p).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
    ring
  have h1 : ((z.prod (fun p e ↦ (p.1 : ℚ) ^ e) : ℚ) : ℝ) = (1 : ℚ) := by
    rw [← rationalPowProd_intVecToRatVec, ← hNw, rationalPowProd_smul, hw1, Real.one_rpow,
      Rat.cast_one]
  have hrat1 : z.prod (fun p e ↦ (p.1 : ℚ) ^ e) = 1 := Rat.cast_injective h1
  obtain ⟨x, hx⟩ := posRatAddEquivValuationVector.surjective z
  have hx_val : ratValuationVector (Additive.toMul x) = z := hx
  have hx1 : ((Additive.toMul x).1 : ℚ) = 1 := by
    calc ((Additive.toMul x).1 : ℚ)
      _ = (ratValuationVector (Additive.toMul x)).prod (fun p e ↦ ((p : ℕ) : ℚ) ^ e) :=
            ratReconstruction (Additive.toMul x)
      _ = z.prod (fun p e ↦ ((p : ℕ) : ℚ) ^ e) :=
            congrArg (fun u : Nat.Primes →₀ ℤ ↦ u.prod (fun p e ↦ ((p : ℕ) : ℚ) ^ e)) hx_val
      _ = z.prod (fun p e ↦ (p.1 : ℚ) ^ e) := rfl
      _ = 1 := hrat1
  have hx_one : Additive.toMul x = 1 := Subtype.ext hx1
  have hz0 : z = 0 := by
    rw [← hx_val, hx_one, ratValuationVector_one]
  ext p
  have hzp : ((intVecToRatVec z) p) = 0 := by
    rw [hz0]
    simp
  rw [← hNw, Finsupp.smul_apply, smul_eq_mul, mul_eq_zero] at hzp
  exact hzp.resolve_left hN_ne

/-- The set `𝒢 ⊂ ℝ_{>0}` of positive real numbers with finite-support rational prime-exponent
vectors (`eq:G`). -/
noncomputable def RationalValuationReach : Set ℝ :=
  Set.range rationalPowProd

theorem mem_RationalValuationReach_def {x : ℝ} :
    x ∈ RationalValuationReach ↔ ∃ q : Nat.Primes →₀ ℚ, rationalPowProd q = x :=
  Iff.rfl

/-- Every element of `𝒢` is strictly positive (`𝒢 ⊂ ℝ_{>0}`). -/
theorem RationalValuationReach_pos {x : ℝ} (hx : x ∈ RationalValuationReach) : 0 < x := by
  rcases hx with ⟨q, rfl⟩
  exact rationalPowProd_pos q

/-- The rational prime-exponent coordinate vector `V_ℚ(x) : Nat.Primes →₀ ℚ` of `x ∈ 𝒢`
(L947-950). -/
noncomputable def realRatValuation (x : RationalValuationReach) : Nat.Primes →₀ ℚ :=
  Classical.choose x.2

@[simp]
theorem rationalPowProd_realRatValuation (x : RationalValuationReach) :
    rationalPowProd (realRatValuation x) = x.1 :=
  Classical.choose_spec x.2

@[simp]
theorem realRatValuation_rationalPowProd (q : Nat.Primes →₀ ℚ) :
    realRatValuation ⟨rationalPowProd q, ⟨q, rfl⟩⟩ = q :=
  rationalPowProd_injective (rationalPowProd_realRatValuation _)

/-- `𝒢` is closed under multiplication, and `V_ℚ(x * y) = V_ℚ(x) + V_ℚ(y)`
(`eq:fractional-linear`). -/
theorem mul_mem_RationalValuationReach {x y : ℝ}
    (hx : x ∈ RationalValuationReach) (hy : y ∈ RationalValuationReach) :
    x * y ∈ RationalValuationReach := by
  rcases hx with ⟨u, rfl⟩
  rcases hy with ⟨v, rfl⟩
  exact ⟨u + v, rationalPowProd_add u v⟩

theorem realRatValuation_mul (x y : RationalValuationReach) :
    realRatValuation ⟨x.1 * y.1, mul_mem_RationalValuationReach x.2 y.2⟩ =
      realRatValuation x + realRatValuation y := by
  apply rationalPowProd_injective
  rw [rationalPowProd_realRatValuation, rationalPowProd_add,
    rationalPowProd_realRatValuation, rationalPowProd_realRatValuation]

/-- `𝒢` is closed under rational powers `x^r` (`r ∈ ℚ`), and `V_ℚ(x^r) = r • V_ℚ(x)`
(`eq:fractional-linear`). -/
theorem rpow_rat_mem_RationalValuationReach {x : ℝ} (hx : x ∈ RationalValuationReach) (r : ℚ) :
    x ^ (r : ℝ) ∈ RationalValuationReach := by
  rcases hx with ⟨u, rfl⟩
  exact ⟨r • u, rationalPowProd_smul r u⟩

theorem realRatValuation_rpow (x : RationalValuationReach) (r : ℚ) :
    realRatValuation ⟨x.1 ^ (r : ℝ), rpow_rat_mem_RationalValuationReach x.2 r⟩ =
      r • realRatValuation x := by
  apply rationalPowProd_injective
  rw [rationalPowProd_realRatValuation, rationalPowProd_smul, rationalPowProd_realRatValuation]

/-- Proposition (`prop:Gcharacterization`, `eq:Gcharacterization`): for `x > 0`,
`x ∈ 𝒢 ↔ ∃ N ≥ 1, x^N ∈ ℚ_{>0}` (with unique rational exponent vector by
`rationalPowProd_injective`). -/
theorem mem_RationalValuationReach_iff {x : ℝ} (hx : 0 < x) :
    x ∈ RationalValuationReach ↔
      ∃ N : ℕ, 1 ≤ N ∧ ∃ q : ℚ, 0 < q ∧ (q : ℝ) = x ^ N := by
  constructor
  · rintro ⟨u, rfl⟩
    let N : ℕ := ∏ p ∈ u.support, (u p).den
    have hN_pos : 0 < N := Finset.prod_pos (fun p _ ↦ (u p).den_pos)
    have hdvd_N : ∀ p : Nat.Primes, (u p).den ∣ N := by
      intro p
      by_cases hp : p ∈ u.support
      · exact Finset.dvd_prod_of_mem _ hp
      · rw [Finsupp.notMem_support_iff.mp hp]
        simp
    let z : Nat.Primes →₀ ℤ :=
      { support := u.support
        toFun := fun p ↦ (u p).num * ((N / (u p).den : ℕ) : ℤ)
        mem_support_toFun := by
          intro p
          simp only [Finsupp.mem_support_iff, ne_eq, mul_eq_zero, Rat.num_eq_zero,
            Int.ofNat_eq_zero]
          constructor
          · intro hp
            refine not_or.mpr ⟨hp, ?_⟩
            have hle : (u p).den ≤ N := Nat.le_of_dvd hN_pos (hdvd_N p)
            exact (Nat.div_pos hle (u p).den_pos).ne'
          · intro h
            exact (not_or.mp h).1 }
    have hNu : (N : ℚ) • u = intVecToRatVec z := by
      ext p
      simp only [Finsupp.smul_apply, smul_eq_mul, intVecToRatVec_apply, z, Finsupp.coe_mk,
        Int.cast_mul, Int.cast_natCast]
      have hmul : (N : ℚ) = ((u p).den : ℚ) * ((N / (u p).den : ℕ) : ℚ) := by
        exact_mod_cast (Nat.mul_div_cancel' (hdvd_N p)).symm
      rw [hmul, mul_comm ((u p).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
      ring
    let q : ℚ := z.prod (fun p e ↦ (p.1 : ℚ) ^ e)
    have hq_pos : 0 < q := by
      dsimp only [q]
      rw [Finsupp.prod]
      exact Finset.prod_pos (fun p _ ↦ zpow_pos (Nat.cast_pos.mpr p.2.pos) _)
    refine ⟨N, hN_pos, q, hq_pos, ?_⟩
    rw [← rationalPowProd_intVecToRatVec, ← hNu, rationalPowProd_smul, Rat.cast_natCast,
      Real.rpow_natCast]
  · rintro ⟨N, hN, q, hq_pos, hq_eq⟩
    let qp : PosRat := ⟨q, hq_pos⟩
    let z : Nat.Primes →₀ ℤ := ratValuationVector qp
    let u : Nat.Primes →₀ ℚ := ((N : ℚ)⁻¹) • intVecToRatVec z
    refine ⟨u, ?_⟩
    have hpowN : (rationalPowProd u) ^ N = (q : ℝ) := by
      rw [← Real.rpow_natCast, ← Rat.cast_natCast (α := ℝ), ← rationalPowProd_smul]
      dsimp only [u]
      rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_smul,
        rationalPowProd_intVecToRatVec]
      have hrec : z.prod (fun p e ↦ (p.1 : ℚ) ^ e) = q := (ratReconstruction qp).symm
      rw [hrec]
    rw [hq_eq] at hpowN
    exact (pow_left_inj₀ (rationalPowProd_pos u).le hx.le (by omega)).mp hpowN

/-- Concrete witness (L976): `√2 ∈ 𝒢`. -/
theorem sqrt_two_mem_RationalValuationReach : Real.sqrt 2 ∈ RationalValuationReach := by
  rw [mem_RationalValuationReach_iff (Real.sqrt_pos.mpr (by norm_num))]
  exact ⟨2, by decide, 2, by norm_num, by norm_num⟩

/-- Concrete witness (L978): `12^{1/3} ∈ 𝒢`. -/
theorem rpow_twelve_third_mem_RationalValuationReach :
    (12 : ℝ) ^ ((1 : ℝ) / 3) ∈ RationalValuationReach := by
  rw [mem_RationalValuationReach_iff (Real.rpow_pos_of_pos (by norm_num) _)]
  refine ⟨3, by decide, 12, by norm_num, ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- Concrete witness (L982): `√(3 / 5) ∈ 𝒢`. -/
theorem sqrt_three_fifths_mem_RationalValuationReach :
    Real.sqrt ((3 : ℝ) / 5) ∈ RationalValuationReach := by
  rw [mem_RationalValuationReach_iff (Real.sqrt_pos.mpr (by norm_num))]
  refine ⟨2, by decide, 3 / 5, by norm_num, ?_⟩
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

/-- Helper: integer conjugate decomposition `(1 + √2)^N = a + b √2` and `(1 - √2)^N = a - b √2`. -/
private theorem one_add_sqrt_two_pow_conj (N : ℕ) :
    ∃ a b : ℤ,
      (1 + Real.sqrt 2) ^ N = (a : ℝ) + (b : ℝ) * Real.sqrt 2 ∧
      (1 - Real.sqrt 2) ^ N = (a : ℝ) - (b : ℝ) * Real.sqrt 2 := by
  induction N with
  | zero =>
    exact ⟨1, 0, by simp, by simp⟩
  | succ N ih =>
    rcases ih with ⟨a, b, hpos, hneg⟩
    refine ⟨a + 2 * b, a + b, ?_, ?_⟩
    · rw [pow_succ, hpos]
      push_cast
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linear_combination (b : ℝ) * hsq
    · rw [pow_succ, hneg]
      push_cast
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      linear_combination (b : ℝ) * hsq

/-- Helper: rational conjugate decomposition `φ^N = a + b √5` and `ψ^N = a - b √5`. -/
private theorem goldenRatio_pow_conj (N : ℕ) :
    ∃ a b : ℚ,
      Real.goldenRatio ^ N = (a : ℝ) + (b : ℝ) * Real.sqrt 5 ∧
      Real.goldenConj ^ N = (a : ℝ) - (b : ℝ) * Real.sqrt 5 := by
  induction N with
  | zero =>
    exact ⟨1, 0, by simp, by simp⟩
  | succ N ih =>
    rcases ih with ⟨a, b, hpos, hneg⟩
    refine ⟨(a + 5 * b) / 2, (a + b) / 2, ?_, ?_⟩
    · rw [pow_succ, hpos, Real.goldenRatio]
      push_cast
      have hsq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
      linear_combination ((b : ℝ) / 2) * hsq
    · rw [pow_succ, hneg, Real.goldenConj]
      push_cast
      have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      linear_combination ((b : ℝ) / 2) * hsq

/-- Proposition (`sec:natural-boundary`, L1008-1014, part 1): `1 + √2 ∉ 𝒢`. -/
theorem one_add_sqrt_two_not_mem_RationalValuationReach :
    1 + Real.sqrt 2 ∉ RationalValuationReach := by
  have hpos : 0 < 1 + Real.sqrt 2 := by positivity
  rw [mem_RationalValuationReach_iff hpos]
  rintro ⟨N, hN, q, _, hq⟩
  obtain ⟨a, b, ha_pos, ha_neg⟩ := one_add_sqrt_two_pow_conj N
  have hb0 : b = 0 := by
    by_contra hb_ne
    have hb_real : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb_ne
    have hrat : Real.sqrt 2 = ((q - (a : ℚ)) / (b : ℚ) : ℚ) := by
      have heq : (a : ℝ) + (b : ℝ) * Real.sqrt 2 = (q : ℝ) := ha_pos.symm.trans hq.symm
      push_cast
      field_simp [hb_real]
      linear_combination heq
    exact irrational_sqrt_two_clock ⟨(q - (a : ℚ)) / (b : ℚ), hrat.symm⟩
  have hconj_eq : (1 + Real.sqrt 2) ^ N = (1 - Real.sqrt 2) ^ N := by
    rw [ha_pos, ha_neg, hb0]
    simp
  have habs_eq : |(1 + Real.sqrt 2) ^ N| = |(1 - Real.sqrt 2) ^ N| := congrArg abs hconj_eq
  rw [abs_pow, abs_pow] at habs_eq
  have hs2_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hs2_lt : Real.sqrt 2 < (2 : ℝ) := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hgt1 : 1 < |1 + Real.sqrt 2| := by
    rw [abs_of_pos hpos]
    linarith
  have hlt1 : |1 - Real.sqrt 2| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have hpow_gt : 1 < |1 + Real.sqrt 2| ^ N := one_lt_pow₀ hgt1 (by omega)
  have hpow_lt : |1 - Real.sqrt 2| ^ N < 1 := pow_lt_one₀ (abs_nonneg _) hlt1 (by omega)
  linarith

/-- Proposition (`sec:natural-boundary`, L1008-1014, part 2): the golden ratio
`φ = (1 + √5) / 2` does not belong to `𝒢`. -/
theorem goldenRatio_not_mem_RationalValuationReach :
    Real.goldenRatio ∉ RationalValuationReach := by
  have hpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  rw [mem_RationalValuationReach_iff hpos]
  rintro ⟨N, hN, q, _, hq⟩
  obtain ⟨a, b, ha_pos, ha_neg⟩ := goldenRatio_pow_conj N
  have hirr5 : Irrational (Real.sqrt 5) := Nat.Prime.irrational_sqrt (by decide)
  have hb0 : b = 0 := by
    by_contra hb_ne
    have hb_real : (b : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hb_ne
    have hrat : Real.sqrt 5 = ((q - a) / b : ℚ) := by
      have heq : (a : ℝ) + (b : ℝ) * Real.sqrt 5 = (q : ℝ) := ha_pos.symm.trans hq.symm
      push_cast
      field_simp [hb_real]
      linear_combination heq
    exact hirr5 ⟨(q - a) / b, hrat.symm⟩
  have hconj_eq : Real.goldenRatio ^ N = Real.goldenConj ^ N := by
    rw [ha_pos, ha_neg, hb0]
    simp
  have habs_eq : |Real.goldenRatio ^ N| = |Real.goldenConj ^ N| := congrArg abs hconj_eq
  rw [abs_pow, abs_pow] at habs_eq
  have hgt1 : 1 < |Real.goldenRatio| := by
    rw [abs_of_pos hpos]
    exact Real.one_lt_goldenRatio
  have hlt1 : |Real.goldenConj| < 1 := by
    rw [abs_lt]
    have hneg : Real.goldenConj < 0 := Real.goldenConj_neg
    have hgt_neg1 : -1 < Real.goldenConj := by
      rw [Real.goldenConj]
      have hs5 : Real.sqrt 5 < 3 := by
        rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    exact ⟨hgt_neg1, lt_trans hneg zero_lt_one⟩
  have hpow_gt : 1 < |Real.goldenRatio| ^ N := one_lt_pow₀ hgt1 (by omega)
  have hpow_lt : |Real.goldenConj| ^ N < 1 := pow_lt_one₀ (abs_nonneg _) hlt1 (by omega)
  linarith

end Papers.arxiv_2609_03896
