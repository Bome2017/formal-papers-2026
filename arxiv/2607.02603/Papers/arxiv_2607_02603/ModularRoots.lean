module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Biondi, Mirco Tribastone, Max
   Tschaikowski, "Scaling Weisfeiler-Leman Expressiveness Analysis to Massive Graphs with GPUs",
   arXiv:2607.02603, https://arxiv.org/abs/2607.02603. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix Lemmas: Modular Linear Roots and Birthday Bound

This module formalizes the two core technical lemmas from Appendix A of Biondi, Tribastone, and
Tschaikowski, *Scaling Weisfeiler-Leman Expressiveness Analysis to Massive Graphs with GPUs*
(`arXiv:2607.02603`, `main.tex:890-964`).

## Main definitions

- `Papers.arxiv_2607_02603.coeffGcd`: greatest common divisor `gcd(a_1, ..., a_k, r)` of an
  integer coefficient family and a modulus `r`.
- `Papers.arxiv_2607_02603.wp`: falling factorial `∏_{i=0}^{k-1} (r - i)`, equal to the
  cardinality of injective vectors `P(k)` in `(ZMod r)^k`.

## Main results

- `Papers.arxiv_2607_02603.card_linearPolyRoots_zmod`: general root count `g * r^(k - 1)` for a
  linear polynomial over `ZMod r` (`r ≥ 1`, nonempty finite index type).
- `Papers.arxiv_2607_02603.lemma_group`: Appendix Lemma 1 (`lem:group`, `main.tex:890-918`),
  counting roots of `a_1 x_1 + ... + a_k x_k = 0` over `ZMod (2 ^ q)` (generalized to all `t : ℕ`,
  including `t = 0`).
- `Papers.arxiv_2607_02603.lemma_birthday_bound`: Appendix Lemma 2 (`eq:lemma:bound`,
  `main.tex:921-964`), proving `wp (2 ^ q) k / (2 ^ q)^k ≥ 0.60` for `1 ≤ k ≤ √(2^q)` and `q ≥ 64`.
- `Papers.arxiv_2607_02603.expected_rejection_draws_le_two`: upper bound `(2^q)^k / wp(2^q, k)`
  of at most `5 / 3 ≤ 2` on the expected number of rejection-sampling draws.
-/

public section

namespace Papers.arxiv_2607_02603

section LinearPolyRoots

/-- Greatest common divisor `gcd(a_1, ..., a_k, r)` of a finite family of integer coefficients
`a : ι → ℤ` and a modulus `r : ℕ`. -/
def coeffGcd {ι : Type*} [Fintype ι] (a : ι → ℤ) (r : ℕ) : ℕ :=
  Nat.gcd (Finset.univ.gcd fun i ↦ (a i).natAbs) r

/-- `coeffGcd a r` divides the modulus `r`. -/
theorem coeffGcd_dvd_mod {ι : Type*} [Fintype ι] (a : ι → ℤ) (r : ℕ) :
    coeffGcd a r ∣ r :=
  Nat.gcd_dvd_right _ _

/-- `coeffGcd a r` divides each coefficient `a i` in `ℤ`. -/
theorem coeffGcd_dvd_coeff {ι : Type*} [Fintype ι] (a : ι → ℤ) (r : ℕ) (i : ι) :
    (coeffGcd a r : ℤ) ∣ a i := by
  have h1 : coeffGcd a r ∣ Finset.univ.gcd fun j ↦ (a j).natAbs := Nat.gcd_dvd_left _ _
  have h2 : (Finset.univ.gcd fun j ↦ (a j).natAbs) ∣ (a i).natAbs :=
    Finset.gcd_dvd (Finset.mem_univ i)
  exact Int.natCast_dvd.mpr (h1.trans h2)

/-- Universal divisibility property of `coeffGcd a r`. -/
theorem dvd_coeffGcd_iff {ι : Type*} [Fintype ι] {a : ι → ℤ} {r d : ℕ} :
    d ∣ coeffGcd a r ↔ d ∣ r ∧ ∀ i : ι, (d : ℤ) ∣ a i := by
  constructor
  · intro hd
    exact ⟨hd.trans (coeffGcd_dvd_mod a r),
      fun i ↦ (Int.natCast_dvd_natCast.mpr hd).trans (coeffGcd_dvd_coeff a r i)⟩
  · rintro ⟨hdr, hda⟩
    refine Nat.dvd_gcd ?_ hdr
    exact Finset.dvd_gcd fun i _ ↦ Int.natCast_dvd.mp (hda i)

/-- `coeffGcd a r` divides `gcd(a i, r)` for every index `i`. -/
theorem coeffGcd_dvd_gcd_single {ι : Type*} [Fintype ι] (a : ι → ℤ) (r : ℕ) (i : ι) :
    coeffGcd a r ∣ Nat.gcd (a i).natAbs r :=
  Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Finset.gcd_dvd (Finset.mem_univ i)))
    (Nat.gcd_dvd_right _ _)

/-- Bézout representation for the `Finset.gcd` of absolute values of integers. -/
private theorem exists_bezout_finset_gcd {ι : Type*} (s : Finset ι) (a : ι → ℤ) :
    ∃ u : ι → ℤ, ∑ i ∈ s, u i * a i = ((s.gcd fun i ↦ (a i).natAbs : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ ↦ 0, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨u, hu⟩ := ih
    let d : ℕ := s.gcd fun i ↦ (a i).natAbs
    let x : ℤ := Nat.gcdA (a j).natAbs d
    let y : ℤ := Nat.gcdB (a j).natAbs d
    have hbez : (Nat.gcd (a j).natAbs d : ℤ) = ((a j).natAbs : ℤ) * x + (d : ℤ) * y :=
      Nat.gcd_eq_gcd_ab (a j).natAbs d
    let sgn : ℤ := if 0 ≤ a j then 1 else -1
    have hsgn : sgn * a j = ((a j).natAbs : ℤ) := by
      simp only [sgn]
      split_ifs with h
      · simpa using (Int.natAbs_of_nonneg h).symm
      · push Not at h
        have hneg := Int.ofNat_natAbs_of_nonpos h.le
        omega
    refine ⟨fun i ↦ if i = j then x * sgn else y * u i, ?_⟩
    rw [Finset.sum_insert hj]
    dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hsum : ∑ i ∈ s, (if i = j then x * sgn else y * u i) * a i =
        y * ∑ i ∈ s, u i * a i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp only [hij, ↓reduceIte, mul_assoc]
    rw [hsum, hu, Finset.gcd_insert]
    change x * sgn * a j + y * (d : ℤ) = (Nat.gcd (a j).natAbs d : ℤ)
    rw [mul_assoc, hsgn, hbez]
    ring

/-- Bézout's identity for `coeffGcd a r`: there exist integers `u_i` and `v` with
`∑ i, u_i * a_i + v * r = coeffGcd a r`. -/
theorem exists_bezout_coeffGcd {ι : Type*} [Fintype ι] (a : ι → ℤ) (r : ℕ) :
    ∃ (u : ι → ℤ) (v : ℤ), (∑ i : ι, u i * a i) + v * (r : ℤ) = (coeffGcd a r : ℤ) := by
  obtain ⟨u, hu⟩ := exists_bezout_finset_gcd (Finset.univ : Finset ι) a
  let d : ℕ := Finset.univ.gcd fun i ↦ (a i).natAbs
  let x : ℤ := Nat.gcdA d r
  let y : ℤ := Nat.gcdB d r
  have hbez : (Nat.gcd d r : ℤ) = (d : ℤ) * x + (r : ℤ) * y := Nat.gcd_eq_gcd_ab d r
  refine ⟨fun i ↦ x * u i, y, ?_⟩
  have hsum : ∑ i : ι, x * u i * a i = x * ∑ i : ι, u i * a i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, hu]
  change x * (d : ℤ) + y * (r : ℤ) = (Nat.gcd d r : ℤ)
  rw [hbez]
  ring

/-- Additive group homomorphism `x ↦ ∑ i, a_i * x_i` from `(ι → ZMod r)` to `ZMod r`. -/
def linearPolyHom {ι : Type*} [Fintype ι] (a : ι → ℤ) (r : ℕ) :
    (ι → ZMod r) →+ ZMod r where
  toFun x := ∑ i : ι, (a i : ZMod r) * x i
  map_zero' := by simp
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]

/-- Image of `linearPolyHom a r` equals the multiples of `coeffGcd a r` in `ZMod r`. -/
theorem range_linearPolyHom_eq_range_mulLeft {ι : Type*} [Fintype ι] (a : ι → ℤ) (r : ℕ) :
    (linearPolyHom a r).range = (AddMonoidHom.mulLeft (coeffGcd a r : ZMod r)).range := by
  ext y
  simp only [AddMonoidHom.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    have hdvd : ∀ i : ι, ∃ b : ℤ, a i = (coeffGcd a r : ℤ) * b := fun i ↦
      coeffGcd_dvd_coeff a r i
    choose b hb using hdvd
    refine ⟨∑ i : ι, (b i : ZMod r) * x i, ?_⟩
    change (coeffGcd a r : ZMod r) * ∑ i : ι, (b i : ZMod r) * x i =
      ∑ i : ι, (a i : ZMod r) * x i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hb i, Int.cast_mul, Int.cast_natCast, mul_assoc]
  · rintro ⟨l, rfl⟩
    obtain ⟨u, v, huv⟩ := exists_bezout_coeffGcd a r
    refine ⟨fun i ↦ (u i : ZMod r) * l, ?_⟩
    have hcast : ((∑ i : ι, u i * a i) + v * (r : ℤ) : ℤ) = (coeffGcd a r : ℤ) := huv
    have hzmod := congrArg (Int.cast (R := ZMod r)) hcast
    simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, mul_zero, add_zero] at hzmod
    change ∑ i : ι, (a i : ZMod r) * ((u i : ZMod r) * l) = (coeffGcd a r : ZMod r) * l
    calc
      ∑ i : ι, (a i : ZMod r) * ((u i : ZMod r) * l)
          = (∑ i : ι, (u i : ZMod r) * (a i : ZMod r)) * l := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (coeffGcd a r : ZMod r) * l := by rw [hzmod]

/-- Cardinality of the kernel of multiplication by `g` in `ZMod r` when `g ∣ r` and `r ≠ 0`. -/
theorem card_ker_mulLeft_zmod {r g : ℕ} [NeZero r] (hg : g ∣ r) :
    Fintype.card (AddMonoidHom.mulLeft (g : ZMod r)).ker = g := by
  classical
  have hrpos : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hg hrpos
  let s := r / g
  have hgs : g * s = r := Nat.mul_div_cancel' hg
  have hspos : 0 < s := by
    by_contra h
    push Not at h
    have hs0 : s = 0 := Nat.eq_zero_of_le_zero h
    rw [hs0, mul_zero] at hgs
    omega
  have hmem : ∀ x : ZMod r, x ∈ (AddMonoidHom.mulLeft (g : ZMod r)).ker ↔ s ∣ x.val := by
    intro x
    change (g : ZMod r) * x = 0 ↔ s ∣ x.val
    have hxcast : (g : ZMod r) * x = ((g * x.val : ℕ) : ZMod r) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [hxcast, ZMod.natCast_eq_zero_iff]
    constructor
    · intro hd
      have hd' : g * s ∣ g * x.val := by rwa [hgs]
      exact (Nat.mul_dvd_mul_iff_left hgpos).mp hd'
    · intro hd
      have hd' : g * s ∣ g * x.val := Nat.mul_dvd_mul_left g hd
      rwa [hgs] at hd'
  let e : Fin g ≃ (AddMonoidHom.mulLeft (g : ZMod r)).ker :=
    { toFun := fun j ↦ ⟨((j.val * s : ℕ) : ZMod r), by
        rw [hmem]
        have hlt : j.val * s < r := by
          rw [← hgs]
          exact Nat.mul_lt_mul_of_pos_right j.isLt hspos
        rw [ZMod.val_natCast_of_lt hlt]
        exact dvd_mul_left s j.val⟩
      invFun := fun x ↦ ⟨x.val.val / s, by
        have hlt : x.val.val < g * s := hgs.symm ▸ x.val.val_lt
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
      left_inv := fun j ↦ by
        ext
        have hlt : j.val * s < r := by
          rw [← hgs]
          exact Nat.mul_lt_mul_of_pos_right j.isLt hspos
        simp only [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel _ hspos]
      right_inv := fun x ↦ by
        ext
        have hd : s ∣ x.val.val := (hmem x.val).mp x.property
        simp only [Nat.div_mul_cancel hd, ZMod.natCast_zmod_val] }
  rw [← Fintype.card_congr e, Fintype.card_fin]

/-- Cardinality of the image of multiplication by `g` in `ZMod r` when `g ∣ r` and `r ≠ 0`. -/
private theorem card_range_mulLeft_zmod {r g : ℕ} [NeZero r] (hg : g ∣ r) :
    Fintype.card (AddMonoidHom.mulLeft (g : ZMod r)).range = r / g := by
  classical
  have hrpos : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hg hrpos
  let μ := AddMonoidHom.mulLeft (g : ZMod r)
  have hiso := Fintype.card_congr (QuotientAddGroup.quotientKerEquivRange μ).toEquiv
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup μ.ker
  simp only [Nat.card_eq_fintype_card] at hlag
  have hcard : Fintype.card μ.range * Fintype.card μ.ker = Fintype.card (ZMod r) := by
    rw [← hiso, ← hlag]
  rw [card_ker_mulLeft_zmod hg, ZMod.card] at hcard
  have hgs : r / g * g = r := Nat.div_mul_cancel hg
  exact Nat.eq_of_mul_eq_mul_right hgpos (hcard.trans hgs.symm)

/-- General root count for a linear polynomial `∑ i, a_i x_i = 0` over `ZMod r` (`r ≥ 1`, nonempty
finite index set `ι`): there are exactly `coeffGcd a r * r ^ (|ι| - 1)` roots in `(ZMod r)^ι`. -/
theorem card_linearPolyRoots_zmod {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : ι → ℤ) (r : ℕ) [NeZero r] :
    Nat.card { x : ι → ZMod r // ∑ i : ι, (a i : ZMod r) * x i = 0 } =
      coeffGcd a r * r ^ (Fintype.card ι - 1) := by
  classical
  let φ := linearPolyHom a r
  let g := coeffGcd a r
  have hg : g ∣ r := coeffGcd_dvd_mod a r
  have hrpos : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hrgpos : 0 < r / g := Nat.div_pos (Nat.le_of_dvd hrpos hg) (Nat.pos_of_dvd_of_pos hg hrpos)
  have hiso := Fintype.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker
  simp only [Nat.card_eq_fintype_card] at hlag
  have hprod : Fintype.card φ.range * Fintype.card φ.ker = Fintype.card (ι → ZMod r) := by
    rw [← hiso, ← hlag]
  have hrange : Fintype.card φ.range = r / g := by
    have heq := range_linearPolyHom_eq_range_mulLeft a r
    rw [← card_range_mulLeft_zmod hg]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by rw [heq])
  have hdom : Fintype.card (ι → ZMod r) = r ^ Fintype.card ι := by
    rw [Fintype.card_fun, ZMod.card]
  rw [hrange, hdom] at hprod
  have hkpos : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hpow : r ^ Fintype.card ι = r * r ^ (Fintype.card ι - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hkpos, pow_succ']
  have hgs : (r / g) * g = r := Nat.div_mul_cancel hg
  have hmul : (r / g) * Fintype.card φ.ker = (r / g) * (g * r ^ (Fintype.card ι - 1)) := by
    calc
      (r / g) * Fintype.card φ.ker = r ^ Fintype.card ι := hprod
      _ = r * r ^ (Fintype.card ι - 1) := hpow
      _ = ((r / g) * g) * r ^ (Fintype.card ι - 1) := by rw [hgs]
      _ = (r / g) * (g * r ^ (Fintype.card ι - 1)) := mul_assoc _ _ _
  have hker : Fintype.card φ.ker = g * r ^ (Fintype.card ι - 1) :=
    Nat.eq_of_mul_eq_mul_left hrgpos hmul
  rw [Nat.card_eq_fintype_card]
  exact hker

/-- Appendix Lemma 1 (`lem:group`, `main.tex:890-918`): over `R = ZMod (2 ^ q)` with `k ≥ 1`, a
linear polynomial `p(x_1, ..., x_k) = ∑ i, a_i x_i` with `gcd(a_1, ..., a_k, 2^q) = 2^t` has
exactly `2^t * (2^q)^(k - 1)` roots in `R^k`. (Generalized to all `t : ℕ`, including `t = 0`.) -/
theorem lemma_group {q k t : ℕ} (hk : 1 ≤ k) (a : Fin k → ℤ)
    (hgcd : coeffGcd a (2 ^ q) = 2 ^ t) :
    Fintype.card { x : Fin k → ZMod (2 ^ q) // ∑ i : Fin k, (a i : ZMod (2 ^ q)) * x i = 0 } =
      2 ^ t * (2 ^ q) ^ (k - 1) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : NeZero (2 ^ q) := ⟨by positivity⟩
  rw [← Nat.card_eq_fintype_card, card_linearPolyRoots_zmod a (2 ^ q), hgcd, Fintype.card_fin]

end LinearPolyRoots

section BirthdayBound

/-- Falling factorial `wp r k = r * (r - 1) * ... * (r - k + 1)`, giving the cardinality of the
set `P(k)` of injective `k`-tuples in `ZMod r` (`main.tex:921-923`). -/
def wp (r k : ℕ) : ℕ :=
  r.descFactorial k

/-- Product representation `wp r k = ∏ i ∈ range k, (r - i)`. -/
theorem wp_eq_prod (r k : ℕ) : wp r k = ∏ i ∈ Finset.range k, (r - i) := by
  induction k with
  | zero => simp [wp]
  | succ k ih =>
    rw [wp, Nat.descFactorial_succ, Finset.prod_range_succ, ← wp, ih, mul_comm]

/-- Cardinality of injective block assignments `ι ↪ ZMod (2 ^ q)` equals `wp (2 ^ q) |ι|`. -/
theorem card_embedding_zmod (q : ℕ) (ι : Type*) [Fintype ι] :
    Fintype.card (ι ↪ ZMod (2 ^ q)) = wp (2 ^ q) (Fintype.card ι) := by
  have : NeZero (2 ^ q) := ⟨by positivity⟩
  rw [Fintype.card_embedding_eq, ZMod.card, wp]

/-- Equivalence between `(k : ℝ) ≤ 2^(q/2)` and `k^2 ≤ 2^q` for natural numbers `k, q`. -/
theorem nat_sq_le_two_pow_iff_le_rpow (k q : ℕ) :
    k ^ 2 ≤ 2 ^ q ↔ (k : ℝ) ≤ (2 : ℝ) ^ ((q : ℝ) / 2) := by
  have hsqrt : (2 : ℝ) ^ ((q : ℝ) / 2) = Real.sqrt ((2 ^ q : ℕ) : ℝ) := by
    rw [Real.sqrt_eq_rpow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring_nf
  rw [hsqrt, Real.le_sqrt (Nat.cast_nonneg k) (Nat.cast_nonneg _)]
  exact_mod_cast Iff.rfl

/-- Elementary logarithm bound `-(x / (1 - x)) ≤ log (1 - x)` for `0 ≤ x < 1`
(`main.tex:935`). -/
private theorem neg_div_one_sub_le_log_one_sub {x : ℝ} (hx : x < 1) :
    -(x / (1 - x)) ≤ Real.log (1 - x) := by
  have hy : 0 < 1 - x := sub_pos.mpr hx
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
  rw [Real.log_inv] at h
  have heq : (1 - x)⁻¹ - 1 = x / (1 - x) := by
    field_simp [hy.ne']
    ring
  linarith

/-- Appendix Lemma 2 (Birthday Paradox, `eq:lemma:bound`, `main.tex:921-964`): for `r = 2^q` with
`q ≥ 64` and `1 ≤ k ≤ √r`, the fraction of injective tuples satisfies `wp r k / r^k ≥ 0.60`. -/
theorem lemma_birthday_bound {q k : ℕ} (hq : 64 ≤ q) (_hk1 : 1 ≤ k)
    (hk2 : (k : ℝ) ≤ Real.sqrt ((2 ^ q : ℕ) : ℝ)) :
    (3 / 5 : ℝ) ≤ (wp (2 ^ q) k : ℝ) / ((2 ^ q : ℕ) : ℝ) ^ k := by
  set r : ℕ := 2 ^ q with hr_def
  have hr_ge : (2 ^ 64 : ℕ) ≤ r := Nat.pow_le_pow_right (by norm_num) hq
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hk_sq_real : (k : ℝ) ^ 2 ≤ (r : ℝ) := by
    have := (Real.le_sqrt (Nat.cast_nonneg k) (Nat.cast_nonneg r)).mp hk2
    simpa [sq] using this
  have hk_sq : k ^ 2 ≤ r := by exact_mod_cast hk_sq_real
  have hk_le_r : k ≤ r := by
    calc
      k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
      _ ≤ r := hk_sq
  have hsqrt_ge : (2 ^ 32 : ℝ) ≤ Real.sqrt (r : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg r)]
    have : ((2 ^ 64 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge
    linarith [show ((2 ^ 32 : ℝ) ^ 2) = ((2 ^ 64 : ℕ) : ℝ) by norm_num]
  -- Express `wp r k / r^k` as `∏_{i < k} (1 - i / r)`.
  have hprod : (wp r k : ℝ) / (r : ℝ) ^ k =
      ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (r : ℝ)) := by
    have hrk : (r : ℝ) ^ k = ∏ _i ∈ Finset.range k, (r : ℝ) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [wp_eq_prod, Nat.cast_prod, hrk, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hir : i ≤ r := (Finset.mem_range.mp hi).le.trans hk_le_r
    rw [Nat.cast_sub hir, sub_div, div_self hr_pos.ne']
  rw [hprod]
  let c : ℝ := (1 - (1 : ℝ) / (2 ^ 32 : ℝ))⁻¹
  have hc_pos : 0 < c := by norm_num [c]
  have hfac_pos : ∀ i ∈ Finset.range k, 0 < 1 - (i : ℝ) / (r : ℝ) := by
    intro i hi
    have hik : (i : ℝ) < (k : ℝ) := by exact_mod_cast Finset.mem_range.mp hi
    have hir : (i : ℝ) < (r : ℝ) := hik.trans_le (by exact_mod_cast hk_le_r)
    have hdiv : (i : ℝ) / (r : ℝ) < 1 := (div_lt_one hr_pos).mpr hir
    linarith
  have hterm : ∀ i ∈ Finset.range k,
      -(c * ((i : ℝ) / (r : ℝ))) ≤ Real.log (1 - (i : ℝ) / (r : ℝ)) := by
    intro i hi
    have hik : (i : ℝ) < (k : ℝ) := by exact_mod_cast Finset.mem_range.mp hi
    have hi_le_sqrt : (i : ℝ) ≤ Real.sqrt (r : ℝ) := hik.le.trans hk2
    have hdiv_le : (i : ℝ) / (r : ℝ) ≤ 1 / (2 ^ 32 : ℝ) := by
      have h1 : (i : ℝ) / (r : ℝ) ≤ Real.sqrt (r : ℝ) / (r : ℝ) :=
        div_le_div_of_nonneg_right hi_le_sqrt hr_pos.le
      have h2 : Real.sqrt (r : ℝ) / (r : ℝ) = 1 / Real.sqrt (r : ℝ) := by
        have hsq : Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) = (r : ℝ) :=
          Real.mul_self_sqrt hr_pos.le
        have hspos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr_pos
        field_simp [hspos.ne']
        linarith
      have h3 : 1 / Real.sqrt (r : ℝ) ≤ 1 / (2 ^ 32 : ℝ) :=
        one_div_le_one_div_of_le (by norm_num) hsqrt_ge
      linarith
    have h1sub_ge : 1 - (1 : ℝ) / (2 ^ 32 : ℝ) ≤ 1 - (i : ℝ) / (r : ℝ) := by linarith
    have hinv_le : (1 - (i : ℝ) / (r : ℝ))⁻¹ ≤ c :=
      inv_anti₀ (by norm_num) h1sub_ge
    have hdiv_lt : (i : ℝ) / (r : ℝ) < 1 := by linarith
    have hlog := neg_div_one_sub_le_log_one_sub hdiv_lt
    have hmul : (i : ℝ) / (r : ℝ) / (1 - (i : ℝ) / (r : ℝ)) ≤ c * ((i : ℝ) / (r : ℝ)) := by
      rw [div_eq_mul_inv, mul_comm c]
      exact mul_le_mul_of_nonneg_left hinv_le (div_nonneg (Nat.cast_nonneg i) hr_pos.le)
    linarith
  have hlog_prod : -(c / 2) ≤ Real.log (∏ i ∈ Finset.range k, (1 - (i : ℝ) / (r : ℝ))) := by
    rw [Real.log_prod fun i hi ↦ (hfac_pos i hi).ne']
    have hsum_le : ∑ i ∈ Finset.range k, -(c * ((i : ℝ) / (r : ℝ))) ≤
        ∑ i ∈ Finset.range k, Real.log (1 - (i : ℝ) / (r : ℝ)) :=
      Finset.sum_le_sum hterm
    have hsum_id : ∑ i ∈ Finset.range k, (i : ℝ) = ((k * (k - 1) : ℕ) : ℝ) / 2 := by
      have hid := Finset.sum_range_id k
      have heven : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
      have hcast : ((k * (k - 1) / 2 : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) / 2 :=
        Nat.cast_div heven (by norm_num)
      rw [← Nat.cast_sum, hid, hcast]
    have hsum_eval : ∑ i ∈ Finset.range k, -(c * ((i : ℝ) / (r : ℝ))) =
        -(c / (r : ℝ)) * (((k * (k - 1) : ℕ) : ℝ) / 2) := by
      calc
        ∑ i ∈ Finset.range k, -(c * ((i : ℝ) / (r : ℝ)))
            = ∑ i ∈ Finset.range k, (-(c / (r : ℝ))) * (i : ℝ) :=
              Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (-(c / (r : ℝ))) * ∑ i ∈ Finset.range k, (i : ℝ) := (Finset.mul_sum ..).symm
        _ = -(c / (r : ℝ)) * (((k * (k - 1) : ℕ) : ℝ) / 2) := by rw [hsum_id]
    have hk_pred : ((k * (k - 1) : ℕ) : ℝ) ≤ (r : ℝ) := by
      have hnat : k * (k - 1) ≤ r := (Nat.mul_le_mul_left k (Nat.sub_le k 1)).trans (by
        simpa [sq] using hk_sq)
      exact_mod_cast hnat
    have hfinal : -(c / 2) ≤ -(c / (r : ℝ)) * (((k * (k - 1) : ℕ) : ℝ) / 2) := by
      have hpos : 0 ≤ c / (2 * (r : ℝ)) := by positivity
      have hle : c / (2 * (r : ℝ)) * ((k * (k - 1) : ℕ) : ℝ) ≤ c / (2 * (r : ℝ)) * (r : ℝ) :=
        mul_le_mul_of_nonneg_left hk_pred hpos
      have hsimpl : c / (2 * (r : ℝ)) * (r : ℝ) = c / 2 := by field_simp [hr_pos.ne']
      have hleft : -(c / (r : ℝ)) * (((k * (k - 1) : ℕ) : ℝ) / 2) =
          -(c / (2 * (r : ℝ)) * ((k * (k - 1) : ℕ) : ℝ)) := by ring
      linarith
    linarith
  -- Exponentiate: `3 / 5 ≤ exp (-c / 2) ≤ ∏ (1 - i / r)`.
  have hexp_le : Real.exp (-(c / 2)) ≤ ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (r : ℝ)) := by
    have hpos : 0 < ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (r : ℝ)) :=
      Finset.prod_pos hfac_pos
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr hlog_prod
  have hc_lt : c ≤ 101 / 100 := by norm_num [c]
  have hexp_c_sub : Real.exp (c - 1) ≤ 100 / 99 := by
    have h1 : 1 - (c - 1) ≤ Real.exp (-(c - 1)) := by
      have := Real.add_one_le_exp (-(c - 1))
      linarith
    have h2 : (99 / 100 : ℝ) ≤ 1 - (c - 1) := by linarith
    have h3 : (99 / 100 : ℝ) ≤ (Real.exp (c - 1))⁻¹ := by
      rw [← Real.exp_neg]
      exact h2.trans h1
    have h4 := inv_anti₀ (by norm_num : (0 : ℝ) < 99 / 100) h3
    rw [inv_inv] at h4
    linarith [show (99 / 100 : ℝ)⁻¹ = 100 / 99 by norm_num]
  have hexp_c : Real.exp c < 25 / 9 := by
    have hsplit : Real.exp c = Real.exp 1 * Real.exp (c - 1) := by
      rw [← Real.exp_add]
      ring_nf
    rw [hsplit]
    have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have he2 : 0 < Real.exp (c - 1) := Real.exp_pos _
    calc
      Real.exp 1 * Real.exp (c - 1) < 2.7182818286 * Real.exp (c - 1) :=
        mul_lt_mul_of_pos_right he1 he2
      _ ≤ 2.7182818286 * (100 / 99) :=
        mul_le_mul_of_nonneg_left hexp_c_sub (by norm_num)
      _ < 25 / 9 := by norm_num
  have hexp_half : Real.exp (c / 2) ≤ 5 / 3 := by
    have hsq : (Real.exp (c / 2)) ^ 2 = Real.exp c := by
      rw [sq, ← Real.exp_add]
      ring_nf
    nlinarith [Real.exp_pos (c / 2)]
  have h35 : (3 / 5 : ℝ) ≤ Real.exp (-(c / 2)) := by
    rw [Real.exp_neg]
    have h := inv_anti₀ (Real.exp_pos (c / 2)) hexp_half
    linarith [show (5 / 3 : ℝ)⁻¹ = 3 / 5 by norm_num]
  exact h35.trans hexp_le

/-- Expected number of uniform draws before obtaining an injective tuple is at most `5 / 3 ≤ 2`
(`main.tex:886`). -/
theorem expected_rejection_draws_le_two {q k : ℕ} (hq : 64 ≤ q) (hk1 : 1 ≤ k)
    (hk2 : (k : ℝ) ≤ Real.sqrt ((2 ^ q : ℕ) : ℝ)) :
    (((2 ^ q : ℕ) : ℝ) ^ k) / (wp (2 ^ q) k : ℝ) ≤ 5 / 3 := by
  have hb := lemma_birthday_bound hq hk1 hk2
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 5) hb
  rw [inv_div] at hinv
  linarith [show (3 / 5 : ℝ)⁻¹ = 5 / 3 by norm_num]

/-- Numerical bound `(5 / 3) * 2 ^ (-q / 2) ≤ 10 ^ (-9)` for all `q ≥ 64` (`main.tex:876-877`). -/
theorem five_thirds_two_pow_neg_half_le {q : ℕ} (hq : 64 ≤ q) :
    (5 / 3 : ℝ) * (2 : ℝ) ^ (-((q : ℝ) / 2)) ≤ (10 : ℝ) ^ (-9 : ℤ) := by
  have hq' : (32 : ℝ) ≤ (q : ℝ) / 2 := by
    have : (64 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hpow : (2 : ℝ) ^ (-((q : ℝ) / 2)) ≤ (2 : ℝ) ^ (-(32 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hval : (2 : ℝ) ^ (-(32 : ℝ)) = ((2 ^ 32 : ℕ) : ℝ)⁻¹ := by
    rw [Real.rpow_neg (by norm_num)]
    norm_num
  rw [hval] at hpow
  have hmul : (5 / 3 : ℝ) * (2 : ℝ) ^ (-((q : ℝ) / 2)) ≤ (5 / 3 : ℝ) * ((2 ^ 32 : ℕ) : ℝ)⁻¹ :=
    mul_le_mul_of_nonneg_left hpow (by norm_num)
  have hnum : (5 / 3 : ℝ) * ((2 ^ 32 : ℕ) : ℝ)⁻¹ ≤ (10 : ℝ) ^ (-9 : ℤ) := by norm_num
  exact hmul.trans hnum

end BirthdayBound

end Papers.arxiv_2607_02603
