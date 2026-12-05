module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manjil P. Saikia, Abhishek Sarma, "On the
   positivity of truncated pentagonal number series and some conjectures of Merca",
   arXiv:2609.25739 (v1), https://arxiv.org/abs/2609.25739. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_25739/README.md.
-/

public import PaperLib.NumberTheory.LSeries.LambertSeries.Basic
public import PaperLib.NumberTheory.QSeries.RestrictedPartition
public import Mathlib.Data.Nat.PadicValNat

import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.CoeffProd
import TauCeti.RingTheory.PowerSeries.PiTopology

/-!
# Core Definitions for $2$-Adic Exponents and Merca's Generating Series

Foundational arithmetic functions, formal power series inverses, and Merca's $2$-adic
restricted-partition generating series from Section 1 of Saikia and Sarma (`arXiv:2609.25739v1`):

- $2$-adic valuation `valTwo` ($\nu_2(m) = \max\{a \ge 0 : 2^a \mid m\}$), exponent sequences
  `halfExp` ($N_m = m(1 + \nu_2(m)/2)$) and `orbitExp` ($e(m) = 2 N_m = m(\nu_2(m) + 2)$),
  non-injectivity of `orbitExp` on $\mathbb{Z}_{\ge 1}$ (`not_injOn_orbitExp_Ici`), comparison with
  $N_{2n} = n(\nu_2(n) + 3)$ (`halfExp_two_mul`), and distinctness of the corresponding infinite
  products (`prodOneSubPow_halfExp_two_mul_ne`).
- Multiplicative inverse `invPentagonalSeries` ($1 / (q; q)_\infty$) over any commutative ring `R`,
  paired with `PowerSeries.invOneSubXPow` ($1 / (1 - q^m)$ for $m \ge 1$) from
  `PaperLib.NumberTheory.LambertSeries.Basic`.
- Merca's restricted-partition function `pNu` ($p_\nu(n)$), its explicit partition-cardinality
  characterization `pNu_eq_card_partition`, its generating series `pNuSeries`, and identities
  `\eqref{eq:pnu-def}`, `\eqref{eq:factor}`, and `\eqref{eq:pnu-closed}`.

## Main declarations

- `Papers.arxiv_2609_25739.valTwo`, `Papers.arxiv_2609_25739.valTwo_eq_padicValNat`,
  `Papers.arxiv_2609_25739.two_pow_dvd_iff_le_valTwo`,
  `Papers.arxiv_2609_25739.halfExp`, `Papers.arxiv_2609_25739.two_mul_halfExp`,
  `Papers.arxiv_2609_25739.halfExp_rat`, `Papers.arxiv_2609_25739.halfExp_two_mul`,
  `Papers.arxiv_2609_25739.orbitExp`, `Papers.arxiv_2609_25739.orbitExp_eq_two_mul_halfExp`,
  `Papers.arxiv_2609_25739.not_injective_orbitExp`,
  `Papers.arxiv_2609_25739.not_injOn_orbitExp_Ici`,
  `Papers.arxiv_2609_25739.prodOneSubPow_halfExp_two_mul_ne`.
- `Papers.arxiv_2609_25739.invPentagonalSeries`.
- `Papers.arxiv_2609_25739.pNu`, `Papers.arxiv_2609_25739.pNu_eq_card_partition`,
  `Papers.arxiv_2609_25739.pNuSeries`, `Papers.arxiv_2609_25739.hasProd_pNuSeries`,
  `Papers.arxiv_2609_25739.one_sub_X_pow_mul_geomFactor_pNu`,
  `Papers.arxiv_2609_25739.geomFactor_pNu_eq_quot`,
  `Papers.arxiv_2609_25739.hasProd_pNuSeries_quot`,
  `Papers.arxiv_2609_25739.pNuSeries_mul_pentagonalSeries`,
  `Papers.arxiv_2609_25739.pNuSeries_eq_prodOneSubPow_mul_inv`.

## Source correspondence

Corresponds to Section 1 (`edit.tex:90–220`, Eqs.
`\eqref{eq:epnt}`, `\eqref{eq:pnu-def}`, `\eqref{eq:factor}`, `\eqref{eq:pnu-closed}`, and Remark 2
at `edit.tex:208–217`) and the non-injectivity assertion of Remark 4 (`edit.tex:526–530`) in
`arXiv:2609.25739v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25739

open PowerSeries Nat.Partition PaperLib.PowerSeries
open scoped Finset PowerSeries.WithPiTopology

/-! ### 2-Adic Valuation and Exponent Sequences -/

/-- The $2$-adic valuation $\nu_2(m) = \max\{a \ge 0 : 2^a \mid m\}$ on `ℕ`. -/
noncomputable def valTwo (m : ℕ) : ℕ :=
  multiplicity 2 m

/-- Definitional unfolding of `valTwo`. -/
lemma valTwo_def (m : ℕ) : valTwo m = multiplicity 2 m := by rfl

/-- Identification of `valTwo m` with Mathlib's `padicValNat 2 m`. -/
theorem valTwo_eq_padicValNat (m : ℕ) : valTwo m = padicValNat 2 m :=
  Nat.padicValNat_def.symm

/-- Order-theoretic characterization $2^a \mid m \iff a \le \nu_2(m)$ for positive $m$. -/
theorem two_pow_dvd_iff_le_valTwo {m a : ℕ} (hm : m ≠ 0) :
    2 ^ a ∣ m ↔ a ≤ valTwo m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [valTwo_def]
  exact multiplicity_dvd_iff_le hm

@[simp, grind =]
lemma valTwo_zero : valTwo 0 = 0 := by
  simp [valTwo_def]

@[simp, grind =]
lemma valTwo_one : valTwo 1 = 0 := by
  simp [valTwo_def]

@[simp, grind =]
lemma valTwo_two : valTwo 2 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simp [valTwo_def]

@[simp, grind =]
lemma valTwo_two_pow (a : ℕ) : valTwo (2 ^ a) = a := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [valTwo_def, Nat.multiplicity_prime_pow]

/-- Additivity of `valTwo` on nonzero natural numbers. -/
lemma valTwo_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    valTwo (a * b) = valTwo a + valTwo b := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [valTwo_def, valTwo_def, valTwo_def, Nat.multiplicity_mul ha hb]

/-- Valuation of a power `valTwo (m ^ k) = k * valTwo m` for `m ≠ 0`. -/
lemma valTwo_pow {m : ℕ} (hm : m ≠ 0) (k : ℕ) : valTwo (m ^ k) = k * valTwo m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, valTwo_mul (pow_ne_zero k hm) hm, ih]
    ring

/-- Doubling increases `valTwo` by `1` for nonzero `m`. -/
lemma valTwo_two_mul {m : ℕ} (hm : m ≠ 0) : valTwo (2 * m) = valTwo m + 1 := by
  rw [valTwo_mul two_ne_zero hm, valTwo_two, add_comm]

/-- Adding `1` to `valTwo (2 * m)` gives `valTwo m + 2` for nonzero `m`. -/
lemma valTwo_two_mul_add_one {m : ℕ} (hm : m ≠ 0) : valTwo (2 * m) + 1 = valTwo m + 2 := by
  rw [valTwo_two_mul hm]

/-- Odd integers have zero $2$-adic valuation. -/
lemma valTwo_eq_zero_of_odd {u : ℕ} (hu : Odd u) : valTwo u = 0 := by
  have hnd : ¬ 2 ∣ u := fun hd ↦ (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr hd)
  rw [valTwo_def]
  exact multiplicity_eq_zero_of_not_dvd hnd

/-- Valuation of `2^a * u` for odd `u`. -/
lemma valTwo_two_pow_mul_odd {a u : ℕ} (hu : Odd u) : valTwo (2 ^ a * u) = a := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  rw [valTwo_mul (pow_ne_zero a two_ne_zero) hu0, valTwo_two_pow, valTwo_eq_zero_of_odd hu,
    add_zero]

/-- Multiplicative invariance of `valTwo` under odd factors. -/
lemma valTwo_odd_mul {u m : ℕ} (hu : Odd u) (hm : m ≠ 0) : valTwo (u * m) = valTwo m := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  rw [valTwo_mul hu0 hm, valTwo_eq_zero_of_odd hu, zero_add]

/-- `2 ^ valTwo m` divides `m`. -/
lemma two_pow_valTwo_dvd (m : ℕ) : 2 ^ valTwo m ∣ m := by
  rw [valTwo_def]
  exact pow_multiplicity_dvd 2 m

/-- `2 ^ (valTwo m + 1)` does not divide nonzero `m`. -/
lemma pow_succ_valTwo_not_dvd {m : ℕ} (hm : m ≠ 0) : ¬ 2 ^ (valTwo m + 1) ∣ m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [valTwo_def]
  exact pow_succ_multiplicity_not_dvd hm

/-- An odd multiple characterization: `valTwo m = 0` iff `m = 0` or `Odd m`. -/
lemma valTwo_eq_zero_iff (m : ℕ) : valTwo m = 0 ↔ m = 0 ∨ Odd m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · constructor
    · intro h
      right
      by_contra he
      rw [Nat.not_odd_iff_even, even_iff_two_dvd] at he
      have hpow := pow_succ_valTwo_not_dvd hm
      rw [h, zero_add, pow_one] at hpow
      exact hpow he
    · rintro (rfl | hodd)
      · contradiction
      · exact valTwo_eq_zero_of_odd hodd

/-- Merca's exponent $N_m = m (1 + \nu_2(m)/2) = m(\nu_2(m) + 2)/2 \in \mathbb{N}$. -/
noncomputable def halfExp (m : ℕ) : ℕ :=
  m * (valTwo m + 2) / 2

/-- Definitional unfolding of `halfExp`. -/
lemma halfExp_def (m : ℕ) : halfExp m = m * (valTwo m + 2) / 2 := by rfl

@[simp, grind =]
lemma halfExp_zero : halfExp 0 = 0 := by
  simp [halfExp_def]

/-- `2` always divides `m * (valTwo m + 2)`. -/
lemma two_dvd_mul_valTwo_add_two (m : ℕ) : 2 ∣ m * (valTwo m + 2) := by
  by_cases h2 : 2 ∣ m
  · exact dvd_mul_of_dvd_left h2 _
  · have hval : valTwo m = 0 := by
      rw [valTwo_def]
      exact multiplicity_eq_zero_of_not_dvd h2
    rw [hval, zero_add]
    exact dvd_mul_left 2 m

/-- Exact identity $2 N_m = m (\nu_2(m) + 2)$ for all $m \in \mathbb{N}$. -/
lemma two_mul_halfExp (m : ℕ) : 2 * halfExp m = m * (valTwo m + 2) := by
  rw [halfExp_def]
  exact Nat.mul_div_cancel' (two_dvd_mul_valTwo_add_two m)

/-- Rational formula $(N_m : \mathbb{Q}) = m (1 + \nu_2(m) / 2)$. -/
theorem halfExp_rat (m : ℕ) :
    (halfExp m : ℚ) = (m : ℚ) * (1 + (valTwo m : ℚ) / 2) := by
  have h : (2 : ℚ) * (halfExp m : ℚ) = (m : ℚ) * ((valTwo m : ℚ) + 2) := by
    exact_mod_cast two_mul_halfExp m
  linarith

/-- Even-index formula `N_{2n} = n * (ν_2(n) + 3)` for every `n : ℕ`. -/
theorem halfExp_two_mul (n : ℕ) : halfExp (2 * n) = n * (valTwo n + 3) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h2 : 2 * halfExp (2 * n) = 2 * (n * (valTwo n + 3)) := by
      rw [two_mul_halfExp, valTwo_two_mul hn]
      ring
    exact Nat.mul_left_cancel (by decide : 0 < 2) h2

@[simp, grind =] lemma halfExp_two : halfExp 2 = 3 := by
  simpa using halfExp_two_mul 1

@[simp, grind =] lemma halfExp_four : halfExp 4 = 8 := by
  simpa using halfExp_two_mul 2

@[simp, grind =] lemma halfExp_six : halfExp 6 = 9 := by
  have h := halfExp_two_mul 3
  rw [valTwo_eq_zero_of_odd (by decide : Odd 3)] at h
  simpa using h

@[simp, grind =] lemma halfExp_eight : halfExp 8 = 20 := by
  have h := halfExp_two_mul 4
  rw [show (4 : ℕ) = 2 ^ 2 by rfl, valTwo_two_pow] at h
  simpa using h

@[simp, grind =] lemma halfExp_ten : halfExp 10 = 15 := by
  have h := halfExp_two_mul 5
  rw [valTwo_eq_zero_of_odd (by decide : Odd 5)] at h
  simpa using h

@[simp, grind =] lemma halfExp_twelve : halfExp 12 = 24 := by
  have h := halfExp_two_mul 6
  rw [show (6 : ℕ) = 2 ^ 1 * 3 by decide, valTwo_two_pow_mul_odd (by decide : Odd 3)] at h
  simpa using h

/-- The exponent map $e(m) := 2 N_m = m (\nu_2(m) + 2)$ governing
$\prod_{m \ge 1}(1 - q^{2N_m})$. -/
noncomputable def orbitExp (m : ℕ) : ℕ :=
  m * (valTwo m + 2)

/-- Definitional unfolding of `orbitExp`. -/
lemma orbitExp_def (m : ℕ) : orbitExp m = m * (valTwo m + 2) := by rfl

@[simp, grind =]
lemma orbitExp_zero : orbitExp 0 = 0 := by
  simp [orbitExp_def]

/-- Exact equality $e(m) = 2 N_m$ for all $m \in \mathbb{N}$. -/
lemma orbitExp_eq_two_mul_halfExp (m : ℕ) : orbitExp m = 2 * halfExp m :=
  (two_mul_halfExp m).symm

/-- Multiplicative form $e(m) = (\nu_2(m) + 2) m$. -/
lemma orbitExp_eq_mul (m : ℕ) : orbitExp m = (valTwo m + 2) * m := by
  rw [orbitExp_def, mul_comm]

/-- `orbitExp` is strictly expanding on positive integers: `m < e(m)` for `1 ≤ m`. -/
lemma lt_orbitExp {m : ℕ} (hm : 1 ≤ m) : m < orbitExp m := by
  rw [orbitExp_def]
  nlinarith

@[simp, grind =] lemma orbitExp_one : orbitExp 1 = 2 := by simp [orbitExp_def]
@[simp, grind =] lemma orbitExp_two : orbitExp 2 = 6 := by simp [orbitExp_def]
@[simp, grind =] lemma orbitExp_three : orbitExp 3 = 6 := by
  rw [orbitExp_def, valTwo_eq_zero_of_odd (by decide : Odd 3)]
@[simp, grind =] lemma orbitExp_four : orbitExp 4 = 16 := by
  rw [orbitExp_def, show (4 : ℕ) = 2 ^ 2 by rfl, valTwo_two_pow]; decide
@[simp, grind =] lemma orbitExp_five : orbitExp 5 = 10 := by
  rw [orbitExp_def, valTwo_eq_zero_of_odd (by decide : Odd 5)]
@[simp, grind =] lemma orbitExp_six : orbitExp 6 = 18 := by
  rw [orbitExp_def, show (6 : ℕ) = 2 ^ 1 * 3 by decide, valTwo_two_pow_mul_odd (by decide : Odd 3)]
  decide

/-- Coincidence `e(2) = e(3) = 6` witnessing non-injectivity of `orbitExp`. -/
lemma orbitExp_two_eq_orbitExp_three : orbitExp 2 = orbitExp 3 := by
  rw [orbitExp_two, orbitExp_three]

/-- The exponent map `orbitExp` is not injective on positive integers (`e(2) = e(3) = 6`). -/
theorem not_injOn_orbitExp_Ici : ¬ Set.InjOn orbitExp (Set.Ici 1) := by
  intro hinj
  have h23 : (2 : ℕ) = 3 :=
    hinj (show 1 ≤ 2 by decide) (show 1 ≤ 3 by decide) orbitExp_two_eq_orbitExp_three
  exact absurd h23 (by decide)

/-- The exponent map `orbitExp` is not injective on `ℕ`. -/
theorem not_injective_orbitExp : ¬ Function.Injective orbitExp := fun hinj ↦
  not_injOn_orbitExp_Ici hinj.injOn

/-- Over any nontrivial commutative ring `R`, the infinite products
$\prod_{n \ge 1}(1 - q^{N_{2n}})$ and $\prod_{m \ge 1}(1 - q^{2N_m})$ are distinct formal
power series. -/
theorem prodOneSubPow_halfExp_two_mul_ne (R : Type*) [CommRing R] [Nontrivial R] :
    prodOneSubPow R (fun n ↦ halfExp (2 * n)) ≠ prodOneSubPow R (fun m ↦ 2 * halfExp m) := by
  intro h
  have hc := congrArg (fun f : R⟦X⟧ ↦ f.coeff 2) h
  have hL : (prodOneSubPow R (fun n ↦ halfExp (2 * n))).coeff 2 = 0 := by
    rw [coeff_prodOneSubPow, Finset.prod_range_succ, Finset.prod_range_one]
    rw [show halfExp (2 * (0 + 1)) = 3 from halfExp_two,
      show halfExp (2 * (1 + 1)) = 8 from halfExp_four]
    have hexp :
        ((1 : R⟦X⟧) - X ^ 3) * (1 - X ^ 8) =
          1 - X ^ 3 - X ^ 8 + X ^ 11 := by ring
    rw [hexp]
    simp [coeff_X_pow]
  have hR : (prodOneSubPow R (fun m ↦ 2 * halfExp m)).coeff 2 = -1 := by
    rw [coeff_prodOneSubPow, Finset.prod_range_succ, Finset.prod_range_one]
    rw [← orbitExp_eq_two_mul_halfExp, ← orbitExp_eq_two_mul_halfExp, zero_add,
      orbitExp_one, orbitExp_two]
    have hexp :
        ((1 : R⟦X⟧) - X ^ 2) * (1 - X ^ 6) =
          1 - X ^ 2 - X ^ 6 + X ^ 8 := by ring
    rw [hexp]
    simp [coeff_X_pow]
  rw [hL, hR] at hc
  exact one_ne_zero (neg_eq_zero.mp hc.symm)

/-! ### Multiplicative Inverse of Euler's Pentagonal Series -/

private lemma constantCoeff_pentagonalSeries (R : Type*) [CommRing R] :
    constantCoeff (pentagonalSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, show (0 : ℕ) = pentagonal 0 by simp [pentagonal_def],
    coeff_pentagonalSeries_pentagonal]
  simp

/-- The formal multiplicative inverse `1 / (q; q)_∞` in `R⟦X⟧` over any commutative ring `R`. -/
noncomputable def invPentagonalSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.invOfUnit (pentagonalSeries R) 1

/-- Definitional unfolding of `invPentagonalSeries`. -/
lemma invPentagonalSeries_def (R : Type*) [CommRing R] :
    invPentagonalSeries R = PowerSeries.invOfUnit (pentagonalSeries R) 1 := by rfl

@[simp, grind =]
lemma pentagonalSeries_mul_invPentagonalSeries (R : Type*) [CommRing R] :
    pentagonalSeries R * invPentagonalSeries R = 1 := by
  rw [invPentagonalSeries_def]
  exact PowerSeries.mul_invOfUnit (pentagonalSeries R) 1 (constantCoeff_pentagonalSeries R)

@[simp, grind =]
lemma invPentagonalSeries_mul_pentagonalSeries (R : Type*) [CommRing R] :
    invPentagonalSeries R * pentagonalSeries R = 1 := by
  rw [invPentagonalSeries_def]
  exact PowerSeries.invOfUnit_mul (pentagonalSeries R) 1 (constantCoeff_pentagonalSeries R)

@[simp, grind =]
lemma constantCoeff_invPentagonalSeries (R : Type*) [CommRing R] :
    constantCoeff (invPentagonalSeries R) = 1 := by
  rw [invPentagonalSeries_def, constantCoeff_invOfUnit, inv_one, Units.val_one]

@[simp, grind =]
lemma map_invPentagonalSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (invPentagonalSeries R) = invPentagonalSeries S := by
  have hmap_pent : PowerSeries.map φ (pentagonalSeries R) = pentagonalSeries S := by
    ext n
    rw [coeff_map]
    by_cases hn : n ∈ Set.range pentagonal
    · obtain ⟨r, rfl⟩ := hn
      simp [Int.coe_negOnePow]
    · simp [coeff_pentagonalSeries_eq_zero, hn]
  have h1 :
      PowerSeries.map φ (invPentagonalSeries R) * pentagonalSeries S = 1 := by
    rw [← hmap_pent, ← map_mul, invPentagonalSeries_mul_pentagonalSeries, map_one]
  calc
    PowerSeries.map φ (invPentagonalSeries R)
        = PowerSeries.map φ (invPentagonalSeries R) *
            (pentagonalSeries S * invPentagonalSeries S) := by
          rw [pentagonalSeries_mul_invPentagonalSeries, mul_one]
    _ = (PowerSeries.map φ (invPentagonalSeries R) * pentagonalSeries S) *
          invPentagonalSeries S := by ring
    _ = invPentagonalSeries S := by rw [h1, one_mul]

/-! ### Merca's Function `p_ν(n)` and Generating-Series Identities -/

/-- Merca's restricted-partition function $p_\nu(n)$, counting partitions of `n` in which each
part `m` appears at most $\nu_2(2m)$ times. -/
noncomputable def pNu (n : ℕ) : ℕ :=
  boundedRestrictedCount (fun _ ↦ True) (fun m ↦ valTwo (2 * m) + 1) n

/-- Definitional unfolding of `pNu`. -/
lemma pNu_def (n : ℕ) :
    pNu n = boundedRestrictedCount (fun _ ↦ True) (fun m ↦ valTwo (2 * m) + 1) n := by rfl

/-- Explicit partition-cardinality characterization of `pNu n`: partitions of `n` in which every
part `m` appears at most `valTwo (2 * m)` times. -/
theorem pNu_eq_card_partition (n : ℕ) :
    pNu n = Nat.card {p : n.Partition // ∀ m ∈ p.parts, p.parts.count m ≤ valTwo (2 * m)} := by
  rw [pNu_def, boundedRestrictedCount_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun p ↦ ?_)
  refine ⟨fun h m hm ↦ Nat.lt_succ_iff.mp (h m hm).2,
    fun h m hm ↦ ⟨trivial, Nat.lt_succ_iff.mpr (h m hm)⟩⟩

@[simp, grind =]
lemma pNu_zero : pNu 0 = 1 := by
  rw [pNu_def, boundedRestrictedCount_zero]

/-- Ordinary generating series $\sum_{n \ge 0} p_\nu(n) X^n \in R[\![X]\!]$. -/
noncomputable def pNuSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (pNu n : R)

/-- Definitional unfolding of `pNuSeries`. -/
lemma pNuSeries_def (R : Type*) [Semiring R] :
    pNuSeries R = PowerSeries.mk fun n ↦ (pNu n : R) := by rfl

@[simp, grind =]
lemma coeff_pNuSeries (R : Type*) [Semiring R] (n : ℕ) :
    (pNuSeries R).coeff n = (pNu n : R) :=
  PowerSeries.coeff_mk n _

@[simp, grind =]
lemma constantCoeff_pNuSeries (R : Type*) [Semiring R] :
    constantCoeff (pNuSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_pNuSeries, pNu_zero, Nat.cast_one]

@[simp, grind =]
lemma map_pNuSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    PowerSeries.map φ (pNuSeries R) = pNuSeries S := by
  ext n
  simp

/-- Equivalence between `pNuSeries R` and `boundedRestrictedSeries`. -/
lemma pNuSeries_eq_boundedRestrictedSeries (R : Type*) [Semiring R] :
    pNuSeries R = boundedRestrictedSeries R (fun _ ↦ True) (fun m ↦ valTwo (2 * m) + 1) := by
  ext n
  rw [coeff_pNuSeries, coeff_boundedRestrictedSeries, pNu_def]

/-- Infinite product representation
$\sum_{n \ge 0} p_\nu(n) q^n = \prod_{m \ge 1} \sum_{j = 0}^{\nu_2(2m)} q^{m j}$
in `PowerSeries.WithPiTopology`. -/
theorem hasProd_pNuSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd
      (fun m : ℕ ↦ ∑ j ∈ Finset.range (valTwo (2 * (m + 1)) + 1),
        (X : R⟦X⟧) ^ ((m + 1) * j))
      (pNuSeries R) := by
  rw [pNuSeries_eq_boundedRestrictedSeries]
  have hb : ∀ m, 1 ≤ m → 1 ≤ valTwo (2 * m) + 1 := fun _ _ ↦ Nat.le_add_left 1 _
  have h := hasProd_boundedRestrictedSeries R (fun _ ↦ True) (fun m ↦ valTwo (2 * m) + 1) hb
  convert h using 2 with m
  rw [ite_eq_left trivial, geomFactor_def]

/-- Infinite `tprod` product representation of `pNuSeries R` over any Hausdorff commutative ring
`R`. -/
theorem tprod_pNuSeries (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    pNuSeries R =
      ∏' m : ℕ, ∑ j ∈ Finset.range (valTwo (2 * (m + 1)) + 1),
        (X : R⟦X⟧) ^ ((m + 1) * j) :=
  (hasProd_pNuSeries R).tprod_eq.symm

/-- Denominator-free geometric factor identity
$(1 - q^m)(1 + q^m + \cdots + q^{\nu_2(2m) m}) = 1 - q^{e(m)}$ for $m \ge 1$. -/
theorem one_sub_X_pow_mul_geomFactor_pNu (R : Type*) [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    (1 - (X : R⟦X⟧) ^ m) * geomFactor R m (valTwo (2 * m) + 1) =
      1 - (X : R⟦X⟧) ^ orbitExp m := by
  rw [one_sub_X_pow_mul_geomFactor, valTwo_two_mul_add_one (by omega), orbitExp_eq_mul]

/-- Quotient geometric factor identity
$1 + q^m + \cdots + q^{\nu_2(2m) m} = (1 - q^{e(m)}) / (1 - q^m)$ for $m \ge 1$. -/
theorem geomFactor_pNu_eq_quot (R : Type*) [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    geomFactor R m (valTwo (2 * m) + 1) =
      (1 - (X : R⟦X⟧) ^ orbitExp m) * invOneSubXPow R m := by
  calc
    geomFactor R m (valTwo (2 * m) + 1)
        = (invOneSubXPow R m * (1 - (X : R⟦X⟧) ^ m)) * geomFactor R m (valTwo (2 * m) + 1) := by
          rw [mul_one_sub_X_pow_invOneSubXPow (Nat.ne_of_gt hm), one_mul]
    _ = invOneSubXPow R m * ((1 - (X : R⟦X⟧) ^ m) * geomFactor R m (valTwo (2 * m) + 1)) := by
          ring
    _ = (1 - (X : R⟦X⟧) ^ orbitExp m) * invOneSubXPow R m := by
          rw [one_sub_X_pow_mul_geomFactor_pNu R hm, mul_comm]

/-- Quotient-factor infinite product representation
$\sum_{n \ge 0} p_\nu(n) q^n = \prod_{m \ge 1} \frac{1 - q^{e(m)}}{1 - q^m}$
in `PowerSeries.WithPiTopology`. -/
theorem hasProd_pNuSeries_quot (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd
      (fun m : ℕ ↦ (1 - (X : R⟦X⟧) ^ orbitExp (m + 1)) * invOneSubXPow R (m + 1))
      (pNuSeries R) := by
  have h := hasProd_pNuSeries R
  convert h using 2 with m
  rw [← geomFactor_pNu_eq_quot R (Nat.succ_pos m), geomFactor_def]

/-- Denominator-free generating-series identity
$\left(\sum_{n \ge 0} p_\nu(n) q^n\right) (q; q)_\infty = \prod_{m \ge 1}(1 - q^{2 N_m})$. -/
theorem pNuSeries_mul_pentagonalSeries (R : Type*) [CommRing R] :
    pNuSeries R * pentagonalSeries R = prodOneSubPow R (fun m ↦ 2 * halfExp m) := by
  rw [pNuSeries_eq_boundedRestrictedSeries]
  have hfun : (fun m ↦ 2 * halfExp m) = orbitExp :=
    funext fun m ↦ (orbitExp_eq_two_mul_halfExp m).symm
  rw [hfun]
  refine boundedRestrictedSeries_mul_pentagonalSeries R
    (fun m hm ↦ (lt_orbitExp hm).le) fun m hm ↦ ?_
  rw [valTwo_two_mul_add_one (by omega), orbitExp_eq_mul]

/-- Quotient generating-series identity
$\sum_{n \ge 0} p_\nu(n) q^n = \frac{1}{(q; q)_\infty} \prod_{m \ge 1}(1 - q^{2 N_m})$. -/
theorem pNuSeries_eq_prodOneSubPow_mul_inv (R : Type*) [CommRing R] :
    pNuSeries R = prodOneSubPow R (fun m ↦ 2 * halfExp m) * invPentagonalSeries R := by
  calc
    pNuSeries R = pNuSeries R * (pentagonalSeries R * invPentagonalSeries R) := by
      rw [pentagonalSeries_mul_invPentagonalSeries, mul_one]
    _ = (pNuSeries R * pentagonalSeries R) * invPentagonalSeries R := by ring
    _ = prodOneSubPow R (fun m ↦ 2 * halfExp m) * invPentagonalSeries R := by
      rw [pNuSeries_mul_pentagonalSeries]

end Papers.arxiv_2609_25739
