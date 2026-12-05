module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Enkai Zhang, "Sharp order-preserving integer models for short additive equalities",
arXiv:2609.08915, https://arxiv.org/abs/2609.08915. Original paper copyright (c) 2026 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2609_08915.Elementary

import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four-Letter Relation-Free Minimum Diameter `L_4(q)`

Construction of the rank-zero optimal four-letter ruler `T_q` (`rankZeroFourModel`), proof that
it has no short `q`-relation for `q ≥ 2` (`M-thm:sharp-four-model`, rank `0`), self-contained
two-dimensional Minkowski convex-body + odd-`q` parity proof of the sharp lower bound
`L_4(q) ≥ (q + 1) * (q + 2) / 2 + [q odd]` (`M-rem:four-ranks`, `S-supp:tables`), and exact
table evaluations for `q = 2, …, 8` (`S-tab:L4`) from Enkai Zhang,
*Sharp order-preserving integer models for short additive equalities* (`arXiv:2609.08915`).

## Main declarations

- `rankZeroFourModel`, `alphabetDiam_rankZeroFourModel`, `hasNoShortRelInt_rankZeroFourModel`,
  `minRelFreeDiam_four_le`, `alphabetDiam_rankZeroFourModel_le`, `minRelFreeDiam_four_le_mul_succ`.
- `le_minRelFreeDiam_four`, `minRelFreeDiam_four_eq`, `minRelFreeDiam_four_eq_choose`,
  `minRelFreeDiam_four_table`, `rankZeroFourModel_table`.

## Source correspondence

- `M-thm:sharp-four-model` (rank `0`, lines 609–640): `rankZeroFourModel`,
  `hasNoShortRelInt_rankZeroFourModel`, `alphabetDiam_rankZeroFourModel_le`.
- `M-rem:four-ranks` (lines 665–677): `minRelFreeDiam_four_eq`, `minRelFreeDiam_four_eq_choose`.
- `S-supp:tables`, `S-tab:L4` (lines 2237–2270): `minRelFreeDiam_four_table`,
  `rankZeroFourModel_table`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_08915

section RankZeroRuler

/-- The optimal four-letter rank-zero ruler `T_q = {0, 1, b, b + d}` where
`b = q * (q + 1) / 2 + 1` and `d = q` (`q` even) or `d = q + 1` (`q` odd). -/
def rankZeroFourModel (q : ℕ) : Fin 4 → ℤ :=
  ![0, 1, ((q * (q + 1) / 2 + 1 : ℕ) : ℤ),
    ((q * (q + 1) / 2 + 1 + if Even q then q else q + 1 : ℕ) : ℤ)]

/-- Definitional unfolding of `rankZeroFourModel`. -/
theorem rankZeroFourModel_def (q : ℕ) : rankZeroFourModel q =
    ![0, 1, ((q * (q + 1) / 2 + 1 : ℕ) : ℤ),
      ((q * (q + 1) / 2 + 1 + if Even q then q else q + 1 : ℕ) : ℤ)] := rfl

@[simp, grind =] theorem rankZeroFourModel_zero (q : ℕ) : rankZeroFourModel q 0 = 0 := rfl
@[simp, grind =] theorem rankZeroFourModel_one (q : ℕ) : rankZeroFourModel q 1 = 1 := rfl
@[simp, grind =] theorem rankZeroFourModel_two (q : ℕ) :
    rankZeroFourModel q 2 = ((q * (q + 1) / 2 + 1 : ℕ) : ℤ) := rfl
@[simp, grind =] theorem rankZeroFourModel_three (q : ℕ) :
    rankZeroFourModel q 3 = ((q * (q + 1) / 2 + 1 + if Even q then q else q + 1 : ℕ) : ℤ) := rfl

private lemma tri_succ_eq (q : ℕ) :
    (q + 1) * (q + 2) / 2 = q * (q + 1) / 2 + (q + 1) := by
  have h : (q + 1) * (q + 2) = q * (q + 1) + 2 * (q + 1) := by ring
  rw [h, Nat.add_mul_div_left _ _ zero_lt_two]

/-- The diameter of `rankZeroFourModel q` is `(q + 1) * (q + 2) / 2 + [q odd]`. -/
theorem alphabetDiam_rankZeroFourModel (q : ℕ) :
    alphabetDiam (rankZeroFourModel q) =
      (q + 1) * (q + 2) / 2 + if q % 2 = 1 then 1 else 0 := by
  rw [alphabetDiam_succ, show (Fin.last 3 : Fin 4) = 3 from rfl,
    rankZeroFourModel_three, rankZeroFourModel_zero, sub_zero, Int.toNat_natCast, tri_succ_eq]
  rcases Nat.mod_two_eq_zero_or_one q with h | h
  · simp [Nat.even_iff.mpr h, h]; omega
  · have ho : ¬Even q := fun he ↦ by rw [Nat.even_iff] at he; omega
    simp [ho, h]; omega

/-- Binomial-coefficient form of `alphabetDiam (rankZeroFourModel q)`. -/
theorem alphabetDiam_rankZeroFourModel_choose (q : ℕ) :
    alphabetDiam (rankZeroFourModel q) =
      Nat.choose (q + 2) 2 + if q % 2 = 1 then 1 else 0 := by
  rw [alphabetDiam_rankZeroFourModel, Nat.choose_two_right, show q + 2 - 1 = q + 1 by omega,
    mul_comm]

/-- For `q ≥ 2`, `rankZeroFourModel q` is strictly increasing. -/
theorem strictMono_rankZeroFourModel {q : ℕ} (hq : 2 ≤ q) : StrictMono (rankZeroFourModel q) := by
  have hb : 1 < q * (q + 1) / 2 + 1 := by
    rw [Nat.lt_add_one_iff, Nat.le_div_iff_mul_le zero_lt_two]; nlinarith
  have h01 : rankZeroFourModel q 0 < rankZeroFourModel q 1 := by simp
  have h12 : rankZeroFourModel q 1 < rankZeroFourModel q 2 := by
    simp only [rankZeroFourModel_one, rankZeroFourModel_two]; exact_mod_cast hb
  have h23 : rankZeroFourModel q 2 < rankZeroFourModel q 3 := by
    simp only [rankZeroFourModel_two, rankZeroFourModel_three]
    norm_cast; split_ifs <;> omega
  exact Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> assumption

/-- `rankZeroFourModel q` is always a primitive integer alphabet. -/
theorem isPrimitiveAlphabet_rankZeroFourModel (q : ℕ) :
    IsPrimitiveAlphabet (rankZeroFourModel q) := by
  rw [isPrimitiveAlphabet_iff]
  refine ⟨rfl, Nat.dvd_one.mp ?_⟩
  exact Finset.gcd_dvd (f := fun i : Fin 4 ↦ (rankZeroFourModel q i).natAbs) (Finset.mem_univ 1)

private lemma rankZeroFourModel_no_rel_aux {q : ℕ} (hq : 2 ≤ q) {δ : Fin 4 → ℤ}
    (hbal : IsBalanced δ) (hmass : balancedMass δ ≤ q)
    (hdot : dotInt (rankZeroFourModel q) δ = 0) (hu : 0 < δ 2 + δ 3) : False := by
  let b : ℤ := ((q * (q + 1) / 2 + 1 : ℕ) : ℤ)
  let d : ℤ := ((if Even q then q else q + 1 : ℕ) : ℤ)
  have hd_lo : (q : ℤ) ≤ d := by dsimp [d]; split_ifs <;> omega
  have hb_gt : (q : ℤ) < b := by
    have hbN : q < q * (q + 1) / 2 + 1 := by
      rw [Nat.lt_add_one_iff, Nat.le_div_iff_mul_le zero_lt_two]; nlinarith
    dsimp [b]; exact_mod_cast hbN
  have h2b : 2 * b = (q : ℤ) * ((q : ℤ) + 1) + 2 := by
    obtain ⟨t, ht⟩ : 2 ∣ q * (q + 1) := by
      rcases Nat.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (2 * k + 1), by ring⟩
      · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
    have ht' : q * (q + 1) / 2 = t := by rw [ht, Nat.mul_div_cancel_left _ zero_lt_two]
    have htZ : (q : ℤ) * ((q : ℤ) + 1) = 2 * (t : ℤ) := by exact_mod_cast ht
    dsimp [b]; omega
  have hdot_eq : δ 1 + b * (δ 2 + δ 3) + d * δ 3 = 0 := by
    rw [dotInt_def, Fin.sum_univ_four, rankZeroFourModel_zero, rankZeroFourModel_one,
      rankZeroFourModel_two, rankZeroFourModel_three] at hdot
    have hbd : ((q * (q + 1) / 2 + 1 + if Even q then q else q + 1 : ℕ) : ℤ) = b + d := by
      dsimp [b, d]
    rw [hbd] at hdot; linarith
  have hmass_pos : (balancedMass δ : ℤ) =
      max (δ 0) 0 + max (δ 1) 0 + max (δ 2) 0 + max (δ 3) 0 := by
    rw [balancedMass_cast_eq, Fin.sum_univ_four]
  have hmass_neg : (balancedMass (-δ) : ℤ) =
      max (-δ 0) 0 + max (-δ 1) 0 + max (-δ 2) 0 + max (-δ 3) 0 := by
    rw [balancedMass_cast_eq, Fin.sum_univ_four]; simp
  rw [hbal.balancedMass_neg_eq] at hmass_neg
  have hM1 : |δ 1| ≤ (q : ℤ) := by
    have h1 : |δ 1| ≤ (balancedMass δ : ℤ) := by
      have hna := hbal.natAbs_le_balancedMass 1
      rcases le_total 0 (δ 1) with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_nonpos h]; omega
    have hqZ : (balancedMass δ : ℤ) ≤ q := Int.ofNat_le.mpr hmass; omega
  have hz_neg : δ 3 < 0 := by
    by_contra hz0
    have hbu : b ≤ b * (δ 2 + δ 3) := le_mul_of_one_le_right (by omega) hu
    have hdz : 0 ≤ d * δ 3 := mul_nonneg (by omega) (by omega : 0 ≤ δ 3)
    omega
  let u : ℤ := δ 2 + δ 3; let w : ℤ := -δ 3
  have hy_eq : δ 2 = u + w := by dsimp [u, w]; omega
  have hx_eq : δ 1 = d * w - b * u := by
    have : δ 1 + b * u + d * (-w) = 0 := by simpa [u, w] using hdot_eq
    linarith
  have hM_uw : u + w ≤ (q : ℤ) := by
    have := le_max_left (δ 2) 0; have := le_max_right (δ 0) 0
    have := le_max_right (δ 1) 0; have := le_max_right (δ 3) 0; omega
  have hM_wx : w - δ 1 ≤ (q : ℤ) := by
    have := le_max_left (-δ 1) 0; have : w ≤ max (-δ 3) 0 := le_max_left _ _
    have := le_max_right (-δ 0) 0; have := le_max_right (-δ 2) 0; omega
  have hu_le1 : u * (b + d - 1) ≤ d * q := by
    have : b * u ≤ (d - 1) * w + q := by linarith
    have : (d - 1) * w ≤ (d - 1) * ((q : ℤ) - u) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    linarith
  have hu_lt2 : d * (q : ℤ) < 2 * (b + d - 1) := by
    have hqd : 2 * (b + d - 1) - d * (q : ℤ) = (q : ℤ) * ((q : ℤ) + 1 - d) + 2 * d := by
      linarith [h2b]
    have hpos : 0 < (q : ℤ) * ((q : ℤ) + 1 - d) + 2 * d := by
      dsimp [d]; split_ifs <;> [nlinarith; (push_cast; nlinarith)]
    omega
  have hu1 : u = 1 := by
    by_contra hne
    have : 2 * (b + d - 1) ≤ u * (b + d - 1) :=
      mul_le_mul_of_nonneg_right (by omega : 2 ≤ u) (by omega : 0 ≤ b + d - 1)
    omega
  let r : ℤ := (q / 2 : ℕ); let eps : ℤ := (q % 2 : ℕ)
  have hq_div : (q : ℤ) = 2 * r + eps := by dsimp [r, eps]; omega
  have heps : eps = 0 ∨ eps = 1 := by dsimp [eps]; omega
  have hd_eq : d = 2 * r + 2 * eps := by
    dsimp [d, r, eps]
    rcases Nat.mod_two_eq_zero_or_one q with h | h
    · simp [Nat.even_iff.mpr h]; omega
    · have ho : ¬Even q := fun he ↦ by rw [Nat.even_iff] at he; omega
      simp [ho]; omega
  have hb_eq : b = d * r + r + 1 + eps := by
    have h2b' : 2 * b = 2 * (d * r + r + 1 + eps) := by
      rcases heps with he0 | he1 <;>
        [rw [h2b, hq_div, hd_eq, he0]; rw [h2b, hq_div, hd_eq, he1]] <;> ring
    omega
  by_cases hwr : w ≤ r
  · have : (d - 1) * w ≤ (d - 1) * r := mul_le_mul_of_nonneg_left hwr (by omega)
    have hwx : w - δ 1 = b - (d - 1) * w := by rw [hx_eq, hu1]; ring
    have hbd_val : b - (d - 1) * r = (q : ℤ) + 1 := by linarith [hb_eq, hd_eq, hq_div]
    omega
  · have : (d + 1) * (r + 1) ≤ (d + 1) * w := mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hx_ge : (d + 1) * (r + 1) + 1 - b ≤ 1 + w + δ 1 := by rw [hx_eq, hu1]; linarith
    have hval : (d + 1) * (r + 1) + 1 - b = (q : ℤ) + 1 := by
      have : 2 * ((d + 1) * (r + 1) + 1 - b) = 2 * ((q : ℤ) + 1) := by
        rcases heps with he0 | he1 <;>
          [rw [hb_eq, hd_eq, hq_div, he0]; rw [hb_eq, hd_eq, hq_div, he1]] <;> ring
      omega
    have hM_xuw : 1 + w + δ 1 ≤ (q : ℤ) := by
      have := le_max_left (δ 1) 0
      have : 1 + w ≤ max (δ 2) 0 := by rw [hy_eq, hu1]; exact le_max_left _ _
      have := le_max_right (δ 0) 0; have := le_max_right (δ 3) 0; omega
    omega

/-- **`M-thm:sharp-four-model` (rank 0)**: for `q ≥ 2`, `rankZeroFourModel q` has no nonzero
balanced `q`-relation. -/
theorem hasNoShortRelInt_rankZeroFourModel {q : ℕ} (hq : 2 ≤ q) :
    HasNoShortRelInt q (rankZeroFourModel q) := by
  refine hasNoShortRelInt_iff.mpr ⟨strictMono_rankZeroFourModel hq, fun δ hbal hmass hdot ↦ ?_⟩
  by_contra hne
  let d : ℤ := ((if Even q then q else q + 1 : ℕ) : ℤ)
  have hd_ge : (q : ℤ) ≤ d := by dsimp [d]; split_ifs <;> omega
  have hdot_eq : δ 1 + ((q * (q + 1) / 2 + 1 : ℕ) : ℤ) * (δ 2 + δ 3) + d * δ 3 = 0 := by
    rw [dotInt_def, Fin.sum_univ_four, rankZeroFourModel_zero, rankZeroFourModel_one,
      rankZeroFourModel_two, rankZeroFourModel_three] at hdot
    have hbd : ((q * (q + 1) / 2 + 1 + if Even q then q else q + 1 : ℕ) : ℤ) =
        ((q * (q + 1) / 2 + 1 : ℕ) : ℤ) + d := by dsimp [d]
    rw [hbd] at hdot; linarith
  have hbal_eq : δ 0 + δ 1 + δ 2 + δ 3 = 0 := by
    simpa [Fin.sum_univ_four] using (isBalanced_iff δ).mp hbal
  rcases lt_trichotomy (δ 2 + δ 3) 0 with hlt | heq | hgt
  · exact rankZeroFourModel_no_rel_aux hq hbal.neg (by rwa [hbal.balancedMass_neg_eq])
      (by rw [dotInt_neg_right, hdot, neg_zero]) (by simp; omega)
  · have h1 : δ 1 = -(d * δ 3) := by rw [heq] at hdot_eq; linarith
    have h2 : δ 2 = -δ 3 := by omega
    have h0 : δ 0 = d * δ 3 := by omega
    have hz0 : δ 3 ≠ 0 := fun hz ↦ hne (by ext i; fin_cases i <;> simp [h0, h1, h2, hz])
    have h2m : 2 * balancedMass δ =
        (δ 0).natAbs + (δ 1).natAbs + (δ 2).natAbs + (δ 3).natAbs := by
      rw [hbal.two_mul_balancedMass_eq_sum_natAbs, Fin.sum_univ_four]
    have hdz : ((q : ℤ) + 1) * (δ 3).natAbs ≤ (d + 1) * (δ 3).natAbs :=
      mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
    have hnat : ((d * δ 3).natAbs : ℤ) = d * (δ 3).natAbs := by
      rw [Int.natAbs_mul, Nat.cast_mul, Int.natAbs_of_nonneg (by omega : 0 ≤ d)]
    have hnat' : ((-(d * δ 3)).natAbs : ℤ) = d * (δ 3).natAbs := by rw [Int.natAbs_neg, hnat]
    have hsumZ : 2 * (balancedMass δ : ℤ) = 2 * ((d + 1) * (δ 3).natAbs) := by
      have : (2 * balancedMass δ : ℤ) =
          (δ 0).natAbs + (δ 1).natAbs + (δ 2).natAbs + (δ 3).natAbs := by exact_mod_cast h2m
      rw [this, h0, h1, h2, hnat, hnat', Int.natAbs_neg]; ring
    have hz_pos : 0 < (δ 3).natAbs := Int.natAbs_pos.mpr hz0
    have hprod : (q : ℤ) + 1 ≤ ((q : ℤ) + 1) * (δ 3).natAbs :=
      le_mul_of_one_le_right (by omega) (by omega)
    omega
  · exact rankZeroFourModel_no_rel_aux hq hbal hmass hdot hgt

/-- Upper bound `L_4(q) ≤ (q + 1) * (q + 2) / 2 + [q odd]` for `q ≥ 2`. -/
theorem minRelFreeDiam_four_le {q : ℕ} (hq : 2 ≤ q) :
    minRelFreeDiam 4 q ≤ (q + 1) * (q + 2) / 2 + if q % 2 = 1 then 1 else 0 :=
  (minRelFreeDiam_le (hasNoShortRelInt_rankZeroFourModel hq)).trans_eq
    (alphabetDiam_rankZeroFourModel q)

/-- For `q ≥ 2`, `alphabetDiam (rankZeroFourModel q) ≤ q * (q + 1)`. -/
theorem alphabetDiam_rankZeroFourModel_le {q : ℕ} (hq : 2 ≤ q) :
    alphabetDiam (rankZeroFourModel q) ≤ q * (q + 1) := by
  rw [alphabetDiam_rankZeroFourModel]
  rcases Nat.eq_or_lt_of_le hq with rfl | hq3
  · decide
  · obtain ⟨k, rfl⟩ : ∃ k, q = k + 3 := ⟨q - 3, by omega⟩
    have htri : (k + 3 + 1) * (k + 3 + 2) + 2 ≤ 2 * ((k + 3) * (k + 3 + 1)) := by nlinarith
    have hdiv : 2 * ((k + 3 + 1) * (k + 3 + 2) / 2) ≤ (k + 3 + 1) * (k + 3 + 2) :=
      Nat.mul_div_le _ 2
    split_ifs <;> omega

/-- `L_4(q) ≤ q * (q + 1)` for `q ≥ 2`. -/
theorem minRelFreeDiam_four_le_mul_succ {q : ℕ} (hq : 2 ≤ q) :
    minRelFreeDiam 4 q ≤ q * (q + 1) :=
  (minRelFreeDiam_le (hasNoShortRelInt_rankZeroFourModel hq)).trans
    (alphabetDiam_rankZeroFourModel_le hq)

end RankZeroRuler

section LowerBoundMinkowski

open MeasureTheory MeasureTheory.Measure Module
open scoped ENNReal

private def pOpen (a b c : ℤ) (N : ℝ) : Set (Fin 2 → ℝ) :=
  {v | |v 0| + |v 1| + |((a : ℝ) / (c : ℝ)) * v 0 + ((b : ℝ) / (c : ℝ)) * v 1| +
    |(((c : ℝ) - (a : ℝ)) / (c : ℝ)) * v 0 + (((c : ℝ) - (b : ℝ)) / (c : ℝ)) * v 1| < 2 * N}

private def pOpenProd (a b c : ℤ) (N : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.1| + |p.2| + |((a : ℝ) / (c : ℝ)) * p.1 + ((b : ℝ) / (c : ℝ)) * p.2| +
    |(((c : ℝ) - (a : ℝ)) / (c : ℝ)) * p.1 + (((c : ℝ) - (b : ℝ)) / (c : ℝ)) * p.2| < 2 * N}

private lemma isOpen_pOpenProd (a b c : ℤ) (N : ℝ) : IsOpen (pOpenProd a b c N) := by
  refine isOpen_Iio.preimage (f := fun p : ℝ × ℝ ↦ |p.1| + |p.2| +
    |((a : ℝ) / (c : ℝ)) * p.1 + ((b : ℝ) / (c : ℝ)) * p.2| +
    |(((c : ℝ) - (a : ℝ)) / (c : ℝ)) * p.1 + (((c : ℝ) - (b : ℝ)) / (c : ℝ)) * p.2|) ?_
  fun_prop

private lemma pOpen_symm {a b c : ℤ} {N : ℝ} {v : Fin 2 → ℝ} (hv : v ∈ pOpen a b c N) :
    -v ∈ pOpen a b c N := by
  simpa only [pOpen, Set.mem_ofPred_eq, Pi.neg_apply, abs_neg, mul_neg, ← neg_add] using hv

private lemma abs_comb_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : ℝ) :
    |s * x + t * y| ≤ s * |x| + t * |y| :=
  (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht])

private lemma pOpen_convex (a b c : ℤ) (N : ℝ) : Convex ℝ (pOpen a b c N) := by
  intro u hu v hv s t hs ht hst
  have h0 := abs_comb_le hs ht (u 0) (v 0)
  have h1 := abs_comb_le hs ht (u 1) (v 1)
  have h2 : |((a : ℝ) / c) * (s * u 0 + t * v 0) + ((b : ℝ) / c) * (s * u 1 + t * v 1)| ≤
      s * |((a : ℝ) / c) * u 0 + ((b : ℝ) / c) * u 1| +
      t * |((a : ℝ) / c) * v 0 + ((b : ℝ) / c) * v 1| := by
    rw [show ((a : ℝ) / c) * (s * u 0 + t * v 0) + ((b : ℝ) / c) * (s * u 1 + t * v 1) =
      s * (((a : ℝ) / c) * u 0 + ((b : ℝ) / c) * u 1) +
      t * (((a : ℝ) / c) * v 0 + ((b : ℝ) / c) * v 1) by ring]
    exact abs_comb_le hs ht _ _
  have h3 : |(((c : ℝ) - a) / c) * (s * u 0 + t * v 0) +
        (((c : ℝ) - b) / c) * (s * u 1 + t * v 1)| ≤
      s * |(((c : ℝ) - a) / c) * u 0 + (((c : ℝ) - b) / c) * u 1| +
      t * |(((c : ℝ) - a) / c) * v 0 + (((c : ℝ) - b) / c) * v 1| := by
    rw [show (((c : ℝ) - a) / c) * (s * u 0 + t * v 0) +
        (((c : ℝ) - b) / c) * (s * u 1 + t * v 1) =
      s * ((((c : ℝ) - a) / c) * u 0 + (((c : ℝ) - b) / c) * u 1) +
      t * ((((c : ℝ) - a) / c) * v 0 + (((c : ℝ) - b) / c) * v 1) by ring]
    exact abs_comb_le hs ht _ _
  simp only [pOpen, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
  have hcomb : s * (|u 0| + |u 1| + |((a : ℝ) / c) * u 0 + ((b : ℝ) / c) * u 1| +
      |(((c : ℝ) - a) / c) * u 0 + (((c : ℝ) - b) / c) * u 1|) +
      t * (|v 0| + |v 1| + |((a : ℝ) / c) * v 0 + ((b : ℝ) / c) * v 1| +
      |(((c : ℝ) - a) / c) * v 0 + (((c : ℝ) - b) / c) * v 1|) < s * (2 * N) + t * (2 * N) := by
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · have ht1 : t = 1 := by linarith
      rw [ht1]; linarith
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu hs_pos)
        (mul_le_mul_of_nonneg_left hv.le ht)
  linarith [show s * (2 * N) + t * (2 * N) = 2 * N by rw [← add_mul, hst, one_mul]]

private lemma pOpenProd_neg_iff (a b c : ℤ) (N x y : ℝ) :
    (-x, -y) ∈ pOpenProd a b c N ↔ (x, y) ∈ pOpenProd a b c N := by
  simp only [pOpenProd, Set.mem_ofPred_eq, mul_neg, ← neg_add, abs_neg]

private lemma prodMk_preimage_pOpenProd_ge {a b c : ℤ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    {N x : ℝ} (hN : 0 < N) (hx : N ≤ x) : Prod.mk x ⁻¹' pOpenProd a b c N = ∅ := by
  ext y
  simp only [Set.mem_preimage, pOpenProd, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
    not_lt]
  have hcR : (0 : ℝ) < c := Int.cast_pos.mpr (by omega)
  have h1 : |x + y| ≤ |((a : ℝ) / c) * x + ((b : ℝ) / c) * y| +
      |(((c : ℝ) - a) / c) * x + (((c : ℝ) - b) / c) * y| := by
    rw [show x + y = (((a : ℝ) / c) * x + ((b : ℝ) / c) * y) +
      ((((c : ℝ) - a) / c) * x + (((c : ℝ) - b) / c) * y) by field_simp; ring]
    exact abs_add_le _ _
  have h2 : |x| ≤ |y| + |x + y| := by simpa [add_comm] using abs_sub (x + y) y
  have hxabs : x = |x| := (abs_of_nonneg (by linarith)).symm
  linarith

private noncomputable def sliceLower (a b c : ℤ) (N x : ℝ) : ℝ :=
  max (-N) ((((c : ℝ) - (a : ℝ)) * x - (c : ℝ) * N) / (b : ℝ))

private lemma prodMk_preimage_pOpenProd_eq_Ioo {a b c : ℤ} (ha : 0 < a) (hab : a < b)
    (hbc : b < c) {N x : ℝ} (hN : 0 < N) (hx0 : 0 ≤ x) (hxN : x < N) :
    Prod.mk x ⁻¹' pOpenProd a b c N = Set.Ioo (sliceLower a b c N x) (N - x) := by
  have haR : (0 : ℝ) < a := Int.cast_pos.mpr ha
  have hbR : (0 : ℝ) < b := Int.cast_pos.mpr (by omega)
  have hcR : (0 : ℝ) < c := Int.cast_pos.mpr (by omega)
  have habR : (a : ℝ) < b := Int.cast_lt.mpr hab
  have hbcR : (b : ℝ) < c := Int.cast_lt.mpr hbc
  ext y
  rw [Set.mem_preimage, pOpenProd, Set.mem_ofPred_eq, Set.mem_Ioo, sliceLower, max_lt_iff,
    div_lt_iff₀ hbR]
  have hmul : (|x| + |y| + |((a : ℝ) / c) * x + ((b : ℝ) / c) * y| +
      |(((c : ℝ) - a) / c) * x + (((c : ℝ) - b) / c) * y| < 2 * N) ↔
      (c : ℝ) * x + (c : ℝ) * |y| + |(a : ℝ) * x + (b : ℝ) * y| +
      |((c : ℝ) - a) * x + ((c : ℝ) - b) * y| < 2 * (c : ℝ) * N := by
    rw [abs_of_nonneg hx0, show ((a : ℝ) / c) * x + ((b : ℝ) / c) * y =
        ((a : ℝ) * x + (b : ℝ) * y) / c by ring,
      show (((c : ℝ) - a) / c) * x + (((c : ℝ) - b) / c) * y =
        (((c : ℝ) - a) * x + ((c : ℝ) - b) * y) / c by ring,
      abs_div, abs_div, abs_of_pos hcR]
    constructor <;> intro h
    · nlinarith [mul_div_cancel₀ |(a : ℝ) * x + (b : ℝ) * y| hcR.ne',
        mul_div_cancel₀ |((c : ℝ) - a) * x + ((c : ℝ) - b) * y| hcR.ne']
    · have : (c : ℝ) * (x + |y| + |(a : ℝ) * x + (b : ℝ) * y| / c +
          |((c : ℝ) - a) * x + ((c : ℝ) - b) * y| / c) < (c : ℝ) * (2 * N) := by
        rw [mul_add, mul_add, mul_add, mul_div_cancel₀ _ hcR.ne', mul_div_cancel₀ _ hcR.ne']
        linarith
      exact lt_of_mul_lt_mul_left this hcR.le
  rw [hmul]
  by_cases hy : 0 ≤ y
  · rw [abs_of_nonneg hy, abs_of_nonneg (by nlinarith), abs_of_nonneg (by nlinarith)]
    exact ⟨fun h ↦ ⟨⟨by linarith, by nlinarith⟩, by nlinarith⟩, fun h ↦ by nlinarith⟩
  · rw [abs_of_neg (lt_of_not_ge hy)]
    by_cases hu : 0 ≤ (a : ℝ) * x + (b : ℝ) * y
    · rw [abs_of_nonneg hu]
      by_cases hv : 0 ≤ ((c : ℝ) - a) * x + ((c : ℝ) - b) * y
      · rw [abs_of_nonneg hv]
        exact ⟨fun h ↦ ⟨⟨lt_of_mul_lt_mul_left (by nlinarith : (b : ℝ) * (-N) < (b : ℝ) * y)
          hbR.le, by nlinarith⟩, by linarith⟩, fun h ↦ by nlinarith⟩
      · exfalso
        have hv' : ((c : ℝ) - a) * x + ((c : ℝ) - b) * y < 0 := lt_of_not_ge hv
        have h1 : -((a : ℝ) * ((c : ℝ) - b)) * x ≤ (b : ℝ) * ((c : ℝ) - b) * y := by nlinarith
        have h2 : (b : ℝ) * ((c : ℝ) - b) * y < -((b : ℝ) * ((c : ℝ) - a)) * x := by nlinarith
        have h3 : (a : ℝ) * ((c : ℝ) - b) < (b : ℝ) * ((c : ℝ) - a) := by nlinarith
        nlinarith
    · rw [abs_of_neg (lt_of_not_ge hu)]
      by_cases hv : 0 ≤ ((c : ℝ) - a) * x + ((c : ℝ) - b) * y
      · rw [abs_of_nonneg hv]
        exact ⟨fun h ↦ ⟨⟨by nlinarith, by nlinarith⟩, by linarith⟩, fun h ↦ by nlinarith⟩
      · rw [abs_of_neg (lt_of_not_ge hv)]
        exact ⟨fun h ↦ ⟨⟨by nlinarith, by nlinarith⟩, by linarith⟩, fun h ↦ by nlinarith⟩

private lemma volume_pOpen_eq {a b c : ℤ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    {N : ℝ} (hN : 0 < N) :
    volume (pOpen a b c N) = ENNReal.ofReal (N ^ 2 *
      (3 - ((b - a : ℤ) : ℝ) ^ 2 / ((b : ℝ) * ((c - a : ℤ) : ℝ)))) := by
  have haR : (0 : ℝ) < a := Int.cast_pos.mpr ha
  have hbR : (0 : ℝ) < b := Int.cast_pos.mpr (by omega)
  have hcaR : (0 : ℝ) < (c : ℝ) - a := by exact_mod_cast (by omega : (0 : ℤ) < c - a)
  have hpre : MeasurableEquiv.finTwoArrow ⁻¹' pOpenProd a b c N = pOpen a b c N := by
    ext v; simp [pOpen, pOpenProd, MeasurableEquiv.finTwoArrow]
  have hvol_eq : volume (pOpen a b c N) = volume (pOpenProd a b c N) := by
    rw [← hpre]
    exact (volume_preserving_finTwoArrow ℝ).measure_preimage
      (isOpen_pOpenProd a b c N).measurableSet.nullMeasurableSet
  rw [hvol_eq, Measure.volume_eq_prod ℝ ℝ,
    Measure.prod_apply (isOpen_pOpenProd a b c N).measurableSet]
  let g : ℝ → ℝ≥0∞ := fun x ↦ volume (Prod.mk x ⁻¹' pOpenProd a b c N)
  have hmp_neg : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
    Measure.measurePreserving_neg volume
  have hg_symm : ∀ x, g (-x) = g x := fun x ↦ by
    dsimp [g]
    have hneg : Prod.mk (-x) ⁻¹' pOpenProd a b c N =
        Neg.neg ⁻¹' (Prod.mk x ⁻¹' pOpenProd a b c N) := by
      ext y; simp only [Set.mem_preimage]; rw [← pOpenProd_neg_iff, neg_neg]
    rw [hneg]
    exact hmp_neg.measure_preimage
      ((isOpen_pOpenProd a b c N).measurableSet.preimage measurable_prodMk_left).nullMeasurableSet
  have hsplit1 : ∫⁻ x, g x ∂volume =
      (∫⁻ x in Set.Iio 0, g x ∂volume) + (∫⁻ x in Set.Ici 0, g x ∂volume) := by
    rw [← lintegral_add_compl g measurableSet_Iio, Set.compl_Iio]
  have hneg_part : ∫⁻ x in Set.Iio 0, g x ∂volume = ∫⁻ x in Set.Ioi 0, g x ∂volume := by
    have hmp := hmp_neg.setLIntegral_comp_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding g (Set.Ioi 0)
    have hpreIoi : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext x; simp
    rw [hpreIoi] at hmp; simpa [hg_symm] using hmp
  have hpos_part : ∫⁻ x in Set.Ici 0, g x ∂volume = ∫⁻ x in Set.Ioi 0, g x ∂volume :=
    setLIntegral_congr Ioi_ae_eq_Ici.symm
  have hsplit2 : ∫⁻ x in Set.Ioi 0, g x ∂volume = ∫⁻ x in Set.Ioo 0 N, g x ∂volume := by
    have hU : Set.Ioi (0 : ℝ) = Set.Ioo 0 N ∪ Set.Ici N := by
      ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
      exact ⟨fun h ↦ lt_or_ge x N |>.imp (fun hx ↦ ⟨h, hx⟩) id,
        fun h ↦ h.elim (fun hx ↦ hx.1) (fun hx ↦ by linarith)⟩
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) N) (Set.Ici N) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ (h1.2.trans_le h2).false
    rw [hU, lintegral_union measurableSet_Ici hdisj]
    have h0 : Set.EqOn g (fun _ ↦ 0) (Set.Ici N) := fun x hx ↦ by
      simp [g, prodMk_preimage_pOpenProd_ge ha hab hbc hN hx]
    rw [setLIntegral_congr_fun measurableSet_Ici h0, lintegral_zero, add_zero]
  let f : ℝ → ℝ := fun x ↦ (N - x) - sliceLower a b c N x
  have hf_eq : Set.EqOn g (fun x ↦ ENNReal.ofReal (f x)) (Set.Ioo 0 N) := fun x hx ↦ by
    dsimp [g, f]
    rw [prodMk_preimage_pOpenProd_eq_Ioo ha hab hbc hN hx.1.le hx.2, Real.volume_Ioo]
  have hf_cont : Continuous f := by dsimp [f, sliceLower]; fun_prop
  have hf_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 N)] f := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ ?_
    dsimp [f, sliceLower]
    have h1 : -N ≤ N - x := by linarith [hx.1, hx.2]
    have h2 : (((c : ℝ) - a) * x - (c : ℝ) * N) / b ≤ N - x := by
      rw [div_le_iff₀ hbR]
      have hbc_nn : (0 : ℝ) ≤ (b : ℝ) + c := by exact_mod_cast (by omega : (0 : ℤ) ≤ b + c)
      have hbx : (b + (c : ℝ)) * x ≤ (b + c) * N := mul_le_mul_of_nonneg_left hx.2 hbc_nn
      have hcx : ((c : ℝ) - a + b) * x ≤ (b + c) * x :=
        mul_le_mul_of_nonneg_right (by linarith) hx.1.le
      linarith
    linarith [max_le h1 h2]
  have hf_int : IntegrableOn f (Set.Ioc 0 N) volume :=
    (hf_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hlint : ∫⁻ x in Set.Ioo 0 N, g x ∂volume = ENNReal.ofReal (∫ x in (0 : ℝ)..N, f x) := by
    rw [setLIntegral_congr_fun measurableSet_Ioo hf_eq, setLIntegral_congr Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn, ← intervalIntegral.integral_of_le hN.le]
  let x₀ : ℝ := ((c : ℝ) - b) / ((c : ℝ) - a) * N
  have hcb_nn : (0 : ℝ) ≤ (c : ℝ) - b := by exact_mod_cast (by omega : (0 : ℤ) ≤ c - b)
  have hx₀_ge : 0 ≤ x₀ := by dsimp [x₀]; positivity
  have hx₀_le : x₀ ≤ N := by
    have habR : (a : ℝ) < (b : ℝ) := Int.cast_lt.mpr hab
    have hfrac : ((c : ℝ) - b) / ((c : ℝ) - a) ≤ 1 :=
      (div_le_one hcaR).mpr (by linarith)
    dsimp [x₀]; nlinarith
  have heq_x₀ : ((c : ℝ) - a) * x₀ = ((c : ℝ) - b) * N := by
    dsimp [x₀]; field_simp [hcaR.ne']
  have hI1 : ∫ x in (0 : ℝ)..x₀, f x = 2 * N * x₀ - x₀ ^ 2 / 2 := by
    have hcongr : Set.EqOn f (fun x ↦ 2 * N - x) (Set.uIcc 0 x₀) := fun x hx ↦ by
      rw [Set.uIcc_of_le hx₀_ge] at hx
      have hmax : sliceLower a b c N x = -N := by
        dsimp [sliceLower]; refine max_eq_left ?_; rw [div_le_iff₀ hbR]
        have : ((c : ℝ) - a) * x ≤ ((c : ℝ) - a) * x₀ := mul_le_mul_of_nonneg_left hx.2 hcaR.le
        linarith
      dsimp [f]; rw [hmax]; ring
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_sub (f := fun _ ↦ 2 * N) (g := fun x ↦ x)
        intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id]
    simp; ring
  have hI2 : ∫ x in x₀..N, f x =
      (N + (c : ℝ) / b * N) * (N - x₀) - (1 + ((c : ℝ) - a) / b) * ((N ^ 2 - x₀ ^ 2) / 2) := by
    have hcongr : Set.EqOn f (fun x ↦
        (N + (c : ℝ) / b * N) - (1 + ((c : ℝ) - a) / b) * x) (Set.uIcc x₀ N) := fun x hx ↦ by
      rw [Set.uIcc_of_le hx₀_le] at hx
      have hmax : sliceLower a b c N x = (((c : ℝ) - a) * x - (c : ℝ) * N) / b := by
        dsimp [sliceLower]; refine max_eq_right ?_; rw [le_div_iff₀ hbR]
        have : ((c : ℝ) - a) * x₀ ≤ ((c : ℝ) - a) * x := mul_le_mul_of_nonneg_left hx.1 hcaR.le
        linarith
      dsimp [f]; rw [hmax]; ring
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_sub (f := fun _ ↦ N + (c : ℝ) / b * N)
        (g := fun x ↦ (1 + ((c : ℝ) - a) / b) * x) intervalIntegrable_const
        ((continuous_const.mul continuous_id).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    simp [smul_eq_mul]; ring
  have hsplitI : ∫ x in (0 : ℝ)..N, f x = (∫ x in (0 : ℝ)..x₀, f x) + (∫ x in x₀..N, f x) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
  have hval : 2 * (∫ x in (0 : ℝ)..N, f x) =
      N ^ 2 * (3 - ((b - a : ℤ) : ℝ) ^ 2 / ((b : ℝ) * ((c - a : ℤ) : ℝ))) := by
    rw [hsplitI, hI1, hI2]; dsimp [x₀]; push_cast; field_simp [hcaR.ne', hbR.ne']; ring
  have htwo : 2 * (∫⁻ x in Set.Ioo 0 N, g x ∂volume) =
      ENNReal.ofReal (2 * ∫ x in (0 : ℝ)..N, f x) := by
    rw [hlint, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
  rw [hsplit1, hneg_part, hpos_part, ← two_mul, hsplit2, htwo, hval]

private noncomputable def relLattice (a b c : ℤ) : Submodule ℤ (Fin 2 → ℝ) where
  carrier := {v | ∃ x y : ℤ, v 0 = x ∧ v 1 = y ∧ c ∣ a * x + b * y}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro v w ⟨x₁, y₁, hv0, hv1, hdv⟩ ⟨x₂, y₂, hw0, hw1, hdw⟩
    refine ⟨x₁ + x₂, y₁ + y₂, by simp [hv0, hw0], by simp [hv1, hw1], ?_⟩
    rw [mul_add, mul_add, add_add_add_comm]; exact dvd_add hdv hdw
  smul_mem' := by
    rintro k v ⟨x, y, hv0, hv1, hd⟩
    refine ⟨k * x, k * y, by simp [hv0], by simp [hv1], ?_⟩
    rw [show a * (k * x) + b * (k * y) = k * (a * x + b * y) by ring]
    exact dvd_mul_of_dvd_right hd k

private lemma relLattice_le_std (a b c : ℤ) :
    relLattice a b c ≤ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2))) := by
  intro v ⟨x, y, hv0, hv1, _⟩
  rw [(Pi.basisFun ℝ (Fin 2)).mem_span_iff_repr_mem ℤ v]
  intro i; fin_cases i
  · exact ⟨x, by simp [hv0]⟩
  · exact ⟨y, by simp [hv1]⟩

private lemma discreteTopology_relLattice (a b c : ℤ) : DiscreteTopology (relLattice a b c) := by
  let L₂ := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))
  let ι : relLattice a b c → L₂ := Subtype.map id (fun _ hx ↦ relLattice_le_std a b c hx)
  have hcont : Continuous ι := continuous_subtype_val.subtype_mk _
  exact DiscreteTopology.of_continuous_injective hcont
    fun _ _ h ↦ Subtype.ext (by simpa [ι] using congrArg Subtype.val h)

private lemma isZLattice_relLattice (a b : ℤ) {c : ℤ} (hc : 0 < c) :
    have := discreteTopology_relLattice a b c
    IsZLattice ℝ (relLattice a b c) := by
  have := discreteTopology_relLattice a b c
  refine ⟨eq_top_iff.mpr fun v _ ↦ ?_⟩
  let v₀ : Fin 2 → ℝ := ![(c : ℝ), 0]
  let v₁ : Fin 2 → ℝ := ![0, (c : ℝ)]
  have hv₀ : v₀ ∈ relLattice a b c := ⟨c, 0, by simp [v₀], by simp [v₀], ⟨a, by ring⟩⟩
  have hv₁ : v₁ ∈ relLattice a b c := ⟨0, c, by simp [v₁], by simp [v₁], ⟨b, by ring⟩⟩
  have hcR : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc.ne'
  rw [show v = (v 0 / (c : ℝ)) • v₀ + (v 1 / (c : ℝ)) • v₁ by
    ext i; fin_cases i <;> simp [v₀, v₁, div_mul_cancel₀ _ hcR]]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span hv₀))
    (Submodule.smul_mem _ _ (Submodule.subset_span hv₁))

private lemma covolume_relLattice_le (a b : ℤ) {c : ℤ} (hc : 0 < c) :
    have := discreteTopology_relLattice a b c
    have := isZLattice_relLattice a b hc
    ZLattice.covolume (relLattice a b c) ≤ (c : ℝ) := by
  have := discreteTopology_relLattice a b c
  have := isZLattice_relLattice a b hc
  let L₁ := relLattice a b c
  let L₂ := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))
  have hdiv := ZLattice.covolume_div_covolume_eq_relIndex L₁ L₂ (relLattice_le_std a b c)
  have hcov₂ : ZLattice.covolume L₂ = 1 := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L₂ volume
        (ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ (Fin 2)) volume),
      ZSpan.volume_real_fundamentalDomain]
    have hmat : Matrix.of ⇑(Pi.basisFun ℝ (Fin 2)) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [hmat, Matrix.det_one, abs_one]
  rw [hcov₂, div_one] at hdiv
  have : NeZero c.toNat := ⟨by omega⟩
  have hcoord : ∀ v ∈ L₂, ∀ i : Fin 2, (⌊v i⌋ : ℝ) = v i := fun v hv i ↦ by
    obtain ⟨z, hz⟩ := ((Pi.basisFun ℝ (Fin 2)).mem_span_iff_repr_mem ℤ v).mp hv i
    simp only [Pi.basisFun_repr, eq_intCast] at hz
    rw [← hz, Int.floor_intCast]
  let ψ : L₂.toAddSubgroup →+ ZMod c.toNat :=
    { toFun := fun v ↦ ((a * ⌊v.1 0⌋ + b * ⌊v.1 1⌋ : ℤ) : ZMod c.toNat)
      map_zero' := by simp
      map_add' := fun u v ↦ by
        have hfl : ∀ i : Fin 2, ⌊(u + v).1 i⌋ = ⌊u.1 i⌋ + ⌊v.1 i⌋ := fun i ↦ by
          have hu := hcoord u.1 u.2 i; have hv := hcoord v.1 v.2 i
          have hsum : (u + v).1 i = ((⌊u.1 i⌋ + ⌊v.1 i⌋ : ℤ) : ℝ) := by
            conv_lhs => rw [AddSubgroup.coe_add, Pi.add_apply, ← hu, ← hv]
            rw [Int.cast_add]
          rw [hsum, Int.floor_intCast]
        simp only [hfl 0, hfl 1, mul_add, Int.cast_add]; ring }
  have hker : L₁.toAddSubgroup.comap L₂.toAddSubgroup.subtype = ψ.ker := by
    ext v
    simp only [AddSubgroup.mem_comap, AddSubgroup.coe_subtype, Submodule.mem_toAddSubgroup,
      AddMonoidHom.mem_ker, ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Int.toNat_of_nonneg hc.le]
    refine ⟨fun ⟨x, y, hv0, hv1, hd⟩ ↦ ?_, fun hd ↦ ⟨⌊v.1 0⌋, ⌊v.1 1⌋,
      (hcoord v.1 v.2 0).symm, (hcoord v.1 v.2 1).symm, hd⟩⟩
    have hx : ⌊v.1 0⌋ = x := Int.cast_injective (by rw [hcoord v.1 v.2 0, hv0])
    have hy : ⌊v.1 1⌋ = y := Int.cast_injective (by rw [hcoord v.1 v.2 1, hv1])
    rwa [hx, hy]
  have hidx : L₁.toAddSubgroup.relIndex L₂.toAddSubgroup ≤ c.toNat := by
    have hcomap := AddSubgroup.index_comap L₁.toAddSubgroup L₂.toAddSubgroup.subtype
    rw [AddSubgroup.range_subtype] at hcomap
    rw [← hcomap, hker, AddSubgroup.index,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange ψ).toEquiv]
    calc Nat.card ψ.range ≤ Nat.card (ZMod c.toNat) :=
          Nat.card_le_card_of_injective Subtype.val Subtype.coe_injective
      _ = c.toNat := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hle_real : (L₁.toAddSubgroup.relIndex L₂.toAddSubgroup : ℝ) ≤ (c : ℝ) := by
    exact_mod_cast (by omega : (L₁.toAddSubgroup.relIndex L₂.toAddSubgroup : ℤ) ≤ c)
  linarith

private lemma concave_quad_interp {A B C l u x : ℝ} (hlx : l ≤ x) (hxu : x ≤ u) (hlu : l < u)
    (hA : 0 ≤ A) (hl : 0 < -A * l ^ 2 + B * l + C) (hu : 0 < -A * u ^ 2 + B * u + C) :
    0 < -A * x ^ 2 + B * x + C := by
  have hid : (u - l) * (-A * x ^ 2 + B * x + C) =
      (u - x) * (-A * l ^ 2 + B * l + C) + (x - l) * (-A * u ^ 2 + B * u + C) +
      A * (u - l) * (u - x) * (x - l) := by ring
  have hrem : 0 ≤ A * (u - l) * (u - x) * (x - l) :=
    mul_nonneg (mul_nonneg (mul_nonneg hA (sub_nonneg.mpr hlu.le)) (sub_nonneg.mpr hxu))
      (sub_nonneg.mpr hlx)
  have hsum : 0 < (u - x) * (-A * l ^ 2 + B * l + C) + (x - l) * (-A * u ^ 2 + B * u + C) := by
    rcases eq_or_lt_of_le hlx with rfl | hlt
    · nlinarith [sub_pos.mpr hlu]
    · nlinarith [sub_nonneg.mpr hxu, sub_pos.mpr hlt]
  nlinarith

private lemma area_ineq_lt {a m d c q : ℤ} (ha : 1 ≤ a) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hc_eq : c = a + m + d) (hq : 2 ≤ q) (hs : q + 1 ≤ a + d)
    (hbound : 2 * c ≤ (q + 1) * (q + 2) - 2 ∨
      (2 * c = (q + 1) * (q + 2) ∧ q + 2 ≤ a + d)) :
    4 * (c : ℝ) < ((q : ℝ) + 1) ^ 2 *
      (3 - (m : ℝ) ^ 2 / (((a : ℝ) + m) * ((m : ℝ) + d))) := by
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  let N : ℝ := (q : ℝ) + 1
  have hNR : 3 ≤ N := by dsimp [N]; exact_mod_cast (by omega : 3 ≤ q + 1)
  have hcR : (c : ℝ) = a + m + d := by exact_mod_cast hc_eq
  have had_ge : (a : ℝ) + d - 1 ≤ a * d := by nlinarith
  let D : ℝ := ((a : ℝ) + m) * ((m : ℝ) + d)
  have hD_pos : 0 < D := by positivity
  let D₀ : ℝ := ((m : ℝ) + 1) * ((c : ℝ) - 1)
  have hD_eq : D = m ^ 2 + m * (a + d) + a * d := by dsimp [D]; ring
  have hD₀_eq : D₀ = m ^ 2 + m * (a + d) + (a + d - 1) := by dsimp [D₀]; rw [hcR]; ring
  have hc_ub : 2 * c ≤ (q + 1) * (q + 2) := by rcases hbound with h | ⟨h, _⟩ <;> omega
  have hc_ubR : 2 * (c : ℝ) ≤ N * (N + 1) := by
    have : 2 * (c : ℝ) ≤ ((q : ℝ) + 1) * ((q : ℝ) + 2) := by exact_mod_cast hc_ub
    dsimp [N]; linarith
  have h3N2_gt : 0 < 3 * N ^ 2 - 4 * (c : ℝ) := by nlinarith
  have hred : N ^ 2 * (3 * D₀ - m ^ 2) - 4 * (c : ℝ) * D₀ ≤
      N ^ 2 * (3 * D - m ^ 2) - 4 * (c : ℝ) * D := by
    have hdiff : (N ^ 2 * (3 * D - m ^ 2) - 4 * (c : ℝ) * D) -
        (N ^ 2 * (3 * D₀ - m ^ 2) - 4 * (c : ℝ) * D₀) =
        (3 * N ^ 2 - 4 * (c : ℝ)) * (a * d - (a + d - 1)) := by rw [hD_eq, hD₀_eq]; ring
    nlinarith
  suffices hpos : 0 < N ^ 2 * (3 * D₀ - m ^ 2) - 4 * (c : ℝ) * D₀ by
    have hD_gt : 4 * (c : ℝ) * D < N ^ 2 * (3 * D - m ^ 2) := by linarith
    have hsub : 3 - (m : ℝ) ^ 2 / D = (3 * D - (m : ℝ) ^ 2) / D := by field_simp
    rw [hsub, ← mul_div_assoc, lt_div_iff₀ hD_pos]; exact hD_gt
  have hsR : N ≤ a + d := by dsimp [N]; exact_mod_cast hs
  rcases hbound with hlt2 | ⟨hc_top, hs2⟩
  · have hm_le : (m : ℝ) ≤ (c : ℝ) - N := by linarith
    have hc_lo : N + 1 ≤ (c : ℝ) := by linarith
    have hc_hi : (c : ℝ) ≤ (N * (N + 1) - 2) / 2 := by
      have : 2 * (c : ℝ) ≤ ((q : ℝ) + 1) * ((q : ℝ) + 2) - 2 := by exact_mod_cast hlt2
      dsimp [N]; linarith
    have hg_pos : 0 < -4 * (c : ℝ) ^ 2 + (2 * N ^ 2 + 4) * (c : ℝ) + N ^ 2 * (N - 3) := by
      refine concave_quad_interp hc_lo hc_hi (by nlinarith) (by norm_num) ?_ ?_
      · have : 0 < 3 * N ^ 2 - 5 * N - 4 := by nlinarith
        nlinarith
      · have hquad : -4 * ((N * (N + 1) - 2) / 2) ^ 2 +
            (2 * N ^ 2 + 4) * ((N * (N + 1) - 2) / 2) + N ^ 2 * (N - 3) = 6 * N - 8 := by ring
        rw [hquad]; linarith
    have hid : N ^ 2 * (3 * D₀ - m ^ 2) - 4 * (c : ℝ) * D₀ =
        (m + 1) * (N ^ 2 * (3 * ((c : ℝ) - 1) - m) - 4 * (c : ℝ) * ((c : ℝ) - 1)) +
        N ^ 2 * m := by dsimp [D₀]; ring
    have hlin : -4 * (c : ℝ) ^ 2 + (2 * N ^ 2 + 4) * (c : ℝ) + N ^ 2 * (N - 3) ≤
        N ^ 2 * (3 * ((c : ℝ) - 1) - m) - 4 * (c : ℝ) * ((c : ℝ) - 1) := by nlinarith
    rw [hid]; nlinarith
  · have hc_eqR : (c : ℝ) = N * (N + 1) / 2 := by
      have : 2 * (c : ℝ) = ((q : ℝ) + 1) * ((q : ℝ) + 2) := by exact_mod_cast hc_top
      dsimp [N]; linarith
    have hs2R : N + 1 ≤ (a : ℝ) + d := by
      have : (q : ℝ) + 2 ≤ (a : ℝ) + d := by exact_mod_cast hs2
      dsimp [N]; linarith
    let M : ℝ := (c : ℝ) - N - 1
    have hM_ge : 2 ≤ M := by dsimp [M]; rw [hc_eqR]; nlinarith
    have hm_leM : (m : ℝ) ≤ M := by dsimp [M]; linarith
    have hf_quad : N ^ 2 * (3 * D₀ - m ^ 2) - 4 * (c : ℝ) * D₀ =
        -(N ^ 2) * (m : ℝ) ^ 2 + ((3 * N ^ 2 - 4 * (c : ℝ)) * ((c : ℝ) - 1)) * m +
        ((3 * N ^ 2 - 4 * (c : ℝ)) * ((c : ℝ) - 1)) := by dsimp [D₀]; ring
    rw [hf_quad]
    refine concave_quad_interp hmR hm_leM (by linarith) (by positivity) ?_ ?_
    · have hf1 : -(N ^ 2) * 1 ^ 2 + ((3 * N ^ 2 - 4 * (c : ℝ)) * ((c : ℝ) - 1)) * 1 +
          ((3 * N ^ 2 - 4 * (c : ℝ)) * ((c : ℝ) - 1)) =
          N * ((N ^ 2 + N - 2) * (N - 2) - N) := by rw [hc_eqR]; ring
      rw [hf1]
      have hpos1 : 0 < (N ^ 2 + N - 2) * (N - 2) - N := by nlinarith
      positivity
    · have hfM : -(N ^ 2) * M ^ 2 + ((3 * N ^ 2 - 4 * (c : ℝ)) * ((c : ℝ) - 1)) * M +
          ((3 * N ^ 2 - 4 * (c : ℝ)) * ((c : ℝ) - 1)) = N ^ 2 * (N - 2) := by
        dsimp [M]; rw [hc_eqR]; ring
      rw [hfM]; nlinarith

private lemma sum_ends_ge {q : ℕ} {S' : Fin 4 → ℤ} (hS' : HasNoShortRelInt q S') (h0 : S' 0 = 0) :
    (q : ℤ) + 1 ≤ S' 1 + (S' 3 - S' 2) := by
  have ha : 1 ≤ S' 1 := by have := hS'.1 (by decide : (0 : Fin 4) < 1); omega
  have hd : 1 ≤ S' 3 - S' 2 := by have := hS'.1 (by decide : (2 : Fin 4) < 3); omega
  let δ₀ : Fin 4 → ℤ := ![-(S' 3 - S' 2), S' 3 - S' 2, S' 1, -S' 1]
  have hbal₀ : IsBalanced δ₀ := by simp [isBalanced_iff, Fin.sum_univ_four, δ₀]
  have hdot₀ : dotInt S' δ₀ = 0 := by
    simp only [dotInt_def, Fin.sum_univ_four, δ₀, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, h0]; ring
  have hne₀ : δ₀ ≠ 0 := fun h ↦ by have := congrFun h 1; simp [δ₀] at this; omega
  have hmass_gt : q < balancedMass δ₀ := by
    by_contra hle; exact hne₀ ((hasNoShortRelInt_iff.mp hS').2 δ₀ hbal₀ (not_lt.mp hle) hdot₀)
  have hmZ : (balancedMass δ₀ : ℤ) = S' 1 + (S' 3 - S' 2) := by
    rw [balancedMass_cast_eq, Fin.sum_univ_four]
    simp only [δ₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [max_eq_right (by omega : -(S' 3 - S' 2) ≤ 0), max_eq_left (by omega : 0 ≤ S' 3 - S' 2),
      max_eq_left (by omega : 0 ≤ S' 1), max_eq_right (by omega : -S' 1 ≤ 0)]
    ring
  omega

private lemma minkowski_contradiction {q : ℕ} {S' : Fin 4 → ℤ} (hS' : HasNoShortRelInt q S')
    (h0 : S' 0 = 0) (hq : 2 ≤ q)
    (hbound : 2 * S' 3 ≤ ((q : ℤ) + 1) * ((q : ℤ) + 2) - 2 ∨
      (2 * S' 3 = ((q : ℤ) + 1) * ((q : ℤ) + 2) ∧ (q : ℤ) + 2 ≤ S' 1 + (S' 3 - S' 2))) :
    False := by
  let a := S' 1; let b := S' 2; let c := S' 3
  let m := b - a; let d := c - b
  have ha : 1 ≤ a := by have := hS'.1 (by decide : (0 : Fin 4) < 1); omega
  have hm : 1 ≤ m := by have := hS'.1 (by decide : (1 : Fin 4) < 2); omega
  have hd : 1 ≤ d := by have := hS'.1 (by decide : (2 : Fin 4) < 3); omega
  have hc : 0 < c := by omega
  have hs : (q : ℤ) + 1 ≤ a + d := sum_ends_ge hS' h0
  have := discreteTopology_relLattice a b c
  have := isZLattice_relLattice a b hc
  let L₁ := relLattice a b c
  have : Countable L₁.toAddSubgroup := inferInstanceAs (Countable L₁)
  let b₁ := Free.chooseBasis ℤ L₁
  let F := ZSpan.fundamentalDomain (b₁.ofZLatticeBasis ℝ L₁)
  have hfund : IsAddFundamentalDomain L₁.toAddSubgroup F volume :=
    ZLattice.isAddFundamentalDomain b₁ volume
  have hcov : ZLattice.covolume L₁ ≤ (c : ℝ) := covolume_relLattice_le a b hc
  have hF_bd : Bornology.IsBounded F := ZSpan.fundamentalDomain_isBounded _
  have hF_vol : volume F = ENNReal.ofReal (ZLattice.covolume L₁) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L₁ volume hfund, measureReal_def,
      ENNReal.ofReal_toReal hF_bd.measure_lt_top.ne]
  have hN : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hP_vol : volume (pOpen a b c ((q : ℝ) + 1)) = ENNReal.ofReal (((q : ℝ) + 1) ^ 2 *
      (3 - (m : ℝ) ^ 2 / (((a : ℝ) + m) * ((m : ℝ) + d)))) := by
    rw [volume_pOpen_eq (by omega : 0 < a) (by omega : a < b) (by omega : b < c) hN]
    congr 2; dsimp [m, d]; push_cast; ring
  have hineq := area_ineq_lt ha hm hd (by dsimp [m, d]; ring) (Int.ofNat_le.mpr hq) hs hbound
  have hq_cast : (((q : ℤ) : ℝ)) = (q : ℝ) := Int.cast_natCast q
  rw [hq_cast] at hineq
  have hP_pos : 0 < ((q : ℝ) + 1) ^ 2 *
      (3 - (m : ℝ) ^ 2 / (((a : ℝ) + m) * ((m : ℝ) + d))) := by
    have hc4 : (0 : ℝ) < 4 * (S' 3 : ℝ) := by positivity
    linarith
  have hmink_cond : volume F * 2 ^ finrank ℝ (Fin 2 → ℝ) < volume (pOpen a b c ((q : ℝ) + 1)) := by
    rw [finrank_fin_fun, hF_vol, hP_vol, show (2 : ℝ≥0∞) ^ 2 = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_mul (ZLattice.covolume_pos L₁ volume).le,
      ENNReal.ofReal_lt_ofReal_iff hP_pos]
    have hcov' : ZLattice.covolume L₁ ≤ (S' 3 : ℝ) := hcov
    linarith
  obtain ⟨v, hv_ne, hv_mem⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    hfund (fun _ hx ↦ pOpen_symm hx) (pOpen_convex a b c _) hmink_cond
  obtain ⟨x, y, hv0, hv1, hdvd⟩ := v.2
  let z : ℤ := -(a * x + b * y) / c
  have hcz : c * z = -(a * x + b * y) := Int.mul_ediv_cancel' (dvd_neg.mpr hdvd)
  let δ : Fin 4 → ℤ := ![-x - y - z, x, y, z]
  have hbal : IsBalanced δ := by rw [isBalanced_iff, Fin.sum_univ_four]; simp [δ]; ring
  have hdot : dotInt S' δ = 0 := by
    simp only [dotInt_def, Fin.sum_univ_four, δ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, h0]; linarith
  have hv_lt : |(x : ℝ)| + |(y : ℝ)| + |(z : ℝ)| + |((-x - y - z : ℤ) : ℝ)| <
      2 * ((q : ℝ) + 1) := by
    simp only [pOpen, Set.mem_ofPred_eq, hv0, hv1] at hv_mem
    have hcR : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc.ne'
    have hzR : ((a : ℝ) / c) * x + ((b : ℝ) / c) * y = -(z : ℝ) := by
      have hczR : (c : ℝ) * z = -((a : ℝ) * x + (b : ℝ) * y) := by exact_mod_cast hcz
      field_simp; linarith
    have hwR : (((c : ℝ) - a) / c) * x + (((c : ℝ) - b) / c) * y =
        -((-x - y - z : ℤ) : ℝ) := by
      have : (((c : ℝ) - a) / c) * x + (((c : ℝ) - b) / c) * y =
          (x + y : ℝ) - (((a : ℝ) / c) * x + ((b : ℝ) / c) * y) := by field_simp; ring
      rw [this, hzR]; push_cast; ring
    rw [hzR, hwR, abs_neg, abs_neg] at hv_mem; exact hv_mem
  have h2m : (2 * balancedMass δ : ℝ) < 2 * ((q : ℝ) + 1) := by
    have hsum : 2 * balancedMass δ =
        (-x - y - z).natAbs + x.natAbs + y.natAbs + z.natAbs := by
      rw [hbal.two_mul_balancedMass_eq_sum_natAbs, Fin.sum_univ_four]; rfl
    have habs : ∀ t : ℤ, (t.natAbs : ℝ) = |(t : ℝ)| := fun t ↦ by
      rcases le_total 0 t with ht | ht
      · have hz : (t.natAbs : ℤ) = t := by omega
        rw [abs_of_nonneg (by exact_mod_cast ht), ← Int.cast_natCast t.natAbs, hz]
      · have hz : (t.natAbs : ℤ) = -t := by omega
        rw [abs_of_nonpos (by exact_mod_cast ht), ← Int.cast_natCast t.natAbs, hz, Int.cast_neg]
    have hcast : (2 * balancedMass δ : ℝ) =
        |((-x - y - z : ℤ) : ℝ)| + |(x : ℝ)| + |(y : ℝ)| + |(z : ℝ)| := by
      have := congrArg (Nat.cast (R := ℝ)) hsum
      simpa [habs] using this
    linarith
  have hmass : balancedMass δ ≤ q := by
    have hnat : 2 * balancedMass δ < 2 * (q + 1) := Nat.cast_lt.mp (by
      push_cast; linarith : ((2 * balancedMass δ : ℕ) : ℝ) < ((2 * (q + 1) : ℕ) : ℝ))
    omega
  have hδ0 := (hasNoShortRelInt_iff.mp hS').2 δ hbal hmass hdot
  apply hv_ne; ext i; fin_cases i
  · have hx0 : x = 0 := by simpa [δ] using congrFun hδ0 1
    simp [hv0, hx0]
  · have hy0 : y = 0 := by simpa [δ] using congrFun hδ0 2
    simp [hv1, hy0]

private lemma odd_parity_contradiction {k : ℕ} (hk : 2 ≤ k) {S' : Fin 4 → ℤ}
    (hS' : HasNoShortRelInt (2 * k - 1) S') (h0 : S' 0 = 0)
    (hc_eq : S' 3 = (k : ℤ) * (2 * k + 1)) (hs_eq : S' 1 + (S' 3 - S' 2) = 2 * k) : False := by
  let a := S' 1; let b := S' 2; let c := S' 3; let d := c - b
  have ha : 0 < a := by have := hS'.1 (by decide : (0 : Fin 4) < 1); omega
  have hd : 0 < d := by have := hS'.1 (by decide : (2 : Fin 4) < 3); omega
  let g : ℕ := Int.gcd a d
  have hg_pos : 0 < g := Int.gcd_pos_iff.mpr (Or.inl ha.ne')
  have hga : (g : ℤ) ∣ a := Int.gcd_dvd_left a d
  have hgd : (g : ℤ) ∣ d := Int.gcd_dvd_right a d
  have hg1 : g = 1 := by
    by_contra hgne
    have hg2 : 2 ≤ g := by omega
    let a' := a / (g : ℤ); let d' := d / (g : ℤ)
    have ha'_eq : (g : ℤ) * a' = a := Int.mul_ediv_cancel' hga
    have hd'_eq : (g : ℤ) * d' = d := Int.mul_ediv_cancel' hgd
    have ha'_pos : 0 < a' := by nlinarith
    have hd'_pos : 0 < d' := by nlinarith
    let δ : Fin 4 → ℤ := ![-d', d', a', -a']
    have hbal : IsBalanced δ := by simp [isBalanced_iff, Fin.sum_univ_four, δ]
    have hdot : dotInt S' δ = 0 := by
      simp only [dotInt_def, Fin.sum_univ_four, δ, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, h0]
      have : a * d' = a' * d := by nlinarith [ha'_eq, hd'_eq]
      dsimp [d] at this ⊢; linarith
    have hmass : balancedMass δ ≤ 2 * k - 1 := by
      have hmZ : (balancedMass δ : ℤ) = a' + d' := by
        rw [balancedMass_cast_eq, Fin.sum_univ_four]
        simp only [δ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [max_eq_right (by omega : -d' ≤ 0), max_eq_left hd'_pos.le,
          max_eq_left ha'_pos.le, max_eq_right (by omega : -a' ≤ 0)]
        ring
      have hgad : (g : ℤ) * (a' + d') = 2 * (k : ℤ) := by
        rw [mul_add, ha'_eq, hd'_eq]; exact hs_eq
      have : 2 * (a' + d') ≤ (g : ℤ) * (a' + d') :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hg2) (by omega)
      omega
    have h0δ := (hasNoShortRelInt_iff.mp hS').2 δ hbal hmass hdot
    have := congrFun h0δ 2; simp [δ] at this; omega
  have hnot_even : ¬(2 ∣ a ∧ 2 ∣ d) := fun ⟨h2a, h2d⟩ ↦ by
    have : 2 ∣ g := by simpa [g] using Int.dvd_gcd h2a h2d
    omega
  have ha_odd : a % 2 = 1 := by have : a + d = 2 * k := hs_eq; omega
  have hd_odd : d % 2 = 1 := by have : a + d = 2 * k := hs_eq; omega
  have hne_ad : a ≠ d := fun heq ↦ by
    have hak : a = k := by omega
    have : k ∣ g := by
      simpa [g] using Int.dvd_gcd (by rw [hak] : (k : ℤ) ∣ a) (by rw [← heq, hak] : (k : ℤ) ∣ d)
    have : k ≤ g := Nat.le_of_dvd hg_pos this
    omega
  rcases lt_or_gt_of_ne hne_ad with hlt | hgt
  · let u : ℤ := a / 2
    have hu_nn : 0 ≤ u := by dsimp [u]; omega
    have ha_eq : a = 2 * u + 1 := by dsimp [u]; omega
    have hd_eq : d = 2 * (k : ℤ) - 2 * u - 1 := by omega
    let δ : Fin 4 → ℤ := ![u, -(u + 1), (k : ℤ) + u + 1, -((k : ℤ) + u)]
    have hbal : IsBalanced δ := by
      rw [isBalanced_iff, Fin.sum_univ_four]
      simp only [δ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have hdot : dotInt S' δ = 0 := by
      simp only [dotInt_def, Fin.sum_univ_four, δ, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, h0]
      rw [show S' 1 = a from rfl, show S' 2 = c - d by dsimp [c, d]; ring]; dsimp [c]
      rw [hc_eq, ha_eq, hd_eq]; ring
    have hmass : balancedMass δ ≤ 2 * k - 1 := by
      have hmZ : (balancedMass δ : ℤ) = u + ((k : ℤ) + u + 1) := by
        rw [balancedMass_cast_eq, Fin.sum_univ_four]
        simp only [δ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [max_eq_left hu_nn, max_eq_right (by omega : -(u + 1) ≤ 0),
          max_eq_left (by omega : 0 ≤ (k : ℤ) + u + 1),
          max_eq_right (by omega : -((k : ℤ) + u) ≤ 0)]
        ring
      omega
    have h0δ := (hasNoShortRelInt_iff.mp hS').2 δ hbal hmass hdot
    have := congrFun h0δ 2; simp [δ] at this; omega
  · let v : ℤ := d / 2
    have hv_nn : 0 ≤ v := by dsimp [v]; omega
    have hd_eq : d = 2 * v + 1 := by dsimp [v]; omega
    have ha_eq : a = 2 * (k : ℤ) - 2 * v - 1 := by omega
    let δ : Fin 4 → ℤ := ![-((k : ℤ) + v), (k : ℤ) + v + 1, -(v + 1), v]
    have hbal : IsBalanced δ := by
      rw [isBalanced_iff, Fin.sum_univ_four]
      simp only [δ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have hdot : dotInt S' δ = 0 := by
      simp only [dotInt_def, Fin.sum_univ_four, δ, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, h0]
      rw [show S' 1 = a from rfl, show S' 2 = c - d by dsimp [c, d]; ring]; dsimp [c]
      rw [hc_eq, ha_eq, hd_eq]; ring
    have hmass : balancedMass δ ≤ 2 * k - 1 := by
      have hmZ : (balancedMass δ : ℤ) = ((k : ℤ) + v + 1) + v := by
        rw [balancedMass_cast_eq, Fin.sum_univ_four]
        simp only [δ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [max_eq_right (by omega : -((k : ℤ) + v) ≤ 0),
          max_eq_left (by omega : 0 ≤ (k : ℤ) + v + 1),
          max_eq_right (by omega : -(v + 1) ≤ 0), max_eq_left hv_nn]
        ring
      omega
    have h0δ := (hasNoShortRelInt_iff.mp hS').2 δ hbal hmass hdot
    have := congrFun h0δ 1; simp [δ] at this; omega

/-- **Sharp lower bound (`M-rem:four-ranks`, `S-supp:tables`)**:
`L_4(q) ≥ (q + 1) * (q + 2) / 2 + [q odd]` for all `q ≥ 2`. -/
theorem le_minRelFreeDiam_four {q : ℕ} (hq : 2 ≤ q) :
    (q + 1) * (q + 2) / 2 + (if q % 2 = 1 then 1 else 0) ≤ minRelFreeDiam 4 q := by
  refine le_minRelFreeDiam fun S hS ↦ ?_
  have hT := (hasNoShortRelInt_iff_hasNoShortRel S).mp hS
  have hM := hT.isOrderModel_iff.mpr hS
  obtain ⟨S', hM', hprim', hdiam_le⟩ :=
    exists_primitive_isOrderModel_alphabetDiam_le (by decide : 2 ≤ 4) hM
  have hS' := hT.isOrderModel_iff.mp hM'
  have h0 : S' 0 = 0 := (isPrimitiveAlphabet_iff S').mp hprim' |>.1
  have hdiam_eq : (alphabetDiam S' : ℤ) = S' 3 := by
    rw [intCast_alphabetDiam_succ hS'.1.monotone, show (Fin.last 3 : Fin 4) = 3 from rfl, h0,
      sub_zero]
  by_contra hlt
  have hc_lt : S' 3 < ((q + 1) * (q + 2) / 2 + if q % 2 = 1 then 1 else 0 : ℕ) := by omega
  have h2tri : 2 * (((q + 1) * (q + 2) / 2 : ℕ) : ℤ) = ((q : ℤ) + 1) * ((q : ℤ) + 2) := by
    obtain ⟨t, ht⟩ : 2 ∣ (q + 1) * (q + 2) := by
      rcases Nat.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
      · exact ⟨(k + 1) * (2 * k + 3), by ring⟩
    have ht' : (q + 1) * (q + 2) / 2 = t := by rw [ht, Nat.mul_div_cancel_left _ zero_lt_two]
    have hN : 2 * ((q + 1) * (q + 2) / 2) = (q + 1) * (q + 2) := by rw [ht', ← ht]
    exact_mod_cast hN
  rcases Nat.mod_two_eq_zero_or_one q with hpar | hpar
  · have h0if : (if q % 2 = 1 then (1 : ℕ) else 0) = 0 := by rw [hpar]; decide
    have hc_ltZ : S' 3 < (((q + 1) * (q + 2) / 2 : ℕ) : ℤ) := by omega
    exact minkowski_contradiction hS' h0 hq (Or.inl (by linarith [hc_ltZ, h2tri]))
  · simp only [hpar, ↓reduceIte] at hc_lt
    have hc_le : S' 3 ≤ (((q + 1) * (q + 2) / 2 : ℕ) : ℤ) := by omega
    rcases lt_or_eq_of_le hc_le with hstrict | heq_tri
    · exact minkowski_contradiction hS' h0 hq (Or.inl (by linarith [hstrict, h2tri]))
    · have h2S3 : 2 * S' 3 = ((q : ℤ) + 1) * ((q : ℤ) + 2) := by rw [heq_tri, h2tri]
      rcases lt_or_eq_of_le (sum_ends_ge hS' h0) with hs_gt | hs_eq
      · exact minkowski_contradiction hS' h0 hq (Or.inr ⟨h2S3, hs_gt⟩)
      · obtain ⟨r, hr⟩ := Nat.odd_iff.mpr hpar
        let k := r + 1
        have hk2 : 2 ≤ k := by omega
        have hqk : q = 2 * k - 1 := by omega
        have hq_cast : (q : ℤ) = 2 * (k : ℤ) - 1 := by omega
        have hc_eq' : S' 3 = (k : ℤ) * (2 * (k : ℤ) + 1) := by
          have : 2 * S' 3 = 2 * ((k : ℤ) * (2 * (k : ℤ) + 1)) := by rw [h2S3, hq_cast]; ring
          omega
        exact odd_parity_contradiction hk2 (hqk ▸ hS') h0 hc_eq' (by linarith [hs_eq, hq_cast])

end LowerBoundMinkowski

section ExactFormulaAndTable

/-- **Exact `L_4(q)` formula (`M-rem:four-ranks`, `S-supp:tables`)**:
`minRelFreeDiam 4 q = (q + 1) * (q + 2) / 2 + [q odd]` for all `q ≥ 2`. -/
theorem minRelFreeDiam_four_eq {q : ℕ} (hq : 2 ≤ q) :
    minRelFreeDiam 4 q = (q + 1) * (q + 2) / 2 + if q % 2 = 1 then 1 else 0 :=
  le_antisymm (minRelFreeDiam_four_le hq) (le_minRelFreeDiam_four hq)

/-- Binomial-coefficient form of `minRelFreeDiam_four_eq`. -/
theorem minRelFreeDiam_four_eq_choose {q : ℕ} (hq : 2 ≤ q) :
    minRelFreeDiam 4 q = Nat.choose (q + 2) 2 + if q % 2 = 1 then 1 else 0 := by
  rw [minRelFreeDiam_four_eq hq, Nat.choose_two_right, show q + 2 - 1 = q + 1 by omega, mul_comm]

/-- **Table `S-tab:L4` (`lines 2260–2266`)**: exact values of `L_4(q)` for `q = 2, …, 8`. -/
theorem minRelFreeDiam_four_table :
    minRelFreeDiam 4 2 = 6 ∧ minRelFreeDiam 4 3 = 11 ∧ minRelFreeDiam 4 4 = 15 ∧
    minRelFreeDiam 4 5 = 22 ∧ minRelFreeDiam 4 6 = 28 ∧ minRelFreeDiam 4 7 = 37 ∧
    minRelFreeDiam 4 8 = 45 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [minRelFreeDiam_four_eq (by decide)]; decide

/-- **Table `S-tab:L4` (`lines 2260–2266`)**: explicit optimal four-letter rulers `T_q` for
`q = 2, …, 8`. -/
theorem rankZeroFourModel_table :
    rankZeroFourModel 2 = ![0, 1, 4, 6] ∧ rankZeroFourModel 3 = ![0, 1, 7, 11] ∧
    rankZeroFourModel 4 = ![0, 1, 11, 15] ∧ rankZeroFourModel 5 = ![0, 1, 16, 22] ∧
    rankZeroFourModel 6 = ![0, 1, 22, 28] ∧ rankZeroFourModel 7 = ![0, 1, 29, 37] ∧
    rankZeroFourModel 8 = ![0, 1, 37, 45] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · ext i; fin_cases i <;> decide

end ExactFormulaAndTable

end Papers.arxiv_2609_08915
