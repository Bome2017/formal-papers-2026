module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mallika Roy, "Endo-Twisted Conjugacy and
   Outer Fixed Points in Solvable Baumslag--Solitar Groups", arXiv:2602.11031,
   https://arxiv.org/abs/2602.11031. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.BaumslagSolitar

/-!
# Normal Form and Calculus Rules for $\mathrm{BS}(1, n)$

This module formalizes Subsection 2.1 (together with Lemma 2.2) of Mallika Roy, *"Endo-Twisted
Conjugacy and Outer Fixed Points in Solvable Baumslag--Solitar Groups"* (`arXiv:2602.11031`,
`main.tex`), working directly on `BaumslagSolitar 1 n` and its
semidirect-product identification `BaumslagSolitar.oneRightMulEquiv` (the short exact sequence and
$\mathrm{GL}_2$ linearity sections live in `LinearityAndQuotient.lean`):

- the canonical embedding `localizationToRat` of $\mathbb{Z}[1/n]$ (`Localization.Away n`) into
  $\mathbb{Q}$ for $n \neq 0$,
- the universal geometric sum `geomSumPow n c r` in $\mathbb{Z}[1/n]$ for arbitrary $n, c, r \in
  \mathbb{Z}$,
- fractional powers `bsPowA` ($a^\alpha$) and normal forms `bsNormalForm` ($a^\alpha t^c$) in
  `BaumslagSolitar 1 n`,
- the generator-shifting identities `jump_right` and `jump_left`, the normal-form calculus rules,
- torsion-freeness of `BaumslagSolitar 1 n` for every $n \in \mathbb{Z}$
  (`isMulTorsionFree_baumslagSolitar_one`) and the equality criterion for words
  $t^{-p} a^k t^{p + c}$ (`t_neg_pow_mul_a_zpow_mul_t_pow_eq_iff`).

## Main declarations

- `Papers.arxiv_2602_11031.localizationToRat`,
  `Papers.arxiv_2602_11031.localizationToRat_def`,
  `Papers.arxiv_2602_11031.localizationToRat_intCast`,
  `Papers.arxiv_2602_11031.localizationToRat_scaleUnit`,
  `Papers.arxiv_2602_11031.localizationToRat_scaleUnit_zpow`,
  `Papers.arxiv_2602_11031.localizationToRat_injective`,
  `Papers.arxiv_2602_11031.exists_int_nat_eq_mul_scaleUnit_neg`.
- `Papers.arxiv_2602_11031.geomSumPow`, `Papers.arxiv_2602_11031.geomSumPow_def`,
  `Papers.arxiv_2602_11031.geomSumPow_zero_right`,
  `Papers.arxiv_2602_11031.geomSumPow_one_right`,
  `Papers.arxiv_2602_11031.geomSumPow_zero_left`,
  `Papers.arxiv_2602_11031.geomSumPow_succ`,
  `Papers.arxiv_2602_11031.geomSumPow_add_right`,
  `Papers.arxiv_2602_11031.scaleUnit_zpow_sub_one_mul_geomSumPow`,
  `Papers.arxiv_2602_11031.localizationToRat_geomSumPow`,
  `Papers.arxiv_2602_11031.zpow_rat_ne_one_of_ne`.
- `Papers.arxiv_2602_11031.bsPowA`, `Papers.arxiv_2602_11031.bsPowA_def`,
  `Papers.arxiv_2602_11031.bsNormalForm`, `Papers.arxiv_2602_11031.bsNormalForm_def`,
  `Papers.arxiv_2602_11031.oneRightMulEquiv_bsPowA`,
  `Papers.arxiv_2602_11031.oneRightMulEquiv_bsNormalForm`,
  `Papers.arxiv_2602_11031.exponentHom_one_eq_rightHom_comp`,
  `Papers.arxiv_2602_11031.exponentHom_bsPowA`,
  `Papers.arxiv_2602_11031.exponentHom_bsNormalForm`,
  `Papers.arxiv_2602_11031.bsPowA_zero`, `Papers.arxiv_2602_11031.bsPowA_intCast`,
  `Papers.arxiv_2602_11031.bsPowA_mul_scaleUnit_zpow_neg`,
  `Papers.arxiv_2602_11031.bsNormalForm_inj`,
  `Papers.arxiv_2602_11031.bsNormalForm_injective`,
  `Papers.arxiv_2602_11031.existsUnique_bsNormalForm`,
  `Papers.arxiv_2602_11031.bsNormalForm_mul`, `Papers.arxiv_2602_11031.bsNormalForm_one`,
  `Papers.arxiv_2602_11031.bsNormalForm_eq_one_iff`.
- `Papers.arxiv_2602_11031.jump_right`, `Papers.arxiv_2602_11031.jump_left`,
  `Papers.arxiv_2602_11031.zpow_t_mul_bsPowA`, `Papers.arxiv_2602_11031.bsPowA_mul_zpow_t`,
  `Papers.arxiv_2602_11031.bsPowA_mul_bsPowA`, `Papers.arxiv_2602_11031.bsPowA_zpow`,
  `Papers.arxiv_2602_11031.conj_t_neg_zpow_bsPowA`,
  `Papers.arxiv_2602_11031.bsNormalForm_inv`, `Papers.arxiv_2602_11031.bsNormalForm_zpow`,
  `Papers.arxiv_2602_11031.bsNormalForm_zpow_zero_exp`,
  `Papers.arxiv_2602_11031.bsNormalForm_zpow_rat_coeff`,
  `Papers.arxiv_2602_11031.isMulTorsionFree_baumslagSolitar_one`,
  `Papers.arxiv_2602_11031.t_neg_pow_mul_a_zpow_mul_t_pow_eq_iff`.

## Source correspondence

All labels below refer to `main.tex`:
- Subsection 2.1 (*Normal Form*), `\eqref{eq: jump right}`, `\eqref{eq: jump left}`:
  `Papers.arxiv_2602_11031.jump_right`, `Papers.arxiv_2602_11031.jump_left`,
  `Papers.arxiv_2602_11031.bsPowA`, `Papers.arxiv_2602_11031.bsPowA_mul_scaleUnit_zpow_neg`,
  `Papers.arxiv_2602_11031.bsNormalForm`,
  `Papers.arxiv_2602_11031.existsUnique_bsNormalForm`,
  `Papers.arxiv_2602_11031.bsNormalForm_mul`,
  `Papers.arxiv_2602_11031.isMulTorsionFree_baumslagSolitar_one`,
  `Papers.arxiv_2602_11031.t_neg_pow_mul_a_zpow_mul_t_pow_eq_iff`.
- Lemma 2.2:
  `Papers.arxiv_2602_11031.zpow_t_mul_bsPowA`, `Papers.arxiv_2602_11031.bsPowA_mul_zpow_t`,
  `Papers.arxiv_2602_11031.bsPowA_mul_bsPowA`, `Papers.arxiv_2602_11031.bsPowA_zpow`,
  `Papers.arxiv_2602_11031.conj_t_neg_zpow_bsPowA`,
  `Papers.arxiv_2602_11031.bsNormalForm_inv`, `Papers.arxiv_2602_11031.bsNormalForm_zpow`,
  `Papers.arxiv_2602_11031.bsNormalForm_zpow_zero_exp`,
  `Papers.arxiv_2602_11031.bsNormalForm_zpow_rat_coeff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_11031

open BaumslagSolitar

/-! ### Rational Embedding of $\mathbb{Z}[1/n]$ -/

section LocalizationToRat

/-- Canonical ring embedding of `Localization.Away n` into `ℚ` for `n ≠ 0`. -/
@[expose] noncomputable def localizationToRat {n : ℤ} (hn0 : n ≠ 0) :
    Localization.Away n →+* ℚ :=
  IsLocalization.Away.lift n
    (show IsUnit ((Int.castRingHom ℚ) n) from Ne.isUnit (by simpa using hn0))

/-- Unfolding equation for `localizationToRat`. -/
theorem localizationToRat_def {n : ℤ} (hn0 : n ≠ 0) :
    localizationToRat hn0 =
      IsLocalization.Away.lift n
        (show IsUnit ((Int.castRingHom ℚ) n) from Ne.isUnit (by simpa using hn0)) := rfl

/-- `localizationToRat` sends integer casts `(k : Localization.Away n)` to `(k : ℚ)`. -/
theorem localizationToRat_intCast {n : ℤ} (hn0 : n ≠ 0) (k : ℤ) :
    localizationToRat hn0 (k : Localization.Away n) = (k : ℚ) := by
  rw [localizationToRat_def, ← eq_intCast (algebraMap ℤ (Localization.Away n)) k,
    IsLocalization.Away.lift_eq]
  rfl

/-- `localizationToRat` sends the scaling unit `localizationScaleUnit n` to `(n : ℚ)`. -/
theorem localizationToRat_scaleUnit {n : ℤ} (hn0 : n ≠ 0) :
    localizationToRat hn0
        (((localizationScaleUnit n : (Localization.Away n)ˣ) : Localization.Away n)) =
      (n : ℚ) := by
  rw [val_localizationScaleUnit, localizationToRat_intCast]

/-- `localizationToRat` sends `(localizationScaleUnit n) ^ c` to `(n : ℚ) ^ c`. -/
@[simp, grind =] theorem localizationToRat_scaleUnit_zpow {n : ℤ} (hn0 : n ≠ 0) (c : ℤ) :
    localizationToRat hn0
        (((localizationScaleUnit n ^ c : (Localization.Away n)ˣ) : Localization.Away n)) =
      (n : ℚ) ^ c := by
  let u : ℚˣ := Units.mk0 (n : ℚ) (Int.cast_ne_zero.mpr hn0)
  have hu : Units.map (localizationToRat hn0).toMonoidHom (localizationScaleUnit n) = u := by
    ext; simp [u]
  calc
    localizationToRat hn0
        (((localizationScaleUnit n ^ c : (Localization.Away n)ˣ) : Localization.Away n))
        = ((Units.map (localizationToRat hn0).toMonoidHom (localizationScaleUnit n ^ c) :
            ℚˣ) : ℚ) := rfl
    _ = ((u ^ c : ℚˣ) : ℚ) := by rw [map_zpow, hu]
    _ = (n : ℚ) ^ c := by simp [u]

/-- `localizationToRat hn0` is injective for every `n ≠ 0`. -/
theorem localizationToRat_injective {n : ℤ} (hn0 : n ≠ 0) :
    Function.Injective (localizationToRat hn0) := by
  rw [injective_iff_map_eq_zero]
  intro α hα
  obtain ⟨p, k, hpk⟩ := IsLocalization.Away.surj n α
  have hk_rat : (k : ℚ) = 0 := by
    have h1 := congrArg (localizationToRat hn0) hpk
    rw [map_mul, map_pow, hα, zero_mul] at h1
    simpa [localizationToRat_intCast] using h1.symm
  have hk : k = 0 := Int.cast_eq_zero.mp hk_rat
  have hzero : α * (((localizationScaleUnit n ^ (p : ℤ) : (Localization.Away n)ˣ) :
      Localization.Away n)) = 0 := by
    simpa [hk, zpow_natCast, val_localizationScaleUnit] using hpk
  calc
    α = α * (((localizationScaleUnit n ^ (p : ℤ) * localizationScaleUnit n ^ (-(p : ℤ)) :
          (Localization.Away n)ˣ) : Localization.Away n)) := by
        rw [← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, mul_one]
    _ = (α * (((localizationScaleUnit n ^ (p : ℤ) : (Localization.Away n)ˣ) :
          Localization.Away n))) * (((localizationScaleUnit n ^ (-(p : ℤ)) :
          (Localization.Away n)ˣ) : Localization.Away n)) := by
        rw [Units.val_mul, mul_assoc]
    _ = 0 := by rw [hzero, zero_mul]

/-- Every element of `Localization.Away n` can be written in the form `k * n ^ (-p)` for some
`k : ℤ` and `p : ℕ`. -/
theorem exists_int_nat_eq_mul_scaleUnit_neg {n : ℤ} (α : Localization.Away n) :
    ∃ (k : ℤ) (p : ℕ),
      α = algebraMap ℤ (Localization.Away n) k *
        (((localizationScaleUnit n ^ (-(p : ℤ)) : (Localization.Away n)ˣ) :
          Localization.Away n)) := by
  obtain ⟨p, k, hpk⟩ := IsLocalization.Away.surj n α
  refine ⟨k, p, ?_⟩
  have hpk' : α * (((localizationScaleUnit n ^ (p : ℤ) : (Localization.Away n)ˣ) :
      Localization.Away n)) = algebraMap ℤ (Localization.Away n) k := by
    simpa [zpow_natCast, val_localizationScaleUnit] using hpk
  calc
    α = α * (((localizationScaleUnit n ^ (p : ℤ) * localizationScaleUnit n ^ (-(p : ℤ)) :
          (Localization.Away n)ˣ) : Localization.Away n)) := by
        rw [← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, mul_one]
    _ = (α * (((localizationScaleUnit n ^ (p : ℤ) : (Localization.Away n)ˣ) :
          Localization.Away n))) * (((localizationScaleUnit n ^ (-(p : ℤ)) :
          (Localization.Away n)ˣ) : Localization.Away n)) := by
        rw [Units.val_mul, mul_assoc]
    _ = algebraMap ℤ (Localization.Away n) k *
        (((localizationScaleUnit n ^ (-(p : ℤ)) : (Localization.Away n)ˣ) :
          Localization.Away n)) := by rw [hpk']

end LocalizationToRat

/-! ### Universal Geometric Sum in $\mathbb{Z}[1/n]$ -/

section GeomSum

/-- Universal geometric sum $\sum_{0 \le i < r} n^{c i}$ (for $r \ge 0$) and its signed negative
extension $-\sum_{0 \le i < -r} n^{-c(i+1)}$ (for $r < 0$) in `Localization.Away n`. -/
@[expose] noncomputable def geomSumPow (n c r : ℤ) : Localization.Away n :=
  if 0 ≤ r then
    ∑ i ∈ Finset.range r.toNat,
      (((localizationScaleUnit n ^ c : (Localization.Away n)ˣ) : Localization.Away n)) ^ i
  else
    -∑ i ∈ Finset.range (-r).toNat,
      (((localizationScaleUnit n ^ (-c) : (Localization.Away n)ˣ) : Localization.Away n)) ^ (i + 1)

/-- Unfolding equation for `geomSumPow`. -/
theorem geomSumPow_def (n c r : ℤ) :
    geomSumPow n c r =
      if 0 ≤ r then
        ∑ i ∈ Finset.range r.toNat,
          (((localizationScaleUnit n ^ c : (Localization.Away n)ˣ) : Localization.Away n)) ^ i
      else
        -∑ i ∈ Finset.range (-r).toNat,
          (((localizationScaleUnit n ^ (-c) : (Localization.Away n)ˣ) :
            Localization.Away n)) ^ (i + 1) := rfl

/-- At `r = 0`, `geomSumPow n c 0 = 0`. -/
@[simp, grind =] theorem geomSumPow_zero_right (n c : ℤ) : geomSumPow n c 0 = 0 := by
  simp [geomSumPow_def]

/-- At `r = 1`, `geomSumPow n c 1 = 1`. -/
@[simp, grind =] theorem geomSumPow_one_right (n c : ℤ) : geomSumPow n c 1 = 1 := by
  simp [geomSumPow_def]

/-- At `c = 0`, `geomSumPow n 0 r = (r : Localization.Away n)`. -/
@[simp, grind =] theorem geomSumPow_zero_left (n r : ℤ) :
    geomSumPow n 0 r = (r : Localization.Away n) := by
  rw [geomSumPow_def]
  split_ifs with hr
  · simp only [zpow_zero, Units.val_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hr]
  · simp only [neg_zero, zpow_zero, Units.val_one, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    have hnat : ((-r).toNat : ℤ) = -r := Int.toNat_of_nonneg (by omega)
    rw [← Int.cast_natCast, hnat, Int.cast_neg, neg_neg]

private lemma scaleUnit_zpow_pow_nat (n c : ℤ) (k : ℕ) :
    (((localizationScaleUnit n ^ c : (Localization.Away n)ˣ) : Localization.Away n)) ^ k =
      (((localizationScaleUnit n ^ ((k : ℤ) * c) : (Localization.Away n)ˣ) :
        Localization.Away n)) := by
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm c (k : ℤ)]

/-- Step identity `geomSumPow n c (r + 1) = geomSumPow n c r + (localizationScaleUnit n) ^ (r * c)`
for all `n, c, r : ℤ`. -/
theorem geomSumPow_succ (n c r : ℤ) :
    geomSumPow n c (r + 1) =
      geomSumPow n c r +
        (((localizationScaleUnit n ^ (r * c) : (Localization.Away n)ˣ) :
          Localization.Away n)) := by
  rcases lt_trichotomy r (-1) with hr | rfl | hr
  · have hr1 : ¬ (0 ≤ r + 1) := by omega
    have hr0 : ¬ (0 ≤ r) := by omega
    rw [geomSumPow_def, ite_eq_right_iff.mpr fun h ↦ absurd h hr1,
      geomSumPow_def, ite_eq_right_iff.mpr fun h ↦ absurd h hr0]
    have hnat : (-r).toNat = (-(r + 1)).toNat + 1 := by omega
    have hpow : ((-(r + 1)).toNat + 1 : ℤ) * (-c) = r * c := by
      have h1 : ((-(r + 1)).toNat : ℤ) = -(r + 1) := Int.toNat_of_nonneg (by omega)
      rw [h1]
      ring
    have hterm : (((localizationScaleUnit n ^ (-c) : (Localization.Away n)ˣ) :
          Localization.Away n)) ^ ((-(r + 1)).toNat + 1) =
        (((localizationScaleUnit n ^ (r * c) : (Localization.Away n)ˣ) :
          Localization.Away n)) := by
      rw [scaleUnit_zpow_pow_nat]
      push_cast
      rw [hpow]
    rw [hnat, Finset.sum_range_succ, hterm]
    ring
  · have hr0 : ¬ (0 ≤ (-1 : ℤ)) := by omega
    rw [show (-1 : ℤ) + 1 = 0 by ring, geomSumPow_zero_right,
      geomSumPow_def, ite_eq_right_iff.mpr fun h ↦ absurd h hr0]
    simp [neg_add_cancel]
  · have hr0 : 0 ≤ r := by omega
    have hr1 : 0 ≤ r + 1 := by omega
    rw [geomSumPow_def, ite_eq_left_iff.mpr fun h ↦ absurd hr1 h,
      geomSumPow_def, ite_eq_left_iff.mpr fun h ↦ absurd hr0 h]
    have hnat : (r + 1).toNat = r.toNat + 1 := by omega
    rw [hnat, Finset.sum_range_succ, scaleUnit_zpow_pow_nat, Int.toNat_of_nonneg hr0]

/-- Cocycle addition law `geomSumPow n c (r + s) = geomSumPow n c r + n ^ (r * c) *
geomSumPow n c s` for all `n, c, r, s : ℤ`. -/
theorem geomSumPow_add_right (n c r s : ℤ) :
    geomSumPow n c (r + s) =
      geomSumPow n c r +
        (((localizationScaleUnit n ^ (r * c) : (Localization.Away n)ˣ) :
          Localization.Away n)) * geomSumPow n c s := by
  induction s using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, geomSumPow_succ, ih, geomSumPow_succ, mul_add, add_assoc]
    congr 1; congr 1
    rw [← Units.val_mul, ← zpow_add, ← add_mul]
  | pred k ih =>
    have hstep := geomSumPow_succ n c (r + (-(k : ℤ) - 1))
    rw [show r + (-(k : ℤ) - 1) + 1 = r + -(k : ℤ) by ring, ih] at hstep
    have hstep' := eq_sub_of_add_eq hstep.symm
    have hs := geomSumPow_succ n c (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring] at hs
    have hs' := eq_sub_of_add_eq hs.symm
    have hmul : (((localizationScaleUnit n ^ (r * c) : (Localization.Away n)ˣ) :
          Localization.Away n)) *
        (((localizationScaleUnit n ^ ((-(k : ℤ) - 1) * c) : (Localization.Away n)ˣ) :
          Localization.Away n)) =
        (((localizationScaleUnit n ^ ((r + (-(k : ℤ) - 1)) * c) : (Localization.Away n)ˣ) :
          Localization.Away n)) := by
      rw [← Units.val_mul, ← zpow_add, ← add_mul]
    rw [hs', mul_sub, hmul, hstep']
    ring

/-- Telescoping identity `(n ^ c - 1) * geomSumPow n c r = n ^ (r * c) - 1` for all
`n, c, r : ℤ`. -/
theorem scaleUnit_zpow_sub_one_mul_geomSumPow (n c r : ℤ) :
    ((((localizationScaleUnit n ^ c : (Localization.Away n)ˣ) : Localization.Away n)) - 1) *
        geomSumPow n c r =
      (((localizationScaleUnit n ^ (r * c) : (Localization.Away n)ˣ) :
        Localization.Away n)) - 1 := by
  induction r using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [geomSumPow_succ, mul_add, ih]
    have hmul : (((localizationScaleUnit n ^ c : (Localization.Away n)ˣ) :
          Localization.Away n)) *
        (((localizationScaleUnit n ^ ((k : ℤ) * c) : (Localization.Away n)ˣ) :
          Localization.Away n)) =
        (((localizationScaleUnit n ^ (((k : ℤ) + 1) * c) : (Localization.Away n)ˣ) :
          Localization.Away n)) := by
      rw [← Units.val_mul, ← zpow_add, show c + (k : ℤ) * c = ((k : ℤ) + 1) * c by ring]
    rw [sub_mul, one_mul, hmul]; ring
  | pred k ih =>
    have hs := geomSumPow_succ n c (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring] at hs
    have hs' := eq_sub_of_add_eq hs.symm
    have hmul : (((localizationScaleUnit n ^ c : (Localization.Away n)ˣ) :
          Localization.Away n)) *
        (((localizationScaleUnit n ^ ((-(k : ℤ) - 1) * c) : (Localization.Away n)ˣ) :
          Localization.Away n)) =
        (((localizationScaleUnit n ^ (-(k : ℤ) * c) : (Localization.Away n)ˣ) :
          Localization.Away n)) := by
      rw [← Units.val_mul, ← zpow_add, show c + (-(k : ℤ) - 1) * c = -(k : ℤ) * c by ring]
    rw [hs', mul_sub, ih, sub_mul, one_mul, hmul]; ring

/-- Image of `geomSumPow n c r` under `localizationToRat hn0` when `(n : ℚ) ^ c ≠ 1`. -/
theorem localizationToRat_geomSumPow {n : ℤ} (hn0 : n ≠ 0) {c : ℤ} (hc : (n : ℚ) ^ c ≠ 1)
    (r : ℤ) :
    localizationToRat hn0 (geomSumPow n c r) = ((n : ℚ) ^ (r * c) - 1) / ((n : ℚ) ^ c - 1) := by
  have hmul := congrArg (localizationToRat hn0) (scaleUnit_zpow_sub_one_mul_geomSumPow n c r)
  simp only [map_mul, map_sub, map_one, localizationToRat_scaleUnit_zpow] at hmul
  exact (eq_div_iff (sub_ne_zero.mpr hc)).mpr (by linarith)

/-- For `n ∉ {0, 1, -1}` and `c ≠ 0`, `(n : ℚ) ^ c ≠ 1`. -/
theorem zpow_rat_ne_one_of_ne {n : ℤ} (hn0 : n ≠ 0) (hn1 : n ≠ 1) (hnm1 : n ≠ -1) {c : ℤ}
    (hc : c ≠ 0) : (n : ℚ) ^ c ≠ 1 := by
  intro hpow
  let u : ℚˣ := Units.mk0 (n : ℚ) (Int.cast_ne_zero.mpr hn0)
  have hu : u ^ c = 1 := Units.ext (by simpa [u] using hpow)
  have hu_abs : u ^ c.natAbs = 1 := by
    rcases Int.natAbs_eq c with hcpos | hcneg
    · rw [← zpow_natCast, ← hcpos, hu]
    · have h1 : (u ^ c.natAbs)⁻¹ = 1 := by
        rw [← zpow_natCast, ← zpow_neg, ← hcneg, hu]
      exact inv_eq_one.mp h1
  have hpow_abs : (n : ℚ) ^ c.natAbs = 1 := by
    simpa [u] using congrArg Units.val hu_abs
  have hpow_int : n ^ c.natAbs = 1 := by
    exact_mod_cast hpow_abs
  have hpow_nat : n.natAbs ^ c.natAbs = 1 := by
    rw [← Int.natAbs_pow, hpow_int]; rfl
  have hnat_abs : n.natAbs = 1 :=
    (Nat.pow_eq_one.mp hpow_nat).resolve_right (Int.natAbs_ne_zero.mpr hc)
  rcases Int.natAbs_eq_iff.mp hnat_abs with rfl | rfl
  · exact hn1 rfl
  · exact hnm1 rfl

end GeomSum

/-! ### Fractional Powers $a^\alpha$ and Normal Form $a^\alpha t^c$ -/

section NormalForm

/-- Fractional power $a^\alpha$ in `BaumslagSolitar 1 n` (`n ≠ 0`) for `α : Localization.Away n`. -/
@[expose] noncomputable def bsPowA {n : ℤ} (hn0 : n ≠ 0) (α : Localization.Away n) :
    BaumslagSolitar 1 n :=
  (oneRightMulEquiv hn0).symm (SemidirectProduct.inl (Multiplicative.ofAdd α))

/-- Unfolding equation for `bsPowA`. -/
theorem bsPowA_def {n : ℤ} (hn0 : n ≠ 0) (α : Localization.Away n) :
    bsPowA hn0 α =
      (oneRightMulEquiv hn0).symm (SemidirectProduct.inl (Multiplicative.ofAdd α)) := rfl

/-- Normal form $a^\alpha t^c$ in `BaumslagSolitar 1 n` (`n ≠ 0`). -/
@[expose] noncomputable def bsNormalForm {n : ℤ} (hn0 : n ≠ 0) (α : Localization.Away n)
    (c : ℤ) : BaumslagSolitar 1 n :=
  bsPowA hn0 α * (t 1 n) ^ c

/-- Unfolding equation for `bsNormalForm`. -/
theorem bsNormalForm_def {n : ℤ} (hn0 : n ≠ 0) (α : Localization.Away n) (c : ℤ) :
    bsNormalForm hn0 α c = bsPowA hn0 α * (t 1 n) ^ c := rfl

private lemma oneRightMulEquiv_t_zpow {n : ℤ} (hn0 : n ≠ 0) (c : ℤ) :
    oneRightMulEquiv hn0 ((t 1 n) ^ c) = SemidirectProduct.inr (Multiplicative.ofAdd c) := by
  rw [map_zpow, oneRightMulEquiv_t, ← SemidirectProduct.inr.map_zpow]
  congr 1
  exact Multiplicative.toAdd.injective (by simp)

/-- Image of `bsPowA hn0 α` under `oneRightMulEquiv hn0`. -/
@[simp, grind =] theorem oneRightMulEquiv_bsPowA {n : ℤ} (hn0 : n ≠ 0)
    (α : Localization.Away n) :
    oneRightMulEquiv hn0 (bsPowA hn0 α) = SemidirectProduct.inl (Multiplicative.ofAdd α) := by
  rw [bsPowA_def, MulEquiv.apply_symm_apply]

/-- Image of `bsNormalForm hn0 α c` under `oneRightMulEquiv hn0`. -/
@[simp, grind =] theorem oneRightMulEquiv_bsNormalForm {n : ℤ} (hn0 : n ≠ 0)
    (α : Localization.Away n) (c : ℤ) :
    oneRightMulEquiv hn0 (bsNormalForm hn0 α c) =
      SemidirectProduct.inl (Multiplicative.ofAdd α) *
        SemidirectProduct.inr (Multiplicative.ofAdd c) := by
  rw [bsNormalForm_def, map_mul, oneRightMulEquiv_bsPowA, oneRightMulEquiv_t_zpow]

/-- On `BaumslagSolitar 1 n` (`n ≠ 0`), `exponentHom 1 n` equals the right projection of
`oneRightMulEquiv hn0`. -/
theorem exponentHom_one_eq_rightHom_comp {n : ℤ} (hn0 : n ≠ 0) :
    exponentHom 1 n = SemidirectProduct.rightHom.comp (oneRightMulEquiv hn0).toMonoidHom := by
  ext <;> simp

/-- `exponentHom 1 n` vanishes on `bsPowA hn0 α`. -/
@[simp, grind =] theorem exponentHom_bsPowA {n : ℤ} (hn0 : n ≠ 0) (α : Localization.Away n) :
    exponentHom 1 n (bsPowA hn0 α) = 1 := by
  rw [exponentHom_one_eq_rightHom_comp hn0]; simp

/-- `exponentHom 1 n` evaluates `bsNormalForm hn0 α c` to `Multiplicative.ofAdd c`. -/
@[simp, grind =] theorem exponentHom_bsNormalForm {n : ℤ} (hn0 : n ≠ 0)
    (α : Localization.Away n) (c : ℤ) :
    exponentHom 1 n (bsNormalForm hn0 α c) = Multiplicative.ofAdd c := by
  rw [exponentHom_one_eq_rightHom_comp hn0]; simp

/-- `bsPowA hn0 0 = 1`. -/
@[simp, grind =] theorem bsPowA_zero {n : ℤ} (hn0 : n ≠ 0) : bsPowA hn0 0 = 1 :=
  (oneRightMulEquiv hn0).injective (by simp [ofAdd_zero])

/-- `bsPowA hn0` on an integer cast `(k : Localization.Away n)` equals `(a 1 n) ^ k`. -/
theorem bsPowA_intCast {n : ℤ} (hn0 : n ≠ 0) (k : ℤ) :
    bsPowA hn0 (k : Localization.Away n) = (a 1 n) ^ k := by
  apply (oneRightMulEquiv hn0).injective
  rw [oneRightMulEquiv_bsPowA, map_zpow, oneRightMulEquiv_a, ← SemidirectProduct.inl.map_zpow]
  congr 1
  exact Multiplicative.toAdd.injective (by simp)

/-- Explicit formula `a ^ (k * n ^ (-p)) = t ^ (-p) * a ^ k * t ^ p` in `BaumslagSolitar 1 n`. -/
theorem bsPowA_mul_scaleUnit_zpow_neg {n : ℤ} (hn0 : n ≠ 0) (k : ℤ) (p : ℕ) :
    bsPowA hn0
        (algebraMap ℤ (Localization.Away n) k *
          (((localizationScaleUnit n ^ (-(p : ℤ)) : (Localization.Away n)ˣ) :
            Localization.Away n))) =
      (t 1 n) ^ (-(p : ℤ)) * (a 1 n) ^ k * (t 1 n) ^ (p : ℤ) := by
  apply (oneRightMulEquiv hn0).injective
  have ha : oneRightMulEquiv hn0 ((a 1 n) ^ k) =
      SemidirectProduct.inl (Multiplicative.ofAdd (k : Localization.Away n)) := by
    rw [← bsPowA_intCast hn0 k, oneRightMulEquiv_bsPowA]
  have hrhs : oneRightMulEquiv hn0 ((t 1 n) ^ (-(p : ℤ)) * (a 1 n) ^ k * (t 1 n) ^ (p : ℤ)) =
      SemidirectProduct.inl (Multiplicative.ofAdd
        (algebraMap ℤ (Localization.Away n) k *
          (((localizationScaleUnit n ^ (-(p : ℤ)) : (Localization.Away n)ˣ) :
            Localization.Away n)))) := by
    rw [map_mul, map_mul, oneRightMulEquiv_t_zpow, ha, oneRightMulEquiv_t_zpow,
      show Multiplicative.ofAdd (p : ℤ) = (Multiplicative.ofAdd (-(p : ℤ)))⁻¹ from
        Multiplicative.toAdd.injective (by simp),
      ← SemidirectProduct.inl_aut, localizationScaleAction_apply_ofAdd]
    congr 1; apply Multiplicative.toAdd.injective
    simp [eq_intCast (algebraMap ℤ (Localization.Away n)) k, mul_comm]
  rw [oneRightMulEquiv_bsPowA, hrhs]

/-- Equality criterion for normal forms `bsNormalForm`. -/
@[simp, grind =] theorem bsNormalForm_inj {n : ℤ} (hn0 : n ≠ 0)
    {α₁ α₂ : Localization.Away n} {c₁ c₂ : ℤ} :
    bsNormalForm hn0 α₁ c₁ = bsNormalForm hn0 α₂ c₂ ↔ α₁ = α₂ ∧ c₁ = c₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hα, hc⟩ ↦ by subst hα; subst hc; rfl⟩
  have h1 := congrArg (oneRightMulEquiv hn0) h
  simp only [oneRightMulEquiv_bsNormalForm] at h1
  have hl := congrArg (fun x ↦ Multiplicative.toAdd x.left) h1
  have hr := congrArg (fun x ↦ Multiplicative.toAdd x.right) h1
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
    map_one, SemidirectProduct.left_inr, mul_one, SemidirectProduct.mul_right,
    SemidirectProduct.right_inr, one_mul, toAdd_ofAdd] at hl hr
  exact ⟨hl, hr⟩

/-- Injectivity of the normal-form parameterization `(α, c) ↦ bsNormalForm hn0 α c`. -/
theorem bsNormalForm_injective {n : ℤ} (hn0 : n ≠ 0) :
    Function.Injective (fun p : Localization.Away n × ℤ ↦ bsNormalForm hn0 p.1 p.2) := by
  intro p q hpq
  have h := (bsNormalForm_inj hn0).mp hpq
  exact Prod.ext h.1 h.2

/-- Every element of `BaumslagSolitar 1 n` (`n ≠ 0`) admits a unique normal form `a ^ α * t ^ c`. -/
theorem existsUnique_bsNormalForm {n : ℤ} (hn0 : n ≠ 0) (g : BaumslagSolitar 1 n) :
    ∃! p : Localization.Away n × ℤ, bsNormalForm hn0 p.1 p.2 = g := by
  let x := oneRightMulEquiv hn0 g
  refine ⟨(Multiplicative.toAdd x.left, Multiplicative.toAdd x.right), ?_, fun q hq ↦ ?_⟩
  · apply (oneRightMulEquiv hn0).injective
    rw [oneRightMulEquiv_bsNormalForm]
    exact SemidirectProduct.inl_left_mul_inr_right x
  · apply bsNormalForm_injective hn0
    dsimp only at hq ⊢
    rw [hq]
    apply (oneRightMulEquiv hn0).injective
    rw [oneRightMulEquiv_bsNormalForm]
    exact (SemidirectProduct.inl_left_mul_inr_right x).symm

/-- Multiplication law `(a ^ α₁ * t ^ c₁) * (a ^ α₂ * t ^ c₂) = a ^ (α₁ + n ^ c₁ * α₂) *
t ^ (c₁ + c₂)` for normal forms in `BaumslagSolitar 1 n`. -/
theorem bsNormalForm_mul {n : ℤ} (hn0 : n ≠ 0) (α₁ α₂ : Localization.Away n) (c₁ c₂ : ℤ) :
    bsNormalForm hn0 α₁ c₁ * bsNormalForm hn0 α₂ c₂ =
      bsNormalForm hn0
        (α₁ + (((localizationScaleUnit n ^ c₁ : (Localization.Away n)ˣ) :
          Localization.Away n)) * α₂)
        (c₁ + c₂) := by
  apply (oneRightMulEquiv hn0).injective
  simp only [map_mul, oneRightMulEquiv_bsNormalForm]
  ext <;> simp

/-- `bsNormalForm hn0 0 0 = 1`. -/
@[simp, grind =] theorem bsNormalForm_one {n : ℤ} (hn0 : n ≠ 0) :
    bsNormalForm hn0 0 0 = 1 := by
  rw [bsNormalForm_def, bsPowA_zero, zpow_zero, mul_one]

/-- `bsNormalForm hn0 α c = 1` iff `α = 0` and `c = 0`. -/
@[simp, grind =] theorem bsNormalForm_eq_one_iff {n : ℤ} (hn0 : n ≠ 0)
    (α : Localization.Away n) (c : ℤ) :
    bsNormalForm hn0 α c = 1 ↔ α = 0 ∧ c = 0 := by
  rw [← bsNormalForm_one hn0, bsNormalForm_inj]

end NormalForm

/-! ### Equations (2)--(3) and Normal-Form Calculus -/

section Calculi

/-- Right-shifting relation $t^p a^k = a^{k n^p} t^p$ for $p \in \mathbb{N}$ and $k \in
\mathbb{Z}$ in `BaumslagSolitar 1 n`. -/
theorem jump_right (n : ℤ) (p : ℕ) (k : ℤ) :
    (t 1 n) ^ (p : ℤ) * (a 1 n) ^ k = (a 1 n) ^ (k * n ^ p) * (t 1 n) ^ (p : ℤ) := by
  have h1 (m : ℤ) : t 1 n * (a 1 n) ^ m = (a 1 n) ^ (m * n) * t 1 n := by
    have hc : t 1 n * a 1 n * (t 1 n)⁻¹ = (a 1 n) ^ n := by simpa using conj_t_a_zpow 1 n
    have hconj := map_zpow (MulAut.conj (t 1 n)).toMonoidHom (a 1 n) m
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hconj
    rw [hc, ← zpow_mul, mul_comm n m] at hconj
    rw [← hconj]
    group
  induction p with
  | zero => simp
  | succ p ih =>
    have htp : t 1 n * (t 1 n) ^ (p : ℤ) = (t 1 n) ^ ((p + 1 : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_one, add_comm (p : ℤ) 1, zpow_add, zpow_one]
    rw [← htp, mul_assoc, ih, ← mul_assoc, h1, mul_assoc, pow_succ, mul_assoc]

/-- Left-shifting relation $a^k t^{-p} = t^{-p} a^{k n^p}$ for $p \in \mathbb{N}$ and $k \in
\mathbb{Z}$ in `BaumslagSolitar 1 n`. -/
theorem jump_left (n : ℤ) (p : ℕ) (k : ℤ) :
    (a 1 n) ^ k * (t 1 n) ^ (-(p : ℤ)) = (t 1 n) ^ (-(p : ℤ)) * (a 1 n) ^ (k * n ^ p) := by
  have h := congrArg (fun x ↦ (t 1 n) ^ (-(p : ℤ)) * x * (t 1 n) ^ (-(p : ℤ)))
    (jump_right n p k)
  simpa [zpow_neg, mul_assoc] using h

/-- Moving `t ^ c` past `a ^ α`: $t^c a^\alpha = a^{\alpha n^c} t^c$. -/
theorem zpow_t_mul_bsPowA {n : ℤ} (hn0 : n ≠ 0) (c : ℤ) (α : Localization.Away n) :
    (t 1 n) ^ c * bsPowA hn0 α =
      bsPowA hn0
          (α * (((localizationScaleUnit n ^ c : (Localization.Away n)ˣ) : Localization.Away n))) *
        (t 1 n) ^ c := by
  apply (oneRightMulEquiv hn0).injective
  simp only [map_mul, oneRightMulEquiv_t_zpow, oneRightMulEquiv_bsPowA]
  ext <;> simp [mul_comm]

/-- Moving `a ^ α` past `t ^ c`: $a^\alpha t^c = t^c a^{\alpha n^{-c}}$. -/
theorem bsPowA_mul_zpow_t {n : ℤ} (hn0 : n ≠ 0) (α : Localization.Away n) (c : ℤ) :
    bsPowA hn0 α * (t 1 n) ^ c =
      (t 1 n) ^ c *
        bsPowA hn0
          (α * (((localizationScaleUnit n ^ (-c) : (Localization.Away n)ˣ) :
            Localization.Away n))) := by
  have h := zpow_t_mul_bsPowA hn0 c
    (α * (((localizationScaleUnit n ^ (-c) : (Localization.Away n)ˣ) : Localization.Away n)))
  rw [mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, mul_one]
    at h
  exact h.symm

/-- Addition of fractional exponents: $a^\alpha a^\beta = a^{\alpha + \beta}$. -/
@[simp, grind =] theorem bsPowA_mul_bsPowA {n : ℤ} (hn0 : n ≠ 0) (α β : Localization.Away n) :
    bsPowA hn0 α * bsPowA hn0 β = bsPowA hn0 (α + β) := by
  apply (oneRightMulEquiv hn0).injective
  simp [ofAdd_add]

/-- Integer powers of `bsPowA`: $(a^\alpha)^r = a^{r \alpha}$. -/
theorem bsPowA_zpow {n : ℤ} (hn0 : n ≠ 0) (α : Localization.Away n) (r : ℤ) :
    (bsPowA hn0 α) ^ r = bsPowA hn0 ((r : Localization.Away n) * α) := by
  apply (oneRightMulEquiv hn0).injective
  rw [map_zpow, oneRightMulEquiv_bsPowA, oneRightMulEquiv_bsPowA, ← SemidirectProduct.inl.map_zpow]
  congr 1
  exact Multiplicative.toAdd.injective (by simp [zsmul_eq_mul])

/-- Conjugating `bsPowA` by `(t 1 n) ^ (-c)`: $t^{-c} a^\alpha t^c = a^{\alpha n^{-c}}$. -/
theorem conj_t_neg_zpow_bsPowA {n : ℤ} (hn0 : n ≠ 0) (c : ℤ) (α : Localization.Away n) :
    (t 1 n) ^ (-c) * bsPowA hn0 α * (t 1 n) ^ c =
      bsPowA hn0
        (α * (((localizationScaleUnit n ^ (-c) : (Localization.Away n)ˣ) :
          Localization.Away n))) := by
  rw [zpow_t_mul_bsPowA hn0 (-c) α, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]

/-- Normal form of the inverse $(a^\alpha t^c)^{-1} = a^{-\alpha n^{-c}} t^{-c}$. -/
@[simp, grind =] theorem bsNormalForm_inv {n : ℤ} (hn0 : n ≠ 0) (α : Localization.Away n)
    (c : ℤ) :
    (bsNormalForm hn0 α c)⁻¹ =
      bsNormalForm hn0
        (-α * (((localizationScaleUnit n ^ (-c) : (Localization.Away n)ˣ) : Localization.Away n)))
        (-c) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [bsNormalForm_mul]
  have hcancel : α +
      (((localizationScaleUnit n ^ c : (Localization.Away n)ˣ) : Localization.Away n)) *
        (-α * (((localizationScaleUnit n ^ (-c) : (Localization.Away n)ˣ) :
          Localization.Away n))) = 0 := by
    calc
      α + (((localizationScaleUnit n ^ c : (Localization.Away n)ˣ) : Localization.Away n)) *
          (-α * (((localizationScaleUnit n ^ (-c) : (Localization.Away n)ˣ) :
            Localization.Away n)))
          = α - α * (((localizationScaleUnit n ^ c * localizationScaleUnit n ^ (-c) :
              (Localization.Away n)ˣ) : Localization.Away n)) := by rw [Units.val_mul]; ring
      _ = 0 := by rw [← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, mul_one, sub_self]
  rw [hcancel, add_neg_cancel, bsNormalForm_one]

/-- Universal power formula $(a^\alpha t^c)^r = a^{\mathrm{geomSumPow}(n, c, r)\,\alpha} t^{rc}$
valid for all `c, r : ℤ`. -/
theorem bsNormalForm_zpow {n : ℤ} (hn0 : n ≠ 0) (α : Localization.Away n) (c r : ℤ) :
    (bsNormalForm hn0 α c) ^ r = bsNormalForm hn0 (geomSumPow n c r * α) (r * c) := by
  induction r using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add, zpow_one, ih, bsNormalForm_mul, geomSumPow_succ]
    congr 1
    · ring
    · ring
  | pred k ih =>
    have hstep := geomSumPow_succ n c (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring] at hstep
    have hstep' := eq_sub_of_add_eq hstep.symm
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, ih, bsNormalForm_inv, bsNormalForm_mul]
    congr 1
    · have hmul : (((localizationScaleUnit n ^ (-(k : ℤ) * c) : (Localization.Away n)ˣ) :
            Localization.Away n)) *
          (-α * (((localizationScaleUnit n ^ (-c) : (Localization.Away n)ˣ) :
            Localization.Away n))) =
          -((((localizationScaleUnit n ^ ((-(k : ℤ) - 1) * c) : (Localization.Away n)ˣ) :
            Localization.Away n)) * α) := by
        calc
          (((localizationScaleUnit n ^ (-(k : ℤ) * c) : (Localization.Away n)ˣ) :
              Localization.Away n)) *
            (-α * (((localizationScaleUnit n ^ (-c) : (Localization.Away n)ˣ) :
              Localization.Away n)))
              = -((((localizationScaleUnit n ^ (-(k : ℤ) * c) * localizationScaleUnit n ^ (-c) :
                  (Localization.Away n)ˣ) : Localization.Away n)) * α) := by
                rw [Units.val_mul]; ring
          _ = -((((localizationScaleUnit n ^ ((-(k : ℤ) - 1) * c) : (Localization.Away n)ˣ) :
              Localization.Away n)) * α) := by
              rw [← zpow_add, show -(k : ℤ) * c + -c = (-(k : ℤ) - 1) * c by ring]
      rw [hmul, show -(k : ℤ) + -1 = -(k : ℤ) - 1 by ring, hstep']
      ring
    · ring

/-- Specialization of `bsNormalForm_zpow` at `c = 0`: `(bsNormalForm hn0 α 0) ^ r =
bsPowA hn0 ((r : Localization.Away n) * α)`. -/
theorem bsNormalForm_zpow_zero_exp {n : ℤ} (hn0 : n ≠ 0) (α : Localization.Away n) (r : ℤ) :
    (bsNormalForm hn0 α 0) ^ r = bsPowA hn0 ((r : Localization.Away n) * α) := by
  rw [bsNormalForm_zpow, geomSumPow_zero_left, mul_zero, bsNormalForm_def, zpow_zero, mul_one]

/-- Rational coefficient formula for the exponent in `bsNormalForm_zpow` when `n ∉ {0, 1, -1}` and
`c ≠ 0`. -/
theorem bsNormalForm_zpow_rat_coeff {n : ℤ} (hn0 : n ≠ 0) (hn1 : n ≠ 1) (hnm1 : n ≠ -1)
    {c : ℤ} (hc : c ≠ 0) (r : ℤ) (α : Localization.Away n) :
    localizationToRat hn0 (geomSumPow n c r * α) =
      ((n : ℚ) ^ (r * c) - 1) / ((n : ℚ) ^ c - 1) * localizationToRat hn0 α := by
  rw [map_mul, localizationToRat_geomSumPow hn0 (zpow_rat_ne_one_of_ne hn0 hn1 hnm1 hc) r]

end Calculi

/-! ### Torsion-Freeness and Word Equality -/

section TorsionFreeAndWordEq

/-- For every integer `n`, the solvable Baumslag--Solitar group `BaumslagSolitar 1 n` is
torsion-free. -/
theorem isMulTorsionFree_baumslagSolitar_one (n : ℤ) : IsMulTorsionFree (BaumslagSolitar 1 n) := by
  constructor
  intro k hk x y hxy hpow
  rcases eq_or_ne n 0 with rfl | hn0
  · apply oneZeroMulEquiv.injective
    apply Multiplicative.toAdd.injective
    have hmul : (k : ℤ) * Multiplicative.toAdd (oneZeroMulEquiv x) =
        (k : ℤ) * Multiplicative.toAdd (oneZeroMulEquiv y) := by
      have h1 := congrArg (fun z ↦ Multiplicative.toAdd (oneZeroMulEquiv z)) hpow
      simpa only [map_pow, toAdd_pow, nsmul_eq_mul] using h1
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hk) hmul
  · have hgk : (x * y⁻¹) ^ k = 1 := by
      rw [hxy.inv_right.mul_pow, inv_pow, hpow, mul_inv_cancel]
    obtain ⟨⟨α, c⟩, hnf, -⟩ := existsUnique_bsNormalForm hn0 (x * y⁻¹)
    rw [← hnf, ← zpow_natCast, bsNormalForm_zpow, bsNormalForm_eq_one_iff] at hgk
    have hc : c = 0 := (mul_eq_zero.mp hgk.2).resolve_left (Int.natCast_ne_zero.mpr hk)
    subst hc
    have hα0 : ((k : ℤ) : Localization.Away n) * α = 0 := by
      simpa only [geomSumPow_zero_left] using hgk.1
    have hrat : (k : ℚ) * localizationToRat hn0 α = 0 := by
      have h1 := congrArg (localizationToRat hn0) hα0
      rw [map_mul, map_zero, localizationToRat_intCast, Int.cast_natCast] at h1
      exact h1
    have hα : α = 0 := localizationToRat_injective hn0 <| by
      rw [map_zero]
      exact (mul_eq_zero.mp hrat).resolve_left (Nat.cast_ne_zero.mpr hk)
    subst hα
    rw [bsNormalForm_one] at hnf
    exact eq_of_mul_inv_eq_one hnf.symm

/-- Normal-form equality criterion for words of the shape $t^{-p} a^k t^{p + c}$ in
`BaumslagSolitar 1 n` (`n ≠ 0`): two such elements agree if and only if they have the same
$t$-exponent $c$ and the same rational $a$-exponent $k / n^p$. -/
theorem t_neg_pow_mul_a_zpow_mul_t_pow_eq_iff {n : ℤ} (hn0 : n ≠ 0) (p₁ p₂ : ℕ)
    (k₁ k₂ c₁ c₂ : ℤ) :
    (t 1 n) ^ (-(p₁ : ℤ)) * (a 1 n) ^ k₁ * (t 1 n) ^ ((p₁ : ℤ) + c₁) =
        (t 1 n) ^ (-(p₂ : ℤ)) * (a 1 n) ^ k₂ * (t 1 n) ^ ((p₂ : ℤ) + c₂) ↔
      c₁ = c₂ ∧ (k₁ : ℚ) / (n : ℚ) ^ p₁ = (k₂ : ℚ) / (n : ℚ) ^ p₂ := by
  have hword (p : ℕ) (k c : ℤ) :
      (t 1 n) ^ (-(p : ℤ)) * (a 1 n) ^ k * (t 1 n) ^ ((p : ℤ) + c) =
        bsNormalForm hn0
          (algebraMap ℤ (Localization.Away n) k *
            (((localizationScaleUnit n ^ (-(p : ℤ)) : (Localization.Away n)ˣ) :
              Localization.Away n))) c := by
    rw [zpow_add, ← mul_assoc, ← bsPowA_mul_scaleUnit_zpow_neg hn0 k p, bsNormalForm_def]
  have hrat (p : ℕ) (k : ℤ) :
      localizationToRat hn0
          (algebraMap ℤ (Localization.Away n) k *
            (((localizationScaleUnit n ^ (-(p : ℤ)) : (Localization.Away n)ˣ) :
              Localization.Away n))) =
        (k : ℚ) / (n : ℚ) ^ p := by
    rw [map_mul, eq_intCast (algebraMap ℤ (Localization.Away n)) k, localizationToRat_intCast,
      localizationToRat_scaleUnit_zpow, zpow_neg, zpow_natCast, div_eq_mul_inv]
  rw [hword p₁ k₁ c₁, hword p₂ k₂ c₂, bsNormalForm_inj hn0, and_comm,
    ← (localizationToRat_injective hn0).eq_iff, hrat p₁ k₁, hrat p₂ k₂]

end TorsionFreeAndWordEq

end Papers.arxiv_2602_11031

end

