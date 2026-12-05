module

/- Source paper attribution (adapted work):
   Adapted from: René Peschmann, "Exponent-one blockers and a Mordell-Weil construction of Euler
   bricks", arXiv:2605.00573 (v1), https://arxiv.org/abs/2605.00573.
   Copyright (c) 2026 René Peschmann, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original author is implied.
-/

public import Papers.arxiv_2605_00573.Setup

import Mathlib.Tactic.NormNum.Prime

/-!
# Classical Families, Semi-Scaled Fibration, Single-Blocker Conjecture, and Database Consistency

Formalization of Section 6 (`\label{sec:empirics}`, lines 1238–1506), Section 8
(`\label{ssec:reproducibility}`, lines 1617–1637), and the
Lenhart-attributed family from Section 1 (lines 161–171) of René Peschmann,
*Exponent-one blockers and a Mordell-Weil construction of Euler bricks* (`arXiv:2605.00573v1`,
`paper2.tex`). Empirical PostgreSQL counts and external Himane
citations (whose equations are omitted from `paper2.tex`) remain outside formal arithmetic scope.

## Main declarations

- **Semi-scaled coordinates & Lemma 6.1**: `EulerBrick.semiScaledPlus`,
  `EulerBrick.semiScaledMinus`, `EulerBrick.semiScaledPlus_pos`, `EulerBrick.semiScaledMinus_pos`,
  `EulerBrick.semiScaledPlus_swap`, `EulerBrick.semiScaledMinus_swap`,
  `EulerBrick.semiScaledPlus_mul_semiScaledMinus`,
  `EulerBrick.coprime_semiScaledPlus_semiScaledMinus`,
  `EulerBrick.semiScaledPlus_sq_dvd_spaceDiagNormF1`,
  `EulerBrick.semiScaledMinus_sq_dvd_spaceDiagNormF1`.
- **Strata & Conjecture 6.2**: `EulerBrick.IsStrictlySemiScaled`,
  `EulerBrick.isStrictlySemiScaled_iff_strata`, `EulerBrick.semiScaled_four_strata_partition`,
  `EulerBrick.semiScaled_four_strata_disjoint`, `EulerBrick.HasSingleExpOneBlocker`,
  `EulerBrick.SingleBlockerSemiScaledConjecture`,
  `EulerBrick.not_converse_singleBlockerSemiScaledConjecture`. Here "primitive Master-Hit" in
  `paper2.tex` (lines 131, 1188, 1468, 1478) denotes `EulerBrick.IsMasterHit a b m n` (coprime
  Euclid pairs), since requiring $\gcd(x, y, z) = 1$ forces $g_+ g_- = 1$.
- **Classical families**: Saunderson Master-Hit lift `EulerBrick.saundersonHitP1`,
  `EulerBrick.saundersonHitP2`, `EulerBrick.saundersonHitA`, `EulerBrick.saundersonHitB`,
  `EulerBrick.saundersonHitM`, `EulerBrick.saundersonHitN`, `EulerBrick.isMasterHit_saundersonHit`,
  `EulerBrick.masterEdgeX_saundersonHit`, `EulerBrick.masterEdgeY_saundersonHit`,
  `EulerBrick.masterEdgeZ_saundersonHit`, `EulerBrick.isStrictlySemiScaled_saundersonHit`,
  `EulerBrick.saunderson_isPrimitiveEulerBrick`; Lenhart family `EulerBrick.lenhartX`,
  `EulerBrick.lenhartY`, `EulerBrick.lenhartZ`, `EulerBrick.lenhart_isEulerBrick`,
  `EulerBrick.lenhart_abs_isEulerBrick`, `EulerBrick.lenhart_11_2_5_primitive_eq_masterHit_8_3_5_2`.
- **Database consistency**: `EulerBrick.masterScaleG`, `EulerBrick.masterPrimEdgeX`,
  `EulerBrick.masterPrimEdgeY`, `EulerBrick.masterPrimEdgeZ`,
  `EulerBrick.masterScaleG_eq_gcd_euclidU`, `EulerBrick.masterScaleG_eq_semiScaled_mul`,
  `EulerBrick.isPrimitiveEulerBrick_masterPrimEdge`,
  `EulerBrick.isPrimitiveEulerBrick_masterEdge_iff_masterScaleG_eq_one`.

## Source correspondence

- `paper2.tex`: Saunderson family (lines 1245–1247, 1460–1462) → `EulerBrick.saundersonHit*`,
  `EulerBrick.isMasterHit_saundersonHit`, `EulerBrick.isStrictlySemiScaled_saundersonHit`;
  Lenhart family (lines 161–171, 1248–1253) → `EulerBrick.lenhart*`;
  Lemma 6.1 `\label{lem:gpm-identity}` (lines 1368–1448) → `EulerBrick.semiScaledPlus*`,
  `EulerBrick.semiScaledMinus*`, `EulerBrick.coprime_semiScaledPlus_semiScaledMinus`;
  Conjecture 6.2 `\label{conj:single-blocker}` (lines 1450–1505) →
  `EulerBrick.IsStrictlySemiScaled`, `EulerBrick.semiScaled_four_strata_*`,
  `EulerBrick.HasSingleExpOneBlocker`, `EulerBrick.SingleBlockerSemiScaledConjecture`;
  Database consistency `\label{thm:db-consistency}` (lines 1617–1637) →
  `EulerBrick.masterScaleG*`, `EulerBrick.masterPrimEdge*`,
  `EulerBrick.isPrimitiveEulerBrick_masterPrimEdge`,
  `EulerBrick.isPrimitiveEulerBrick_masterEdge_iff_masterScaleG_eq_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace EulerBrick

/-! ### 1. Semi-Scaled Coordinates $(g_+, g_-)$ and Lemma 6.1 -/

/-- First semi-scaled fibration coordinate $g_+(a, b, m, n) = \gcd(a m + b n, a n + b m)$. -/
def semiScaledPlus (a b m n : ℕ) : ℕ := Nat.gcd (a * m + b * n) (a * n + b * m)

/-- Second semi-scaled fibration coordinate
$g_-(a, b, m, n) = \gcd(|a m - b n|, |a n - b m|)$. -/
def semiScaledMinus (a b m n : ℕ) : ℕ :=
  Nat.gcd (Int.natAbs ((a : ℤ) * m - (b : ℤ) * n)) (Int.natAbs ((a : ℤ) * n - (b : ℤ) * m))

theorem semiScaledPlus_def (a b m n : ℕ) :
    semiScaledPlus a b m n = Nat.gcd (a * m + b * n) (a * n + b * m) := rfl

theorem semiScaledMinus_def (a b m n : ℕ) :
    semiScaledMinus a b m n =
      Nat.gcd (Int.natAbs ((a : ℤ) * m - (b : ℤ) * n))
        (Int.natAbs ((a : ℤ) * n - (b : ℤ) * m)) := rfl

/-- Positivity of `semiScaledPlus a b m n` for any two Euclid pairs. -/
theorem semiScaledPlus_pos {a b m n : ℕ} (ha : IsEuclidPair a b) (hm : IsEuclidPair m n) :
    0 < semiScaledPlus a b m n := by
  have ha0 := ha.pos_left; have hm0 := hm.pos_left
  rw [semiScaledPlus_def]; exact Nat.gcd_pos_of_pos_left _ (by positivity)

/-- Positivity of `semiScaledMinus a b m n` for any two Euclid pairs. -/
theorem semiScaledMinus_pos {a b m n : ℕ} (ha : IsEuclidPair a b) (hm : IsEuclidPair m n) :
    0 < semiScaledMinus a b m n := by
  rw [semiScaledMinus_def]
  refine Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr ?_)
  have hba : (b : ℤ) < a := by exact_mod_cast ha.lt
  have hnm : (n : ℤ) < m := by exact_mod_cast hm.lt
  have hb0 : (0 : ℤ) < b := by exact_mod_cast ha.pos_right
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hm.pos_right
  nlinarith

/-- Slot-swap symmetry $\sigma(a, b, m, n) = (m, n, a, b)$ preserves `semiScaledPlus`. -/
theorem semiScaledPlus_swap (a b m n : ℕ) :
    semiScaledPlus m n a b = semiScaledPlus a b m n := by
  rw [semiScaledPlus_def, semiScaledPlus_def, show m * a + n * b = a * m + b * n by ring,
    show m * b + n * a = a * n + b * m by ring]

/-- Slot-swap symmetry $\sigma(a, b, m, n) = (m, n, a, b)$ preserves `semiScaledMinus`. -/
theorem semiScaledMinus_swap (a b m n : ℕ) :
    semiScaledMinus m n a b = semiScaledMinus a b m n := by
  rw [semiScaledMinus_def, semiScaledMinus_def, show (m : ℤ) * a - n * b = a * m - b * n by ring,
    show (m : ℤ) * b - n * a = -(a * n - b * m) by ring, Int.natAbs_neg]

private lemma odd_coprime_two {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) : Nat.Coprime p 2 :=
  hp.coprime_iff_not_dvd.mpr fun h ↦
    hne ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)

private lemma coprime_sub_add_of_isEuclidPair {a b : ℕ} (ha : IsEuclidPair a b) :
    Nat.Coprime (a - b) (a + b) := by
  by_contra hnc
  set g := Nat.gcd (a - b) (a + b); set p := g.minFac
  have hp : p.Prime := Nat.minFac_prime (by rwa [Nat.coprime_iff_gcd_eq_one] at hnc)
  have hp_sub : p ∣ a - b := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_left _ _)
  have hp_add : p ∣ a + b := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_right _ _)
  have hle : b ≤ a := ha.lt.le
  have hp2 := odd_coprime_two hp fun h2 ↦ by
    have h2s : 2 ∣ a - b := h2 ▸ hp_sub; have hodd := ha.sub_mod_two; omega
  exact hp.not_dvd_one (ha.coprime.gcd_eq_one ▸ Nat.dvd_gcd
    (hp2.dvd_of_dvd_mul_left ((show (a - b) + (a + b) = 2 * a by omega) ▸ dvd_add hp_sub hp_add))
    (hp2.dvd_of_dvd_mul_left
      ((show (a + b) - (a - b) = 2 * b by omega) ▸ Nat.dvd_sub hp_add hp_sub)))

private lemma semiScaledPlus_dvd_euclidU_left {a b m n : ℕ} (ha : IsEuclidPair a b)
    (hm : IsEuclidPair m n) : semiScaledPlus a b m n ∣ euclidU a b := by
  set g := semiScaledPlus a b m n
  have hgA : (g : ℤ) ∣ a * m + b * n := by exact_mod_cast Nat.gcd_dvd_left _ _
  have hgB : (g : ℤ) ∣ a * n + b * m := by exact_mod_cast Nat.gcd_dvd_right _ _
  have hgm : g ∣ m * euclidU a b := Int.natCast_dvd_natCast.mp (by
    push_cast; rw [show (m : ℤ) * (euclidU a b : ℤ) =
      a * (a * m + b * n) - b * (a * n + b * m) by rw [euclidU_coe ha.lt]; ring]
    exact dvd_sub (hgA.mul_left _) (hgB.mul_left _))
  have hgn : g ∣ n * euclidU a b := Int.natCast_dvd_natCast.mp (by
    push_cast; rw [show (n : ℤ) * (euclidU a b : ℤ) =
      -(b * (a * m + b * n) - a * (a * n + b * m)) by rw [euclidU_coe ha.lt]; ring]
    exact (dvd_sub (hgA.mul_left _) (hgB.mul_left _)).neg_right)
  have hgcd := Nat.dvd_gcd hgm hgn
  rwa [Nat.gcd_mul_right, hm.coprime.gcd_eq_one, one_mul] at hgcd

private lemma semiScaledPlus_dvd_euclidU_right {a b m n : ℕ} (ha : IsEuclidPair a b)
    (hm : IsEuclidPair m n) : semiScaledPlus a b m n ∣ euclidU m n :=
  semiScaledPlus_swap m n a b ▸ semiScaledPlus_dvd_euclidU_left hm ha

private lemma semiScaledMinus_dvd_euclidU_left {a b m n : ℕ} (ha : IsEuclidPair a b)
    (hm : IsEuclidPair m n) : semiScaledMinus a b m n ∣ euclidU a b := by
  set g := semiScaledMinus a b m n
  have hgC : (g : ℤ) ∣ a * m - b * n := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hgD : (g : ℤ) ∣ a * n - b * m := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hgm : g ∣ m * euclidU a b := Int.natCast_dvd_natCast.mp (by
    push_cast; rw [show (m : ℤ) * (euclidU a b : ℤ) =
      a * (a * m - b * n) + b * (a * n - b * m) by rw [euclidU_coe ha.lt]; ring]
    exact dvd_add (hgC.mul_left _) (hgD.mul_left _))
  have hgn : g ∣ n * euclidU a b := Int.natCast_dvd_natCast.mp (by
    push_cast; rw [show (n : ℤ) * (euclidU a b : ℤ) =
      b * (a * m - b * n) + a * (a * n - b * m) by rw [euclidU_coe ha.lt]; ring]
    exact dvd_add (hgC.mul_left _) (hgD.mul_left _))
  have hgcd := Nat.dvd_gcd hgm hgn
  rwa [Nat.gcd_mul_right, hm.coprime.gcd_eq_one, one_mul] at hgcd

private lemma semiScaledMinus_dvd_euclidU_right {a b m n : ℕ} (ha : IsEuclidPair a b)
    (hm : IsEuclidPair m n) : semiScaledMinus a b m n ∣ euclidU m n :=
  semiScaledMinus_swap m n a b ▸ semiScaledMinus_dvd_euclidU_left hm ha

/-- For any two Euclid pairs $(a, b)$ and $(m, n)$, the semi-scaled coordinates $g_+$ and $g_-$
are coprime. -/
theorem coprime_semiScaledPlus_semiScaledMinus {a b m n : ℕ} (ha : IsEuclidPair a b)
    (hm : IsEuclidPair m n) :
    Nat.Coprime (semiScaledPlus a b m n) (semiScaledMinus a b m n) := by
  by_contra hnc
  set g := Nat.gcd (semiScaledPlus a b m n) (semiScaledMinus a b m n); set p := g.minFac
  have hp : p.Prime := Nat.minFac_prime (by rwa [Nat.coprime_iff_gcd_eq_one] at hnc)
  have hpp : p ∣ semiScaledPlus a b m n := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_left _ _)
  have hpm : p ∣ semiScaledMinus a b m n := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_right _ _)
  have hp2 := odd_coprime_two hp fun h2 ↦ by
    have h2p : 2 ∣ semiScaledPlus a b m n := h2 ▸ hpp
    have hodd := Nat.odd_iff.mp
      ((odd_euclidU ha).of_dvd_nat (semiScaledPlus_dvd_euclidU_left ha hm))
    omega
  have hpA : (p : ℤ) ∣ a * m + b * n := by exact_mod_cast hpp.trans (Nat.gcd_dvd_left _ _)
  have hpB : (p : ℤ) ∣ a * n + b * m := by exact_mod_cast hpp.trans (Nat.gcd_dvd_right _ _)
  have hpC : (p : ℤ) ∣ a * m - b * n := Int.natCast_dvd.mpr (hpm.trans (Nat.gcd_dvd_left _ _))
  have hpD : (p : ℤ) ∣ a * n - b * m := Int.natCast_dvd.mpr (hpm.trans (Nat.gcd_dvd_right _ _))
  have dvd_pair : ∀ x y : ℕ, (p : ℤ) ∣ (x : ℤ) + y → (p : ℤ) ∣ (x : ℤ) - y → p ∣ x ∧ p ∣ y :=
    fun x y hadd hsub ↦ ⟨hp2.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp (by
        rw [show ((2 * x : ℕ) : ℤ) = (x + y) + (x - y) by push_cast; ring]
        exact dvd_add hadd hsub)),
      hp2.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp (by
        rw [show ((2 * y : ℕ) : ℤ) = (x + y) - (x - y) by push_cast; ring]
        exact dvd_sub hadd hsub))⟩
  obtain ⟨hp_am, hp_bn⟩ := dvd_pair (a * m) (b * n)
    (by push_cast; exact hpA) (by push_cast; exact hpC)
  obtain ⟨hp_an, hp_bm⟩ := dvd_pair (a * n) (b * m)
    (by push_cast; exact hpB) (by push_cast; exact hpD)
  have hp_a := Nat.dvd_gcd hp_am hp_an; have hp_b := Nat.dvd_gcd hp_bm hp_bn
  rw [Nat.gcd_mul_left, hm.coprime.gcd_eq_one, mul_one] at hp_a hp_b
  exact hp.not_dvd_one (ha.coprime.gcd_eq_one ▸ Nat.dvd_gcd hp_a hp_b)

private lemma prime_pow_dvd_of_coprime_mul {p k u v : ℕ} (hp : p.Prime) (hcop : Nat.Coprime u v)
    (hdvd : p ^ k ∣ u * v) : p ^ k ∣ u ∨ p ^ k ∣ v := by
  by_cases hpu : p ∣ u
  · have hpv : ¬ p ∣ v := fun hv ↦ hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpu hv)
    exact Or.inl (((hp.coprime_iff_not_dvd.mpr hpv).pow_left k).dvd_of_dvd_mul_right hdvd)
  · exact Or.inr (((hp.coprime_iff_not_dvd.mpr hpu).pow_left k).dvd_of_dvd_mul_left hdvd)

private lemma dvd_semiScaled_of_dvd_pair {d a b m n : ℕ} (ha : d ∣ a - b ∨ d ∣ a + b)
    (hm : d ∣ m - n ∨ d ∣ m + n) (hba : b ≤ a) (hnm : n ≤ m) :
    d ∣ semiScaledPlus a b m n ∨ d ∣ semiScaledMinus a b m n := by
  have h1s : d ∣ a - b → (d : ℤ) ∣ a - b :=
    fun h ↦ Int.ofNat_sub hba ▸ Int.natCast_dvd_natCast.mpr h
  have h2s : d ∣ m - n → (d : ℤ) ∣ m - n :=
    fun h ↦ Int.ofNat_sub hnm ▸ Int.natCast_dvd_natCast.mpr h
  rcases ha with ha_s | ha_a <;> rcases hm with hm_s | hm_a
  · refine Or.inr (Nat.dvd_gcd (Int.natCast_dvd.mp ?_) (Int.natCast_dvd.mp ?_))
    · rw [show (a : ℤ) * m - b * n = (a - b) * m + b * (m - n) by ring]
      exact dvd_add ((h1s ha_s).mul_right _) ((h2s hm_s).mul_left _)
    · rw [show (a : ℤ) * n - b * m = (a - b) * n - b * (m - n) by ring]
      exact dvd_sub ((h1s ha_s).mul_right _) ((h2s hm_s).mul_left _)
  · have h2 : (d : ℤ) ∣ m + n := by exact_mod_cast hm_a
    refine Or.inl (Nat.dvd_gcd (Int.natCast_dvd_natCast.mp ?_) (Int.natCast_dvd_natCast.mp ?_))
    · push_cast; rw [show (a : ℤ) * m + b * n = (a - b) * m + b * (m + n) by ring]
      exact dvd_add ((h1s ha_s).mul_right _) (h2.mul_left _)
    · push_cast; rw [show (a : ℤ) * n + b * m = (a - b) * n + b * (m + n) by ring]
      exact dvd_add ((h1s ha_s).mul_right _) (h2.mul_left _)
  · have h1 : (d : ℤ) ∣ a + b := by exact_mod_cast ha_a
    refine Or.inl (Nat.dvd_gcd (Int.natCast_dvd_natCast.mp ?_) (Int.natCast_dvd_natCast.mp ?_))
    · push_cast; rw [show (a : ℤ) * m + b * n = (a + b) * m - b * (m - n) by ring]
      exact dvd_sub (h1.mul_right _) ((h2s hm_s).mul_left _)
    · push_cast; rw [show (a : ℤ) * n + b * m = (a + b) * n + b * (m - n) by ring]
      exact dvd_add (h1.mul_right _) ((h2s hm_s).mul_left _)
  · have h1 : (d : ℤ) ∣ a + b := by exact_mod_cast ha_a
    have h2 : (d : ℤ) ∣ m + n := by exact_mod_cast hm_a
    refine Or.inr (Nat.dvd_gcd (Int.natCast_dvd.mp ?_) (Int.natCast_dvd.mp ?_))
    · rw [show (a : ℤ) * m - b * n = (a + b) * m - b * (m + n) by ring]
      exact dvd_sub (h1.mul_right _) (h2.mul_left _)
    · rw [show (a : ℤ) * n - b * m = (a + b) * n - b * (m + n) by ring]
      exact dvd_sub (h1.mul_right _) (h2.mul_left _)

/-- Product identity $g_+ g_- = \gcd(U(a, b), U(m, n))$ for any two Euclid pairs $(a, b)$ and
$(m, n)$. -/
theorem semiScaledPlus_mul_semiScaledMinus_eq_gcd_euclidU {a b m n : ℕ} (ha : IsEuclidPair a b)
    (hm : IsEuclidPair m n) :
    semiScaledPlus a b m n * semiScaledMinus a b m n = Nat.gcd (euclidU a b) (euclidU m n) := by
  set g := Nat.gcd (euclidU a b) (euclidU m n)
  have hprod_dvd : semiScaledPlus a b m n * semiScaledMinus a b m n ∣ g :=
    (coprime_semiScaledPlus_semiScaledMinus ha hm).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_gcd (semiScaledPlus_dvd_euclidU_left ha hm) (semiScaledPlus_dvd_euclidU_right ha hm))
      (Nat.dvd_gcd (semiScaledMinus_dvd_euclidU_left ha hm)
        (semiScaledMinus_dvd_euclidU_right ha hm))
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (euclidU_pos ha.lt)
  have hprod_pos : 0 < semiScaledPlus a b m n * semiScaledMinus a b m n :=
    mul_pos (semiScaledPlus_pos ha hm) (semiScaledMinus_pos ha hm)
  have hu_fact : ∀ x y : ℕ, y ≤ x → euclidU x y = (x - y) * (x + y) := fun x y hle ↦ by
    zify; rw [euclidU_coe_of_le hle, Int.ofNat_sub hle]; ring
  have hg_dvd_prod : g ∣ semiScaledPlus a b m n * semiScaledMinus a b m n := by
    rw [← Nat.factorization_le_iff_dvd hg_pos.ne' hprod_pos.ne']
    intro p
    by_cases hp : p.Prime
    · set k := g.factorization p
      have hpk_g : p ^ k ∣ g := Nat.ordProj_dvd g p
      have h1 := prime_pow_dvd_of_coprime_mul hp (coprime_sub_add_of_isEuclidPair ha)
        (hu_fact a b ha.lt.le ▸ hpk_g.trans (Nat.gcd_dvd_left _ _))
      have h2 := prime_pow_dvd_of_coprime_mul hp (coprime_sub_add_of_isEuclidPair hm)
        (hu_fact m n hm.lt.le ▸ hpk_g.trans (Nat.gcd_dvd_right _ _))
      exact (hp.pow_dvd_iff_le_factorization hprod_pos.ne').mp (by
        rcases dvd_semiScaled_of_dvd_pair h1 h2 ha.lt.le hm.lt.le with h | h
        · exact h.trans (dvd_mul_right _ _)
        · exact h.trans (dvd_mul_left _ _))
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact Nat.dvd_antisymm hprod_dvd hg_dvd_prod

/-- Product identity $g_+ g_- = \gcd(a^2 - b^2, m^2 - n^2)$ for any two Euclid pairs $(a, b)$
and $(m, n)$. -/
theorem semiScaledPlus_mul_semiScaledMinus {a b m n : ℕ} (ha : IsEuclidPair a b)
    (hm : IsEuclidPair m n) :
    semiScaledPlus a b m n * semiScaledMinus a b m n = Nat.gcd (a ^ 2 - b ^ 2) (m ^ 2 - n ^ 2) := by
  simpa only [← euclidU_def] using semiScaledPlus_mul_semiScaledMinus_eq_gcd_euclidU ha hm

/-- Square divisibility $g_+(a, b, m, n)^2 \mid f_1(a, b, m, n)$ for any two Euclid pairs $(a, b)$
and $(m, n)$. -/
theorem semiScaledPlus_sq_dvd_spaceDiagNormF1 {a b m n : ℕ} (ha : IsEuclidPair a b)
    (hm : IsEuclidPair m n) : semiScaledPlus a b m n ^ 2 ∣ spaceDiagNormF1 a b m n := by
  rw [spaceDiagNormF1_def]
  exact dvd_add (pow_dvd_pow_of_dvd ((semiScaledPlus_dvd_euclidU_right ha hm).mul_left _) 2)
    (pow_dvd_pow_of_dvd ((semiScaledPlus_dvd_euclidU_left ha hm).mul_right _) 2)

/-- Square divisibility $g_-(a, b, m, n)^2 \mid f_1(a, b, m, n)$ for any two Euclid pairs $(a, b)$
and $(m, n)$. -/
theorem semiScaledMinus_sq_dvd_spaceDiagNormF1 {a b m n : ℕ} (ha : IsEuclidPair a b)
    (hm : IsEuclidPair m n) : semiScaledMinus a b m n ^ 2 ∣ spaceDiagNormF1 a b m n := by
  rw [spaceDiagNormF1_def]
  exact dvd_add (pow_dvd_pow_of_dvd ((semiScaledMinus_dvd_euclidU_right ha hm).mul_left _) 2)
    (pow_dvd_pow_of_dvd ((semiScaledMinus_dvd_euclidU_left ha hm).mul_right _) 2)

namespace IsMasterHit
theorem semiScaledPlus_pos {a b m n : ℕ} (h : IsMasterHit a b m n) : 0 < semiScaledPlus a b m n :=
  EulerBrick.semiScaledPlus_pos h.euclid_left h.euclid_right
theorem semiScaledMinus_pos {a b m n : ℕ} (h : IsMasterHit a b m n) :
    0 < semiScaledMinus a b m n := EulerBrick.semiScaledMinus_pos h.euclid_left h.euclid_right
theorem coprime_semiScaledPlus_semiScaledMinus {a b m n : ℕ} (h : IsMasterHit a b m n) :
    Nat.Coprime (semiScaledPlus a b m n) (semiScaledMinus a b m n) :=
  EulerBrick.coprime_semiScaledPlus_semiScaledMinus h.euclid_left h.euclid_right
theorem semiScaledPlus_mul_semiScaledMinus_eq_gcd_euclidU {a b m n : ℕ} (h : IsMasterHit a b m n) :
    semiScaledPlus a b m n * semiScaledMinus a b m n = Nat.gcd (euclidU a b) (euclidU m n) :=
  EulerBrick.semiScaledPlus_mul_semiScaledMinus_eq_gcd_euclidU h.euclid_left h.euclid_right
theorem semiScaledPlus_mul_semiScaledMinus {a b m n : ℕ} (h : IsMasterHit a b m n) :
    semiScaledPlus a b m n * semiScaledMinus a b m n = Nat.gcd (a ^ 2 - b ^ 2) (m ^ 2 - n ^ 2) :=
  EulerBrick.semiScaledPlus_mul_semiScaledMinus h.euclid_left h.euclid_right
theorem semiScaledPlus_sq_dvd_spaceDiagNormF1 {a b m n : ℕ} (h : IsMasterHit a b m n) :
    semiScaledPlus a b m n ^ 2 ∣ spaceDiagNormF1 a b m n :=
  EulerBrick.semiScaledPlus_sq_dvd_spaceDiagNormF1 h.euclid_left h.euclid_right
theorem semiScaledMinus_sq_dvd_spaceDiagNormF1 {a b m n : ℕ} (h : IsMasterHit a b m n) :
    semiScaledMinus a b m n ^ 2 ∣ spaceDiagNormF1 a b m n :=
  EulerBrick.semiScaledMinus_sq_dvd_spaceDiagNormF1 h.euclid_left h.euclid_right
end IsMasterHit

/-! ### 2. Four-Strata Partition, Strict Semi-Scaling, and Conjecture 6.2 -/

/-- A tuple $(a, b, m, n)$ is **strictly semi-scaled** if $\min(g_+, g_-) = 1$ and
$\max(g_+, g_-) > 1$. -/
def IsStrictlySemiScaled (a b m n : ℕ) : Prop :=
  min (semiScaledPlus a b m n) (semiScaledMinus a b m n) = 1 ∧
    1 < max (semiScaledPlus a b m n) (semiScaledMinus a b m n)

theorem isStrictlySemiScaled_def (a b m n : ℕ) :
    IsStrictlySemiScaled a b m n =
      (min (semiScaledPlus a b m n) (semiScaledMinus a b m n) = 1 ∧
        1 < max (semiScaledPlus a b m n) (semiScaledMinus a b m n)) := rfl

@[simp, grind =]
theorem isStrictlySemiScaled_iff {a b m n : ℕ} :
    IsStrictlySemiScaled a b m n ↔
      min (semiScaledPlus a b m n) (semiScaledMinus a b m n) = 1 ∧
        1 < max (semiScaledPlus a b m n) (semiScaledMinus a b m n) := Iff.rfl

/-- Characterization of `IsStrictlySemiScaled` as $\{(r, 1) : r > 1\} \cup \{(1, r) : r > 1\}$. -/
theorem isStrictlySemiScaled_iff_strata {a b m n : ℕ} :
    IsStrictlySemiScaled a b m n ↔
      (1 < semiScaledPlus a b m n ∧ semiScaledMinus a b m n = 1) ∨
        (semiScaledPlus a b m n = 1 ∧ 1 < semiScaledMinus a b m n) := by
  rw [isStrictlySemiScaled_def]; omega

/-- Slot-swap symmetry $\sigma(a, b, m, n) = (m, n, a, b)$ preserves `IsStrictlySemiScaled`. -/
theorem isStrictlySemiScaled_swap (a b m n : ℕ) :
    IsStrictlySemiScaled m n a b ↔ IsStrictlySemiScaled a b m n := by
  rw [isStrictlySemiScaled_def, isStrictlySemiScaled_def, semiScaledPlus_swap, semiScaledMinus_swap]

theorem IsStrictlySemiScaled.swap {a b m n : ℕ} (h : IsStrictlySemiScaled a b m n) :
    IsStrictlySemiScaled m n a b := (isStrictlySemiScaled_swap a b m n).mpr h

/-- **Four-strata partition**: for any two Euclid pairs $(a, b)$ and $(m, n)$, $(g_+, g_-)$ lies
in $(1, 1)$, $(r, 1)$ ($r > 1$), $(1, r)$ ($r > 1$), or "both $> 1$". -/
theorem semiScaled_four_strata_partition {a b m n : ℕ} (ha : IsEuclidPair a b)
    (hm : IsEuclidPair m n) :
    (semiScaledPlus a b m n = 1 ∧ semiScaledMinus a b m n = 1) ∨
      (1 < semiScaledPlus a b m n ∧ semiScaledMinus a b m n = 1) ∨
      (semiScaledPlus a b m n = 1 ∧ 1 < semiScaledMinus a b m n) ∨
      (1 < semiScaledPlus a b m n ∧ 1 < semiScaledMinus a b m n) := by
  have hp := semiScaledPlus_pos ha hm; have hm' := semiScaledMinus_pos ha hm; omega

theorem IsMasterHit.semiScaled_four_strata_partition {a b m n : ℕ} (h : IsMasterHit a b m n) :
    (semiScaledPlus a b m n = 1 ∧ semiScaledMinus a b m n = 1) ∨
      (1 < semiScaledPlus a b m n ∧ semiScaledMinus a b m n = 1) ∨
      (semiScaledPlus a b m n = 1 ∧ 1 < semiScaledMinus a b m n) ∨
      (1 < semiScaledPlus a b m n ∧ 1 < semiScaledMinus a b m n) :=
  EulerBrick.semiScaled_four_strata_partition h.euclid_left h.euclid_right

/-- Pairwise disjointness of the four semi-scaled strata. -/
theorem semiScaled_four_strata_disjoint (a b m n : ℕ) :
    ¬ ((semiScaledPlus a b m n = 1 ∧ semiScaledMinus a b m n = 1) ∧
        (1 < semiScaledPlus a b m n ∧ semiScaledMinus a b m n = 1)) ∧
    ¬ ((semiScaledPlus a b m n = 1 ∧ semiScaledMinus a b m n = 1) ∧
        (semiScaledPlus a b m n = 1 ∧ 1 < semiScaledMinus a b m n)) ∧
    ¬ ((semiScaledPlus a b m n = 1 ∧ semiScaledMinus a b m n = 1) ∧
        (1 < semiScaledPlus a b m n ∧ 1 < semiScaledMinus a b m n)) ∧
    ¬ ((1 < semiScaledPlus a b m n ∧ semiScaledMinus a b m n = 1) ∧
        (semiScaledPlus a b m n = 1 ∧ 1 < semiScaledMinus a b m n)) ∧
    ¬ ((1 < semiScaledPlus a b m n ∧ semiScaledMinus a b m n = 1) ∧
        (1 < semiScaledPlus a b m n ∧ 1 < semiScaledMinus a b m n)) ∧
    ¬ ((semiScaledPlus a b m n = 1 ∧ 1 < semiScaledMinus a b m n) ∧
        (1 < semiScaledPlus a b m n ∧ 1 < semiScaledMinus a b m n)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The $(1, 1)$-stratum is excluded from `IsStrictlySemiScaled`. -/
theorem not_isStrictlySemiScaled_of_eq_one {a b m n : ℕ} (hp : semiScaledPlus a b m n = 1)
    (hm : semiScaledMinus a b m n = 1) : ¬ IsStrictlySemiScaled a b m n := by
  rw [isStrictlySemiScaled_iff_strata]; omega

/-- The "both $> 1$"-stratum is excluded from `IsStrictlySemiScaled`. -/
theorem not_isStrictlySemiScaled_of_both_gt_one {a b m n : ℕ}
    (hp : 1 < semiScaledPlus a b m n) (hm : 1 < semiScaledMinus a b m n) :
    ¬ IsStrictlySemiScaled a b m n := by
  rw [isStrictlySemiScaled_iff_strata]; omega

/-- A tuple $(a, b, m, n)$ has **a single exponent-one blocker** if `blockerSet a b m n` has
cardinality $1$ and its unique blocker $\ell$ satisfies $v_\ell(f_1(a, b, m, n)) = 1$. -/
def HasSingleExpOneBlocker (a b m n : ℕ) : Prop :=
  (blockerSet a b m n).card = 1 ∧
    ∀ ℓ ∈ blockerSet a b m n, padicValNat ℓ (spaceDiagNormF1 a b m n) = 1

theorem hasSingleExpOneBlocker_def (a b m n : ℕ) :
    HasSingleExpOneBlocker a b m n =
      ((blockerSet a b m n).card = 1 ∧
        ∀ ℓ ∈ blockerSet a b m n, padicValNat ℓ (spaceDiagNormF1 a b m n) = 1) := rfl

@[simp, grind =]
theorem hasSingleExpOneBlocker_iff {a b m n : ℕ} :
    HasSingleExpOneBlocker a b m n ↔
      (blockerSet a b m n).card = 1 ∧
        ∀ ℓ ∈ blockerSet a b m n, padicValNat ℓ (spaceDiagNormF1 a b m n) = 1 := Iff.rfl

/-- Characterization of `HasSingleExpOneBlocker` via a unique singleton blocker set `{\ell}`. -/
theorem hasSingleExpOneBlocker_iff_exists_singleton {a b m n : ℕ} :
    HasSingleExpOneBlocker a b m n ↔
      ∃ ℓ : ℕ, blockerSet a b m n = {ℓ} ∧ padicValNat ℓ (spaceDiagNormF1 a b m n) = 1 := by
  rw [hasSingleExpOneBlocker_iff, Finset.card_eq_one]
  refine ⟨fun ⟨⟨ℓ, hset⟩, hval⟩ ↦ ⟨ℓ, hset, hval ℓ (hset ▸ Finset.mem_singleton_self ℓ)⟩,
    fun ⟨ℓ, hset, hval⟩ ↦ ⟨⟨ℓ, hset⟩, fun q hq ↦ (Finset.mem_singleton.mp (hset ▸ hq)) ▸ hval⟩⟩

/-- Slot-swap symmetry preserves `HasSingleExpOneBlocker` under $b \le a$ and $n \le m$. -/
theorem HasSingleExpOneBlocker.swap {a b m n : ℕ} (hab : b ≤ a) (hmn : n ≤ m)
    (h : HasSingleExpOneBlocker a b m n) : HasSingleExpOneBlocker m n a b := by
  rw [hasSingleExpOneBlocker_iff, blockerSet_swap, spaceDiagNormF1_swap hab hmn]; exact h

/-- **Single-blocker strict semi-scaling conjecture**: every Master-Hit $(a, b, m, n)$ with
exactly one exponent-one blocker is strictly semi-scaled. -/
def SingleBlockerSemiScaledConjecture : Prop :=
  ∀ a b m n : ℕ, IsMasterHit a b m n → HasSingleExpOneBlocker a b m n →
    IsStrictlySemiScaled a b m n

theorem singleBlockerSemiScaledConjecture_def :
    SingleBlockerSemiScaledConjecture =
      (∀ a b m n : ℕ, IsMasterHit a b m n → HasSingleExpOneBlocker a b m n →
        IsStrictlySemiScaled a b m n) := rfl

/-! ### 3. Classical Families: Saunderson Master-Hit Lift and Lenhart Family -/

/-- First raw Saunderson Master-Hit generator coordinate $|r^3 - 3 r s^2|$. -/
def saundersonHitP1 (r s : ℕ) : ℕ := Int.natAbs ((r : ℤ) ^ 3 - 3 * (r : ℤ) * (s : ℤ) ^ 2)

/-- Second raw Saunderson Master-Hit generator coordinate $|3 r^2 s - s^3|$. -/
def saundersonHitP2 (r s : ℕ) : ℕ := Int.natAbs (3 * (r : ℤ) ^ 2 * (s : ℤ) - (s : ℤ) ^ 3)

/-- First parameter $a$ of the Saunderson Master-Hit lift of $(r, s)$. -/
def saundersonHitA (r s : ℕ) : ℕ := max (saundersonHitP1 r s) (saundersonHitP2 r s)

/-- Second parameter $b$ of the Saunderson Master-Hit lift of $(r, s)$. -/
def saundersonHitB (r s : ℕ) : ℕ := min (saundersonHitP1 r s) (saundersonHitP2 r s)

/-- Third parameter $m$ of the Saunderson Master-Hit lift of $(r, s)$. -/
def saundersonHitM (r s : ℕ) : ℕ := max (euclidW r s) (2 * euclidV r s)

/-- Fourth parameter $n$ of the Saunderson Master-Hit lift of $(r, s)$. -/
def saundersonHitN (r s : ℕ) : ℕ := min (euclidW r s) (2 * euclidV r s)

theorem saundersonHitP1_def (r s : ℕ) :
    saundersonHitP1 r s = Int.natAbs ((r : ℤ) ^ 3 - 3 * (r : ℤ) * (s : ℤ) ^ 2) := rfl
theorem saundersonHitP2_def (r s : ℕ) :
    saundersonHitP2 r s = Int.natAbs (3 * (r : ℤ) ^ 2 * (s : ℤ) - (s : ℤ) ^ 3) := rfl
theorem saundersonHitA_def (r s : ℕ) :
    saundersonHitA r s = max (saundersonHitP1 r s) (saundersonHitP2 r s) := rfl
theorem saundersonHitB_def (r s : ℕ) :
    saundersonHitB r s = min (saundersonHitP1 r s) (saundersonHitP2 r s) := rfl
theorem saundersonHitM_def (r s : ℕ) :
    saundersonHitM r s = max (euclidW r s) (2 * euclidV r s) := rfl
theorem saundersonHitN_def (r s : ℕ) :
    saundersonHitN r s = min (euclidW r s) (2 * euclidV r s) := rfl

/-- When $u^2 + v^2 = w^2$, `saundersonX u v w = u * (3 * v^2 - u^2)`. -/
theorem saundersonX_eq_of_pythagorean {u v w : ℤ} (h : u ^ 2 + v ^ 2 = w ^ 2) :
    saundersonX u v w = u * (3 * v ^ 2 - u ^ 2) := by
  rw [saundersonX_def]; linear_combination u * h

/-- When $u^2 + v^2 = w^2$, `saundersonY u v w = v * (3 * u^2 - v^2)`. -/
theorem saundersonY_eq_of_pythagorean {u v w : ℤ} (h : u ^ 2 + v ^ 2 = w ^ 2) :
    saundersonY u v w = v * (3 * u ^ 2 - v ^ 2) := by
  rw [saundersonY_def]; linear_combination v * h

private lemma saundersonHitP1_pos {r s : ℕ} (hr : IsEuclidPair r s) :
    0 < saundersonHitP1 r s := by
  rw [saundersonHitP1_def, Int.natAbs_pos]
  intro h0
  have hsqZ : (r : ℤ) ^ 2 = 3 * (s : ℤ) ^ 2 :=
    ((mul_eq_zero.mp (by linear_combination h0 : (r : ℤ) * ((r : ℤ) ^ 2 - 3 * s ^ 2) = 0)).elim
      (fun h ↦ absurd h (by exact_mod_cast hr.pos_left.ne')) (fun h ↦ by linarith))
  have hsq : r ^ 2 = 3 * s ^ 2 := by exact_mod_cast hsqZ
  have hs1 : s ^ 2 = 1 := Nat.eq_one_of_dvd_one
    ((hr.coprime.pow 2 2).gcd_eq_one ▸ Nat.dvd_gcd ⟨3, by linarith⟩ dvd_rfl)
  have h2r : 2 ≤ r := lt_of_le_of_lt hr.pos_right hr.lt
  have : 4 ≤ r ^ 2 := by nlinarith
  omega

private lemma saundersonHitP2_pos {r s : ℕ} (hr : IsEuclidPair r s) :
    0 < saundersonHitP2 r s := by
  rw [saundersonHitP2_def, Int.natAbs_pos]
  have hs0 : (0 : ℤ) < s := by exact_mod_cast hr.pos_right
  have hsr : (s : ℤ) < r := by exact_mod_cast hr.lt
  have h3 : (0 : ℤ) < 3 * (r : ℤ) ^ 2 - (s : ℤ) ^ 2 := by nlinarith
  nlinarith

private lemma natAbs_emod_two_coe (z : ℤ) : (z.natAbs : ℤ) % 2 = z % 2 := by
  rcases Int.natAbs_eq z with h | h <;> omega

private lemma saundersonHitP1_P2_parity_ne {r s : ℕ} (hr : IsEuclidPair r s) :
    saundersonHitP1 r s % 2 ≠ saundersonHitP2 r s % 2 := by
  have h1 := saundersonHitP1_def r s ▸ natAbs_emod_two_coe ((r : ℤ) ^ 3 - 3 * r * s ^ 2)
  have h2 := saundersonHitP2_def r s ▸ natAbs_emod_two_coe (3 * (r : ℤ) ^ 2 * s - s ^ 3)
  have hpar := hr.parity_ne
  have hsum : ((r : ℤ) ^ 3 - 3 * r * s ^ 2 + (3 * r ^ 2 * s - s ^ 3)) % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one r with hr2 | hr2 <;>
      rcases Nat.mod_two_eq_zero_or_one s with hs2 | hs2
    · exact absurd (hr2.trans hs2.symm) hpar
    · obtain ⟨k, rfl⟩ : 2 ∣ r := Nat.dvd_of_mod_eq_zero hr2
      obtain ⟨l, hl⟩ : ∃ l, s = 2 * l + 1 := ⟨s / 2, by omega⟩
      subst hl; push_cast; ring_nf; omega
    · obtain ⟨k, hk⟩ : ∃ k, r = 2 * k + 1 := ⟨r / 2, by omega⟩
      obtain ⟨l, rfl⟩ : 2 ∣ s := Nat.dvd_of_mod_eq_zero hs2
      subst hk; push_cast; ring_nf; omega
    · exact absurd (hr2.trans hs2.symm) hpar
  omega

private lemma coprime_saundersonHitP1_P2 {r s : ℕ} (hr : IsEuclidPair r s) :
    Nat.Coprime (saundersonHitP1 r s) (saundersonHitP2 r s) := by
  by_contra hnc
  set g := Nat.gcd (saundersonHitP1 r s) (saundersonHitP2 r s); set q := g.minFac
  have hq : q.Prime := Nat.minFac_prime (by rwa [Nat.coprime_iff_gcd_eq_one] at hnc)
  have hq1 : q ∣ saundersonHitP1 r s := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_left _ _)
  have hq2 : q ∣ saundersonHitP2 r s := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_right _ _)
  have hq_ne2 : q ≠ 2 := fun h2 ↦ by
    have h2_1 : 2 ∣ saundersonHitP1 r s := h2 ▸ hq1
    have h2_2 : 2 ∣ saundersonHitP2 r s := h2 ▸ hq2
    have hpar := saundersonHitP1_P2_parity_ne hr; omega
  have hq1Z : (q : ℤ) ∣ r * ((r : ℤ) ^ 2 - 3 * s ^ 2) := by
    rw [show (r : ℤ) * (r ^ 2 - 3 * s ^ 2) = r ^ 3 - 3 * r * s ^ 2 by ring]
    exact Int.natCast_dvd.mpr (saundersonHitP1_def r s ▸ hq1)
  have hq2Z : (q : ℤ) ∣ s * (3 * (r : ℤ) ^ 2 - s ^ 2) := by
    rw [show (s : ℤ) * (3 * r ^ 2 - s ^ 2) = 3 * r ^ 2 * s - s ^ 3 by ring]
    exact Int.natCast_dvd.mpr (saundersonHitP2_def r s ▸ hq2)
  have hqi : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hqr : ¬ (q : ℤ) ∣ r := fun hqr' ↦ by
    have hqs_not : ¬ q ∣ s := fun hqs ↦
      hq.not_dvd_one (hr.coprime.gcd_eq_one ▸ Nat.dvd_gcd (Int.natCast_dvd_natCast.mp hqr') hqs)
    rcases hqi.dvd_or_dvd hq2Z with hqs' | hq3
    · exact hqs_not (Int.natCast_dvd_natCast.mp hqs')
    · exact hqs_not (hq.dvd_of_dvd_pow (n := 2) (Int.natCast_dvd_natCast.mp (by
        push_cast; rw [show (s : ℤ) ^ 2 = 3 * r ^ 2 - (3 * r ^ 2 - s ^ 2) by ring]
        exact dvd_sub ((dvd_pow hqr' two_ne_zero).mul_left 3) hq3)))
  have hqs : ¬ (q : ℤ) ∣ s := fun hqs' ↦
    (hqi.dvd_or_dvd hq1Z).elim hqr fun hq3 ↦ hqr (by
      exact_mod_cast hq.dvd_of_dvd_pow (n := 2) (Int.natCast_dvd_natCast.mp (by
        push_cast; rw [show (r : ℤ) ^ 2 = (r ^ 2 - 3 * s ^ 2) + 3 * s ^ 2 by ring]
        exact dvd_add hq3 ((dvd_pow hqs' two_ne_zero).mul_left 3))))
  have hq8 : q ∣ 2 ^ 3 * s ^ 2 := by
    rw [show (2 ^ 3 * s ^ 2 : ℕ) = 8 * s ^ 2 by ring]
    exact Int.natCast_dvd_natCast.mp (by
      rw [show ((8 * s ^ 2 : ℕ) : ℤ) = (3 * r ^ 2 - s ^ 2) - 3 * (r ^ 2 - 3 * s ^ 2) by
        push_cast; ring]
      exact dvd_sub ((hqi.dvd_or_dvd hq2Z).resolve_left hqs)
        (((hqi.dvd_or_dvd hq1Z).resolve_left hqr).mul_left 3))
  exact hqs (by
    exact_mod_cast (hq.dvd_of_dvd_pow
      (((odd_coprime_two hq hq_ne2).pow_right 3).dvd_of_dvd_mul_left hq8)))

/-- The Saunderson generator parameters $(A, B)$ form a Euclid pair for every Euclid pair
$(r, s)$. -/
theorem isEuclidPair_saundersonHitAB {r s : ℕ} (hr : IsEuclidPair r s) :
    IsEuclidPair (saundersonHitA r s) (saundersonHitB r s) := by
  rw [isEuclidPair_iff, saundersonHitA_def, saundersonHitB_def]
  have hp1 := saundersonHitP1_pos hr; have hp2 := saundersonHitP2_pos hr
  have hpar := saundersonHitP1_P2_parity_ne hr; have hcop := coprime_saundersonHitP1_P2 hr
  refine ⟨lt_min hp1 hp2, ?_, ?_, ?_⟩
  · rcases lt_trichotomy (saundersonHitP1 r s) (saundersonHitP2 r s) with h | h | h
    · simp [h.le, h]
    · exact absurd (congrArg (· % 2) h) hpar
    · simp [h.le, h]
  · rcases le_total (saundersonHitP1 r s) (saundersonHitP2 r s) with h | h
    · simpa [h] using hcop.symm
    · simpa [h] using hcop
  · omega

/-- The Saunderson generator parameters $(M, N)$ form a Euclid pair for every Euclid pair
$(r, s)$. -/
theorem isEuclidPair_saundersonHitMN {r s : ℕ} (hr : IsEuclidPair r s) :
    IsEuclidPair (saundersonHitM r s) (saundersonHitN r s) := by
  rw [isEuclidPair_iff, saundersonHitM_def, saundersonHitN_def]
  have hw_pos : 0 < euclidW r s := euclidW_pos (Or.inl hr.pos_left)
  have hv_pos : 0 < 2 * euclidV r s := mul_pos two_pos (euclidV_pos hr.pos_left hr.pos_right)
  have hw_mod : euclidW r s % 2 = 1 := Nat.odd_iff.mp (odd_euclidW hr)
  have hcop_vw : Nat.Coprime (euclidV r s) (euclidW r s) := by
    rw [Nat.coprime_iff_gcd_eq_one]; exact_mod_cast hr.isPosPrimitive.coprime_yz
  have hcop_w2v : Nat.Coprime (euclidW r s) (2 * euclidV r s) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm.mul_right hcop_vw.symm
  refine ⟨lt_min hw_pos hv_pos, ?_, ?_, ?_⟩
  · rcases lt_trichotomy (euclidW r s) (2 * euclidV r s) with h | h | h
    · simp [h.le, h]
    · omega
    · simp [h.le, h]
  · rcases le_total (euclidW r s) (2 * euclidV r s) with h | h
    · simpa [h] using hcop_w2v.symm
    · simpa [h] using hcop_w2v
  · omega

private lemma max_sq_sub_min_sq_coe (x y : ℕ) :
    ((max x y : ℕ) : ℤ) ^ 2 - ((min x y : ℕ) : ℤ) ^ 2 = |(x : ℤ) ^ 2 - (y : ℤ) ^ 2| := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_left h,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast Nat.pow_le_pow_left h 2))]; ring
  · rw [max_eq_left h, min_eq_right h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast Nat.pow_le_pow_left h 2))]

private lemma max_mul_min_nat (x y : ℕ) : max x y * min x y = x * y := by
  rcases le_total x y with h | h <;> simp [h, mul_comm]

private lemma euclidU_saundersonHitAB_coe {r s : ℕ} (hr : IsEuclidPair r s) :
    (euclidU (saundersonHitA r s) (saundersonHitB r s) : ℤ) =
      |saundersonX (euclidU r s : ℤ) (euclidV r s) (euclidW r s)| := by
  rw [euclidU_coe (isEuclidPair_saundersonHitAB hr).lt, saundersonHitA_def, saundersonHitB_def,
    max_sq_sub_min_sq_coe, saundersonHitP1_def, saundersonHitP2_def, Int.natAbs_sq, Int.natAbs_sq,
    saundersonX_def, euclidU_coe hr.lt, euclidV_coe, euclidW_coe, ← abs_neg]
  congr 1; ring

private lemma euclidV_saundersonHitAB_coe {r s : ℕ} (hr : IsEuclidPair r s) :
    (euclidV (saundersonHitA r s) (saundersonHitB r s) : ℤ) =
      |saundersonY (euclidU r s : ℤ) (euclidV r s) (euclidW r s)| := by
  rw [euclidV_def, saundersonHitA_def, saundersonHitB_def, mul_assoc, max_mul_min_nat,
    saundersonHitP1_def, saundersonHitP2_def, saundersonY_def, euclidU_coe hr.lt, euclidV_coe,
    euclidW_coe]
  push_cast
  conv_lhs => rw [show (2 : ℤ) = |(2 : ℤ)| by decide, ← abs_mul, ← abs_mul]
  congr 1; ring

private lemma euclidU_saundersonHitMN_coe {r s : ℕ} (hr : IsEuclidPair r s) :
    (euclidU (saundersonHitM r s) (saundersonHitN r s) : ℤ) =
      |4 * (euclidV r s : ℤ) ^ 2 - (euclidW r s : ℤ) ^ 2| := by
  rw [euclidU_coe (isEuclidPair_saundersonHitMN hr).lt, saundersonHitM_def, saundersonHitN_def,
    max_sq_sub_min_sq_coe, ← abs_neg]
  congr 1; push_cast; ring

private lemma euclidV_saundersonHitMN_coe (r s : ℕ) :
    (euclidV (saundersonHitM r s) (saundersonHitN r s) : ℤ) =
      4 * (euclidV r s : ℤ) * (euclidW r s : ℤ) := by
  rw [euclidV_def, saundersonHitM_def, saundersonHitN_def, mul_assoc, max_mul_min_nat]
  push_cast; ring

/-- First edge identity for the Saunderson Master-Hit lift. -/
theorem masterEdgeX_saundersonHit {r s : ℕ} (hr : IsEuclidPair r s) :
    (masterEdgeX (saundersonHitA r s) (saundersonHitB r s)
        (saundersonHitM r s) (saundersonHitN r s) : ℤ) =
      (euclidU (saundersonHitM r s) (saundersonHitN r s) : ℤ) *
        |saundersonX (euclidU r s : ℤ) (euclidV r s) (euclidW r s)| := by
  rw [masterEdgeX_def]; push_cast; rw [euclidU_saundersonHitAB_coe hr, mul_comm]

/-- Second edge identity for the Saunderson Master-Hit lift. -/
theorem masterEdgeY_saundersonHit {r s : ℕ} (hr : IsEuclidPair r s) :
    (masterEdgeY (saundersonHitA r s) (saundersonHitB r s)
        (saundersonHitM r s) (saundersonHitN r s) : ℤ) =
      (euclidU (saundersonHitM r s) (saundersonHitN r s) : ℤ) *
        |saundersonY (euclidU r s : ℤ) (euclidV r s) (euclidW r s)| := by
  rw [masterEdgeY_def]; push_cast; rw [euclidV_saundersonHitAB_coe hr, mul_comm]

/-- Third edge identity for the Saunderson Master-Hit lift. -/
theorem masterEdgeZ_saundersonHit {r s : ℕ} (hr : IsEuclidPair r s) :
    (masterEdgeZ (saundersonHitA r s) (saundersonHitB r s)
        (saundersonHitM r s) (saundersonHitN r s) : ℤ) =
      (euclidU (saundersonHitM r s) (saundersonHitN r s) : ℤ) *
        |saundersonZ (euclidU r s : ℤ) (euclidV r s) (euclidW r s)| := by
  rw [masterEdgeZ_def]; push_cast
  rw [euclidU_saundersonHitAB_coe hr, euclidV_saundersonHitMN_coe, saundersonX_def, saundersonZ_def]
  have hu0 : (0 : ℤ) ≤ euclidU r s := Int.natCast_nonneg _
  have hv0 : (0 : ℤ) ≤ euclidV r s := Int.natCast_nonneg _
  have hw0 : (0 : ℤ) ≤ euclidW r s := Int.natCast_nonneg _
  rw [abs_mul, abs_of_nonneg hu0, abs_of_nonneg (by positivity :
    (0 : ℤ) ≤ 4 * euclidU r s * euclidV r s * euclidW r s), ← euclidU_saundersonHitMN_coe hr]; ring

/-- **Saunderson Master-Hit lift**: every Euclid pair $(r, s)$ lifts to a `Master-Hit`. -/
theorem isMasterHit_saundersonHit {r s : ℕ} (hr : IsEuclidPair r s) :
    IsMasterHit (saundersonHitA r s) (saundersonHitB r s)
      (saundersonHitM r s) (saundersonHitN r s) := by
  refine ⟨isEuclidPair_saundersonHitAB hr, isEuclidPair_saundersonHitMN hr, ?_⟩
  set U2 := euclidU (saundersonHitM r s) (saundersonHitN r s)
  set q : ℕ := U2 * euclidV r s * (4 * euclidU r s ^ 2 + euclidW r s ^ 2)
  refine ⟨q, ?_⟩
  rw [← Int.natCast_inj]
  have hM : (masterCondM (saundersonHitA r s) (saundersonHitB r s)
      (saundersonHitM r s) (saundersonHitN r s) : ℤ) =
      (masterEdgeY (saundersonHitA r s) (saundersonHitB r s)
        (saundersonHitM r s) (saundersonHitN r s) : ℤ) ^ 2 +
      (masterEdgeZ (saundersonHitA r s) (saundersonHitB r s)
        (saundersonHitM r s) (saundersonHitN r s) : ℤ) ^ 2 := by
    rw [masterCondM_def, masterEdgeY_def, masterEdgeZ_def]; push_cast; rfl
  rw [hM, masterEdgeY_saundersonHit hr, masterEdgeZ_saundersonHit hr]
  have hsq := saundersonY_sq_add_saundersonZ_sq (euclidU r s : ℤ) (euclidV r s) (euclidW r s)
  calc
    ((U2 : ℤ) * |saundersonY (euclidU r s : ℤ) (euclidV r s) (euclidW r s)|) ^ 2 +
        ((U2 : ℤ) * |saundersonZ (euclidU r s : ℤ) (euclidV r s) (euclidW r s)|) ^ 2
        = (U2 : ℤ) ^ 2 * (saundersonY (euclidU r s : ℤ) (euclidV r s) (euclidW r s) ^ 2 +
            saundersonZ (euclidU r s : ℤ) (euclidV r s) (euclidW r s) ^ 2) := by
          rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring
    _ = ((q * q : ℕ) : ℤ) := by rw [hsq]; simp only [q]; push_cast; ring

private lemma semiScaledPlus_swap_left (a b m n : ℕ) :
    semiScaledPlus b a m n = semiScaledPlus a b m n := by
  rw [semiScaledPlus_def, semiScaledPlus_def, Nat.gcd_comm,
    show b * m + a * n = a * n + b * m by ring, show b * n + a * m = a * m + b * n by ring]

private lemma semiScaledMinus_swap_left (a b m n : ℕ) :
    semiScaledMinus b a m n = semiScaledMinus a b m n := by
  rw [semiScaledMinus_def, semiScaledMinus_def, Nat.gcd_comm,
    show (b : ℤ) * m - a * n = -(a * n - b * m) by ring,
    show (b : ℤ) * n - a * m = -(a * m - b * n) by ring, Int.natAbs_neg, Int.natAbs_neg]

private lemma semiScaled_saundersonHit_eq (r s : ℕ) :
    semiScaledPlus (saundersonHitA r s) (saundersonHitB r s)
        (saundersonHitM r s) (saundersonHitN r s) =
      semiScaledPlus (saundersonHitP1 r s) (saundersonHitP2 r s) (euclidW r s) (2 * euclidV r s) ∧
    semiScaledMinus (saundersonHitA r s) (saundersonHitB r s)
        (saundersonHitM r s) (saundersonHitN r s) =
      semiScaledMinus (saundersonHitP1 r s) (saundersonHitP2 r s)
        (euclidW r s) (2 * euclidV r s) := by
  rw [saundersonHitA_def, saundersonHitB_def, saundersonHitM_def, saundersonHitN_def]
  have hpr : ∀ x y u v, semiScaledPlus x y v u = semiScaledPlus x y u v := fun x y u v ↦ by
    rw [semiScaledPlus_def, semiScaledPlus_def, Nat.gcd_comm]
  have hmr : ∀ x y u v, semiScaledMinus x y v u = semiScaledMinus x y u v := fun x y u v ↦ by
    rw [semiScaledMinus_def, semiScaledMinus_def, Nat.gcd_comm]
  rcases le_total (saundersonHitP1 r s) (saundersonHitP2 r s) with h1 | h1 <;>
    rcases le_total (euclidW r s) (2 * euclidV r s) with h2 | h2 <;>
    simp [h1, h2, semiScaledPlus_swap_left, semiScaledMinus_swap_left, hpr, hmr]

/-- Every Saunderson Master-Hit lift is **strictly semi-scaled** (excluding $(1, 1)$ and
"both $> 1$"). -/
theorem isStrictlySemiScaled_saundersonHit {r s : ℕ} (hr : IsEuclidPair r s) :
    IsStrictlySemiScaled (saundersonHitA r s) (saundersonHitB r s)
      (saundersonHitM r s) (saundersonHitN r s) := by
  have hAB := isEuclidPair_saundersonHitAB hr; have hMN := isEuclidPair_saundersonHitMN hr
  set A := saundersonHitA r s; set B := saundersonHitB r s
  set M := saundersonHitM r s; set N := saundersonHitN r s; set U2 := euclidU M N
  have hprod : semiScaledPlus A B M N * semiScaledMinus A B M N = U2 := by
    rw [semiScaledPlus_mul_semiScaledMinus_eq_gcd_euclidU hAB hMN]
    exact Nat.gcd_eq_right (by
      rw [← Int.natCast_dvd_natCast, euclidU_saundersonHitAB_coe hr, saundersonX_def, abs_mul,
        euclidU_saundersonHitMN_coe hr]
      exact dvd_mul_left _ _)
  set D : ℤ := (r : ℤ) ^ 4 - 14 * (r : ℤ) ^ 2 * (s : ℤ) ^ 2 + (s : ℤ) ^ 4
  have hU2_eq_D : U2 = D.natAbs := by
    rw [← Int.natCast_inj, euclidU_saundersonHitMN_coe hr, euclidV_coe, euclidW_coe, ← abs_neg,
      Int.natCast_natAbs]
    congr 1; ring
  have hdvd_or : U2 ∣ semiScaledPlus A B M N ∨ U2 ∣ semiScaledMinus A B M N := by
    rw [(semiScaled_saundersonHit_eq r s).1, (semiScaled_saundersonHit_eq r s).2, hU2_eq_D]
    set p1 : ℤ := (r : ℤ) ^ 3 - 3 * (r : ℤ) * (s : ℤ) ^ 2
    set p2 : ℤ := 3 * (r : ℤ) ^ 2 * (s : ℤ) - (s : ℤ) ^ 3
    have sgn : ∀ z : ℤ, ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ (z.natAbs : ℤ) = σ * z := fun z ↦
      (Int.natAbs_eq z).elim (fun h ↦ ⟨1, Or.inl rfl, by linarith⟩)
        (fun h ↦ ⟨-1, Or.inr rfl, by linarith⟩)
    obtain ⟨σ₁, hσ1, hp1Z⟩ := sgn p1; obtain ⟨σ₂, hσ2, hp2Z⟩ := sgn p2
    rw [← saundersonHitP1_def] at hp1Z; rw [← saundersonHitP2_def] at hp2Z
    have hW := euclidW_coe r s; have hV := euclidV_coe r s
    have nat_dvd : ∀ n : ℕ, D ∣ (n : ℤ) → D.natAbs ∣ n :=
      fun n hn ↦ by simpa using Int.natAbs_dvd_natAbs.mpr hn
    have hσ12 : σ₂ = σ₁ ∨ σ₂ = -σ₁ := by
      rcases hσ1 with rfl | rfl <;> rcases hσ2 with rfl | rfl <;> simp
    rcases hσ12 with h | h
    · rw [h] at hp2Z
      refine Or.inr (Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr ⟨σ₁ * r, ?_⟩)
        (Int.natAbs_dvd_natAbs.mpr ⟨σ₁ * s, ?_⟩)) <;>
        · push_cast; rw [hp1Z, hp2Z, hW, hV]; simp only [p1, p2, D]; ring
    · rw [h] at hp2Z
      refine Or.inl (Nat.dvd_gcd (nat_dvd _ ⟨σ₁ * r, ?_⟩) (nat_dvd _ ⟨σ₁ * s, ?_⟩)) <;>
        · push_cast; rw [hp1Z, hp2Z, hW, hV]; simp only [p1, p2, D]; ring
  have h3 : 3 ≤ U2 := euclid_three_le_U hMN
  rw [isStrictlySemiScaled_iff_strata]
  rcases hdvd_or with hgp | hgm
  · have heq := Nat.dvd_antisymm ⟨semiScaledMinus A B M N, hprod.symm⟩ hgp
    rw [heq] at hprod; exact Or.inl ⟨by omega, by nlinarith⟩
  · have heq := Nat.dvd_antisymm ⟨semiScaledPlus A B M N, by rw [mul_comm, hprod]⟩ hgm
    rw [heq] at hprod; exact Or.inr ⟨by nlinarith, by omega⟩

/-- First Lenhart-family edge $(u^2 - w^2)(v^2 - w^2)$. -/
def lenhartX (u v w : ℤ) : ℤ := (u ^ 2 - w ^ 2) * (v ^ 2 - w ^ 2)

/-- Second Lenhart-family edge $4 u v w^2$. -/
def lenhartY (u v w : ℤ) : ℤ := 4 * u * v * w ^ 2

/-- Third Lenhart-family edge $2 u w (v^2 - w^2)$. -/
def lenhartZ (u v w : ℤ) : ℤ := 2 * u * w * (v ^ 2 - w ^ 2)

theorem lenhartX_def (u v w : ℤ) : lenhartX u v w = (u ^ 2 - w ^ 2) * (v ^ 2 - w ^ 2) := rfl
theorem lenhartY_def (u v w : ℤ) : lenhartY u v w = 4 * u * v * w ^ 2 := rfl
theorem lenhartZ_def (u v w : ℤ) : lenhartZ u v w = 2 * u * w * (v ^ 2 - w ^ 2) := rfl

/-- First Lenhart face-diagonal identity under $u^2 + v^2 = 5 w^2$:
$X^2 + Y^2 = (u^2 v^2 + 4 w^4)^2$. -/
theorem lenhartX_sq_add_lenhartY_sq {u v w : ℤ} (h : u ^ 2 + v ^ 2 = 5 * w ^ 2) :
    lenhartX u v w ^ 2 + lenhartY u v w ^ 2 = (u ^ 2 * v ^ 2 + 4 * w ^ 4) ^ 2 := by
  rw [lenhartX_def, lenhartY_def, show (u ^ 2 - w ^ 2) * (v ^ 2 - w ^ 2) =
    u ^ 2 * v ^ 2 - 4 * w ^ 4 by linear_combination -w ^ 2 * h]; ring

/-- Second Lenhart face-diagonal identity: $X^2 + Z^2 = ((u^2 + w^2)(v^2 - w^2))^2$. -/
theorem lenhartX_sq_add_lenhartZ_sq (u v w : ℤ) :
    lenhartX u v w ^ 2 + lenhartZ u v w ^ 2 = ((u ^ 2 + w ^ 2) * (v ^ 2 - w ^ 2)) ^ 2 := by
  rw [lenhartX_def, lenhartZ_def]; ring

/-- Third Lenhart face-diagonal identity: $Y^2 + Z^2 = (2 u w (v^2 + w^2))^2$. -/
theorem lenhartY_sq_add_lenhartZ_sq (u v w : ℤ) :
    lenhartY u v w ^ 2 + lenhartZ u v w ^ 2 = (2 * u * w * (v ^ 2 + w ^ 2)) ^ 2 := by
  rw [lenhartY_def, lenhartZ_def]; ring

/-- **Lenhart-attributed Euler brick family (positive form)** for $u^2 + v^2 = 5 w^2$. -/
theorem lenhart_isEulerBrick {u v w : ℤ} (h : u ^ 2 + v ^ 2 = 5 * w ^ 2)
    (hx : 0 < lenhartX u v w) (hy : 0 < lenhartY u v w) (hz : 0 < lenhartZ u v w) :
    IsEulerBrick (lenhartX u v w) (lenhartY u v w) (lenhartZ u v w) := by
  rw [isEulerBrick_iff]
  exact ⟨hx, hy, hz,
    ⟨u ^ 2 * v ^ 2 + 4 * w ^ 4, by rw [← sq]; exact lenhartX_sq_add_lenhartY_sq h⟩,
    ⟨(u ^ 2 + w ^ 2) * (v ^ 2 - w ^ 2), by rw [← sq]; exact lenhartX_sq_add_lenhartZ_sq u v w⟩,
    ⟨2 * u * w * (v ^ 2 + w ^ 2), by rw [← sq]; exact lenhartY_sq_add_lenhartZ_sq u v w⟩⟩

/-- **Lenhart-attributed Euler brick family (absolute-value form)** for $u^2 + v^2 = 5 w^2$
with $u, v, w \ne 0$, $u^2 \ne w^2$, $v^2 \ne w^2$. -/
theorem lenhart_abs_isEulerBrick {u v w : ℤ} (h : u ^ 2 + v ^ 2 = 5 * w ^ 2)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (huw : u ^ 2 ≠ w ^ 2) (hvw : v ^ 2 ≠ w ^ 2) :
    IsEulerBrick |lenhartX u v w| |lenhartY u v w| |lenhartZ u v w| := by
  rw [isEulerBrick_iff]
  have huw' := sub_ne_zero.mpr huw; have hvw' := sub_ne_zero.mpr hvw
  refine ⟨abs_pos.mpr (by rw [lenhartX_def]; exact mul_ne_zero huw' hvw'),
    abs_pos.mpr (by rw [lenhartY_def]; positivity),
    abs_pos.mpr (by rw [lenhartZ_def]; exact mul_ne_zero (mul_ne_zero (by positivity) hw) hvw'),
    ⟨u ^ 2 * v ^ 2 + 4 * w ^ 4, by rw [← sq, sq_abs, sq_abs]; exact lenhartX_sq_add_lenhartY_sq h⟩,
    ⟨(u ^ 2 + w ^ 2) * (v ^ 2 - w ^ 2),
      by rw [← sq, sq_abs, sq_abs]; exact lenhartX_sq_add_lenhartZ_sq u v w⟩,
    ⟨2 * u * w * (v ^ 2 + w ^ 2),
      by rw [← sq, sq_abs, sq_abs]; exact lenhartY_sq_add_lenhartZ_sq u v w⟩⟩

/-! ### 4. Database Consistency Identities -/

/-- Scale factor $g_{\mathrm{scale}} = \gcd(x, y, z)$ of the Master-Hit edges. -/
def masterScaleG (a b m n : ℕ) : ℕ :=
  Nat.gcd (masterEdgeX a b m n) (Nat.gcd (masterEdgeY a b m n) (masterEdgeZ a b m n))

/-- Primitive first Master-Hit edge $x_{\mathrm{prim}} = x / g_{\mathrm{scale}}$. -/
def masterPrimEdgeX (a b m n : ℕ) : ℕ := masterEdgeX a b m n / masterScaleG a b m n

/-- Primitive second Master-Hit edge $y_{\mathrm{prim}} = y / g_{\mathrm{scale}}$. -/
def masterPrimEdgeY (a b m n : ℕ) : ℕ := masterEdgeY a b m n / masterScaleG a b m n

/-- Primitive third Master-Hit edge $z_{\mathrm{prim}} = z / g_{\mathrm{scale}}$. -/
def masterPrimEdgeZ (a b m n : ℕ) : ℕ := masterEdgeZ a b m n / masterScaleG a b m n

theorem masterScaleG_def (a b m n : ℕ) :
    masterScaleG a b m n =
      Nat.gcd (masterEdgeX a b m n) (Nat.gcd (masterEdgeY a b m n) (masterEdgeZ a b m n)) := rfl
theorem masterPrimEdgeX_def (a b m n : ℕ) :
    masterPrimEdgeX a b m n = masterEdgeX a b m n / masterScaleG a b m n := rfl
theorem masterPrimEdgeY_def (a b m n : ℕ) :
    masterPrimEdgeY a b m n = masterEdgeY a b m n / masterScaleG a b m n := rfl
theorem masterPrimEdgeZ_def (a b m n : ℕ) :
    masterPrimEdgeZ a b m n = masterEdgeZ a b m n / masterScaleG a b m n := rfl

/-- Positivity of `masterScaleG a b m n` for any two Euclid pairs. -/
theorem masterScaleG_pos {a b m n : ℕ} (ha : IsEuclidPair a b) (hm : IsEuclidPair m n) :
    0 < masterScaleG a b m n := Nat.gcd_pos_of_pos_left _
  (by rw [masterEdgeX_def]; exact mul_pos (euclidU_pos ha.lt) (euclidU_pos hm.lt))

theorem masterScaleG_dvd_masterEdgeX (a b m n : ℕ) :
    masterScaleG a b m n ∣ masterEdgeX a b m n := Nat.gcd_dvd_left _ _
theorem masterScaleG_dvd_masterEdgeY (a b m n : ℕ) :
    masterScaleG a b m n ∣ masterEdgeY a b m n :=
  (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
theorem masterScaleG_dvd_masterEdgeZ (a b m n : ℕ) :
    masterScaleG a b m n ∣ masterEdgeZ a b m n :=
  (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
theorem masterScaleG_mul_masterPrimEdgeX (a b m n : ℕ) :
    masterScaleG a b m n * masterPrimEdgeX a b m n = masterEdgeX a b m n :=
  Nat.mul_div_cancel' (masterScaleG_dvd_masterEdgeX a b m n)
theorem masterScaleG_mul_masterPrimEdgeY (a b m n : ℕ) :
    masterScaleG a b m n * masterPrimEdgeY a b m n = masterEdgeY a b m n :=
  Nat.mul_div_cancel' (masterScaleG_dvd_masterEdgeY a b m n)
theorem masterScaleG_mul_masterPrimEdgeZ (a b m n : ℕ) :
    masterScaleG a b m n * masterPrimEdgeZ a b m n = masterEdgeZ a b m n :=
  Nat.mul_div_cancel' (masterScaleG_dvd_masterEdgeZ a b m n)

/-- Slot-swap symmetry $\sigma(a, b, m, n) = (m, n, a, b)$ preserves `masterScaleG`. -/
theorem masterScaleG_swap (a b m n : ℕ) : masterScaleG m n a b = masterScaleG a b m n := by
  rw [masterScaleG_def, masterScaleG_def, masterEdgeX_swap, masterEdgeY_swap_eq_Z a b m n,
    masterEdgeZ_swap_eq_Y a b m n, Nat.gcd_comm (masterEdgeZ a b m n) (masterEdgeY a b m n)]

theorem masterPrimEdgeX_swap (a b m n : ℕ) :
    masterPrimEdgeX m n a b = masterPrimEdgeX a b m n := by
  rw [masterPrimEdgeX_def, masterPrimEdgeX_def, masterEdgeX_swap, masterScaleG_swap]
theorem masterPrimEdgeY_swap_eq_Z (a b m n : ℕ) :
    masterPrimEdgeY m n a b = masterPrimEdgeZ a b m n := by
  rw [masterPrimEdgeY_def, masterPrimEdgeZ_def, masterEdgeY_swap_eq_Z a b m n, masterScaleG_swap]
theorem masterPrimEdgeZ_swap_eq_Y (a b m n : ℕ) :
    masterPrimEdgeZ m n a b = masterPrimEdgeY a b m n := by
  rw [masterPrimEdgeZ_def, masterPrimEdgeY_def, masterEdgeZ_swap_eq_Y a b m n, masterScaleG_swap]

/-- For any two Euclid pairs $(a, b)$ and $(m, n)$, $g_{\mathrm{scale}} = \gcd(U_1, U_2)$. -/
theorem masterScaleG_eq_gcd_euclidU {a b m n : ℕ} (ha : IsEuclidPair a b)
    (hm : IsEuclidPair m n) :
    masterScaleG a b m n = Nat.gcd (euclidU a b) (euclidU m n) := by
  have hcop1 : Nat.Coprime (euclidU a b) (euclidV a b) := by
    rw [Nat.coprime_iff_gcd_eq_one]; exact_mod_cast ha.isPosPrimitive.gcd_legs
  have hcop2 : Nat.Coprime (euclidU m n) (euclidV m n) := by
    rw [Nat.coprime_iff_gcd_eq_one]; exact_mod_cast hm.isPosPrimitive.gcd_legs
  refine Nat.dvd_antisymm ?_ ?_
  · have hgx := masterEdgeX_def a b m n ▸ masterScaleG_dvd_masterEdgeX a b m n
    have hgy := masterEdgeY_def a b m n ▸ masterScaleG_dvd_masterEdgeY a b m n
    have hgz := masterEdgeZ_def a b m n ▸ masterScaleG_dvd_masterEdgeZ a b m n
    have hgu2 := Nat.dvd_gcd hgx hgy; have hgu1 := Nat.dvd_gcd hgx hgz
    rw [Nat.gcd_mul_right, hcop1.gcd_eq_one, one_mul] at hgu2
    rw [Nat.gcd_mul_left, hcop2.gcd_eq_one, mul_one] at hgu1
    exact Nat.dvd_gcd hgu1 hgu2
  · rw [masterScaleG_def, masterEdgeX_def, masterEdgeY_def, masterEdgeZ_def]
    exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).mul_right _)
      (Nat.dvd_gcd ((Nat.gcd_dvd_right _ _).mul_left _) ((Nat.gcd_dvd_left _ _).mul_right _))

/-- For any two Euclid pairs $(a, b)$ and $(m, n)$, $g_{\mathrm{scale}} = g_+ \cdot g_-$. -/
theorem masterScaleG_eq_semiScaled_mul {a b m n : ℕ} (ha : IsEuclidPair a b)
    (hm : IsEuclidPair m n) :
    masterScaleG a b m n = semiScaledPlus a b m n * semiScaledMinus a b m n := by
  rw [masterScaleG_eq_gcd_euclidU ha hm, semiScaledPlus_mul_semiScaledMinus_eq_gcd_euclidU ha hm]

theorem masterPrimEdgeX_pos {a b m n : ℕ} (ha : IsEuclidPair a b) (hm : IsEuclidPair m n) :
    0 < masterPrimEdgeX a b m n := by
  have hg := masterScaleG_pos ha hm
  have hx : 0 < masterEdgeX a b m n := by
    rw [masterEdgeX_def]; exact mul_pos (euclidU_pos ha.lt) (euclidU_pos hm.lt)
  have hmul := masterScaleG_mul_masterPrimEdgeX a b m n; nlinarith

theorem masterPrimEdgeY_pos {a b m n : ℕ} (ha : IsEuclidPair a b) (hm : IsEuclidPair m n) :
    0 < masterPrimEdgeY a b m n := by
  have hg := masterScaleG_pos ha hm
  have hy : 0 < masterEdgeY a b m n := by
    rw [masterEdgeY_def]
    exact mul_pos (euclidV_pos ha.pos_left ha.pos_right) (euclidU_pos hm.lt)
  have hmul := masterScaleG_mul_masterPrimEdgeY a b m n; nlinarith

theorem masterPrimEdgeZ_pos {a b m n : ℕ} (ha : IsEuclidPair a b) (hm : IsEuclidPair m n) :
    0 < masterPrimEdgeZ a b m n := by
  have hg := masterScaleG_pos ha hm
  have hz : 0 < masterEdgeZ a b m n := by
    rw [masterEdgeZ_def]
    exact mul_pos (euclidU_pos ha.lt) (euclidV_pos hm.pos_left hm.pos_right)
  have hmul := masterScaleG_mul_masterPrimEdgeZ a b m n; nlinarith

/-- **Primitive rescaling of Master-Hit bricks**: for every Master-Hit $(a, b, m, n)$, the
rescaled triple `(x_prim, y_prim, z_prim) = (x, y, z) / g_scale` is a primitive Euler brick. -/
theorem isPrimitiveEulerBrick_masterPrimEdge {a b m n : ℕ} (h : IsMasterHit a b m n) :
    IsPrimitiveEulerBrick (masterPrimEdgeX a b m n : ℤ) (masterPrimEdgeY a b m n : ℤ)
      (masterPrimEdgeZ a b m n : ℤ) := by
  have hg_pos : (0 : ℤ) < masterScaleG a b m n :=
    Int.natCast_pos.mpr (masterScaleG_pos h.euclid_left h.euclid_right)
  have hx : (masterScaleG a b m n : ℤ) * masterPrimEdgeX a b m n = masterEdgeX a b m n := by
    exact_mod_cast masterScaleG_mul_masterPrimEdgeX a b m n
  have hy : (masterScaleG a b m n : ℤ) * masterPrimEdgeY a b m n = masterEdgeY a b m n := by
    exact_mod_cast masterScaleG_mul_masterPrimEdgeY a b m n
  have hz : (masterScaleG a b m n : ℤ) * masterPrimEdgeZ a b m n = masterEdgeZ a b m n := by
    exact_mod_cast masterScaleG_mul_masterPrimEdgeZ a b m n
  have hbrick : IsEulerBrick (masterPrimEdgeX a b m n : ℤ) (masterPrimEdgeY a b m n : ℤ)
      (masterPrimEdgeZ a b m n : ℤ) :=
    (isEulerBrick_mul_left_iff hg_pos).mp (by rw [hx, hy, hz]; exact h.isEulerBrick)
  rw [isPrimitiveEulerBrick_iff]
  refine ⟨hbrick, ?_⟩
  set d := Nat.gcd (Nat.gcd (masterPrimEdgeX a b m n) (masterPrimEdgeY a b m n))
    (masterPrimEdgeZ a b m n)
  have hgx : masterScaleG a b m n * d ∣ masterEdgeX a b m n := by
    rw [← masterScaleG_mul_masterPrimEdgeX a b m n]
    exact mul_dvd_mul_left _ ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
  have hgy : masterScaleG a b m n * d ∣ masterEdgeY a b m n := by
    rw [← masterScaleG_mul_masterPrimEdgeY a b m n]
    exact mul_dvd_mul_left _ ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
  have hgz : masterScaleG a b m n * d ∣ masterEdgeZ a b m n := by
    rw [← masterScaleG_mul_masterPrimEdgeZ a b m n]
    exact mul_dvd_mul_left _ (Nat.gcd_dvd_right _ _)
  have hg_dvd : masterScaleG a b m n * d ∣ masterScaleG a b m n := by
    rw [masterScaleG_def]; exact Nat.dvd_gcd hgx (Nat.dvd_gcd hgy hgz)
  rcases hg_dvd with ⟨t, ht⟩
  have hdt := mul_left_cancel₀ (masterScaleG_pos h.euclid_left h.euclid_right).ne'
    (show masterScaleG a b m n * (d * t) = masterScaleG a b m n * 1 by linarith)
  exact_mod_cast Nat.eq_one_of_dvd_one ⟨t, hdt.symm⟩

/-- For any Master-Hit $(a, b, m, n)$, the unscaled brick $(x, y, z)$ is primitive if and only if
$g_{\mathrm{scale}} = 1$. -/
theorem isPrimitiveEulerBrick_masterEdge_iff_masterScaleG_eq_one {a b m n : ℕ}
    (h : IsMasterHit a b m n) :
    IsPrimitiveEulerBrick (masterEdgeX a b m n : ℤ) (masterEdgeY a b m n : ℤ)
        (masterEdgeZ a b m n : ℤ) ↔ masterScaleG a b m n = 1 := by
  rw [isPrimitiveEulerBrick_iff, and_iff_right h.isEulerBrick, masterScaleG_def]
  simp only [Int.gcd_natCast_natCast, Nat.gcd_assoc]

/-- For any Master-Hit $(a, b, m, n)$, the unscaled brick $(x, y, z)$ is primitive if and only if
$g_+ = 1$ and $g_- = 1$. -/
theorem isPrimitiveEulerBrick_masterEdge_iff_semiScaled_eq_one {a b m n : ℕ}
    (h : IsMasterHit a b m n) :
    IsPrimitiveEulerBrick (masterEdgeX a b m n : ℤ) (masterEdgeY a b m n : ℤ)
        (masterEdgeZ a b m n : ℤ) ↔
      semiScaledPlus a b m n = 1 ∧ semiScaledMinus a b m n = 1 := by
  rw [isPrimitiveEulerBrick_masterEdge_iff_masterScaleG_eq_one h,
    masterScaleG_eq_semiScaled_mul h.euclid_left h.euclid_right, _root_.mul_eq_one]

/-- No Master-Hit whose unscaled edges form a primitive Euler brick can be strictly semi-scaled. -/
theorem not_isStrictlySemiScaled_of_isPrimitiveEulerBrick {a b m n : ℕ} (h : IsMasterHit a b m n)
    (hp : IsPrimitiveEulerBrick (masterEdgeX a b m n : ℤ) (masterEdgeY a b m n : ℤ)
      (masterEdgeZ a b m n : ℤ)) : ¬ IsStrictlySemiScaled a b m n := by
  obtain ⟨h1, h2⟩ := (isPrimitiveEulerBrick_masterEdge_iff_semiScaled_eq_one h).mp hp
  exact not_isStrictlySemiScaled_of_eq_one h1 h2

namespace IsMasterHit
theorem masterScaleG_pos {a b m n : ℕ} (h : IsMasterHit a b m n) : 0 < masterScaleG a b m n :=
  EulerBrick.masterScaleG_pos h.euclid_left h.euclid_right
theorem masterScaleG_eq_gcd_euclidU {a b m n : ℕ} (h : IsMasterHit a b m n) :
    masterScaleG a b m n = Nat.gcd (euclidU a b) (euclidU m n) :=
  EulerBrick.masterScaleG_eq_gcd_euclidU h.euclid_left h.euclid_right
theorem masterScaleG_eq_semiScaled_mul {a b m n : ℕ} (h : IsMasterHit a b m n) :
    masterScaleG a b m n = semiScaledPlus a b m n * semiScaledMinus a b m n :=
  EulerBrick.masterScaleG_eq_semiScaled_mul h.euclid_left h.euclid_right
end IsMasterHit

/-- **Primitivity of the Saunderson Euler brick**: for every Euclid pair $(r, s)$, the Saunderson
Euler brick $(|X|, |Y|, Z)$ generated by $(U(r, s), V(r, s), W(r, s))$ is primitive. -/
theorem saunderson_isPrimitiveEulerBrick {r s : ℕ} (hr : IsEuclidPair r s) :
    IsPrimitiveEulerBrick |saundersonX (euclidU r s : ℤ) (euclidV r s) (euclidW r s)|
      |saundersonY (euclidU r s : ℤ) (euclidV r s) (euclidW r s)|
      (saundersonZ (euclidU r s : ℤ) (euclidV r s) (euclidW r s)) := by
  have hAB := isEuclidPair_saundersonHitAB hr; have hMN := isEuclidPair_saundersonHitMN hr
  set A := saundersonHitA r s; set B := saundersonHitB r s
  set M := saundersonHitM r s; set N := saundersonHitN r s
  have hg_eq : masterScaleG A B M N = euclidU M N := by
    rw [masterScaleG_eq_gcd_euclidU hAB hMN]
    exact Nat.gcd_eq_right (by
      rw [← Int.natCast_dvd_natCast, euclidU_saundersonHitAB_coe hr, saundersonX_def, abs_mul,
        euclidU_saundersonHitMN_coe hr]; exact dvd_mul_left _ _)
  have hU2_pos : (0 : ℤ) < euclidU M N := Int.natCast_pos.mpr (euclidU_pos hMN.lt)
  have hX : (masterPrimEdgeX A B M N : ℤ) =
      |saundersonX (euclidU r s : ℤ) (euclidV r s) (euclidW r s)| :=
    mul_left_cancel₀ hU2_pos.ne' (by
      rw [← masterEdgeX_saundersonHit hr, ← hg_eq]
      exact_mod_cast masterScaleG_mul_masterPrimEdgeX A B M N)
  have hY : (masterPrimEdgeY A B M N : ℤ) =
      |saundersonY (euclidU r s : ℤ) (euclidV r s) (euclidW r s)| :=
    mul_left_cancel₀ hU2_pos.ne' (by
      rw [← masterEdgeY_saundersonHit hr, ← hg_eq]
      exact_mod_cast masterScaleG_mul_masterPrimEdgeY A B M N)
  have hz_nn : 0 ≤ saundersonZ (euclidU r s : ℤ) (euclidV r s) (euclidW r s) := by
    rw [saundersonZ_def]; positivity
  have hZ : (masterPrimEdgeZ A B M N : ℤ) =
      saundersonZ (euclidU r s : ℤ) (euclidV r s) (euclidW r s) :=
    mul_left_cancel₀ hU2_pos.ne' (by
      rw [← abs_of_nonneg hz_nn, ← masterEdgeZ_saundersonHit hr, ← hg_eq]
      exact_mod_cast masterScaleG_mul_masterPrimEdgeZ A B M N)
  rw [← hX, ← hY, ← hZ]
  exact isPrimitiveEulerBrick_masterPrimEdge (isMasterHit_saundersonHit hr)

/-! ### 5. Concrete Witnesses Across Strata, Blocker Multiplicities, and Lenhart–Master-Hit Match -/

private lemma padicValNat_sq_mul_prime {ℓ k p : ℕ} (hℓ : ℓ.Prime) (hp : p.Prime)
    (hk0 : k ≠ 0) (hpk : ¬ p ∣ k) : Odd (padicValNat ℓ (k ^ 2 * p)) ↔ ℓ = p := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  rw [Nat.padicValNat_def, Nat.multiplicity_mul (pow_ne_zero 2 hk0) hp.ne_zero,
    Nat.multiplicity_pow]
  by_cases hℓp : ℓ = p
  · subst hℓp
    rw [Nat.Prime.multiplicity_self, multiplicity_eq_zero_of_not_dvd hpk, mul_zero, zero_add]
    exact ⟨fun _ ↦ rfl, fun _ ↦ odd_one⟩
  · rw [multiplicity_eq_zero_of_not_dvd
      (fun h ↦ hℓp ((Nat.dvd_prime hp).mp h |>.resolve_left hℓ.ne_one)), add_zero]
    exact ⟨fun h ↦ False.elim ((Nat.not_even_iff_odd.mpr h) (even_two_mul _)), fun h ↦ absurd h hℓp⟩

private lemma padicValNat_sq_mul_two_primes {ℓ k p q : ℕ} (hℓ : ℓ.Prime) (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hk0 : k ≠ 0) (hpk : ¬ p ∣ k) (hqk : ¬ q ∣ k) :
    Odd (padicValNat ℓ (k ^ 2 * p * q)) ↔ ℓ = p ∨ ℓ = q := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  rw [Nat.padicValNat_def, Nat.multiplicity_mul (mul_ne_zero (pow_ne_zero 2 hk0) hp.ne_zero)
      hq.ne_zero, Nat.multiplicity_mul (pow_ne_zero 2 hk0) hp.ne_zero, Nat.multiplicity_pow]
  by_cases hℓp : ℓ = p
  · subst hℓp
    rw [Nat.Prime.multiplicity_self, multiplicity_eq_zero_of_not_dvd hpk,
      multiplicity_eq_zero_of_not_dvd
        fun h ↦ hpq ((Nat.dvd_prime hq).mp h |>.resolve_left hℓ.ne_one)]
    simp
  · by_cases hℓq : ℓ = q
    · subst hℓq
      rw [Nat.Prime.multiplicity_self, multiplicity_eq_zero_of_not_dvd hqk,
        multiplicity_eq_zero_of_not_dvd
          fun h ↦ hpq.symm ((Nat.dvd_prime hp).mp h |>.resolve_left hℓ.ne_one)]
      simp
    · rw [multiplicity_eq_zero_of_not_dvd
          fun h ↦ hℓp ((Nat.dvd_prime hp).mp h |>.resolve_left hℓ.ne_one),
        multiplicity_eq_zero_of_not_dvd
          fun h ↦ hℓq ((Nat.dvd_prime hq).mp h |>.resolve_left hℓ.ne_one), add_zero, add_zero]
      exact ⟨fun h ↦ False.elim ((Nat.not_even_iff_odd.mpr h) (even_two_mul _)),
        fun h ↦ by rcases h with rfl | rfl <;> contradiction⟩

/-- Witness for the $(1, 1)$-stratum: $(8, 3, 5, 2)$ is a Master-Hit with $(g_+, g_-) = (1, 1)$
and is not strictly semi-scaled. -/
theorem semiScaled_8_3_5_2 :
    IsMasterHit 8 3 5 2 ∧ semiScaledPlus 8 3 5 2 = 1 ∧ semiScaledMinus 8 3 5 2 = 1 ∧
      ¬ IsStrictlySemiScaled 8 3 5 2 := by
  have h1 : semiScaledPlus 8 3 5 2 = 1 := by decide
  have h2 : semiScaledMinus 8 3 5 2 = 1 := by decide
  exact ⟨isMasterHit_8_3_5_2, h1, h2, not_isStrictlySemiScaled_of_eq_one h1 h2⟩

/-- Witness for the $(r, 1)$-stratum ($r > 1$): $(18, 7, 8, 3)$ is a Master-Hit with
$(g_+, g_-) = (55, 1)$ and is strictly semi-scaled. -/
theorem isStrictlySemiScaled_18_7_8_3 :
    IsMasterHit 18 7 8 3 ∧ semiScaledPlus 18 7 8 3 = 55 ∧ semiScaledMinus 18 7 8 3 = 1 ∧
      IsStrictlySemiScaled 18 7 8 3 := by
  have hmh : IsMasterHit 18 7 8 3 := by
    refine ⟨by rw [isEuclidPair_iff]; decide, by rw [isEuclidPair_iff]; decide, ⟨19140, ?_⟩⟩
    simp only [masterCondM_def, euclidU_def, euclidV_def]; norm_num
  have h1 : semiScaledPlus 18 7 8 3 = 55 := by decide
  have h2 : semiScaledMinus 18 7 8 3 = 1 := by decide
  refine ⟨hmh, h1, h2, ?_⟩
  rw [isStrictlySemiScaled_iff_strata]; exact Or.inl ⟨by omega, h2⟩

/-- Saunderson Master-Hit lift evaluation at $(2, 1)$: `(11, 2, 8, 5)`. -/
theorem saundersonHit_2_1_eq :
    saundersonHitA 2 1 = 11 ∧ saundersonHitB 2 1 = 2 ∧
      saundersonHitM 2 1 = 8 ∧ saundersonHitN 2 1 = 5 := by
  rw [saundersonHitA_def, saundersonHitB_def, saundersonHitM_def, saundersonHitN_def,
    saundersonHitP1_def, saundersonHitP2_def, euclidV_def, euclidW_def]
  decide

/-- Witness for the $(1, r)$-stratum ($r > 1$) and multi-blocker strict semi-scaling:
`(11, 2, 8, 5)` is a Master-Hit with $(g_+, g_-) = (1, 39)$, is strictly semi-scaled, and has
two exponent-one blockers $\{29, 101\}$. -/
theorem isStrictlySemiScaled_11_2_8_5_two_blockers :
    IsMasterHit 11 2 8 5 ∧ semiScaledPlus 11 2 8 5 = 1 ∧ semiScaledMinus 11 2 8 5 = 39 ∧
      IsStrictlySemiScaled 11 2 8 5 ∧ blockerSet 11 2 8 5 = {29, 101} ∧
      ¬ HasSingleExpOneBlocker 11 2 8 5 := by
  have hmh : IsMasterHit 11 2 8 5 := by
    have hs := isMasterHit_saundersonHit isEuclidPair_two_one
    rcases saundersonHit_2_1_eq with ⟨hA, hB, hM, hN⟩; rwa [hA, hB, hM, hN] at hs
  have h1 : semiScaledPlus 11 2 8 5 = 1 := by decide
  have h2 : semiScaledMinus 11 2 8 5 = 39 := by decide
  have hss : IsStrictlySemiScaled 11 2 8 5 := by
    rw [isStrictlySemiScaled_iff_strata]; exact Or.inr ⟨h1, by omega⟩
  have hf1 : spaceDiagNormF1 11 2 8 5 = 195 ^ 2 * 29 * 101 := by
    simp only [spaceDiagNormF1_def, euclidW_def, euclidU_def, euclidV_def]; norm_num
  have hp29 : Nat.Prime 29 := by norm_num
  have hp101 : Nat.Prime 101 := by norm_num
  have hblk : blockerSet 11 2 8 5 = {29, 101} := by
    ext ℓ
    rw [mem_blockerSet_iff, isBlocker_iff, hf1, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hℓ, _, hodd⟩ ↦ (padicValNat_sq_mul_two_primes hℓ hp29 hp101 (by decide)
      (by decide) (by decide) (by decide)).mp hodd, fun h ↦ ?_⟩
    rcases h with rfl | rfl
    · exact ⟨hp29, ⟨195 ^ 2 * 101, by ring⟩, (padicValNat_sq_mul_two_primes hp29 hp29 hp101
        (by decide) (by decide) (by decide) (by decide)).mpr (Or.inl rfl)⟩
    · exact ⟨hp101, ⟨195 ^ 2 * 29, by ring⟩, (padicValNat_sq_mul_two_primes hp101 hp29 hp101
        (by decide) (by decide) (by decide) (by decide)).mpr (Or.inr rfl)⟩
  have hnot : ¬ HasSingleExpOneBlocker 11 2 8 5 := by
    rw [hasSingleExpOneBlocker_iff, hblk]
    have hcard : ({29, 101} : Finset ℕ).card = 2 := by decide
    omega
  exact ⟨hmh, h1, h2, hss, hblk, hnot⟩

/-- Strictly semi-scaled Master-Hits need not have a single exponent-one blocker. -/
theorem not_converse_singleBlockerSemiScaledConjecture :
    ¬ (∀ a b m n : ℕ, IsMasterHit a b m n → IsStrictlySemiScaled a b m n →
      HasSingleExpOneBlocker a b m n) := by
  intro h
  obtain ⟨hmh, _, _, hss, _, hnot⟩ := isStrictlySemiScaled_11_2_8_5_two_blockers
  exact hnot (h 11 2 8 5 hmh hss)

/-- Witness for the "both $> 1$"-stratum: $(17, 8, 13, 2)$ is a Master-Hit with
$(g_+, g_-) = (3, 5)$ and is not strictly semi-scaled. -/
theorem not_isStrictlySemiScaled_17_8_13_2 :
    IsMasterHit 17 8 13 2 ∧ semiScaledPlus 17 8 13 2 = 3 ∧ semiScaledMinus 17 8 13 2 = 5 ∧
      ¬ IsStrictlySemiScaled 17 8 13 2 := by
  have hmh : IsMasterHit 17 8 13 2 := by
    refine ⟨by rw [isEuclidPair_iff]; decide, by rw [isEuclidPair_iff]; decide, ⟨46380, ?_⟩⟩
    simp only [masterCondM_def, euclidU_def, euclidV_def]; norm_num
  have h1 : semiScaledPlus 17 8 13 2 = 3 := by decide
  have h2 : semiScaledMinus 17 8 13 2 = 5 := by decide
  exact ⟨hmh, h1, h2, not_isStrictlySemiScaled_of_both_gt_one (by omega) (by omega)⟩

/-- Joint witness for single-blocker strict semi-scaling: the Saunderson lift `(46, 9, 24, 13)`
of `(3, 2)` is a Master-Hit with $(g_+, g_-) = (407, 1)$, unique blocker $\{86161\}$, and strict
semi-scaling. -/
theorem hasSingleExpOneBlocker_46_9_24_13 :
    IsMasterHit 46 9 24 13 ∧ HasSingleExpOneBlocker 46 9 24 13 ∧
      IsStrictlySemiScaled 46 9 24 13 := by
  have hr32 : IsEuclidPair 3 2 := by rw [isEuclidPair_iff]; decide
  have hs := isMasterHit_saundersonHit hr32; have hss := isStrictlySemiScaled_saundersonHit hr32
  have heq : saundersonHitA 3 2 = 46 ∧ saundersonHitB 3 2 = 9 ∧
      saundersonHitM 3 2 = 24 ∧ saundersonHitN 3 2 = 13 := by
    rw [saundersonHitA_def, saundersonHitB_def, saundersonHitM_def, saundersonHitN_def,
      saundersonHitP1_def, saundersonHitP2_def, euclidV_def, euclidW_def]
    decide
  rcases heq with ⟨hA, hB, hM, hN⟩; rw [hA, hB, hM, hN] at hs hss
  have hf1 : spaceDiagNormF1 46 9 24 13 = 5291 ^ 2 * 86161 := by
    simp only [spaceDiagNormF1_def, euclidW_def, euclidU_def, euclidV_def]; norm_num
  have hp : Nat.Prime 86161 := by norm_num
  have hblk : blockerSet 46 9 24 13 = {86161} := by
    ext ℓ
    rw [mem_blockerSet_iff, isBlocker_iff, hf1, Finset.mem_singleton]
    refine ⟨fun ⟨hℓ, _, hodd⟩ ↦ (padicValNat_sq_mul_prime hℓ hp (by decide) (by decide)).mp hodd,
      ?_⟩
    rintro rfl
    exact ⟨hp, ⟨5291 ^ 2, by ring⟩,
      (padicValNat_sq_mul_prime hp hp (by decide) (by decide)).mpr rfl⟩
  have hval : padicValNat 86161 (spaceDiagNormF1 46 9 24 13) = 1 := by
    have : Fact (Nat.Prime 86161) := ⟨hp⟩
    rw [hf1, Nat.padicValNat_def, Nat.multiplicity_mul (by decide) hp.ne_zero,
      Nat.multiplicity_pow, Nat.Prime.multiplicity_self,
      multiplicity_eq_zero_of_not_dvd (by decide)]
  exact ⟨hs, hasSingleExpOneBlocker_iff_exists_singleton.mpr ⟨86161, hblk, hval⟩, hss⟩

/-- Positive witness for the unscaled-positive Lenhart theorem: `(19, 22, 13)` satisfies
$19^2 + 22^2 = 5 \cdot 13^2$ and yields an Euler brick `(60480, 282568, 155610)`. -/
theorem lenhart_isEulerBrick_19_22_13 :
    IsEulerBrick (lenhartX 19 22 13) (lenhartY 19 22 13) (lenhartZ 19 22 13) :=
  lenhart_isEulerBrick (by norm_num) (by rw [lenhartX_def]; norm_num)
    (by rw [lenhartY_def]; norm_num) (by rw [lenhartZ_def]; norm_num)

/-- Concrete Lenhart witness `(11, 2, 5)` ($11^2 + 2^2 = 5 \cdot 5^2$) generates the Euler brick
`(2016, 2200, 2310)`, whose primitive brick `(1008, 1100, 1155)` coincides (up to cyclic edge
order) with the primitive Euler brick of Master-Hit `(8, 3, 5, 2)`. -/
theorem lenhart_11_2_5_primitive_eq_masterHit_8_3_5_2 :
    (11 : ℤ) ^ 2 + 2 ^ 2 = 5 * 5 ^ 2 ∧
      IsEulerBrick |lenhartX 11 2 5| |lenhartY 11 2 5| |lenhartZ 11 2 5| ∧
      Int.gcd (Int.gcd |lenhartX 11 2 5| |lenhartY 11 2 5|) |lenhartZ 11 2 5| = 2 ∧
      ((|lenhartX 11 2 5| / 2, |lenhartY 11 2 5| / 2, |lenhartZ 11 2 5| / 2) =
        ((masterPrimEdgeY 8 3 5 2 : ℤ), (masterPrimEdgeZ 8 3 5 2 : ℤ),
          (masterPrimEdgeX 8 3 5 2 : ℤ))) ∧
      ({|lenhartX 11 2 5| / 2, |lenhartY 11 2 5| / 2, |lenhartZ 11 2 5| / 2} : Multiset ℤ) =
        {(masterPrimEdgeX 8 3 5 2 : ℤ), (masterPrimEdgeY 8 3 5 2 : ℤ),
          (masterPrimEdgeZ 8 3 5 2 : ℤ)} := by
  have h5 : (11 : ℤ) ^ 2 + 2 ^ 2 = 5 * 5 ^ 2 := by norm_num
  have hbrick := lenhart_abs_isEulerBrick h5 (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num)
  have hgcd : Int.gcd (Int.gcd |lenhartX 11 2 5| |lenhartY 11 2 5|) |lenhartZ 11 2 5| = 2 := by
    rw [lenhartX_def, lenhartY_def, lenhartZ_def]; decide
  have htuple : (|lenhartX 11 2 5| / 2, |lenhartY 11 2 5| / 2, |lenhartZ 11 2 5| / 2) =
      ((masterPrimEdgeY 8 3 5 2 : ℤ), (masterPrimEdgeZ 8 3 5 2 : ℤ),
        (masterPrimEdgeX 8 3 5 2 : ℤ)) := by
    rw [lenhartX_def, lenhartY_def, lenhartZ_def, masterPrimEdgeX_def, masterPrimEdgeY_def,
      masterPrimEdgeZ_def, masterScaleG_def, masterEdgeX_def, masterEdgeY_def, masterEdgeZ_def,
      euclidU_def, euclidV_def]; decide
  have hmset : ({|lenhartX 11 2 5| / 2, |lenhartY 11 2 5| / 2, |lenhartZ 11 2 5| / 2} :
      Multiset ℤ) =
      {(masterPrimEdgeX 8 3 5 2 : ℤ), (masterPrimEdgeY 8 3 5 2 : ℤ),
        (masterPrimEdgeZ 8 3 5 2 : ℤ)} := by
    rw [lenhartX_def, lenhartY_def, lenhartZ_def, masterPrimEdgeX_def, masterPrimEdgeY_def,
      masterPrimEdgeZ_def, masterScaleG_def, masterEdgeX_def, masterEdgeY_def, masterEdgeZ_def,
      euclidU_def, euclidV_def]; decide
  exact ⟨h5, hbrick, hgcd, htuple, hmset⟩

end EulerBrick

end
