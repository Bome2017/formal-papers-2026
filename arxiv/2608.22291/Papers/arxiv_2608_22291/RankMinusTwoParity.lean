module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Andrews, Manosij Ghosh Dastidar,
   "The Partition Pairing Theorems I", arXiv:2608.22291, https://arxiv.org/abs/2608.22291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.Combinatorics.Young.BoxGeneratingSeries
public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Papers.arxiv_2608_22291.Defs
public import Papers.arxiv_2608_22291.JointPairing
public import Papers.arxiv_2608_22291.SimplyPaired

import PaperLib.Combinatorics.Overpartition.GeneratingSeries

/-!
# A Square-Alternating Theorem for Pairing Rank Minus Two

Formalizes Section "A square-alternating theorem for pairing rank minus two" of
`main.tex` (`arXiv:2608.22291`): `A_d(n)` (`rankMinusCount`,
extended via `Int.extendZero`), `A_d(q)` (`rankMinusGF`), `eq:Ad-series` (`rankMinusGF_eq_tsum`),
`lem:Ad-recurrence` / `eq:Ad-recurrence` / `eq:Ad-first-step`, `lem:A2-M` / `eq:A2-M` / `eq:A1-A0` /
`eq:A2-A1` / `eq:A2-A0` (`rankMinusGF_two_relation`), `χ(m)` (`squareSwitchChi`),
`M(m) ≡ d_{\mathrm{odd}}(m) ≡ χ(m) (mod 2)` (`eq:M-parity`, `eq:M-chi`), `thm:square-switch` /
`eq:square-switch` / `eq:eta` / `eq:Delta-parity`, and `cor:A2-progressions`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset PowerSeries

namespace Papers.arxiv_2608_22291

private theorem coeff_eq_of_X_pow_dvd_sub {R : Type*} [CommRing R] {m n : ℕ} {f g : R⟦X⟧}
    (h : PowerSeries.X ^ (m + 1) ∣ f - g) (hn : n ≤ m) : f.coeff n = g.coeff n := by
  have hc := PowerSeries.X_pow_dvd_iff.mp h n (Nat.lt_succ_of_le hn)
  rwa [map_sub, sub_eq_zero] at hc

private theorem eq_ringInverse_of_mul_eq_one {A : Type*} [CommRing A] {a b : A}
    (h : a * b = 1) : Ring.inverse b = a := by
  rw [← one_mul (Ring.inverse b), ← h, mul_assoc,
    Ring.mul_inverse_cancel b (.of_mul_eq_one_right a h), mul_one]

private theorem mul_ringInverse_of_const_one {R : Type*} [CommRing R] {u : R⟦X⟧}
    (hu : u.constantCoeff = 1) : u * Ring.inverse u = 1 :=
  Ring.mul_inverse_cancel u (PowerSeries.isUnit_iff_constantCoeff.mpr (hu ▸ isUnit_one))

private theorem cancel_left_of_const_one {R : Type*} [CommRing R] {u f g : R⟦X⟧}
    (hu : u.constantCoeff = 1) (h : u * f = u * g) : f = g :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr (hu ▸ isUnit_one)).mul_left_cancel h

private theorem distinctAltSumSeries_succ_mul_one_sub {R : Type*} [CommRing R] (t : ℕ) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * (t + 1))) * distinctAltSumSeries R (t + 1) =
      PowerSeries.X * distinctAltSumSeries R t := by
  have hu : (TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧)
      (PowerSeries.X ^ 2) t).constantCoeff = 1 := by
    rw [TauCeti.qPochhammer_def, map_prod]; exact Finset.prod_eq_one fun _ _ ↦ by simp
  refine cancel_left_of_const_one hu ?_
  have hsucc : TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) t *
      (1 - PowerSeries.X ^ (2 * (t + 1))) =
      TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) (t + 1) := by
    rw [TauCeti.qPochhammer_succ, ← pow_mul, ← pow_add, show 2 + 2 * t = 2 * (t + 1) by omega]
  calc TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) t *
        ((1 - PowerSeries.X ^ (2 * (t + 1))) * distinctAltSumSeries R (t + 1))
      = distinctAltSumSeries R (t + 1) *
          TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) (t + 1) := by
          rw [← hsucc]; ring
    _ = PowerSeries.X * (distinctAltSumSeries R t *
          TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) t) := by
          rw [distinctAltSumSeries_mul_qPochhammer, distinctAltSumSeries_mul_qPochhammer, pow_succ']
    _ = TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) t *
          (PowerSeries.X * distinctAltSumSeries R t) := by ring

private theorem invQPochSeries_two_one {R : Type*} [CommRing R] :
    PowerSeries.invQPochSeries R 2 (by decide) (1 : ℕ) =
      Ring.inverse (1 - (PowerSeries.X : R⟦X⟧) ^ 2) :=
  (eq_ringInverse_of_mul_eq_one (by simpa [TauCeti.qPochhammer_succ] using
    PowerSeries.invQPochSeries_mul_qPochhammer R 2 (by decide) (Int.natCast_nonneg 1))).symm

private theorem invQPochSeries_two_two {R : Type*} [CommRing R] :
    PowerSeries.invQPochSeries R 2 (by decide) (2 : ℕ) =
      Ring.inverse ((1 - (PowerSeries.X : R⟦X⟧) ^ 2) * (1 - PowerSeries.X ^ 4)) := by
  symm; apply eq_ringInverse_of_mul_eq_one
  have h := PowerSeries.invQPochSeries_mul_qPochhammer R 2 (by decide) (Int.natCast_nonneg 2)
  rwa [Int.toNat_natCast, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ,
    TauCeti.qPochhammer_zero, pow_zero, pow_one, mul_one, one_mul,
    show (PowerSeries.X ^ 2 : R⟦X⟧) * PowerSeries.X ^ 2 = PowerSeries.X ^ 4 by ring] at h

/-! ### Counts `A_d(n)`, Zero-Extension to `ℤ`, and Generating Series `A_d(q)` -/

/-- The number `A_d(n)` of simply paired partitions of `n` having pairing rank `-d`. -/
@[expose] def rankMinusCount (d n : ℕ) : ℕ :=
  #{p : Nat.Partition n | IsSimplyPaired p ∧ pairingRank p = -(d : ℤ)}

/-- Definitional unfolding of `rankMinusCount`. -/
theorem rankMinusCount_def (d n : ℕ) :
    rankMinusCount d n = #{p : Nat.Partition n | IsSimplyPaired p ∧ pairingRank p = -(d : ℤ)} := rfl

/-- Characterization of `pairingRank p = -(d : ℤ)` via `pairingS p = pairingR p + d`. -/
theorem pairingRank_eq_neg_natCast_iff {n d : ℕ} (p : Nat.Partition n) :
    pairingRank p = -(d : ℤ) ↔ pairingS p = pairingR p + d := by rw [pairingRank_def]; omega

/-- Evaluation of `rankMinusCount d 0`: `1` when `d = 0` and `0` when `d ≥ 1`. -/
theorem rankMinusCount_zero_right (d : ℕ) : rankMinusCount d 0 = if d = 0 then 1 else 0 := by
  rw [rankMinusCount_def]; rcases eq_or_ne d 0 with rfl | hd
  · have hflt : (Finset.univ.filter fun p : Nat.Partition 0 ↦
        IsSimplyPaired p ∧ pairingRank p = -((0 : ℕ) : ℤ)) = Finset.univ := by ext p; simp
    rw [ite_eq_left rfl, hflt, Finset.card_univ, Fintype.card_unique]
  · rw [ite_eq_right hd, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ ⟨_, h⟩; rw [pairingRank_zero] at h; omega

@[simp, grind =] theorem rankMinusCount_zero_zero : rankMinusCount 0 0 = 1 := by
  rw [rankMinusCount_zero_right, ite_eq_left rfl]

@[simp, grind =] theorem rankMinusCount_succ_zero (d : ℕ) : rankMinusCount (d + 1) 0 = 0 := by
  rw [rankMinusCount_zero_right, ite_eq_right (Nat.succ_ne_zero d)]

/-- `rankMinusCount d n = 0` whenever `n < d`. -/
theorem rankMinusCount_eq_zero_of_lt {d n : ℕ} (h : n < d) : rankMinusCount d n = 0 := by
  rw [rankMinusCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ ⟨_, hr⟩; have := (pairingRank_eq_neg_natCast_iff p).mp hr; have := pairingS_le p; omega

/-- Integer-indexed extension of `A_d(n)` setting `A_d(n) = 0` for `n < 0`. -/
@[expose] def rankMinusCountInt (d : ℕ) (n : ℤ) : ℕ := Int.extendZero (rankMinusCount d) n

/-- Definitional unfolding of `rankMinusCountInt` via `Int.extendZero`. -/
theorem rankMinusCountInt_def (d : ℕ) (n : ℤ) :
    rankMinusCountInt d n = Int.extendZero (rankMinusCount d) n := rfl

@[simp, grind =] theorem rankMinusCountInt_natCast (d n : ℕ) :
    rankMinusCountInt d (n : ℤ) = rankMinusCount d n := Int.extendZero_natCast _ _

@[simp, grind =] theorem rankMinusCountInt_zero (d : ℕ) :
    rankMinusCountInt d 0 = rankMinusCount d 0 := Int.extendZero_zero _

@[simp, grind =] theorem rankMinusCountInt_of_neg (d : ℕ) {n : ℤ} (hn : n < 0) :
    rankMinusCountInt d n = 0 := Int.extendZero_of_neg _ hn

/-- Ordinary generating series `A_d(q) = ∑_{n ≥ 0} A_d(n) X^n ∈ R⟦X⟧`. -/
@[expose] noncomputable def rankMinusGF (R : Type*) [CommRing R] (d : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (rankMinusCount d n : R)

/-- Definitional unfolding of `rankMinusGF`. -/
theorem rankMinusGF_def (R : Type*) [CommRing R] (d : ℕ) :
    rankMinusGF R d = PowerSeries.mk fun n ↦ (rankMinusCount d n : R) := rfl

@[simp, grind =] theorem coeff_rankMinusGF (R : Type*) [CommRing R] (d n : ℕ) :
    (rankMinusGF R d).coeff n = (rankMinusCount d n : R) := PowerSeries.coeff_mk n _

@[simp] theorem constantCoeff_rankMinusGF_zero (R : Type*) [CommRing R] :
    (rankMinusGF R 0).constantCoeff = 1 := by simp [← PowerSeries.coeff_zero_eq_constantCoeff]

@[simp] theorem constantCoeff_rankMinusGF_succ (R : Type*) [CommRing R] (d : ℕ) :
    (rankMinusGF R (d + 1)).constantCoeff = 0 := by simp [← PowerSeries.coeff_zero_eq_constantCoeff]

@[simp] theorem map_rankMinusGF {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (d : ℕ) :
    PowerSeries.map φ (rankMinusGF R d) = rankMinusGF S d := by ext n; simp

/-- Shifted coefficient extraction for `X ^ k * rankMinusGF R d` via `rankMinusCountInt`. -/
theorem coeff_X_pow_mul_rankMinusGF (R : Type*) [CommRing R] (d k m : ℕ) :
    (PowerSeries.X ^ k * rankMinusGF R d).coeff m =
      (rankMinusCountInt d ((m : ℤ) - (k : ℤ)) : R) := by
  rw [PowerSeries.coeff_X_pow_mul', coeff_rankMinusGF, rankMinusCountInt_def,
    Int.natCast_extendZero, Int.extendZero_def]
  by_cases hkm : k ≤ m
  · rw [ite_eq_left hkm, ite_eq_left (by omega : 0 ≤ (m : ℤ) - (k : ℤ))]; congr 2; omega
  · rw [ite_eq_right hkm, ite_eq_right (by omega : ¬ 0 ≤ (m : ℤ) - (k : ℤ))]

/-! ### Paired-Maximum Factor `a_r` and Series Formula for `A_d(q)` -/

/-- Generating factor `a_r ∈ R⟦X⟧` of paired-part subsets `A` with `A.max.getD 0 = r`:
`a_0 = 1` and `a_{r+1} = X^{2(r+1)} (-X^2; X^2)_r`. -/
@[expose] noncomputable def pairedMaxSeries (R : Type*) [CommRing R] : ℕ → R⟦X⟧
  | 0 => 1
  | r + 1 => (PowerSeries.X : R⟦X⟧) ^ (2 * (r + 1)) *
      TauCeti.qPochhammer (-(PowerSeries.X ^ 2 : R⟦X⟧)) (PowerSeries.X ^ 2) r

/-- Definitional unfolding of `pairedMaxSeries`. -/
theorem pairedMaxSeries_def (R : Type*) [CommRing R] (r : ℕ) : pairedMaxSeries R r = match r with
    | 0 => 1
    | k + 1 => (PowerSeries.X : R⟦X⟧) ^ (2 * (k + 1)) *
        TauCeti.qPochhammer (-(PowerSeries.X ^ 2 : R⟦X⟧)) (PowerSeries.X ^ 2) k := by
  cases r <;> rfl

@[simp, grind =] theorem pairedMaxSeries_zero (R : Type*) [CommRing R] :
    pairedMaxSeries R 0 = 1 := rfl

@[simp, grind =] theorem pairedMaxSeries_succ (R : Type*) [CommRing R] (r : ℕ) :
    pairedMaxSeries R (r + 1) = (PowerSeries.X : R⟦X⟧) ^ (2 * (r + 1)) *
      TauCeti.qPochhammer (-(PowerSeries.X ^ 2 : R⟦X⟧)) (PowerSeries.X ^ 2) r := rfl

theorem pairedMaxSeries_one (R : Type*) [CommRing R] :
    pairedMaxSeries R 1 = (PowerSeries.X : R⟦X⟧) ^ 2 := by
  rw [pairedMaxSeries_succ, TauCeti.qPochhammer_zero, mul_one]

private theorem sum_powerset_Ico_even_eq_qPochhammer {R : Type*} [CommRing R] (k : ℕ) :
    ∑ B ∈ (Finset.Ico 1 (k + 1)).powerset, (PowerSeries.X : R⟦X⟧) ^ (2 * ∑ a ∈ B, a) =
      TauCeti.qPochhammer (-(PowerSeries.X ^ 2 : R⟦X⟧)) (PowerSeries.X ^ 2) k := by
  induction k with | zero => simp | succ k ih =>
    have hnot : k + 1 ∉ Finset.Ico 1 (k + 1) := by simp
    have hins : Finset.Ico 1 (k + 2) = insert (k + 1) (Finset.Ico 1 (k + 1)) := by
      ext x; simp; omega
    have hdisj : Disjoint (Finset.Ico 1 (k + 1)).powerset
        ((Finset.Ico 1 (k + 1)).powerset.image (insert (k + 1))) :=
      Finset.disjoint_left.mpr fun B h1 h2 ↦ by
        obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp h2
        exact hnot (Finset.mem_powerset.mp h1 (Finset.mem_insert_self _ C))
    rw [hins, Finset.powerset_insert, Finset.sum_union hdisj, ih,
      Finset.sum_image fun A₁ h₁ A₂ h₂ heq ↦ by
        simpa [Finset.erase_insert (fun hm ↦ hnot (Finset.mem_powerset.mp h₁ hm)),
          Finset.erase_insert (fun hm ↦ hnot (Finset.mem_powerset.mp h₂ hm))] using
          congrArg (Finset.erase · (k + 1)) heq]
    have himg : ∑ B ∈ (Finset.Ico 1 (k + 1)).powerset,
          (PowerSeries.X : R⟦X⟧) ^ (2 * ∑ a ∈ insert (k + 1) B, a) =
        TauCeti.qPochhammer (-(PowerSeries.X ^ 2 : R⟦X⟧)) (PowerSeries.X ^ 2) k *
          (PowerSeries.X : R⟦X⟧) ^ (2 * (k + 1)) := by
      rw [← ih, Finset.sum_mul]; refine Finset.sum_congr rfl fun B hB ↦ ?_
      rw [Finset.sum_insert (fun hm ↦ hnot (Finset.mem_powerset.mp hB hm)), mul_add, pow_add,
        mul_comm]
    rw [himg, TauCeti.qPochhammer_succ, neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_add,
      show 2 + 2 * k = 2 * (k + 1) by omega]; ring

private theorem pairedMaxSeries_eq_sum_powerset {R : Type*} [CommRing R] (r : ℕ) :
    pairedMaxSeries R r = ∑ A ∈ (Finset.Icc 1 r).powerset.filter (fun A ↦ A.max.getD 0 = r),
        (PowerSeries.X : R⟦X⟧) ^ (2 * ∑ a ∈ A, a) := by
  cases r with
  | zero =>
    have hflt : ((Finset.Icc 1 0).powerset.filter fun A : Finset ℕ ↦ A.max.getD 0 = 0) = {∅} := by
      ext A; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      exact ⟨fun h ↦ Finset.subset_empty.mp (by simpa using h.1),
        fun h ↦ h ▸ ⟨by simp, by rw [Finset.max_empty]; rfl⟩⟩
    rw [pairedMaxSeries_zero, hflt, Finset.sum_singleton]; simp
  | succ k =>
    have hnot : k + 1 ∉ Finset.Ico 1 (k + 1) := by simp
    have himg : ((Finset.Icc 1 (k + 1)).powerset.filter fun A ↦ A.max.getD 0 = k + 1) =
        (Finset.Ico 1 (k + 1)).powerset.image (insert (k + 1)) := by
      ext A; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]; constructor
      · rintro ⟨hsub, hmax⟩
        have hne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ by
          rw [h0, Finset.max_empty] at hmax
          exact Nat.succ_ne_zero k (by simpa [Option.getD] using hmax.symm)
        have hmax' : A.max' hne = k + 1 := by rw [← Finset.coe_max' hne] at hmax; exact hmax
        refine ⟨A.erase (k + 1), fun a ha ↦ ?_, Finset.insert_erase (hmax' ▸ Finset.max'_mem A hne)⟩
        have hIcc := Finset.mem_Icc.mp (hsub (Finset.mem_of_mem_erase ha))
        exact Finset.mem_Ico.mpr ⟨hIcc.1, by have := Finset.ne_of_mem_erase ha; omega⟩
      · rintro ⟨B, hB, rfl⟩
        have hsub : insert (k + 1) B ⊆ Finset.Icc 1 (k + 1) := fun a ha ↦ by
          rcases Finset.mem_insert.mp ha with rfl | haB
          · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
          · have hIco := Finset.mem_Ico.mp (hB haB); exact Finset.mem_Icc.mpr ⟨hIco.1, hIco.2.le⟩
        have hmax' : (insert (k + 1) B).max' (Finset.insert_nonempty _ _) = k + 1 :=
          le_antisymm (Finset.max'_le _ _ _ fun a ha ↦ (Finset.mem_Icc.mp (hsub ha)).2)
            (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
        exact ⟨hsub, by rw [← Finset.coe_max' (Finset.insert_nonempty _ _), hmax']; rfl⟩
    rw [himg, Finset.sum_image fun B₁ h₁ B₂ h₂ heq ↦ by
        simpa [Finset.erase_insert (fun hm ↦ hnot (Finset.mem_powerset.mp h₁ hm)),
          Finset.erase_insert (fun hm ↦ hnot (Finset.mem_powerset.mp h₂ hm))] using
          congrArg (Finset.erase · (k + 1)) heq,
      pairedMaxSeries_succ, ← sum_powerset_Ico_even_eq_qPochhammer, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    rw [Finset.sum_insert (fun hm ↦ hnot (Finset.mem_powerset.mp hB hm)), ← pow_add,
      show 2 * (k + 1) + 2 * ∑ a ∈ B, a = 2 * (k + 1 + ∑ a ∈ B, a) by omega]

private theorem X_pow_dvd_pairedMax_mul_distinctAltSum {R : Type*} [CommRing R] (d r : ℕ) :
    (PowerSeries.X : R⟦X⟧) ^ (3 * r + d) ∣
      pairedMaxSeries R r * distinctAltSumSeries R (r + d) := by
  cases r with
  | zero =>
    rw [pairedMaxSeries_zero, one_mul, Nat.mul_zero, zero_add, distinctAltSumSeries_eq]
    exact dvd_mul_right _ _
  | succ k =>
    rw [pairedMaxSeries_succ, distinctAltSumSeries_eq]
    have hpow : PowerSeries.X ^ (2 * (k + 1)) *
          TauCeti.qPochhammer (-(PowerSeries.X ^ 2 : R⟦X⟧)) (PowerSeries.X ^ 2) k *
          (PowerSeries.X ^ (k + 1 + d) * PowerSeries.invQPochSeries R 2 (by decide) (k + 1 + d : ℕ))
        = (PowerSeries.X : R⟦X⟧) ^ (3 * (k + 1) + d) *
          (TauCeti.qPochhammer (-(PowerSeries.X ^ 2 : R⟦X⟧)) (PowerSeries.X ^ 2) k *
            PowerSeries.invQPochSeries R 2 (by decide) (k + 1 + d : ℕ)) := by
      rw [show 3 * (k + 1) + d = 2 * (k + 1) + (k + 1 + d) by omega, pow_add]; ring
    change _ ∣ PowerSeries.X ^ (2 * (k + 1)) * _ *
      (PowerSeries.X ^ (k + 1 + d) * PowerSeries.invQPochSeries R 2 (by decide) (k + 1 + d : ℕ))
    rw [hpow]; exact dvd_mul_right _ _

private theorem map_invQPochSeries_int {R : Type*} [CommRing R] (k : ℕ) :
    PowerSeries.map (Int.castRingHom R) (PowerSeries.invQPochSeries ℤ 2 (by decide) (k : ℕ)) =
      PowerSeries.invQPochSeries R 2 (by decide) (k : ℕ) := by
  have h1 := congrArg (PowerSeries.map (Int.castRingHom R))
    (PowerSeries.qPochhammer_mul_invQPochSeries ℤ 2 (by decide) (Int.natCast_nonneg k))
  have h2 := PowerSeries.qPochhammer_mul_invQPochSeries R 2 (by decide) (Int.natCast_nonneg k)
  simp only [Int.toNat_natCast, map_mul, map_one, TauCeti.qPochhammer_def, map_prod, map_sub,
    map_pow, PowerSeries.map_X] at h1 h2
  exact cancel_left_of_const_one (by rw [map_prod]; exact Finset.prod_eq_one fun _ _ ↦ by simp)
    (h1.trans h2.symm)

/-- Coefficient formula for `rankMinusGF R d` as a finite convolution over `r ∈ range (n + 1)`. -/
theorem coeff_rankMinusGF_eq_sum (R : Type*) [CommRing R] (d n : ℕ) : (rankMinusGF R d).coeff n =
    ∑ r ∈ Finset.range (n + 1), (pairedMaxSeries R r * distinctAltSumSeries R (r + d)).coeff n := by
  classical
  rw [coeff_rankMinusGF]
  suffices hZ : (rankMinusCount d n : ℤ) = ∑ r ∈ Finset.range (n + 1),
        (pairedMaxSeries ℤ r * distinctAltSumSeries ℤ (r + d)).coeff n by
    have hc := congrArg (Int.cast (R := R)) hZ
    rw [Int.cast_natCast, Int.cast_sum] at hc; rw [hc]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hm : PowerSeries.map (Int.castRingHom R)
        (pairedMaxSeries ℤ r * distinctAltSumSeries ℤ (r + d)) =
        pairedMaxSeries R r * distinctAltSumSeries R (r + d) := by
      rw [map_mul, distinctAltSumSeries_eq, distinctAltSumSeries_eq, map_mul, map_pow,
        PowerSeries.map_X, map_invQPochSeries_int]; cases r <;> simp [TauCeti.qPochhammer_def]
    rw [← hm, PowerSeries.coeff_map, Int.coe_castRingHom]
  let S := (Finset.range (n + 1) ×ˢ
    (Finset.antidiagonal n ×ˢ ((Finset.Icc 1 n).powerset ×ˢ (Finset.Icc 1 n).powerset))).filter
    fun z ↦ z.2.2.1.max.getD 0 = z.1 ∧ 2 * ∑ a ∈ z.2.2.1, a = z.2.1.1 ∧
      ∑ u ∈ z.2.2.2, u = z.2.1.2 ∧ altSumList (z.2.2.2.sort (· ≥ ·)) = z.1 + d
  have hlhs : rankMinusCount d n = #S := by
    rw [rankMinusCount_def]; refine Finset.card_bij (fun p _ ↦ (pairingR p,
        (2 * ∑ a ∈ (pairedParts p).toFinset, a, ∑ u ∈ unpairedFinset p, u),
        (pairedParts p).toFinset, unpairedFinset p)) ?_ ?_ ?_
    · intro p hp; obtain ⟨_, hsp, hrank⟩ := Finset.mem_filter.mp hp
      have hs := (pairingRank_eq_neg_natCast_iff p).mp hrank
      have htot : 2 * ∑ a ∈ (pairedParts p).toFinset, a + ∑ u ∈ unpairedFinset p, u = n :=
        (simplyPairedEquiv n ⟨p, hsp⟩).2.2.2
      have hRle := two_mul_pairingR_le p
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_product.mpr ⟨Finset.mem_antidiagonal.mpr htot,
          Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr fun a (ha : a ∈ (pairedParts p).toFinset)
              ↦ Finset.mem_Icc.mpr ⟨pos_of_mem_pairedParts (Multiset.mem_toFinset.mp ha),
                (Finset.single_le_sum (s := (pairedParts p).toFinset) (f := fun x ↦ x)
                  (fun _ _ ↦ Nat.zero_le _) ha).trans (by omega)⟩,
            Finset.mem_powerset.mpr fun u (hu : u ∈ unpairedFinset p) ↦ Finset.mem_Icc.mpr
              ⟨pos_of_mem_unpairedFinset hu,
                (Finset.single_le_sum (s := unpairedFinset p) (f := fun x ↦ x)
                  (fun _ _ ↦ Nat.zero_le _) hu).trans (by omega)⟩⟩⟩⟩,
        (pairingR_eq_max_pairedParts p).symm, rfl, rfl,
        by dsimp only; rw [← unpairedPartsList_def, ← pairingS_def, hs]⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have hsp₁ := (Finset.mem_filter.mp hp₁).2.1; have hsp₂ := (Finset.mem_filter.mp hp₂).2.1
      have hA : (pairedParts p₁).toFinset = (pairedParts p₂).toFinset := congrArg (·.2.2.1) heq
      have hU : unpairedFinset p₁ = unpairedFinset p₂ := congrArg (·.2.2.2) heq
      exact congrArg Subtype.val ((simplyPairedEquiv n).injective (Subtype.ext (Prod.ext
        ((simplyPairedEquiv_apply_fst_fst n ⟨p₁, hsp₁⟩).trans
          (hA.trans (simplyPairedEquiv_apply_fst_fst n ⟨p₂, hsp₂⟩).symm))
        ((simplyPairedEquiv_apply_fst_snd n ⟨p₁, hsp₁⟩).trans
          (hU.trans (simplyPairedEquiv_apply_fst_snd n ⟨p₂, hsp₂⟩).symm)))))
    · intro z hz; obtain ⟨hprod, hAmax, hAsum, hUsum, halt⟩ := Finset.mem_filter.mp hz
      obtain ⟨_, hx, hApow, hUpow⟩ := by simpa only [Finset.mem_product] using hprod
      let au : {y : Finset ℕ × Finset ℕ //
          (∀ a ∈ y.1, 0 < a) ∧ (∀ u ∈ y.2, 0 < u) ∧ 2 * (∑ a ∈ y.1, a) + ∑ u ∈ y.2, u = n} :=
        ⟨(z.2.2.1, z.2.2.2), fun a ha ↦ (Finset.mem_Icc.mp (Finset.mem_powerset.mp hApow ha)).1,
          fun u hu ↦ (Finset.mem_Icc.mp (Finset.mem_powerset.mp hUpow hu)).1,
          by rw [hAsum, hUsum, Finset.mem_antidiagonal.mp hx]⟩
      let q := (simplyPairedEquiv n).symm au
      have hqA := pairedParts_toFinset_simplyPairedEquiv_symm n au
      have hqU := unpairedFinset_simplyPairedEquiv_symm n au
      have hqR : pairingR q.1 = z.1 := (pairingR_simplyPairedEquiv_symm n au).trans hAmax
      have hqS : pairingS q.1 = z.1 + d := (pairingS_simplyPairedEquiv_symm n au).trans halt
      refine ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2,
        (pairingRank_eq_neg_natCast_iff q.1).mpr (by rw [hqS, hqR])⟩, ?_⟩
      rcases z with ⟨r, ⟨x1, x2⟩, A, U⟩
      exact Prod.ext hqR (Prod.ext (Prod.ext (by dsimp only at hqA hAsum ⊢; rw [hqA, hAsum])
        (by dsimp only at hqU hUsum ⊢; rw [hqU, hUsum])) (Prod.ext hqA hqU))
  rw [hlhs, Finset.card_eq_sum_ones, Nat.cast_sum]; simp only [Nat.cast_one]; dsimp only [S]
  rw [Finset.sum_filter, Finset.sum_product]; refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [pairedMaxSeries_eq_sum_powerset r, PowerSeries.coeff_mul, Finset.sum_product]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxn : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
  let SA := (Finset.Icc 1 n).powerset.filter fun A ↦ A.max.getD 0 = r ∧ 2 * ∑ a ∈ A, a = x.1
  let SU := (Finset.Icc 1 n).powerset.filter
    fun U ↦ ∑ u ∈ U, u = x.2 ∧ altSumList (U.sort (· ≥ ·)) = r + d
  have hSA : (∑ A ∈ (Finset.Icc 1 r).powerset.filter (fun A ↦ A.max.getD 0 = r),
        (PowerSeries.X : ℤ⟦X⟧) ^ (2 * ∑ a ∈ A, a)).coeff x.1 = (#SA : ℤ) := by
    have hSA_eq : SA = ((Finset.Icc 1 r).powerset.filter fun A ↦ A.max.getD 0 = r).filter
        fun A ↦ 2 * ∑ a ∈ A, a = x.1 := by
      ext A; simp only [SA, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun ⟨hsub, hmax, hs⟩ ↦ ⟨⟨fun a ha ↦ ?_, hmax⟩, hs⟩,
        fun ⟨⟨hsub, hmax⟩, hs⟩ ↦ ⟨fun a ha ↦ Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp (hsub ha)).1, (Finset.mem_Icc.mp (hsub ha)).2.trans hrn⟩, hmax, hs⟩⟩
      have hmax' : A.max' ⟨a, ha⟩ = r := by rw [← Finset.coe_max' ⟨a, ha⟩] at hmax; exact hmax
      exact Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp (hsub ha)).1, (Finset.le_max' A a ha).trans_eq hmax'⟩
    rw [hSA_eq, Finset.card_eq_sum_ones, Nat.cast_sum, map_sum,
      Finset.sum_filter (s := (Finset.Icc 1 r).powerset.filter fun A ↦ A.max.getD 0 = r)]
    exact Finset.sum_congr rfl fun A _ ↦ by
      rw [PowerSeries.coeff_X_pow]; split_ifs <;> first | rfl | omega
  have hSU : (distinctAltSumSeries ℤ (r + d)).coeff x.2 = (#SU : ℤ) := by
    rw [coeff_distinctAltSumSeries_eq_card_posFinset]; congr 2
    ext U; simp only [SU, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun ⟨hsub, hs, halt⟩ ↦ ⟨fun u hu ↦ Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp (hsub hu)).1, (Finset.mem_Icc.mp (hsub hu)).2.trans (by omega)⟩,
        hs, halt⟩,
      fun ⟨hsub, hs, halt⟩ ↦ ⟨fun u hu ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hsub hu)).1,
        hs ▸ Finset.single_le_sum (f := fun y ↦ y) (fun _ _ ↦ Nat.zero_le _) hu⟩, hs, halt⟩⟩
  rw [hSA, hSU, ← Nat.cast_mul, ← Finset.card_product, Finset.card_eq_sum_ones, Nat.cast_sum,
    ← Finset.sum_filter]; simp only [Nat.cast_one]; congr 1; ext ⟨A, U⟩
  simp only [SA, SU, Finset.mem_product, Finset.mem_filter]; tauto

private theorem X_pow_dvd_rankMinusGF_sub_partialSum {R : Type*} [CommRing R] (d N : ℕ) :
    (PowerSeries.X : R⟦X⟧) ^ (N + 1) ∣ rankMinusGF R d -
        ∑ r ∈ Finset.range (N + 1), pairedMaxSeries R r * distinctAltSumSeries R (r + d) := by
  rw [PowerSeries.X_pow_dvd_iff]; intro k hk
  rw [map_sub, coeff_rankMinusGF_eq_sum R d k, map_sum, sub_eq_zero]
  refine Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ N + 1)) fun r _ hrk ↦ ?_
  have hkr : k < r := Nat.lt_of_succ_le (Nat.not_lt.mp (Finset.mem_range.not.mp hrk))
  exact PowerSeries.X_pow_dvd_iff.mp ((pow_dvd_pow PowerSeries.X
    (by omega : k + 1 ≤ 3 * r + d)).trans (X_pow_dvd_pairedMax_mul_distinctAltSum d r))
    k (Nat.lt_succ_self k)

section RankMinusTopology

open scoped PowerSeries.WithPiTopology

private theorem hasSum_of_coeff_zero_lt {R : Type*} [CommRing R] [TopologicalSpace R]
    {f : ℕ → R⟦X⟧} (hf : ∀ n r : ℕ, n < r → (f r).coeff n = 0) :
    HasSum f (PowerSeries.mk fun n ↦ ∑ r ∈ Finset.range (n + 1), (f r).coeff n) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro n; rw [PowerSeries.coeff_mk]
  exact hasSum_sum_of_ne_finset_zero fun r hr ↦
    hf n r (Nat.lt_of_succ_le (Nat.not_lt.mp (Finset.mem_range.not.mp hr)))

/-- Infinite-series representation `A_d(q) = ∑' r, a_r b_{r+d}` in `PowerSeries.WithPiTopology`. -/
theorem rankMinusGF_eq_tsum_pairedMaxSeries (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] (d : ℕ) :
    rankMinusGF R d = ∑' r : ℕ, pairedMaxSeries R r * distinctAltSumSeries R (r + d) := by
  have hzero : ∀ n r : ℕ, n < r →
      (pairedMaxSeries R r * distinctAltSumSeries R (r + d)).coeff n = 0 := fun n r hnr ↦
    PowerSeries.X_pow_dvd_iff.mp ((pow_dvd_pow PowerSeries.X (by omega : n + 1 ≤ 3 * r + d)).trans
      (X_pow_dvd_pairedMax_mul_distinctAltSum d r)) n (Nat.lt_succ_self n)
  rw [(hasSum_of_coeff_zero_lt hzero).tsum_eq]
  ext n; rw [PowerSeries.coeff_mk, coeff_rankMinusGF_eq_sum]

/-- Explicit `q`-series expansion for `A_d(q)` in `PowerSeries.WithPiTopology`:
`A_d(q) = X^d / (X^2; X^2)_d + ∑' r, X^{3(r+1)+d} (-X^2; X^2)_r / (X^2; X^2)_{r+1+d}`. -/
theorem rankMinusGF_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] (d : ℕ) :
    rankMinusGF R d = PowerSeries.X ^ d * PowerSeries.invQPochSeries R 2 (by decide) d +
        ∑' r : ℕ, PowerSeries.X ^ (3 * (r + 1) + d) *
          TauCeti.qPochhammer (-(PowerSeries.X ^ 2 : R⟦X⟧)) (PowerSeries.X ^ 2) r *
          PowerSeries.invQPochSeries R 2 (by decide) (r + 1 + d : ℕ) := by
  let g : ℕ → R⟦X⟧ := fun r ↦ PowerSeries.X ^ (3 * (r + 1) + d) *
    TauCeti.qPochhammer (-(PowerSeries.X ^ 2 : R⟦X⟧)) (PowerSeries.X ^ 2) r *
    PowerSeries.invQPochSeries R 2 (by decide) (r + 1 + d : ℕ)
  have hterm : ∀ r, pairedMaxSeries R (r + 1) * distinctAltSumSeries R (r + 1 + d) = g r := fun r ↦
    by dsimp only [g]; rw [pairedMaxSeries_succ, distinctAltSumSeries_eq,
      show 3 * (r + 1) + d = 2 * (r + 1) + (r + 1 + d) by omega, pow_add]; ring
  have hg_zero : ∀ n r : ℕ, n ≤ r → (g r).coeff n = 0 := fun n r hnr ↦ by
    rw [← hterm r]; exact PowerSeries.X_pow_dvd_iff.mp ((pow_dvd_pow PowerSeries.X
      (by omega : n + 1 ≤ 3 * (r + 1) + d)).trans
        (X_pow_dvd_pairedMax_mul_distinctAltSum d (r + 1))) n (Nat.lt_succ_self n)
  rw [show (∑' r : ℕ, g r) = PowerSeries.mk fun n ↦ ∑ r ∈ Finset.range (n + 1), (g r).coeff n from
    (hasSum_of_coeff_zero_lt fun n r h ↦ hg_zero n r h.le).tsum_eq]
  ext n; rw [coeff_rankMinusGF_eq_sum, map_add, PowerSeries.coeff_mk, Finset.sum_range_succ',
    pairedMaxSeries_zero, one_mul, zero_add, distinctAltSumSeries_eq, Finset.sum_range_succ,
    hg_zero n n le_rfl, add_zero, add_comm]
  congr 1; exact Finset.sum_congr rfl fun r _ ↦ by rw [hterm r]

end RankMinusTopology

/-! ### Consecutive Rank-Layer Recurrence (`A_{d+1}(q)` vs `A_d(q)`) -/

private theorem X_pow_mul_pairedMaxSeries_succ {R : Type*} [CommRing R] (r : ℕ) :
    (PowerSeries.X : R⟦X⟧) ^ 2 * (PowerSeries.X ^ (2 * (r + 1)) * pairedMaxSeries R (r + 1)) =
      pairedMaxSeries R (r + 2) - PowerSeries.X ^ 2 * pairedMaxSeries R (r + 1) := by
  rw [pairedMaxSeries_succ R r, pairedMaxSeries_succ R (r + 1), TauCeti.qPochhammer_succ,
    neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_add, show 2 + 2 * r = 2 * (r + 1) by omega,
    show 2 * (r + 1 + 1) = 2 + 2 * (r + 1) by omega, pow_add]; ring

/-- Auxiliary shifted generating series `S_d(q) = ∑_{r ≥ 0} X^{2r} a_r b_{r+d+1}`. -/
@[expose] noncomputable def rankMinusShiftGF (R : Type*) [CommRing R] (d : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ r ∈ Finset.range (n + 1),
    ((PowerSeries.X : R⟦X⟧) ^ (2 * r) *
      (pairedMaxSeries R r * distinctAltSumSeries R (r + (d + 1)))).coeff n

/-- Definitional unfolding of `rankMinusShiftGF`. -/
theorem rankMinusShiftGF_def (R : Type*) [CommRing R] (d : ℕ) :
    rankMinusShiftGF R d = PowerSeries.mk fun n ↦ ∑ r ∈ Finset.range (n + 1),
      ((PowerSeries.X : R⟦X⟧) ^ (2 * r) *
        (pairedMaxSeries R r * distinctAltSumSeries R (r + (d + 1)))).coeff n := rfl

private theorem X_pow_dvd_rankMinusShiftGF_sub_partialSum {R : Type*} [CommRing R] (d N : ℕ) :
    (PowerSeries.X : R⟦X⟧) ^ (N + 1) ∣ rankMinusShiftGF R d - ∑ r ∈ Finset.range (N + 1),
        (PowerSeries.X : R⟦X⟧) ^ (2 * r) *
          (pairedMaxSeries R r * distinctAltSumSeries R (r + (d + 1))) := by
  rw [PowerSeries.X_pow_dvd_iff]; intro k hk
  rw [map_sub, rankMinusShiftGF_def, PowerSeries.coeff_mk, map_sum, sub_eq_zero]
  refine Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ N + 1)) fun r _ hrk ↦ ?_
  have hkr : k < r := Nat.lt_of_succ_le (Nat.not_lt.mp (Finset.mem_range.not.mp hrk))
  exact PowerSeries.X_pow_dvd_iff.mp (dvd_mul_of_dvd_right ((pow_dvd_pow PowerSeries.X
    (by omega : k + 1 ≤ 3 * r + (d + 1))).trans (X_pow_dvd_pairedMax_mul_distinctAltSum (d + 1) r))
    _) k (Nat.lt_succ_self k)

/-- First-step identity `A_{d+1}(q) - X^{2d+2} S_d(q) = X A_d(q)`. -/
theorem rankMinusGF_succ_sub_shift (R : Type*) [CommRing R] (d : ℕ) :
    rankMinusGF R (d + 1) - (PowerSeries.X : R⟦X⟧) ^ (2 * d + 2) * rankMinusShiftGF R d =
      PowerSeries.X * rankMinusGF R d := by
  ext n; let P0 := ∑ r ∈ Finset.range (n + 1), pairedMaxSeries R r * distinctAltSumSeries R (r + d)
  let P1 := ∑ r ∈ Finset.range (n + 1), pairedMaxSeries R r * distinctAltSumSeries R (r + (d + 1))
  let PS := ∑ r ∈ Finset.range (n + 1),
    (PowerSeries.X : R⟦X⟧) ^ (2 * r) * (pairedMaxSeries R r * distinctAltSumSeries R (r + (d + 1)))
  have hfin : P1 - (PowerSeries.X : R⟦X⟧) ^ (2 * d + 2) * PS = PowerSeries.X * P0 := by
    dsimp only [P0, P1, PS]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hb := distinctAltSumSeries_succ_mul_one_sub (R := R) (r + d); rw [sub_mul, one_mul] at hb
    calc pairedMaxSeries R r * distinctAltSumSeries R (r + (d + 1)) -
          (PowerSeries.X : R⟦X⟧) ^ (2 * d + 2) *
            (PowerSeries.X ^ (2 * r) * (pairedMaxSeries R r * distinctAltSumSeries R (r + (d + 1))))
        = pairedMaxSeries R r * (distinctAltSumSeries R (r + d + 1) -
            PowerSeries.X ^ (2 * (r + d + 1)) * distinctAltSumSeries R (r + d + 1)) := by
            rw [show r + (d + 1) = r + d + 1 by omega,
              show 2 * (r + d + 1) = (2 * d + 2) + 2 * r by omega, pow_add]; ring
      _ = PowerSeries.X * (pairedMaxSeries R r * distinctAltSumSeries R (r + d)) := by rw [hb]; ring
  have htot : (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣
      (rankMinusGF R (d + 1) - PowerSeries.X ^ (2 * d + 2) * rankMinusShiftGF R d) -
        PowerSeries.X * rankMinusGF R d := by
    rw [show (rankMinusGF R (d + 1) -
          (PowerSeries.X : R⟦X⟧) ^ (2 * d + 2) * rankMinusShiftGF R d) -
        PowerSeries.X * rankMinusGF R d =
      (rankMinusGF R (d + 1) - P1) - PowerSeries.X ^ (2 * d + 2) * (rankMinusShiftGF R d - PS) -
        PowerSeries.X * (rankMinusGF R d - P0) +
        (P1 - PowerSeries.X ^ (2 * d + 2) * PS - PowerSeries.X * P0) by ring, hfin, sub_self,
      add_zero]
    exact dvd_sub (dvd_sub (X_pow_dvd_rankMinusGF_sub_partialSum (d + 1) n)
      (dvd_mul_of_dvd_right (X_pow_dvd_rankMinusShiftGF_sub_partialSum d n) _))
      (dvd_mul_of_dvd_right (X_pow_dvd_rankMinusGF_sub_partialSum d n) _)
  exact coeff_eq_of_X_pow_dvd_sub htot le_rfl

/-- Second-step identity `X^2 S_d(q) = A_d(q) - b_d - X^2 A_{d+1}(q) + X^2 b_{d+1}`. -/
theorem X_sq_mul_rankMinusShiftGF (R : Type*) [CommRing R] (d : ℕ) :
    (PowerSeries.X : R⟦X⟧) ^ 2 * rankMinusShiftGF R d =
      rankMinusGF R d - distinctAltSumSeries R d - PowerSeries.X ^ 2 * rankMinusGF R (d + 1) +
        PowerSeries.X ^ 2 * distinctAltSumSeries R (d + 1) := by
  ext n; let a := pairedMaxSeries R; let b := distinctAltSumSeries R
  let Ad := ∑ r ∈ Finset.range (n + 2), a r * b (r + d)
  let Ad1 := ∑ r ∈ Finset.range (n + 2), a r * b (r + (d + 1))
  let Sd := ∑ r ∈ Finset.range (n + 2), (PowerSeries.X : R⟦X⟧) ^ (2 * r) * (a r * b (r + (d + 1)))
  have hSd : (PowerSeries.X : R⟦X⟧) ^ 2 * Sd = PowerSeries.X ^ 2 * b (d + 1) +
      (∑ k ∈ Finset.range (n + 1), a (k + 2) * b (k + 2 + d)) -
      PowerSeries.X ^ 2 * ∑ k ∈ Finset.range (n + 1), a (k + 1) * b (k + 1 + (d + 1)) := by
    dsimp only [Sd]; rw [Finset.sum_range_succ', mul_add, pow_zero, one_mul,
      show a 0 * b (0 + (d + 1)) = b (d + 1) by simp [a], Finset.mul_sum, Finset.mul_sum,
      add_sub_assoc, ← Finset.sum_sub_distrib]
    have hterm : ∑ k ∈ Finset.range (n + 1), (PowerSeries.X : R⟦X⟧) ^ 2 *
          (PowerSeries.X ^ (2 * (k + 1)) * (a (k + 1) * b (k + 1 + (d + 1)))) =
        ∑ k ∈ Finset.range (n + 1), (a (k + 2) * b (k + 2 + d) -
          PowerSeries.X ^ 2 * (a (k + 1) * b (k + 1 + (d + 1)))) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have ha := X_pow_mul_pairedMaxSeries_succ (R := R) k; dsimp only [a]
      rw [show (PowerSeries.X : R⟦X⟧) ^ 2 * (PowerSeries.X ^ (2 * (k + 1)) *
            (pairedMaxSeries R (k + 1) * b (k + 1 + (d + 1)))) =
          (PowerSeries.X ^ 2 * (PowerSeries.X ^ (2 * (k + 1)) * pairedMaxSeries R (k + 1))) *
            b (k + 1 + (d + 1)) by ring, ha, show k + 1 + (d + 1) = k + 2 + d by omega]; ring
    rw [hterm, add_comm]
  have hAd : Ad + a (n + 2) * b (n + 2 + d) = b d + PowerSeries.X ^ 2 * b (d + 1) +
      ∑ k ∈ Finset.range (n + 1), a (k + 2) * b (k + 2 + d) := by
    dsimp only [Ad]; rw [← Finset.sum_range_succ _ (n + 2), Finset.sum_range_succ',
      Finset.sum_range_succ', show a 0 * b (0 + d) = b d by simp [a],
      show a 1 * b (0 + 1 + d) = PowerSeries.X ^ 2 * b (d + 1) by simp [a, add_comm 1 d]]; ring
  have hAd1 : Ad1 = b (d + 1) + ∑ k ∈ Finset.range (n + 1), a (k + 1) * b (k + 1 + (d + 1)) := by
    dsimp only [Ad1]
    rw [Finset.sum_range_succ', show a 0 * b (0 + (d + 1)) = b (d + 1) by simp [a], add_comm]
  have hfin : (PowerSeries.X : R⟦X⟧) ^ 2 * Sd -
      (Ad - b d - PowerSeries.X ^ 2 * Ad1 + PowerSeries.X ^ 2 * b (d + 1)) =
      a (n + 2) * b (n + 2 + d) := by
    rw [hSd, show Ad = b d + PowerSeries.X ^ 2 * b (d + 1) +
      (∑ k ∈ Finset.range (n + 1), a (k + 2) * b (k + 2 + d)) - a (n + 2) * b (n + 2 + d) by
      rw [← hAd]; ring, hAd1]; ring
  have htot : (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣ PowerSeries.X ^ 2 * rankMinusShiftGF R d -
      (rankMinusGF R d - b d - PowerSeries.X ^ 2 * rankMinusGF R (d + 1) +
        PowerSeries.X ^ 2 * b (d + 1)) := by
    rw [show PowerSeries.X ^ 2 * rankMinusShiftGF R d -
          (rankMinusGF R d - b d - PowerSeries.X ^ 2 * rankMinusGF R (d + 1) +
            PowerSeries.X ^ 2 * b (d + 1)) =
        PowerSeries.X ^ 2 * (rankMinusShiftGF R d - Sd) - (rankMinusGF R d - Ad) +
          PowerSeries.X ^ 2 * (rankMinusGF R (d + 1) - Ad1) +
          (PowerSeries.X ^ 2 * Sd -
            (Ad - b d - PowerSeries.X ^ 2 * Ad1 + PowerSeries.X ^ 2 * b (d + 1))) by ring, hfin]
    have hpow := pow_dvd_pow (PowerSeries.X : R⟦X⟧) (by omega : n + 1 ≤ n + 2)
    exact dvd_add (dvd_add (dvd_sub (dvd_mul_of_dvd_right (hpow.trans
        (X_pow_dvd_rankMinusShiftGF_sub_partialSum d (n + 1))) _)
      (hpow.trans (X_pow_dvd_rankMinusGF_sub_partialSum d (n + 1))))
      (dvd_mul_of_dvd_right (hpow.trans
        (X_pow_dvd_rankMinusGF_sub_partialSum (d + 1) (n + 1))) _))
      ((pow_dvd_pow PowerSeries.X (by omega : n + 1 ≤ 3 * (n + 2) + d)).trans
        (X_pow_dvd_pairedMax_mul_distinctAltSum d (n + 2)))
  exact coeff_eq_of_X_pow_dvd_sub htot le_rfl

/-- **Consecutive rank-layer recurrence**: over any commutative ring `R` and for every `d ≥ 0`,
`(1 + X^{2d+2}) A_{d+1}(q) = (X + X^{2d}) A_d(q) - X^{3d} / (X^2; X^2)_d +
X^{3d+3} / (X^2; X^2)_{d+1}`. -/
theorem rankMinusGF_recurrence (R : Type*) [CommRing R] (d : ℕ) :
    (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * d + 2)) * rankMinusGF R (d + 1) =
      (PowerSeries.X + PowerSeries.X ^ (2 * d)) * rankMinusGF R d -
        PowerSeries.X ^ (3 * d) * PowerSeries.invQPochSeries R 2 (by decide) d +
        PowerSeries.X ^ (3 * d + 3) * PowerSeries.invQPochSeries R 2 (by decide) (d + 1 : ℕ) := by
  have h1 := rankMinusGF_succ_sub_shift R d; have h2 := X_sq_mul_rankMinusShiftGF R d
  rw [show (PowerSeries.X : R⟦X⟧) ^ (2 * d + 2) * rankMinusShiftGF R d =
      PowerSeries.X ^ (2 * d) * (PowerSeries.X ^ 2 * rankMinusShiftGF R d) by
      rw [pow_add]; ring, h2] at h1
  calc (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * d + 2)) * rankMinusGF R (d + 1)
      = (rankMinusGF R (d + 1) - PowerSeries.X ^ (2 * d) *
          (rankMinusGF R d - distinctAltSumSeries R d - PowerSeries.X ^ 2 * rankMinusGF R (d + 1) +
            PowerSeries.X ^ 2 * distinctAltSumSeries R (d + 1))) +
          PowerSeries.X ^ (2 * d) * rankMinusGF R d - PowerSeries.X ^ (2 * d) *
            distinctAltSumSeries R d + PowerSeries.X ^ (2 * d + 2) * distinctAltSumSeries R (d + 1)
        := by rw [pow_add (PowerSeries.X : R⟦X⟧) (2 * d) 2]; ring
    _ = _ := by
        rw [h1, distinctAltSumSeries_eq R d, distinctAltSumSeries_eq R (d + 1), ← mul_assoc,
          ← mul_assoc, ← pow_add, ← pow_add, show 2 * d + d = 3 * d by omega,
          show 2 * d + 2 + (d + 1) = 3 * d + 3 by omega]; ring

/-! ### Relation Between `A_2(q)` and `M(q)` -/

/-- Layer recurrence at `d = 0`:
`(1 + X^2) A_1(q) = (1 + X) A_0(q) - 1 + X^3 / (1 - X^2)`. -/
theorem rankMinusGF_one_in_terms_of_zero (R : Type*) [CommRing R] :
    (1 + (PowerSeries.X : R⟦X⟧) ^ 2) * rankMinusGF R 1 =
      (1 + PowerSeries.X) * rankMinusGF R 0 - 1 +
        PowerSeries.X ^ 3 * Ring.inverse (1 - (PowerSeries.X : R⟦X⟧) ^ 2) := by
  have h := rankMinusGF_recurrence R 0
  simp only [Nat.mul_zero, zero_add, pow_zero, Nat.cast_zero, PowerSeries.invQPochSeries_zero,
    mul_one] at h; rw [invQPochSeries_two_one] at h; rw [h]; ring

/-- Layer recurrence at `d = 1`:
`(1 + X^4) A_2(q) = (X + X^2) A_1(q) - X^3 / (1 - X^2) + X^6 / ((1 - X^2)(1 - X^4))`. -/
theorem rankMinusGF_two_in_terms_of_one (R : Type*) [CommRing R] :
    (1 + (PowerSeries.X : R⟦X⟧) ^ 4) * rankMinusGF R 2 =
      (PowerSeries.X + PowerSeries.X ^ 2) * rankMinusGF R 1 -
        PowerSeries.X ^ 3 * Ring.inverse (1 - (PowerSeries.X : R⟦X⟧) ^ 2) +
        PowerSeries.X ^ 6 *
          Ring.inverse ((1 - (PowerSeries.X : R⟦X⟧) ^ 2) * (1 - PowerSeries.X ^ 4)) := by
  have h := rankMinusGF_recurrence R 1
  change (1 + (PowerSeries.X : R⟦X⟧) ^ 4) * rankMinusGF R 2 =
    (PowerSeries.X + PowerSeries.X ^ 2) * rankMinusGF R 1 -
      PowerSeries.X ^ 3 * PowerSeries.invQPochSeries R 2 (by decide) (1 : ℕ) +
      PowerSeries.X ^ 6 * PowerSeries.invQPochSeries R 2 (by decide) (2 : ℕ) at h
  rwa [invQPochSeries_two_one, invQPochSeries_two_two] at h

/-- Elimination of `A_1(q)` expressing `(1 + X^2)(1 + X^4) A_2(q)` in terms of `A_0(q)`. -/
theorem rankMinusGF_two_in_terms_of_zero (R : Type*) [CommRing R] :
    (1 + (PowerSeries.X : R⟦X⟧) ^ 2) * (1 + PowerSeries.X ^ 4) * rankMinusGF R 2 =
      PowerSeries.X * (1 + PowerSeries.X) ^ 2 * rankMinusGF R 0 -
        PowerSeries.X * (1 + PowerSeries.X) -
        PowerSeries.X ^ 3 * Ring.inverse (1 + (PowerSeries.X : R⟦X⟧)) +
        PowerSeries.X ^ 6 * Ring.inverse ((1 - (PowerSeries.X : R⟦X⟧) ^ 2) ^ 2) := by
  let u1 : R⟦X⟧ := 1 + PowerSeries.X; let u2 : R⟦X⟧ := 1 - PowerSeries.X ^ 2
  let u4 : R⟦X⟧ := 1 - PowerSeries.X ^ 4
  have hu24 : (u2 * u4).constantCoeff = 1 := by simp [u2, u4]
  apply cancel_left_of_const_one hu24
  have hA2 := congrArg ((1 + (PowerSeries.X : R⟦X⟧) ^ 2) * ·) (rankMinusGF_two_in_terms_of_one R)
  rw [← mul_assoc] at hA2
  have hi2 : u2 * Ring.inverse u2 = 1 := mul_ringInverse_of_const_one (by simp [u2])
  have hi24 : (u2 * u4) * Ring.inverse (u2 * u4) = 1 := mul_ringInverse_of_const_one hu24
  have hi1 : (u2 * u4) * Ring.inverse u1 = (1 - PowerSeries.X) * u4 := by
    calc (u2 * u4) * Ring.inverse u1
        = (1 - PowerSeries.X) * u4 * (u1 * Ring.inverse u1) := by dsimp only [u1, u2]; ring
      _ = (1 - PowerSeries.X) * u4 := by rw [mul_ringInverse_of_const_one (by simp [u1]), mul_one]
  have hi2sq : (u2 * u4) * Ring.inverse (u2 ^ 2) = 1 + PowerSeries.X ^ 2 := by
    calc (u2 * u4) * Ring.inverse (u2 ^ 2)
        = (1 + PowerSeries.X ^ 2) * (u2 ^ 2 * Ring.inverse (u2 ^ 2)) := by dsimp only [u2, u4]; ring
      _ = 1 + PowerSeries.X ^ 2 := by rw [mul_ringInverse_of_const_one (by simp [u2]), mul_one]
  rw [hA2]
  change (u2 * u4) * ((1 + PowerSeries.X ^ 2) * ((PowerSeries.X + PowerSeries.X ^ 2) *
      rankMinusGF R 1 - PowerSeries.X ^ 3 * Ring.inverse u2 +
      PowerSeries.X ^ 6 * Ring.inverse (u2 * u4))) =
    (u2 * u4) * (PowerSeries.X * (1 + PowerSeries.X) ^ 2 * rankMinusGF R 0 -
      PowerSeries.X * (1 + PowerSeries.X) - PowerSeries.X ^ 3 * Ring.inverse u1 +
      PowerSeries.X ^ 6 * Ring.inverse (u2 ^ 2))
  rw [show (1 + (PowerSeries.X : R⟦X⟧) ^ 2) * ((PowerSeries.X + PowerSeries.X ^ 2) *
        rankMinusGF R 1 - PowerSeries.X ^ 3 * Ring.inverse u2 +
        PowerSeries.X ^ 6 * Ring.inverse (u2 * u4)) =
      (PowerSeries.X + PowerSeries.X ^ 2) * ((1 + PowerSeries.X ^ 2) * rankMinusGF R 1) -
        (1 + PowerSeries.X ^ 2) * (PowerSeries.X ^ 3 * Ring.inverse u2) +
        (1 + PowerSeries.X ^ 2) * (PowerSeries.X ^ 6 * Ring.inverse (u2 * u4)) by ring,
    rankMinusGF_one_in_terms_of_zero R]
  calc (u2 * u4) * ((PowerSeries.X + PowerSeries.X ^ 2) * ((1 + PowerSeries.X) * rankMinusGF R 0 -
          1 + PowerSeries.X ^ 3 * Ring.inverse u2) -
        (1 + PowerSeries.X ^ 2) * (PowerSeries.X ^ 3 * Ring.inverse u2) +
        (1 + PowerSeries.X ^ 2) * (PowerSeries.X ^ 6 * Ring.inverse (u2 * u4)))
      = u4 * (PowerSeries.X + PowerSeries.X ^ 2) * ((1 + PowerSeries.X) * rankMinusGF R 0 - 1) *
            u2 + u4 * ((PowerSeries.X + PowerSeries.X ^ 2) * PowerSeries.X ^ 3 -
            (1 + PowerSeries.X ^ 2) * PowerSeries.X ^ 3) * (u2 * Ring.inverse u2) +
          (1 + PowerSeries.X ^ 2) * PowerSeries.X ^ 6 * ((u2 * u4) * Ring.inverse (u2 * u4)) := by
          ring
    _ = (u2 * u4) * (PowerSeries.X * (1 + PowerSeries.X) ^ 2 * rankMinusGF R 0 -
          PowerSeries.X * (1 + PowerSeries.X)) - PowerSeries.X ^ 3 * ((1 - PowerSeries.X) * u4) +
          PowerSeries.X ^ 6 * (1 + PowerSeries.X ^ 2) := by
          rw [hi2, hi24]; dsimp only [u2, u4]; ring
    _ = _ := by rw [← hi1, ← hi2sq]; ring

/-- Generating-function bridge `(1 + X) A_0(q) = 1 + (1 - X) M(q)` over any commutative
ring `R`. -/
theorem one_add_X_mul_rankMinusGF_zero (R : Type*) [CommRing R] :
    (1 + (PowerSeries.X : R⟦X⟧)) * rankMinusGF R 0 =
      1 + (1 - PowerSeries.X) * negRankSimplyPairedGF R := by
  suffices hZ : (1 + (PowerSeries.X : ℤ⟦X⟧)) * rankMinusGF ℤ 0 =
      1 + (1 - PowerSeries.X) * negRankSimplyPairedGF ℤ by
    simpa only [map_add, map_sub, map_mul, map_one, PowerSeries.map_X, map_rankMinusGF,
      map_negRankSimplyPairedGF] using congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  suffices htwo : 2 * ((1 + (PowerSeries.X : ℤ⟦X⟧)) * rankMinusGF ℤ 0) =
      2 * (1 + (1 - PowerSeries.X) * negRankSimplyPairedGF ℤ) by
    ext n; have hc := congrArg (PowerSeries.coeff n) htwo
    rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hc
    exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hc
  let _ : TopologicalSpace ℤ := ⊥; have _ : DiscreteTopology ℤ := ⟨rfl⟩
  let g : ℕ → ℤ⟦X⟧ := fun t ↦ TauCeti.qPochhammer (-1 : ℤ⟦X⟧) (PowerSeries.X ^ 2) t *
    PowerSeries.invQPochSeries ℤ 2 (by decide) t * ((PowerSeries.X : ℤ⟦X⟧) ^ 3) ^ t
  let h : ℕ → ℤ⟦X⟧ := fun r ↦ PowerSeries.X ^ (3 * (r + 1)) *
    TauCeti.qPochhammer (-(PowerSeries.X ^ 2 : ℤ⟦X⟧)) (PowerSeries.X ^ 2) r *
    PowerSeries.invQPochSeries ℤ 2 (by decide) (r + 1 : ℕ)
  have hg0 : ∀ m t : ℕ, m < t → (g t).coeff m = 0 := fun m t hmt ↦ PowerSeries.X_pow_dvd_iff.mp
    (dvd_mul_of_dvd_right ((pow_dvd_pow PowerSeries.X (by omega : m + 1 ≤ 3 * t)).trans
      (by rw [← pow_mul])) _) m (Nat.lt_succ_self m)
  have hh0 : ∀ m r : ℕ, m < r → (h r).coeff m = 0 := fun m r hmr ↦ PowerSeries.X_pow_dvd_iff.mp
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (pow_dvd_pow PowerSeries.X (by omega : m + 1 ≤ 3 * (r + 1))) _) _) m (Nat.lt_succ_self m)
  have h2h0 : ∀ m r : ℕ, m < r → (2 * h r).coeff m = 0 := fun m r hmr ↦ by
    rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
      PowerSeries.coeff_C_mul, hh0 m r hmr, mul_zero]
  have hA0 := rankMinusGF_eq_tsum ℤ 0
  simp only [pow_zero, Nat.cast_zero, PowerSeries.invQPochSeries_zero, one_mul, add_zero] at hA0
  open scoped PowerSeries.WithPiTopology in
  have hg_sum : (∑' t : ℕ, g t) = 2 * rankMinusGF ℤ 0 - 1 := by
    have hts2 : (∑' r : ℕ, 2 * h r) = 2 * ∑' r : ℕ, h r := by
      rw [(hasSum_of_coeff_zero_lt h2h0).tsum_eq, (hasSum_of_coeff_zero_lt hh0).tsum_eq]; ext m
      rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [PowerSeries.coeff_C_mul]
    rw [(hasSum_of_coeff_zero_lt hg0).summable.tsum_eq_zero_add]
    have hg_z : g 0 = 1 := by
      dsimp only [g]; rw [TauCeti.qPochhammer_zero, Nat.cast_zero, PowerSeries.invQPochSeries_zero,
        pow_zero, mul_one, mul_one]
    have hg_s : (fun r ↦ g (r + 1)) = fun r ↦ 2 * h r := by
      funext r; dsimp only [g, h]
      rw [qPochhammer_neg_one_eq_two_mul _ (by omega : 1 ≤ r + 1), Nat.add_sub_cancel, ← pow_mul]
      ring
    rw [hg_z, hg_s, hts2, eq_sub_of_add_eq' hA0.symm]; ring
  open scoped PowerSeries.WithPiTopology in
  have hqb := qBinomial_powerSeries_identity (-1 : ℤ⟦X⟧)
    (dvd_pow_self (PowerSeries.X : ℤ⟦X⟧) (by decide : 3 ≠ 0))
  open scoped PowerSeries.WithPiTopology in
  have hL : (∏' j : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * j + 1))) = (1 - PowerSeries.X) *
      ∏' j : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ 3 * (PowerSeries.X ^ 2) ^ j) := by
    have hm : Multipliable fun j : ℕ ↦
        (1 - (PowerSeries.X : ℤ⟦X⟧) ^ 3 * (PowerSeries.X ^ 2) ^ j) :=
      PowerSeries.multipliable_one_sub_mul_pow _ (by simp)
    have ht : (fun j : ℕ ↦ (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (j + 1) + 1))) =
        fun j : ℕ ↦ (1 - (PowerSeries.X : ℤ⟦X⟧) ^ 3 * (PowerSeries.X ^ 2) ^ j) :=
      funext fun j ↦ by rw [← pow_mul, ← pow_add, show 2 * (j + 1) + 1 = 3 + 2 * j by omega]
    rw [tprod_eq_zero_mul' (ht ▸ hm), mul_zero, zero_add, pow_one, ht]
  open scoped PowerSeries.WithPiTopology in
  have hR : Nat.Partition.oddDistinctsSeries ℤ = (1 + PowerSeries.X) *
      ∏' j : ℕ, (1 - (-1 : ℤ⟦X⟧) * PowerSeries.X ^ 3 * (PowerSeries.X ^ 2) ^ j) := by
    have hm : Multipliable fun j : ℕ ↦
        (1 - (-1 : ℤ⟦X⟧) * PowerSeries.X ^ 3 * (PowerSeries.X ^ 2) ^ j) :=
      PowerSeries.multipliable_one_sub_mul_pow _ (by simp)
    have ht : (fun j : ℕ ↦ (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * (j + 1) + 1))) =
        fun j : ℕ ↦ (1 - (-1 : ℤ⟦X⟧) * PowerSeries.X ^ 3 * (PowerSeries.X ^ 2) ^ j) :=
      funext fun j ↦ by
        rw [neg_one_mul, neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_add,
          show 2 * (j + 1) + 1 = 3 + 2 * j by omega]
    rw [Nat.Partition.oddDistinctsSeries_eq_tprod, tprod_eq_zero_mul' (ht ▸ hm),
      mul_zero, zero_add, pow_one, ht]
  open scoped PowerSeries.WithPiTopology in
  have hmul := congrArg (Nat.Partition.oddsSeries ℤ * (1 - PowerSeries.X) *
    (1 + PowerSeries.X) * ·) hqb
  have h_assoc : ∀ P3 S Q3 : ℤ⟦X⟧,
      (∏' j : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * j + 1))) = (1 - PowerSeries.X) * P3 →
      Nat.Partition.oddDistinctsSeries ℤ = (1 + PowerSeries.X) * Q3 →
      S = 2 * rankMinusGF ℤ 0 - 1 →
      Nat.Partition.oddsSeries ℤ * (1 - PowerSeries.X) * (1 + PowerSeries.X) * (P3 * S) =
        Nat.Partition.oddsSeries ℤ * (1 - PowerSeries.X) * (1 + PowerSeries.X) * Q3 →
      (1 + (PowerSeries.X : ℤ⟦X⟧)) * (2 * rankMinusGF ℤ 0 - 1) =
        (1 - PowerSeries.X) * (1 + 2 * negRankSimplyPairedGF ℤ) := by
    intro P3 S Q3 hL' hR' hS' hm'
    have hP := Nat.Partition.oddsSeries_mul_tprod_one_sub_odd ℤ
    calc (1 + (PowerSeries.X : ℤ⟦X⟧)) * (2 * rankMinusGF ℤ 0 - 1)
        = (Nat.Partition.oddsSeries ℤ * ((1 - PowerSeries.X) * P3)) *
            (1 + PowerSeries.X) * S := by rw [← hL', hP, one_mul, hS']
      _ = Nat.Partition.oddsSeries ℤ * (1 - PowerSeries.X) * (1 + PowerSeries.X) *
            (P3 * S) := by ring
      _ = Nat.Partition.oddsSeries ℤ * (1 - PowerSeries.X) * (1 + PowerSeries.X) * Q3 := hm'
      _ = (1 - PowerSeries.X) * (Nat.Partition.oddDistinctsSeries ℤ *
            Nat.Partition.oddsSeries ℤ) := by rw [hR']; ring
      _ = (1 - PowerSeries.X) * (1 + 2 * negRankSimplyPairedGF ℤ) := by
          rw [← Nat.Partition.oddOverpartitionSeries_eq_oddDistinctsSeries_mul_oddsSeries,
            one_add_two_mul_negRankSimplyPairedGF_eq_oddOverpartitionSeries]
  have h1 := h_assoc _ _ _ hL hR hg_sum hmul
  calc 2 * ((1 + (PowerSeries.X : ℤ⟦X⟧)) * rankMinusGF ℤ 0)
      = (1 + PowerSeries.X) * (2 * rankMinusGF ℤ 0 - 1) + (1 + PowerSeries.X) := by ring
    _ = (1 - PowerSeries.X) * (1 + 2 * negRankSimplyPairedGF ℤ) + (1 + PowerSeries.X) := by
        rw [h1]
    _ = 2 * (1 + (1 - PowerSeries.X) * negRankSimplyPairedGF ℤ) := by ring

/-- Explicit `Ring.inverse` formula `A_0(q) = (1 + (1 - X) M(q)) / (1 + X)`. -/
theorem rankMinusGF_zero_eq_ringInverse (R : Type*) [CommRing R] :
    rankMinusGF R 0 = (1 + (1 - PowerSeries.X) * negRankSimplyPairedGF R) *
        Ring.inverse (1 + (PowerSeries.X : R⟦X⟧)) := by
  have h := congrArg (· * Ring.inverse (1 + (PowerSeries.X : R⟦X⟧)))
    (one_add_X_mul_rankMinusGF_zero R)
  rwa [mul_right_comm, mul_ringInverse_of_const_one (by simp), one_mul] at h

/-- **Exact generating-series relation between `A_2(q)` and `M(q)`**:
`(1 + X^2)(1 + X^4) A_2(q) = X (1 - X^2) M(q) - X^3 / (1 + X) + X^6 / (1 - X^2)^2`. -/
theorem rankMinusGF_two_relation (R : Type*) [CommRing R] :
    (1 + (PowerSeries.X : R⟦X⟧) ^ 2) * (1 + PowerSeries.X ^ 4) * rankMinusGF R 2 =
      PowerSeries.X * (1 - PowerSeries.X ^ 2) * negRankSimplyPairedGF R -
        PowerSeries.X ^ 3 * Ring.inverse (1 + (PowerSeries.X : R⟦X⟧)) +
        PowerSeries.X ^ 6 * Ring.inverse ((1 - (PowerSeries.X : R⟦X⟧) ^ 2) ^ 2) := by
  rw [rankMinusGF_two_in_terms_of_zero R,
    show PowerSeries.X * (1 + (PowerSeries.X : R⟦X⟧)) ^ 2 * rankMinusGF R 0 =
      PowerSeries.X * (1 + PowerSeries.X) * ((1 + PowerSeries.X) * rankMinusGF R 0) by ring,
    one_add_X_mul_rankMinusGF_zero R]; ring

/-! ### Square-Switch Indicator `χ(m)` and Parity of `M(m)` -/

/-- Predicate that `m` is of the form `2 ^ α * u ^ 2` for some `α ≥ 0` and positive odd `u`. -/
@[expose] def IsTwoPowMulOddSq (m : ℕ) : Prop := ∃ α u : ℕ, 0 < u ∧ Odd u ∧ m = 2 ^ α * u ^ 2

/-- Definitional unfolding of `IsTwoPowMulOddSq`. -/
theorem isTwoPowMulOddSq_def (m : ℕ) :
    IsTwoPowMulOddSq m ↔ ∃ α u : ℕ, 0 < u ∧ Odd u ∧ m = 2 ^ α * u ^ 2 := Iff.rfl

private theorem ordCompl_two_of_odd {v : ℕ} (hv : Odd v) : ordCompl[2] v = v := by
  have hfac : v.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by obtain ⟨k, rfl⟩ := hv; omega)
  change v / 2 ^ (v.factorization 2) = v; rw [hfac, pow_zero, Nat.div_one]

/-- `IsTwoPowMulOddSq m` holds if and only if `m ≠ 0` and `ordCompl[2] m` is a square. -/
theorem isTwoPowMulOddSq_iff_ordCompl {m : ℕ} : IsTwoPowMulOddSq m ↔
    m ≠ 0 ∧ IsSquare (ordCompl[2] m) := by
  rw [isTwoPowMulOddSq_def]; constructor
  · rintro ⟨α, u, hupos, hodd, rfl⟩
    have hm0 : 2 ^ α * u ^ 2 ≠ 0 := (Nat.mul_pos (Nat.two_pow_pos α) (pow_pos hupos 2)).ne'
    rw [Nat.ordCompl_self_pow_mul (u ^ 2) α Nat.prime_two, ordCompl_two_of_odd hodd.pow]
    exact ⟨hm0, ⟨u, sq u⟩⟩
  · rintro ⟨hm0, u, hu⟩
    have hv_ndvd : ¬ 2 ∣ ordCompl[2] m := Nat.not_dvd_ordCompl Nat.prime_two hm0
    have hv_odd : Odd (ordCompl[2] m) := Nat.odd_iff.mpr (by omega)
    have hupos : 0 < u := by
      by_contra! hu0; rw [Nat.le_zero.mp hu0, zero_mul] at hu; exact (Nat.ordCompl_pos 2 hm0).ne' hu
    refine ⟨m.factorization 2, u, hupos, (Nat.odd_mul.mp (hu ▸ hv_odd)).1, ?_⟩
    calc m = ordProj[2] m * ordCompl[2] m := (Nat.ordProj_mul_ordCompl_eq_self m 2).symm
      _ = 2 ^ m.factorization 2 * u ^ 2 := by rw [hu, sq]

/-- Constructive decidability of `IsTwoPowMulOddSq`. -/
instance instDecidableIsTwoPowMulOddSq (m : ℕ) : Decidable (IsTwoPowMulOddSq m) :=
  decidable_of_iff (m ≠ 0 ∧ (ordCompl[2] m).sqrt * (ordCompl[2] m).sqrt = ordCompl[2] m) <| by
    rw [isTwoPowMulOddSq_iff_ordCompl, IsSquare]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ ⟨_, h.symm⟩, fun ⟨u, hu⟩ ↦ by rw [hu, Nat.sqrt_eq]⟩

/-- The square-switch indicator `χ(m)`, equal to `1` if `m = 2 ^ α * u ^ 2` for some `α ≥ 0` and
positive odd `u`, and `0` otherwise. -/
@[expose] def squareSwitchChi (m : ℕ) : ℕ := if IsTwoPowMulOddSq m then 1 else 0

/-- Definitional unfolding of `squareSwitchChi`. -/
theorem squareSwitchChi_def (m : ℕ) : squareSwitchChi m = if IsTwoPowMulOddSq m then 1 else 0 := rfl

@[simp, grind =] theorem squareSwitchChi_zero : squareSwitchChi 0 = 0 := by
  rw [squareSwitchChi_def, ite_eq_right]
  rintro ⟨α, u, hupos, _, h0⟩; exact (Nat.mul_pos (Nat.two_pow_pos α) (pow_pos hupos 2)).ne' h0.symm

/-- `squareSwitchChi m ≤ 1` for every `m : ℕ`. -/
theorem squareSwitchChi_le_one (m : ℕ) : squareSwitchChi m ≤ 1 := by
  rw [squareSwitchChi_def]; split_ifs <;> omega

@[simp] theorem squareSwitchChi_mod_two (m : ℕ) : squareSwitchChi m % 2 = squareSwitchChi m := by
  rw [squareSwitchChi_def]; split_ifs <;> rfl

/-- `squareSwitchChi m = 1` iff `m ≠ 0` and `IsSquare (ordCompl[2] m)`. -/
theorem squareSwitchChi_eq_one_iff_ordCompl {m : ℕ} :
    squareSwitchChi m = 1 ↔ m ≠ 0 ∧ IsSquare (ordCompl[2] m) := by
  rw [squareSwitchChi_def, ← isTwoPowMulOddSq_iff_ordCompl]; split_ifs with h <;> simp [h]

/-- For `m ≥ 1`, `squareSwitchChi m = 1` iff `IsSquare (ordCompl[2] m)`. -/
theorem squareSwitchChi_of_pos_eq_one_iff {m : ℕ} (hm : 0 < m) :
    squareSwitchChi m = 1 ↔ IsSquare (ordCompl[2] m) := by
  rw [squareSwitchChi_eq_one_iff_ordCompl, and_iff_right hm.ne']

/-- For odd `m`, `squareSwitchChi m` coincides with the ordinary perfect-square indicator. -/
theorem squareSwitchChi_of_odd {m : ℕ} (hm : Odd m) : squareSwitchChi m = 1 ↔ IsSquare m := by
  rw [squareSwitchChi_of_pos_eq_one_iff (by obtain ⟨k, rfl⟩ := hm; omega), ordCompl_two_of_odd hm]

/-- Ordinary generating series `∑_{m ≥ 1} d_{\mathrm{odd}}(m) X^m ∈ R⟦X⟧` of odd-divisor counts. -/
@[expose] noncomputable def oddDivisorsGF (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun m ↦ (oddDivisorsCount m : R)

/-- Definitional unfolding of `oddDivisorsGF`. -/
theorem oddDivisorsGF_def (R : Type*) [CommRing R] :
    oddDivisorsGF R = PowerSeries.mk fun m ↦ (oddDivisorsCount m : R) := rfl

@[simp, grind =] theorem coeff_oddDivisorsGF (R : Type*) [CommRing R] (m : ℕ) :
    (oddDivisorsGF R).coeff m = (oddDivisorsCount m : R) := PowerSeries.coeff_mk m _

@[simp] theorem map_oddDivisorsGF {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (oddDivisorsGF R) = oddDivisorsGF S := by ext m; simp

private theorem one_sub_mul_sum_range_pow {A : Type*} [CommRing A] (u : A) (m : ℕ) :
    (1 - u) * ∑ k ∈ Finset.range m, u ^ k = 1 - u ^ m := by
  induction m with | zero => simp | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ']; ring

private theorem X_pow_dvd_oddGeomTerm_sub_sum {R : Type*} [CommRing R] (j m : ℕ) :
    (PowerSeries.X : R⟦X⟧) ^ (m + 1) ∣
      PowerSeries.X ^ (2 * j + 1) * Ring.inverse (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * j + 1)) -
        ∑ k ∈ Finset.range (m + 1), PowerSeries.X ^ ((k + 1) * (2 * j + 1)) := by
  have hu : (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * j + 1)).constantCoeff = 1 := by simp
  have hsum : (∑ k ∈ Finset.range (m + 1), (PowerSeries.X : R⟦X⟧) ^ ((k + 1) * (2 * j + 1))) =
      PowerSeries.X ^ (2 * j + 1) *
        ∑ k ∈ Finset.range (m + 1), ((PowerSeries.X : R⟦X⟧) ^ (2 * j + 1)) ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← pow_mul, ← pow_add, show (2 * j + 1) + (2 * j + 1) * k = (k + 1) * (2 * j + 1) by ring]
  have hmul : (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * j + 1)) *
        (PowerSeries.X ^ (2 * j + 1) * Ring.inverse (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * j + 1)) -
          ∑ k ∈ Finset.range (m + 1), PowerSeries.X ^ ((k + 1) * (2 * j + 1))) =
      PowerSeries.X ^ (2 * j + 1) * ((PowerSeries.X : R⟦X⟧) ^ (2 * j + 1)) ^ (m + 1) := by
    rw [mul_sub, mul_left_comm _ (PowerSeries.X ^ (2 * j + 1)), mul_ringInverse_of_const_one hu,
      mul_one, hsum, mul_left_comm, one_sub_mul_sum_range_pow]; ring
  have hdvd : (PowerSeries.X : R⟦X⟧) ^ (m + 1) ∣
      PowerSeries.X ^ (2 * j + 1) * ((PowerSeries.X : R⟦X⟧) ^ (2 * j + 1)) ^ (m + 1) := by
    rw [← pow_mul]; exact dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X (by nlinarith)) _
  have hinv := dvd_mul_of_dvd_right hdvd (Ring.inverse (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * j + 1)))
  rwa [← hmul, ← mul_assoc, mul_comm (Ring.inverse _), mul_ringInverse_of_const_one hu,
    one_mul] at hinv

private theorem coeff_sum_oddGeomTerm_eq_oddDivisorsCount {R : Type*} [CommRing R] (m : ℕ) :
    (∑ j ∈ Finset.range m, (PowerSeries.X : R⟦X⟧) ^ (2 * j + 1) *
        Ring.inverse (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * j + 1))).coeff m =
      (oddDivisorsCount m : R) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm; · simp
  rw [map_sum]
  have hstep : ∀ j ∈ Finset.range m, ((PowerSeries.X : R⟦X⟧) ^ (2 * j + 1) *
        Ring.inverse (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * j + 1))).coeff m =
      ∑ k ∈ Finset.range (m + 1), if (k + 1) * (2 * j + 1) = m then (1 : R) else 0 := fun j _ ↦ by
    rw [coeff_eq_of_X_pow_dvd_sub (X_pow_dvd_oddGeomTerm_sub_sum j m) le_rfl, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [PowerSeries.coeff_X_pow]; split_ifs <;> first | rfl | omega
  rw [Finset.sum_congr rfl hstep, oddDivisorsCount_def, Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [Nat.cast_one]
  suffices hnat : (∑ j ∈ Finset.range m, ∑ k ∈ Finset.range (m + 1),
      if (k + 1) * (2 * j + 1) = m then 1 else 0) = ∑ _d ∈ m.divisors.filter Odd, 1 by
    simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using
      congrArg (Nat.cast (R := R)) hnat
  rw [show (∑ j ∈ Finset.range m, ∑ k ∈ Finset.range (m + 1),
      if (k + 1) * (2 * j + 1) = m then 1 else 0) =
      ∑ x ∈ (Finset.range m ×ˢ Finset.range (m + 1)).filter
        (fun x ↦ (x.2 + 1) * (2 * x.1 + 1) = m), 1 by rw [← Finset.sum_product']; simp]
  refine Finset.sum_nbij' (fun x ↦ 2 * x.1 + 1) (fun d ↦ ((d - 1) / 2, m / d - 1))
    ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx ⊢
    exact ⟨Nat.mem_divisors.mpr ⟨⟨x.2 + 1, by rw [mul_comm]; exact hx.2.symm⟩, hm.ne'⟩, ⟨x.1, rfl⟩⟩
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_product, Finset.mem_range] at hd ⊢
    have hdpos := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr hd.1)
    have hdle := Nat.divisor_le (Nat.mem_divisors.mpr hd.1)
    have hqpos := Nat.div_pos hdle hdpos; have hqle := Nat.div_le_self m d
    obtain ⟨j, rfl⟩ := hd.2; refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [show 2 * ((2 * j + 1 - 1) / 2) + 1 = 2 * j + 1 by omega,
      show m / (2 * j + 1) - 1 + 1 = m / (2 * j + 1) by omega, mul_comm]
    exact Nat.mul_div_cancel' hd.1.1
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
    have hdiv : m / (2 * x.1 + 1) = x.2 + 1 := by rw [← hx.2, Nat.mul_div_cancel _ (by omega)]
    ext <;> dsimp <;> omega
  · intro d hd; simp only [Finset.mem_filter] at hd; obtain ⟨j, rfl⟩ := hd.2; omega

section OddDivisorsGFTopology

open scoped PowerSeries.WithPiTopology

/-- Lambert-series representation `oddDivisorsGF R = ∑' j, X^{2j+1} / (1 - X^{2j+1})` in
`PowerSeries.WithPiTopology`. -/
theorem oddDivisorsGF_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    oddDivisorsGF R = ∑' j : ℕ, PowerSeries.X ^ (2 * j + 1) *
        Ring.inverse (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * j + 1)) := by
  let g : ℕ → R⟦X⟧ := fun j ↦
    PowerSeries.X ^ (2 * j + 1) * Ring.inverse (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * j + 1))
  have hzero : ∀ m j : ℕ, m ≤ j → (g j).coeff m = 0 := fun m j hmj ↦
    PowerSeries.X_pow_dvd_iff.mp (dvd_mul_of_dvd_left
      (pow_dvd_pow PowerSeries.X (by omega : m + 1 ≤ 2 * j + 1)) _) m (Nat.lt_succ_self m)
  rw [(hasSum_of_coeff_zero_lt fun m j h ↦ hzero m j h.le).tsum_eq]
  ext m; rw [coeff_oddDivisorsGF, PowerSeries.coeff_mk, Finset.sum_range_succ, hzero m m le_rfl,
    add_zero, ← map_sum, coeff_sum_oddGeomTerm_eq_oddDivisorsCount]

end OddDivisorsGFTopology

private theorem prod_one_add_two_mul_of_four_eq_zero {A : Type*} [CommRing A] (h4 : (4 : A) = 0)
    {ι : Type*} (s : Finset ι) (f : ι → A) :
    ∏ i ∈ s, (1 + 2 * f i) = 1 + 2 * ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with | empty => simp | @insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, ih]
    calc (1 + 2 * f x) * (1 + 2 * ∑ i ∈ t, f i)
        = 1 + 2 * (f x + ∑ i ∈ t, f i) + (4 : A) * (f x * ∑ i ∈ t, f i) := by ring
      _ = 1 + 2 * (f x + ∑ i ∈ t, f i) := by rw [h4, zero_mul, add_zero]

/-- Modulo-`4` generating-series congruence:
`1 + 2 M(q) = 1 + 2 ∑_{m ≥ 1} d_{\mathrm{odd}}(m) X^m` in `(ZMod 4)⟦X⟧`. -/
theorem one_add_two_mul_negRankSimplyPairedGF_zmod_four :
    1 + 2 * negRankSimplyPairedGF (ZMod 4) = 1 + 2 * oddDivisorsGF (ZMod 4) := by
  rw [one_add_two_mul_negRankSimplyPairedGF_eq_oddOverpartitionSeries (ZMod 4)]
  let _ : TopologicalSpace (ZMod 4) := ⊥; have _ : DiscreteTopology (ZMod 4) := ⟨rfl⟩
  open scoped PowerSeries.WithPiTopology in
  have hp := Nat.Partition.hasProd_oddOverpartitionSeries (ZMod 4)
  let g : ℕ → (ZMod 4)⟦X⟧ := fun j ↦
    PowerSeries.X ^ (2 * j + 1) * Ring.inverse (1 - (PowerSeries.X : (ZMod 4)⟦X⟧) ^ (2 * j + 1))
  have hfac : ∀ j : ℕ, (1 + (PowerSeries.X : (ZMod 4)⟦X⟧) ^ (2 * j + 1)) *
      Ring.inverse (1 - (PowerSeries.X : (ZMod 4)⟦X⟧) ^ (2 * j + 1)) = 1 + 2 * g j := fun j ↦ by
    have hu : (1 - (PowerSeries.X : (ZMod 4)⟦X⟧) ^ (2 * j + 1)).constantCoeff = 1 := by simp
    calc (1 + (PowerSeries.X : (ZMod 4)⟦X⟧) ^ (2 * j + 1)) *
          Ring.inverse (1 - PowerSeries.X ^ (2 * j + 1))
        = (1 - PowerSeries.X ^ (2 * j + 1)) * Ring.inverse (1 - PowerSeries.X ^ (2 * j + 1)) +
            2 * g j := by dsimp only [g]; ring
      _ = 1 + 2 * g j := by rw [mul_ringInverse_of_const_one hu]
  have h4 : (4 : (ZMod 4)⟦X⟧) = 0 := by
    rw [show (4 : (ZMod 4)⟦X⟧) = PowerSeries.C (4 : ZMod 4) from (map_ofNat PowerSeries.C 4).symm,
      show (4 : ZMod 4) = 0 by decide, map_zero]
  ext m; open scoped PowerSeries.WithPiTopology in
  have hev : ∀ᶠ s : Finset ℕ in Filter.atTop, (∏ j ∈ s, (1 + 2 * g j)).coeff m =
      (Nat.Partition.oddOverpartitionSeries (ZMod 4)).coeff m := by
    rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at hp
    have hm := hp m; rw [nhds_discrete, Filter.tendsto_pure] at hm
    exact hm.mono fun s hs ↦ by simp_rw [← hfac]; exact hs
  obtain ⟨s, hs_prod, hs_sub⟩ :=
    (hev.and (Filter.eventually_atTop.mpr ⟨Finset.range m, fun _ hs ↦ hs⟩)).exists
  rw [← hs_prod, prod_one_add_two_mul_of_four_eq_zero h4 s g]
  have hsum_eq : (∑ j ∈ s, g j).coeff m = (oddDivisorsGF (ZMod 4)).coeff m := by
    rw [coeff_oddDivisorsGF, ← coeff_sum_oddGeomTerm_eq_oddDivisorsCount, map_sum, map_sum]
    symm; refine Finset.sum_subset hs_sub fun j _ hjnot ↦ ?_
    have hmj : m ≤ j := Nat.not_lt.mp (Finset.mem_range.not.mp hjnot)
    exact PowerSeries.X_pow_dvd_iff.mp (dvd_mul_of_dvd_left
      (pow_dvd_pow PowerSeries.X (by omega : m + 1 ≤ 2 * j + 1)) _) m (Nat.lt_succ_self m)
  rw [map_add, map_add, show (2 : (ZMod 4)⟦X⟧) = PowerSeries.C 2 from
    (map_ofNat PowerSeries.C 2).symm, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hsum_eq]

/-- Parity congruence `M(m) ≡ d_{\mathrm{odd}}(m) (mod 2)` from the modulo-`4` product. -/
theorem negRankSimplyPairedCount_mod_two_eq_oddDivisorsCount (m : ℕ) :
    negRankSimplyPairedCount m % 2 = oddDivisorsCount m % 2 := by
  have hc := congrArg (PowerSeries.coeff m) one_add_two_mul_negRankSimplyPairedGF_zmod_four
  rw [map_add, map_add, add_right_inj,
    show (2 : (ZMod 4)⟦X⟧) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_negRankSimplyPairedGF,
    coeff_oddDivisorsGF] at hc
  have hnat : ((2 * negRankSimplyPairedCount m : ℕ) : ZMod 4) =
      ((2 * oddDivisorsCount m : ℕ) : ZMod 4) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hc
  have hmod4 := (ZMod.natCast_eq_natCast_iff' _ _ 4).mp hnat; omega

/-- Modulo-`2` generating-series identity `M(q) = oddDivisorsGF (ZMod 2)` in `(ZMod 2)⟦X⟧`. -/
theorem negRankSimplyPairedGF_zmod_two :
    negRankSimplyPairedGF (ZMod 2) = oddDivisorsGF (ZMod 2) := by
  ext m; rw [coeff_negRankSimplyPairedGF, coeff_oddDivisorsGF, ZMod.natCast_eq_natCast_iff']
  exact negRankSimplyPairedCount_mod_two_eq_oddDivisorsCount m

/-- For every `m : ℕ`, `d_{\mathrm{odd}}(m) = #(ordCompl[2] m).divisors`. -/
theorem oddDivisorsCount_eq_card_divisors_ordCompl (m : ℕ) :
    oddDivisorsCount m = #(ordCompl[2] m).divisors := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [oddDivisorsCount_zero, Nat.le_zero.mp (Nat.ordCompl_le 0 2), Nat.divisors_zero,
      Finset.card_empty]
  rw [oddDivisorsCount_def]; congr 1; ext d; simp only [Finset.mem_filter, Nat.mem_divisors]
  have hv0 : ordCompl[2] m ≠ 0 := (Nat.ordCompl_pos 2 hm0).ne'
  have hv_ndvd : ¬ 2 ∣ ordCompl[2] m := Nat.not_dvd_ordCompl Nat.prime_two hm0
  have hv_odd : Odd (ordCompl[2] m) := Nat.odd_iff.mpr (by omega)
  refine ⟨fun ⟨⟨hdm, _⟩, hd_odd⟩ ↦ ?_, fun ⟨hdv, _⟩ ↦ ⟨⟨hdv.trans (Nat.ordCompl_dvd m 2), hm0⟩, ?_⟩⟩
  · rw [← Nat.ordProj_mul_ordCompl_eq_self m 2] at hdm
    exact ⟨((Nat.coprime_two_right.mpr hd_odd).pow_right _).dvd_of_dvd_mul_left hdm, hv0⟩
  · obtain ⟨c, hc⟩ := hdv; rw [hc] at hv_odd; exact (Nat.odd_mul.mp hv_odd).1

private theorem card_divisors_mod_two_eq_one_iff {v : ℕ} (hv : v ≠ 0) :
    #v.divisors % 2 = 1 ↔ IsSquare v := by
  have hdv : ∀ {d}, d ∈ v.divisors → d ∣ v ∧ 0 < d ∧ v / d ∣ v ∧ v / (v / d) = d := fun h ↦
    let h1 := (Nat.mem_divisors.mp h).1
    ⟨h1, Nat.pos_of_mem_divisors h, Nat.div_dvd_of_dvd h1, Nat.div_div_self h1 hv⟩
  have hsymm : #(v.divisors.filter fun d ↦ d < v / d) = #(v.divisors.filter fun d ↦ v / d < d) :=
    Finset.card_bij (fun d _ ↦ v / d)
      (fun d hd ↦ by obtain ⟨_, _, hd2, hd3⟩ := hdv (Finset.mem_filter.mp hd).1
                     exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd2, hv⟩,
                       hd3.symm ▸ (Finset.mem_filter.mp hd).2⟩)
      (fun d₁ hd₁ d₂ hd₂ heq ↦ by rw [← (hdv (Finset.mem_filter.mp hd₁).1).2.2.2, heq,
                                     (hdv (Finset.mem_filter.mp hd₂).1).2.2.2])
      (fun d hd ↦ by obtain ⟨_, _, hd2, hd3⟩ := hdv (Finset.mem_filter.mp hd).1
                     exact ⟨v / d, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd2, hv⟩,
                       hd3.symm ▸ (Finset.mem_filter.mp hd).2⟩, hd3⟩)
  have hpart : #v.divisors = 2 * #(v.divisors.filter fun d ↦ d < v / d) +
      #(v.divisors.filter fun d ↦ d = v / d) := by
    have hd1 : Disjoint (v.divisors.filter fun d ↦ d < v / d)
        (v.divisors.filter fun d ↦ d = v / d) := Finset.disjoint_filter.mpr fun _ _ ↦ by omega
    have hd2 : Disjoint ((v.divisors.filter fun d ↦ d < v / d) ∪
          (v.divisors.filter fun d ↦ d = v / d)) (v.divisors.filter fun d ↦ v / d < d) :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_filter.mpr fun _ _ ↦ by omega,
        Finset.disjoint_filter.mpr fun _ _ ↦ by omega⟩
    have hun : v.divisors = (v.divisors.filter fun d ↦ d < v / d) ∪
        (v.divisors.filter fun d ↦ d = v / d) ∪ (v.divisors.filter fun d ↦ v / d < d) := by
      ext d; simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ (lt_trichotomy d (v / d)).elim (fun l ↦ Or.inl (Or.inl ⟨h, l⟩))
          (fun e ↦ e.elim (fun q ↦ Or.inl (Or.inr ⟨h, q⟩)) (fun g ↦ Or.inr ⟨h, g⟩)),
        fun h ↦ by rcases h with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h⟩
    conv_lhs => rw [hun]
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, ← hsymm]; omega
  have hsq_eq : ∀ {d : ℕ}, d ∈ v.divisors → d = v / d → d * d = v := fun h hdq ↦ by
    conv_rhs => rw [← Nat.mul_div_cancel' (Nat.mem_divisors.mp h).1, ← hdq]
  have hmid : #(v.divisors.filter fun d ↦ d = v / d) = if IsSquare v then 1 else 0 := by
    by_cases hsq : IsSquare v
    · obtain ⟨u, hu⟩ := hsq; have hu' : v = u * u := hu
      have hflt : (v.divisors.filter fun d ↦ d = v / d) = {u} := by
        ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]; constructor
        · rintro ⟨hdv, hdq⟩
          have : d * d = u * u := (hsq_eq (Nat.mem_divisors.mpr hdv) hdq).trans hu'; nlinarith
        · intro hdu; subst hdu; refine ⟨⟨⟨d, hu'⟩, hv⟩, ?_⟩
          have hdpos : 0 < d := by
            by_contra! hd0; rw [Nat.le_zero.mp hd0, zero_mul] at hu'; exact hv hu'
          exact (Nat.mul_div_cancel_left d hdpos).symm.trans (congrArg (· / d) hu'.symm)
      rw [ite_eq_left ⟨u, hu'⟩, hflt, Finset.card_singleton]
    · rw [ite_eq_right hsq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun d hdv hdq ↦ hsq ⟨d, (hsq_eq hdv hdq).symm⟩
  rw [hpart, hmid]; split_ifs with h <;> simp [Nat.mul_add_mod_self_left, h]

/-- Parity of the odd-divisor count: `d_{\mathrm{odd}}(m) ≡ χ(m) (mod 2)` for every `m : ℕ`. -/
theorem oddDivisorsCount_mod_two (m : ℕ) : oddDivisorsCount m % 2 = squareSwitchChi m := by
  rcases eq_or_ne m 0 with rfl | hm0; · simp
  rw [oddDivisorsCount_eq_card_divisors_ordCompl]
  have hv0 : ordCompl[2] m ≠ 0 := (Nat.ordCompl_pos 2 hm0).ne'
  have hchi_le := squareSwitchChi_le_one m
  have hchi1 := squareSwitchChi_of_pos_eq_one_iff (Nat.pos_of_ne_zero hm0)
  have hcard1 := card_divisors_mod_two_eq_one_iff hv0
  have hlt : #(ordCompl[2] m).divisors % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases hs : IsSquare (ordCompl[2] m)
  · rw [hcard1.mpr hs, hchi1.mpr hs]
  · have := mt hcard1.mp hs; have := mt hchi1.mp hs; omega

/-- **Parity of `M(m)`**: `M(m) ≡ χ(m) (mod 2)` for every `m : ℕ`. -/
theorem negRankSimplyPairedCount_mod_two (m : ℕ) :
    negRankSimplyPairedCount m % 2 = squareSwitchChi m :=
  (negRankSimplyPairedCount_mod_two_eq_oddDivisorsCount m).trans (oddDivisorsCount_mod_two m)

/-! ### Square-Switch Theorem (`thm:square-switch`) -/

/-- Four-term parity window `Δ_2(m) = A_2(m) + A_2(m - 2) + A_2(m - 4) + A_2(m - 6)` with
`A_2(k) = 0` for `k < 0`. -/
@[expose] def rankMinusTwoDelta (m : ℕ) : ℕ :=
  rankMinusCountInt 2 m + rankMinusCountInt 2 ((m : ℤ) - 2) +
    rankMinusCountInt 2 ((m : ℤ) - 4) + rankMinusCountInt 2 ((m : ℤ) - 6)

/-- Definitional unfolding of `rankMinusTwoDelta`. -/
theorem rankMinusTwoDelta_def (m : ℕ) : rankMinusTwoDelta m =
    rankMinusCountInt 2 m + rankMinusCountInt 2 ((m : ℤ) - 2) +
      rankMinusCountInt 2 ((m : ℤ) - 4) + rankMinusCountInt 2 ((m : ℤ) - 6) := rfl

/-- Coefficient `η(m) ∈ ZMod 2` of `-X^3 / (1 + X) + X^6 / (1 - X^2)^2` modulo `2`. -/
@[expose] def rankMinusTwoEta (m : ℕ) : ZMod 2 :=
  (if 3 ≤ m then (1 : ZMod 2) else 0) + (if 6 ≤ m ∧ m % 4 = 2 then 1 else 0)

/-- Definitional unfolding of `rankMinusTwoEta`. -/
theorem rankMinusTwoEta_def (m : ℕ) : rankMinusTwoEta m =
    (if 3 ≤ m then (1 : ZMod 2) else 0) + (if 6 ≤ m ∧ m % 4 = 2 then 1 else 0) := rfl

/-- Explicit evaluation of `η(m)` for `m ≥ 6`: `0` when `m ≡ 2 (mod 4)` and `1` otherwise. -/
theorem rankMinusTwoEta_of_six_le {m : ℕ} (hm : 6 ≤ m) :
    rankMinusTwoEta m = if m % 4 = 2 then 0 else 1 := by
  rw [rankMinusTwoEta_def, ite_eq_left (by omega : 3 ≤ m)]
  by_cases hmod : m % 4 = 2
  · rw [ite_eq_left ⟨hm, hmod⟩, ite_eq_left hmod]; decide
  · rw [ite_eq_right (fun h ↦ hmod h.2), ite_eq_right hmod, add_zero]

/-- For every `n : ℕ`, `η(n + 8) + η(n + 6) = ((n + 1 : ℕ) : ZMod 2)`. -/
theorem rankMinusTwoEta_add_eight_add_six (n : ℕ) :
    rankMinusTwoEta (n + 8) + rankMinusTwoEta (n + 6) = ((n + 1 : ℕ) : ZMod 2) := by
  rw [rankMinusTwoEta_of_six_le (by omega), rankMinusTwoEta_of_six_le (by omega),
    ← ZMod.natCast_mod]
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), show (n + 1) % 2 = 1 by omega]; rfl
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), show (n + 1) % 2 = 0 by omega]; decide
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), show (n + 1) % 2 = 1 by omega]; decide
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), show (n + 1) % 2 = 0 by omega]; decide

private theorem coeff_ringInverse_one_add_X_zmod_two (m : ℕ) :
    (Ring.inverse (1 + (PowerSeries.X : (ZMod 2)⟦X⟧))).coeff m = 1 := by
  have hinv : Ring.inverse (1 + (PowerSeries.X : (ZMod 2)⟦X⟧)) = PowerSeries.mk (fun _ ↦ 1) := by
    apply eq_ringInverse_of_mul_eq_one; ext k
    rw [mul_add, mul_one, map_add, PowerSeries.coeff_one, PowerSeries.coeff_mk,
      mul_comm _ PowerSeries.X, ← pow_one (PowerSeries.X : (ZMod 2)⟦X⟧),
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
    cases k with | zero => simp | succ k =>
      rw [ite_eq_left (by omega), ite_eq_right (by omega)]; decide
  rw [hinv, PowerSeries.coeff_mk]

private theorem coeff_ringInverse_one_sub_X_sq_sq_zmod_two (m : ℕ) :
    (Ring.inverse ((1 - (PowerSeries.X : (ZMod 2)⟦X⟧) ^ 2) ^ 2)).coeff m =
      if 4 ∣ m then 1 else 0 := by
  have h2 : (2 : (ZMod 2)⟦X⟧) = 0 := by
    rw [show (2 : (ZMod 2)⟦X⟧) = PowerSeries.C (2 : ZMod 2) from
      (map_ofNat PowerSeries.C 2).symm, show (2 : ZMod 2) = 0 by decide, map_zero]
  have hsq : ((1 - (PowerSeries.X : (ZMod 2)⟦X⟧) ^ 2) ^ 2) = 1 + PowerSeries.X ^ 4 := by
    calc (1 - (PowerSeries.X : (ZMod 2)⟦X⟧) ^ 2) ^ 2
        = 1 + PowerSeries.X ^ 4 - 2 * PowerSeries.X ^ 2 := by ring
      _ = 1 + PowerSeries.X ^ 4 := by rw [h2, zero_mul, sub_zero]
  have hinv : Ring.inverse (1 + (PowerSeries.X : (ZMod 2)⟦X⟧) ^ 4) =
      PowerSeries.mk (fun k ↦ if 4 ∣ k then (1 : ZMod 2) else 0) := by
    apply eq_ringInverse_of_mul_eq_one; ext k
    rw [mul_add, mul_one, map_add, PowerSeries.coeff_one, PowerSeries.coeff_mk,
      mul_comm _ (PowerSeries.X ^ 4), PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
    by_cases hk4 : 4 ≤ k
    · rw [ite_eq_left hk4, ite_eq_right (by omega : k ≠ 0)]
      by_cases hdvd : 4 ∣ k
      · rw [ite_eq_left hdvd, ite_eq_left (by omega : 4 ∣ k - 4)]; decide
      · rw [ite_eq_right hdvd, ite_eq_right (by omega : ¬ 4 ∣ k - 4), add_zero]
    · rw [ite_eq_right hk4, add_zero]; rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · rw [ite_eq_right hk0, ite_eq_right (by omega : ¬ 4 ∣ k)]
  rw [hsq, hinv, PowerSeries.coeff_mk]

private theorem coeff_elem_rhs_zmod_two (m : ℕ) :
    (-(PowerSeries.X : (ZMod 2)⟦X⟧) ^ 3 * Ring.inverse (1 + PowerSeries.X) +
        PowerSeries.X ^ 6 * Ring.inverse ((1 - PowerSeries.X ^ 2) ^ 2)).coeff m =
      rankMinusTwoEta m := by
  rw [map_add, neg_mul, map_neg, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul',
    coeff_ringInverse_one_add_X_zmod_two, coeff_ringInverse_one_sub_X_sq_sq_zmod_two,
    rankMinusTwoEta_def, show ∀ x : ZMod 2, -x = x by decide]; congr 1
  by_cases h6 : 6 ≤ m
  · rw [ite_eq_left h6]; have hiff : 4 ∣ m - 6 ↔ 6 ≤ m ∧ m % 4 = 2 := by omega
    by_cases h4 : 4 ∣ m - 6
    · rw [ite_eq_left h4, ite_eq_left (hiff.mp h4)]
    · rw [ite_eq_right h4, ite_eq_right (mt hiff.mpr h4)]
  · rw [ite_eq_right h6, ite_eq_right (fun h ↦ h6 h.1)]

/-- Modulo-`2` formula for `Δ_2(m)`:
`Δ_2(m) = χ(m - 1) + χ(m - 3) + η(m)` in `ZMod 2` (with `χ(k) = 0` for `k < 0`). -/
theorem rankMinusTwoDelta_mod_two (m : ℕ) : (rankMinusTwoDelta m : ZMod 2) =
    ((Int.extendZero squareSwitchChi ((m : ℤ) - 1) : ℕ) : ZMod 2) +
      ((Int.extendZero squareSwitchChi ((m : ℤ) - 3) : ℕ) : ZMod 2) + rankMinusTwoEta m := by
  have hrel := congrArg (PowerSeries.coeff m) (rankMinusGF_two_relation (ZMod 2))
  have hlhs : ((1 + (PowerSeries.X : (ZMod 2)⟦X⟧) ^ 2) * (1 + PowerSeries.X ^ 4) *
      rankMinusGF (ZMod 2) 2).coeff m = (rankMinusTwoDelta m : ZMod 2) := by
    rw [show (1 + (PowerSeries.X : (ZMod 2)⟦X⟧) ^ 2) * (1 + PowerSeries.X ^ 4) *
        rankMinusGF (ZMod 2) 2 = rankMinusGF (ZMod 2) 2 +
        PowerSeries.X ^ 2 * rankMinusGF (ZMod 2) 2 + PowerSeries.X ^ 4 * rankMinusGF (ZMod 2) 2 +
        PowerSeries.X ^ 6 * rankMinusGF (ZMod 2) 2 by ring,
      map_add, map_add, map_add, coeff_rankMinusGF, coeff_X_pow_mul_rankMinusGF,
      coeff_X_pow_mul_rankMinusGF, coeff_X_pow_mul_rankMinusGF, rankMinusTwoDelta_def,
      rankMinusCountInt_natCast]; push_cast; rfl
  have hMshift : ∀ k : ℕ, ((PowerSeries.X : (ZMod 2)⟦X⟧) ^ k *
      negRankSimplyPairedGF (ZMod 2)).coeff m =
      ((Int.extendZero squareSwitchChi ((m : ℤ) - (k : ℤ)) : ℕ) : ZMod 2) := fun k ↦ by
    rw [PowerSeries.coeff_X_pow_mul', coeff_negRankSimplyPairedGF, Int.extendZero_def]
    by_cases hkm : k ≤ m
    · rw [ite_eq_left hkm, ite_eq_left (by omega : 0 ≤ (m : ℤ) - (k : ℤ)),
        show ((m : ℤ) - (k : ℤ)).toNat = m - k by omega,
        ZMod.natCast_eq_natCast_iff', negRankSimplyPairedCount_mod_two, squareSwitchChi_mod_two]
    · rw [ite_eq_right hkm, ite_eq_right (by omega : ¬ 0 ≤ (m : ℤ) - (k : ℤ)), Nat.cast_zero]
  have hrhs : (PowerSeries.X * (1 - (PowerSeries.X : (ZMod 2)⟦X⟧) ^ 2) *
        negRankSimplyPairedGF (ZMod 2) - PowerSeries.X ^ 3 * Ring.inverse (1 + PowerSeries.X) +
        PowerSeries.X ^ 6 * Ring.inverse ((1 - PowerSeries.X ^ 2) ^ 2)).coeff m =
      ((Int.extendZero squareSwitchChi ((m : ℤ) - 1) : ℕ) : ZMod 2) +
        ((Int.extendZero squareSwitchChi ((m : ℤ) - 3) : ℕ) : ZMod 2) + rankMinusTwoEta m := by
    rw [show PowerSeries.X * (1 - (PowerSeries.X : (ZMod 2)⟦X⟧) ^ 2) *
          negRankSimplyPairedGF (ZMod 2) - PowerSeries.X ^ 3 * Ring.inverse (1 + PowerSeries.X) +
          PowerSeries.X ^ 6 * Ring.inverse ((1 - PowerSeries.X ^ 2) ^ 2) =
        (PowerSeries.X ^ 1 * negRankSimplyPairedGF (ZMod 2) -
          PowerSeries.X ^ 3 * negRankSimplyPairedGF (ZMod 2)) +
        (-(PowerSeries.X : (ZMod 2)⟦X⟧) ^ 3 * Ring.inverse (1 + PowerSeries.X) +
          PowerSeries.X ^ 6 * Ring.inverse ((1 - PowerSeries.X ^ 2) ^ 2)) by ring,
      map_add, map_sub, hMshift 1, hMshift 3, coeff_elem_rhs_zmod_two, sub_eq_add_neg,
      show ∀ x : ZMod 2, -x = x by decide]; simp only [Nat.cast_one, Nat.cast_ofNat]
  rwa [hlhs, hrhs] at hrel

/-- **Square-Switch Theorem** in `ZMod 2`: for every `n : ℕ`,
`A_2(n + 8) + A_2(n) = n + 1 + χ(n + 3) + χ(n + 7)` in `ZMod 2`. -/
theorem square_switch_theorem_zmod_two (n : ℕ) :
    ((rankMinusCount 2 (n + 8) + rankMinusCount 2 n : ℕ) : ZMod 2) =
      ((n + 1 + squareSwitchChi (n + 3) + squareSwitchChi (n + 7) : ℕ) : ZMod 2) := by
  have hsum := congrArg₂ (· + ·)
    (rankMinusTwoDelta_mod_two (n + 8)) (rankMinusTwoDelta_mod_two (n + 6))
  have hadd_self : ∀ x : ZMod 2, x + x = 0 := by decide
  have hleft : (rankMinusTwoDelta (n + 8) : ZMod 2) + (rankMinusTwoDelta (n + 6) : ZMod 2) =
      ((rankMinusCount 2 (n + 8) + rankMinusCount 2 n : ℕ) : ZMod 2) := by
    rw [rankMinusTwoDelta_def, rankMinusTwoDelta_def,
      show ((n + 8 : ℕ) : ℤ) - 2 = ((n + 6 : ℕ) : ℤ) by omega,
      show ((n + 8 : ℕ) : ℤ) - 4 = ((n + 4 : ℕ) : ℤ) by omega,
      show ((n + 8 : ℕ) : ℤ) - 6 = ((n + 2 : ℕ) : ℤ) by omega,
      show ((n + 6 : ℕ) : ℤ) - 2 = ((n + 4 : ℕ) : ℤ) by omega,
      show ((n + 6 : ℕ) : ℤ) - 4 = ((n + 2 : ℕ) : ℤ) by omega,
      show ((n + 6 : ℕ) : ℤ) - 6 = (n : ℤ) by omega]; simp only [rankMinusCountInt_natCast]
    set a8 : ZMod 2 := (rankMinusCount 2 (n + 8) : ZMod 2)
    set a6 : ZMod 2 := (rankMinusCount 2 (n + 6) : ZMod 2)
    set a4 : ZMod 2 := (rankMinusCount 2 (n + 4) : ZMod 2)
    set a2 : ZMod 2 := (rankMinusCount 2 (n + 2) : ZMod 2)
    set a0 : ZMod 2 := (rankMinusCount 2 n : ZMod 2)
    rw [Nat.cast_add]; push_cast
    rw [show a8 + a6 + a4 + a2 + (a6 + a4 + a2 + a0) =
      a8 + (a6 + a6) + (a4 + a4) + (a2 + a2) + a0 by ring,
      hadd_self a6, hadd_self a4, hadd_self a2, add_zero, add_zero, add_zero]
  have hright : (((Int.extendZero squareSwitchChi (((n + 8 : ℕ) : ℤ) - 1) : ℕ) : ZMod 2) +
        ((Int.extendZero squareSwitchChi (((n + 8 : ℕ) : ℤ) - 3) : ℕ) : ZMod 2) +
        rankMinusTwoEta (n + 8)) +
      (((Int.extendZero squareSwitchChi (((n + 6 : ℕ) : ℤ) - 1) : ℕ) : ZMod 2) +
        ((Int.extendZero squareSwitchChi (((n + 6 : ℕ) : ℤ) - 3) : ℕ) : ZMod 2) +
        rankMinusTwoEta (n + 6)) =
      ((n + 1 + squareSwitchChi (n + 3) + squareSwitchChi (n + 7) : ℕ) : ZMod 2) := by
    rw [show ((n + 8 : ℕ) : ℤ) - 1 = ((n + 7 : ℕ) : ℤ) by omega,
      show ((n + 8 : ℕ) : ℤ) - 3 = ((n + 5 : ℕ) : ℤ) by omega,
      show ((n + 6 : ℕ) : ℤ) - 1 = ((n + 5 : ℕ) : ℤ) by omega,
      show ((n + 6 : ℕ) : ℤ) - 3 = ((n + 3 : ℕ) : ℤ) by omega]; simp only [Int.extendZero_natCast]
    set c7 : ZMod 2 := (squareSwitchChi (n + 7) : ZMod 2)
    set c5 : ZMod 2 := (squareSwitchChi (n + 5) : ZMod 2)
    set c3 : ZMod 2 := (squareSwitchChi (n + 3) : ZMod 2)
    rw [show (c7 + c5 + rankMinusTwoEta (n + 8)) + (c5 + c3 + rankMinusTwoEta (n + 6)) =
        (rankMinusTwoEta (n + 8) + rankMinusTwoEta (n + 6)) + c3 + c7 + (c5 + c5) by ring,
      rankMinusTwoEta_add_eight_add_six, hadd_self c5, add_zero]; push_cast; ring
  rwa [hleft, hright] at hsum

/-- **Square-Switch Theorem**: for every `n : ℕ`,
`A_2(n + 8) + A_2(n) ≡ n + 1 + χ(n + 3) + χ(n + 7) (mod 2)`. -/
theorem square_switch_theorem (n : ℕ) : (rankMinusCount 2 (n + 8) + rankMinusCount 2 n) % 2 =
    (n + 1 + squareSwitchChi (n + 3) + squareSwitchChi (n + 7)) % 2 :=
  (ZMod.natCast_eq_natCast_iff' _ _ 2).mp (square_switch_theorem_zmod_two n)

/-- Every odd perfect square is congruent to `1` modulo `8`. -/
theorem odd_square_mod_eight {m : ℕ} (hodd : Odd m) (hsq : IsSquare m) : m % 8 = 1 := by
  obtain ⟨k, rfl⟩ := hsq; obtain ⟨t, rfl⟩ := (Nat.odd_mul.mp hodd).1
  have : (2 * t + 1) * (2 * t + 1) = 4 * (t * (t + 1)) + 1 := by ring
  obtain ⟨s, hs⟩ := Nat.even_mul_succ_self t; omega

/-- For even `n`, the integers `n + 3` and `n + 7` cannot both be perfect squares. -/
theorem not_isSquare_add_three_and_add_seven_of_even {n : ℕ} (hn : Even n) :
    ¬ (IsSquare (n + 3) ∧ IsSquare (n + 7)) := by
  rintro ⟨h3, h7⟩; obtain ⟨k, rfl⟩ := hn
  have := odd_square_mod_eight ⟨k + 1, by omega⟩ h3
  have := odd_square_mod_eight ⟨k + 3, by omega⟩ h7; omega

/-- **Square-Switch Even-Argument Criterion**: for even `n`, `A_2(n + 8)` and `A_2(n)` have the
same parity if and only if one of `n + 3` and `n + 7` is a perfect square. -/
theorem square_switch_even_iff {n : ℕ} (hn : Even n) : rankMinusCount 2 (n + 8) % 2 =
    rankMinusCount 2 n % 2 ↔ IsSquare (n + 3) ∨ IsSquare (n + 7) := by
  have hsw := square_switch_theorem n; have hchi3 := squareSwitchChi_of_odd (m := n + 3)
    (by obtain ⟨k, rfl⟩ := hn; exact ⟨k + 1, by omega⟩)
  have hchi7 := squareSwitchChi_of_odd (m := n + 7)
    (by obtain ⟨k, rfl⟩ := hn; exact ⟨k + 3, by omega⟩)
  have hle3 := squareSwitchChi_le_one (n + 3); have hle7 := squareSwitchChi_le_one (n + 7)
  have hneven : n % 2 = 0 := Nat.even_iff.mp hn
  by_cases h3 : IsSquare (n + 3)
  · have h7 : ¬ IsSquare (n + 7) := fun h ↦ not_isSquare_add_three_and_add_seven_of_even hn ⟨h3, h⟩
    have hc7 : squareSwitchChi (n + 7) = 0 := by have := mt hchi7.mp h7; omega
    rw [hchi3.mpr h3, hc7] at hsw; exact iff_of_true (by omega) (Or.inl h3)
  · have hc3 : squareSwitchChi (n + 3) = 0 := by have := mt hchi3.mp h3; omega
    by_cases h7 : IsSquare (n + 7)
    · rw [hc3, hchi7.mpr h7] at hsw; exact iff_of_true (by omega) (Or.inr h7)
    · have hc7 : squareSwitchChi (n + 7) = 0 := by have := mt hchi7.mp h7; omega
      rw [hc3, hc7] at hsw; exact iff_of_false (by omega) (fun h ↦ h.elim h3 h7)

/-! ### Base Evaluations and Four Fixed Parity Progressions (`cor:A2-progressions`) -/

/-- `A_2(0) = 0`. -/
theorem rankMinusCount_two_zero : rankMinusCount 2 0 = 0 := rankMinusCount_succ_zero 1

/-- `partition31 = (3, 1)` is simply paired. -/
theorem isSimplyPaired_partition31 : IsSimplyPaired partition31 := fun a ↦ by
  rw [partition31_parts]; simp only [Multiset.insert_eq_cons, Multiset.count_cons,
    Multiset.count_singleton]; split_ifs <;> omega

/-- `partition31 = (3, 1)` is the unique simply paired partition of `4` having pairing rank `-2`. -/
theorem filter_simplyPaired_pairingRank_neg_two_four :
    (Finset.univ.filter fun p : Nat.Partition 4 ↦
        IsSimplyPaired p ∧ pairingRank p = -2) = {partition31} := by
  ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]; constructor
  · rintro ⟨_, hrank⟩
    have hs := (pairingRank_eq_neg_natCast_iff (d := 2) p).mp hrank
    have htot := two_mul_pairedParts_sum_add_unpaired_sum p
    have hSle := pairingS_le_sum_unpaired p
    have hR0 : pairingR p = 0 := by
      by_contra hRne
      have := Multiset.le_sum_of_mem
        (mem_pairedParts_iff.mpr (two_le_count_pairingR (Nat.pos_of_ne_zero hRne))); omega
    have hpp0 : pairedParts p = 0 := pairedParts_distincts (pairingR_eq_zero_iff.mp hR0)
    have hUsum : ∑ u ∈ unpairedFinset p, u = 4 := by
      rw [hpp0, Multiset.sum_zero, mul_zero, zero_add] at htot; exact htot
    have hLsum : (unpairedPartsList p).sum = 4 := by
      rw [← Multiset.sum_coe, unpairedPartsList_def, Finset.sort_eq,
        ← Multiset.map_id' (unpairedFinset p).val, ← Finset.sum_eq_multiset_sum, hUsum]
    have hLgt := pairwise_gt_unpairedPartsList p
    have hL31 : unpairedPartsList p = [3, 1] := by
      cases hl : unpairedPartsList p with
      | nil => rw [hl, List.sum_nil] at hLsum; omega
      | cons a t =>
        rw [hl] at hLsum hLgt
        cases t with
        | nil => have ha : a = 4 := by simpa using hLsum
                 rw [pairingS_def, hl, altSumList_cons, altSumList_nil, Nat.sub_zero, ha] at hs
                 omega
        | cons b s =>
          have hba : a > b := List.rel_of_pairwise_cons hLgt (by simp)
          have hbpos : 0 < b := pos_of_mem_unpairedPartsList (by rw [hl]; simp)
          cases s with
          | nil => simp only [List.sum_cons, List.sum_nil, add_zero] at hLsum
                   have hab : a = 3 ∧ b = 1 := by omega
                   rw [hab.1, hab.2]
          | cons c r =>
            have hcb : b > c := List.rel_of_pairwise_cons (List.pairwise_cons.mp hLgt).2 (by simp)
            have hcpos : 0 < c := pos_of_mem_unpairedPartsList (by rw [hl]; simp)
            simp only [List.sum_cons] at hLsum; omega
    apply Nat.Partition.ext
    rw [parts_eq_two_nsmul_pairedParts_add_unpaired p, hpp0, nsmul_zero, zero_add,
      partition31_parts, ← (unpairedFinset p).sort_eq (· ≥ ·), ← unpairedPartsList_def, hL31]; rfl
  · rintro rfl; exact ⟨isSimplyPaired_partition31, small_partition_benchmarks.2.2.2.2⟩

/-- `A_2(4) = 1`. -/
@[simp] theorem rankMinusCount_two_four : rankMinusCount 2 4 = 1 := by
  rw [rankMinusCount_def, show -((2 : ℕ) : ℤ) = -2 from rfl,
    filter_simplyPaired_pairingRank_neg_two_four, Finset.card_singleton]

/-- Whenever `4 ∣ m` (equivalently `m ≡ 0` or `4 (mod 8)`), `A_2(m + 8)` and `A_2(m)` have
opposite parities. -/
theorem rankMinusCount_two_add_eight_mod_two_of_four_dvd {m : ℕ} (hm : m % 4 = 0) :
    rankMinusCount 2 (m + 8) % 2 = (rankMinusCount 2 m + 1) % 2 := by
  have hev : Even m := ⟨m / 2, by omega⟩
  have hns3 : ¬ IsSquare (m + 3) := fun h ↦
    by have := odd_square_mod_eight ⟨m / 2 + 1, by omega⟩ h; omega
  have hns7 : ¬ IsSquare (m + 7) := fun h ↦
    by have := odd_square_mod_eight ⟨m / 2 + 3, by omega⟩ h; omega
  have hne := mt (square_switch_even_iff hev).mp (fun h ↦ h.elim hns3 hns7); omega

/-- For every `n : ℕ`, `A_2(16 n) ≡ 0 (mod 2)`. -/
theorem rankMinusCount_two_sixteen_mul_mod_two (n : ℕ) : rankMinusCount 2 (16 * n) % 2 = 0 := by
  induction n with | zero => simp | succ n ih =>
    have := rankMinusCount_two_add_eight_mod_two_of_four_dvd (m := 16 * n) (by omega)
    have := rankMinusCount_two_add_eight_mod_two_of_four_dvd (m := 16 * n + 8) (by omega)
    rw [show 16 * (n + 1) = (16 * n + 8) + 8 by omega]; omega

/-- For every `n : ℕ`, `A_2(16 n + 4) ≡ 1 (mod 2)`. -/
theorem rankMinusCount_two_sixteen_mul_add_four_mod_two (n : ℕ) :
    rankMinusCount 2 (16 * n + 4) % 2 = 1 := by
  induction n with | zero => simp | succ n ih =>
    have h1 := rankMinusCount_two_add_eight_mod_two_of_four_dvd (m := 16 * n + 4) (by omega)
    have h2 := rankMinusCount_two_add_eight_mod_two_of_four_dvd (m := 16 * n + 12) (by omega)
    rw [show 16 * n + 12 + 8 = 16 * (n + 1) + 4 by omega,
      show 16 * n + 12 = 16 * n + 4 + 8 by omega] at h2; omega

/-- For every `n : ℕ`, `A_2(16 n + 8) ≡ 1 (mod 2)`. -/
theorem rankMinusCount_two_sixteen_mul_add_eight_mod_two (n : ℕ) :
    rankMinusCount 2 (16 * n + 8) % 2 = 1 := by
  have := rankMinusCount_two_add_eight_mod_two_of_four_dvd (m := 16 * n) (by omega)
  have := rankMinusCount_two_sixteen_mul_mod_two n; omega

/-- For every `n : ℕ`, `A_2(16 n + 12) ≡ 0 (mod 2)`. -/
theorem rankMinusCount_two_sixteen_mul_add_twelve_mod_two (n : ℕ) :
    rankMinusCount 2 (16 * n + 12) % 2 = 0 := by
  have := rankMinusCount_two_add_eight_mod_two_of_four_dvd (m := 16 * n + 4) (by omega)
  have := rankMinusCount_two_sixteen_mul_add_four_mod_two n
  rw [show 16 * n + 12 = (16 * n + 4) + 8 by omega]; omega

/-- **Four Fixed Parity Progressions for `A_2`**: for every `n : ℕ`,
`A_2(16 n) ≡ 0`, `A_2(16 n + 4) ≡ 1`, `A_2(16 n + 8) ≡ 1`, and `A_2(16 n + 12) ≡ 0 (mod 2)`. -/
theorem rankMinusCount_two_progressions (n : ℕ) :
    rankMinusCount 2 (16 * n) % 2 = 0 ∧ rankMinusCount 2 (16 * n + 4) % 2 = 1 ∧
      rankMinusCount 2 (16 * n + 8) % 2 = 1 ∧ rankMinusCount 2 (16 * n + 12) % 2 = 0 :=
  ⟨rankMinusCount_two_sixteen_mul_mod_two n, rankMinusCount_two_sixteen_mul_add_four_mod_two n,
   rankMinusCount_two_sixteen_mul_add_eight_mod_two n,
   rankMinusCount_two_sixteen_mul_add_twelve_mod_two n⟩

/-! ### Non-Vacuity Benchmarks -/
/-- Non-vacuity and concrete evaluation witnesses for `A_d`, `χ`, `thm:square-switch`, and
`cor:A2-progressions`. -/
theorem rank_minus_two_parity_witnesses :
    rankMinusCount 0 0 = 1 ∧ rankMinusCount 2 0 = 0 ∧ rankMinusCount 2 4 = 1 ∧
      rankMinusCountInt 2 (-1) = 0 ∧ squareSwitchChi 0 = 0 ∧ squareSwitchChi 1 = 1 ∧
      squareSwitchChi 2 = 1 ∧ squareSwitchChi 3 = 0 ∧ squareSwitchChi 9 = 1 ∧
      rankMinusCount 2 8 % 2 = 1 ∧ rankMinusCount 2 12 % 2 = 0 := by
  have hc3 : squareSwitchChi 3 = 0 := by
    have hns : ¬ IsSquare 3 := fun ⟨u, hu⟩ ↦ by
      rcases (by omega : u ≤ 1 ∨ 2 ≤ u) with h | h <;> nlinarith
    have := mt (squareSwitchChi_of_odd (m := 3) (by decide)).mp hns
    have := squareSwitchChi_le_one 3; omega
  refine ⟨rankMinusCount_zero_zero, rankMinusCount_two_zero, rankMinusCount_two_four,
    rankMinusCountInt_of_neg 2 (by omega), squareSwitchChi_zero,
    by rw [squareSwitchChi_def, ite_eq_left ⟨0, 1, by decide, by decide, by decide⟩],
    by rw [squareSwitchChi_def, ite_eq_left ⟨1, 1, by decide, by decide, by decide⟩], hc3,
    (squareSwitchChi_of_odd (m := 9) (by decide)).mpr ⟨3, by decide⟩,
    by simpa using rankMinusCount_two_sixteen_mul_add_eight_mod_two 0,
    by simpa using rankMinusCount_two_sixteen_mul_add_twelve_mod_two 0⟩

end Papers.arxiv_2608_22291
