module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaping Mao, Qinghong Zhao, "Gap spectra and
   densities of slow Fibonacci walks", arXiv:2608.19886, https://arxiv.org/abs/2608.19886.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19886.PhaseMap

/-!
# Exact Shift, Small Type Tables, Exceptional Configurations, and First/Second Gap Bounds

Exact index-preserving Fibonacci shifts, small canonical-index type tables, exact occurrence sets
of the six exceptional configurations `P₁ .. P₆`, and the Chung–Graham–Spiro upper bounds on the
first and second gap spectra `D₁, U₁ ⊆ {1, 2, 3, 5}` and `D₂, U₂ ⊆ {2, 3, 4, 5, 6, 8, 10}` from
Section 3 of Yaping Mao and Qinghong Zhao, *Gap spectra and densities of slow Fibonacci walks*
(`Manuscript.tex`, `arXiv:2608.19886`). All proofs use standard
Lean axioms only.

## Main declarations

* **Exact shift (`lem:exact-shift`)**: `lambdaConst`, `canonicalIndex_shift_eq`, `exact_shift`.
* **Small type assignments (`eq:small-types`)**: `mem_downSet_of_rep`, `mem_upSet_of_rep`,
  `two_mem_downSet`, `canonicalSet_two`, `canonicalSet_three`, `canonicalSet_four`, `small_types`.
* **Exceptional configurations (`lem:exceptional-configurations`)**: `gammaConst`,
  `occP1`, `occP2`, `occP3`, `occP4`, `occP5`, `occP6`, `occP1_eq`, `occP2_eq`, `occP3_eq`,
  `occP4_eq`, `occP5_eq`, `occP6_eq`.
* **First and second gap-spectrum upper bounds**: `downSpectrum_one_subset`,
  `upSpectrum_one_subset`, `downSpectrum_two_subset`, `upSpectrum_two_subset`.

## Source correspondence

* `Manuscript.tex` (`arXiv:2608.19886`):
  * Section 3, Lemma `\label{lem:exact-shift}` (`lines 323–352`): `lambdaConst`,
    `canonicalIndex_shift_eq`, `exact_shift` (generalized to all `4 ≤ r`).
  * Section 3, Lemma `\label{lem:exceptional-configurations}` (`lines 439–545`): `gammaConst`,
    `occP1`–`occP6`, `occP1_eq`–`occP6_eq`.
  * Section 3, `\eqref{eq:small-types}` (`lines 681–715`): `small_types`,
    `mem_downSet_of_rep`, `mem_upSet_of_rep`, `canonicalSet_two`, `canonicalSet_three`,
    `canonicalSet_four`.
  * Section 1 & Section 3 (`lines 115–116, 547–556`): `downSpectrum_one_subset`,
    `upSpectrum_one_subset`, `downSpectrum_two_subset`, `upSpectrum_two_subset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_19886

open Set
open scoped goldenRatio

/-! ### 1. Exact shift lemma -/
section ExactShift

/-- Exact-shift threshold `Λ_r = (φ⁻¹ + φ ^ (2 - r)) / √5`. -/
noncomputable def lambdaConst (r : ℕ) : ℝ :=
  (Real.goldenRatio⁻¹ + Real.goldenRatio ^ (2 - (r : ℤ))) / √5

theorem lambdaConst_def (r : ℕ) :
    lambdaConst r = (Real.goldenRatio⁻¹ + Real.goldenRatio ^ (2 - (r : ℤ))) / √5 := by rfl

private lemma fib_cross_aux (k m : ℕ) :
    (Nat.fib k : ℤ) * Nat.fib (k + m + 1) - (Nat.fib (k + 1) : ℤ) * Nat.fib (k + m) =
      (-1 : ℤ) ^ (k + 1) * Nat.fib m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hf1 : (Nat.fib (k + 2) : ℤ) = Nat.fib k + Nat.fib (k + 1) := by
      exact_mod_cast Nat.fib_add_two
    have hf2 : (Nat.fib (k + 1 + m + 1) : ℤ) = Nat.fib (k + m) + Nat.fib (k + m + 1) := by
      rw [show k + 1 + m + 1 = (k + m) + 2 by omega]; exact_mod_cast Nat.fib_add_two
    have hstep : (Nat.fib (k + 1) : ℤ) * Nat.fib (k + 1 + m + 1) -
        (Nat.fib (k + 2) : ℤ) * Nat.fib (k + 1 + m) =
        -((Nat.fib k : ℤ) * Nat.fib (k + m + 1) - (Nat.fib (k + 1) : ℤ) * Nat.fib (k + m)) := by
      rw [hf1, hf2, show k + 1 + m = k + m + 1 by omega]; ring
    rw [hstep, ih, pow_succ]; ring

private lemma fib_cross_identity {r t : ℕ} (hr : 1 ≤ r) (hrt : r ≤ t) :
    (Nat.fib (t - r) : ℤ) * Nat.fib t - (Nat.fib (t - r + 1) : ℤ) * Nat.fib (t - 1) =
      (-1 : ℤ) ^ (t + 1 - r) * Nat.fib (r - 1) := by
  have h := fib_cross_aux (t - r) (r - 1)
  rw [show t - r + (r - 1) + 1 = t by omega, show t - r + (r - 1) = t - 1 by omega] at h
  rwa [show t + 1 - r = t - r + 1 by omega]

private lemma goldenConj_pow_eq (k : ℕ) : ψ ^ k = (-1 : ℝ) ^ k * φ ^ (-(k : ℤ)) := by
  have hpsi : ψ = -(φ⁻¹) := by rw [Real.inv_goldenRatio, neg_neg]
  rw [hpsi, show (-(φ⁻¹)) ^ k = (-1 : ℝ) ^ k * (φ⁻¹) ^ k by ring, zpow_neg, zpow_natCast, inv_pow]

private lemma phi_zpow_add (a b : ℤ) : φ ^ a * φ ^ b = φ ^ (a + b) :=
  (zpow_add₀ Real.goldenRatio_ne_zero a b).symm

private lemma fib_mul_phi_zpow_neg_lt_lambdaConst {r : ℕ} (hr : 4 ≤ r) :
    (Nat.fib (r - 1) : ℝ) * φ ^ (-(r : ℤ)) < lambdaConst r := by
  have h1 : φ ^ (r - 1) * φ ^ (-(r : ℤ)) = φ⁻¹ := by
    rw [← zpow_natCast, phi_zpow_add, show ((r - 1 : ℕ) : ℤ) + -(r : ℤ) = -1 by omega,
      zpow_neg_one]
  have h2 : ψ ^ (r - 1) * φ ^ (-(r : ℤ)) = (-1 : ℝ) ^ (r - 1) * φ ^ (1 - 2 * (r : ℤ)) := by
    rw [goldenConj_pow_eq, mul_assoc, phi_zpow_add,
      show -((r - 1 : ℕ) : ℤ) + -(r : ℤ) = 1 - 2 * (r : ℤ) by omega]
  have hdiff : lambdaConst r - (Nat.fib (r - 1) : ℝ) * φ ^ (-(r : ℤ)) =
      (φ ^ (2 - (r : ℤ)) + (-1 : ℝ) ^ (r - 1) * φ ^ (1 - 2 * (r : ℤ))) / √5 := by
    rw [lambdaConst_def, Real.coe_fib_eq (r - 1)]
    calc _ = (φ⁻¹ + φ ^ (2 - (r : ℤ)) -
          (φ ^ (r - 1) * φ ^ (-(r : ℤ)) - ψ ^ (r - 1) * φ ^ (-(r : ℤ)))) / √5 := by ring
      _ = _ := by rw [h1, h2]; ring
  have habs : |(-1 : ℝ) ^ (r - 1) * φ ^ (1 - 2 * (r : ℤ))| < φ ^ (2 - (r : ℤ)) := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (zpow_pos Real.goldenRatio_pos _)]
    exact (zpow_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by omega)
  have hpos : 0 < lambdaConst r - (Nat.fib (r - 1) : ℝ) * φ ^ (-(r : ℤ)) := by
    rw [hdiff]; exact div_pos (by linarith [(abs_lt.mp habs).1]) (by positivity)
  linarith

private lemma shift_upper_bound_lt_lambdaConst {r t : ℕ} (hrt : r ≤ t) :
    φ ^ (-(t : ℤ)) * (φ⁻¹ * Nat.fib t + Nat.fib (t - r + 2) - 1) < lambdaConst r := by
  set s := t - r + 2; have hphi_pos := Real.goldenRatio_pos
  have h1 : φ ^ (-(t : ℤ)) * (φ⁻¹ * φ ^ t) = φ⁻¹ := by
    rw [← mul_assoc, mul_comm (φ ^ (-(t : ℤ))), mul_assoc, ← zpow_natCast, phi_zpow_add,
      neg_add_cancel, zpow_zero, mul_one]
  have h2 : φ ^ (-(t : ℤ)) * (φ⁻¹ * ψ ^ t) =
      φ ^ (-(t : ℤ)) * ((-1 : ℝ) ^ t * φ ^ (-(t : ℤ) - 1)) := by
    rw [goldenConj_pow_eq, ← zpow_neg_one]
    calc _ = φ ^ (-(t : ℤ)) * ((-1 : ℝ) ^ t * (φ ^ (-1 : ℤ) * φ ^ (-(t : ℤ)))) := by ring
      _ = _ := by rw [phi_zpow_add, show (-1 : ℤ) + -(t : ℤ) = -(t : ℤ) - 1 by ring]
  have h3 : φ ^ (-(t : ℤ)) * φ ^ s = φ ^ (2 - (r : ℤ)) := by
    rw [← zpow_natCast, phi_zpow_add, show -(t : ℤ) + (s : ℤ) = 2 - (r : ℤ) by omega]
  have h4 : φ ^ (-(t : ℤ)) * ψ ^ s = φ ^ (-(t : ℤ)) * ((-1 : ℝ) ^ s * φ ^ (-(s : ℤ))) := by
    rw [goldenConj_pow_eq]
  have hdiff : lambdaConst r - φ ^ (-(t : ℤ)) * (φ⁻¹ * Nat.fib t + Nat.fib s - 1) =
      φ ^ (-(t : ℤ)) * (1 + ((-1 : ℝ) ^ t * φ ^ (-(t : ℤ) - 1) +
        (-1 : ℝ) ^ s * φ ^ (-(s : ℤ))) / √5) := by
    rw [lambdaConst_def, Real.coe_fib_eq t, Real.coe_fib_eq s]
    calc _ = (φ⁻¹ + φ ^ (2 - (r : ℤ)) -
          (φ ^ (-(t : ℤ)) * (φ⁻¹ * φ ^ t) - φ ^ (-(t : ℤ)) * (φ⁻¹ * ψ ^ t) +
            (φ ^ (-(t : ℤ)) * φ ^ s - φ ^ (-(t : ℤ)) * ψ ^ s))) / √5 + φ ^ (-(t : ℤ)) := by ring
      _ = _ := by rw [h1, h2, h3, h4]; ring
  have habs1 : |(-1 : ℝ) ^ t * φ ^ (-(t : ℤ) - 1)| < 1 := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (zpow_pos hphi_pos _),
      ← zpow_zero φ]
    exact (zpow_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by omega)
  have habs2 : |(-1 : ℝ) ^ s * φ ^ (-(s : ℤ))| < 1 := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (zpow_pos hphi_pos _),
      ← zpow_zero φ]
    exact (zpow_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by omega)
  have h2lt : (2 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hbrack : 0 < 1 + ((-1 : ℝ) ^ t * φ ^ (-(t : ℤ) - 1) +
      (-1 : ℝ) ^ s * φ ^ (-(s : ℤ))) / √5 := by
    rw [show 1 + ((-1 : ℝ) ^ t * φ ^ (-(t : ℤ) - 1) + (-1 : ℝ) ^ s * φ ^ (-(s : ℤ))) / √5 =
        (√5 + ((-1 : ℝ) ^ t * φ ^ (-(t : ℤ) - 1) + (-1 : ℝ) ^ s * φ ^ (-(s : ℤ)))) / √5 by
          field_simp]
    exact div_pos (by linarith [(abs_lt.mp habs1).1, (abs_lt.mp habs2).1]) (by positivity)
  have hpos : 0 < lambdaConst r - φ ^ (-(t : ℤ)) * (φ⁻¹ * Nat.fib t + Nat.fib s - 1) := by
    rw [hdiff]; exact mul_pos (zpow_pos hphi_pos _) hbrack
  linarith

/-- Index preservation under exact Fibonacci shift: for `4 ≤ r`, `2 ≤ n`, `r - 1 ≤ τ(n)`, and
`Λ_r < ε_n`, the shifted integer `N = n + (-1)^(τ(n) + 1 - r) * F_{r - 1}` has the same
canonical index `τ(N) = τ(n)`. -/
theorem canonicalIndex_shift_eq {r n N : ℕ} (hr : 4 ≤ r) (hn : 2 ≤ n)
    (ht : r - 1 ≤ canonicalIndex n) (heps : lambdaConst r < eps n)
    (hN : (N : ℤ) = (n : ℤ) + (-1 : ℤ) ^ (canonicalIndex n + 1 - r) * Nat.fib (r - 1)) :
    canonicalIndex N = canonicalIndex n := by
  obtain ⟨ha1, hab, hbF, hn_eq⟩ := canonicalRep_spec hn
  set t := canonicalIndex n; set a := canonicalA n; set b := canonicalB n
  have ht2 : 2 ≤ t := by omega
  have heps_f : eps n = φ ^ (-(t : ℤ)) * (φ * b - a) := eps_eq_formula hn
  rcases eq_or_lt_of_le ht with htr | htr
  · have ht_eq : t = r - 1 := htr.symm
    have hN_nat : N = n + Nat.fib t := by
      have hpow0 : t + 1 - r = 0 := by omega
      have hN' : (N : ℤ) = (n : ℤ) + (Nat.fib t : ℤ) := by
        have h1 := hN
        change (N : ℤ) = (n : ℤ) + (-1 : ℤ) ^ (t + 1 - r) * Nat.fib (r - 1) at h1
        rw [hpow0, pow_zero, one_mul, ← ht_eq] at h1
        exact h1
      exact_mod_cast hN'
    have hab_lt : a < b := by
      by_contra hge
      have hle : eps n ≤ (Nat.fib (r - 1) : ℝ) * φ ^ (-(r : ℤ)) := by
        rw [heps_f, show a = b by omega]
        have haF : (b : ℝ) ≤ Nat.fib (r - 1) := by exact_mod_cast ht_eq ▸ hbF
        have hstep : φ ^ (-(t : ℤ)) * (φ * b - b) = (b : ℝ) * φ ^ (-(r : ℤ)) := by
          rw [show φ * (b : ℝ) - b = (φ - 1) * b by ring,
            show φ - 1 = φ⁻¹ by linarith [goldenRatio_eq_one_add_inv], ← zpow_neg_one]
          calc _ = (b : ℝ) * (φ ^ (-(t : ℤ)) * φ ^ (-1 : ℤ)) := by ring
            _ = (b : ℝ) * φ ^ (-(r : ℤ)) := by
                rw [phi_zpow_add, show -(t : ℤ) + -1 = -(r : ℤ) by omega]
        rw [hstep]
        exact mul_le_mul_of_nonneg_right haF (zpow_pos Real.goldenRatio_pos _).le
      exact absurd (lt_of_lt_of_le heps hle)
        (not_lt_of_ge (fib_mul_phi_zpow_neg_lt_lambdaConst hr).le)
    exact canonicalIndex_eq_of_rep (a := a + 1) (b := b) ht2 (by omega) (by omega) hbF
      (by rw [hN_nat, hn_eq]; ring)
  · have hrt : r ≤ t := by omega
    set s := t - r + 2
    have hba : Nat.fib s ≤ b - a := by
      by_contra hlt
      have hba_le : (b : ℝ) - a ≤ (Nat.fib s : ℝ) - 1 := by
        have h2 : (b : ℤ) - a + 1 ≤ Nat.fib s := by omega
        have h1 : (b : ℝ) - a + 1 ≤ Nat.fib s := by exact_mod_cast h2
        linarith
      have hb_r : (b : ℝ) ≤ Nat.fib t := by exact_mod_cast hbF
      have hlin : φ * (b : ℝ) - a ≤ φ⁻¹ * Nat.fib t + Nat.fib s - 1 := by
        have hphi1 : φ * (b : ℝ) - a = φ⁻¹ * b + (b - a) := by
          nlinarith [goldenRatio_eq_one_add_inv]
        have hinv_pos : (0 : ℝ) ≤ φ⁻¹ := (inv_pos.mpr Real.goldenRatio_pos).le
        nlinarith
      have heps_le : eps n ≤ φ ^ (-(t : ℤ)) * (φ⁻¹ * Nat.fib t + Nat.fib s - 1) := by
        rw [heps_f]; exact mul_le_mul_of_nonneg_left hlin (zpow_pos Real.goldenRatio_pos _).le
      exact absurd (lt_of_lt_of_le heps heps_le)
        (not_lt_of_ge (shift_upper_bound_lt_lambdaConst hrt).le)
    have hfib_s : Nat.fib s = Nat.fib (t - r) + Nat.fib (t - r + 1) := Nat.fib_add_two
    let a' : ℕ := a + Nat.fib (t - r); let b' : ℕ := b - Nat.fib (t - r + 1)
    have hN_z : (N : ℤ) = (a' : ℤ) * Nat.fib t + (b' : ℤ) * Nat.fib (t - 1) := by
      have hb_sub : (b' : ℤ) = (b : ℤ) - Nat.fib (t - r + 1) := by dsimp [b']; omega
      have ha_add : (a' : ℤ) = (a : ℤ) + Nat.fib (t - r) := Nat.cast_add a (Nat.fib (t - r))
      have hn_z : (n : ℤ) = (a : ℤ) * Nat.fib t + (b : ℤ) * Nat.fib (t - 1) := by
        exact_mod_cast hn_eq
      rw [hN, hn_z, ha_add, hb_sub, ← fib_cross_identity (by omega) hrt]; ring
    have hN_rep : N = a' * Nat.fib t + b' * Nat.fib (t - 1) := by exact_mod_cast hN_z
    exact canonicalIndex_eq_of_rep (a := a') (b := b') ht2 (by omega) (by omega) (by omega) hN_rep

/-- **Exact Shift Lemma**: for `4 ≤ r`, `2 ≤ n`, `r - 1 ≤ τ(n)`, and `Λ_r < ε_n`, the shifted
integer `N = n + (-1)^(τ(n) + 1 - r) * F_{r - 1} ≥ 2` has the same `D`/`U` type as `n`. -/
theorem exact_shift {r n N : ℕ} (hr : 4 ≤ r) (hn : 2 ≤ n)
    (ht : r - 1 ≤ canonicalIndex n) (heps : lambdaConst r < eps n) (hN2 : 2 ≤ N)
    (hN : (N : ℤ) = (n : ℤ) + (-1 : ℤ) ^ (canonicalIndex n + 1 - r) * Nat.fib (r - 1)) :
    (n ∈ downSet ↔ N ∈ downSet) ∧ (n ∈ upSet ↔ N ∈ upSet) := by
  have hidx := canonicalIndex_shift_eq hr hn ht heps hN
  simp only [mem_downSet_iff, mem_upSet_iff, hidx, hn, hN2, true_and]

end ExactShift

/-! ### 2. Small canonical sets and type assignments -/
section SmallTypes

private lemma down_le {n : ℕ} (h : n ∈ downSet) : 2 ≤ n := (mem_downSet_iff.mp h).1
private lemma down_even {n : ℕ} (h : n ∈ downSet) : Even (canonicalIndex n) :=
  (mem_downSet_iff.mp h).2
private lemma up_le {n : ℕ} (h : n ∈ upSet) : 2 ≤ n := (mem_upSet_iff.mp h).1
private lemma up_odd {n : ℕ} (h : n ∈ upSet) : Odd (canonicalIndex n) := (mem_upSet_iff.mp h).2

/-- Membership in `D` from a canonical representation with even index `t ≥ 2`. -/
theorem mem_downSet_of_rep {n a b t : ℕ} (ht : 2 ≤ t) (heven : Even t)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ Nat.fib t)
    (hn : n = a * Nat.fib t + b * Nat.fib (t - 1)) : n ∈ downSet := by
  have hmem : n ∈ canonicalSet t := by rw [canonicalSet_def]; exact ⟨a, b, ha, hab, hb, hn⟩
  have hc := (mem_canonicalSet_iff ht).mp hmem
  exact mem_downSet_iff.mpr ⟨hc.1, hc.2 ▸ heven⟩

/-- Membership in `U` from a canonical representation with odd index `t ≥ 2`. -/
theorem mem_upSet_of_rep {n a b t : ℕ} (ht : 2 ≤ t) (hodd : Odd t)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ Nat.fib t)
    (hn : n = a * Nat.fib t + b * Nat.fib (t - 1)) : n ∈ upSet := by
  have hmem : n ∈ canonicalSet t := by rw [canonicalSet_def]; exact ⟨a, b, ha, hab, hb, hn⟩
  have hc := (mem_canonicalSet_iff ht).mp hmem
  exact mem_upSet_iff.mpr ⟨hc.1, hc.2 ▸ hodd⟩

/-- Exact block `S₂ = {2}`. -/
theorem canonicalSet_two : canonicalSet 2 = {2} := by
  ext n; rw [canonicalSet_def]; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, b, ha, hab, hb, rfl⟩
    simp only [Nat.reduceSub, show Nat.fib 2 = 1 by decide, show Nat.fib 1 = 1 by decide] at hb ⊢
    omega
  · rintro rfl; exact ⟨1, 1, by decide, by decide, by decide, by decide⟩

/-- Exact block `S₃ = {3, 4, 6}`. -/
theorem canonicalSet_three : canonicalSet 3 = {3, 4, 6} := by
  ext n; rw [canonicalSet_def]
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, b, ha, hab, hb, rfl⟩
    simp only [Nat.reduceSub, show Nat.fib 3 = 2 by decide, show Nat.fib 2 = 1 by decide] at hb ⊢
    interval_cases b <;> interval_cases a <;> omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, 1, by decide, by decide, by decide, by decide⟩
    · exact ⟨1, 2, by decide, by decide, by decide, by decide⟩
    · exact ⟨2, 2, by decide, by decide, by decide, by decide⟩

/-- Exact block `S₄ = {5, 7, 9, 10, 12, 15}`. -/
theorem canonicalSet_four : canonicalSet 4 = {5, 7, 9, 10, 12, 15} := by
  ext n; rw [canonicalSet_def]
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, b, ha, hab, hb, rfl⟩
    simp only [Nat.reduceSub, show Nat.fib 4 = 3 by decide, show Nat.fib 3 = 2 by decide] at hb ⊢
    interval_cases b <;> interval_cases a <;> omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨1, 1, by decide, by decide, by decide, by decide⟩
    · exact ⟨1, 2, by decide, by decide, by decide, by decide⟩
    · exact ⟨1, 3, by decide, by decide, by decide, by decide⟩
    · exact ⟨2, 2, by decide, by decide, by decide, by decide⟩
    · exact ⟨2, 3, by decide, by decide, by decide, by decide⟩
    · exact ⟨3, 3, by decide, by decide, by decide, by decide⟩

/-- The smallest integer `2` belongs to `D`. -/
theorem two_mem_downSet : 2 ∈ downSet :=
  mem_downSet_of_rep (a := 1) (b := 1) (t := 2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Small type assignments for canonical indices `3, 4, 6, 5, 7`. -/
theorem small_types :
    ({3, 4, 6} : Set ℕ) ⊆ upSet ∧
      ({5, 7, 9, 10, 12, 15} : Set ℕ) ⊆ downSet ∧
      ({13, 18, 23, 26, 31, 36, 41} : Set ℕ) ⊆ downSet ∧
      {n : ℕ | ∃ a b, 1 ≤ a ∧ a ≤ b ∧ b ≤ 5 ∧ n = 5 * a + 3 * b} ⊆ upSet ∧
      ({21, 37, 42} : Set ℕ) ⊆ upSet := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    have hc := (mem_canonicalSet_iff (t := 3) (by decide)).mp (canonicalSet_three.symm ▸ hn)
    exact mem_upSet_iff.mpr ⟨hc.1, hc.2 ▸ (by decide : Odd 3)⟩
  · intro n hn
    have hc := (mem_canonicalSet_iff (t := 4) (by decide)).mp (canonicalSet_four.symm ▸ hn)
    exact mem_downSet_iff.mpr ⟨hc.1, hc.2 ▸ (by decide : Even 4)⟩
  · intro n hn; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_downSet_of_rep (a := 1) (b := 1) (t := 6) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    · exact mem_downSet_of_rep (a := 1) (b := 2) (t := 6) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    · exact mem_downSet_of_rep (a := 1) (b := 3) (t := 6) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    · exact mem_downSet_of_rep (a := 2) (b := 2) (t := 6) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    · exact mem_downSet_of_rep (a := 2) (b := 3) (t := 6) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    · exact mem_downSet_of_rep (a := 2) (b := 4) (t := 6) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    · exact mem_downSet_of_rep (a := 2) (b := 5) (t := 6) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
  · rintro n ⟨a, b, ha, hab, hb, rfl⟩
    exact mem_upSet_of_rep (a := a) (b := b) (t := 5) (by decide) (by decide) ha hab
      (by simpa [show Nat.fib 5 = 5 by decide] using hb)
      (by rw [show Nat.fib 5 = 5 by decide, show Nat.fib 4 = 3 by decide]; ring)
  · intro n hn; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases hn with rfl | rfl | rfl
    · exact mem_upSet_of_rep (a := 1) (b := 1) (t := 7) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    · exact mem_upSet_of_rep (a := 1) (b := 3) (t := 7) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    · exact mem_upSet_of_rep (a := 2) (b := 2) (t := 7) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)

end SmallTypes

/-! ### 3. Golden-ratio power arithmetic and fractional-part shift helpers -/
section GoldenArith

private lemma sqrt5_sq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private lemma mul_sqrt5_lt {a b : ℝ} (hb : 0 ≤ b) (h : 5 * a ^ 2 < b ^ 2) : a * √5 < b :=
  lt_of_pow_lt_pow_left₀ 2 hb (by rw [mul_pow, sqrt5_sq]; linarith)

private lemma lt_mul_sqrt5 {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 < 5 * b ^ 2) : a < b * √5 :=
  lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hb (Real.sqrt_nonneg 5))
    (by rw [mul_pow, sqrt5_sq]; linarith)

private lemma phi_eq_sqrt5 : φ = (1 + √5) / 2 := rfl
private lemma phi_inv_eq_sqrt5 : φ⁻¹ = (√5 - 1) / 2 := by
  linarith [goldenRatio_eq_one_add_inv, phi_eq_sqrt5]

private lemma phi_zpow_rec (k : ℤ) : φ ^ (k - 2) = φ ^ k - φ ^ (k - 1) := by
  have h1 : φ ^ (k - 2) + φ ^ (k - 1) = φ ^ k := calc
    φ ^ (k - 2) + φ ^ (k - 1) = φ ^ (k - 2) * (1 + φ) := by
      rw [mul_add, mul_one, show φ ^ (k - 2) * φ = φ ^ (k - 2) * φ ^ (1 : ℤ) by rw [zpow_one],
        phi_zpow_add, show k - 2 + 1 = k - 1 by ring]
    _ = φ ^ (k - 2) * φ ^ (2 : ℤ) := by rw [zpow_two, ← sq, Real.goldenRatio_sq]; ring
    _ = φ ^ k := by rw [phi_zpow_add, show k - 2 + 2 = k by ring]
  linarith

private lemma phi_zpow_neg_two_eq : φ ^ (-2 : ℤ) = (3 - √5) / 2 := by
  have h := phi_zpow_rec 0
  rw [show (0 : ℤ) - 2 = -2 by norm_num, show (0 : ℤ) - 1 = -1 by norm_num,
    zpow_zero, zpow_neg_one, phi_inv_eq_sqrt5] at h; linarith

private lemma phi_zpow_neg_three_eq : φ ^ (-3 : ℤ) = √5 - 2 := by
  have h := phi_zpow_rec (-1)
  rw [show (-1 : ℤ) - 2 = -3 by norm_num, show (-1 : ℤ) - 1 = -2 by norm_num,
    zpow_neg_one, phi_inv_eq_sqrt5, phi_zpow_neg_two_eq] at h; linarith

private lemma phi_zpow_neg_four_eq : φ ^ (-4 : ℤ) = (7 - 3 * √5) / 2 := by
  have h := phi_zpow_rec (-2)
  rw [show (-2 : ℤ) - 2 = -4 by norm_num, show (-2 : ℤ) - 1 = -3 by norm_num,
    phi_zpow_neg_two_eq, phi_zpow_neg_three_eq] at h; linarith

private lemma phi_zpow_neg_five_eq : φ ^ (-5 : ℤ) = (5 * √5 - 11) / 2 := by
  have h := phi_zpow_rec (-3)
  rw [show (-3 : ℤ) - 2 = -5 by norm_num, show (-3 : ℤ) - 1 = -4 by norm_num,
    phi_zpow_neg_three_eq, phi_zpow_neg_four_eq] at h; linarith

private lemma phi_zpow_neg_six_eq : φ ^ (-6 : ℤ) = 9 - 4 * √5 := by
  have h := phi_zpow_rec (-4)
  rw [show (-4 : ℤ) - 2 = -6 by norm_num, show (-4 : ℤ) - 1 = -5 by norm_num,
    phi_zpow_neg_four_eq, phi_zpow_neg_five_eq] at h; linarith

private lemma phi_zpow_neg_seven_eq : φ ^ (-7 : ℤ) = (13 * √5 - 29) / 2 := by
  have h := phi_zpow_rec (-5)
  rw [show (-5 : ℤ) - 2 = -7 by norm_num, show (-5 : ℤ) - 1 = -6 by norm_num,
    phi_zpow_neg_five_eq, phi_zpow_neg_six_eq] at h; linarith

private lemma phi_neg_add_three : φ ^ (-3 : ℤ) + φ ^ (-2 : ℤ) = φ⁻¹ := by
  rw [phi_zpow_neg_three_eq, phi_zpow_neg_two_eq, phi_inv_eq_sqrt5]; ring
private lemma phi_neg_add_four : φ ^ (-4 : ℤ) + φ ^ (-3 : ℤ) = φ ^ (-2 : ℤ) := by
  rw [phi_zpow_neg_four_eq, phi_zpow_neg_three_eq, phi_zpow_neg_two_eq]; ring
private lemma phi_neg_add_five : φ ^ (-5 : ℤ) + φ ^ (-4 : ℤ) = φ ^ (-3 : ℤ) := by
  rw [phi_zpow_neg_five_eq, phi_zpow_neg_four_eq, phi_zpow_neg_three_eq]; ring
private lemma phi_neg_add_six : φ ^ (-6 : ℤ) + φ ^ (-5 : ℤ) = φ ^ (-4 : ℤ) := by
  rw [phi_zpow_neg_six_eq, phi_zpow_neg_five_eq, phi_zpow_neg_four_eq]; ring

private lemma alphaConst_eq_sqrt5 : alphaConst = (5 - √5) / 10 := by
  have hs := sqrt5_sq; have hne : (√5 : ℝ) ≠ 0 := by positivity
  rw [alphaConst_def, phi_inv_eq_sqrt5]; field_simp; nlinarith

private lemma betaConst_eq_sqrt5 : betaConst = (5 + √5) / 10 := by
  linarith [alphaConst_add_betaConst, alphaConst_eq_sqrt5]

private lemma lambdaConst_four_eq : lambdaConst 4 = √5 / 5 := by
  have hs := sqrt5_sq; have hne : (√5 : ℝ) ≠ 0 := by positivity
  rw [lambdaConst_def, show (2 - ((4 : ℕ) : ℤ)) = -2 by norm_num,
    phi_inv_eq_sqrt5, phi_zpow_neg_two_eq]; field_simp; nlinarith

private lemma lambdaConst_five_eq : lambdaConst 5 = φ ^ (-2 : ℤ) := by
  have hs := sqrt5_sq; have hne : (√5 : ℝ) ≠ 0 := by positivity
  rw [lambdaConst_def, show (2 - ((5 : ℕ) : ℤ)) = -3 by norm_num,
    phi_inv_eq_sqrt5, phi_zpow_neg_three_eq, phi_zpow_neg_two_eq]; field_simp; nlinarith

private lemma lambdaConst_six_eq : lambdaConst 6 = (3 * √5 - 5) / 5 := by
  have hs := sqrt5_sq; have hne : (√5 : ℝ) ≠ 0 := by positivity
  rw [lambdaConst_def, show (2 - ((6 : ℕ) : ℤ)) = -4 by norm_num,
    phi_inv_eq_sqrt5, phi_zpow_neg_four_eq]; field_simp; nlinarith

private lemma lambdaConst_seven_eq : lambdaConst 7 = (30 - 12 * √5) / 10 := by
  have hs := sqrt5_sq; have hne : (√5 : ℝ) ≠ 0 := by positivity
  rw [lambdaConst_def, show (2 - ((7 : ℕ) : ℤ)) = -5 by norm_num,
    phi_inv_eq_sqrt5, phi_zpow_neg_five_eq]; field_simp; nlinarith

private lemma lambdaConst_eight_eq : lambdaConst 8 = (17 * √5 - 35) / 10 := by
  have hs := sqrt5_sq; have hne : (√5 : ℝ) ≠ 0 := by positivity
  rw [lambdaConst_def, show (2 - ((8 : ℕ) : ℤ)) = -6 by norm_num,
    phi_inv_eq_sqrt5, phi_zpow_neg_six_eq]; field_simp; nlinarith

private lemma phi_zpow_neg_three_lt_alpha : φ ^ (-3 : ℤ) < alphaConst := by
  rw [phi_zpow_neg_three_eq, alphaConst_eq_sqrt5]
  linarith [mul_sqrt5_lt (a := 11) (b := 25) (by norm_num) (by norm_num)]

private lemma phi_zpow_neg_four_lt_alpha : φ ^ (-4 : ℤ) < alphaConst :=
  ((zpow_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by norm_num)).trans
    phi_zpow_neg_three_lt_alpha

private lemma beta_add_phi_neg_five_lt_one : betaConst + φ ^ (-5 : ℤ) < 1 := by
  rw [betaConst_eq_sqrt5, phi_zpow_neg_five_eq]
  linarith [mul_sqrt5_lt (a := 26) (b := 60) (by norm_num) (by norm_num)]

private lemma fib_mul_phi_inv {k : ℕ} (hk : 1 ≤ k) :
    (Nat.fib k : ℝ) * φ⁻¹ = Nat.fib (k - 1) + (-1 : ℝ) ^ (k + 1) * φ ^ (-(k : ℤ)) := by
  have hmul := congrArg (· * φ⁻¹) (fib_sub_goldenRatio_mul_fib hk)
  have hpow : φ ^ (1 - (k : ℤ)) * φ⁻¹ = φ ^ (-(k : ℤ)) := by
    rw [← zpow_neg_one, phi_zpow_add, show 1 - (k : ℤ) + -1 = -(k : ℤ) by ring]
  rw [sub_mul, mul_right_comm, mul_inv_cancel₀ Real.goldenRatio_ne_zero, one_mul,
    mul_assoc, hpow] at hmul
  linarith

private lemma delta_add_fib (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    delta (n + Nat.fib k) = Int.fract (delta n + (-1 : ℝ) ^ (k + 1) * φ ^ (-(k : ℤ))) := by
  rw [delta_add_nat, mul_comm φ⁻¹, fib_mul_phi_inv hk,
    show delta n + ((Nat.fib (k - 1) : ℝ) + (-1 : ℝ) ^ (k + 1) * φ ^ (-(k : ℤ))) =
      (delta n + (-1 : ℝ) ^ (k + 1) * φ ^ (-(k : ℤ))) + (Nat.fib (k - 1) : ℤ) by push_cast; ring,
    Int.fract_add_intCast]

private lemma delta_add_two (n : ℕ) : delta (n + 2) = Int.fract (delta n + φ ^ (-3 : ℤ)) := by
  rw [show (2 : ℕ) = Nat.fib 3 by decide, delta_add_fib n (by decide),
    show (-1 : ℝ) ^ (3 + 1) = 1 by norm_num, one_mul, show -((3 : ℕ) : ℤ) = -3 by norm_num]

private lemma delta_add_three (n : ℕ) : delta (n + 3) = Int.fract (delta n - φ ^ (-4 : ℤ)) := by
  rw [show (3 : ℕ) = Nat.fib 4 by decide, delta_add_fib n (by decide),
    show (-1 : ℝ) ^ (4 + 1) = -1 by norm_num, show -((4 : ℕ) : ℤ) = -4 by norm_num]; ring_nf

private lemma delta_add_five (n : ℕ) : delta (n + 5) = Int.fract (delta n + φ ^ (-5 : ℤ)) := by
  rw [show (5 : ℕ) = Nat.fib 5 by decide, delta_add_fib n (by decide),
    show (-1 : ℝ) ^ (5 + 1) = 1 by norm_num, one_mul, show -((5 : ℕ) : ℤ) = -5 by norm_num]

private lemma delta_add_eight (n : ℕ) : delta (n + 8) = Int.fract (delta n - φ ^ (-6 : ℤ)) := by
  rw [show (8 : ℕ) = Nat.fib 6 by decide, delta_add_fib n (by decide),
    show (-1 : ℝ) ^ (6 + 1) = -1 by norm_num, show -((6 : ℕ) : ℤ) = -6 by norm_num]; ring_nf

private lemma delta_add_thirteen (n : ℕ) :
    delta (n + 13) = Int.fract (delta n + φ ^ (-7 : ℤ)) := by
  rw [show (13 : ℕ) = Nat.fib 7 by decide, delta_add_fib n (by decide),
    show (-1 : ℝ) ^ (7 + 1) = 1 by norm_num, one_mul, show -((7 : ℕ) : ℤ) = -7 by norm_num]

private lemma delta_sub_three {n : ℕ} (hn : 3 ≤ n) :
    delta (n - 3) = Int.fract (delta n + φ ^ (-4 : ℤ)) := by
  have h3 := fib_mul_phi_inv (k := 4) (by decide)
  rw [show Nat.fib 4 = 3 by decide, show Nat.fib 3 = 2 by decide,
    show (-1 : ℝ) ^ (4 + 1) = -1 by norm_num, show -((4 : ℕ) : ℤ) = -4 by norm_num] at h3
  rw [delta_add_int (show ((n - 3 : ℕ) : ℤ) = (n : ℤ) + (-3 : ℤ) by omega),
    show delta n + φ⁻¹ * ((-3 : ℤ) : ℝ) = (delta n + φ ^ (-4 : ℤ)) + (-2 : ℤ) by
      push_cast; linarith, Int.fract_add_intCast]

private lemma delta_add_four (n : ℕ) :
    delta (n + 4) = Int.fract (delta n + 2 * φ ^ (-3 : ℤ)) := by
  have h2 := fib_mul_phi_inv (k := 3) (by decide)
  rw [show Nat.fib 3 = 2 by decide, show Nat.fib 2 = 1 by decide,
    show (-1 : ℝ) ^ (3 + 1) = 1 by norm_num, show -((3 : ℕ) : ℤ) = -3 by norm_num] at h2
  rw [delta_add_nat,
    show delta n + φ⁻¹ * ((4 : ℕ) : ℝ) = (delta n + 2 * φ ^ (-3 : ℤ)) + (2 : ℤ) by
      push_cast; linarith, Int.fract_add_intCast]

private lemma one_sub_delta_sub_nat {M h : ℕ} (hM : h < M) :
    1 - delta (M - h) = Int.fract ((1 - delta M) + φ⁻¹ * h) := by
  have hpos := delta_pos_of_pos (show 1 ≤ M - h by omega)
  have hd : delta (M - h) = Int.fract (delta M - φ⁻¹ * h) := by
    rw [delta_add_int (show ((M - h : ℕ) : ℤ) = (M : ℤ) + (-(h : ℤ)) by omega)]; push_cast
    ring_nf
  have hne : Int.fract (delta M - φ⁻¹ * h) ≠ 0 := by rw [← hd]; exact hpos.ne'
  have hfn : Int.fract (-(delta M - φ⁻¹ * h)) = 1 - Int.fract (delta M - φ⁻¹ * h) :=
    Int.fract_neg hne
  rw [hd, ← hfn,
    show -(delta M - φ⁻¹ * h) = ((1 - delta M) + φ⁻¹ * h) + (-1 : ℤ) by push_cast; ring,
    Int.fract_add_intCast]

private lemma one_sub_delta_sub_fib {M k : ℕ} (hk : 1 ≤ k) (hM : Nat.fib k < M) :
    1 - delta (M - Nat.fib k) =
      Int.fract ((1 - delta M) + (-1 : ℝ) ^ (k + 1) * φ ^ (-(k : ℤ))) := by
  rw [one_sub_delta_sub_nat hM, mul_comm φ⁻¹, fib_mul_phi_inv hk,
    show (1 - delta M) + ((Nat.fib (k - 1) : ℝ) + (-1 : ℝ) ^ (k + 1) * φ ^ (-(k : ℤ))) =
      ((1 - delta M) + (-1 : ℝ) ^ (k + 1) * φ ^ (-(k : ℤ))) + (Nat.fib (k - 1) : ℤ) by
        push_cast; ring, Int.fract_add_intCast]

private lemma one_sub_delta_sub_two {M : ℕ} (hM : 2 < M) :
    1 - delta (M - 2) = Int.fract ((1 - delta M) + φ ^ (-3 : ℤ)) := by
  have h := one_sub_delta_sub_fib (M := M) (k := 3) (by decide)
    (by rw [show Nat.fib 3 = 2 by decide]; exact hM)
  rw [show Nat.fib 3 = 2 by decide, show (-1 : ℝ) ^ (3 + 1) = 1 by norm_num, one_mul,
    show -((3 : ℕ) : ℤ) = -3 by norm_num] at h; exact h

private lemma one_sub_delta_sub_three {M : ℕ} (hM : 3 < M) :
    1 - delta (M - 3) = Int.fract ((1 - delta M) - φ ^ (-4 : ℤ)) := by
  have h := one_sub_delta_sub_fib (M := M) (k := 4) (by decide)
    (by rw [show Nat.fib 4 = 3 by decide]; exact hM)
  rw [show Nat.fib 4 = 3 by decide, show (-1 : ℝ) ^ (4 + 1) = -1 by norm_num,
    show -((4 : ℕ) : ℤ) = -4 by norm_num] at h
  rwa [show (1 - delta M) + -1 * φ ^ (-4 : ℤ) = (1 - delta M) - φ ^ (-4 : ℤ) by ring] at h

private lemma one_sub_delta_sub_four {M : ℕ} (hM : 4 < M) :
    1 - delta (M - 4) = Int.fract ((1 - delta M) + 2 * φ ^ (-3 : ℤ)) := by
  have h2 := fib_mul_phi_inv (k := 3) (by decide)
  rw [show Nat.fib 3 = 2 by decide, show Nat.fib 2 = 1 by decide,
    show (-1 : ℝ) ^ (3 + 1) = 1 by norm_num, show -((3 : ℕ) : ℤ) = -3 by norm_num] at h2
  rw [one_sub_delta_sub_nat hM,
    show (1 - delta M) + φ⁻¹ * ((4 : ℕ) : ℝ) = ((1 - delta M) + 2 * φ ^ (-3 : ℤ)) + (2 : ℤ) by
      push_cast; linarith, Int.fract_add_intCast]

private lemma one_sub_delta_sub_five {M : ℕ} (hM : 5 < M) :
    1 - delta (M - 5) = Int.fract ((1 - delta M) + φ ^ (-5 : ℤ)) := by
  have h := one_sub_delta_sub_fib (M := M) (k := 5) (by decide)
    (by rw [show Nat.fib 5 = 5 by decide]; exact hM)
  rw [show Nat.fib 5 = 5 by decide, show (-1 : ℝ) ^ (5 + 1) = 1 by norm_num, one_mul,
    show -((5 : ℕ) : ℤ) = -5 by norm_num] at h; exact h

private lemma fract_eq_sub_one {y : ℝ} (h1 : 1 ≤ y) (h2 : y < 2) : Int.fract y = y - 1 := by
  conv_lhs => rw [show y = (y - 1) + (1 : ℤ) by push_cast; ring]
  rw [Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]

private lemma fract_eq_add_one {y : ℝ} (h1 : -1 ≤ y) (h2 : y < 0) : Int.fract y = y + 1 := by
  conv_lhs => rw [show y = (y + 1) + (-1 : ℤ) by push_cast; ring]
  rw [Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]

end GoldenArith

/-! ### 4. Exceptional configurations `P₁ .. P₆` -/
section ExceptionalConfigurations

/-- Phase threshold `γ_r = α + φ ^ (1 - r)` used to isolate exceptional configurations. -/
noncomputable def gammaConst (r : ℕ) : ℝ := alphaConst + Real.goldenRatio ^ (1 - (r : ℤ))

theorem gammaConst_def (r : ℕ) :
    gammaConst r = alphaConst + Real.goldenRatio ^ (1 - (r : ℤ)) := by rfl

/-- Occurrence set of configuration `P₁ = (D₀, U₅, U₈)`. -/
def occP1 : Set ℕ := {n | 2 ≤ n ∧ n ∈ downSet ∧ n + 5 ∈ upSet ∧ n + 8 ∈ upSet}
theorem occP1_def :
    occP1 = {n | 2 ≤ n ∧ n ∈ downSet ∧ n + 5 ∈ upSet ∧ n + 8 ∈ upSet} := by rfl
@[simp] theorem mem_occP1_iff {n : ℕ} :
    n ∈ occP1 ↔ 2 ≤ n ∧ n ∈ downSet ∧ n + 5 ∈ upSet ∧ n + 8 ∈ upSet := by rfl

/-- Occurrence set of configuration `P₂ = (U_{-3}, U₀, D₅)`. -/
def occP2 : Set ℕ := {n | 5 ≤ n ∧ n - 3 ∈ upSet ∧ n ∈ upSet ∧ n + 5 ∈ downSet}
theorem occP2_def :
    occP2 = {n | 5 ≤ n ∧ n - 3 ∈ upSet ∧ n ∈ upSet ∧ n + 5 ∈ downSet} := by rfl
@[simp] theorem mem_occP2_iff {n : ℕ} :
    n ∈ occP2 ↔ 5 ≤ n ∧ n - 3 ∈ upSet ∧ n ∈ upSet ∧ n + 5 ∈ downSet := by rfl

/-- Occurrence set of configuration `P₃ = (U₀, D₃, D₅)`. -/
def occP3 : Set ℕ := {n | 2 ≤ n ∧ n ∈ upSet ∧ n + 3 ∈ downSet ∧ n + 5 ∈ downSet}
theorem occP3_def :
    occP3 = {n | 2 ≤ n ∧ n ∈ upSet ∧ n + 3 ∈ downSet ∧ n + 5 ∈ downSet} := by rfl
@[simp] theorem mem_occP3_iff {n : ℕ} :
    n ∈ occP3 ↔ 2 ≤ n ∧ n ∈ upSet ∧ n + 3 ∈ downSet ∧ n + 5 ∈ downSet := by rfl

/-- Occurrence set of configuration `P₄ = (D₀, D₃, U₈)`. -/
def occP4 : Set ℕ := {n | 2 ≤ n ∧ n ∈ downSet ∧ n + 3 ∈ downSet ∧ n + 8 ∈ upSet}
theorem occP4_def :
    occP4 = {n | 2 ≤ n ∧ n ∈ downSet ∧ n + 3 ∈ downSet ∧ n + 8 ∈ upSet} := by rfl
@[simp] theorem mem_occP4_iff {n : ℕ} :
    n ∈ occP4 ↔ 2 ≤ n ∧ n ∈ downSet ∧ n + 3 ∈ downSet ∧ n + 8 ∈ upSet := by rfl

/-- Occurrence set of configuration `P₅ = (D₀, U₃, U₁₃)`. -/
def occP5 : Set ℕ := {n | 2 ≤ n ∧ n ∈ downSet ∧ n + 3 ∈ upSet ∧ n + 13 ∈ upSet}
theorem occP5_def :
    occP5 = {n | 2 ≤ n ∧ n ∈ downSet ∧ n + 3 ∈ upSet ∧ n + 13 ∈ upSet} := by rfl
@[simp] theorem mem_occP5_iff {n : ℕ} :
    n ∈ occP5 ↔ 2 ≤ n ∧ n ∈ downSet ∧ n + 3 ∈ upSet ∧ n + 13 ∈ upSet := by rfl

/-- Occurrence set of configuration `P₆ = (U₀, U₂, D₁₃)`. -/
def occP6 : Set ℕ := {n | 2 ≤ n ∧ n ∈ upSet ∧ n + 2 ∈ upSet ∧ n + 13 ∈ downSet}
theorem occP6_def :
    occP6 = {n | 2 ≤ n ∧ n ∈ upSet ∧ n + 2 ∈ upSet ∧ n + 13 ∈ downSet} := by rfl
@[simp] theorem mem_occP6_iff {n : ℕ} :
    n ∈ occP6 ↔ 2 ≤ n ∧ n ∈ upSet ∧ n + 2 ∈ upSet ∧ n + 13 ∈ downSet := by rfl

private lemma gamma_five_eq : gammaConst 5 = (20 - 8 * √5) / 5 := by
  rw [gammaConst_def, show (1 - ((5 : ℕ) : ℤ)) = -4 by norm_num, alphaConst_eq_sqrt5,
    phi_zpow_neg_four_eq]; ring
private lemma gamma_six_eq : gammaConst 6 = (12 * √5 - 25) / 5 := by
  rw [gammaConst_def, show (1 - ((6 : ℕ) : ℤ)) = -5 by norm_num, alphaConst_eq_sqrt5,
    phi_zpow_neg_five_eq]; ring
private lemma gamma_seven_eq : gammaConst 7 = (95 - 41 * √5) / 10 := by
  rw [gammaConst_def, show (1 - ((7 : ℕ) : ℤ)) = -6 by norm_num, alphaConst_eq_sqrt5,
    phi_zpow_neg_six_eq]; ring
private lemma gamma_eight_eq : gammaConst 8 = (32 * √5 - 70) / 5 := by
  rw [gammaConst_def, show (1 - ((8 : ℕ) : ℤ)) = -7 by norm_num, alphaConst_eq_sqrt5,
    phi_zpow_neg_seven_eq]; ring

private lemma lambda_lt_gamma_five : lambdaConst 5 < gammaConst 5 := by
  rw [lambdaConst_five_eq, phi_zpow_neg_two_eq, gamma_five_eq]
  linarith [mul_sqrt5_lt (a := 11) (b := 25) (by norm_num) (by norm_num)]
private lemma lambda_lt_gamma_six : lambdaConst 6 < gammaConst 6 := by
  rw [lambdaConst_six_eq, gamma_six_eq]
  linarith [lt_mul_sqrt5 (a := 20) (b := 9) (by norm_num) (by norm_num)]
private lemma lambda_lt_gamma_seven : lambdaConst 7 < gammaConst 7 := by
  rw [lambdaConst_seven_eq, gamma_seven_eq]
  linarith [mul_sqrt5_lt (a := 29) (b := 65) (by norm_num) (by norm_num)]
private lemma lambda_lt_gamma_eight : lambdaConst 8 < gammaConst 8 := by
  rw [lambdaConst_eight_eq, gamma_eight_eq]
  linarith [lt_mul_sqrt5 (a := 105) (b := 47) (by norm_num) (by norm_num)]

private lemma phi_pow_three_eq : φ ^ 3 = 2 + √5 := by
  have h := goldenRatio_mul_fib_add_fib (s := 3) (by decide)
  rw [show Nat.fib 3 = 2 by decide, show Nat.fib 2 = 1 by decide] at h
  rw [← h, phi_eq_sqrt5]; push_cast; ring
private lemma phi_pow_four_eq : φ ^ 4 = (7 + 3 * √5) / 2 := by
  have h := goldenRatio_mul_fib_add_fib (s := 4) (by decide)
  rw [show Nat.fib 4 = 3 by decide, show Nat.fib 3 = 2 by decide] at h
  rw [← h, phi_eq_sqrt5]; push_cast; ring
private lemma phi_pow_five_eq : φ ^ 5 = (11 + 5 * √5) / 2 := by
  have h := goldenRatio_mul_fib_add_fib (s := 5) (by decide)
  rw [show Nat.fib 5 = 5 by decide, show Nat.fib 4 = 3 by decide] at h
  rw [← h, phi_eq_sqrt5]; push_cast; ring

private lemma gamma_seven_mul_phi_four_gt : 2 * φ - 1 < gammaConst 7 * φ ^ 4 := by
  have hs := sqrt5_sq; have h1 := mul_sqrt5_lt (a := 11) (b := 25) (by norm_num) (by norm_num)
  rw [gamma_seven_eq, phi_pow_four_eq, phi_eq_sqrt5]; nlinarith
private lemma gamma_six_mul_phi_three_gt : 2 * φ - 2 < gammaConst 6 * φ ^ 3 := by
  have hs := sqrt5_sq; have h1 := mul_sqrt5_lt (a := 2) (b := 5) (by norm_num) (by norm_num)
  rw [gamma_six_eq, phi_pow_three_eq, phi_eq_sqrt5]; nlinarith
private lemma gamma_eight_mul_phi_three_gt : 2 * φ - 2 < gammaConst 8 * φ ^ 3 := by
  have hs := sqrt5_sq; have h1 := mul_sqrt5_lt (a := 11) (b := 25) (by norm_num) (by norm_num)
  rw [gamma_eight_eq, phi_pow_three_eq, phi_eq_sqrt5]; nlinarith
private lemma gamma_eight_mul_phi_five_gt : 5 * φ - 5 < gammaConst 8 * φ ^ 5 := by
  have hs := sqrt5_sq; have h1 := mul_sqrt5_lt (a := 23) (b := 55) (by norm_num) (by norm_num)
  rw [gamma_eight_eq, phi_pow_five_eq, phi_eq_sqrt5]; nlinarith

private lemma eps_two_eq : eps 2 = φ ^ (-3 : ℤ) := by
  have hidx : canonicalIndex 2 = 2 :=
    ((mem_canonicalSet_iff (t := 2) (by decide)).mp (by rw [canonicalSet_two]; rfl)).2
  obtain ⟨ha1, hab, hbF, _⟩ := canonicalRep_spec (n := 2) (by decide)
  rw [hidx, show Nat.fib 2 = 1 by decide] at hbF
  rw [eps_eq_formula (by decide), hidx, show canonicalA 2 = 1 by omega,
    show canonicalB 2 = 1 by omega]; push_cast
  rw [show φ * 1 - 1 = φ⁻¹ by linarith [goldenRatio_eq_one_add_inv], ← zpow_neg_one,
    phi_zpow_add]; norm_num

private lemma mul_phi_pow_of_eps_gt {n t : ℕ} {c : ℝ} (hn : 2 ≤ n) (ht : canonicalIndex n = t)
    (heps : c < eps n) : c * φ ^ t < φ * (canonicalB n : ℝ) - canonicalA n := by
  rw [eps_eq_formula hn, ht] at heps
  have hpos : (0 : ℝ) < φ ^ t := pow_pos Real.goldenRatio_pos t
  have h := mul_lt_mul_of_pos_right heps hpos
  rwa [mul_comm (φ ^ (-(t : ℤ))), mul_assoc, zpow_neg, zpow_natCast,
    inv_mul_cancel₀ hpos.ne', mul_one] at h

private lemma down_gamma_seven_mem_pair {n : ℕ} (hnD : n ∈ downSet)
    (h8U : n + 8 ∈ upSet) (hgt : gammaConst 7 < delta n) : n = 9 ∨ n = 12 := by
  have hn2 := down_le hnD
  have heps : gammaConst 7 < eps n := by rwa [eps_eq_delta_of_mem_downSet hnD]
  have ht_lt : canonicalIndex n < 6 := by
    by_contra hge
    have hev : Even (canonicalIndex n + 1 - 7) := by
      obtain ⟨k, hk⟩ := down_even hnD; exact ⟨k - 3, by omega⟩
    have hshift : ((n + 8 : ℕ) : ℤ) =
        (n : ℤ) + (-1 : ℤ) ^ (canonicalIndex n + 1 - 7) * Nat.fib 6 := by
      rw [hev.neg_one_pow, one_mul, show Nat.fib 6 = 8 by decide]; push_cast; ring
    exact Set.disjoint_left.mp downSet_disjoint_upSet
      ((exact_shift (r := 7) (by decide) hn2 (by omega) (lambda_lt_gamma_seven.trans heps)
        (by omega) hshift).1.mp hnD) h8U
  have ht2 := two_le_canonicalIndex hn2; obtain ⟨k, hk⟩ := down_even hnD
  rcases (show canonicalIndex n = 2 ∨ canonicalIndex n = 4 by omega) with ht_eq | ht_eq
  · have hn_eq : n = 2 := by
      have hc := (mem_canonicalSet_iff (t := 2) (by decide)).mpr ⟨hn2, ht_eq⟩
      rwa [canonicalSet_two, Set.mem_singleton_iff] at hc
    subst hn_eq; rw [eps_two_eq, gammaConst_def] at heps
    linarith [phi_zpow_neg_three_lt_alpha, zpow_pos Real.goldenRatio_pos (1 - ((7 : ℕ) : ℤ))]
  · obtain ⟨ha1, hab, hbF, hrep⟩ := canonicalRep_spec hn2
    simp only [ht_eq, Nat.reduceSub, show Nat.fib 4 = 3 by decide,
      show Nat.fib 3 = 2 by decide] at hbF hrep
    have hgt' := gamma_seven_mul_phi_four_gt.trans (mul_phi_pow_of_eps_gt hn2 ht_eq heps)
    have hphi_lt2 : φ < 2 := by
      rw [phi_eq_sqrt5]; linarith [mul_sqrt5_lt (a := 1) (b := 3) (by norm_num) (by norm_num)]
    set a := canonicalA n; set b := canonicalB n
    interval_cases b <;> interval_cases a <;> first
      | (left; omega) | (right; omega)
      | (exfalso; push_cast at hgt'; linarith [Real.one_lt_goldenRatio])

/-- Exact occurrence set `Occ(P₁) = {9, 12}`. -/
theorem occP1_eq : occP1 = {9, 12} := by
  ext n; simp only [mem_occP1_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨_, hnD, h5U, h8U⟩; set x := delta n
    have ⟨hx0, hxB⟩ := delta_bounds_of_mem_downSet hnD
    have h5a := (delta_bounds_of_mem_upSet h5U).1; have h8a := (delta_bounds_of_mem_upSet h8U).1
    have h5_eq : delta (n + 5) = x + φ ^ (-5 : ℤ) := by
      rw [delta_add_five]
      exact Int.fract_eq_self.mpr ⟨by linarith [zpow_pos Real.goldenRatio_pos (-5 : ℤ)],
        by linarith [beta_add_phi_neg_five_lt_one]⟩
    have hx_gt6 : φ ^ (-6 : ℤ) < x := by linarith [phi_neg_add_six, phi_zpow_neg_four_lt_alpha]
    have h8_eq : delta (n + 8) = x - φ ^ (-6 : ℤ) := by
      rw [delta_add_eight]
      exact Int.fract_eq_self.mpr ⟨by linarith,
        by linarith [betaConst_lt_one, zpow_pos Real.goldenRatio_pos (-6 : ℤ)]⟩
    exact down_gamma_seven_mem_pair hnD h8U (by
      rw [gammaConst_def, show (1 - ((7 : ℕ) : ℤ)) = -6 by norm_num]; linarith)
  · rintro (rfl | rfl)
    · exact ⟨by decide, small_types.2.1 (by simp),
        small_types.2.2.2.1 ⟨1, 3, by decide, by decide, by decide, by decide⟩,
        small_types.2.2.2.1 ⟨1, 4, by decide, by decide, by decide, by decide⟩⟩
    · exact ⟨by decide, small_types.2.1 (by simp),
        small_types.2.2.2.1 ⟨1, 4, by decide, by decide, by decide, by decide⟩,
        small_types.2.2.2.1 ⟨1, 5, by decide, by decide, by decide, by decide⟩⟩

/-- Exact occurrence set `Occ(P₄) = {9, 12}`. -/
theorem occP4_eq : occP4 = {9, 12} := by
  ext n; simp only [mem_occP4_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨_, hnD, h3D, h8U⟩; set x := delta n
    have ⟨hx0, hxB⟩ := delta_bounds_of_mem_downSet hnD
    have h3B := (delta_bounds_of_mem_downSet h3D).2; have h8a := (delta_bounds_of_mem_upSet h8U).1
    have hx_ge4 : φ ^ (-4 : ℤ) ≤ x := by
      by_contra hlt; push Not at hlt
      have h3_eq : delta (n + 3) = x - φ ^ (-4 : ℤ) + 1 := by
        rw [delta_add_three]
        exact fract_eq_add_one
          (by linarith [phi_zpow_neg_four_lt_alpha, alphaConst_lt_betaConst, betaConst_lt_one])
          (by linarith)
      linarith [phi_zpow_neg_four_lt_alpha, alphaConst_add_betaConst]
    have h6lt4 : φ ^ (-6 : ℤ) < φ ^ (-4 : ℤ) :=
      (zpow_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by norm_num)
    have h8_eq : delta (n + 8) = x - φ ^ (-6 : ℤ) := by
      rw [delta_add_eight]
      exact Int.fract_eq_self.mpr ⟨by linarith,
        by linarith [betaConst_lt_one, zpow_pos Real.goldenRatio_pos (-6 : ℤ)]⟩
    exact down_gamma_seven_mem_pair hnD h8U (by
      rw [gammaConst_def, show (1 - ((7 : ℕ) : ℤ)) = -6 by norm_num]; linarith)
  · rintro (rfl | rfl)
    · exact ⟨by decide, small_types.2.1 (by simp), small_types.2.1 (by simp),
        small_types.2.2.2.1 ⟨1, 4, by decide, by decide, by decide, by decide⟩⟩
    · exact ⟨by decide, small_types.2.1 (by simp), small_types.2.1 (by simp),
        small_types.2.2.2.1 ⟨1, 5, by decide, by decide, by decide, by decide⟩⟩

private lemma up_gamma_six_eq_four {n : ℕ} (hnU : n ∈ upSet)
    (h5D : n + 5 ∈ downSet) (hgt : gammaConst 6 < 1 - delta n) : n = 4 := by
  have hn2 := up_le hnU
  have heps : gammaConst 6 < eps n := by rwa [eps_eq_one_sub_delta_of_mem_upSet hnU]
  have ht_lt : canonicalIndex n < 5 := by
    by_contra hge
    have hev : Even (canonicalIndex n + 1 - 6) := by
      obtain ⟨k, hk⟩ := up_odd hnU; exact ⟨k - 2, by omega⟩
    have hshift : ((n + 5 : ℕ) : ℤ) =
        (n : ℤ) + (-1 : ℤ) ^ (canonicalIndex n + 1 - 6) * Nat.fib 5 := by
      rw [hev.neg_one_pow, one_mul, show Nat.fib 5 = 5 by decide]; push_cast; ring
    exact Set.disjoint_left.mp downSet_disjoint_upSet h5D
      ((exact_shift (r := 6) (by decide) hn2 (by omega) (lambda_lt_gamma_six.trans heps)
        (by omega) hshift).2.mp hnU)
  have ht2 := two_le_canonicalIndex hn2; obtain ⟨k, hk⟩ := up_odd hnU
  have ht_eq : canonicalIndex n = 3 := by omega
  obtain ⟨ha1, hab, hbF, hrep⟩ := canonicalRep_spec hn2
  simp only [ht_eq, Nat.reduceSub, show Nat.fib 3 = 2 by decide,
    show Nat.fib 2 = 1 by decide] at hbF hrep
  have hgt' := gamma_six_mul_phi_three_gt.trans (mul_phi_pow_of_eps_gt hn2 ht_eq heps)
  set a := canonicalA n; set b := canonicalB n
  interval_cases b <;> interval_cases a
  · exfalso; push_cast at hgt'; linarith [Real.one_lt_goldenRatio]
  · omega
  · exfalso; push_cast at hgt'; linarith

/-- Exact occurrence set `Occ(P₂) = ∅`. -/
theorem occP2_eq : occP2 = ∅ := by
  ext n; simp only [mem_occP2_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hn5, hm3U, hnU, h5D⟩; set x := delta n
  have ⟨hxa, hx1⟩ := delta_bounds_of_mem_upSet hnU
  have hm3a := (delta_bounds_of_mem_upSet hm3U).1; have h5B := (delta_bounds_of_mem_downSet h5D).2
  have hx_lt4 : x < 1 - φ ^ (-4 : ℤ) := by
    by_contra hge; push Not at hge
    have hm3_eq : delta (n - 3) = x + φ ^ (-4 : ℤ) - 1 := by
      rw [delta_sub_three (by omega)]
      exact fract_eq_sub_one (by linarith)
        (by linarith [phi_zpow_neg_four_lt_alpha, alphaConst_lt_betaConst, betaConst_lt_one])
    linarith [phi_zpow_neg_four_lt_alpha]
  have h5lt4 : φ ^ (-5 : ℤ) < φ ^ (-4 : ℤ) :=
    (zpow_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by norm_num)
  have h5_eq : delta (n + 5) = x + φ ^ (-5 : ℤ) := by
    rw [delta_add_five]
    exact Int.fract_eq_self.mpr
      ⟨by linarith [alphaConst_pos, zpow_pos Real.goldenRatio_pos (-5 : ℤ)], by linarith⟩
  have := up_gamma_six_eq_four hnU h5D (by
    rw [gammaConst_def, show (1 - ((6 : ℕ) : ℤ)) = -5 by norm_num]
    linarith [alphaConst_add_betaConst])
  omega

/-- Exact occurrence set `Occ(P₃) = {4}`. -/
theorem occP3_eq : occP3 = {4} := by
  ext n; simp only [mem_occP3_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨_, hnU, h3D, h5D⟩; set x := delta n
    have ⟨hxa, hx1⟩ := delta_bounds_of_mem_upSet hnU
    have h3B := (delta_bounds_of_mem_downSet h3D).2
    have h5B := (delta_bounds_of_mem_downSet h5D).2
    have h3_eq : delta (n + 3) = x - φ ^ (-4 : ℤ) := by
      rw [delta_add_three]
      exact Int.fract_eq_self.mpr ⟨by linarith [phi_zpow_neg_four_lt_alpha],
        by linarith [zpow_pos Real.goldenRatio_pos (-4 : ℤ)]⟩
    have h5_eq : delta (n + 5) = x + φ ^ (-5 : ℤ) := by
      rw [delta_add_five]
      exact Int.fract_eq_self.mpr
        ⟨by linarith [alphaConst_pos, zpow_pos Real.goldenRatio_pos (-5 : ℤ)],
          by linarith [phi_neg_add_five, phi_zpow_neg_three_lt_alpha, alphaConst_add_betaConst]⟩
    exact up_gamma_six_eq_four hnU h5D (by
      rw [gammaConst_def, show (1 - ((6 : ℕ) : ℤ)) = -5 by norm_num]
      linarith [alphaConst_add_betaConst])
  · rintro rfl
    exact ⟨by decide, small_types.1 (by simp),
      small_types.2.1 (by simp), small_types.2.1 (by simp)⟩

/-- Exact occurrence set `Occ(P₅) = ∅`. -/
theorem occP5_eq : occP5 = ∅ := by
  ext n; simp only [mem_occP5_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hn2, hnD, h3U, h13U⟩; set x := delta n
  have ⟨hx0, hxB⟩ := delta_bounds_of_mem_downSet hnD
  have h3a := (delta_bounds_of_mem_upSet h3U).1; have h13a := (delta_bounds_of_mem_upSet h13U).1
  have h7lt5 : φ ^ (-7 : ℤ) < φ ^ (-5 : ℤ) :=
    (zpow_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by norm_num)
  have h13_eq : delta (n + 13) = x + φ ^ (-7 : ℤ) := by
    rw [delta_add_thirteen]
    exact Int.fract_eq_self.mpr ⟨by linarith [zpow_pos Real.goldenRatio_pos (-7 : ℤ)],
      by linarith [beta_add_phi_neg_five_lt_one]⟩
  have hx_gt4 : φ ^ (-4 : ℤ) < x := by linarith [phi_neg_add_five, phi_zpow_neg_three_lt_alpha]
  have h3_eq : delta (n + 3) = x - φ ^ (-4 : ℤ) := by
    rw [delta_add_three]
    exact Int.fract_eq_self.mpr ⟨by linarith,
      by linarith [betaConst_lt_one, zpow_pos Real.goldenRatio_pos (-4 : ℤ)]⟩
  have heps : gammaConst 5 < eps n := by
    rw [eps_eq_delta_of_mem_downSet hnD, gammaConst_def,
      show (1 - ((5 : ℕ) : ℤ)) = -4 by norm_num]
    linarith
  have ht_lt : canonicalIndex n < 4 := by
    by_contra hge
    have hev : Even (canonicalIndex n + 1 - 5) := by
      obtain ⟨k, hk⟩ := down_even hnD; exact ⟨k - 2, by omega⟩
    have hshift : ((n + 3 : ℕ) : ℤ) =
        (n : ℤ) + (-1 : ℤ) ^ (canonicalIndex n + 1 - 5) * Nat.fib 4 := by
      rw [hev.neg_one_pow, one_mul, show Nat.fib 4 = 3 by decide]; push_cast; ring
    exact Set.disjoint_left.mp downSet_disjoint_upSet
      ((exact_shift (r := 5) (by decide) hn2 (by omega) (lambda_lt_gamma_five.trans heps)
        (by omega) hshift).1.mp hnD) h3U
  have ht2 := two_le_canonicalIndex hn2; obtain ⟨k, hk⟩ := down_even hnD
  have hn_eq : n = 2 := by
    have hc := (mem_canonicalSet_iff (t := 2) (by decide)).mpr ⟨hn2, by omega⟩
    rwa [canonicalSet_two, Set.mem_singleton_iff] at hc
  subst hn_eq; rw [eps_two_eq, gammaConst_def] at heps
  linarith [phi_zpow_neg_three_lt_alpha, zpow_pos Real.goldenRatio_pos (1 - ((5 : ℕ) : ℤ))]

/-- Exact occurrence set `Occ(P₆) = {20, 25, 30, 35}`. -/
theorem occP6_eq : occP6 = {20, 25, 30, 35} := by
  ext n; simp only [mem_occP6_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨hn2, hnU, h2U, h13D⟩; set x := delta n
    have ⟨hxa, hx1⟩ := delta_bounds_of_mem_upSet hnU
    have h2a := (delta_bounds_of_mem_upSet h2U).1
    have h13B := (delta_bounds_of_mem_downSet h13D).2
    have hx_lt3 : x < 1 - φ ^ (-3 : ℤ) := by
      by_contra hge; push Not at hge
      have h2_eq : delta (n + 2) = x + φ ^ (-3 : ℤ) - 1 := by
        rw [delta_add_two]
        exact fract_eq_sub_one (by linarith)
          (by linarith [phi_zpow_neg_three_lt_alpha, alphaConst_lt_betaConst, betaConst_lt_one])
      linarith [phi_zpow_neg_three_lt_alpha]
    have h7lt3 : φ ^ (-7 : ℤ) < φ ^ (-3 : ℤ) :=
      (zpow_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by norm_num)
    have h13_eq : delta (n + 13) = x + φ ^ (-7 : ℤ) := by
      rw [delta_add_thirteen]
      exact Int.fract_eq_self.mpr
        ⟨by linarith [alphaConst_pos, zpow_pos Real.goldenRatio_pos (-7 : ℤ)], by linarith⟩
    have heps : gammaConst 8 < eps n := by
      rw [eps_eq_one_sub_delta_of_mem_upSet hnU, gammaConst_def,
        show (1 - ((8 : ℕ) : ℤ)) = -7 by norm_num]; linarith [alphaConst_add_betaConst]
    have ht_lt : canonicalIndex n < 7 := by
      by_contra hge
      have hev : Even (canonicalIndex n + 1 - 8) := by
        obtain ⟨k, hk⟩ := up_odd hnU; exact ⟨k - 3, by omega⟩
      have hshift : ((n + 13 : ℕ) : ℤ) =
          (n : ℤ) + (-1 : ℤ) ^ (canonicalIndex n + 1 - 8) * Nat.fib 7 := by
        rw [hev.neg_one_pow, one_mul, show Nat.fib 7 = 13 by decide]; push_cast; ring
      exact Set.disjoint_left.mp downSet_disjoint_upSet h13D
        ((exact_shift (r := 8) (by decide) hn2 (by omega) (lambda_lt_gamma_eight.trans heps)
          (by omega) hshift).2.mp hnU)
    have ht2 := two_le_canonicalIndex hn2; obtain ⟨k, hk⟩ := up_odd hnU
    have h13_notU : n + 13 ∉ upSet := Set.disjoint_left.mp downSet_disjoint_upSet h13D
    rcases (show canonicalIndex n = 3 ∨ canonicalIndex n = 5 by omega) with ht_eq | ht_eq
    · obtain ⟨ha1, hab, hbF, hrep⟩ := canonicalRep_spec hn2
      simp only [ht_eq, Nat.reduceSub, show Nat.fib 3 = 2 by decide,
        show Nat.fib 2 = 1 by decide] at hbF hrep
      have hgt' := gamma_eight_mul_phi_three_gt.trans (mul_phi_pow_of_eps_gt hn2 ht_eq heps)
      set a := canonicalA n; set b := canonicalB n
      have hn4 : n = 4 := by
        interval_cases b <;> interval_cases a
        · exfalso; push_cast at hgt'; linarith [Real.one_lt_goldenRatio]
        · omega
        · exfalso; push_cast at hgt'; linarith
      subst hn4
      have h17 : 17 ∈ upSet :=
        small_types.2.2.2.1 ⟨1, 4, by decide, by decide, by decide, by decide⟩
      exact absurd h17 h13_notU
    · obtain ⟨ha1, hab, hbF, hrep⟩ := canonicalRep_spec hn2
      simp only [ht_eq, Nat.reduceSub, show Nat.fib 5 = 5 by decide,
        show Nat.fib 4 = 3 by decide] at hbF hrep
      have hgt' := gamma_eight_mul_phi_five_gt.trans (mul_phi_pow_of_eps_gt hn2 ht_eq heps)
      have hphi_gt : (3 / 2 : ℝ) < φ := by
        rw [phi_eq_sqrt5]; linarith [lt_mul_sqrt5 (a := 2) (b := 1) (by norm_num) (by norm_num)]
      set a := canonicalA n; set b := canonicalB n
      interval_cases b <;> interval_cases a <;> first
        | (exfalso; push_cast at hgt'; linarith)
        | (left; omega) | (right; left; omega) | (right; right; left; omega)
        | (right; right; right; omega)
        | (exfalso; have hn_val : n = 14 := by omega
           rw [hn_val] at h13_notU
           exact h13_notU
             (small_types.2.2.2.1 ⟨3, 4, by decide, by decide, by decide, by decide⟩))
        | (exfalso; have hn_val : n = 17 := by omega
           rw [hn_val] at h13_notU
           exact h13_notU
             (small_types.2.2.2.1 ⟨3, 5, by decide, by decide, by decide, by decide⟩))
        | (exfalso; have hn_val : n = 22 := by omega
           rw [hn_val] at h13_notU
           exact h13_notU
             (small_types.2.2.2.1 ⟨4, 5, by decide, by decide, by decide, by decide⟩))
        | (exfalso; have hn_val : n = 27 := by omega
           rw [hn_val] at h13_notU
           exact h13_notU
             (small_types.2.2.2.1 ⟨5, 5, by decide, by decide, by decide, by decide⟩))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨by decide, small_types.2.2.2.1 ⟨1, 5, by decide, by decide, by decide, by decide⟩,
        small_types.2.2.2.1 ⟨2, 4, by decide, by decide, by decide, by decide⟩,
        mem_downSet_of_rep (a := 1) (b := 5) (t := 6) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)⟩
    · exact ⟨by decide, small_types.2.2.2.1 ⟨2, 5, by decide, by decide, by decide, by decide⟩,
        small_types.2.2.2.1 ⟨3, 4, by decide, by decide, by decide, by decide⟩,
        mem_downSet_of_rep (a := 1) (b := 6) (t := 6) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)⟩
    · exact ⟨by decide, small_types.2.2.2.1 ⟨3, 5, by decide, by decide, by decide, by decide⟩,
        small_types.2.2.2.1 ⟨4, 4, by decide, by decide, by decide, by decide⟩,
        mem_downSet_of_rep (a := 1) (b := 7) (t := 6) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)⟩
    · exact ⟨by decide, small_types.2.2.2.1 ⟨4, 5, by decide, by decide, by decide, by decide⟩,
        small_types.2.2.2.2 (by simp),
        mem_downSet_of_rep (a := 1) (b := 8) (t := 6) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)⟩

end ExceptionalConfigurations

/-! ### 5. First and second gap-spectrum upper bounds (Chung–Graham–Spiro) -/
section GapSpectrumBounds

private lemma shift_add_three_of_mem_downSet {n : ℕ} (hnD : n ∈ downSet)
    (hgt : φ ^ (-2 : ℤ) < delta n) : n + 3 ∈ downSet := by
  have hn2 := down_le hnD
  have heps : lambdaConst 5 < eps n := by
    rw [eps_eq_delta_of_mem_downSet hnD, lambdaConst_five_eq]; exact hgt
  have ht4 : 4 ≤ canonicalIndex n := by
    have ht2 := two_le_canonicalIndex hn2; obtain ⟨k, hk⟩ := down_even hnD; by_contra hlt
    have hn_eq : n = 2 := by
      have hc := (mem_canonicalSet_iff (t := 2) (by decide)).mpr ⟨hn2, by omega⟩
      rwa [canonicalSet_two, Set.mem_singleton_iff] at hc
    subst hn_eq; rw [eps_two_eq, lambdaConst_five_eq] at heps
    linarith [(zpow_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by norm_num : (-3 : ℤ) < -2)]
  have hev : Even (canonicalIndex n + 1 - 5) := by
    obtain ⟨k, hk⟩ := down_even hnD; exact ⟨k - 2, by omega⟩
  exact (exact_shift (r := 5) (by decide) hn2 (by omega) heps (by omega)
    (by rw [hev.neg_one_pow, one_mul, show Nat.fib 4 = 3 by decide]; push_cast; ring)).1.mp hnD

private lemma shift_sub_two_of_mem_downSet {n : ℕ} (hnD : n ∈ downSet) (hn4 : 4 ≤ n)
    (hgt : lambdaConst 4 < delta n) : n - 2 ∈ downSet := by
  have hn2 := down_le hnD
  have heps : lambdaConst 4 < eps n := by rwa [eps_eq_delta_of_mem_downSet hnD]
  have ht4 : 4 ≤ canonicalIndex n := by
    have ht2 := two_le_canonicalIndex hn2; obtain ⟨k, hk⟩ := down_even hnD; by_contra hlt
    have hc := (mem_canonicalSet_iff (t := 2) (by decide)).mpr ⟨hn2, by omega⟩
    rw [canonicalSet_two, Set.mem_singleton_iff] at hc; omega
  have hodd : Odd (canonicalIndex n + 1 - 4) := by
    obtain ⟨k, hk⟩ := down_even hnD; exact ⟨k - 2, by omega⟩
  exact (exact_shift (r := 4) (by decide) hn2 (by omega) heps (by omega)
    (by rw [hodd.neg_one_pow, show Nat.fib 3 = 2 by decide]; omega)).1.mp hnD

private lemma shift_sub_five_of_mem_downSet {n : ℕ} (hnD : n ∈ downSet)
    (ht6 : 6 ≤ canonicalIndex n) (hn7 : 7 ≤ n) (hgt : lambdaConst 6 < delta n) :
    n - 5 ∈ downSet := by
  have heps : lambdaConst 6 < eps n := by rwa [eps_eq_delta_of_mem_downSet hnD]
  have hodd : Odd (canonicalIndex n + 1 - 6) := by
    obtain ⟨k, hk⟩ := down_even hnD; exact ⟨k - 3, by omega⟩
  exact (exact_shift (r := 6) (by decide) (down_le hnD) (by omega) heps (by omega)
    (by rw [hodd.neg_one_pow, show Nat.fib 5 = 5 by decide]; omega)).1.mp hnD

private lemma shift_add_two_of_mem_upSet {n : ℕ} (hnU : n ∈ upSet)
    (hgt : lambdaConst 4 < 1 - delta n) : n + 2 ∈ upSet := by
  have hn2 := up_le hnU
  have heps : lambdaConst 4 < eps n := by rwa [eps_eq_one_sub_delta_of_mem_upSet hnU]
  have ht2 := two_le_canonicalIndex hn2; obtain ⟨k, hk⟩ := up_odd hnU
  have hev : Even (canonicalIndex n + 1 - 4) := ⟨k - 1, by omega⟩
  exact (exact_shift (r := 4) (by decide) hn2 (by omega) heps (by omega)
    (by rw [hev.neg_one_pow, one_mul, show Nat.fib 3 = 2 by decide]; push_cast; ring)).2.mp hnU

private lemma shift_sub_three_of_mem_upSet {n : ℕ} (hnU : n ∈ upSet)
    (ht5 : 5 ≤ canonicalIndex n) (hn5 : 5 ≤ n) (hgt : φ ^ (-2 : ℤ) < 1 - delta n) :
    n - 3 ∈ upSet := by
  have heps : lambdaConst 5 < eps n := by
    rw [eps_eq_one_sub_delta_of_mem_upSet hnU, lambdaConst_five_eq]; exact hgt
  have hodd : Odd (canonicalIndex n + 1 - 5) := by
    obtain ⟨k, hk⟩ := up_odd hnU; exact ⟨k - 2, by omega⟩
  exact (exact_shift (r := 5) (by decide) (up_le hnU) (by omega) heps (by omega)
    (by rw [hodd.neg_one_pow, show Nat.fib 4 = 3 by decide]; omega)).2.mp hnU

private lemma shift_add_five_of_mem_upSet {n : ℕ} (hnU : n ∈ upSet)
    (ht5 : 5 ≤ canonicalIndex n) (hgt : lambdaConst 6 < 1 - delta n) : n + 5 ∈ upSet := by
  have heps : lambdaConst 6 < eps n := by rwa [eps_eq_one_sub_delta_of_mem_upSet hnU]
  have hev : Even (canonicalIndex n + 1 - 6) := by
    obtain ⟨k, hk⟩ := up_odd hnU; exact ⟨k - 2, by omega⟩
  exact (exact_shift (r := 6) (by decide) (up_le hnU) (by omega) heps (by omega)
    (by rw [hev.neg_one_pow, one_mul, show Nat.fib 5 = 5 by decide]; push_cast; ring)).2.mp hnU

private lemma lambda_four_lt_alpha_add_phi_neg_three :
    lambdaConst 4 < alphaConst + φ ^ (-3 : ℤ) := by
  rw [lambdaConst_four_eq, alphaConst_eq_sqrt5, phi_zpow_neg_three_eq]
  linarith [lt_mul_sqrt5 (a := 15) (b := 7) (by norm_num) (by norm_num)]

private lemma lambda_six_lt_phi_inv : lambdaConst 6 < φ⁻¹ := by
  rw [lambdaConst_six_eq, phi_inv_eq_sqrt5]
  linarith [mul_sqrt5_lt (a := 1) (b := 5) (by norm_num) (by norm_num)]

private lemma consecutive_nth_notMem {E : Set ℕ} (hE : E.Infinite) (k x : ℕ)
    (hlo : Nat.nth (· ∈ E) k < x) (hhi : x < Nat.nth (· ∈ E) (k + 1)) : x ∉ E := by
  intro hxE; set a := Nat.nth (· ∈ E) k; set b := Nat.nth (· ∈ E) (k + 1)
  have hlt : a < b := Nat.nth_strictMono hE (Nat.lt_succ_self k)
  have hm : 1 ≤ b - a := by omega
  have hocc : a ∈ gapOccurrences E 1 (b - a) := by
    rw [gapOccurrences_def]; exact ⟨le_rfl, hm, k, fun hf ↦ absurd hf hE, rfl, rfl⟩
  obtain ⟨_, _, hcard⟩ := (mem_gapOccurrences_iff hE le_rfl hm).mp hocc
  rw [Nat.add_sub_of_le hlt.le] at hcard
  have hsub : ({a, x, b} : Set ℕ) ⊆ E ∩ Set.Icc a b := by
    intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨Nat.nth_mem_of_infinite hE k, le_rfl, hlt.le⟩
    · exact ⟨hxE, hlo.le, hhi.le⟩
    · exact ⟨Nat.nth_mem_of_infinite hE (k + 1), hlt.le, le_rfl⟩
  have hle := Set.ncard_le_ncard hsub ((Set.finite_Icc _ _).subset Set.inter_subset_right)
  have h3 : ({a, x, b} : Set ℕ).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp; omega), Set.ncard_pair (by omega)]
  omega

private lemma consecutive_downSeq_inter {k : ℕ} (hk : 1 ≤ k) {x : ℕ}
    (hlo : downSeq k < x) (hhi : x < downSeq (k + 1)) : x ∈ upSet := by
  rw [← notMem_downSet_iff (by have := down_le (downSeq_mem hk); omega)]
  rw [downSeq_eq_nth hk] at hlo
  rw [downSeq_eq_nth (by omega), show k + 1 - 1 = k - 1 + 1 by omega] at hhi
  exact consecutive_nth_notMem downSet_infinite (k - 1) x hlo hhi

private lemma consecutive_upSeq_inter {k : ℕ} (hk : 1 ≤ k) {x : ℕ}
    (hlo : upSeq k < x) (hhi : x < upSeq (k + 1)) : x ∈ downSet := by
  rw [← notMem_upSet_iff (by have := up_le (upSeq_mem hk); omega)]
  rw [upSeq_eq_nth hk] at hlo
  rw [upSeq_eq_nth (by omega), show k + 1 - 1 = k - 1 + 1 by omega] at hhi
  exact consecutive_nth_notMem upSet_infinite (k - 1) x hlo hhi

private lemma five_le_canonicalIndex_of_upSet {n : ℕ} (hnU : n ∈ upSet) (hn7 : 7 ≤ n) :
    5 ≤ canonicalIndex n := by
  have ht2 := two_le_canonicalIndex (up_le hnU); obtain ⟨j, hj⟩ := up_odd hnU; by_contra hlt5
  have h3 : n ∈ ({3, 4, 6} : Set ℕ) :=
    canonicalSet_three ▸ (mem_canonicalSet_iff (t := 3) (by decide)).mpr ⟨up_le hnU, by omega⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h3; omega

private lemma gap_one_mem_of_phase {m : ℕ} {z : ℝ} (hm1 : 1 ≤ m) (hz0 : 0 < z)
    (h3hi : φ ^ (-2 : ℤ) < z → m ≤ 3)
    (h2lo : Int.fract (z + φ ^ (-3 : ℤ)) < alphaConst → m ≤ 2)
    (h3mid : Int.fract (z - φ ^ (-4 : ℤ)) < alphaConst → m ≤ 3)
    (h5lo : Int.fract (z + φ ^ (-5 : ℤ)) < alphaConst → m ≤ 5)
    (h4no : m = 4 → lambdaConst 4 < Int.fract (z + 2 * φ ^ (-3 : ℤ)) → False) :
    m ∈ ({1, 2, 3, 5} : Set ℕ) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases lt_or_ge (φ ^ (-2 : ℤ)) z with hz_hi | hz_le2
  · have := h3hi hz_hi; omega
  · rcases lt_or_ge z (alphaConst - φ ^ (-3 : ℤ)) with hz_lo | hz_ge1
    · have hf : Int.fract (z + φ ^ (-3 : ℤ)) = z + φ ^ (-3 : ℤ) :=
        Int.fract_eq_self.mpr ⟨by linarith [zpow_pos Real.goldenRatio_pos (-3 : ℤ)],
          by linarith [alphaConst_lt_betaConst, betaConst_lt_one]⟩
      have := h2lo (by linarith); omega
    · rcases le_or_gt (φ ^ (-4 : ℤ)) z with hz_ge4 | hz_lt4
      · have hf : Int.fract (z - φ ^ (-4 : ℤ)) = z - φ ^ (-4 : ℤ) :=
          Int.fract_eq_self.mpr ⟨by linarith, by linarith [phi_neg_add_four,
            phi_zpow_neg_three_lt_alpha, alphaConst_lt_betaConst, betaConst_lt_one]⟩
        have := h3mid (by linarith [phi_neg_add_four, phi_zpow_neg_three_lt_alpha]); omega
      · have hf5 : Int.fract (z + φ ^ (-5 : ℤ)) = z + φ ^ (-5 : ℤ) :=
          Int.fract_eq_self.mpr ⟨by linarith [zpow_pos Real.goldenRatio_pos (-5 : ℤ)],
            by linarith [phi_neg_add_five, phi_zpow_neg_three_lt_alpha, alphaConst_lt_betaConst,
              betaConst_lt_one]⟩
        have hm5 := h5lo (by linarith [phi_neg_add_five, phi_zpow_neg_three_lt_alpha])
        have hm4 : m ≠ 4 := fun h4 ↦ by
          have hphi_inv_lt1 : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
          have hf4 : Int.fract (z + 2 * φ ^ (-3 : ℤ)) = z + 2 * φ ^ (-3 : ℤ) :=
            Int.fract_eq_self.mpr ⟨by linarith [zpow_pos Real.goldenRatio_pos (-3 : ℤ)],
              by linarith [phi_neg_add_four, phi_neg_add_three]⟩
          exact h4no h4 (by linarith [lambda_four_lt_alpha_add_phi_neg_three])
        omega

/-- First-gap upper bound `D₁ ⊆ {1, 2, 3, 5}` (Chung–Graham–Spiro). -/
theorem downSpectrum_one_subset : downSpectrum 1 ⊆ {1, 2, 3, 5} := by
  intro m hm; obtain ⟨k, hk, hdiff⟩ := (mem_downSpectrum_iff le_rfl).mp hm
  set n := downSeq k; have hnD := downSeq_mem hk; have hn1D := downSeq_mem (k := k + 1) (by omega)
  have hlt : n < downSeq (k + 1) := downSeq_strictMono (by omega)
  have hnm : n + m = downSeq (k + 1) := by omega
  have hnotD : ∀ h, 1 ≤ h → n + h ∈ downSet → m ≤ h := fun h h1 hD ↦ by
    by_contra hgt
    exact Set.disjoint_left.mp downSet_disjoint_upSet hD
      (consecutive_downSeq_inter hk (by omega) (by omega))
  refine gap_one_mem_of_phase (z := delta n) (by omega) (delta_bounds_of_mem_downSet hnD).1
    (fun hgt ↦ hnotD 3 (by decide) (shift_add_three_of_mem_downSet hnD hgt)) ?_ ?_ ?_ ?_
  · intro hlt2
    refine hnotD 2 (by decide) ((notMem_upSet_iff (by have := down_le hnD; omega)).mp fun hU ↦ ?_)
    linarith [delta_add_two n, (delta_bounds_of_mem_upSet hU).1]
  · intro hlt3
    refine hnotD 3 (by decide) ((notMem_upSet_iff (by have := down_le hnD; omega)).mp fun hU ↦ ?_)
    linarith [delta_add_three n, (delta_bounds_of_mem_upSet hU).1]
  · intro hlt5
    refine hnotD 5 (by decide) ((notMem_upSet_iff (by have := down_le hnD; omega)).mp fun hU ↦ ?_)
    linarith [delta_add_five n, (delta_bounds_of_mem_upSet hU).1]
  · rintro rfl h4gt
    have h2D := shift_sub_two_of_mem_downSet (hnm ▸ hn1D) (by have := down_le hnD; omega)
      (by rwa [delta_add_four])
    rw [show n + 4 - 2 = n + 2 by omega] at h2D
    exact Set.disjoint_left.mp downSet_disjoint_upSet h2D
      (consecutive_downSeq_inter hk (by omega) (by omega))

/-- First-gap upper bound `U₁ ⊆ {1, 2, 3, 5}` (Chung–Graham–Spiro). -/
theorem upSpectrum_one_subset : upSpectrum 1 ⊆ {1, 2, 3, 5} := by
  intro m hm; obtain ⟨k, hk, hdiff⟩ := (mem_upSpectrum_iff le_rfl).mp hm
  set n := upSeq k; set M := upSeq (k + 1)
  have hnU := upSeq_mem hk; have hMU := upSeq_mem (k := k + 1) (by omega)
  have hlt : n < M := upSeq_strictMono (by omega)
  have hn3 : 3 ≤ n := by
    have := up_le hnU; by_contra hlt3
    exact Set.disjoint_left.mp downSet_disjoint_upSet two_mem_downSet
      ((show n = 2 by omega) ▸ hnU)
  rcases lt_or_ge M 7 with hM7 | hM7
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  · have htM5 := five_le_canonicalIndex_of_upSet hMU hM7
    have hnotU : ∀ h, 1 ≤ h → h ≤ M → M - h ∈ upSet → m ≤ h := fun h h1 _ hU ↦ by
      by_contra hgt
      exact Set.disjoint_left.mp downSet_disjoint_upSet
        (consecutive_upSeq_inter hk (by omega) (by omega)) hU
    refine gap_one_mem_of_phase (z := 1 - delta M) (by omega)
      (by linarith [(delta_bounds_of_mem_upSet hMU).2])
      (fun hgt ↦ hnotU 3 (by decide) (by omega)
        (shift_sub_three_of_mem_upSet hMU htM5 (by omega) hgt)) ?_ ?_ ?_ ?_
    · intro hlt2
      refine hnotU 2 (by decide) (by omega) ((notMem_downSet_iff (by omega)).mp fun hD ↦ ?_)
      linarith [one_sub_delta_sub_two (M := M) (by omega), (delta_bounds_of_mem_downSet hD).2,
        alphaConst_add_betaConst]
    · intro hlt3
      refine hnotU 3 (by decide) (by omega) ((notMem_downSet_iff (by omega)).mp fun hD ↦ ?_)
      linarith [one_sub_delta_sub_three (M := M) (by omega), (delta_bounds_of_mem_downSet hD).2,
        alphaConst_add_betaConst]
    · intro hlt5
      refine hnotU 5 (by decide) (by omega) ((notMem_downSet_iff (by omega)).mp fun hD ↦ ?_)
      linarith [one_sub_delta_sub_five (M := M) (by omega), (delta_bounds_of_mem_downSet hD).2,
        alphaConst_add_betaConst]
    · rintro rfl h4gt
      rw [← one_sub_delta_sub_four (by omega), show M - 4 = n by omega] at h4gt
      have h2U := shift_add_two_of_mem_upSet hnU h4gt
      rw [show n + 2 = M - 2 by omega] at h2U
      exact Set.disjoint_left.mp downSet_disjoint_upSet
        (consecutive_upSeq_inter hk (by omega) (by omega)) h2U

private lemma phase_two_five_absurd {z : ℝ} (hz0 : 0 < z) (hz2 : z ≤ φ ^ (-2 : ℤ))
    (hf2 : Int.fract (z + φ ^ (-3 : ℤ)) ≤ φ ^ (-2 : ℤ))
    (hf5 : alphaConst < Int.fract (z + φ ^ (-5 : ℤ))) : False := by
  have hphi_inv_lt1 : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  have h2_eq : Int.fract (z + φ ^ (-3 : ℤ)) = z + φ ^ (-3 : ℤ) :=
    Int.fract_eq_self.mpr ⟨by linarith [zpow_pos Real.goldenRatio_pos (-3 : ℤ)],
      by linarith [phi_neg_add_three]⟩
  have h5_eq : Int.fract (z + φ ^ (-5 : ℤ)) = z + φ ^ (-5 : ℤ) :=
    Int.fract_eq_self.mpr ⟨by linarith [zpow_pos Real.goldenRatio_pos (-5 : ℤ)],
      by linarith [phi_neg_add_four, phi_neg_add_five, phi_zpow_neg_three_lt_alpha,
        alphaConst_lt_betaConst, betaConst_lt_one]⟩
  linarith [phi_neg_add_four, phi_neg_add_five, phi_zpow_neg_three_lt_alpha]

private lemma phase_five_two_bound {z : ℝ} (hz0 : 0 < z) (hz2 : z ≤ φ ^ (-2 : ℤ))
    (hf3 : alphaConst < Int.fract (z - φ ^ (-4 : ℤ))) :
    lambdaConst 6 < 1 - Int.fract (z + φ ^ (-3 : ℤ)) := by
  have hphi_inv_lt1 : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  have hz_lt4 : z < φ ^ (-4 : ℤ) := by
    by_contra hge; push Not at hge
    have h3_eq : Int.fract (z - φ ^ (-4 : ℤ)) = z - φ ^ (-4 : ℤ) :=
      Int.fract_eq_self.mpr ⟨by linarith, by linarith [phi_neg_add_four,
        phi_zpow_neg_three_lt_alpha, alphaConst_lt_betaConst, betaConst_lt_one]⟩
    linarith [phi_neg_add_four, phi_zpow_neg_three_lt_alpha]
  have h2_eq : Int.fract (z + φ ^ (-3 : ℤ)) = z + φ ^ (-3 : ℤ) :=
    Int.fract_eq_self.mpr ⟨by linarith [zpow_pos Real.goldenRatio_pos (-3 : ℤ)],
      by linarith [phi_neg_add_three]⟩
  have h1m2 : 1 - φ ^ (-2 : ℤ) = φ⁻¹ := by rw [phi_zpow_neg_two_eq, phi_inv_eq_sqrt5]; ring
  linarith [phi_neg_add_four, lambda_six_lt_phi_inv]

/-- Second-gap upper bound `D₂ ⊆ {2, 3, 4, 5, 6, 8, 10}` (Chung–Graham–Spiro). -/
theorem downSpectrum_two_subset : downSpectrum 2 ⊆ {2, 3, 4, 5, 6, 8, 10} := by
  intro m hm; obtain ⟨k, hk, hdiff⟩ := (mem_downSpectrum_iff (by decide : 1 ≤ 2)).mp hm
  set n := downSeq k; set n1 := downSeq (k + 1); set n2 := downSeq (k + 2)
  have hlt1 : n < n1 := downSeq_strictMono (by omega)
  have hlt2 : n1 < n2 := downSeq_strictMono (by omega)
  set g1 := n1 - n; set g2 := n2 - n1
  have hg1 : g1 ∈ ({1, 2, 3, 5} : Set ℕ) :=
    downSpectrum_one_subset ((mem_downSpectrum_iff le_rfl).mpr ⟨k, hk, rfl⟩)
  have hg2 : g2 ∈ ({1, 2, 3, 5} : Set ℕ) :=
    downSpectrum_one_subset ((mem_downSpectrum_iff le_rfl).mpr ⟨k + 1, by omega, rfl⟩)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg1 hg2 ⊢
  by_cases hm7 : m = 7
  · exfalso; have hnD := downSeq_mem hk; have hn1D := downSeq_mem (k := k + 1) (by omega)
    have hn2D := downSeq_mem (k := k + 2) (by omega)
    have hx0 := (delta_bounds_of_mem_downSet hnD).1
    rcases (show (g1 = 2 ∧ g2 = 5) ∨ (g1 = 5 ∧ g2 = 2) by omega) with ⟨_, _⟩ | ⟨_, _⟩
    · have h2D : n + 2 ∈ downSet := by rwa [show n + 2 = n1 by omega]
      have h3U : n + 3 ∈ upSet :=
        consecutive_downSeq_inter (k := k + 1) (by omega)
          (by change n1 < n + 3; omega)
          (by rw [show k + 1 + 1 = k + 2 by omega]; change n + 3 < n2; omega)
      have h5U : n + 5 ∈ upSet :=
        consecutive_downSeq_inter (k := k + 1) (by omega)
          (by change n1 < n + 5; omega)
          (by rw [show k + 1 + 1 = k + 2 by omega]; change n + 5 < n2; omega)
      have hx_le2 : delta n ≤ φ ^ (-2 : ℤ) := by
        by_contra hgt; push Not at hgt
        exact Set.disjoint_left.mp downSet_disjoint_upSet
          (shift_add_three_of_mem_downSet hnD hgt) h3U
      have h2_le2 : delta (n + 2) ≤ φ ^ (-2 : ℤ) := by
        by_contra hgt; push Not at hgt
        have h5D := shift_add_three_of_mem_downSet h2D hgt
        rw [show n + 2 + 3 = n + 5 by omega] at h5D
        exact Set.disjoint_left.mp downSet_disjoint_upSet h5D h5U
      exact phase_two_five_absurd hx0 hx_le2 (by rwa [← delta_add_two])
        (by rw [← delta_add_five]; exact (delta_bounds_of_mem_upSet h5U).1)
    · have h7D : n + 7 ∈ downSet := by rwa [show n + 7 = n2 by omega]
      have h2U : n + 2 ∈ upSet := consecutive_downSeq_inter hk (by omega) (by omega)
      have h3U : n + 3 ∈ upSet := consecutive_downSeq_inter hk (by omega) (by omega)
      have hx_le2 : delta n ≤ φ ^ (-2 : ℤ) := by
        by_contra hgt; push Not at hgt
        exact Set.disjoint_left.mp downSet_disjoint_upSet
          (shift_add_three_of_mem_downSet hnD hgt) h3U
      have h1sub : lambdaConst 6 < 1 - delta (n + 2) := by
        rw [delta_add_two]
        exact phase_five_two_bound hx0 hx_le2
          (by rw [← delta_add_three]; exact (delta_bounds_of_mem_upSet h3U).1)
      rcases lt_or_ge (canonicalIndex (n + 2)) 5 with ht5 | ht5
      · have ht2 := two_le_canonicalIndex (up_le h2U); obtain ⟨j, hj⟩ := up_odd h2U
        have hn2_mem : n + 2 ∈ ({3, 4, 6} : Set ℕ) := canonicalSet_three ▸
          (mem_canonicalSet_iff (t := 3) (by decide)).mpr ⟨up_le h2U, by omega⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn2_mem
        have hn_eq : n = 2 := by
          rcases hn2_mem with h | h | h
          · have := down_le hnD; omega
          · omega
          · exfalso
            have h4 : n = 4 := by omega
            have h4D : 4 ∈ downSet := by rwa [← h4]
            exact Set.disjoint_left.mp downSet_disjoint_upSet h4D (small_types.1 (by simp))
        exact Set.disjoint_left.mp downSet_disjoint_upSet (small_types.2.1 (by simp : 5 ∈ _))
          (show 5 ∈ upSet by rwa [show 5 = n + 3 by omega])
      · have h7U := shift_add_five_of_mem_upSet h2U ht5 h1sub
        rw [show n + 2 + 5 = n + 7 by omega] at h7U
        exact Set.disjoint_left.mp downSet_disjoint_upSet h7D h7U
  · omega

/-- Second-gap upper bound `U₂ ⊆ {2, 3, 4, 5, 6, 8, 10}` (Chung–Graham–Spiro). -/
theorem upSpectrum_two_subset : upSpectrum 2 ⊆ {2, 3, 4, 5, 6, 8, 10} := by
  intro m hm; obtain ⟨k, hk, hdiff⟩ := (mem_upSpectrum_iff (by decide : 1 ≤ 2)).mp hm
  set n := upSeq k; set n1 := upSeq (k + 1); set M := upSeq (k + 2)
  have hlt1 : n < n1 := upSeq_strictMono (by omega)
  have hlt2 : n1 < M := upSeq_strictMono (by omega)
  set g1 := n1 - n; set g2 := M - n1
  have hg1 : g1 ∈ ({1, 2, 3, 5} : Set ℕ) :=
    upSpectrum_one_subset ((mem_upSpectrum_iff le_rfl).mpr ⟨k, hk, rfl⟩)
  have hg2 : g2 ∈ ({1, 2, 3, 5} : Set ℕ) :=
    upSpectrum_one_subset ((mem_upSpectrum_iff le_rfl).mpr ⟨k + 1, by omega, rfl⟩)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg1 hg2 ⊢
  by_cases hm7 : m = 7
  · exfalso; have hnU := upSeq_mem hk; have hn1U := upSeq_mem (k := k + 1) (by omega)
    have hMU := upSeq_mem (k := k + 2) (by omega)
    have hn3 : 3 ≤ n := by
      have := up_le hnU; by_contra hlt3
      exact Set.disjoint_left.mp downSet_disjoint_upSet two_mem_downSet
        ((show n = 2 by omega) ▸ hnU)
    have htM5 := five_le_canonicalIndex_of_upSet hMU (by omega)
    have hy0 : 0 < 1 - delta M := by linarith [(delta_bounds_of_mem_upSet hMU).2]
    rcases (show (g1 = 5 ∧ g2 = 2) ∨ (g1 = 2 ∧ g2 = 5) by omega) with ⟨_, _⟩ | ⟨_, _⟩
    · have h2U : M - 2 ∈ upSet := by rwa [show M - 2 = n1 by omega]
      have h3D : M - 3 ∈ downSet := consecutive_upSeq_inter hk (by omega) (by omega)
      have h5D : M - 5 ∈ downSet := consecutive_upSeq_inter hk (by omega) (by omega)
      have hy_le2 : 1 - delta M ≤ φ ^ (-2 : ℤ) := by
        by_contra hgt; push Not at hgt
        exact Set.disjoint_left.mp downSet_disjoint_upSet h3D
          (shift_sub_three_of_mem_upSet hMU htM5 (by omega) hgt)
      have h2_le2 : 1 - delta (M - 2) ≤ φ ^ (-2 : ℤ) := by
        by_contra hgt; push Not at hgt
        have h5U := shift_sub_three_of_mem_upSet h2U
          (five_le_canonicalIndex_of_upSet h2U (by omega)) (by omega) hgt
        rw [show M - 2 - 3 = M - 5 by omega] at h5U
        exact Set.disjoint_left.mp downSet_disjoint_upSet h5D h5U
      exact phase_two_five_absurd hy0 hy_le2 (by rwa [← one_sub_delta_sub_two (by omega)])
        (by rw [← one_sub_delta_sub_five (by omega)]
            linarith [(delta_bounds_of_mem_downSet h5D).2, alphaConst_add_betaConst])
    · have h7U : M - 7 ∈ upSet := by rwa [show M - 7 = n by omega]
      have h2D : M - 2 ∈ downSet :=
        consecutive_upSeq_inter (k := k + 1) (by omega)
          (by change n1 < M - 2; omega)
          (by rw [show k + 1 + 1 = k + 2 by omega]; change M - 2 < M; omega)
      have h3D : M - 3 ∈ downSet :=
        consecutive_upSeq_inter (k := k + 1) (by omega)
          (by change n1 < M - 3; omega)
          (by rw [show k + 1 + 1 = k + 2 by omega]; change M - 3 < M; omega)
      have hy_le2 : 1 - delta M ≤ φ ^ (-2 : ℤ) := by
        by_contra hgt; push Not at hgt
        exact Set.disjoint_left.mp downSet_disjoint_upSet h3D
          (shift_sub_three_of_mem_upSet hMU htM5 (by omega) hgt)
      have hd2_gt : lambdaConst 6 < delta (M - 2) := by
        have h := phase_five_two_bound hy0 hy_le2 (by
          rw [← one_sub_delta_sub_three (by omega)]
          linarith [(delta_bounds_of_mem_downSet h3D).2, alphaConst_add_betaConst])
        rw [← one_sub_delta_sub_two (by omega)] at h; linarith
      rcases lt_or_ge (canonicalIndex (M - 2)) 6 with ht6 | ht6
      · have ht2 := two_le_canonicalIndex (down_le h2D); obtain ⟨j, hj⟩ := down_even h2D
        have ht4 : canonicalIndex (M - 2) = 4 := by
          rcases (show canonicalIndex (M - 2) = 2 ∨ canonicalIndex (M - 2) = 4 by omega) with
            h2 | h4
          · exfalso
            have hc := (mem_canonicalSet_iff (t := 2) (by decide)).mpr ⟨down_le h2D, h2⟩
            rw [canonicalSet_two, Set.mem_singleton_iff] at hc; omega
          · exact h4
        have hM2_mem : M - 2 ∈ ({5, 7, 9, 10, 12, 15} : Set ℕ) :=
          canonicalSet_four ▸ (mem_canonicalSet_iff (t := 4) (by decide)).mpr ⟨down_le h2D, ht4⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hM2_mem
        have hM11 : M = 11 := by
          rcases hM2_mem with h | h | h | h | h | h
          · omega
          · omega
          · omega
          · exfalso; exact Set.disjoint_left.mp downSet_disjoint_upSet
              (small_types.2.1 (by simp : 5 ∈ _)) ((show M - 7 = 5 by omega) ▸ h7U)
          · exfalso; exact Set.disjoint_left.mp downSet_disjoint_upSet
              (small_types.2.1 (by simp : 7 ∈ _)) ((show M - 7 = 7 by omega) ▸ h7U)
          · exfalso; exact Set.disjoint_left.mp downSet_disjoint_upSet
              (small_types.2.1 (by simp : 10 ∈ _)) ((show M - 7 = 10 by omega) ▸ h7U)
        exact Set.disjoint_left.mp downSet_disjoint_upSet
          ((show M - 3 = 8 by omega) ▸ h3D)
          (small_types.2.2.2.1 ⟨1, 1, by decide, by decide, by decide, by decide⟩)
      · have h7D := shift_sub_five_of_mem_downSet h2D ht6 (by omega) hd2_gt
        rw [show M - 2 - 5 = M - 7 by omega] at h7D
        exact Set.disjoint_left.mp downSet_disjoint_upSet h7D h7U
  · omega

end GapSpectrumBounds

end Papers.arxiv_2608_19886
