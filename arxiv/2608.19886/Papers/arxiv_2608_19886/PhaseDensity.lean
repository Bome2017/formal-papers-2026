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

public import Papers.arxiv_2608_19886.LayerCounting

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Compact

/-!
# Phase-Density Asymptotics and Subsequential Limit Sets

Scale index `t_*(X)`, phase parameter `λ_X = X / F_{t_*(X)}^2`, canonical layer decomposition and
tail bounds, odd-layer shift, subsequential limit sets, and Theorem `thm:phase-density` from
Sections 1 and 4 of Yaping Mao and Qinghong Zhao, *Gap spectra and densities of slow Fibonacci
walks* (`Manuscript.tex`, `arXiv:2608.19886`). Main declarations:
`countUpTo`, `evenScaleIndex`, `scaleParam`, `upRightSet`, `subseqLimits`, `natSubseqLimits`,
`tendsto_downOccurrences_density_sub_phaseProfile`,
`tendsto_upOccurrences_density_sub_phaseProfile`, `subseqLimits_downOccurrences_density`,
`subseqLimits_upOccurrences_density`, `natSubseqLimits_downOccurrences_density`,
`natSubseqLimits_upOccurrences_density`, `thm_phase_density` (`Manuscript.tex`, lines 149–157 and
872–939; errata: none; standard Lean axioms).
-/

public section
namespace Papers.arxiv_2608_19886
open Filter Function Set
open scoped Topology goldenRatio

/-! ### 1. Counting function, Fibonacci asymptotics, scale index, and phase parameter -/
section CountingAndScale

/-- Number of elements of `E ⊆ ℕ` lying in `[1, X]`. -/
noncomputable def countUpTo (E : Set ℕ) (X : ℝ) : ℕ :=
  (E ∩ {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X}).ncard
theorem countUpTo_def (E : Set ℕ) (X : ℝ) :
    countUpTo E X = (E ∩ {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X}).ncard := by rfl
theorem countUpTo_eq_Icc_floor (E : Set ℕ) {X : ℝ} (hX : 0 ≤ X) :
    countUpTo E X = (E ∩ Set.Icc 1 ⌊X⌋₊).ncard := by
  rw [countUpTo_def]; congr 2; ext n
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, Nat.le_floor_iff hX]
theorem countUpTo_natCast (E : Set ℕ) (N : ℕ) :
    countUpTo E (N : ℝ) = (E ∩ Set.Icc 1 N).ncard := by
  rw [countUpTo_eq_Icc_floor E (Nat.cast_nonneg N), Nat.floor_natCast]
private lemma phi_lt_two : φ < 2 := by
  rw [Real.goldenRatio]
  linarith [(Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (5 : ℝ) < 3 ^ 2)]
private lemma fib_le_phi_pow (n : ℕ) : (Nat.fib n : ℝ) ≤ φ ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using Real.one_lt_goldenRatio.le
  | more n ih0 ih1 =>
    have hfib : (Nat.fib (n + 2) : ℝ) = Nat.fib n + Nat.fib (n + 1) := by
      exact_mod_cast Nat.fib_add_two
    calc (Nat.fib (n + 2) : ℝ) ≤ φ ^ n + φ ^ (n + 1) := by linarith
      _ = φ ^ (n + 2) := by rw [pow_add φ n 2, Real.goldenRatio_sq]; ring
private lemma phi_pow_div_three_le_fib_succ (m : ℕ) : φ ^ (m + 1) / 3 ≤ (Nat.fib (m + 1) : ℝ) := by
  induction m using Nat.twoStepInduction with
  | zero => simp only [zero_add, pow_one, Nat.fib_one, Nat.cast_one]; linarith [phi_lt_two]
  | one =>
    simp only [Nat.reduceAdd, Nat.fib_two, Nat.cast_one]
    linarith [Real.goldenRatio_sq, phi_lt_two]
  | more m ih0 ih1 =>
    have hfib : (Nat.fib (m + 2 + 1) : ℝ) = Nat.fib (m + 1) + Nat.fib (m + 1 + 1) := by
      exact_mod_cast Nat.fib_add_two (n := m + 1)
    have hpow : φ ^ (m + 2 + 1) = φ ^ (m + 1) + φ ^ (m + 1 + 1) := by
      calc φ ^ (m + 2 + 1) = φ ^ (m + 1) * φ ^ 2 := by ring
        _ = φ ^ (m + 1) + φ ^ (m + 1 + 1) := by rw [Real.goldenRatio_sq]; ring
    linarith
private lemma phi_pow_div_three_le_fib {n : ℕ} (hn : 1 ≤ n) : φ ^ n / 3 ≤ (Nat.fib n : ℝ) := by
  have h := phi_pow_div_three_le_fib_succ (n - 1); rwa [show n - 1 + 1 = n by omega] at h
private lemma fib_div_fib_le {t s : ℕ} (hs : 1 ≤ s) :
    (Nat.fib t : ℝ) / (Nat.fib s : ℝ) ≤ 3 * φ ^ ((t : ℤ) - s) := by
  calc (Nat.fib t : ℝ) / (Nat.fib s : ℝ)
      ≤ φ ^ t / (φ ^ s / 3) :=
        div_le_div₀ (by positivity) (fib_le_phi_pow t) (by positivity) (phi_pow_div_three_le_fib hs)
    _ = 3 * (φ ^ (t : ℤ) / φ ^ (s : ℤ)) := by rw [zpow_natCast, zpow_natCast]; ring
    _ = 3 * φ ^ ((t : ℤ) - s) := by rw [← zpow_sub₀ Real.goldenRatio_ne_zero]
private lemma tendsto_fib_succ_div_fib :
    Tendsto (fun n : ℕ ↦ (Nat.fib (n + 1) : ℝ) / (Nat.fib n : ℝ)) atTop (𝓝 φ) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' (a := fun n : ℕ ↦ (φ⁻¹) ^ n) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hFn : (1 : ℝ) ≤ Nat.fib n := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hFn_pos : (0 : ℝ) < Nat.fib n := by linarith
  have hdiff : (Nat.fib (n + 1) : ℝ) / (Nat.fib n : ℝ) - φ =
      -((-1 : ℝ) ^ (n + 1) * φ ^ (-(n : ℤ))) / (Nat.fib n : ℝ) := by
    calc _ = -(φ * Nat.fib n - Nat.fib (n + 1)) / (Nat.fib n : ℝ) := by
          field_simp [hFn_pos.ne']; ring
      _ = _ := by rw [goldenRatio_mul_fib_sub_fib_succ]
  rw [Real.norm_eq_abs, hdiff, abs_div, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_pos (zpow_pos Real.goldenRatio_pos _), abs_of_pos hFn_pos, zpow_neg,
    zpow_natCast, ← inv_pow]
  exact div_le_self (by positivity) hFn
private lemma tendsto_fib_add_div_fib (d : ℕ) :
    Tendsto (fun n : ℕ ↦ (Nat.fib (n + d) : ℝ) / (Nat.fib n : ℝ)) atTop (𝓝 (φ ^ d)) := by
  induction d with
  | zero =>
    simp only [add_zero, pow_zero]
    refine tendsto_const_nhds.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦
      (div_self (by exact_mod_cast (Nat.fib_pos.mpr (by omega)).ne')).symm)
  | succ d ih =>
    have hmul := (tendsto_fib_succ_div_fib.comp (tendsto_add_atTop_nat d)).mul ih
    rw [mul_comm, ← pow_succ] at hmul
    refine hmul.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    have hpos : (Nat.fib (n + d) : ℝ) ≠ 0 := by exact_mod_cast (Nat.fib_pos.mpr (by omega)).ne'
    simp only [Function.comp_apply, show n + (d + 1) = n + d + 1 by omega]; field_simp [hpos]
private lemma tendsto_fib_add_int_div_fib (j : ℤ) :
    Tendsto (fun n : ℕ ↦ (Nat.fib ((n : ℤ) + j).toNat : ℝ) / (Nat.fib n : ℝ))
      atTop (𝓝 (φ ^ j)) := by
  cases j with
  | ofNat d =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact (tendsto_fib_add_div_fib d).congr' (eventually_ge_atTop 1 |>.mono fun n _ ↦ by
      simp only [show ((n : ℤ) + (d : ℤ)).toNat = n + d by omega])
  | negSucc d =>
    set k : ℕ := d + 1; rw [show Int.negSucc d = -(k : ℤ) from rfl, zpow_neg, zpow_natCast]
    have h1 := ((tendsto_fib_add_div_fib k).comp (tendsto_sub_atTop_nat k)).inv₀
      (pow_ne_zero k Real.goldenRatio_ne_zero)
    exact h1.congr' (eventually_ge_atTop (k + 1) |>.mono fun n hn ↦ by
      simp only [Function.comp_apply, show ((n : ℤ) + -(k : ℤ)).toNat = n - k by omega,
        show n - k + k = n by omega, inv_div])
private lemma tendsto_fib_add_int_sq_div_fib_sq (j : ℤ) :
    Tendsto (fun n : ℕ ↦ (Nat.fib ((n : ℤ) + j).toNat : ℝ) ^ 2 / (Nat.fib n : ℝ) ^ 2)
      atTop (𝓝 (φ ^ (2 * j))) := by
  have h := (tendsto_fib_add_int_div_fib j).pow 2
  rw [← zpow_natCast (φ ^ j) 2, ← zpow_mul, show j * ((2 : ℕ) : ℤ) = 2 * j by ring] at h
  exact h.congr fun n ↦ div_pow _ _ 2

/-- Scale index `t_*(X)`: the largest even integer `t ≥ 2` such that `F_t^2 ≤ X`. -/
noncomputable def evenScaleIndex (X : ℝ) : ℕ :=
  sSup {t : ℕ | 2 ≤ t ∧ Even t ∧ (Nat.fib t : ℝ) ^ 2 ≤ X}
theorem evenScaleIndex_def (X : ℝ) :
    evenScaleIndex X = sSup {t : ℕ | 2 ≤ t ∧ Even t ∧ (Nat.fib t : ℝ) ^ 2 ≤ X} := by rfl
private lemma evenScaleIndex_set_nonempty {X : ℝ} (hX : 1 ≤ X) :
    {t : ℕ | 2 ≤ t ∧ Even t ∧ (Nat.fib t : ℝ) ^ 2 ≤ X}.Nonempty :=
  ⟨2, le_rfl, even_two, by simp only [Nat.fib_two, Nat.cast_one, one_pow]; exact hX⟩
private lemma evenScaleIndex_set_bddAbove (X : ℝ) :
    BddAbove {t : ℕ | 2 ≤ t ∧ Even t ∧ (Nat.fib t : ℝ) ^ 2 ≤ X} := by
  refine ⟨max 5 ⌊X⌋₊, fun t ht ↦ ?_⟩
  rcases lt_or_ge t 5 with ht5 | ht5
  · exact le_trans ht5.le (le_max_left _ _)
  · have hfib : (t : ℝ) ≤ Nat.fib t := by exact_mod_cast Nat.le_fib_self ht5
    have h1 : (1 : ℝ) ≤ Nat.fib t := by linarith [show (5 : ℝ) ≤ t by exact_mod_cast ht5]
    exact le_trans (Nat.le_floor (le_trans (by nlinarith) ht.2.2)) (le_max_right _ _)
private lemma evenScaleIndex_mem {X : ℝ} (hX : 1 ≤ X) :
    evenScaleIndex X ∈ {t : ℕ | 2 ≤ t ∧ Even t ∧ (Nat.fib t : ℝ) ^ 2 ≤ X} :=
  Nat.sSup_mem (evenScaleIndex_set_nonempty hX) (evenScaleIndex_set_bddAbove X)

theorem two_le_evenScaleIndex {X : ℝ} (hX : 1 ≤ X) : 2 ≤ evenScaleIndex X :=
  (evenScaleIndex_mem hX).1
theorem even_evenScaleIndex {X : ℝ} (hX : 1 ≤ X) : Even (evenScaleIndex X) :=
  (evenScaleIndex_mem hX).2.1
theorem fib_sq_evenScaleIndex_le {X : ℝ} (hX : 1 ≤ X) :
    (Nat.fib (evenScaleIndex X) : ℝ) ^ 2 ≤ X := (evenScaleIndex_mem hX).2.2
theorem lt_fib_sq_evenScaleIndex_add_two {X : ℝ} (hX : 1 ≤ X) :
    X < (Nat.fib (evenScaleIndex X + 2) : ℝ) ^ 2 := by
  by_contra hle; push Not at hle
  have := le_csSup (evenScaleIndex_set_bddAbove X)
    ⟨by have := two_le_evenScaleIndex hX; omega, (even_evenScaleIndex hX).add even_two, hle⟩
  rw [← evenScaleIndex_def] at this; omega
theorem tendsto_evenScaleIndex_atTop : Tendsto evenScaleIndex atTop atTop := by
  rw [tendsto_atTop_atTop]; intro N; set M : ℕ := max 2 (2 * N)
  refine ⟨max 1 ((Nat.fib M : ℝ) ^ 2), fun X hX ↦ ?_⟩
  have hM_even : Even M := by
    rcases le_or_gt 2 (2 * N) with h | h
    · rw [show M = 2 * N from max_eq_right h]; exact even_two_mul N
    · rw [show M = 2 from max_eq_left h.le]; exact even_two
  have hle : M ≤ evenScaleIndex X := le_csSup (evenScaleIndex_set_bddAbove X)
    ⟨le_max_left _ _, hM_even, le_trans (le_max_right _ _) hX⟩
  exact le_trans (le_trans (by omega : N ≤ 2 * N) (le_max_right _ _)) hle

/-- Phase parameter `λ_X = X / F_{t_*(X)}^2`. -/
noncomputable def scaleParam (X : ℝ) : ℝ := X / (Nat.fib (evenScaleIndex X) : ℝ) ^ 2
theorem scaleParam_def (X : ℝ) : scaleParam X = X / (Nat.fib (evenScaleIndex X) : ℝ) ^ 2 := by rfl
theorem one_le_scaleParam {X : ℝ} (hX : 1 ≤ X) : 1 ≤ scaleParam X := by
  have hpos : (0 : ℝ) < (Nat.fib (evenScaleIndex X) : ℝ) ^ 2 := by
    have := Nat.fib_pos.mpr (show 0 < evenScaleIndex X by have := two_le_evenScaleIndex hX; omega)
    positivity
  exact (one_le_div hpos).mpr (fib_sq_evenScaleIndex_le hX)
theorem scaleParam_lt_ratio {X : ℝ} (hX : 1 ≤ X) :
    scaleParam X < ((Nat.fib (evenScaleIndex X + 2) : ℝ) / (Nat.fib (evenScaleIndex X) : ℝ)) ^ 2 :=
  by
  have hpos : (0 : ℝ) < (Nat.fib (evenScaleIndex X) : ℝ) ^ 2 := by
    have := Nat.fib_pos.mpr (show 0 < evenScaleIndex X by have := two_le_evenScaleIndex hX; omega)
    positivity
  rw [scaleParam_def, div_pow]
  exact div_lt_div_of_pos_right (lt_fib_sq_evenScaleIndex_add_two hX) hpos
theorem scaleParam_lt_nine {X : ℝ} (hX : 1 ≤ X) : scaleParam X < 9 := by
  have he := two_le_evenScaleIndex hX
  have hFpos : (0 : ℝ) < Nat.fib (evenScaleIndex X) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hF2 : Nat.fib (evenScaleIndex X + 2) ≤ 3 * Nat.fib (evenScaleIndex X) := by
    have := Nat.fib_add_two (n := evenScaleIndex X)
    have := Nat.fib_add_one (n := evenScaleIndex X) (by omega)
    have := Nat.fib_mono (show evenScaleIndex X - 1 ≤ evenScaleIndex X by omega); omega
  have hrat : (Nat.fib (evenScaleIndex X + 2) : ℝ) / (Nat.fib (evenScaleIndex X) : ℝ) ≤ 3 := by
    rw [div_le_iff₀ hFpos]; exact_mod_cast hF2
  exact lt_of_lt_of_le (scaleParam_lt_ratio hX)
    (by nlinarith [div_nonneg (Nat.cast_nonneg (Nat.fib (evenScaleIndex X + 2))) hFpos.le])
theorem scaleParam_eventually_lt_phi_pow_four_add {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in atTop, scaleParam X < φ ^ 4 + ε := by
  have hlim : Tendsto (fun X : ℝ ↦
      (Nat.fib (evenScaleIndex X + 2) : ℝ) ^ 2 / (Nat.fib (evenScaleIndex X) : ℝ) ^ 2)
      atTop (𝓝 (φ ^ 4)) := by
    have h := (tendsto_fib_add_int_sq_div_fib_sq 2).comp tendsto_evenScaleIndex_atTop
    rw [show (2 : ℤ) * 2 = (4 : ℕ) by rfl, zpow_natCast] at h
    exact h.congr fun X ↦ by
      simp only [Function.comp_apply, show ((evenScaleIndex X : ℤ) + 2).toNat =
        evenScaleIndex X + 2 by omega]
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hlim.eventually (Metric.ball_mem_nhds _ hε)] with X hX hdist
  rw [Real.dist_eq] at hdist; have hlt := scaleParam_lt_ratio hX; rw [div_pow] at hlt
  linarith [(abs_lt.mp hdist).2]
theorem scaleParam_eventually_lt_eight : ∀ᶠ X in atTop, scaleParam X < 8 := by
  have hphi4 : φ ^ 4 < 7 := by
    have hsq := Real.goldenRatio_sq
    have h4 : φ ^ 4 = 3 * φ + 2 := by
      calc φ ^ 4 = (φ ^ 2) ^ 2 := by ring
        _ = 3 * φ + 2 := by rw [hsq]; nlinarith [hsq]
    have hsqrt : √5 < 9 / 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith [show φ < 13 / 8 by rw [Real.goldenRatio]; linarith]
  exact (scaleParam_eventually_lt_phi_pow_four_add (by norm_num : (0 : ℝ) < 1)).mono
    fun _ hX ↦ by linarith
private lemma odd_scale_mem_Icc {X : ℝ} (hX : 1 ≤ X) :
    X / (Nat.fib (evenScaleIndex X - 1) : ℝ) ^ 2 ∈ Set.Icc (1 : ℝ) 40 := by
  set e := evenScaleIndex X; have he : 2 ≤ e := two_le_evenScaleIndex hX
  have hF1 : (0 : ℝ) < Nat.fib (e - 1) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hF0 : (0 : ℝ) < Nat.fib e := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hmono : (Nat.fib (e - 1) : ℝ) ^ 2 ≤ (Nat.fib e : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.fib_mono (by omega)) 2
  have hle2 : Nat.fib e ≤ 2 * Nat.fib (e - 1) := by
    have hrec := Nat.fib_add_one (n := e - 1) (by omega)
    rw [show e - 1 + 1 = e by omega] at hrec
    have := Nat.fib_mono (show e - 1 - 1 ≤ e - 1 by omega); omega
  have hrat : (Nat.fib e : ℝ) / (Nat.fib (e - 1) : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hF1]; exact_mod_cast hle2
  have hsq : ((Nat.fib e : ℝ) / (Nat.fib (e - 1) : ℝ)) ^ 2 ≤ 4 := by
    nlinarith [div_nonneg hF0.le hF1.le]
  have heq : X / (Nat.fib (e - 1) : ℝ) ^ 2 =
      scaleParam X * ((Nat.fib e : ℝ) / (Nat.fib (e - 1) : ℝ)) ^ 2 := by
    rw [scaleParam_def, show evenScaleIndex X = e from rfl]; field_simp [hF1.ne', hF0.ne']
  exact ⟨(one_le_div (pow_pos hF1 2)).mpr (hmono.trans (fib_sq_evenScaleIndex_le hX)),
    by rw [heq]; nlinarith [scaleParam_lt_nine hX, one_le_scaleParam hX]⟩

end CountingAndScale

/-! ### 2. Layer decomposition, canonical block bounds, and unified asymptotic engine -/
section LayerSummation

/-- Set of right endpoints `u + m` of occurrences `u ∈ U_ℓ(m)`. -/
def upRightSet (ℓ m : ℕ) : Set ℕ := {n : ℕ | m ≤ n ∧ n - m ∈ upOccurrences ℓ m}
theorem upRightSet_def (ℓ m : ℕ) :
    upRightSet ℓ m = {n : ℕ | m ≤ n ∧ n - m ∈ upOccurrences ℓ m} := by rfl
private lemma mem_downOccurrences_spec {ℓ m n : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (hn : n ∈ downOccurrences ℓ m) : 2 ≤ n ∧ Even (canonicalIndex n) := by
  have h := ((mem_downOccurrences_iff hℓ hm).mp hn).1; rw [downSet_def] at h; exact h
private lemma mem_upRightSet_spec {ℓ m n : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (hn : n ∈ upRightSet ℓ m) : 2 ≤ n ∧ Odd (canonicalIndex n) := by
  rw [upRightSet_def] at hn; have h := ((mem_upOccurrences_iff hℓ hm).mp hn.2).2.1
  rw [Nat.sub_add_cancel hn.1, upSet_def] at h; exact h
private lemma fib_succ_le_of_mem_canonicalSet {t n : ℕ} (ht : 2 ≤ t) (hn : n ∈ canonicalSet t) :
    Nat.fib (t + 1) ≤ n := by
  rw [canonicalSet_def] at hn; rcases hn with ⟨a, b, ha, hab, _, rfl⟩
  have hrec := Nat.fib_add_one (n := t) (by omega); nlinarith
private lemma canonicalSet_disjoint_of_ne {t₁ t₂ : ℕ} (ht₁ : 2 ≤ t₁) (ht₂ : 2 ≤ t₂)
    (hne : t₁ ≠ t₂) : Disjoint (canonicalSet t₁) (canonicalSet t₂) := by
  rw [Set.disjoint_left]; intro n h1 h2
  rw [mem_canonicalSet_iff ht₁] at h1; rw [mem_canonicalSet_iff ht₂] at h2
  exact hne (h1.2.symm.trans h2.2)
private lemma ncard_biUnion_finset {f : ℕ → Set ℕ} (s : Finset ℕ)
    (hfin : ∀ t ∈ s, (f t).Finite) (hdisj : Set.PairwiseDisjoint (s : Set ℕ) f) :
    (⋃ t ∈ s, f t).ncard = ∑ t ∈ s, (f t).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hd : Disjoint (f a) (⋃ t ∈ s, f t) := Set.disjoint_iUnion₂_right.mpr fun t ht ↦
      hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem ht) (by rintro rfl; exact has ht)
    have hfs : (⋃ t ∈ s, f t).Finite :=
      s.finite_toSet.biUnion fun t ht ↦ hfin t (Finset.mem_insert_of_mem ht)
    rw [Finset.sum_insert has, Finset.set_biUnion_insert,
      Set.ncard_union_eq hd (hfin a (Finset.mem_insert_self a s)) hfs,
      ih (fun t ht ↦ hfin t (Finset.mem_insert_of_mem ht))
        (hdisj.subset (Finset.subset_insert a s))]
private lemma countUpTo_eq_sum_layers (A : Set ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hA : ∀ n ∈ A, 2 ≤ n ∧ P (canonicalIndex n)) {X : ℝ} (hX : 0 ≤ X)
    {T : ℕ} (hT : ∀ t > T, X < (Nat.fib (t + 1) : ℝ)) :
    countUpTo A X = ∑ t ∈ (Finset.Icc 2 T).filter P,
      (canonicalSet t ∩ {n : ℕ | (n : ℝ) ≤ X} ∩ A).ncard := by
  have hunion : A ∩ {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X} =
      ⋃ t ∈ (Finset.Icc 2 T).filter P, canonicalSet t ∩ {n : ℕ | (n : ℝ) ≤ X} ∩ A := by
    ext n; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_Icc]
    constructor
    · rintro ⟨hnA, _, hnX⟩; obtain ⟨hn2, hPn⟩ := hA n hnA
      have ht2 := two_le_canonicalIndex hn2
      have hmem : n ∈ canonicalSet (canonicalIndex n) := (mem_canonicalSet_iff ht2).mpr ⟨hn2, rfl⟩
      have htT : canonicalIndex n ≤ T := by
        by_contra hgt; push Not at hgt
        have h1 : (Nat.fib (canonicalIndex n + 1) : ℝ) ≤ n := by
          exact_mod_cast fib_succ_le_of_mem_canonicalSet ht2 hmem
        linarith [hT _ hgt]
      exact ⟨canonicalIndex n, ⟨⟨ht2, htT⟩, hPn⟩, ⟨hmem, hnX⟩, hnA⟩
    · rintro ⟨t, ⟨⟨ht2, _⟩, _⟩, ⟨hmem, hnX⟩, hnA⟩
      exact ⟨hnA, by have := ((mem_canonicalSet_iff ht2).mp hmem).1; omega, hnX⟩
  rw [countUpTo_def, hunion]
  refine ncard_biUnion_finset _ (fun _ _ ↦ (Set.finite_Icc 0 ⌊X⌋₊).subset fun n hn ↦
    ⟨Nat.zero_le n, (Nat.le_floor_iff hX).mpr hn.1.2⟩) fun t₁ ht₁ t₂ ht₂ hne ↦ ?_
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ht₁ ht₂
  exact (canonicalSet_disjoint_of_ne ht₁.1.1 ht₂.1.1 hne).mono
    (Set.inter_subset_left.trans Set.inter_subset_left)
    (Set.inter_subset_left.trans Set.inter_subset_left)
private lemma canonicalSet_subset_box (t M : ℕ) {S : Set ℕ}
    (hS : ∀ n ∈ S, ∃ a b, 1 ≤ a ∧ a ≤ b ∧ b ≤ M ∧ n = a * Nat.fib t + b * Nat.fib (t - 1)) :
    S ⊆ (fun p : ℕ × ℕ ↦ p.1 * Nat.fib t + p.2 * Nat.fib (t - 1)) ''
      (↑(Finset.Icc 1 M ×ˢ Finset.Icc 1 M) : Set (ℕ × ℕ)) := fun n hn ↦ by
  rcases hS n hn with ⟨a, b, ha, hab, hb, rfl⟩
  exact ⟨(a, b), by simp [ha, hab.trans hb, ha.trans hab, hb], rfl⟩
private lemma ncard_box_image_le (t M : ℕ) {S : Set ℕ}
    (hS : ∀ n ∈ S, ∃ a b, 1 ≤ a ∧ a ≤ b ∧ b ≤ M ∧ n = a * Nat.fib t + b * Nat.fib (t - 1)) :
    S.ncard ≤ M ^ 2 := by
  let f : ℕ × ℕ → ℕ := fun p ↦ p.1 * Nat.fib t + p.2 * Nat.fib (t - 1)
  have hfin := (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).finite_toSet
  exact (Set.ncard_le_ncard (canonicalSet_subset_box t M hS) (hfin.image f)).trans <|
    (Set.ncard_image_le hfin).trans_eq (by
      rw [Set.ncard_coe_finset, Finset.card_product, Nat.card_Icc, show M + 1 - 1 = M by omega, sq])
private lemma finite_canonicalSet (t : ℕ) : (canonicalSet t).Finite :=
  ((Finset.Icc 1 (Nat.fib t) ×ˢ Finset.Icc 1 (Nat.fib t)).finite_toSet.image _).subset
    (canonicalSet_subset_box t (Nat.fib t) fun n hn ↦ by rw [canonicalSet_def] at hn; exact hn)
private lemma ncard_canonicalSet_le_sq (t : ℕ) : (canonicalSet t).ncard ≤ Nat.fib t ^ 2 :=
  ncard_box_image_le t (Nat.fib t) fun n hn ↦ by rw [canonicalSet_def] at hn; exact hn
private lemma ncard_canonicalSet_inter_le_sq {t : ℕ} (ht : 2 ≤ t) (X : ℝ) :
    (canonicalSet t ∩ {n : ℕ | (n : ℝ) ≤ X}).ncard ≤ ⌊X / (Nat.fib (t - 1) : ℝ)⌋₊ ^ 2 := by
  have hFpos : (0 : ℝ) < Nat.fib (t - 1) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  refine ncard_box_image_le t _ fun n ⟨hn, hnX⟩ ↦ ?_
  rw [canonicalSet_def] at hn; rcases hn with ⟨a, b, ha, hab, _, rfl⟩
  have hble : (b : ℝ) * Nat.fib (t - 1) ≤ (a * Nat.fib t + b * Nat.fib (t - 1) : ℕ) := by
    exact_mod_cast Nat.le_add_left (b * Nat.fib (t - 1)) (a * Nat.fib t)
  exact ⟨a, b, ha, hab, Nat.le_floor ((le_div_iff₀ hFpos).mpr (hble.trans hnX)), rfl⟩
private lemma geom_Icc_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (a b : ℕ) :
    ∑ k ∈ Finset.Icc a b, r ^ k ≤ r ^ a / (1 - r) := by
  rcases lt_or_ge b a with hba | hab
  · rw [Finset.Icc_eq_empty_of_lt hba, Finset.sum_empty]
    exact div_nonneg (pow_nonneg hr0 a) (by linarith)
  · have hbij : ∑ k ∈ Finset.Icc a b, r ^ k = r ^ a * ∑ i ∈ Finset.range (b - a + 1), r ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ ↦ k - a)
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
        (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
        (fun i hi ↦ by
          rw [Finset.mem_range] at hi
          exact ⟨a + i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [← pow_add, show a + (k - a) = k by omega])
    rw [hbij, geom_sum_eq hr1.ne, show (r ^ (b - a + 1) - 1) / (r - 1) =
        (1 - r ^ (b - a + 1)) / (1 - r) by rw [← neg_div_neg_eq, neg_sub, neg_sub], ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (by nlinarith [pow_nonneg hr0 a, pow_nonneg hr0 (b - a + 1)]) (by linarith)
private lemma sum_le_geom_of_inj {S : Finset ℕ} {a : ℕ → ℝ} {g : ℕ → ℕ} {C r : ℝ}
    {lo hi : ℕ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hinj : ∀ t₁ ∈ S, ∀ t₂ ∈ S, g t₁ = g t₂ → t₁ = t₂)
    (himg : ∀ t ∈ S, g t ∈ Finset.Icc lo hi) (hbd : ∀ t ∈ S, a t ≤ C * r ^ (g t)) :
    ∑ t ∈ S, a t ≤ C * r ^ lo / (1 - r) := by
  have h1 : ∑ t ∈ S, a t ≤ ∑ k ∈ S.image g, C * r ^ k := by
    rw [Finset.sum_image (fun t₁ ht₁ t₂ ht₂ h ↦ hinj t₁ ht₁ t₂ ht₂ h)]; exact Finset.sum_le_sum hbd
  have h2 : ∑ k ∈ S.image g, C * r ^ k ≤ ∑ k ∈ Finset.Icc lo hi, C * r ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr himg)
      (fun _ _ _ ↦ by positivity)
  calc ∑ t ∈ S, a t ≤ C * ∑ k ∈ Finset.Icc lo hi, r ^ k := by
        rw [Finset.mul_sum]; exact h1.trans h2
    _ ≤ C * (r ^ lo / (1 - r)) := mul_le_mul_of_nonneg_left (geom_Icc_sum_le hr0 hr1 lo hi) hC
    _ = C * r ^ lo / (1 - r) := by ring
private lemma layerVolume_le_two (ℓ m : ℕ) (s : ℝ) : layerVolume ℓ m s ≤ 2 := by
  have h2 : layerVolume ℓ m 2 ≤ 2 := by
    have hlip := (layerVolume_lipschitz ℓ m).dist_le_mul 2 0
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, layerVolume_eq_zero_of_nonpos le_rfl,
      sub_zero, abs_of_nonneg (layerVolume_nonneg ℓ m 2),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hlip
    exact hlip
  rcases le_or_gt s 2 with hs | hs
  · exact (layerVolume_mono ℓ m hs).trans h2
  · rw [layerVolume_const_of_two_le ℓ m hs.le]; exact h2
private lemma phaseProfile_sub_central_sum_le (ℓ m H : ℕ) {lam K : ℝ}
    (h1 : 1 ≤ lam) (hK : lam ≤ K) :
    0 ≤ phaseProfile ℓ m lam - ∑ j ∈ Finset.Icc (-(H : ℤ)) H,
        (1 / lam) * (φ ^ (4 * j) * layerVolume ℓ m (lam * φ ^ (-(4 * j)))) ∧
    phaseProfile ℓ m lam - ∑ j ∈ Finset.Icc (-(H : ℤ)) H,
        (1 / lam) * (φ ^ (4 * j) * layerVolume ℓ m (lam * φ ^ (-(4 * j)))) ≤
      (2 + φ ^ 2 * K / 2) * (φ ^ (-4 : ℤ)) ^ (H + 1) / (1 - φ ^ (-4 : ℤ)) := by
  have hlam : 0 < lam := by linarith
  set f : ℤ → ℝ := fun j ↦ (1 / lam) * (φ ^ (4 * j) * layerVolume ℓ m (lam * φ ^ (-(4 * j))))
  have hf_tsum : ∑' j : ℤ, f j = phaseProfile ℓ m lam := by
    rw [tsum_mul_left, tsum_layerVolume_eq_mul_phaseProfile ℓ m hlam, ← mul_assoc,
      one_div_mul_cancel hlam.ne', one_mul]
  have hIcc_atTop : Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup Int.natAbs, fun N hN x hx ↦ by
      have := le_trans (Finset.le_sup (f := Int.natAbs) hx) hN
      rw [Finset.mem_Icc]; constructor <;> omega⟩
  have htend : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f j)
      atTop (𝓝 (phaseProfile ℓ m lam)) := by
    rw [← hf_tsum]
    exact ((summable_layerVolume_scale ℓ m hlam).mul_left (1 / lam)).hasSum.comp hIcc_atTop
  have hr_pos : 0 < φ ^ (-4 : ℤ) := zpow_pos Real.goldenRatio_pos _
  have hr_lt : φ ^ (-4 : ℤ) < 1 := by
    rw [← zpow_zero φ]; exact (zpow_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by norm_num)
  have hdiff_bound : ∀ N ≥ H,
      0 ≤ (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f j) - ∑ j ∈ Finset.Icc (-(H : ℤ)) H, f j ∧
      (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f j) - ∑ j ∈ Finset.Icc (-(H : ℤ)) H, f j ≤
        (2 + φ ^ 2 * K / 2) * (φ ^ (-4 : ℤ)) ^ (H + 1) / (1 - φ ^ (-4 : ℤ)) := fun N hHN ↦ by
    rw [← Finset.sum_sdiff (Finset.Icc_subset_Icc (by omega) (by omega) :
      Finset.Icc (-(H : ℤ)) H ⊆ Finset.Icc (-(N : ℤ)) N), add_sub_cancel_right]
    refine ⟨Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity)
      (mul_nonneg (zpow_pos Real.goldenRatio_pos _).le (layerVolume_nonneg ℓ m _)), ?_⟩
    have hsdiff_eq : Finset.Icc (-(N : ℤ)) N \ Finset.Icc (-(H : ℤ)) H =
        (Finset.Icc (H + 1) N).image (fun k : ℕ ↦ (k : ℤ)) ∪
        (Finset.Icc (H + 1) N).image (fun k : ℕ ↦ -(k : ℤ)) := by
      ext j; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
      refine ⟨fun ⟨⟨hj1, hj2⟩, hnot⟩ ↦ ?_, by
        rintro (⟨k, ⟨hk1, hk2⟩, rfl⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩) <;> constructor <;> omega⟩
      rcases lt_or_ge j 0 with hneg | hpos
      · exact Or.inr ⟨(-j).toNat, ⟨by omega, by omega⟩, by omega⟩
      · exact Or.inl ⟨j.toNat, ⟨by omega, by omega⟩, by omega⟩
    have hdisj : Disjoint ((Finset.Icc (H + 1) N).image (fun k : ℕ ↦ (k : ℤ)))
        ((Finset.Icc (H + 1) N).image (fun k : ℕ ↦ -(k : ℤ))) := by
      refine Finset.disjoint_left.mpr fun j hj1 hj2 ↦ ?_
      simp only [Finset.mem_image, Finset.mem_Icc] at hj1 hj2
      rcases hj1 with ⟨k₁, ⟨hk₁, _⟩, rfl⟩; rcases hj2 with ⟨k₂, ⟨hk₂, _⟩, heq⟩; omega
    rw [hsdiff_eq, Finset.sum_union hdisj,
      Finset.sum_image (g := fun k : ℕ ↦ (k : ℤ)) (fun _ _ _ _ h ↦ Int.ofNat.inj h),
      Finset.sum_image (g := fun k : ℕ ↦ -(k : ℤ)) (fun _ _ _ _ h ↦ Int.ofNat.inj (neg_inj.mp h)),
      ← Finset.sum_add_distrib]
    have hterm : ∀ k ∈ Finset.Icc (H + 1) N,
        f (k : ℤ) + f (-(k : ℤ)) ≤ (2 + φ ^ 2 * K / 2) * (φ ^ (-4 : ℤ)) ^ k := fun k _ ↦ by
      have hpow_neg : φ ^ (-(4 * (k : ℤ))) = (φ ^ (-4 : ℤ)) ^ k := by
        rw [← zpow_natCast, ← zpow_mul, show -(4 * (k : ℤ)) = (-4 : ℤ) * (k : ℤ) by ring]
      have hfk_neg : f (-(k : ℤ)) ≤ 2 * (φ ^ (-4 : ℤ)) ^ k := by
        change (1 / lam) * (φ ^ (4 * -(k : ℤ)) *
          layerVolume ℓ m (lam * φ ^ (-(4 * -(k : ℤ))))) ≤ 2 * (φ ^ (-4 : ℤ)) ^ k
        rw [show 4 * -(k : ℤ) = -(4 * (k : ℤ)) by ring, hpow_neg]
        have hinv := div_le_one_of_le₀ h1 hlam.le
        have hv := layerVolume_le_two ℓ m (lam * φ ^ (- -(4 * (k : ℤ))))
        have hnn := mul_nonneg (pow_nonneg hr_pos.le k)
          (layerVolume_nonneg ℓ m (lam * φ ^ (- -(4 * (k : ℤ)))))
        nlinarith [pow_nonneg hr_pos.le k]
      have hfk_pos : f (k : ℤ) ≤ (φ ^ 2 * K / 2) * (φ ^ (-4 : ℤ)) ^ k := by
        set w : ℝ := φ ^ (-(4 * (k : ℤ)))
        change (1 / lam) * (φ ^ (4 * (k : ℤ)) * layerVolume ℓ m (lam * w)) ≤
          (φ ^ 2 * K / 2) * (φ ^ (-4 : ℤ)) ^ k
        have hv := layerVolume_le_sq ℓ m (by positivity : 0 ≤ lam * w)
        have hsq_eq : (1 / lam) * (φ ^ (4 * (k : ℤ)) * (φ ^ 2 * (lam * w) ^ 2 / 2)) =
            (φ ^ 2 * lam / 2) * (φ ^ (-4 : ℤ)) ^ k := by
          rw [mul_pow, ← hpow_neg]
          have hcancel : φ ^ (4 * (k : ℤ)) * w ^ 2 = w := by
            simp only [w, sq, ← zpow_add₀ Real.goldenRatio_ne_zero]; congr 1; ring
          calc _ = (lam / lam) * (φ ^ 2 * lam / 2) * (φ ^ (4 * (k : ℤ)) * w ^ 2) := by ring
            _ = _ := by rw [div_self hlam.ne', one_mul, hcancel]
        have h1' : (1 / lam) * (φ ^ (4 * (k : ℤ)) * layerVolume ℓ m (lam * w)) ≤
            (φ ^ 2 * lam / 2) * (φ ^ (-4 : ℤ)) ^ k := by
          rw [← hsq_eq]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hv (zpow_pos Real.goldenRatio_pos _).le) (by positivity)
        exact h1'.trans (by gcongr)
      linarith
    have hK0 : 0 ≤ K := by linarith
    calc ∑ k ∈ Finset.Icc (H + 1) N, (f (k : ℤ) + f (-(k : ℤ)))
        ≤ (2 + φ ^ 2 * K / 2) * ∑ k ∈ Finset.Icc (H + 1) N, (φ ^ (-4 : ℤ)) ^ k := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ (2 + φ ^ 2 * K / 2) * ((φ ^ (-4 : ℤ)) ^ (H + 1) / (1 - φ ^ (-4 : ℤ))) :=
          mul_le_mul_of_nonneg_left (geom_Icc_sum_le hr_pos.le hr_lt (H + 1) N) (by positivity)
      _ = (2 + φ ^ 2 * K / 2) * (φ ^ (-4 : ℤ)) ^ (H + 1) / (1 - φ ^ (-4 : ℤ)) := by ring
  have htend_sub := htend.sub_const (∑ j ∈ Finset.Icc (-(H : ℤ)) H, f j)
  exact ⟨ge_of_tendsto htend_sub (eventually_atTop.mpr ⟨H, fun N hN ↦ (hdiff_bound N hN).1⟩),
    le_of_tendsto htend_sub (eventually_atTop.mpr ⟨H, fun N hN ↦ (hdiff_bound N hN).2⟩)⟩
private lemma tendsto_parity_layer_density_sub_phaseProfile {ℓ m : ℕ}
    (A : Set ℕ) (layerC : ℕ → ℝ → ℕ) (P : ℕ → Prop) (b : ℝ → ℕ)
    (hA : ∀ n ∈ A, 2 ≤ n ∧ P (canonicalIndex n))
    (hlayerC : ∀ t ≥ 2, ∀ X ≥ 0,
      layerC t (X / (Nat.fib t : ℝ) ^ 2) = (canonicalSet t ∩ {n : ℕ | (n : ℝ) ≤ X} ∩ A).ncard)
    (hP_add : ∀ t k : ℕ, P t → P (t + 2 * k))
    (hP_sub : ∀ t k : ℕ, 2 * k ≤ t → P t → P (t - 2 * k))
    (hP_even_diff : ∀ t s : ℕ, P t → P s → Even (t + s))
    (hunif : ∀ ε > 0, ∀ᶠ t in atTop, P t → ∀ s ≥ 0,
      |(layerC t s : ℝ) / (Nat.fib t : ℝ) ^ 2 - layerVolume ℓ m s| < ε)
    (hb_top : Tendsto b atTop atTop) (hb_P : ∀ᶠ X in atTop, P (b X))
    (hb_lo : ∀ᶠ X in atTop, 1 ≤ X / (Nat.fib (b X) : ℝ) ^ 2)
    (hb_hi : ∀ᶠ X in atTop, X / (Nat.fib (b X) : ℝ) ^ 2 ≤ 40) :
    Tendsto (fun X : ℝ ↦
      (countUpTo A X : ℝ) / X - phaseProfile ℓ m (X / (Nat.fib (b X) : ℝ) ^ 2)) atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_atTop]; intro ε hε
  set r : ℝ := φ ^ (-4 : ℤ); have hr_pos : 0 < r := zpow_pos Real.goldenRatio_pos _
  have hr_lt : r < 1 := by
    rw [← zpow_zero φ]; exact (zpow_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by norm_num)
  have h1r_pos : 0 < 1 - r := by linarith
  set Ctail : ℝ := (9 + 40 * 9 * φ ^ 2 + (2 + φ ^ 2 * 40 / 2)) / (1 - r)
  have hCtail_pos : 0 < Ctail := by positivity
  have hpow_zero : Tendsto (fun H : ℕ ↦ Ctail * r ^ (H + 1)) atTop (𝓝 0) := by
    simpa [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt).comp
      (tendsto_add_atTop_nat 1)).const_mul Ctail
  obtain ⟨H, hH_tail⟩ := (Metric.tendsto_atTop.mp hpow_zero) (ε / 2) (by linarith)
  specialize hH_tail H le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hH_tail
  have hcentral_term : ∀ j ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), ∀ᶠ X in atTop,
      |(layerC ((b X : ℤ) + 2 * j).toNat (X / (Nat.fib ((b X : ℤ) + 2 * j).toNat : ℝ) ^ 2) : ℝ) /
        X - (1 / (X / (Nat.fib (b X) : ℝ) ^ 2)) * (φ ^ (4 * j) *
          layerVolume ℓ m ((X / (Nat.fib (b X) : ℝ) ^ 2) * φ ^ (-(4 * j))))| <
        ε / (2 * ((2 * H + 1 : ℕ) : ℝ)) := fun j hj ↦ by
    set δ : ℝ := ε / (2 * ((2 * H + 1 : ℕ) : ℝ)); have hδ : 0 < δ := by positivity
    set c : ℝ := φ ^ (4 * j); have hc_pos : 0 < c := zpow_pos Real.goldenRatio_pos _
    have hrho_lim : Tendsto (fun X : ℝ ↦
        (Nat.fib ((b X : ℤ) + 2 * j).toNat : ℝ) ^ 2 / (Nat.fib (b X) : ℝ) ^ 2) atTop (𝓝 c) := by
      have h := (tendsto_fib_add_int_sq_div_fib_sq (2 * j)).comp hb_top
      rw [show (2 : ℤ) * (2 * j) = 4 * j by ring] at h; exact h
    have ht_top : Tendsto (fun X : ℝ ↦ ((b X : ℤ) + 2 * j).toNat) atTop atTop := by
      rw [tendsto_atTop_atTop] at hb_top ⊢; intro N; obtain ⟨M, hM⟩ := hb_top (N + 2 * H + 2)
      exact ⟨M, fun X hX ↦ by have := hM X hX; rw [Finset.mem_Icc] at hj; omega⟩
    have h1 := hrho_lim.eventually (Metric.ball_mem_nhds _ (by positivity :
      0 < min (δ / 6) (min 1 (c / 2))))
    have h2 := (hrho_lim.inv₀ hc_pos.ne').eventually (Metric.ball_mem_nhds _ (by positivity :
      0 < δ / (3 * (c + 1) * 40)))
    have h3 := ht_top.eventually (hunif (δ / (3 * (c + 1))) (by positivity))
    have hb_ge := hb_top.eventually (eventually_ge_atTop (2 * H + 4))
    filter_upwards [eventually_ge_atTop (1 : ℝ), hb_ge,
      hb_P, hb_lo, hb_hi, h1, h2, h3] with X hX1 hb_big hbP hlo hhi hrho1 hrho2 hunifX
    rw [Finset.mem_Icc] at hj; rw [Real.dist_eq] at hrho1 hrho2
    set t : ℕ := ((b X : ℤ) + 2 * j).toNat; set lam : ℝ := X / (Nat.fib (b X) : ℝ) ^ 2
    set rho : ℝ := (Nat.fib t : ℝ) ^ 2 / (Nat.fib (b X) : ℝ) ^ 2
    have hPt : P t := by
      rcases le_or_gt 0 j with hj0 | hj0
      · rw [show t = b X + 2 * j.toNat by omega]; exact hP_add _ _ hbP
      · rw [show t = b X - 2 * (-j).toNat by omega]; exact hP_sub _ _ (by omega) hbP
    have hFb_pos : (0 : ℝ) < Nat.fib (b X) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
    have hFt_pos : (0 : ℝ) < Nat.fib t := by exact_mod_cast Nat.fib_pos.mpr (by omega)
    have hrho_pos : 0 < rho := div_pos (pow_pos hFt_pos 2) (pow_pos hFb_pos 2)
    have hrho_le : rho ≤ c + 1 := by
      have := (abs_lt.mp (lt_of_lt_of_le hrho1 (min_le_right _ _))).2
      linarith [min_le_left (1 : ℝ) (c / 2)]
    have hX_pos : 0 < X := by linarith
    have hlam_pos : 0 < lam := by linarith
    have hs_eq : X / (Nat.fib t : ℝ) ^ 2 = lam * rho⁻¹ := by
      simp only [lam, rho]; field_simp [hFb_pos.ne', hFt_pos.ne']
    have ha_eq : (layerC t (X / (Nat.fib t : ℝ) ^ 2) : ℝ) / X =
        (1 / lam) * (rho * ((layerC t (lam * rho⁻¹) : ℝ) / (Nat.fib t : ℝ) ^ 2)) := by
      rw [hs_eq]; simp only [lam, rho]; field_simp [hFb_pos.ne', hFt_pos.ne', hX_pos.ne']
    rw [ha_eq, show φ ^ (-(4 * j)) = c⁻¹ by simp only [c, zpow_neg], ← mul_sub, abs_mul,
      abs_of_pos (by positivity : 0 < 1 / lam)]
    set e1 := rho * ((layerC t (lam * rho⁻¹) : ℝ) / (Nat.fib t : ℝ) ^ 2 -
      layerVolume ℓ m (lam * rho⁻¹))
    set e2 := rho * (layerVolume ℓ m (lam * rho⁻¹) - layerVolume ℓ m (lam * c⁻¹))
    set e3 := (rho - c) * layerVolume ℓ m (lam * c⁻¹)
    have hterm1 : |e1| < δ / 3 := by
      rw [abs_mul, abs_of_pos hrho_pos]
      calc _ < (c + 1) * (δ / (3 * (c + 1))) := lt_of_lt_of_le
            (mul_lt_mul_of_pos_left (hunifX hPt (lam * rho⁻¹) (by positivity)) hrho_pos)
            (mul_le_mul_of_nonneg_right hrho_le (by positivity))
        _ = δ / 3 := by field_simp [show c + 1 ≠ 0 by linarith]
    have hterm2 : |e2| < δ / 3 := by
      rw [abs_mul, abs_of_pos hrho_pos]
      have hlip := (layerVolume_lipschitz ℓ m).dist_le_mul (lam * rho⁻¹) (lam * c⁻¹)
      simp only [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
        abs_of_pos hlam_pos] at hlip
      have hlip' := hlip.trans (mul_le_mul_of_nonneg_right hhi (abs_nonneg _))
      calc _ ≤ (c + 1) * (40 * |rho⁻¹ - c⁻¹|) := by gcongr
        _ < (c + 1) * (40 * (δ / (3 * (c + 1) * 40))) := by gcongr
        _ = δ / 3 := by field_simp [show c + 1 ≠ 0 by linarith]
    have hterm3 : |e3| < δ / 3 := by
      rw [abs_mul, abs_of_nonneg (layerVolume_nonneg ℓ m _)]
      have hr6 : |rho - c| < δ / 6 := lt_of_lt_of_le hrho1 (min_le_left _ _)
      nlinarith [layerVolume_le_two ℓ m (lam * c⁻¹), abs_nonneg (rho - c)]
    have hsum3 : |rho * ((layerC t (lam * rho⁻¹) : ℝ) / (Nat.fib t : ℝ) ^ 2) -
        c * layerVolume ℓ m (lam * c⁻¹)| < δ := by
      rw [show rho * ((layerC t (lam * rho⁻¹) : ℝ) / (Nat.fib t : ℝ) ^ 2) -
        c * layerVolume ℓ m (lam * c⁻¹) = e1 + e2 + e3 by simp only [e1, e2, e3]; ring]
      linarith [abs_add_le (e1 + e2) e3, abs_add_le e1 e2]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _)
      (div_le_one_of_le₀ hlo hlam_pos.le)) hsum3
  have hevent : ∀ᶠ X in atTop,
      |(countUpTo A X : ℝ) / X - phaseProfile ℓ m (X / (Nat.fib (b X) : ℝ) ^ 2)| < ε := by
    have hb_ge := hb_top.eventually (eventually_ge_atTop (2 * H + 4))
    filter_upwards [eventually_ge_atTop (1 : ℝ), hb_ge,
      hb_P, hb_lo, hb_hi, (Finset.eventually_all _).mpr hcentral_term] with
      X hX1 hb_big hbP hlo hhi hcent
    set lam : ℝ := X / (Nat.fib (b X) : ℝ) ^ 2; have hX_pos : 0 < X := by linarith
    set T : ℕ := max (b X + 2 * H + 2) (⌊X⌋₊ + 6)
    have hT : ∀ t > T, X < (Nat.fib (t + 1) : ℝ) := fun t ht ↦ lt_of_lt_of_le
      (Nat.lt_floor_add_one X) (by
        exact_mod_cast le_trans (show ⌊X⌋₊ + 1 ≤ t + 1 by omega) (Nat.le_fib_self (by omega)))
    set S_all : Finset ℕ := (Finset.Icc 2 T).filter P
    set S_neg : Finset ℕ := S_all.filter (fun t ↦ t < b X - 2 * H)
    set S_mid : Finset ℕ := S_all.filter (fun t ↦ b X - 2 * H ≤ t ∧ t ≤ b X + 2 * H)
    set S_pos : Finset ℕ := S_all.filter (fun t ↦ b X + 2 * H < t)
    set aTerm : ℕ → ℝ := fun t ↦ (layerC t (X / (Nat.fib t : ℝ) ^ 2) : ℝ) / X
    set vTerm : ℤ → ℝ := fun j ↦ (1 / lam) * (φ ^ (4 * j) * layerVolume ℓ m (lam * φ ^ (-(4 * j))))
    have hcount_div : (countUpTo A X : ℝ) / X = ∑ t ∈ S_all, aTerm t := by
      rw [countUpTo_eq_sum_layers A P hA hX_pos.le hT, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      simp only [S_all, Finset.mem_filter, Finset.mem_Icc] at ht
      rw [← hlayerC t ht.1.1 X hX_pos.le]
    have hsplit_all : ∑ t ∈ S_all, aTerm t =
        ∑ t ∈ S_mid, aTerm t + ∑ t ∈ S_neg, aTerm t + ∑ t ∈ S_pos, aTerm t := by
      set S_ge := S_all.filter fun t ↦ ¬t < b X - 2 * H
      have h1 := (Finset.sum_filter_add_sum_filter_not S_all (fun t ↦ t < b X - 2 * H) aTerm).symm
      have h2 := (Finset.sum_filter_add_sum_filter_not S_ge (fun t ↦ t ≤ b X + 2 * H) aTerm).symm
      have hmid : S_ge.filter (fun t ↦ t ≤ b X + 2 * H) = S_mid := by
        ext t; simp only [S_ge, S_mid, Finset.mem_filter]; constructor
        · rintro ⟨⟨ht, h1⟩, h2⟩; exact ⟨ht, by omega, h2⟩
        · rintro ⟨ht, h1, h2⟩; exact ⟨⟨ht, by omega⟩, h2⟩
      have hpos : S_ge.filter (fun t ↦ ¬t ≤ b X + 2 * H) = S_pos := by
        ext t; simp only [S_ge, S_pos, Finset.mem_filter]; constructor
        · rintro ⟨⟨ht, _⟩, h2⟩; exact ⟨ht, by omega⟩
        · rintro ⟨ht, h2⟩; exact ⟨⟨ht, by omega⟩, by omega⟩
      rw [hmid, hpos] at h2; linarith
    have hmid_eq : ∑ t ∈ S_mid, aTerm t =
        ∑ j ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), aTerm ((b X : ℤ) + 2 * j).toNat := by
      refine (Finset.sum_bij (fun j _ ↦ ((b X : ℤ) + 2 * j).toNat) ?_
        (fun j₁ hj₁ j₂ hj₂ heq ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega) ?_ (fun _ _ ↦ rfl)).symm
      · intro j hj; rw [Finset.mem_Icc] at hj
        simp only [S_mid, S_all, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, by omega, by omega⟩
        rcases le_or_gt 0 j with hj0 | hj0
        · rw [show ((b X : ℤ) + 2 * j).toNat = b X + 2 * j.toNat by omega]; exact hP_add _ _ hbP
        · rw [show ((b X : ℤ) + 2 * j).toNat = b X - 2 * (-j).toNat by omega]
          exact hP_sub _ _ (by omega) hbP
      · intro t ht; simp only [S_mid, S_all, Finset.mem_filter, Finset.mem_Icc] at ht
        obtain ⟨q, hq⟩ := hP_even_diff t (b X) ht.1.2 hbP
        exact ⟨(t : ℤ) - q, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    have hneg_nn : 0 ≤ ∑ t ∈ S_neg, aTerm t :=
      Finset.sum_nonneg fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) hX_pos.le
    have hneg_le : ∑ t ∈ S_neg, aTerm t ≤ 9 * r ^ (H + 1) / (1 - r) := by
      refine sum_le_geom_of_inj (g := fun t ↦ (b X - t) / 2) (lo := H + 1) (hi := b X)
        (by norm_num) hr_pos.le hr_lt (fun t₁ ht₁ t₂ ht₂ heq ↦ by
          simp only [S_neg, S_all, Finset.mem_filter, Finset.mem_Icc] at ht₁ ht₂
          obtain ⟨q₁, hq₁⟩ := hP_even_diff t₁ (b X) ht₁.1.2 hbP
          obtain ⟨q₂, hq₂⟩ := hP_even_diff t₂ (b X) ht₂.1.2 hbP; omega)
        (fun t ht ↦ by
          simp only [S_neg, S_all, Finset.mem_filter, Finset.mem_Icc] at ht
          obtain ⟨q, hq⟩ := hP_even_diff t (b X) ht.1.2 hbP
          rw [Finset.mem_Icc]; omega) fun t ht ↦ ?_
      simp only [S_neg, S_all, Finset.mem_filter, Finset.mem_Icc] at ht
      obtain ⟨q, hq⟩ := hP_even_diff t (b X) ht.1.2 hbP
      have hcard : layerC t (X / (Nat.fib t : ℝ) ^ 2) ≤ Nat.fib t ^ 2 := by
        rw [hlayerC t ht.1.1.1 X hX_pos.le]
        exact (Set.ncard_le_ncard (Set.inter_subset_left.trans Set.inter_subset_left)
          (finite_canonicalSet t)).trans (ncard_canonicalSet_le_sq t)
      have hFb_pos : (0 : ℝ) < (Nat.fib (b X) : ℝ) ^ 2 := by
        have := Nat.fib_pos.mpr (show 0 < b X by omega); positivity
      have hFb_le_X : (Nat.fib (b X) : ℝ) ^ 2 ≤ X := by rwa [one_le_div hFb_pos] at hlo
      have hrat_sq : (Nat.fib t : ℝ) ^ 2 / (Nat.fib (b X) : ℝ) ^ 2 ≤ 9 * r ^ ((b X - t) / 2) := by
        rw [← div_pow]
        have hfb := fib_div_fib_le (t := t) (s := b X) (by omega)
        have hsq := pow_le_pow_left₀ (by positivity) hfb 2
        have hexp : (3 * φ ^ ((t : ℤ) - (b X : ℤ))) ^ 2 = 9 * r ^ ((b X - t) / 2) := by
          rw [mul_pow, show (3 : ℝ) ^ 2 = 9 by norm_num, ← zpow_natCast (φ ^ _), ← zpow_mul,
            show ((t : ℤ) - (b X : ℤ)) * ((2 : ℕ) : ℤ) =
              (-4 : ℤ) * (((b X - t) / 2 : ℕ) : ℤ) by omega, zpow_mul, zpow_natCast]
        linarith
      exact (div_le_div_of_nonneg_right (by exact_mod_cast hcard) hX_pos.le).trans
        ((div_le_div_of_nonneg_left (by positivity) hFb_pos hFb_le_X).trans hrat_sq)
    have hpos_nn : 0 ≤ ∑ t ∈ S_pos, aTerm t :=
      Finset.sum_nonneg fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) hX_pos.le
    have hpos_le : ∑ t ∈ S_pos, aTerm t ≤ (40 * 9 * φ ^ 2) * r ^ (H + 1) / (1 - r) := by
      refine sum_le_geom_of_inj (g := fun t ↦ (t - b X) / 2) (lo := H + 1) (hi := T)
        (by positivity) hr_pos.le hr_lt (fun t₁ ht₁ t₂ ht₂ heq ↦ by
          simp only [S_pos, S_all, Finset.mem_filter, Finset.mem_Icc] at ht₁ ht₂
          obtain ⟨q₁, hq₁⟩ := hP_even_diff t₁ (b X) ht₁.1.2 hbP
          obtain ⟨q₂, hq₂⟩ := hP_even_diff t₂ (b X) ht₂.1.2 hbP; omega)
        (fun t ht ↦ by
          simp only [S_pos, S_all, Finset.mem_filter, Finset.mem_Icc] at ht
          obtain ⟨q, hq⟩ := hP_even_diff t (b X) ht.1.2 hbP
          rw [Finset.mem_Icc]; omega) fun t ht ↦ ?_
      simp only [S_pos, S_all, Finset.mem_filter, Finset.mem_Icc] at ht
      obtain ⟨q, hq⟩ := hP_even_diff t (b X) ht.1.2 hbP
      set M : ℕ := ⌊X / (Nat.fib (t - 1) : ℝ)⌋₊
      have hcard : layerC t (X / (Nat.fib t : ℝ) ^ 2) ≤ M ^ 2 := by
        rw [hlayerC t ht.1.1.1 X hX_pos.le]
        have hfin_int : (canonicalSet t ∩ {n : ℕ | (n : ℝ) ≤ X}).Finite :=
          (Set.finite_Icc 0 ⌊X⌋₊).subset fun n hn ↦
            ⟨Nat.zero_le n, (Nat.le_floor_iff hX_pos.le).mpr hn.2⟩
        exact (Set.ncard_le_ncard Set.inter_subset_left hfin_int).trans
          (ncard_canonicalSet_inter_le_sq ht.1.1.1 X)
      have hFt1_pos : (0 : ℝ) < Nat.fib (t - 1) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
      have hFb_pos : (0 : ℝ) < Nat.fib (b X) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
      have hMsq : (M : ℝ) ^ 2 / X ≤ lam * ((Nat.fib (b X) : ℝ) / (Nat.fib (t - 1) : ℝ)) ^ 2 := by
        have h1 := div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg M) (Nat.floor_le (by positivity)) 2) hX_pos.le
        have h2 : (X / (Nat.fib (t - 1) : ℝ)) ^ 2 / X =
            lam * ((Nat.fib (b X) : ℝ) / (Nat.fib (t - 1) : ℝ)) ^ 2 := by
          simp only [lam]; field_simp [hX_pos.ne', hFt1_pos.ne', hFb_pos.ne']
        linarith
      have hrat_sq : ((Nat.fib (b X) : ℝ) / (Nat.fib (t - 1) : ℝ)) ^ 2 ≤
          9 * φ ^ 2 * r ^ ((t - b X) / 2) := by
        have hfb := fib_div_fib_le (t := b X) (s := t - 1) (by omega)
        have hsq := pow_le_pow_left₀ (by positivity) hfb 2
        have hexp : (3 * φ ^ ((b X : ℤ) - ((t - 1 : ℕ) : ℤ))) ^ 2 =
            9 * φ ^ 2 * r ^ ((t - b X) / 2) := by
          rw [mul_pow, show (3 : ℝ) ^ 2 = 9 by norm_num, ← zpow_natCast (φ ^ _), ← zpow_mul,
            show ((b X : ℤ) - ((t - 1 : ℕ) : ℤ)) * ((2 : ℕ) : ℤ) =
              ((2 : ℕ) : ℤ) + (-4 : ℤ) * (((t - b X) / 2 : ℕ) : ℤ) by omega,
            zpow_add₀ Real.goldenRatio_ne_zero, zpow_natCast, zpow_mul, zpow_natCast]; ring
        linarith
      have ha_le : aTerm t ≤ (M : ℝ) ^ 2 / X :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard) hX_pos.le
      have h40 := mul_le_mul hhi hrat_sq (by positivity) (by norm_num : (0 : ℝ) ≤ 40)
      linarith
    have hprof_tail := phaseProfile_sub_central_sum_le ℓ m H hlo hhi
    set midDiff := ∑ j ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), (aTerm ((b X : ℤ) + 2 * j).toNat - vTerm j)
    set tailDiff := (∑ t ∈ S_neg, aTerm t) + (∑ t ∈ S_pos, aTerm t) -
      (phaseProfile ℓ m lam - ∑ j ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), vTerm j)
    have hcent_sum : |midDiff| < ε / 2 := by
      have hcard_Icc : (Finset.Icc (-(H : ℤ)) (H : ℤ)).card = 2 * H + 1 := by
        rw [Int.card_Icc]; omega
      calc _ ≤ ∑ j ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), |aTerm ((b X : ℤ) + 2 * j).toNat - vTerm j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _j ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), (ε / (2 * ((2 * H + 1 : ℕ) : ℝ))) :=
            Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ hcent
        _ = ε / 2 := by
            rw [Finset.sum_const, hcard_Icc, nsmul_eq_mul]
            have hne0 : ((2 * H + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hne0]
    have hcombine : (countUpTo A X : ℝ) / X - phaseProfile ℓ m lam = midDiff + tailDiff := by
      simp only [midDiff, tailDiff]
      rw [hcount_div, hsplit_all, hmid_eq, Finset.sum_sub_distrib]; ring
    have htail_sum : |tailDiff| ≤ Ctail * r ^ (H + 1) := by
      rw [abs_le]
      have hC_eq : Ctail * r ^ (H + 1) =
          9 * r ^ (H + 1) / (1 - r) + (40 * 9 * φ ^ 2) * r ^ (H + 1) / (1 - r) +
          (2 + φ ^ 2 * 40 / 2) * r ^ (H + 1) / (1 - r) := by simp only [Ctail]; ring
      constructor <;> linarith [hprof_tail.1, hprof_tail.2]
    rw [hcombine]; linarith [abs_add_le midDiff tailDiff]
  obtain ⟨M, hM⟩ := eventually_atTop.mp hevent
  exact ⟨M, fun X hX ↦ by rw [Real.dist_eq, sub_zero]; exact hM X hX⟩

/-- Normalized down-occurrence density asymptotic formula:
`|D_ℓ(m) ∩ [1, X]| / X - P_{ℓ,m}(λ_X) → 0` as `X → ∞`. -/
theorem tendsto_downOccurrences_density_sub_phaseProfile {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    Tendsto (fun X : ℝ ↦ (countUpTo (downOccurrences ℓ m) X : ℝ) / X -
      phaseProfile ℓ m (scaleParam X)) atTop (𝓝 0) := by
  have h := tendsto_parity_layer_density_sub_phaseProfile (ℓ := ℓ) (m := m)
    (downOccurrences ℓ m) (evenLayerCount ℓ m) Even evenScaleIndex
    (fun _ hn ↦ mem_downOccurrences_spec hℓ hm hn)
    (fun t ht X _ ↦ by
      rw [evenLayerCount_def]
      have hF : (Nat.fib t : ℝ) ^ 2 ≠ 0 := by
        have := Nat.fib_pos.mpr (show 0 < t by omega); positivity
      rw [div_mul_cancel₀ X hF])
    (fun _ k ht ↦ ht.add (even_two_mul k)) (fun _ k _ ⟨q, hq⟩ ↦ ⟨q - k, by omega⟩)
    (fun _ _ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ ↦ ⟨q₁ + q₂, by omega⟩)
    (fun ε hε ↦ by
      obtain ⟨K, hK⟩ := eventually_atTop.mp (tendstoUniformly_evenLayerCount hℓ hm ε hε)
      exact eventually_atTop.mpr ⟨2 * K, fun t ht ⟨k, hk⟩ s hs ↦ by
        subst hk; simpa only [two_mul] using hK k (by omega) s hs⟩)
    tendsto_evenScaleIndex_atTop
    (eventually_atTop.mpr ⟨1, fun _ hX ↦ even_evenScaleIndex hX⟩)
    (eventually_atTop.mpr ⟨1, fun _ hX ↦ one_le_scaleParam hX⟩)
    (eventually_atTop.mpr ⟨1, fun X hX ↦ by
      rw [← scaleParam_def]; linarith [scaleParam_lt_nine hX]⟩)
  exact h.congr fun X ↦ by rw [scaleParam_def]

end LayerSummation

/-! ### 3. Odd-layer shift and `U_ℓ(m)` asymptotic formula -/
section OddShift
private lemma tendsto_upRightSet_density_sub_phaseProfile {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    Tendsto (fun X : ℝ ↦ (countUpTo (upRightSet ℓ m) X : ℝ) / X -
      phaseProfile ℓ m (X / (Nat.fib (evenScaleIndex X - 1) : ℝ) ^ 2)) atTop (𝓝 0) :=
  tendsto_parity_layer_density_sub_phaseProfile (ℓ := ℓ) (m := m)
    (upRightSet ℓ m) (oddLayerRightCount ℓ m) Odd (fun X ↦ evenScaleIndex X - 1)
    (fun _ hn ↦ mem_upRightSet_spec hℓ hm hn)
    (fun t ht X _ ↦ by
      rw [oddLayerRightCount_def, upRightSet_def]
      have hF : (Nat.fib t : ℝ) ^ 2 ≠ 0 := by
        have := Nat.fib_pos.mpr (show 0 < t by omega); positivity
      rw [div_mul_cancel₀ X hF])
    (fun _ k ⟨q, hq⟩ ↦ ⟨q + k, by omega⟩) (fun _ k _ ⟨q, hq⟩ ↦ ⟨q - k, by omega⟩)
    (fun _ _ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ ↦ ⟨q₁ + q₂ + 1, by omega⟩)
    (fun ε hε ↦ by
      obtain ⟨K, hK⟩ := eventually_atTop.mp (tendstoUniformly_oddLayerRightCount hℓ hm ε hε)
      exact eventually_atTop.mpr ⟨2 * K + 1, fun t ht ⟨k, hk⟩ s hs ↦ by
        subst hk; exact hK k (by omega) s hs⟩)
    ((tendsto_sub_atTop_nat 1).comp tendsto_evenScaleIndex_atTop)
    (eventually_atTop.mpr ⟨1, fun X hX ↦ by
      have he := two_le_evenScaleIndex hX; obtain ⟨k, hk⟩ := even_evenScaleIndex hX
      exact ⟨k - 1, by omega⟩⟩)
    (eventually_atTop.mpr ⟨1, fun _ hX ↦ (odd_scale_mem_Icc hX).1⟩)
    (eventually_atTop.mpr ⟨1, fun _ hX ↦ (odd_scale_mem_Icc hX).2⟩)

/-- Replacing right endpoints `u + m` by left endpoints `u ∈ U_ℓ(m)` changes the count in
`[1, X]` by at most `m`. -/
theorem abs_countUpTo_upOccurrences_sub_upRightSet_le (ℓ m : ℕ) {X : ℝ} (hX : 0 ≤ X) :
    |(countUpTo (upOccurrences ℓ m) X : ℝ) - (countUpTo (upRightSet ℓ m) X : ℝ)| ≤ m := by
  rw [countUpTo_eq_Icc_floor _ hX, countUpTo_eq_Icc_floor _ hX]
  set N : ℕ := ⌊X⌋₊; set SL : Set ℕ := upOccurrences ℓ m ∩ Set.Icc 1 N
  set SR : Set ℕ := upRightSet ℓ m ∩ Set.Icc 1 N
  set SL' : Set ℕ := upRightSet ℓ m ∩ Set.Icc (1 + m) (N + m)
  have hImg : (· + m) '' SL = SL' := by
    ext n; simp only [Set.mem_image, SL, SL', upRightSet_def, Set.mem_inter_iff, Set.mem_Icc,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨k, ⟨hkU, hk1, hkN⟩, hk⟩ ↦ by
        subst hk; exact ⟨⟨by omega, by simpa using hkU⟩, by omega, by omega⟩,
      fun ⟨⟨hm_n, hnmU⟩, h1m, hNm⟩ ↦ ⟨n - m, ⟨hnmU, by omega, by omega⟩, by omega⟩⟩
  have hcard_eq : SL.ncard = SL'.ncard := by
    rw [← hImg, Set.ncard_image_of_injective SL (add_left_injective m)]
  have hfin_L' : SL'.Finite := (Set.finite_Icc (1 + m) (N + m)).subset Set.inter_subset_right
  have hfin_R : SR.Finite := (Set.finite_Icc 1 N).subset Set.inter_subset_right
  have hbound : ∀ (U V W : Set ℕ), U.Finite → V.Finite → W.Finite →
      U \ V ⊆ W → W.ncard = m → U.ncard ≤ V.ncard + m := fun U V W hU hV hW hsub hWm ↦ by
    have h1 : U.ncard ≤ (U ∩ V).ncard + (U \ V).ncard := by
      rw [← Set.ncard_union_eq disjoint_inf_sdiff (hU.subset Set.inter_subset_left)
        (hU.subset Set.sdiff_subset), Set.inter_union_sdiff]
    have h2 : (U ∩ V).ncard ≤ V.ncard := Set.ncard_le_ncard Set.inter_subset_right hV
    have h3 := (Set.ncard_le_ncard hsub hW).trans_eq hWm; omega
  have hle1 : SL'.ncard ≤ SR.ncard + m := hbound SL' SR (Set.Ioc N (N + m))
    hfin_L' hfin_R (Set.finite_Ioc N (N + m)) (fun n ⟨⟨hnR, h1, h2⟩, hnnot⟩ ↦ by
      simp only [SR, Set.mem_inter_iff, Set.mem_Icc, not_and] at hnnot
      have := hnnot hnR; exact ⟨by omega, h2⟩)
    (by rw [← Finset.coe_Ioc, Set.ncard_coe_finset, Nat.card_Ioc]; omega)
  have hle2 : SR.ncard ≤ SL'.ncard + m := hbound SR SL' (Set.Icc 1 m)
    hfin_R hfin_L' (Set.finite_Icc 1 m) (fun n ⟨⟨hnR, h1, h2⟩, hnnot⟩ ↦ by
      simp only [SL', Set.mem_inter_iff, Set.mem_Icc, not_and] at hnnot
      have := hnnot hnR; exact ⟨h1, by omega⟩)
    (by rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega)
  rw [hcard_eq, abs_le]
  exact ⟨by linarith [show (SR.ncard : ℝ) ≤ (SL'.ncard : ℝ) + m by exact_mod_cast hle2],
    by linarith [show (SL'.ncard : ℝ) ≤ (SR.ncard : ℝ) + m by exact_mod_cast hle1]⟩

/-- Normalized up-occurrence density asymptotic formula:
`|U_ℓ(m) ∩ [1, X]| / X - P_{ℓ,m}(φ^2 λ_X) → 0` as `X → ∞`. -/
theorem tendsto_upOccurrences_density_sub_phaseProfile {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    Tendsto (fun X : ℝ ↦ (countUpTo (upOccurrences ℓ m) X : ℝ) / X -
      phaseProfile ℓ m (φ ^ 2 * scaleParam X)) atTop (𝓝 0) := by
  have hright := tendsto_upRightSet_density_sub_phaseProfile hℓ hm
  have hshift_count : Tendsto (fun X : ℝ ↦
      (countUpTo (upOccurrences ℓ m) X : ℝ) / X - (countUpTo (upRightSet ℓ m) X : ℝ) / X)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun X : ℝ ↦ (m : ℝ) / X) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
      rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos (by linarith : 0 < X)]
      exact div_le_div_of_nonneg_right
        (abs_countUpTo_upOccurrences_sub_upRightSet_le ℓ m (by linarith)) (by linarith)
    · simpa [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul (m : ℝ)
  have harg_diff : Tendsto (fun X : ℝ ↦
      X / (Nat.fib (evenScaleIndex X - 1) : ℝ) ^ 2 - φ ^ 2 * scaleParam X) atTop (𝓝 0) := by
    have hrat : Tendsto (fun n : ℕ ↦
        ((Nat.fib n : ℝ) / (Nat.fib (n - 1) : ℝ)) ^ 2 - φ ^ 2) atTop (𝓝 0) := by
      have h1 := ((tendsto_fib_succ_div_fib.comp (tendsto_sub_atTop_nat 1)).pow 2).sub_const (φ ^ 2)
      rw [sub_self] at h1
      exact h1.congr' (eventually_ge_atTop 2 |>.mono fun n hn ↦ by
        simp only [Function.comp_apply, show n - 1 + 1 = n by omega])
    refine squeeze_zero_norm' (a := fun X : ℝ ↦ 9 * |((Nat.fib (evenScaleIndex X) : ℝ) /
      (Nat.fib (evenScaleIndex X - 1) : ℝ)) ^ 2 - φ ^ 2|) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX1
      set e := evenScaleIndex X; have he : 2 ≤ e := two_le_evenScaleIndex hX1
      have hF1 : (0 : ℝ) < Nat.fib (e - 1) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
      have hF0 : (0 : ℝ) < Nat.fib e := by exact_mod_cast Nat.fib_pos.mpr (by omega)
      have heq : X / (Nat.fib (e - 1) : ℝ) ^ 2 - φ ^ 2 * scaleParam X =
          scaleParam X * (((Nat.fib e : ℝ) / (Nat.fib (e - 1) : ℝ)) ^ 2 - φ ^ 2) := by
        rw [scaleParam_def, show evenScaleIndex X = e from rfl]; field_simp [hF1.ne', hF0.ne']
      rw [Real.norm_eq_abs, heq, abs_mul, abs_of_pos (by linarith [one_le_scaleParam hX1])]
      exact mul_le_mul_of_nonneg_right (scaleParam_lt_nine hX1).le (abs_nonneg _)
    · simpa [abs_zero, mul_zero] using ((hrat.comp tendsto_evenScaleIndex_atTop).abs).const_mul 9
  have hprof_diff : Tendsto (fun X : ℝ ↦
      phaseProfile ℓ m (X / (Nat.fib (evenScaleIndex X - 1) : ℝ) ^ 2) -
        phaseProfile ℓ m (φ ^ 2 * scaleParam X)) atTop (𝓝 0) := by
    have huc := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous
      ((phaseProfile_continuousOn ℓ m).mono fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx.1 :
        ContinuousOn (phaseProfile ℓ m) (Set.Icc (1 : ℝ) 40)))
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ, hucδ⟩ := huc ε hε
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp harg_diff) δ hδ
    refine ⟨max M 1, fun X hX ↦ ?_⟩
    have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
    have hmem2 : φ ^ 2 * scaleParam X ∈ Set.Icc (1 : ℝ) 40 := by
      have hphi2_ge : 1 ≤ φ ^ 2 := one_le_pow₀ Real.one_lt_goldenRatio.le
      have hphi2_le : φ ^ 2 ≤ 4 := by nlinarith [phi_lt_two, Real.goldenRatio_pos]
      exact ⟨by nlinarith [one_le_scaleParam hX1],
        by nlinarith [scaleParam_lt_nine hX1, one_le_scaleParam hX1]⟩
    have hd := hM X (le_trans (le_max_left _ _) hX); rw [Real.dist_eq, sub_zero] at hd
    have hres := hucδ _ (odd_scale_mem_Icc hX1) _ hmem2 (by rwa [Real.dist_eq])
    rwa [Real.dist_eq, sub_zero, ← Real.dist_eq]
  have hsum := (hshift_count.add hright).add hprof_diff
  simp only [add_zero] at hsum; exact hsum.congr fun X ↦ by ring

end OddShift

/-! ### 4. Subsequential limits and Theorem `thm:phase-density` -/
section SubsequentialLimits

/-- Set of subsequential limits of `f : ℝ → ℝ` along sequences `X_k → ∞`. -/
def subseqLimits (f : ℝ → ℝ) : Set ℝ :=
  {L : ℝ | ∃ X : ℕ → ℝ, Tendsto X atTop atTop ∧ Tendsto (fun k ↦ f (X k)) atTop (𝓝 L)}
theorem subseqLimits_def (f : ℝ → ℝ) :
    subseqLimits f =
      {L : ℝ | ∃ X : ℕ → ℝ, Tendsto X atTop atTop ∧ Tendsto (fun k ↦ f (X k)) atTop (𝓝 L)} := by rfl

/-- Set of subsequential limits of `f : ℕ → ℝ` along integer sequences `N_k → ∞`. -/
def natSubseqLimits (f : ℕ → ℝ) : Set ℝ :=
  {L : ℝ | ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧ Tendsto (fun k ↦ f (N k)) atTop (𝓝 L)}
theorem natSubseqLimits_def (f : ℕ → ℝ) :
    natSubseqLimits f =
      {L : ℝ | ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧ Tendsto (fun k ↦ f (N k)) atTop (𝓝 L)} := by rfl

/-- By multiplicative `φ^4`-periodicity, `P_{ℓ,m}([φ^2, φ^6]) = P_{ℓ,m}([1, φ^4])`. -/
theorem phaseProfile_image_Icc_phi_sq_phi_six (ℓ m : ℕ) :
    phaseProfile ℓ m '' Set.Icc (φ ^ 2) (φ ^ 6) = phaseProfile ℓ m '' Set.Icc 1 (φ ^ 4) := by
  have h1_phi2 : (1 : ℝ) ≤ φ ^ 2 := one_le_pow₀ Real.one_lt_goldenRatio.le
  have hphi4_pos : (0 : ℝ) < φ ^ 4 := by positivity
  ext y; simp only [Set.mem_image, Set.mem_Icc]; constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    rcases le_or_gt x (φ ^ 4) with hle | hgt
    · exact ⟨x, ⟨h1_phi2.trans hx1, hle⟩, rfl⟩
    · refine ⟨x / φ ^ 4, ⟨(one_le_div hphi4_pos).mpr hgt.le, ?_⟩, ?_⟩
      · rw [div_le_iff₀ hphi4_pos]
        have h68 : φ ^ 6 ≤ φ ^ 4 * φ ^ 4 := by
          rw [← pow_add]; exact pow_le_pow_right₀ Real.one_lt_goldenRatio.le (by norm_num)
        exact hx2.trans h68
      · rw [← phaseProfile_mul_phi_pow_four ℓ m (div_pos (lt_trans hphi4_pos hgt) hphi4_pos),
          mul_div_cancel₀ _ hphi4_pos.ne']
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    rcases le_or_gt (φ ^ 2) x with hle | hlt
    · exact ⟨x, ⟨hle, hx2.trans (pow_le_pow_right₀ Real.one_lt_goldenRatio.le (by norm_num))⟩, rfl⟩
    · refine ⟨φ ^ 4 * x, ⟨?_, ?_⟩, phaseProfile_mul_phi_pow_four ℓ m (by linarith)⟩
      · have := pow_le_pow_right₀ Real.one_lt_goldenRatio.le (show 2 ≤ 4 by norm_num); nlinarith
      · simpa only [← pow_add] using mul_le_mul_of_nonneg_left hlt.le hphi4_pos.le
private lemma subseqLimits_subset_of_asymptotic {ℓ m : ℕ} {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hasym : Tendsto (fun X : ℝ ↦ f X - phaseProfile ℓ m (c * scaleParam X)) atTop (𝓝 0)) :
    subseqLimits f ⊆ phaseProfile ℓ m '' Set.Icc c (c * φ ^ 4) := by
  intro L hL; rw [subseqLimits_def] at hL; rcases hL with ⟨X, hX_top, hX_lim⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hX_top.eventually (eventually_ge_atTop (1 : ℝ)))
  let lamSeq : ℕ → ℝ := fun k ↦ scaleParam (X (k + K))
  have hmem : ∀ k, lamSeq k ∈ Set.Icc (1 : ℝ) 9 := fun k ↦
    ⟨one_le_scaleParam (hK (k + K) (Nat.le_add_left K k)),
     (scaleParam_lt_nine (hK (k + K) (Nat.le_add_left K k))).le⟩
  obtain ⟨lam, hlam_mem, σ, hσ_mono, hσ_lim⟩ := isCompact_Icc.tendsto_subseq hmem
  have hXσ_top : Tendsto (fun k ↦ X (σ k + K)) atTop atTop :=
    hX_top.comp ((tendsto_add_atTop_nat K).comp hσ_mono.tendsto_atTop)
  have hlam_le : lam ≤ φ ^ 4 := le_of_forall_pos_le_add fun ε hε ↦ le_of_tendsto hσ_lim <|
    (hXσ_top.eventually (scaleParam_eventually_lt_phi_pow_four_add hε)).mono fun _ hk ↦ hk.le
  have hP_lim : Tendsto (fun k ↦ phaseProfile ℓ m (c * lamSeq (σ k))) atTop
      (𝓝 (phaseProfile ℓ m (c * lam))) :=
    ((phaseProfile_continuousOn ℓ m).continuousAt
      (isOpen_Ioi.mem_nhds (mul_pos hc (by linarith [hlam_mem.1])))).tendsto.comp
      (hσ_lim.const_mul c)
  have hf_lim1 : Tendsto (fun k ↦ f (X (σ k + K))) atTop (𝓝 L) :=
    hX_lim.comp ((tendsto_add_atTop_nat K).comp hσ_mono.tendsto_atTop)
  have hf_lim2 : Tendsto (fun k ↦ f (X (σ k + K))) atTop (𝓝 (phaseProfile ℓ m (c * lam))) := by
    have h := (hasym.comp hXσ_top).add hP_lim; rw [zero_add] at h
    exact h.congr fun k ↦ by simp only [Function.comp_apply, lamSeq]; ring
  exact ⟨c * lam, ⟨by nlinarith [hlam_mem.1], mul_le_mul_of_nonneg_left hlam_le hc.le⟩,
    (tendsto_nhds_unique hf_lim1 hf_lim2).symm⟩
private lemma exists_natSeq_scaleParam_tendsto {lam : ℝ} (h1 : 1 ≤ lam) (hlt : lam < φ ^ 4) :
    ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧
      Tendsto (fun r ↦ scaleParam (N r : ℝ)) atTop (𝓝 lam) := by
  let N : ℕ → ℕ := fun r ↦ ⌊lam * (Nat.fib (2 * r) : ℝ) ^ 2⌋₊
  have hfib_even_top : Tendsto (fun r : ℕ ↦ Nat.fib (2 * r)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun M ↦ ⟨max M 3, fun r hr ↦
      le_trans (by omega : M ≤ 2 * r) (Nat.le_fib_self (by omega))⟩
  have hN_ge : ∀ r : ℕ, (Nat.fib (2 * r)) ^ 2 ≤ N r := fun r ↦ Nat.le_floor <| by
    have : ((Nat.fib (2 * r) ^ 2 : ℕ) : ℝ) = (Nat.fib (2 * r) : ℝ) ^ 2 := by push_cast; rfl
    rw [this]; nlinarith [sq_nonneg (Nat.fib (2 * r) : ℝ)]
  have hN_top : Tendsto N atTop atTop := tendsto_atTop_atTop.mpr fun M ↦ by
    obtain ⟨R, hR⟩ := tendsto_atTop_atTop.mp hfib_even_top M
    exact ⟨R, fun r hr ↦ le_trans (le_trans (hR r hr) (Nat.le_self_pow (by decide) _)) (hN_ge r)⟩
  have hrat_lim : Tendsto (fun r : ℕ ↦
      (Nat.fib (2 * r + 2) : ℝ) ^ 2 / (Nat.fib (2 * r) : ℝ) ^ 2) atTop (𝓝 (φ ^ 4)) := by
    have h := (tendsto_fib_add_int_sq_div_fib_sq 2).comp
      (tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun r hr ↦ by omega⟩ : Tendsto (2 * ·) atTop atTop)
    rw [show (2 : ℤ) * 2 = (4 : ℕ) by rfl, zpow_natCast] at h
    exact h.congr fun r ↦ by
      simp only [Function.comp_apply, show (((2 * r : ℕ) : ℤ) + 2).toNat = 2 * r + 2 by omega]
  have hev_idx : ∀ᶠ r in atTop, evenScaleIndex (N r : ℝ) = 2 * r := by
    filter_upwards [eventually_ge_atTop 1, hrat_lim.eventually (Ioi_mem_nhds hlt)] with r hr hlt_r
    have hF_pos : (0 : ℝ) < (Nat.fib (2 * r) : ℝ) ^ 2 := by
      have := Nat.fib_pos.mpr (show 0 < 2 * r by omega); positivity
    have hN_lt_next : (N r : ℝ) < (Nat.fib (2 * r + 2) : ℝ) ^ 2 := by
      have := (lt_div_iff₀ hF_pos).mp hlt_r
      linarith [Nat.floor_le (by positivity : 0 ≤ lam * (Nat.fib (2 * r) : ℝ) ^ 2)]
    have hN1 : (1 : ℝ) ≤ (N r : ℝ) := by
      exact_mod_cast le_trans (Nat.one_le_pow 2 _ (Nat.fib_pos.mpr (by omega))) (hN_ge r)
    have hle : 2 * r ≤ evenScaleIndex (N r : ℝ) := le_csSup (evenScaleIndex_set_bddAbove _)
      ⟨by omega, even_two_mul r, by exact_mod_cast hN_ge r⟩
    have hge : evenScaleIndex (N r : ℝ) ≤ 2 * r := by
      by_contra hgt; push Not at hgt; obtain ⟨k, hk⟩ := even_evenScaleIndex hN1
      have hmono : (Nat.fib (2 * r + 2) : ℝ) ^ 2 ≤ (Nat.fib (evenScaleIndex (N r : ℝ)) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.fib_mono (by omega)) 2
      linarith [fib_sq_evenScaleIndex_le hN1]
    omega
  refine ⟨N, hN_top, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun r : ℕ ↦ lam - ((Nat.fib (2 * r) : ℝ) ^ 2)⁻¹) (h := fun _ ↦ lam)
    (by simpa [sub_zero] using (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop
      (by norm_num : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop.comp hfib_even_top))).const_sub lam)
    tendsto_const_nhds ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop 1, hev_idx] with r hr hidx
    have hF_pos : (0 : ℝ) < (Nat.fib (2 * r) : ℝ) ^ 2 := by
      have := Nat.fib_pos.mpr (show 0 < 2 * r by omega); positivity
    rw [scaleParam_def, hidx, le_div_iff₀ hF_pos, sub_mul, inv_mul_cancel₀ hF_pos.ne']
    linarith [Nat.lt_floor_add_one (lam * (Nat.fib (2 * r) : ℝ) ^ 2)]
  · filter_upwards [eventually_ge_atTop 1, hev_idx] with r hr hidx
    have hF_pos : (0 : ℝ) < (Nat.fib (2 * r) : ℝ) ^ 2 := by
      have := Nat.fib_pos.mpr (show 0 < 2 * r by omega); positivity
    rw [scaleParam_def, hidx, div_le_iff₀ hF_pos]; exact Nat.floor_le (by positivity)
private lemma image_subset_natSubseqLimits_of_asymptotic {ℓ m : ℕ} {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hasym : Tendsto (fun X : ℝ ↦ f X - phaseProfile ℓ m (c * scaleParam X)) atTop (𝓝 0)) :
    phaseProfile ℓ m '' Set.Icc c (c * φ ^ 4) ⊆ natSubseqLimits (fun N : ℕ ↦ f (N : ℝ)) := by
  rintro y ⟨x, ⟨hx1, hx2⟩, rfl⟩
  set lam : ℝ := x / c
  have hlam1 : 1 ≤ lam := (one_le_div hc).mpr hx1
  have hlam4 : lam ≤ φ ^ 4 := (div_le_iff₀ hc).mpr (by linarith)
  have hx_eq : c * lam = x := mul_div_cancel₀ x hc.ne'
  have hlam_att : ∃ lam' : ℝ, 1 ≤ lam' ∧ lam' < φ ^ 4 ∧
      phaseProfile ℓ m (c * lam') = phaseProfile ℓ m x := by
    rcases eq_or_lt_of_le hlam4 with heq | hlt
    · refine ⟨1, le_rfl, one_lt_pow₀ Real.one_lt_goldenRatio (by norm_num), ?_⟩
      rw [← hx_eq, heq, mul_one, mul_comm c (φ ^ 4), phaseProfile_mul_phi_pow_four ℓ m hc]
    · exact ⟨lam, hlam1, hlt, by rw [hx_eq]⟩
  rcases hlam_att with ⟨lam', h1', hlt', hPeq⟩
  obtain ⟨N, hN_top, hN_scale⟩ := exists_natSeq_scaleParam_tendsto h1' hlt'
  refine ⟨N, hN_top, ?_⟩
  have hP_lim : Tendsto (fun k ↦ phaseProfile ℓ m (c * scaleParam (N k : ℝ))) atTop
      (𝓝 (phaseProfile ℓ m (c * lam'))) :=
    ((phaseProfile_continuousOn ℓ m).continuousAt
      (isOpen_Ioi.mem_nhds (mul_pos hc (by linarith [h1'])))).tendsto.comp
      (hN_scale.const_mul c)
  have hadd := (hasym.comp (tendsto_natCast_atTop_atTop.comp hN_top)).add hP_lim
  rw [zero_add, hPeq] at hadd; exact hadd.congr fun k ↦ by simp only [Function.comp_apply]; ring
private lemma subseqLimits_eq_of_asymptotic {ℓ m : ℕ} {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hasym : Tendsto (fun X : ℝ ↦ f X - phaseProfile ℓ m (c * scaleParam X)) atTop (𝓝 0)) :
    subseqLimits f = phaseProfile ℓ m '' Set.Icc c (c * φ ^ 4) ∧
    natSubseqLimits (fun N : ℕ ↦ f (N : ℝ)) = phaseProfile ℓ m '' Set.Icc c (c * φ ^ 4) := by
  have hsub : natSubseqLimits (fun N : ℕ ↦ f (N : ℝ)) ⊆ subseqLimits f :=
    fun _ ⟨N, h1, h2⟩ ↦ ⟨fun k ↦ (N k : ℝ), tendsto_natCast_atTop_atTop.comp h1, h2⟩
  have h1 := subseqLimits_subset_of_asymptotic hc hasym
  have h2 := image_subset_natSubseqLimits_of_asymptotic hc hasym
  exact ⟨Set.Subset.antisymm h1 (h2.trans hsub), Set.Subset.antisymm (hsub.trans h1) h2⟩

/-- Common subsequential limit set for the normalized down-occurrence counting function over `ℝ`. -/
theorem subseqLimits_downOccurrences_density {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    subseqLimits (fun X : ℝ ↦ (countUpTo (downOccurrences ℓ m) X : ℝ) / X) =
      phaseProfile ℓ m '' Set.Icc 1 (φ ^ 4) := by
  simpa only [one_mul] using (subseqLimits_eq_of_asymptotic (c := 1) one_pos (by
    simpa only [one_mul] using tendsto_downOccurrences_density_sub_phaseProfile hℓ hm)).1

/-- Common subsequential limit set for the normalized down-occurrence counting function over `ℕ`. -/
theorem natSubseqLimits_downOccurrences_density {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    natSubseqLimits (fun N : ℕ ↦ (countUpTo (downOccurrences ℓ m) (N : ℝ) : ℝ) / N) =
      phaseProfile ℓ m '' Set.Icc 1 (φ ^ 4) := by
  simpa only [one_mul] using (subseqLimits_eq_of_asymptotic (c := 1) one_pos (by
    simpa only [one_mul] using tendsto_downOccurrences_density_sub_phaseProfile hℓ hm)).2

/-- Common subsequential limit set for the normalized up-occurrence counting function over `ℝ`. -/
theorem subseqLimits_upOccurrences_density {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    subseqLimits (fun X : ℝ ↦ (countUpTo (upOccurrences ℓ m) X : ℝ) / X) =
      phaseProfile ℓ m '' Set.Icc 1 (φ ^ 4) := by
  have h := (subseqLimits_eq_of_asymptotic (c := φ ^ 2) (by positivity)
    (tendsto_upOccurrences_density_sub_phaseProfile hℓ hm)).1
  rwa [show φ ^ 2 * φ ^ 4 = φ ^ 6 by rw [← pow_add], phaseProfile_image_Icc_phi_sq_phi_six] at h

/-- Common subsequential limit set for the normalized up-occurrence counting function over `ℕ`. -/
theorem natSubseqLimits_upOccurrences_density {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    natSubseqLimits (fun N : ℕ ↦ (countUpTo (upOccurrences ℓ m) (N : ℝ) : ℝ) / N) =
      phaseProfile ℓ m '' Set.Icc 1 (φ ^ 4) := by
  have h := (subseqLimits_eq_of_asymptotic (c := φ ^ 2) (by positivity)
    (tendsto_upOccurrences_density_sub_phaseProfile hℓ hm)).2
  rwa [show φ ^ 2 * φ ^ 4 = φ ^ 6 by rw [← pow_add], phaseProfile_image_Icc_phi_sq_phi_six] at h

/-- **Phase-Density Theorem**: for every fixed `ℓ, m ≥ 1`, `phaseProfile ℓ m` is continuous on
`(0, ∞)` and multiplicatively `φ^4`-periodic, satisfies
`|D_ℓ(m) ∩ [1, X]| / X = P_{ℓ,m}(λ_X) + o(1)` and
`|U_ℓ(m) ∩ [1, X]| / X = P_{ℓ,m}(φ^2 λ_X) + o(1)`, and both normalized counting functions have
`P_{ℓ,m}([1, φ^4])` as their common set of subsequential limits. -/
theorem thm_phase_density {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    ContinuousOn (phaseProfile ℓ m) (Set.Ioi 0) ∧
    (∀ lam : ℝ, 0 < lam → phaseProfile ℓ m (φ ^ 4 * lam) = phaseProfile ℓ m lam) ∧
    Tendsto (fun X : ℝ ↦ (countUpTo (downOccurrences ℓ m) X : ℝ) / X -
      phaseProfile ℓ m (scaleParam X)) atTop (𝓝 0) ∧
    Tendsto (fun X : ℝ ↦ (countUpTo (upOccurrences ℓ m) X : ℝ) / X -
      phaseProfile ℓ m (φ ^ 2 * scaleParam X)) atTop (𝓝 0) ∧
    subseqLimits (fun X : ℝ ↦ (countUpTo (downOccurrences ℓ m) X : ℝ) / X) =
      phaseProfile ℓ m '' Set.Icc 1 (φ ^ 4) ∧
    subseqLimits (fun X : ℝ ↦ (countUpTo (upOccurrences ℓ m) X : ℝ) / X) =
      phaseProfile ℓ m '' Set.Icc 1 (φ ^ 4) :=
  ⟨phaseProfile_continuousOn ℓ m,
   fun _ hlam ↦ phaseProfile_mul_phi_pow_four ℓ m hlam,
   tendsto_downOccurrences_density_sub_phaseProfile hℓ hm,
   tendsto_upOccurrences_density_sub_phaseProfile hℓ hm,
   subseqLimits_downOccurrences_density hℓ hm,
   subseqLimits_upOccurrences_density hℓ hm⟩

end SubsequentialLimits
end Papers.arxiv_2608_19886
