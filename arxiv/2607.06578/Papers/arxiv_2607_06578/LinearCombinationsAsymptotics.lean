module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Durán, Mario Pérez, Juan L.
   Varona, "Zeros of GKP sequences of polynomials", arXiv:2607.06578 (v1),
   https://arxiv.org/abs/2607.06578. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06578.Defs
public import Papers.arxiv_2607_06578.ZerosAndInterlacing
public import Papers.arxiv_2607_06578.EventuallyConstantParams
public import Papers.arxiv_2607_06578.LogConcaveAsymptotics
public import Papers.arxiv_2607_06578.ConstantParameters
public import Mathlib.Data.Nat.Nth
public import Papers.arxiv_2607_06578.LinearCombinationsOperators
public import Papers.arxiv_2607_06578.LinearCombinationsCoeffBounds

import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Asymptotics and Regional Zero Interlacing for GKP Linear Combinations

Formalizes Theorem 6.2 (`\label{onl3}`, zero counts and asymptotic limits at `v = 0`) and
Corollary 6.3 (`\label{umv}`, regional zero counts and interlacing for general `|v| + u < 0`) in
Section 6.1 (`\label{sec6}`) of Durán, Pérez, and Varona.

## Main declarations

* `nthPosZero`, `rightmostNegZero`: `1`-indexed positive and rightmost negative real zeros.
* `gkpLinComb_zero_eventually_pos_zeros_simple`, `tendsto_nthPosZero_gkpLinComb_zero`,
  `tendsto_rightmostNegZero_gkpLinComb_zero`: Theorem 6.2 (`\label{onl3}`, `\eqref{asis3}`,
  `\eqref{asis4}`).
* `gkpLinComb_eventually_pos_and_lt_neg_one_zeros_simple`,
  `gkpLinComb_allRealSimpleZeros_and_regional_interlaces_of_le`: Corollary 6.3 (`\label{umv}`).
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace Papers.arxiv_2607_06578

section Theorem62AndCorollary63

/-- The `j`-th smallest strictly positive real zero of `p : ℝ[X]` (`1`-indexed; `0` if out of
range). -/
def nthPosZero (p : ℝ[X]) (j : ℕ) : ℝ :=
  if hj : 1 ≤ j ∧ j ≤ ((realZeroSet p).filter (fun x ↦ 0 < x)).card then
    (((realZeroSet p).filter (fun x ↦ 0 < x)).orderEmbOfFin rfl) ⟨j - 1, by omega⟩
  else 0

/-- The `j`-th largest strictly negative real zero of `p : ℝ[X]` (`1`-indexed from right to left,
so `rightmostNegZero p 1` is closest to `0`; `0` if out of range). -/
def rightmostNegZero (p : ℝ[X]) (j : ℕ) : ℝ :=
  if hj : 1 ≤ j ∧ j ≤ ((realZeroSet p).filter (fun x ↦ x < 0)).card then
    (((realZeroSet p).filter (fun x ↦ x < 0)).orderEmbOfFin rfl)
      ⟨((realZeroSet p).filter (fun x ↦ x < 0)).card - j, by omega⟩
  else 0

theorem nthPosZero_def (p : ℝ[X]) (j : ℕ) :
    nthPosZero p j =
      if hj : 1 ≤ j ∧ j ≤ ((realZeroSet p).filter (fun x ↦ 0 < x)).card then
        (((realZeroSet p).filter (fun x ↦ 0 < x)).orderEmbOfFin rfl) ⟨j - 1, by omega⟩
      else 0 := rfl

theorem rightmostNegZero_def (p : ℝ[X]) (j : ℕ) :
    rightmostNegZero p j =
      if hj : 1 ≤ j ∧ j ≤ ((realZeroSet p).filter (fun x ↦ x < 0)).card then
        (((realZeroSet p).filter (fun x ↦ x < 0)).orderEmbOfFin rfl)
          ⟨((realZeroSet p).filter (fun x ↦ x < 0)).card - j, by omega⟩
      else 0 := rfl

/-- Decidable instance for `absOrderRel`. -/
local instance instDecidableRelAbsOrderRelLinComb : DecidableRel absOrderRel :=
  fun x y ↦ inferInstanceAs (Decidable (|x| < |y| ∨ (|x| = |y| ∧ x ≤ y)))

local instance instIsTransAbsOrderRelLinComb : IsTrans ℝ absOrderRel where
  trans _ _ _ hab hbc := by
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
    exacts [Or.inl (lt_trans h1 h3), Or.inl (h3 ▸ h1), Or.inl (h1 ▸ h3),
      Or.inr ⟨h1.trans h3, le_trans h2 h4⟩]

local instance instStdAntisymmAbsOrderRelLinComb : Std.Antisymm absOrderRel where
  antisymm a b hab hba := by
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hba with h3 | ⟨h3, h4⟩
    exacts [absurd (lt_trans h1 h3) (lt_irrefl _), absurd (h3 ▸ h1) (lt_irrefl _),
      absurd (h1 ▸ h3) (lt_irrefl _), le_antisymm h2 h4]

local instance instStdTotalAbsOrderRelLinComb : Std.Total absOrderRel where
  total a b := by
    rcases lt_trichotomy |a| |b| with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total a b with hle | hge
      · exact Or.inl (Or.inr ⟨heq, hle⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hge⟩)
    · exact Or.inr (Or.inl hgt)

private lemma zetaAbsAsc_smul_ne_zero {c : ℝ} (hc : c ≠ 0) (p : ℝ[X]) (k : ℕ) :
    zetaAbsAsc (c • p) k = zetaAbsAsc p k := by
  have hroots : (c • p).roots = p.roots := by
    rw [Algebra.smul_def, ← C_eq_algebraMap, roots_C_mul p hc]
  have hsort : absAscZeros (c • p) = absAscZeros p := by
    change (c • p).roots.sort absOrderRel = p.roots.sort absOrderRel; rw [hroots]
  simp only [zetaAbsAsc_def, hsort]

private lemma rootMultiplicity_smul_ne_zero {c : ℝ} (hc : c ≠ 0) (p : ℝ[X]) (x : ℝ) :
    (c • p).rootMultiplicity x = p.rootMultiplicity x := by
  rw [Algebra.smul_def, ← C_eq_algebraMap, rootMultiplicity_C_mul hc]

private lemma linComb_center_formula {v u : ℝ} (h : |v| + u < 0) {γ : ℕ → ℝ} {K : ℕ}
    (hP : ∀ l : ℕ, (charPoly γ K).eval (u + v - 2 * (l : ℝ)) ≠ 0) (l n : ℕ) :
    -(linCombF v u γ K l / linCombF v u γ K (l + 1)) *
      (linCombG v u l / linCombG v u (l + 1)) ^ ((n : ℝ) - ((K : ℤ) : ℝ)) =
      (((l : ℝ) + 1) / (u - (l : ℝ))) *
        ((charPoly γ K).eval (u + v - 2 * (l : ℝ)) /
          (charPoly γ K).eval (u + v - 2 * (l : ℝ) - 2)) *
        ((u + v - 2 * (l : ℝ)) / (u + v - 2 * (l : ℝ) - 2)) ^ ((n : ℝ) - (K : ℝ)) := by
  have hu : u < 0 := by have := abs_nonneg v; linarith
  have hc : ((l : ℝ) + 1) * Ring.choose (-u + ((l + 1 : ℕ) : ℝ) - 1) (l + 1) =
      (-u + (l : ℝ)) * Ring.choose (-u + (l : ℝ) - 1) l := by
    have h1 := Ring.choose_add_smul_choose (-u + (l : ℝ) - 1) l 1
    simp only [Nat.choose_one_right, Nat.cast_one, nsmul_eq_mul, Ring.choose_one_right] at h1
    push_cast at h1 ⊢
    ring_nf at h1 ⊢; linarith
  have hF1 := (ringChoose_neg_sub_one_pos hu (l + 1)).ne'
  have hP1 := hP (l + 1)
  have harg : u + v - 2 * ((l + 1 : ℕ) : ℝ) = u + v - 2 * (l : ℝ) - 2 := by push_cast; ring
  have hG_rat : linCombG v u l / linCombG v u (l + 1) =
      (u + v - 2 * (l : ℝ)) / (u + v - 2 * (l : ℝ) - 2) := by
    rw [linCombG_def, linCombG_def]
    have h1 : -u - v + 2 * ((l + 1 : ℕ) : ℝ) ≠ 0 := by
      have := linCombG_pos h (l + 1); rw [linCombG_def] at this; linarith
    have h2 : u + v - 2 * (l : ℝ) - 2 ≠ 0 := by
      have := linCombG_pos h (l + 1); rw [linCombG_def] at this; push_cast at this; linarith
    push_cast at h1 ⊢; field_simp [h1, h2]; ring
  rw [hG_rat, Int.cast_natCast]; congr 1; rw [linCombF_def, linCombF_def]
  have hum : u - (l : ℝ) ≠ 0 := by have : (0 : ℝ) ≤ l := Nat.cast_nonneg l; linarith
  have hpow : (-1 : ℝ) ^ K ≠ 0 := pow_ne_zero K (by norm_num)
  rw [harg] at hP1 ⊢
  rw [mul_assoc ((-1 : ℝ) ^ K), mul_assoc ((-1 : ℝ) ^ K), mul_div_mul_left _ _ hpow]
  rw [← neg_div, div_eq_iff (mul_ne_zero hF1 hP1)]
  field_simp [hP1, hum]
  have hcomb : (u - (l : ℝ)) * Ring.choose (-u + (l : ℝ) - 1) l +
      ((l : ℝ) + 1) * Ring.choose (-u + ((l + 1 : ℕ) : ℝ) - 1) (l + 1) = 0 := by
    linarith [hc]
  rw [show (l : ℝ) * 2 = 2 * (l : ℝ) by ring, eq_div_iff hP1]
  have hfac :
      -(Ring.choose (-u + (l : ℝ) - 1) l *
          (charPoly γ K).eval (u + v - 2 * (l : ℝ)) *
          (u - (l : ℝ))) *
          (charPoly γ K).eval (u + v - 2 * (l : ℝ) - 2) =
      (charPoly γ K).eval (u + v - 2 * (l : ℝ)) *
          ((l : ℝ) + 1) *
          (charPoly γ K).eval (u + v - 2 * (l : ℝ) - 2) *
          Ring.choose (-u + ((l + 1 : ℕ) : ℝ) - 1) (l + 1) := by
    linear_combination
      -(charPoly γ K).eval (u + v - 2 * (l : ℝ)) *
        (charPoly γ K).eval (u + v - 2 * (l : ℝ) - 2) * hcomb
  exact hfac

private lemma eventually_gkpLinComb_zero_data {v u : ℝ} (h : |v| + u < 0) {γ : ℕ → ℝ}
    (hγ0 : γ 0 = 1) {K : ℕ} (hK : 1 ≤ K)
    (hP : ∀ l : ℕ, (charPoly γ K).eval (u + v - 2 * (l : ℝ)) ≠ 0) (J : ℕ)
    {ε : ℝ} (hε_pos : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let q := gkpLinComb v u γ K n
      let P := charPoly γ K
      ((realZeroSet q).filter (fun x ↦ 0 < x)).card = posFlipCount v u P ∧
      (∀ x ∈ (realZeroSet q).filter (fun x ↦ 0 < x), q.rootMultiplicity x = 1) ∧
      (∀ r ∈ Finset.Icc 1 (posFlipCount v u P),
        nthPosZero q r ∈
          asympIntervalJ (linCombF v u γ K) (linCombG v u) (K : ℤ)
            (posFlipEnum v u P r + 1) n ε) ∧
      J ≤ ((realZeroSet q).filter (fun x ↦ x < 0)).card ∧
      (∀ r ∈ Finset.Icc 1 J,
        rightmostNegZero q r ∈
          asympIntervalJ (linCombF v u γ K) (linCombG v u) (K : ℤ)
            (posNonFlipEnum v u P r + 1) n ε ∧
        q.rootMultiplicity (rightmostNegZero q r) = 1) := by
  have hu : u < 0 := by have := abs_nonneg v; linarith
  let P := charPoly γ K; let Np := posFlipCount v u P
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (eventually_abs_logConcave_linCombF h hγ0 hK)
  obtain ⟨C, hC0, hC_bd⟩ := exists_uniform_linCombTau_bound h hγ0 hP
  let τ' : ℕ → ℕ → ℝ := fun j n ↦ if K ≤ n then linCombTau v u γ K j n else 1
  let C' : ℝ := max C 1
  have hC'0 : 0 < C' := lt_of_lt_of_le hC0 (le_max_left C 1)
  have hC'_bd : ∀ n j, j ≤ n → |τ' j n| ≤ C' := fun n j hjn ↦ by
    dsimp only [τ']; split_ifs with hnK
    · exact (hC_bd n hnK j hjn).trans (le_max_left C 1)
    · simp [C']
  have hτ'_lim : ∀ j, Filter.Tendsto (fun n ↦ τ' j n) Filter.atTop (nhds 1) := fun j ↦ by
    refine Filter.Tendsto.congr' ?_ (tendsto_linCombTau h hP j)
    filter_upwards [Filter.eventually_ge_atTop K] with n hn
    dsimp only [τ']; rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hn hnot)]
  let M : ℕ := max 2 (max (if Np = 0 then 0 else posFlipEnum v u P Np + 2)
    (if J = 0 then 0 else posNonFlipEnum v u P J + 2))
  let m' : ℕ := max M (max m₀ 1)
  let ε' : ℝ := min ε (1 / (2 * (m' : ℝ) + 2))
  have hm'_ge2 : (2 : ℝ) ≤ (m' : ℝ) := by
    exact_mod_cast (le_trans (le_max_left 2 _) (le_max_left M (max m₀ 1)))
  have hcast_m' : (m' : ℝ) = max (M : ℝ) ((max m₀ 1 : ℕ) : ℝ) := Nat.cast_max M (max m₀ 1)
  have hε'0 : 0 < ε' := lt_min hε_pos (by positivity)
  have hε'1 : ε' < 1 / (2 * max (M : ℝ) ((max m₀ 1 : ℕ) : ℝ) + 1) :=
    lt_of_le_of_lt (min_le_right _ _) (by
      rw [← hcast_m', div_lt_div_iff₀ (by linarith [hm'_ge2]) (by linarith [hm'_ge2])]
      linarith [hm'_ge2])
  have hε'_lt1 : ε' < 1 :=
    lt_trans hε'1 (by rw [← hcast_m', div_lt_one (by linarith [hm'_ge2])]; linarith [hm'_ge2])
  have hasymp := eventually_asympPoly_simple_zeros_in_intervals (K := (K : ℤ))
    (linCombF_ne_zero h hP) (linCombG_pos h)
    (fun j hj ↦ by simp only [linCombG_def]; rw [Nat.cast_sub hj]; push_cast; nlinarith)
    (le_max_right m₀ 1) (fun j hj ↦ hm₀ j (le_trans (le_max_left m₀ 1) hj))
    hC'0 hC'_bd hτ'_lim (show 1 ≤ M by omega) hε'0 hε'1
  have hτ'_asymp : ∀ n ≥ K,
      asympPoly (linCombF v u γ K) (linCombG v u) (K : ℤ) τ' n =
        asympPoly (linCombF v u γ K) (linCombG v u) (K : ℤ) (linCombTau v u γ K) n := fun n hn ↦ by
    simp only [asympPoly_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [τ']; rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hn hnot)]
  have hG_ratio_sm : StrictMono fun k : ℕ ↦ linCombG v u k / linCombG v u (k + 1) :=
    strictMono_nat_of_lt_succ fun k ↦ by
      rw [div_lt_div_iff₀ (linCombG_pos h _) (linCombG_pos h _)]; simp only [linCombG_def]
      push_cast; nlinarith
  let scale : ℕ → ℕ → ℝ := fun k n ↦
    |linCombF v u γ K (k - 1) / linCombF v u γ K k| *
      (linCombG v u (k - 1) / linCombG v u k) ^ (n - K)
  have hgap_ev : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ a ∈ Finset.Icc 1 M, ∀ b ∈ Finset.Icc 1 M, a < b →
        (1 + ε') * scale a n < (1 - ε') * scale b n := by
    rw [Finset.eventually_all]; intro a ha; rw [Finset.eventually_all]; intro b hb
    by_cases hab : a < b
    · have ha1 := (Finset.mem_Icc.mp ha).1; have hb1 := (Finset.mem_Icc.mp hb).1
      have hGa : 0 < linCombG v u (a - 1) / linCombG v u a :=
        div_pos (linCombG_pos h _) (linCombG_pos h _)
      have hq : 1 < (linCombG v u (b - 1) / linCombG v u b) /
          (linCombG v u (a - 1) / linCombG v u a) := by
        rw [one_lt_div hGa]
        simpa only [show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega] using
          hG_ratio_sm (show a - 1 < b - 1 by omega)
      let B_ab := ((1 + ε') / (1 - ε')) *
        (|linCombF v u γ K (a - 1) / linCombF v u γ K a| /
          |linCombF v u γ K (b - 1) / linCombF v u γ K b|)
      have hshift : Filter.Tendsto (fun n : ℕ ↦ n - K) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N + K, fun n hn ↦ by omega⟩
      have hpow_lim := ((tendsto_pow_atTop_atTop_of_one_lt hq).comp hshift).eventually_gt_atTop
        B_ab
      refine hpow_lim.mono fun n hpow_n _ ↦ ?_
      dsimp only [Function.comp_apply, B_ab] at hpow_n
      rw [div_pow, lt_div_iff₀ (pow_pos hGa _)] at hpow_n
      have h1mε : 0 < 1 - ε' := by linarith
      have hFb : 0 < |linCombF v u γ K (b - 1) / linCombF v u γ K b| :=
        abs_pos.mpr (div_ne_zero (linCombF_ne_zero h hP _) (linCombF_ne_zero h hP _))
      have hmul := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hpow_n h1mε) hFb
      have hid : ((1 + ε') / (1 - ε')) *
          (|linCombF v u γ K (a - 1) / linCombF v u γ K a| /
            |linCombF v u γ K (b - 1) / linCombF v u γ K b|) *
          (linCombG v u (a - 1) / linCombG v u a) ^ (n - K) * (1 - ε') *
          |linCombF v u γ K (b - 1) / linCombF v u γ K b| = (1 + ε') * scale a n := by
        dsimp only [scale]; field_simp [h1mε.ne', hFb.ne']
      have hsc_b : (1 - ε') * scale b n =
          (linCombG v u (b - 1) / linCombG v u b) ^ (n - K) * (1 - ε') *
            |linCombF v u γ K (b - 1) / linCombF v u γ K b| := by dsimp only [scale]; ring
      linarith [hmul, hid, hsc_b]
    · exact Filter.Eventually.of_forall fun _ hlt ↦ absurd hlt hab
  refine (hasymp.and ((eventually_signVariations_gkpLinComb_eq h hγ0 hP).and
    (hgap_ev.and (Filter.eventually_ge_atTop (K + M + 1))))).mono
    fun n ⟨⟨huniq, hmem⟩, hsc_eq, hgap_n, hnKM⟩ ↦ ?_
  have hnK : K ≤ n := by omega
  let q := gkpLinComb v u γ K n
  have hq_ne := gkpLinComb_ne_zero_of_abs_add_lt (γ := γ) h (by rw [hγ0]; exact one_ne_zero) hnK
  have heqA := (smul_gkpLinComb_eq_asympPoly h hP hnK).trans (hτ'_asymp n hnK).symm
  choose w hw_prop _ using fun k (hk : k ∈ Finset.Icc 1 M) ↦ huniq k hk
  let wFn : ℕ → ℝ := fun k ↦ if hk : k ∈ Finset.Icc 1 M then w k hk else 0
  have hw_band_fn : ∀ (z : ℝ) (k : ℕ),
      z ∈ asympIntervalJ (linCombF v u γ K) (linCombG v u) (K : ℤ) k n ε' →
        (1 - ε') * scale k n < |z| ∧ |z| < (1 + ε') * scale k n := fun z k hz ↦ by
    rw [asympIntervalJ_def, Set.mem_ofPred_eq] at hz
    set c := -(linCombF v u γ K (k - 1) / linCombF v u γ K k) *
      (linCombG v u (k - 1) / linCombG v u k) ^ ((n : ℝ) - ((K : ℤ) : ℝ))
    have hc_abs : |c| = scale k n := by
      dsimp only [c, scale]
      rw [abs_mul, abs_neg, Int.cast_natCast, ← Nat.cast_sub hnK, Real.rpow_natCast,
        abs_of_pos (pow_pos (div_pos (linCombG_pos h _) (linCombG_pos h _)) _)]
    have hc_pos : 0 < |c| := hc_abs.symm ▸ mul_pos
      (abs_pos.mpr (div_ne_zero (linCombF_ne_zero h hP _) (linCombF_ne_zero h hP _)))
      (pow_pos (div_pos (linCombG_pos h _) (linCombG_pos h _)) _)
    have h1 : |z / c - 1| * |c| < ε' * |c| := mul_lt_mul_of_pos_right hz hc_pos
    rw [← abs_mul, sub_mul, div_mul_cancel₀ _ (abs_pos.mp hc_pos), one_mul, hc_abs] at h1
    have h2 := abs_sub_abs_le_abs_sub z c
    have h3 := abs_sub_abs_le_abs_sub c z; rw [abs_sub_comm] at h3
    rw [hc_abs] at h2 h3; exact ⟨by linarith, by linarith⟩
  have hw_int_eps : ∀ k ∈ Finset.Icc 1 M,
      wFn k ∈ asympIntervalJ (linCombF v u γ K) (linCombG v u) (K : ℤ) k n ε := fun k hk ↦ by
    have hk_int := (hw_prop k hk).1
    rw [asympIntervalJ_def, Set.mem_ofPred_eq] at hk_int ⊢
    simp only [wFn, hk, ↓reduceDIte]
    exact lt_of_lt_of_le hk_int (min_le_left _ _)
  have hw_prop_all : ∀ k ∈ Finset.Icc 1 M,
      q.eval (wFn k) = 0 ∧ q.rootMultiplicity (wFn k) = 1 ∧
      (1 - ε') * scale k n < |wFn k| ∧ |wFn k| < (1 + ε') * scale k n ∧
      (posFlipPred v u P (k - 1) → 0 < wFn k) ∧
      (¬ posFlipPred v u P (k - 1) → wFn k < 0) := fun k hk ↦ by
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hwk_eq : wFn k = w k hk := by simp only [wFn, hk, ↓reduceDIte]
    obtain ⟨hk_int, hk_ev, hk_mult⟩ := hw_prop k hk
    have hq_ev : q.eval (wFn k) = 0 := by
      have hsm : ((-1 : ℝ) ^ n • gkpLinComb v u γ K n).eval (w k hk) = 0 := heqA ▸ hk_ev
      rw [eval_smul, smul_eq_mul, mul_eq_zero] at hsm
      rw [hwk_eq]; exact hsm.resolve_left (pow_ne_zero n (by norm_num))
    have hq_mult : q.rootMultiplicity (wFn k) = 1 := by
      rw [hwk_eq, ← rootMultiplicity_smul_ne_zero (c := (-1 : ℝ) ^ n) (pow_ne_zero n (by norm_num))]
      change ((-1 : ℝ) ^ n • gkpLinComb v u γ K n).rootMultiplicity (w k hk) = 1
      rwa [heqA]
    have hband := hw_band_fn (wFn k) k (hwk_eq ▸ hk_int)
    let c_k := -(linCombF v u γ K (k - 1) / linCombF v u γ K k) *
      (linCombG v u (k - 1) / linCombG v u k) ^ ((n : ℝ) - ((K : ℤ) : ℝ))
    have hexp : ((n : ℝ) - ((K : ℤ) : ℝ)) = ((n - K : ℕ) : ℝ) := by
      rw [Int.cast_natCast, Nat.cast_sub hnK]
    have hck_ne : c_k ≠ 0 := mul_ne_zero
      (neg_ne_zero.mpr (div_ne_zero (linCombF_ne_zero h hP _) (linCombF_ne_zero h hP _)))
      (by
        rw [hexp, Real.rpow_natCast]
        exact pow_ne_zero _ (div_pos (linCombG_pos h _) (linCombG_pos h _)).ne')
    have hdist : |wFn k - c_k| < |c_k| := by
      have h1 : |wFn k / c_k - 1| < ε' := by
        rw [asympIntervalJ_def, Set.mem_ofPred_eq] at hk_int; rwa [hwk_eq]
      have h2 : |wFn k - c_k| = |wFn k / c_k - 1| * |c_k| := by
        rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hck_ne, one_mul]
      rw [h2]
      exact ((mul_lt_mul_of_pos_right h1 (abs_pos.mpr hck_ne)).trans
        (mul_lt_mul_of_pos_right hε'_lt1 (abs_pos.mpr hck_ne))).trans_eq (one_mul _)
    have hF_sign : posFlipPred v u P (k - 1) ↔ 0 < c_k := by
      dsimp only [c_k, P]; rw [linCombF_def, linCombF_def, posFlipPred_def]
      rw [hexp, Real.rpow_natCast]
      have hGpow := pow_pos (div_pos (linCombG_pos h (k - 1)) (linCombG_pos h k)) (n - K)
      have hch1 := ringChoose_neg_sub_one_pos hu (k - 1)
      have hch2 := ringChoose_neg_sub_one_pos hu k
      have hpow : (-1 : ℝ) ^ K ≠ 0 := pow_ne_zero K (by norm_num)
      have harg : u + v - 2 * (k : ℝ) = u + v - 2 * ((k - 1 : ℕ) : ℝ) - 2 := by
        rw [Nat.cast_sub hk1]; push_cast; ring
      rw [harg]
      set p1 := (charPoly γ K).eval (u + v - 2 * ((k - 1 : ℕ) : ℝ))
      set p2 := (charPoly γ K).eval (u + v - 2 * ((k - 1 : ℕ) : ℝ) - 2)
      have hp2_ne : p2 ≠ 0 := by dsimp only [p2]; rw [← harg]; exact hP k
      have hid : -((-1) ^ K * Ring.choose (-u + ((k - 1 : ℕ) : ℝ) - 1) (k - 1) * p1 /
            ((-1) ^ K * Ring.choose (-u + (k : ℝ) - 1) k * p2)) *
          (linCombG v u (k - 1) / linCombG v u k) ^ (n - K) *
          (Ring.choose (-u + (k : ℝ) - 1) k * p2) ^ 2 =
          -(p1 * p2) * (Ring.choose (-u + ((k - 1 : ℕ) : ℝ) - 1) (k - 1) *
            Ring.choose (-u + (k : ℝ) - 1) k *
              (linCombG v u (k - 1) / linCombG v u k) ^ (n - K)) := by
        field_simp [hpow, hch2.ne', hp2_ne]
      have hsq := sq_pos_of_ne_zero (mul_ne_zero hch2.ne' hp2_ne)
      have hfac := mul_pos (mul_pos hch1 hch2) hGpow
      refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
      · have hpos := mul_pos (neg_pos.mpr hlt) hfac
        rw [← hid] at hpos
        exact pos_of_mul_pos_left hpos hsq.le
      · have hpos : 0 < -(p1 * p2) := pos_of_mul_pos_left (hid ▸ mul_pos hgt hsq) hfac.le
        linarith
    refine ⟨hq_ev, hq_mult, hband.1, hband.2, fun hflip ↦ ?_, fun hnflip ↦ ?_⟩
    · rw [abs_of_pos (hF_sign.mp hflip)] at hdist; linarith [(abs_lt.mp hdist).1]
    · have hck : c_k < 0 := lt_of_le_of_ne (not_lt.mp (mt hF_sign.mpr hnflip)) hck_ne
      rw [abs_of_neg hck] at hdist; linarith [(abs_lt.mp hdist).2]
  have hw_abs_mono : ∀ a ∈ Finset.Icc 1 M, ∀ b ∈ Finset.Icc 1 M, a < b → |wFn a| < |wFn b| :=
    fun a ha b hb hab ↦ lt_trans (hw_prop_all a ha).2.2.2.1
      (lt_trans (hgap_n a ha b hb hab) (hw_prop_all b hb).2.2.1)
  let posSet := (realZeroSet q).filter (fun x ↦ 0 < x)
  let zPos : Fin Np → ℝ := fun i ↦ wFn (posFlipEnum v u P (i.1 + 1) + 1)
  have hzPos_mem_Icc : ∀ i : Fin Np, posFlipEnum v u P (i.1 + 1) + 1 ∈ Finset.Icc 1 M := fun i ↦ by
    have hi_lt : i.1 < posFlipCount v u P := i.2
    have hle : posFlipEnum v u P (i.1 + 1) ≤ posFlipEnum v u P (posFlipCount v u P) :=
      (strictMonoOn_posFlipEnum v u P).monotoneOn
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) (by omega)
    have hM1 : (if Np = 0 then 0 else posFlipEnum v u P Np + 2) ≤ M :=
      le_trans (le_max_left _ _) (le_max_right 2 _)
    rw [ite_eq_right_iff.mpr (fun h0 ↦ by dsimp only [Np] at h0; omega)] at hM1
    dsimp only [Np] at hM1; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hzPos_pos : ∀ i : Fin Np, 0 < zPos i := fun i ↦
    (hw_prop_all _ (hzPos_mem_Icc i)).2.2.2.2.1
      (mem_posFlipFinset_iff.mp (posFlipEnum_mem ⟨by omega, i.2⟩))
  have hzPos_sm : StrictMono zPos := fun i j hij ↦ by
    have hi_lt := i.2; have hj_lt := j.2
    have habs := hw_abs_mono _ (hzPos_mem_Icc i) _ (hzPos_mem_Icc j)
      (Nat.succ_lt_succ ((strictMonoOn_posFlipEnum v u P)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (Nat.add_lt_add_right (Fin.lt_def.mp hij) 1)))
    rwa [abs_of_pos (hzPos_pos i), abs_of_pos (hzPos_pos j)] at habs
  have hposSet_eq : posSet = Finset.univ.image zPos := by
    refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr
        ⟨(mem_realZeroSet_iff hq_ne).mpr (hw_prop_all _ (hzPos_mem_Icc i)).1, hzPos_pos i⟩
    · rw [Finset.card_image_of_injective _ hzPos_sm.injective, Finset.card_univ, Fintype.card_fin]
      calc posSet.card ≤ (q.roots.filter (fun x ↦ 0 < x)).toFinset.card :=
            Finset.card_le_card fun x hx ↦ by
              obtain ⟨hx0, hxpos⟩ := Finset.mem_filter.mp hx
              rw [Multiset.mem_toFinset, Multiset.mem_filter]
              exact ⟨(Polynomial.mem_roots hq_ne).mpr ((mem_realZeroSet_iff hq_ne).mp hx0), hxpos⟩
        _ ≤ (q.roots.filter (fun x ↦ 0 < x)).card := Multiset.toFinset_card_le _
        _ ≤ q.signVariations := by
            rw [← Multiset.countP_eq_card_filter]
            exact Polynomial.roots_countP_pos_le_signVariations q
        _ = Np := hsc_eq
  have hposSet_card : posSet.card = Np := by
    rw [hposSet_eq, Finset.card_image_of_injective _ hzPos_sm.injective, Finset.card_univ,
      Fintype.card_fin]
  have hnthPos : ∀ r ∈ Finset.Icc 1 Np, nthPosZero q r ∈
      asympIntervalJ (linCombF v u γ K) (linCombG v u) (K : ℤ)
        (posFlipEnum v u P r + 1) n ε := fun r hr ↦ by
    obtain ⟨hr1, hrNp⟩ := Finset.mem_Icc.mp hr; rw [nthPosZero_def]
    have hpc : ((realZeroSet q).filter (fun x ↦ 0 < x)).card = Np := hposSet_card
    split_ifs with hcond_p
    swap
    · exfalso; exact hcond_p ⟨hr1, by omega⟩
    have huniq_emb := Finset.orderEmbOfFin_unique (s := posSet) (h := rfl)
      (f := fun k : Fin posSet.card ↦ zPos ⟨k.1, by omega⟩)
      (fun k ↦ hposSet_eq ▸ Finset.mem_image_of_mem zPos (Finset.mem_univ _))
      (fun a b hab ↦ hzPos_sm (Fin.mk_lt_mk.mpr hab))
    have h_eq_w : posSet.orderEmbOfFin rfl ⟨r - 1, by omega⟩ = wFn (posFlipEnum v u P r + 1) := by
      simpa [zPos, show r - 1 + 1 = r by omega] using (congrFun huniq_emb ⟨r - 1, by omega⟩).symm
    rw [h_eq_w]
    simpa [show r - 1 + 1 = r by omega] using hw_int_eps _ (hzPos_mem_Icc ⟨r - 1, by omega⟩)
  let negSet := (realZeroSet q).filter (fun x ↦ x < 0)
  have hnegSet_card : J ≤ negSet.card := by
    have htot := sub_le_card_realZeroSet_gkpLinComb (γ := γ) h (by rw [hγ0]; exact one_ne_zero) hnK
    have htot_eq : (realZeroSet q).card = (realZeroSet (gkpLinComb v u γ K n)).card := rfl
    have hsplit : realZeroSet q = posSet ∪ negSet ∪ (realZeroSet q).filter (fun x ↦ x = 0) := by
      ext x; simp only [posSet, negSet, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hx ↦ (lt_trichotomy x 0).elim (fun h1 ↦ Or.inl (Or.inr ⟨hx, h1⟩))
        (fun h1 ↦ h1.elim (fun h2 ↦ Or.inr ⟨hx, h2⟩) (fun h2 ↦ Or.inl (Or.inl ⟨hx, h2⟩))),
        by rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx⟩
    have hzero_le : ((realZeroSet q).filter (fun x ↦ x = 0)).card ≤ 1 := by
      refine (Finset.card_le_card (s := (realZeroSet q).filter (fun x ↦ x = 0))
        (t := {0}) ?_).trans_eq (Finset.card_singleton 0)
      intro x hx; rw [Finset.mem_filter] at hx; exact Finset.mem_singleton.mpr hx.2
    have hunion_le : (realZeroSet q).card ≤ posSet.card + negSet.card + 1 :=
      (hsplit ▸ Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _) hzero_le)
    let S1 := (Finset.Icc 1 Np).image (posFlipEnum v u P)
    let S2 := (Finset.Icc 1 J).image (posNonFlipEnum v u P)
    have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      obtain ⟨r1, hr1, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨r2, hr2, heq⟩ := Finset.mem_image.mp hx2
      exact not_posFlipPred_posNonFlipEnum (Finset.mem_Icc.mp hr2).1
        (heq ▸ mem_posFlipFinset_iff.mp (posFlipEnum_mem (Finset.mem_Icc.mp hr1)))
    have hsub : S1 ∪ S2 ⊆ Finset.range M := fun x hx ↦ by
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx1; have hr_b := Finset.mem_Icc.mp hr
        have h2 : (if Np = 0 then 0 else posFlipEnum v u P Np + 2) ≤ M :=
          le_trans (le_max_left _ _) (le_max_right 2 _)
        rw [ite_eq_right_iff.mpr (fun h0 ↦ by dsimp only [Np] at h0; omega)] at h2
        have hle := (strictMonoOn_posFlipEnum v u P).monotoneOn hr
          (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hr_b.2
        dsimp only [Np] at h2; exact Finset.mem_range.mpr (by omega)
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx2; have hr_b := Finset.mem_Icc.mp hr
        have h1 : (if J = 0 then 0 else posNonFlipEnum v u P J + 2) ≤ M :=
          le_trans (le_max_right _ _) (le_max_right 2 _)
        rw [ite_eq_right_iff.mpr (fun h0 ↦ by omega)] at h1
        have hle := (strictMonoOn_posNonFlipEnum v u P).monotoneOn hr_b.1 (by change 1 ≤ J; omega)
          hr_b.2
        exact Finset.mem_range.mpr (by omega)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn (strictMonoOn_posFlipEnum v u P).injOn,
      Finset.card_image_of_injOn
        ((strictMonoOn_posNonFlipEnum v u P).injOn.mono (fun x hx ↦ (Finset.mem_Icc.mp hx).1)),
      Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel, Nat.add_sub_cancel,
      Finset.card_range] at hcard
    dsimp only [Np] at hposSet_card; omega
  refine ⟨hposSet_card, fun x hx ↦ ?_, hnthPos, hnegSet_card, fun r hr ↦ ?_⟩
  · change x ∈ posSet at hx; rw [hposSet_eq] at hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (hw_prop_all _ (hzPos_mem_Icc i)).2.1
  · obtain ⟨hr1, hrJ⟩ := Finset.mem_Icc.mp hr
    have hJ_M : posNonFlipEnum v u P J + 2 ≤ M := by
      have h1 : (if J = 0 then 0 else posNonFlipEnum v u P J + 2) ≤ M :=
        le_trans (le_max_right _ _) (le_max_right 2 _)
      rwa [ite_eq_right_iff.mpr (fun h0 ↦ by omega)] at h1
    have hidx_mem : ∀ s ∈ Finset.Icc 1 r, posNonFlipEnum v u P s + 1 ∈ Finset.Icc 1 M :=
      fun s hs ↦ by
      have hs_b := Finset.mem_Icc.mp hs
      have hmono := (strictMonoOn_posNonFlipEnum v u P).monotoneOn
        hs_b.1 (by change 1 ≤ J; omega) (le_trans hs_b.2 hrJ)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    let m := posNonFlipEnum v u P r + 1
    have hmM : m ∈ Finset.Icc 1 M := hidx_mem r (Finset.mem_Icc.mpr ⟨hr1, le_rfl⟩)
    have hm1M : m + 1 ∈ Finset.Icc 1 M := by
      have := (strictMonoOn_posNonFlipEnum v u P).monotoneOn hr1 (by change 1 ≤ J; omega) hrJ
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h_eq : rightmostNegZero q r = wFn m := by
      have hz_neg : ∀ s ∈ Finset.Icc 1 r, wFn (posNonFlipEnum v u P s + 1) ∈ negSet :=
        fun s hs ↦
        Finset.mem_filter.mpr ⟨(mem_realZeroSet_iff hq_ne).mpr (hw_prop_all _ (hidx_mem s hs)).1,
          (hw_prop_all _ (hidx_mem s hs)).2.2.2.2.2
            (not_posFlipPred_posNonFlipEnum (Finset.mem_Icc.mp hs).1)⟩
      have hz_sm : StrictAntiOn (fun s ↦ wFn (posNonFlipEnum v u P s + 1))
          (Finset.Icc 1 r) := fun s₁ hs₁ s₂ hs₂ hlt ↦ by
        have habs := hw_abs_mono _ (hidx_mem s₁ hs₁) _ (hidx_mem s₂ hs₂)
          (Nat.succ_lt_succ ((strictMonoOn_posNonFlipEnum v u P)
            (Finset.mem_Icc.mp hs₁).1 (Finset.mem_Icc.mp hs₂).1 hlt))
        rw [abs_of_neg (Finset.mem_filter.mp (hz_neg s₁ hs₁)).2,
          abs_of_neg (Finset.mem_filter.mp (hz_neg s₂ hs₂)).2] at habs; linarith
      let W := (Finset.Icc 1 r).image (fun s ↦ wFn (posNonFlipEnum v u P s + 1))
      have hW_sub : W ⊆ negSet := fun x hx ↦ by
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
        exact hz_neg s hs
      have hW_card : W.card = r := by
        rw [Finset.card_image_of_injOn (fun a ha b hb hab ↦ by
          rcases lt_trichotomy a b with h1 | rfl | h2
          · exact absurd hab (ne_of_lt (hz_sm ha hb h1)).symm
          · rfl
          · exact absurd hab.symm (ne_of_lt (hz_sm hb ha h2)).symm), Nat.card_Icc]; omega
      have hgt_all : ∀ y ∈ negSet, y ∉ W → y < wFn m := fun y hy hy_not ↦ by
        obtain ⟨hy0, hyneg⟩ := Finset.mem_filter.mp hy
        have hy_roots : y ∈ q.roots := by rwa [realZeroSet_def, Multiset.mem_toFinset] at hy0
        have hy_gt_m : |wFn m| < |y| := by
          by_contra hle; push Not at hle
          have hy_not_Icc : y ∉ (Finset.Icc 1 m).image wFn := by
            intro hym; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hym
            have hk_b := Finset.mem_Icc.mp hk
            have hkM : k ∈ Finset.Icc 1 M :=
              Finset.mem_Icc.mpr ⟨hk_b.1, le_trans hk_b.2 (Finset.mem_Icc.mp hmM).2⟩
            have hnot_flip : ¬ posFlipPred v u P (k - 1) := fun hf ↦
              not_lt.mpr ((hw_prop_all k hkM).2.2.2.2.1 hf).le hyneg
            obtain ⟨s, hs1, hs_eq⟩ := exists_posNonFlipEnum_eq hnot_flip
            have hs_le_r : s ≤ r := by
              by_contra hgt_s; push Not at hgt_s
              have := (strictMonoOn_posNonFlipEnum v u P) hr1 hs1 hgt_s
              dsimp only [m] at hk_b; omega
            exact hy_not (Finset.mem_image.mpr ⟨s, Finset.mem_Icc.mpr ⟨hs1, hs_le_r⟩, by
              congr 1; omega⟩)
          let S := insert y ((Finset.Icc 1 m).image wFn)
          have hS_card : S.card = m + 1 := by
            rw [Finset.card_insert_of_notMem hy_not_Icc,
              Finset.card_image_of_injOn (fun a ha b hb hab ↦ by
                have haM : a ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr
                  ⟨(Finset.mem_Icc.mp ha).1,
                    le_trans (Finset.mem_Icc.mp ha).2 (Finset.mem_Icc.mp hmM).2⟩
                have hbM : b ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr
                  ⟨(Finset.mem_Icc.mp hb).1,
                    le_trans (Finset.mem_Icc.mp hb).2 (Finset.mem_Icc.mp hmM).2⟩
                rcases lt_trichotomy a b with h1 | rfl | h2
                · exact absurd (congrArg abs hab) (hw_abs_mono a haM b hbM h1).ne
                · rfl
                · exact absurd (congrArg abs hab) (hw_abs_mono b hbM a haM h2).ne'),
              Nat.card_Icc]; omega
          have hS_sub : ∀ z ∈ S, z ∈ q.roots ∧ |z| ≤ |wFn m| := fun z hz ↦ by
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact ⟨hy_roots, hle⟩
            · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz'; have hk_b := Finset.mem_Icc.mp hk
              have hkM : k ∈ Finset.Icc 1 M :=
                Finset.mem_Icc.mpr ⟨hk_b.1, le_trans hk_b.2 (Finset.mem_Icc.mp hmM).2⟩
              refine ⟨(Polynomial.mem_roots hq_ne).mpr (hw_prop_all k hkM).1, ?_⟩
              rcases eq_or_lt_of_le hk_b.2 with rfl | hlt
              · exact le_rfl
              · exact (hw_abs_mono k hkM m hmM hlt).le
          let L := absAscZeros q
          have hpair : L.Pairwise absOrderRel := by
            dsimp only [L]; rw [absAscZeros_def]; exact Multiset.pairwise_sort q.roots absOrderRel
          have hex_idx : ∀ z : S, ∃ idx, ∃ (hidx : idx < L.length), L[idx] = z.1 := fun z ↦
            List.mem_iff_getElem.mp (by
              dsimp only [L]; rw [absAscZeros_def]
              exact (Multiset.mem_sort absOrderRel).mpr (hS_sub z.1 z.2).1)
          choose idx hidx_lt hidx_eq using hex_idx
          have hidx_inj : Function.Injective idx := fun z₁ z₂ heq ↦ by
            have hlt1 := hidx_lt z₁; have hlt2 := hidx_lt z₂
            have h1 : L[idx z₁] = L[idx z₂] := by simp only [heq]
            exact Subtype.ext ((hidx_eq z₁).symm.trans (h1.trans (hidx_eq z₂)))
          have hnot_all_lt : ¬ ∀ z : S, idx z < m := by
            intro hall
            have hsub_r : Finset.univ.image idx ⊆ Finset.range m := fun i hi ↦ by
              obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hi; exact Finset.mem_range.mpr (hall z)
            have hc := Finset.card_le_card hsub_r
            rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ,
              Fintype.card_coe, hS_card, Finset.card_range] at hc; omega
          push Not at hnot_all_lt; obtain ⟨z₀, hz₀_ge⟩ := hnot_all_lt
          have hm_lt_L : m < L.length := lt_of_le_of_lt hz₀_ge (hidx_lt z₀)
          have hzm1_le : |L[m]| ≤ |wFn m| := by
            rcases eq_or_lt_of_le hz₀_ge with heq_idx | hlt_idx
            · have hm_eq : L[m] = z₀.1 := by
                have hget : L[m] = L[idx z₀] := by simp only [heq_idx]
                exact hget.trans (hidx_eq z₀)
              rw [hm_eq]; exact (hS_sub z₀.1 z₀.2).2
            · have hidx_z0_lt : idx z₀ < L.length := hidx_lt z₀
              have hrel := List.pairwise_iff_getElem.mp hpair m (idx z₀)
                hm_lt_L hidx_z0_lt hlt_idx
              have h1 : |L[m]| ≤ |L[idx z₀]'hidx_z0_lt| := by
                rw [absOrderRel_def] at hrel
                exact hrel.elim le_of_lt (fun h ↦ h.1.le)
              rw [hidx_eq z₀] at h1; exact h1.trans (hS_sub z₀.1 z₀.2).2
          have hzm1_eq : zetaAbsAsc q (m + 1) = L[m] := by
            rw [zetaAbsAsc_def]; split_ifs with hm_c
            swap
            · exfalso; exact hm_c ⟨by omega, hm_lt_L⟩
            rfl
          have hzm1_band := hw_band_fn (zetaAbsAsc q (m + 1)) (m + 1) (by
            have hmem1 := hmem (m + 1) hm1M
            rwa [← heqA, zetaAbsAsc_smul_ne_zero (pow_ne_zero n (by norm_num))] at hmem1)
          have hgap_m := hgap_n m hmM (m + 1) hm1M (by omega)
          have hwm_hi := (hw_prop_all m hmM).2.2.2.1
          rw [← hzm1_eq] at hzm1_le; linarith [hzm1_band.1]
        have hnot_m : ¬ posFlipPred v u P (m - 1) := not_posFlipPred_posNonFlipEnum hr1
        rw [abs_of_neg hyneg, abs_of_neg ((hw_prop_all m hmM).2.2.2.2.2 hnot_m)] at hy_gt_m
        linarith
      rw [rightmostNegZero_def]; split_ifs with hcond_neg
      swap
      · exfalso; exact hcond_neg ⟨hr1, le_trans hrJ hnegSet_card⟩
      let embN := negSet.orderEmbOfFin rfl
      set idx₀ : Fin negSet.card := ⟨negSet.card - r, by omega⟩
      change embN idx₀ = wFn m
      let tailSet := (Finset.Ico (negSet.card - r) negSet.card).image
        (fun i ↦ if hi : i < negSet.card then embN ⟨i, hi⟩ else 0)
      have htail_card : tailSet.card = r := by
        rw [Finset.card_image_of_injOn (fun a ha b hb hab ↦ by
          have ha_b := Finset.mem_Ico.mp ha; have hb_b := Finset.mem_Ico.mp hb
          simp only [ha_b.2, hb_b.2, ↓reduceDIte] at hab
          exact congrArg Fin.val (embN.injective hab)),
          Nat.card_Ico]; omega
      refine le_antisymm ?_ ?_
      · by_contra hgt_e; push Not at hgt_e
        have hsub_W : tailSet ⊆ W := fun x hx ↦ by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx; have hi_b := Finset.mem_Ico.mp hi
          simp only [hi_b.2, ↓reduceDIte]; by_contra hnotW
          have h1 : embN ⟨i, hi_b.2⟩ < wFn m :=
            hgt_all _ (orderEmbOfFin_mem negSet rfl ⟨i, hi_b.2⟩) hnotW
          have h2 : embN idx₀ ≤ embN ⟨i, hi_b.2⟩ := embN.monotone (Fin.mk_le_mk.mpr hi_b.1)
          linarith
        have hm_not : wFn m ∉ tailSet := fun hmem ↦ by
          obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem; have hi_b := Finset.mem_Ico.mp hi
          simp only [hi_b.2, ↓reduceDIte] at heq
          have h2 : embN idx₀ ≤ embN ⟨i, hi_b.2⟩ := embN.monotone (Fin.mk_le_mk.mpr hi_b.1)
          linarith
        have hc := Finset.card_le_card (Finset.insert_subset
          (Finset.mem_image.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr1, le_rfl⟩, rfl⟩) hsub_W)
        rw [Finset.card_insert_of_notMem hm_not, htail_card, hW_card] at hc; omega
      · by_contra hlt_e; push Not at hlt_e
        have hW_above : ∀ w ∈ W, embN idx₀ < w := fun w hw ↦ by
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hw
          exact lt_of_lt_of_le hlt_e (hz_sm.antitoneOn hs (Finset.mem_Icc.mpr ⟨hr1,
            le_rfl⟩) (Finset.mem_Icc.mp hs).2)
        have hsub_tail : insert (embN idx₀) W ⊆ tailSet := fun w hw ↦ by
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact Finset.mem_image.mpr ⟨idx₀.1, Finset.mem_Ico.mpr ⟨le_rfl, idx₀.2⟩,
            by simp [idx₀.2]⟩
          · obtain ⟨k, hk_eq⟩ := (range_orderEmbOfFin negSet rfl ▸ hW_sub hw : w ∈ Set.range embN)
            have hidx_lt : idx₀.1 < k.1 := Fin.lt_def.mp (embN.lt_iff_lt.mp (hk_eq ▸ hW_above _ hw))
            have hidx_val : idx₀.1 = negSet.card - r := rfl
            rw [← hk_eq]
            refine Finset.mem_image.mpr ⟨k.1, Finset.mem_Ico.mpr ⟨by omega, k.2⟩, ?_⟩
            simp only [k.2, ↓reduceDIte]; rfl
        have hc := Finset.card_le_card hsub_tail
        rw [Finset.card_insert_of_notMem (fun hmem ↦
          lt_irrefl _ (hW_above _ hmem)), hW_card, htail_card] at hc; omega
    exact ⟨h_eq ▸ hw_int_eps m hmM, h_eq ▸ (hw_prop_all m hmM).2.1⟩

private lemma eventually_pos_zeros_simple_general {v u : ℝ} (h : |v| + u < 0) {γ : ℕ → ℝ}
    (hγ0 : γ 0 = 1) {K : ℕ}
    (hP : ∀ l : ℕ, (charPoly γ K).eval (u + v - 2 * (l : ℝ)) ≠ 0) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((realZeroSet (gkpLinComb v u γ K n)).filter (fun x ↦ 0 < x)).card =
        posFlipCount v u (charPoly γ K) ∧
      ∀ x ∈ (realZeroSet (gkpLinComb v u γ K n)).filter (fun x ↦ 0 < x),
        (gkpLinComb v u γ K n).rootMultiplicity x = 1 := by
  rcases K with _ | K'
  · refine (Filter.eventually_ge_atTop 1).mono fun n hn ↦ ?_
    have hq_eq : gkpLinComb v u γ 0 n = shiftedGkpSeq v u n := by simp [gkpLinComb_def, hγ0]
    have hP0 : posFlipCount v u (charPoly γ 0) = 0 := by
      rw [posFlipCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro l hl; rw [mem_posFlipFinset_iff, posFlipPred_def] at hl
      simp [eval_charPoly, hγ0] at hl; norm_num at hl
    obtain ⟨_, _, hIoo⟩ := shiftedGkpSeq_allRealSimpleZeros_Ioo h hn
    have hemp : (realZeroSet (shiftedGkpSeq v u n)).filter (fun x ↦ 0 < x) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
      have hx' := Finset.mem_filter.mp hx
      linarith [(hIoo x hx'.1).2, hx'.2]
    rw [hq_eq, hP0, hemp]; exact ⟨rfl, by simp⟩
  · exact (eventually_gkpLinComb_zero_data h hγ0 (by omega : 1 ≤ K' + 1) hP 0 zero_lt_one).mono
      fun _ ⟨hc, hs, _, _, _⟩ ↦ ⟨hc, hs⟩

private lemma eval_shiftedGkpSeq_zero (v u : ℝ) (r : ℕ) :
    (shiftedGkpSeq v u r).eval 0 = (u + v) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [shiftedGkpSeq_succ, ← coe_evalRingHom]
    simp [ih, pow_succ']

/-- **Theorem 6.2** (`\label{onl3}`, positive zeros): assume `u < 0`, `\gamma_0 = 1`, and
`P(u - 2l) ≠ 0` for all `l : ℕ`. Then for sufficiently large `n`, `q_n^{0, u}` has exact degree
`n` and has `N^+ = posFlipCount 0 u P` simple strictly positive zeros. -/
theorem gkpLinComb_zero_eventually_pos_zeros_simple {u : ℝ} (hu : u < 0) {γ : ℕ → ℝ}
    (hγ0 : γ 0 = 1) {K : ℕ}
    (hP : ∀ l : ℕ, (charPoly γ K).eval (u - 2 * (l : ℝ)) ≠ 0) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (gkpLinComb 0 u γ K n).natDegree = n ∧
      ((realZeroSet (gkpLinComb 0 u γ K n)).filter (fun x ↦ 0 < x)).card =
        posFlipCount 0 u (charPoly γ K) ∧
      ∀ x ∈ (realZeroSet (gkpLinComb 0 u γ K n)).filter (fun x ↦ 0 < x),
        (gkpLinComb 0 u γ K n).rootMultiplicity x = 1 := by
  have habs : |(0 : ℝ)| + u < 0 := by simpa using hu
  refine ((Filter.eventually_ge_atTop K).and
    (eventually_pos_zeros_simple_general habs hγ0 (by simpa using hP))).mono
    fun n ⟨hn, hcard, hsimp⟩ ↦
    ⟨natDegree_gkpLinComb_of_abs_add_lt habs (by rw [hγ0]; exact one_ne_zero) hn, hcard, hsimp⟩

/-- **Theorem 6.2** (`\label{onl3}`, positive zero asymptotics `\eqref{asis3}`): under `u < 0`,
`\gamma_0 = 1`, and `P(u - 2l) ≠ 0` for all `l : ℕ`, for every `1 ≤ j ≤ N^+`, the `j`-th
smallest positive zero `x_{n, j}^+` of `q_n^{0, u}` satisfies
`lim_{n → ∞} x_{n, j}^+ / (((h_j + 1) / (u - h_j)) (P(u - 2 h_j) / P(u - 2 h_j - 2))
((u - 2 h_j) / (u - 2 h_j - 2))^{n - K}) = 1`. -/
theorem tendsto_nthPosZero_gkpLinComb_zero {u : ℝ} (hu : u < 0) {γ : ℕ → ℝ} (hγ0 : γ 0 = 1)
    {K : ℕ} (hP : ∀ l : ℕ, (charPoly γ K).eval (u - 2 * (l : ℝ)) ≠ 0) {j : ℕ}
    (hj1 : 1 ≤ j) (hjN : j ≤ posFlipCount 0 u (charPoly γ K)) :
    let h := posFlipEnum 0 u (charPoly γ K) j
    Filter.Tendsto
      (fun n ↦ nthPosZero (gkpLinComb 0 u γ K n) j /
        ((((h : ℝ) + 1) / (u - (h : ℝ))) *
          ((charPoly γ K).eval (u - 2 * (h : ℝ)) /
            (charPoly γ K).eval (u - 2 * (h : ℝ) - 2)) *
          ((u - 2 * (h : ℝ)) / (u - 2 * (h : ℝ) - 2)) ^ ((n : ℝ) - (K : ℝ))))
      Filter.atTop (nhds 1) := by
  dsimp only; have habs : |(0 : ℝ)| + u < 0 := by simpa using hu
  rcases K with _ | K'
  · exfalso; have hP0 : posFlipCount 0 u (charPoly γ 0) = 0 := by
      rw [posFlipCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro l hl; rw [mem_posFlipFinset_iff, posFlipPred_def] at hl
      simp [eval_charPoly, hγ0] at hl; norm_num at hl
    omega
  · have hP' : ∀ l : ℕ, (charPoly γ (K' + 1)).eval (u + 0 - 2 * (l : ℝ)) ≠ 0 := by simpa using hP
    let h_j := posFlipEnum 0 u (charPoly γ (K' + 1)) j
    rw [Metric.tendsto_nhds]; intro ε hε
    refine (eventually_gkpLinComb_zero_data habs hγ0 (by omega : 1 ≤ K' + 1) hP' 0
      (half_pos hε)).mono fun n ⟨_, _, hnth, _, _⟩ ↦ ?_
    have hmem := hnth j (Finset.mem_Icc.mpr ⟨hj1, hjN⟩)
    rw [asympIntervalJ_def, Set.mem_ofPred_eq] at hmem
    have hcf := linComb_center_formula habs hP' h_j n
    dsimp only [h_j] at hcf ⊢
    rw [Real.dist_eq]; rw [show (u + 0 : ℝ) = u by ring] at hcf
    have hcf' : -(linCombF 0 u γ (K' + 1) (posFlipEnum 0 u (charPoly γ (K' + 1)) j + 1 - 1) /
        linCombF 0 u γ (K' + 1) (posFlipEnum 0 u (charPoly γ (K' + 1)) j + 1)) *
        (linCombG 0 u (posFlipEnum 0 u (charPoly γ (K' + 1)) j + 1 - 1) /
          linCombG 0 u (posFlipEnum 0 u (charPoly γ (K' + 1)) j + 1)) ^
          ((n : ℝ) - (((K' + 1 : ℕ) : ℤ) : ℝ)) =
        (((posFlipEnum 0 u (charPoly γ (K' + 1)) j : ℝ) + 1) /
          (u - (posFlipEnum 0 u (charPoly γ (K' + 1)) j : ℝ))) *
          ((charPoly γ (K' + 1)).eval
            (u - 2 * (posFlipEnum 0 u (charPoly γ (K' + 1)) j : ℝ)) /
            (charPoly γ (K' + 1)).eval
              (u - 2 * (posFlipEnum 0 u (charPoly γ (K' + 1)) j : ℝ) - 2)) *
          ((u - 2 * (posFlipEnum 0 u (charPoly γ (K' + 1)) j : ℝ)) /
            (u - 2 * (posFlipEnum 0 u (charPoly γ (K' + 1)) j : ℝ) - 2)) ^
            ((n : ℝ) - ((K' + 1 : ℕ) : ℝ)) := by
      simpa using hcf
    rw [hcf'] at hmem; linarith [half_lt_self hε]

/-- **Theorem 6.2** (`\label{onl3}`, negative zero asymptotics `\eqref{asis4}` and simplicity):
under `|v| + u < 0`, `\gamma_0 = 1`, and `P(u + v - 2l) ≠ 0` for all `l : ℕ`, for every `j ≥ 1`,
eventually the `j` rightmost negative zeros of `q_n^{v, u}` are simple and the `j`-th rightmost
negative zero `\zeta_{n, j}` satisfies
`lim_{n → ∞} \zeta_{n, j} / (((g_j + 1) / (u - g_j)) (P(u + v - 2 g_j) / P(u + v - 2 g_j - 2))
((u + v - 2 g_j) / (u + v - 2 g_j - 2))^{n - K}) = 1`. -/
theorem tendsto_rightmostNegZero_gkpLinComb {v u : ℝ} (h : |v| + u < 0) {γ : ℕ → ℝ}
    (hγ0 : γ 0 = 1) {K : ℕ}
    (hP : ∀ l : ℕ, (charPoly γ K).eval (u + v - 2 * (l : ℝ)) ≠ 0) {j : ℕ} (hj : 1 ≤ j) :
    let g := posNonFlipEnum v u (charPoly γ K) j
    (∀ᶠ n : ℕ in Filter.atTop,
      j ≤ ((realZeroSet (gkpLinComb v u γ K n)).filter (fun x ↦ x < 0)).card ∧
      ∀ r ∈ Finset.Icc 1 j,
        (gkpLinComb v u γ K n).rootMultiplicity (rightmostNegZero (gkpLinComb v u γ K n) r) = 1) ∧
    Filter.Tendsto
      (fun n ↦ rightmostNegZero (gkpLinComb v u γ K n) j /
        ((((g : ℝ) + 1) / (u - (g : ℝ))) *
          ((charPoly γ K).eval (u + v - 2 * (g : ℝ)) /
            (charPoly γ K).eval (u + v - 2 * (g : ℝ) - 2)) *
          ((u + v - 2 * (g : ℝ)) / (u + v - 2 * (g : ℝ) - 2)) ^ ((n : ℝ) - (K : ℝ))))
      Filter.atTop (nhds 1) := by
  dsimp only
  rcases K with _ | K'
  · have hg_eq : ∀ r ≥ 1, posNonFlipEnum v u (charPoly γ 0) r = r - 1 := fun r hr ↦ by
      have hP0 : ∀ l : ℕ, ¬ posFlipPred v u (charPoly γ 0) l := fun l hl ↦ by
        rw [posFlipPred_def, eval_charPoly, eval_charPoly] at hl; simp [hγ0] at hl; norm_num at hl
      rw [posNonFlipEnum_def, ite_eq_left_iff.mpr (fun hnot ↦ absurd hr hnot)]
      have hfun : (fun l : ℕ ↦ ¬ posFlipPred v u (charPoly γ 0) l) = fun _ ↦ True :=
        funext fun l ↦ propext ⟨fun _ ↦ trivial, fun _ ↦ hP0 l⟩
      simp [hfun]
    have hfilt_eq : ∀ n ≥ j, (realZeroSet (shiftedGkpSeq v u n)).filter (fun x ↦ x < 0) =
        realZeroSet (shiftedGkpSeq v u n) := fun n hn ↦
      Finset.filter_true_of_mem fun x hx ↦
        ((shiftedGkpSeq_allRealSimpleZeros_Ioo h (le_trans hj hn)).2.2 x hx).2
    refine ⟨(Filter.eventually_ge_atTop j).mono fun n hn ↦ ?_, ?_⟩
    · have hq_eq : gkpLinComb v u γ 0 n = shiftedGkpSeq v u n := by simp [gkpLinComb_def, hγ0]
      obtain ⟨⟨_, _, hnodup⟩, hcard, _⟩ :=
        shiftedGkpSeq_allRealSimpleZeros_Ioo h (le_trans hj hn)
      rw [hq_eq]; simp only [hfilt_eq n hn, hcard]
      refine ⟨hn, fun r hr ↦ ?_⟩
      have hr_b := Finset.mem_Icc.mp hr
      have hrn : r ≤ n := le_trans hr_b.2 hn
      have hcond :
          1 ≤ r ∧ r ≤ ((realZeroSet (shiftedGkpSeq v u n)).filter (fun x ↦ x < 0)).card := by
        simp only [hfilt_eq n hn, hcard]; exact ⟨hr_b.1, hrn⟩
      rw [rightmostNegZero_def]; split_ifs
      have hmem := (Finset.mem_filter.mp (orderEmbOfFin_mem
        ((realZeroSet (shiftedGkpSeq v u n)).filter (fun x ↦ x < 0)) rfl
        ⟨((realZeroSet (shiftedGkpSeq v u n)).filter (fun x ↦ x < 0)).card - r, by omega⟩)).1
      rw [← Polynomial.count_roots]
      exact Multiset.nodup_iff_count_eq_one.mp hnodup _
        (Multiset.mem_toFinset.mp (realZeroSet_def (shiftedGkpSeq v u n) ▸ hmem))
    · refine Filter.Tendsto.congr' ?_ (tendsto_rightmostZero_shiftedGkpSeq h hj)
      filter_upwards [Filter.eventually_ge_atTop j] with n hn
      have hq_eq : gkpLinComb v u γ 0 n = shiftedGkpSeq v u n := by simp [gkpLinComb_def, hγ0]
      have hrm : rightmostNegZero (gkpLinComb v u γ 0 n) j = rightmostZero (shiftedGkpSeq v u n) j
        := by
        rw [hq_eq, rightmostNegZero_def, rightmostZero_def]
        simp only [hfilt_eq n hn]
        rfl
      rw [hrm, hg_eq j hj, eval_charPoly, eval_charPoly]
      simp [hγ0, Nat.cast_sub hj, Real.rpow_natCast]
      congr 1; ring
  · refine ⟨(eventually_gkpLinComb_zero_data h hγ0 (by omega : 1 ≤ K' + 1) hP j
      zero_lt_one).mono fun _ ⟨_, _, _, hcard, hrm⟩ ↦ ⟨hcard, fun r hr ↦ (hrm r hr).2⟩, ?_⟩
    let g_j := posNonFlipEnum v u (charPoly γ (K' + 1)) j
    rw [Metric.tendsto_nhds]; intro ε hε
    refine (eventually_gkpLinComb_zero_data h hγ0 (by omega : 1 ≤ K' + 1) hP j
      (half_pos hε)).mono fun n ⟨_, _, _, _, hrm⟩ ↦ ?_
    have hmem := (hrm j (Finset.mem_Icc.mpr ⟨hj, le_rfl⟩)).1
    rw [asympIntervalJ_def, Set.mem_ofPred_eq] at hmem
    have hcf := linComb_center_formula h hP g_j n
    dsimp only [g_j] at hcf ⊢
    rw [Real.dist_eq]
    have hcf' : -(linCombF v u γ (K' + 1) (posNonFlipEnum v u (charPoly γ (K' + 1)) j + 1 - 1) /
        linCombF v u γ (K' + 1) (posNonFlipEnum v u (charPoly γ (K' + 1)) j + 1)) *
        (linCombG v u (posNonFlipEnum v u (charPoly γ (K' + 1)) j + 1 - 1) /
          linCombG v u (posNonFlipEnum v u (charPoly γ (K' + 1)) j + 1)) ^
          ((n : ℝ) - (((K' + 1 : ℕ) : ℤ) : ℝ)) =
        (((posNonFlipEnum v u (charPoly γ (K' + 1)) j : ℝ) + 1) /
          (u - (posNonFlipEnum v u (charPoly γ (K' + 1)) j : ℝ))) *
          ((charPoly γ (K' + 1)).eval
            (u + v - 2 * (posNonFlipEnum v u (charPoly γ (K' + 1)) j : ℝ)) /
            (charPoly γ (K' + 1)).eval
              (u + v - 2 * (posNonFlipEnum v u (charPoly γ (K' + 1)) j : ℝ) - 2)) *
          ((u + v - 2 * (posNonFlipEnum v u (charPoly γ (K' + 1)) j : ℝ)) /
            (u + v - 2 * (posNonFlipEnum v u (charPoly γ (K' + 1)) j : ℝ) - 2)) ^
            ((n : ℝ) - ((K' + 1 : ℕ) : ℝ)) := by
      simpa using hcf
    rw [hcf'] at hmem; linarith [half_lt_self hε]

/-- **Theorem 6.2** (`\label{onl3}`, negative zero asymptotics `\eqref{asis4}` at `v = 0`):
specialization of `tendsto_rightmostNegZero_gkpLinComb` at `v = 0`. -/
theorem tendsto_rightmostNegZero_gkpLinComb_zero {u : ℝ} (hu : u < 0) {γ : ℕ → ℝ} (hγ0 : γ 0 = 1)
    {K : ℕ} (hP : ∀ l : ℕ, (charPoly γ K).eval (u - 2 * (l : ℝ)) ≠ 0) {j : ℕ} (hj : 1 ≤ j) :
    let g := posNonFlipEnum 0 u (charPoly γ K) j
    (∀ᶠ n : ℕ in Filter.atTop,
      j ≤ ((realZeroSet (gkpLinComb 0 u γ K n)).filter (fun x ↦ x < 0)).card ∧
      ∀ r ∈ Finset.Icc 1 j,
        (gkpLinComb 0 u γ K n).rootMultiplicity (rightmostNegZero (gkpLinComb 0 u γ K n) r) = 1) ∧
    Filter.Tendsto
      (fun n ↦ rightmostNegZero (gkpLinComb 0 u γ K n) j /
        ((((g : ℝ) + 1) / (u - (g : ℝ))) *
          ((charPoly γ K).eval (u - 2 * (g : ℝ)) /
            (charPoly γ K).eval (u - 2 * (g : ℝ) - 2)) *
          ((u - 2 * (g : ℝ)) / (u - 2 * (g : ℝ) - 2)) ^ ((n : ℝ) - (K : ℝ))))
      Filter.atTop (nhds 1) := by
  simpa using tendsto_rightmostNegZero_gkpLinComb (v := 0) (by simpa using hu) hγ0
    (by simpa using hP) hj

/-- **Corollary 6.3** (`\label{umv}`, counts and simplicity in `(0, +∞)` and `(-∞, -1)`): assume
`|v| + u < 0`, `\gamma_0 = 1`, and `P(u + v - 2l) ≠ 0` and `P(-u + v + 2l) ≠ 0` for all `l : ℕ`.
Then for sufficiently large `n`, `q_n^{v, u}` has `N^+` simple strictly positive zeros and
`negFlipCount (-v) u P` simple zeros in `(-∞, -1)` (which equals `N^-` when `v = 0`). -/
theorem gkpLinComb_eventually_pos_and_lt_neg_one_zeros_simple {v u : ℝ} (h : |v| + u < 0)
    {γ : ℕ → ℝ} (hγ0 : γ 0 = 1) {K : ℕ}
    (hP : ∀ l : ℕ, (charPoly γ K).eval (u + v - 2 * (l : ℝ)) ≠ 0 ∧
      (charPoly γ K).eval (-u + v + 2 * (l : ℝ)) ≠ 0) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let q := gkpLinComb v u γ K n
      let P := charPoly γ K
      ((realZeroSet q).filter (fun x ↦ 0 < x)).card = posFlipCount v u P ∧
      (∀ x ∈ (realZeroSet q).filter (fun x ↦ 0 < x), q.rootMultiplicity x = 1) ∧
      ((realZeroSet q).filter (fun x ↦ x < -1)).card = negFlipCount (-v) u P ∧
      (∀ x ∈ (realZeroSet q).filter (fun x ↦ x < -1), q.rootMultiplicity x = 1) := by
  let γ' : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * γ j
  have hγ'0 : γ' 0 = 1 := by simp [γ', hγ0]
  have hv' : |-v| + u < 0 := by simpa using h
  have hP' : ∀ l : ℕ, (charPoly γ' K).eval (u + -v - 2 * (l : ℝ)) ≠ 0 := fun l ↦ by
    rw [eval_charPoly]
    have hsum : (∑ j ∈ range (K + 1), γ' j * (u + -v - 2 * (l : ℝ)) ^ (K - j)) =
        (-1 : ℝ) ^ K * (charPoly γ K).eval (-u + v + 2 * (l : ℝ)) := by
      rw [eval_charPoly, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (K - j) = (-1 : ℝ) ^ K := by
        rw [← pow_add, Nat.add_sub_of_le hjK]
      have hneg_term : (u + -v - 2 * (l : ℝ)) ^ (K - j) =
          (-1 : ℝ) ^ (K - j) * (-u + v + 2 * (l : ℝ)) ^ (K - j) := by
        rw [show u + -v - 2 * (l : ℝ) = -(-u + v + 2 * (l : ℝ)) by ring, neg_pow]
      dsimp only [γ']; rw [hneg_term]
      linear_combination γ j * (-u + v + 2 * (l : ℝ)) ^ (K - j) * hpow
    rw [hsum]; exact mul_ne_zero (pow_ne_zero K (by norm_num)) (hP l).2
  refine ((eventually_pos_zeros_simple_general h hγ0 (fun l ↦ (hP l).1)).and
    ((eventually_pos_zeros_simple_general hv' hγ'0 hP').and (Filter.eventually_ge_atTop K))).mono
    fun n ⟨⟨hpos_c, hpos_s⟩, ⟨hneg_c, hneg_s⟩, hnK⟩ ↦ ?_
  have hq_ne : gkpLinComb v u γ K n ≠ 0 :=
    gkpLinComb_ne_zero_of_abs_add_lt h (by rw [hγ0]; exact one_ne_zero) hnK
  have hqt_ne : gkpLinComb (-v) u γ' K n ≠ 0 :=
    gkpLinComb_ne_zero_of_abs_add_lt hv' (by rw [hγ'0]; exact one_ne_zero) hnK
  have hinv : ∀ p : ℝ[X], (p.comp (-1 - X)).comp (-1 - X) = p := fun p ↦ by
    rw [comp_assoc]; convert comp_X using 2; ext; simp
  refine ⟨hpos_c, hpos_s, ?_, ?_⟩
  · have himg : (realZeroSet (gkpLinComb v u γ K n)).filter (fun x ↦ x < -1) =
        ((realZeroSet (gkpLinComb (-v) u γ' K n)).filter (fun x ↦ 0 < x)).image
          (fun y ↦ -1 - y) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_image, mem_realZeroSet_iff hq_ne,
        mem_realZeroSet_iff hqt_ne, eval_gkpLinComb_reflection v u γ hnK]
      refine ⟨fun ⟨hx0, hxlt⟩ ↦ ⟨-1 - x, ⟨(mul_eq_zero.mp hx0).resolve_left
        (pow_ne_zero n (by norm_num)), by linarith⟩, by ring⟩, ?_⟩
      rintro ⟨y, ⟨hy0, hypos⟩, rfl⟩
      dsimp only [γ'] at hy0
      exact ⟨by simp [show -1 - (-1 - y) = y by ring, hy0], by linarith⟩
    rw [himg, Finset.card_image_of_injective _ (fun a b hab ↦ by linarith), hneg_c,
      negFlipCount_charPoly_eq_posFlipCount_alt]
  · intro x hx; obtain ⟨hx0, hxlt⟩ := Finset.mem_filter.mp hx
    dsimp only [γ'] at hqt_ne hneg_s
    have hy_mem : -1 - x ∈
        (realZeroSet (gkpLinComb (-v) u (fun j ↦ (-1 : ℝ) ^ j * γ j) K n)).filter (fun y ↦ 0 < y) :=
      by
      refine Finset.mem_filter.mpr ⟨(mem_realZeroSet_iff hqt_ne).mpr ?_, by linarith⟩
      have hev := eval_gkpLinComb_reflection v u γ hnK x
      rw [(mem_realZeroSet_iff hq_ne).mp hx0] at hev
      exact (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero n (by norm_num))
    rw [gkpLinComb_reflection v u γ hnK,
      rootMultiplicity_smul_ne_zero (pow_ne_zero n (by norm_num))]
    have hcomp_ne : (gkpLinComb (-v) u (fun j ↦ (-1 : ℝ) ^ j * γ j) K n).comp (-1 - X) ≠ 0 :=
      fun hz ↦ hqt_ne (by
        have h0 := congrArg (fun p : ℝ[X] ↦ p.comp (-1 - X)) hz
        rwa [hinv, zero_comp] at h0)
    refine le_antisymm ?_ ((le_rootMultiplicity_iff hcomp_ne).mpr ?_)
    · by_contra hge2; push Not at hge2
      obtain ⟨r_poly, hr_poly⟩ := dvd_trans (pow_dvd_pow _ hge2) (pow_rootMultiplicity_dvd _ x)
      have hcomp := congrArg (fun p : ℝ[X] ↦ p.comp (-1 - X)) hr_poly
      rw [hinv, mul_comp, pow_comp, sub_comp, X_comp, C_comp,
        (show (-1 - X - C x : ℝ[X]) = -(X - C (-1 - x)) by
          simp only [map_sub, map_neg, map_one]; ring),
        neg_sq] at hcomp
      have hle2 := (le_rootMultiplicity_iff hqt_ne).mpr ⟨r_poly.comp (-1 - X), hcomp⟩
      have := hneg_s (-1 - x) hy_mem; omega
    · obtain ⟨r_poly, hr_poly⟩ :=
        pow_rootMultiplicity_dvd (gkpLinComb (-v) u (fun j ↦ (-1 : ℝ) ^ j * γ j) K n) (-1 - x)
      rw [hneg_s (-1 - x) hy_mem, pow_one] at hr_poly
      refine ⟨-(r_poly.comp (-1 - X)), ?_⟩
      have hcomp := congrArg (fun p : ℝ[X] ↦ p.comp (-1 - X)) hr_poly
      rw [mul_comp, sub_comp, X_comp, C_comp,
        (show (-1 - X - C (-1 - x) : ℝ[X]) = -(X - C x) by
          simp only [map_sub, map_neg, map_one]; ring)]
        at hcomp
      rw [hcomp]; ring

/-- **Corollary 6.3** (`\label{umv}`, persistence of real simple zeros and regional interlacing):
assume `|v| + u < 0`, `P(u + v) ≠ 0`, and `P(-u + v) ≠ 0`. If `n₁ ≥ K` and
`q_{n₁}^{v, u}` has only simple real zeros, then for every `n ≥ n₁`, `q_n^{v, u}` has only
simple real zeros, its zeros in `(-1, 0)` interlace those of `q_{n+1}^{v, u}` (specifically
`q_{n+1}` interlaces `q_n` in `(-1, 0)`), its zeros in `(0, +∞)` interlace those of `q_n`
(`q_{n+1}` interlaces `q_n` in `(0, +∞)`), and the zeros of `q_n` in `(-∞, -1)` interlace those
of `q_{n+1}` in `(-∞, -1)`. -/
theorem gkpLinComb_allRealSimpleZeros_and_regional_interlaces_of_le {v u : ℝ} (h : |v| + u < 0)
    (γ : ℕ → ℝ) {K n₁ n : ℕ} (hn₁ : K ≤ n₁)
    (hP0 : (charPoly γ K).eval (u + v) ≠ 0) (hPm1 : (charPoly γ K).eval (-u + v) ≠ 0)
    (hsimple : AllRealSimpleZeros (gkpLinComb v u γ K n₁)) (hn : n₁ ≤ n) :
    AllRealSimpleZeros (gkpLinComb v u γ K n) ∧
      Interlaces {x ∈ realZeroSet (gkpLinComb v u γ K (n + 1)) | -1 < x ∧ x < 0}
        {x ∈ realZeroSet (gkpLinComb v u γ K n) | -1 < x ∧ x < 0} ∧
      Interlaces {x ∈ realZeroSet (gkpLinComb v u γ K (n + 1)) | 0 < x}
        {x ∈ realZeroSet (gkpLinComb v u γ K n) | 0 < x} ∧
      Interlaces {x ∈ realZeroSet (gkpLinComb v u γ K n) | x < -1}
        {x ∈ realZeroSet (gkpLinComb v u γ K (n + 1)) | x < -1} := by
  have huv : u + v < 0 := by have := le_abs_self v; linarith
  have huv_neg : u - v < 0 := by have := neg_le_abs v; linarith
  have hq0_ne : ∀ m ≥ K, (gkpLinComb v u γ K m).eval 0 ≠ 0 := fun m hm ↦ by
    rw [eval_gkpLinComb]
    have hterm : ∀ j ∈ range (K + 1), γ j * (shiftedGkpSeq v u (m - j)).eval 0 =
        (u + v) ^ (m - K) * (γ j * (u + v) ^ (K - j)) := fun j hj ↦ by
      have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [eval_shiftedGkpSeq_zero, show m - j = (m - K) + (K - j) by omega, pow_add]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← eval_charPoly]
    exact mul_ne_zero (pow_ne_zero _ huv.ne) hP0
  have hqm1_ne : ∀ m ≥ K, (gkpLinComb v u γ K m).eval (-1) ≠ 0 := fun m hm ↦ by
    rw [eval_gkpLinComb_reflection v u γ hm, show -1 - (-1 : ℝ) = 0 by ring, eval_gkpLinComb]
    have hterm : ∀ j ∈ range (K + 1), ((-1 : ℝ) ^ j * γ j) * (shiftedGkpSeq (-v) u (m - j)).eval 0 =
        (-1 : ℝ) ^ K * (u - v) ^ (m - K) * (γ j * (-u + v) ^ (K - j)) := fun j hj ↦ by
      have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow1 : (-1 : ℝ) ^ j = (-1 : ℝ) ^ K * (-1 : ℝ) ^ (K - j) := by
        rw [← pow_add, show K + (K - j) = j + 2 * (K - j) by omega, pow_add, pow_mul, neg_one_sq,
          one_pow, mul_one]
      have hpow2 : (-1 : ℝ) ^ (K - j) * (u - v) ^ (K - j) = (-u + v) ^ (K - j) := by
        rw [← mul_pow]; congr 1; ring
      rw [eval_shiftedGkpSeq_zero, show u + -v = u - v by ring,
        show m - j = (m - K) + (K - j) by omega, pow_add, hpow1]
      linear_combination (-1 : ℝ) ^ K * (u - v) ^ (m - K) * γ j * hpow2
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← eval_charPoly]
    exact mul_ne_zero (pow_ne_zero m (by norm_num))
      (mul_ne_zero (mul_ne_zero (pow_ne_zero K (by norm_num)) (pow_ne_zero _ huv_neg.ne)) hPm1)
  have hsimple_n := allRealSimpleZeros_gkpLinComb_of_le h γ hn₁ hsimple hn
  have hstep := shiftedGkpStepOp_regional_interlaces h hsimple_n
    (hqm1_ne n (le_trans hn₁ hn)) (hq0_ne n (le_trans hn₁ hn))
  rw [← gkpLinComb_succ v u γ (le_trans hn₁ hn)] at hstep
  exact ⟨hsimple_n, hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2⟩

end Theorem62AndCorollary63

end Papers.arxiv_2607_06578
