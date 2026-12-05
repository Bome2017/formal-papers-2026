module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniruddha Biswas, Jihun Hwang, Hemanta K.
   Maji, Ilya D. Shkredov, Xiuyu Ye, "Energy Estimation of the Hamming Slice and its
   Applications", arXiv:2609.08056 (v1), https://arxiv.org/abs/2609.08056. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2609_08056.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fintype
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# Tightness of the Slice Energy Bound in the Central Window

Section 7 of `arXiv:2609.08056v1`, proving Theorem 4 (`\label{thm:lower}`): for
`w_n = ⌊n / 2 + √n⌋₊` and every `n ≥ 5`, `∑_{t ≠ 0} ‖Ŝ_{w_n}(t)‖^4 ≫ n^{-3}` and
`E(S_{w_n}) - |S_{w_n}|^4 / N ≫ N^3 n^{-3}`.

## Main declarations

* `optimalWeight`, `optimalWeight_mem_weightRange`, `card_hammingSlice_optimalWeight_pos`,
  `card_hammingSlice_optimalWeight_lt_modulus`, `sum_nonzero_sliceFourier_pow_four_pos`,
  `mul_norm_sliceFourier_neg_one_pow_four_le`, `sliceExpectationChar`, `sliceFourier_neg_one_eq`.
* `binom_optimalWeight_asymp` (`\label{clm:binom-lower}`), `msbBit`, `truncatedFrac`,
  `sliceExpectationTruncated`, `first_u_approx` (`\label{clm:first-u}`), `biasProb`,
  `iidTruncatedExpectation`, `idealProduct`, `iidTruncatedExpectation_eq_idealProduct`,
  `iid_u_approx` (`\label{clm:iid-u}`), `idealProduct_lower_bound` (`\label{clm:ideal-est}`),
  `hypergeom_expectation_lower` (`\label{clm:hypergeom-lower}`), `nonzero_fourth_moment_lower`,
  `excess_addEnergy_lower` (`\label{thm:lower}`).

## Source correspondence

* `intro.tex` (`\label{thm:lower}`, lines 135--145) and
  `lower.tex` (`\label{sec:lower}`, lines 1--269): Parseval
  positivity and `-2^j` orbit reduction (lines 4--39), Claims 7.1--7.5 (`\label{clm:binom-lower}`,
  `\label{clm:hypergeom-lower}`, `\label{clm:first-u}`, `\label{clm:iid-u}`,
  `\label{clm:ideal-est}`), and Theorem 4 (`\label{thm:lower}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_08056

open scoped Nat

/-! ### 1. Shifted-central weight, Parseval positivity, and `-2^j` orbit reduction -/

/-- The shifted-central Hamming weight `w_n = ⌊n / 2 + √n⌋₊` (`intro.tex` line 136). -/
noncomputable def optimalWeight (n : ℕ) : ℕ := ⌊(n : ℝ) / 2 + Real.sqrt n⌋₊
theorem optimalWeight_def (n : ℕ) : optimalWeight n = ⌊(n : ℝ) / 2 + Real.sqrt n⌋₊ := by rfl
private lemma optimalWeight_le (n : ℕ) : optimalWeight n ≤ n := by
  rw [optimalWeight_def, ← Nat.lt_succ_iff, Nat.floor_lt (by positivity)]
  have h1 : (Real.sqrt n) ^ 2 < ((n : ℝ) / 2 + 1) ^ 2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]; nlinarith
  push_cast; linarith [lt_of_pow_lt_pow_left₀ 2 (by positivity) h1]
private lemma one_le_optimalWeight {n : ℕ} (hn : 1 ≤ n) : 1 ≤ optimalWeight n := by
  rw [optimalWeight_def, Nat.one_le_floor_iff]
  linarith [Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hn : (1 : ℝ) ≤ n),
    (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
/-- For every `n ≥ 5`, `optimalWeight n` lies in `weightRange n` (`lower.tex` line 5). -/
theorem optimalWeight_mem_weightRange {n : ℕ} (hn : 5 ≤ n) :
    optimalWeight n ∈ weightRange n := by
  rw [mem_weightRange, optimalWeight_def, Nat.floor_lt (by positivity)]
  have hsq : (Real.sqrt n) ^ 2 < ((n : ℝ) / 2) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; nlinarith [show (5 : ℝ) ≤ n by exact_mod_cast hn]
  linarith [lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq]
/-- For `n ≥ 5`, `hammingSlice n (optimalWeight n)` is nonempty (`0 < |S_{w_n}|`). -/
theorem card_hammingSlice_optimalWeight_pos {n : ℕ} (hn : 5 ≤ n) :
    0 < (hammingSlice n (optimalWeight n)).card :=
  Finset.card_pos.mpr (hammingSlice_nonempty (optimalWeight_mem_weightRange hn))
/-- For `n ≥ 5`, `hammingSlice n (optimalWeight n)` is a proper subset of `residueUniv n`. -/
theorem card_hammingSlice_optimalWeight_lt_modulus {n : ℕ} (hn : 5 ≤ n) :
    (hammingSlice n (optimalWeight n)).card < modulus n := by
  have hw := optimalWeight_mem_weightRange hn; have hwn := mem_weightRange.mp hw
  have hw1 : 1 ≤ optimalWeight n := one_le_optimalWeight (by omega)
  rw [card_hammingSlice hw, modulus_def]
  have hsub : ({0, optimalWeight n, n} : Finset ℕ) ⊆ Finset.range (n + 1) := fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk; rw [Finset.mem_range]; omega
  have hsum := Finset.sum_le_sum_of_subset hsub (f := fun k ↦ n.choose k)
  rw [Nat.sum_range_choose, Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega), Finset.sum_singleton, Nat.choose_zero_right,
    Nat.choose_self] at hsum; omega

/-- By Parseval's identity, the nonzero fourth Fourier moment of `S_{w_n}` is strictly positive
for every `n ≥ 5` (`lower.tex` lines 5--9). -/
theorem sum_nonzero_sliceFourier_pow_four_pos {n : ℕ} (hn : 5 ≤ n) :
    0 < ∑ t ∈ nonzeroResidues n, ‖sliceFourier n (optimalWeight n) t‖ ^ 4 := by
  set w := optimalWeight n; have hn1 : 1 ≤ n := by omega
  have hN : (0 : ℝ) < (modulus n : ℝ) := modulus_cast_pos hn1
  have hδ0 : 0 < sliceDensity n w := by
    rw [sliceDensity_def, setDensity_def]
    exact div_pos (Nat.cast_pos.mpr (card_hammingSlice_optimalWeight_pos hn)) hN
  have hδ1 : sliceDensity n w < 1 := by
    rw [sliceDensity_def, setDensity_def, div_lt_one hN]
    exact_mod_cast card_hammingSlice_optimalWeight_lt_modulus hn
  have hp := sum_norm_setFourier_sq hn1 (hammingSlice n w)
  rw [sum_residueUniv_eq_add_sum_nonzeroResidues hn1, ← sliceDensity_def,
    ← sliceFourier_apply, sliceFourier_zero hn1 w, Complex.norm_of_nonneg hδ0.le] at hp
  have hsq_pos : 0 < ∑ t ∈ nonzeroResidues n, ‖sliceFourier n w t‖ ^ 2 := by
    simp_rw [sliceFourier_apply]; nlinarith
  obtain ⟨t, ht, htnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsq_pos.ne'
  exact lt_of_lt_of_le
    (pow_pos (norm_pos_iff.mpr fun h0 ↦ htnz (by rw [h0, norm_zero]; norm_num)) 4)
    (Finset.single_le_sum (f := fun y ↦ ‖sliceFourier n w y‖ ^ 4) (fun _ _ ↦ by positivity) ht)

private lemma sliceFourier_neg_two_pow {n w : ℕ} (hw : w ∈ weightRange n) (j : ℕ) :
    sliceFourier n w (-(2 : ResidueRing n) ^ j) = sliceFourier n w (-1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', show -(2 * (2 : ResidueRing n) ^ j) = 2 * (-(2 : ResidueRing n) ^ j) by ring,
      sliceFourier_mul_two hw, ih]
/-- Restricting the nonzero fourth-moment sum to the `n`-element orbit `{-2^j : 0 ≤ j < n}` gives
`n * ‖Ŝ_w(-1)‖^4 ≤ ∑_{t ≠ 0} ‖Ŝ_w(t)‖^4` (`lower.tex` lines 16--28). -/
theorem mul_norm_sliceFourier_neg_one_pow_four_le {n w : ℕ} (hn : 2 ≤ n)
    (hw : w ∈ weightRange n) :
    (n : ℝ) * ‖sliceFourier n w (-1)‖ ^ 4 ≤
      ∑ t ∈ nonzeroResidues n, ‖sliceFourier n w t‖ ^ 4 := by
  have hn1 : 1 ≤ n := by omega
  have : NeZero (modulus n) := ⟨modulus_ne_zero hn1⟩
  let orb : Finset (ResidueRing n) := (Finset.range n).image (fun j ↦ -(2 : ResidueRing n) ^ j)
  have hpow_lt : ∀ j < n, 2 ^ j < modulus n := fun j hj ↦ by
    have h1 : 2 ^ j ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ≤ 2 ^ (n - 1) := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < 2) (show 1 ≤ n - 1 by omega)
    have h3 : 2 ^ n = 2 * 2 ^ (n - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ']
    rw [modulus_def]; omega
  have hsub : orb ⊆ nonzeroResidues n := fun t ht ↦ by
    rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj; rw [mem_nonzeroResidues_iff hn1, neg_ne_zero]; intro hzero
    have hv := congrArg ZMod.val hzero
    rw [show (2 : ResidueRing n) ^ j = ((2 ^ j : ℕ) : ResidueRing n) by norm_cast,
      ZMod.val_natCast_of_lt (hpow_lt j hj), ZMod.val_zero] at hv
    exact (Nat.two_pow_pos j).ne' hv
  have hinj : Set.InjOn (fun j : ℕ ↦ -(2 : ResidueRing n) ^ j) (Finset.range n) := by
    intro j hj k hk hjk; rw [Finset.mem_coe, Finset.mem_range] at hj hk
    have hv := congrArg ZMod.val (show ((2 ^ j : ℕ) : ResidueRing n) =
      ((2 ^ k : ℕ) : ResidueRing n) by simpa using neg_inj.mp hjk)
    rw [ZMod.val_natCast_of_lt (hpow_lt j hj), ZMod.val_natCast_of_lt (hpow_lt k hk)] at hv
    exact Nat.pow_right_injective (by omega) hv
  calc (n : ℝ) * ‖sliceFourier n w (-1)‖ ^ 4
      = ∑ j ∈ Finset.range n, ‖sliceFourier n w (-(2 : ResidueRing n) ^ j)‖ ^ 4 := by
        simp_rw [sliceFourier_neg_two_pow hw]; simp
    _ = ∑ t ∈ orb, ‖sliceFourier n w t‖ ^ 4 :=
        (Finset.sum_image (f := fun t ↦ ‖sliceFourier n w t‖ ^ 4) hinj).symm
    _ ≤ ∑ t ∈ nonzeroResidues n, ‖sliceFourier n w t‖ ^ 4 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity

/-- Uniform expectation `𝔼_{X ∈ S_w}[e_N(X)]` on `hammingSlice n w` (`lower.tex` lines 34--38). -/
noncomputable def sliceExpectationChar (n w : ℕ) : ℂ :=
  ((hammingSlice n w).card : ℂ)⁻¹ * ∑ x ∈ hammingSlice n w, addCharN x
theorem sliceExpectationChar_def (n w : ℕ) : sliceExpectationChar n w =
    ((hammingSlice n w).card : ℂ)⁻¹ * ∑ x ∈ hammingSlice n w, addCharN x := by rfl
/-- Factorization `Ŝ_w(-1) = (n.choose w / N) * 𝔼_{X ∈ S_w}[e_N(X)]` (`lower.tex` line 37). -/
theorem sliceFourier_neg_one_eq {n w : ℕ} (hw : w ∈ weightRange n) :
    sliceFourier n w (-1) =
      ((n.choose w : ℂ) / (modulus n : ℂ)) * sliceExpectationChar n w := by
  have hcard_ne : ((n.choose w : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (mem_weightRange.mp hw).le).ne'
  rw [sliceFourier_apply, setFourier_eq_sum (Nat.one_le_of_lt (mem_weightRange.mp hw)),
    sliceExpectationChar_def, card_hammingSlice hw]
  simp_rw [show ∀ x : ResidueRing n, -(x * (-1)) = x from fun _ ↦ by ring]
  field_simp [hcard_ne]

/-! ### 2. Claim 7.1: binomial asymptotics at `optimalWeight n` -/

private lemma central_choose_lower_sq {m : ℕ} (hm : 1 ≤ m) :
    2 ^ (4 * m) ≤ 4 * m * ((2 * m).choose m) ^ 2 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hrec := Nat.succ_mul_centralBinom_succ m
    simp only [Nat.centralBinom_eq_two_mul_choose] at hrec
    have hsq := congrArg (· ^ 2) hrec
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos m)
    rw [show 4 * (m + 1) = 4 * m + 4 by omega, pow_add]
    nlinarith [Nat.mul_le_mul_left (16 * (m + 1)) ih]
private lemma central_choose_lower {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℝ) ^ (2 * m) / (2 * Real.sqrt m) ≤ ((2 * m).choose m : ℝ) := by
  rw [div_le_iff₀ (by positivity)]
  refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) ?_
  rw [← pow_mul, show 2 * m * 2 = 4 * m by omega, mul_pow, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg m)]
  have h : ((2 : ℝ) ^ (4 * m)) ≤ 4 * (m : ℝ) * ((2 * m).choose m : ℝ) ^ 2 := by
    exact_mod_cast central_choose_lower_sq hm
  linarith
private lemma central_choose_upper_sq (m : ℕ) :
    (3 * m + 1) * ((2 * m).choose m) ^ 2 ≤ 2 ^ (4 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrec := Nat.succ_mul_centralBinom_succ m
    simp only [Nat.centralBinom_eq_two_mul_choose] at hrec
    have hsq := congrArg (· ^ 2) hrec
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (m + 1) ^ 2 by positivity)
    rw [show 4 * (m + 1) = 4 * m + 4 by omega, pow_add]
    nlinarith [Nat.mul_le_mul_left (16 * (m + 1) ^ 2) ih]
private lemma central_choose_upper_strong (m : ℕ) :
    ((2 * m).choose m : ℝ) ≤ (2 : ℝ) ^ (2 * m) / Real.sqrt (3 * (m : ℝ) + 1) := by
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, show 2 * m * 2 = 4 * m by omega]
  have h : (3 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) ^ 2 ≤ (2 : ℝ) ^ (4 * m) := by
    exact_mod_cast central_choose_upper_sq m
  linarith
private lemma choose_le_two_pow_div_sqrt {n : ℕ} (hn : 1 ≤ n) (w : ℕ) :
    (n.choose w : ℝ) ≤ (2 : ℝ) ^ n / Real.sqrt n := by
  refine (Nat.cast_le.mpr (Nat.choose_le_middle w n)).trans ?_
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [Nat.mul_div_right m (by omega : 0 < 2)]
    exact (central_choose_upper_strong m).trans (div_le_div_of_nonneg_left (by positivity)
      (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m])))
  · rw [show (2 * m + 1) / 2 = m by omega]
    have hp : (2 * m + 1).choose (m + 1) = (2 * m).choose m + (2 * m).choose (m + 1) :=
      Nat.choose_succ_succ (2 * m) m
    have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
      simpa [show 2 * m + 1 - (m + 1) = m by omega] using
        (Nat.choose_symm (show m + 1 ≤ 2 * m + 1 by omega)).symm
    have hle : (2 * m).choose (m + 1) ≤ (2 * m).choose m := by
      simpa using Nat.choose_le_middle (m + 1) (2 * m)
    calc ((2 * m + 1).choose m : ℝ) ≤ 2 * ((2 * m).choose m : ℝ) := by exact_mod_cast (by omega)
      _ ≤ (2 : ℝ) ^ (2 * m + 1) / Real.sqrt (3 * (m : ℝ) + 1) := by
          simpa [pow_succ', mul_div_assoc] using
            mul_le_mul_of_nonneg_left (central_choose_upper_strong m) (by norm_num : (0 : ℝ) ≤ 2)
      _ ≤ (2 : ℝ) ^ (2 * m + 1) / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity))
            (Real.sqrt_le_sqrt (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]))

private lemma shifted_central_choose_lower {m i : ℕ} (hm : 1 ≤ m) (hi : 4 * i ≤ m) :
    ((2 * m).choose m : ℝ) * Real.exp (-4 * (i : ℝ) ^ 2 / (m : ℝ)) ≤
      ((2 * m).choose (m + i) : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hprod : ∀ k : ℕ, 4 * k ≤ m →
      ((2 * m).choose m : ℝ) * Real.exp (-2 * (k : ℝ) * ((k : ℝ) + 1) / (m : ℝ)) ≤
        ((2 * m).choose (m + k) : ℝ) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk1; have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hrec := Nat.choose_succ_right_eq (2 * m) (m + k)
      rw [show 2 * m - (m + k) = m - k by omega] at hrec
      have hcast : ((2 * m).choose (m + (k + 1)) : ℝ) * ((m : ℝ) + (k : ℝ) + 1) =
          ((2 * m).choose (m + k) : ℝ) * ((m : ℝ) - (k : ℝ)) := by
        simpa [Nat.add_assoc, Nat.cast_sub (show k ≤ m by omega), add_assoc] using
          congrArg (Nat.cast (R := ℝ)) hrec
      set u : ℝ := 2 * ((k : ℝ) + 1) / (m : ℝ)
      have hu_half : u ≤ 1 / 2 := (div_le_iff₀ hm_pos).mpr
        (by linarith [show (4 : ℝ) * ((k : ℝ) + 1) ≤ m by exact_mod_cast hk1])
      have hexp_u : Real.exp (-2 * u) ≤ 1 - u :=
        Real.exp_log (by linarith : 0 < 1 - u) ▸ Real.exp_le_exp.mpr
          (by nlinarith [Real.neg_log_one_sub_le_add_two_mul_sq hu_half,
            show 0 ≤ u by positivity])
      have hrat : (1 - u) * ((m : ℝ) + (k : ℝ) + 1) ≤ (m : ℝ) - (k : ℝ) := by
        refine le_of_mul_le_mul_right ?_ hm_pos
        have hu_def : (1 - u) * (m : ℝ) = (m : ℝ) - 2 * ((k : ℝ) + 1) := by
          dsimp [u]; field_simp [hm_pos.ne']
        nlinarith [show (1 - u) * ((m : ℝ) + (k : ℝ) + 1) * (m : ℝ) =
          ((1 - u) * (m : ℝ)) * ((m : ℝ) + (k : ℝ) + 1) by ring]
      have hexp_c : Real.exp (-2 * (k : ℝ) * ((k : ℝ) + 1) / (m : ℝ)) * Real.exp (-2 * u) =
          Real.exp (-2 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) / (m : ℝ)) := by
        rw [← Real.exp_add]; congr 1; dsimp [u]; push_cast; field_simp [hm_pos.ne']; ring
      have hden : (0 : ℝ) < (m : ℝ) + (k : ℝ) + 1 := by positivity
      refine le_of_mul_le_mul_right ?_ hden
      calc ((2 * m).choose m : ℝ) *
            Real.exp (-2 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) / (m : ℝ)) *
            ((m : ℝ) + (k : ℝ) + 1)
          = (((2 * m).choose m : ℝ) * Real.exp (-2 * (k : ℝ) * ((k : ℝ) + 1) / (m : ℝ))) *
              (Real.exp (-2 * u) * ((m : ℝ) + (k : ℝ) + 1)) := by rw [← hexp_c]; ring
        _ ≤ ((2 * m).choose (m + k) : ℝ) * ((1 - u) * ((m : ℝ) + (k : ℝ) + 1)) :=
              mul_le_mul (ih (by omega)) (mul_le_mul_of_nonneg_right hexp_u hden.le)
                (by positivity) (by positivity)
        _ ≤ ((2 * m).choose (m + (k + 1)) : ℝ) * ((m : ℝ) + (k : ℝ) + 1) :=
              hcast.symm ▸ mul_le_mul_of_nonneg_left hrat (by positivity)
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)).trans (hprod i hi)
  rw [div_le_div_iff_of_pos_right hm_pos]
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · nlinarith [show (1 : ℝ) ≤ i from Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hi0)]

private lemma sqrt_rpow_neg_half {n : ℕ} : (Real.sqrt n)⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg n)]
private lemma binom_tail_step {n m i : ℕ} (hm33 : 33 ≤ m) (hn_le : n ≤ 2 * m + 1)
    (hm_le : 2 * m ≤ n) (hi_le : (i : ℝ) ≤ Real.sqrt n)
    (hch : (2 * m).choose (m + i) ≤ n.choose (optimalWeight n)) :
    (Real.exp (-9) / 4) * (2 : ℝ) ^ n * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (n.choose (optimalWeight n) : ℝ) := by
  have hm_r : (33 : ℝ) ≤ m := by exact_mod_cast hm33
  have hn_ub : (n : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast hn_le
  have hi2 := pow_le_pow_left₀ (by positivity) hi_le 2
  rw [Real.sq_sqrt (Nat.cast_nonneg n)] at hi2
  have hi4 : 4 * i ≤ m := by
    exact_mod_cast (show (4 : ℝ) * i ≤ m by nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
  have hexp : Real.exp (-9) ≤ Real.exp (-4 * (i : ℝ) ^ 2 / (m : ℝ)) :=
    Real.exp_le_exp.mpr ((le_div_iff₀ (by positivity : (0 : ℝ) < m)).mpr (by linarith))
  have h2pow : (2 : ℝ) ^ n ≤ 2 * (2 : ℝ) ^ (2 * m) := by
    simpa [pow_succ'] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn_le
  have hinv : (Real.sqrt n)⁻¹ ≤ (Real.sqrt m)⁻¹ := inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : m ≤ n)))
  calc (Real.exp (-9) / 4) * (2 : ℝ) ^ n * (n : ℝ) ^ (-(1 / 2 : ℝ))
      ≤ (Real.exp (-9) / 4) * (2 * (2 : ℝ) ^ (2 * m)) * (Real.sqrt m)⁻¹ := by
        rw [← sqrt_rpow_neg_half]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2pow (by positivity))
          (by positivity)).trans (mul_le_mul_of_nonneg_left hinv (by positivity))
    _ = ((2 : ℝ) ^ (2 * m) / (2 * Real.sqrt m)) * Real.exp (-9) := by ring
    _ ≤ ((2 * m).choose m : ℝ) * Real.exp (-4 * (i : ℝ) ^ 2 / (m : ℝ)) :=
        mul_le_mul (central_choose_lower (by omega)) hexp (by positivity) (by positivity)
    _ ≤ (n.choose (optimalWeight n) : ℝ) :=
        (shifted_central_choose_lower (by omega) hi4).trans (by exact_mod_cast hch)

/-- **Claim 7.1** (`\label{clm:binom-lower}`, `lower.tex` lines 41--45, 57--102): for `n ≥ 5`,
`n.choose (optimalWeight n)` satisfies `≫ 2^n n^{-1/2}` and `≍ N n^{-1/2}`. -/
theorem binom_optimalWeight_asymp :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ, 5 ≤ n →
      c₁ * (2 : ℝ) ^ n * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (n.choose (optimalWeight n) : ℝ) ∧
      c₂ * (modulus n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (n.choose (optimalWeight n) : ℝ) ∧
      (n.choose (optimalWeight n) : ℝ) ≤ 2 * (modulus n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  let c₁ : ℝ := min (Real.exp (-9) / 4) ((1 : ℝ) / 2 ^ 66)
  have hc₁ : 0 < c₁ := by positivity
  refine ⟨c₁, hc₁, c₁, hc₁, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hupper : (n.choose (optimalWeight n) : ℝ) ≤
      2 * (modulus n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
    calc (n.choose (optimalWeight n) : ℝ)
        ≤ (2 : ℝ) ^ n * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          simpa [div_eq_mul_inv, sqrt_rpow_neg_half] using choose_le_two_pow_div_sqrt hn1 _
      _ ≤ ((8 / 7 : ℝ) * (modulus n : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (two_pow_le_eight_div_seven_mul_modulus (by omega))
            (by positivity)
      _ ≤ 2 * (modulus n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          linarith [show (0 : ℝ) ≤ (modulus n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) by positivity]
  have hlower : c₁ * (2 : ℝ) ^ n * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (n.choose (optimalWeight n) : ℝ) := by
    by_cases hn67 : n < 67
    · have hw := mem_weightRange.mp (optimalWeight_mem_weightRange hn)
      have h1 : (1 : ℝ) ≤ (n.choose (optimalWeight n) : ℝ) :=
        Nat.one_le_cast.mpr (Nat.choose_pos hw.le)
      have hpow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ 66 := pow_le_pow_right₀ (by norm_num) (by omega)
      have hrpow := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1 : (1 : ℝ) ≤ n)
        (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      exact (mul_le_mul (mul_le_mul (min_le_right _ _) hpow (by positivity) (by positivity))
        hrpow (by positivity) (by positivity)).trans (by linarith)
    · push Not at hn67
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) (by positivity)).trans ?_
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · set i := ⌊Real.sqrt ((2 * m : ℕ) : ℝ)⌋₊
        have hw_eq : optimalWeight (2 * m) = m + i := by
          rw [optimalWeight_def, show ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) by push_cast; ring,
            add_comm (m : ℝ), Nat.floor_add_natCast (Real.sqrt_nonneg _), add_comm]
        exact binom_tail_step (i := i) (by omega) (by omega) le_rfl
          (Nat.floor_le (Real.sqrt_nonneg _)) (by rw [hw_eq])
      · have hs1 : (1 : ℝ) ≤ Real.sqrt ((2 * m + 1 : ℕ) : ℝ) :=
          Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ 2 * m + 1))
        set i := ⌊Real.sqrt ((2 * m + 1 : ℕ) : ℝ) - 1 / 2⌋₊
        have hw_eq : optimalWeight (2 * m + 1) = m + 1 + i := by
          rw [optimalWeight_def,
            show ((2 * m + 1 : ℕ) : ℝ) / 2 + Real.sqrt ((2 * m + 1 : ℕ) : ℝ) =
              (Real.sqrt ((2 * m + 1 : ℕ) : ℝ) - 1 / 2) + ((m + 1 : ℕ) : ℝ) by push_cast; ring,
            Nat.floor_add_natCast (by linarith), add_comm]
        refine binom_tail_step (i := i) (by omega) le_rfl (by omega)
          ((Nat.floor_le (by linarith)).trans (by linarith)) ?_
        rw [hw_eq, show m + 1 + i = (m + i) + 1 by omega, Nat.choose_succ_succ]
        exact Nat.le_add_right _ _
  exact ⟨hlower, (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (modulus_cast_lt_two_pow n).le hc₁.le)
    (by positivity)).trans hlower, hupper⟩

/-! ### 3. Truncated MSB expansion and Claims 7.3, 7.4, 7.5, and 7.2 -/

/-- The `j`-th most significant bit `X_j ∈ {0, 1}` (`1 ≤ j ≤ n`) of `x.val` (`lower.tex` 110). -/
def msbBit (n : ℕ) (x : ResidueRing n) (j : ℕ) : ℕ := if x.val.testBit (n - j) then 1 else 0
theorem msbBit_def (n : ℕ) (x : ResidueRing n) (j : ℕ) :
    msbBit n x j = if x.val.testBit (n - j) then 1 else 0 := by rfl
/-- The `u`-bit binary fraction `θ_u(x) = ∑_{j=1}^u X_j 2^{-j}` (`lower.tex` line 116). -/
noncomputable def truncatedFrac (n u : ℕ) (x : ResidueRing n) : ℝ :=
  ∑ j ∈ Finset.Icc 1 u, (msbBit n x j : ℝ) * (2 : ℝ) ^ (-(j : ℤ))
theorem truncatedFrac_def (n u : ℕ) (x : ResidueRing n) :
    truncatedFrac n u x =
      ∑ j ∈ Finset.Icc 1 u, (msbBit n x j : ℝ) * (2 : ℝ) ^ (-(j : ℤ)) := by rfl
/-- Uniform slice expectation `𝔼_{X ∈ S_w}[exp(2π i θ_u(X))]` (`lower.tex` line 122). -/
noncomputable def sliceExpectationTruncated (n w u : ℕ) : ℂ :=
  ((hammingSlice n w).card : ℂ)⁻¹ *
    ∑ x ∈ hammingSlice n w, Complex.exp (2 * Real.pi * Complex.I * (truncatedFrac n u x : ℂ))
theorem sliceExpectationTruncated_def (n w u : ℕ) : sliceExpectationTruncated n w u =
    ((hammingSlice n w).card : ℂ)⁻¹ *
      ∑ x ∈ hammingSlice n w,
        Complex.exp (2 * Real.pi * Complex.I * (truncatedFrac n u x : ℂ)) := by rfl

private lemma msbBit_eq_div_mod {n j : ℕ} (x : ResidueRing n) :
    msbBit n x j = (x.val / 2 ^ (n - j)) % 2 := by
  have htb : x.val.testBit (n - j) = decide ((x.val / 2 ^ (n - j)) % 2 = 1) := by
    rw [← Nat.testBit_zero, Nat.testBit_div_two_pow, zero_add]
  rw [msbBit_def, htb]
  have := Nat.mod_lt (x.val / 2 ^ (n - j)) (by omega : 0 < 2)
  by_cases h : (x.val / 2 ^ (n - j)) % 2 = 1 <;> [simp [h]; (simp [h]; omega)]
private lemma truncatedFrac_eq_div {n u : ℕ} (hn : 1 ≤ n) (hu1 : 1 ≤ u) (hun : u ≤ n)
    (x : ResidueRing n) :
    truncatedFrac n u x = ((x.val / 2 ^ (n - u) : ℕ) : ℝ) / (2 : ℝ) ^ u := by
  have : NeZero (modulus n) := ⟨modulus_ne_zero hn⟩
  induction u, hu1 using Nat.le_induction with
  | base =>
    have hlt : x.val / 2 ^ (n - 1) < 2 := Nat.div_lt_of_lt_mul (by
      simpa [← pow_succ, Nat.sub_add_cancel hn] using
        lt_trans (ZMod.val_lt x) (modulus_lt_two_pow n))
    rw [truncatedFrac_def, Finset.Icc_self, Finset.sum_singleton, msbBit_eq_div_mod x,
      Nat.mod_eq_of_lt hlt, pow_one]; norm_num; ring
  | succ u hu1 ih =>
    have hins : Finset.Icc 1 (u + 1) = insert (u + 1) (Finset.Icc 1 u) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [truncatedFrac_def, hins, Finset.sum_insert (by simp), ← truncatedFrac_def, ih (by omega)]
    set q := x.val / 2 ^ (n - (u + 1))
    have hq_div : x.val / 2 ^ (n - u) = q / 2 := by
      rw [show 2 ^ (n - u) = 2 ^ (n - (u + 1)) * 2 by
        rw [← pow_succ, show n - (u + 1) + 1 = n - u by omega], ← Nat.div_div_eq_div_mul]
    have hq_eq : (q : ℝ) = 2 * ((q / 2 : ℕ) : ℝ) + (msbBit n x (u + 1) : ℝ) := by
      exact_mod_cast (msbBit_eq_div_mod x ▸ (Nat.div_add_mod q 2).symm)
    rw [hq_div, hq_eq, zpow_neg, zpow_natCast, pow_succ]
    field_simp [pow_ne_zero u (by norm_num : (2 : ℝ) ≠ 0)]; ring
private lemma val_div_modulus_sub_truncatedFrac_bounds {n u : ℕ} (hn : 1 ≤ n) (hu1 : 1 ≤ u)
    (hun : u ≤ n) (x : ResidueRing n) :
    0 ≤ (x.val : ℝ) / (modulus n : ℝ) - truncatedFrac n u x ∧
      (x.val : ℝ) / (modulus n : ℝ) - truncatedFrac n u x ≤ (2 : ℝ) ^ (-(u : ℤ)) := by
  have : NeZero (modulus n) := ⟨modulus_ne_zero hn⟩
  have hN : (0 : ℝ) < (modulus n : ℝ) := modulus_cast_pos hn
  have h2u : (0 : ℝ) < (2 : ℝ) ^ u := by positivity
  set A := x.val / 2 ^ (n - u); set B := x.val % 2 ^ (n - u)
  have hx_decomp : x.val = A * 2 ^ (n - u) + B := (Nat.div_add_mod' x.val (2 ^ (n - u))).symm
  have hpow_split : 2 ^ (n - u) * 2 ^ u = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel hun]
  have hA_lt : A < 2 ^ u := Nat.div_lt_of_lt_mul
    (hpow_split.symm ▸ lt_trans (ZMod.val_lt x) (modulus_lt_two_pow n))
  have hB_lt : B < 2 ^ (n - u) := Nat.mod_lt _ (Nat.two_pow_pos (n - u))
  have hlow_nat : A * modulus n ≤ x.val * 2 ^ u :=
    (Nat.mul_le_mul_left A (modulus_lt_two_pow n).le).trans
      (by rw [← hpow_split, ← Nat.mul_assoc]; exact hx_decomp ▸
        Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have hhigh_nat : x.val * 2 ^ u ≤ (A + 1) * modulus n := by
    have h2 : (B + 1) * 2 ^ u ≤ 2 ^ n := hpow_split ▸ Nat.mul_le_mul_right (2 ^ u) hB_lt
    have h1pow := Nat.one_le_pow n 2 (by omega)
    have hBA : B * 2 ^ u + A ≤ modulus n := by rw [Nat.add_one_mul] at h2; rw [modulus_def]; omega
    calc x.val * 2 ^ u = A * (modulus n + 1) + B * 2 ^ u := by
          rw [hx_decomp, add_mul, mul_assoc, hpow_split, modulus_def, Nat.sub_add_cancel h1pow]
      _ ≤ (A + 1) * modulus n := by linarith
  rw [truncatedFrac_eq_div hn hu1 hun x, zpow_neg, zpow_natCast]
  refine ⟨sub_nonneg.mpr ((div_le_div_iff₀ h2u hN).mpr (by exact_mod_cast hlow_nat)), ?_⟩
  have hcast : (x.val : ℝ) / (modulus n : ℝ) ≤ ((A : ℝ) + 1) / (2 : ℝ) ^ u :=
    (div_le_div_iff₀ hN h2u).mpr (by exact_mod_cast hhigh_nat)
  rw [add_div, one_div] at hcast; linarith
private lemma norm_exp_two_pi_I_sub_le (a b : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (a : ℂ)) -
        Complex.exp (2 * Real.pi * Complex.I * (b : ℂ))‖ ≤ 2 * Real.pi * |a - b| := by
  have hfac : Complex.exp (2 * Real.pi * Complex.I * (a : ℂ)) -
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ)) =
      Complex.exp (((2 * Real.pi * b : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((2 * Real.pi * (a - b) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 1 <;> congr 1 <;> (push_cast; ring)
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq
    (by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)])

/-- **Claim 7.3** (`\label{clm:first-u}`, `lower.tex` lines 120--124, 167--182): replacing `X / N`
by `θ_u(X)` changes `𝔼_{X ∈ S_{w_n}}[e_N(X)]` by at most `2π * 2^{-u}`. -/
theorem first_u_approx {n u : ℕ} (hn : 5 ≤ n) (hu1 : 1 ≤ u) (hun : u ≤ n) :
    ‖sliceExpectationChar n (optimalWeight n) -
        sliceExpectationTruncated n (optimalWeight n) u‖ ≤
      2 * Real.pi * (2 : ℝ) ^ (-(u : ℤ)) := by
  set w := optimalWeight n
  have hc_pos : (0 : ℝ) < ((hammingSlice n w).card : ℝ) :=
    Nat.cast_pos.mpr (card_hammingSlice_optimalWeight_pos hn)
  rw [sliceExpectationChar_def, sliceExpectationTruncated_def, ← mul_sub,
    ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  have hterm : ∀ x ∈ hammingSlice n w,
      ‖addCharN x - Complex.exp (2 * Real.pi * Complex.I * (truncatedFrac n u x : ℂ))‖ ≤
        2 * Real.pi * (2 : ℝ) ^ (-(u : ℤ)) := fun x _ ↦ by
    have hb := val_div_modulus_sub_truncatedFrac_bounds (by omega) hu1 hun x
    rw [addCharN_def, show 2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (modulus n : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (((x.val : ℝ) / (modulus n : ℝ) : ℝ) : ℂ) by
        push_cast; rw [mul_div_assoc]]
    exact (norm_exp_two_pi_I_sub_le _ _).trans
      (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg hb.1]; exact hb.2) (by positivity))
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm))
    (by positivity)).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hc_pos.ne'])

/-- Independent-bit Bernoulli bias `p_n = w_n / n` (`lower.tex` line 127). -/
noncomputable def biasProb (n : ℕ) : ℝ := (optimalWeight n : ℝ) / (n : ℝ)
theorem biasProb_def (n : ℕ) : biasProb n = (optimalWeight n : ℝ) / (n : ℝ) := by rfl
/-- Sampling-with-replacement truncated expectation `𝔼[exp(2π i · 0.Y_1 ... Y_u)]` (`lower.tex`
lines 127--128, 192--195). -/
noncomputable def iidTruncatedExpectation (n u : ℕ) : ℂ :=
  ((n ^ u : ℕ) : ℂ)⁻¹ * ∑ f : Fin u → Fin n, Complex.exp (2 * Real.pi * Complex.I *
    (∑ j : Fin u, (if (f j).val < optimalWeight n then (1 : ℝ) else 0) *
      (2 : ℝ) ^ (-((j.val + 1 : ℕ) : ℤ)) : ℂ))
theorem iidTruncatedExpectation_def (n u : ℕ) :
    iidTruncatedExpectation n u = ((n ^ u : ℕ) : ℂ)⁻¹ * ∑ f : Fin u → Fin n,
      Complex.exp (2 * Real.pi * Complex.I *
        (∑ j : Fin u, (if (f j).val < optimalWeight n then (1 : ℝ) else 0) *
          (2 : ℝ) ^ (-((j.val + 1 : ℕ) : ℤ)) : ℂ)) := by rfl
/-- Ideal factored Fourier product `P(u) = ∏_{j=1}^u ((1 - p_n) + p_n exp(2π i / 2^j))`
(`lower.tex` line 140). -/
noncomputable def idealProduct (n u : ℕ) : ℂ :=
  ∏ j ∈ Finset.Icc 1 u, (((1 - biasProb n : ℝ) : ℂ) +
    (biasProb n : ℂ) * Complex.exp (2 * Real.pi * Complex.I / (2 : ℂ) ^ j))
theorem idealProduct_def (n u : ℕ) : idealProduct n u = ∏ j ∈ Finset.Icc 1 u,
    (((1 - biasProb n : ℝ) : ℂ) +
      (biasProb n : ℂ) * Complex.exp (2 * Real.pi * Complex.I / (2 : ℂ) ^ j)) := by rfl

private lemma card_fin_lt {n w : ℕ} (hw : w ≤ n) :
    (Finset.univ.filter (fun k : Fin n ↦ k.val < w)).card = w := by
  conv_rhs => rw [← Finset.card_range w]
  exact Finset.card_bij (fun k _ ↦ k.val)
    (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hw⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)

/-- Independence factorization `𝔼[exp(2π i · 0.Y_1 ... Y_u)] = P(u)` (`lower.tex` 138--140). -/
theorem iidTruncatedExpectation_eq_idealProduct {n u : ℕ} (hn : 1 ≤ n) :
    iidTruncatedExpectation n u = idealProduct n u := by
  have hw_le : optimalWeight n ≤ n := optimalWeight_le n
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [iidTruncatedExpectation_def]; simp_rw [Finset.mul_sum, Complex.exp_sum]
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (j : Fin u) (k : Fin n) ↦
    Complex.exp (2 * Real.pi * Complex.I *
      (Complex.ofReal (if k.val < optimalWeight n then (1 : ℝ) else 0) *
        Complex.ofReal 2 ^ (-((j.val + 1 : ℕ) : ℤ))))),
    show ((n ^ u : ℕ) : ℂ)⁻¹ = ∏ _j : Fin u, (n : ℂ)⁻¹ by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, Nat.cast_pow],
    ← Finset.prod_mul_distrib, idealProduct_def]
  refine Finset.prod_bij (fun (j : Fin u) _ ↦ j.val + 1)
    (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun m hm ↦ ⟨⟨m - 1, by rw [Finset.mem_Icc] at hm; omega⟩, Finset.mem_univ _,
      by dsimp; rw [Finset.mem_Icc] at hm; omega⟩) (fun j _ ↦ ?_)
  set S₁ : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ k.val < optimalWeight n)
  set S₀ : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ ¬ k.val < optimalWeight n)
  have hc1 : S₁.card = optimalWeight n := card_fin_lt hw_le
  have hc0 : S₀.card = n - optimalWeight n := by
    have hp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun k : Fin n ↦ k.val < optimalWeight n)
    rw [Finset.card_univ, Fintype.card_fin] at hp; dsimp [S₁, S₀] at hc1 ⊢; omega
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
    (fun k : Fin n ↦ k.val < optimalWeight n)]
  set q : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 : ℂ) ^ (j.val + 1))
  have hs1 : ∑ k ∈ S₁, Complex.exp (2 * Real.pi * Complex.I *
      ((if k.val < optimalWeight n then (1 : ℝ) else 0) *
        (2 : ℝ) ^ (-((j.val + 1 : ℕ) : ℤ)) : ℂ)) = (optimalWeight n : ℂ) * q := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ q) (fun k hk ↦ by
      simp only [(Finset.mem_filter.mp hk).2, ↓reduceIte, Complex.ofReal_one, one_mul,
        Complex.ofReal_ofNat, zpow_neg, zpow_natCast, div_eq_mul_inv, q]),
      Finset.sum_const, hc1, nsmul_eq_mul]
  have hs0 : ∑ k ∈ S₀, Complex.exp (2 * Real.pi * Complex.I *
      ((if k.val < optimalWeight n then (1 : ℝ) else 0) *
        (2 : ℝ) ^ (-((j.val + 1 : ℕ) : ℤ)) : ℂ)) = ((n - optimalWeight n : ℕ) : ℂ) := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℂ))
      (fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2]), Finset.sum_const, hc0, nsmul_eq_mul,
      mul_one]
  rw [hs1, hs0, Nat.cast_sub hw_le, biasProb_def]; push_cast; field_simp [hn_c]; ring

private noncomputable def bitSeqPhase (u : ℕ) (b : Fin u → Bool) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((∑ j : Fin u, (if b j then (1 : ℝ) else 0) * (2 : ℝ) ^ (-((j.val + 1 : ℕ) : ℤ)) : ℝ) : ℂ))
private lemma norm_bitSeqPhase (u : ℕ) (b : Fin u → Bool) : ‖bitSeqPhase u b‖ = 1 := by
  set r : ℝ := ∑ j : Fin u, (if b j then (1 : ℝ) else 0) * (2 : ℝ) ^ (-((j.val + 1 : ℕ) : ℤ))
  rw [bitSeqPhase, show 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) =
    ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * r)
private noncomputable def embImageEquiv {n u : ℕ} (g : Fin u ↪ Fin n) :
    Fin u ≃ {x : Fin n // x ∈ Finset.univ.map g} where
  toFun j := ⟨g j, Finset.mem_map_of_mem g (Finset.mem_univ j)⟩
  invFun x := (Finset.mem_map.mp x.2).choose
  left_inv j := g.injective
    (Finset.mem_map.mp (Finset.mem_map_of_mem g (Finset.mem_univ j))).choose_spec.2
  right_inv x := Subtype.ext (Finset.mem_map.mp x.2).choose_spec.2

private lemma sum_slice_truncated_eq_sum_powersetCard {n u w : ℕ} (hw : w ∈ weightRange n)
    (hun : u ≤ n) :
    ∑ x ∈ hammingSlice n w, Complex.exp (2 * Real.pi * Complex.I * (truncatedFrac n u x : ℂ)) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
        bitSeqPhase u (fun j : Fin u ↦ decide (Fin.castLE hun j ∈ S)) := by
  have hwn : w < n := mem_weightRange.mp hw; have hn1 : 1 ≤ n := by omega
  have : NeZero (modulus n) := ⟨modulus_ne_zero hn1⟩
  let bitPos : Fin n ↪ ℕ := ⟨fun k ↦ n - 1 - k.val,
    fun a b h ↦ Fin.ext (by have := a.isLt; have := b.isLt; dsimp at h; omega)⟩
  have hsum_lt : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
      Finset.equivBitIndices.symm (S.map bitPos) < modulus n := fun S hS ↦ by
    have hcard : (S.map bitPos).card = w := by simp [(Finset.mem_powersetCard.mp hS).2]
    have hsub : S.map bitPos ⊆ Finset.range n := fun m hm ↦ by
      rcases Finset.mem_map.mp hm with ⟨k, _, rfl⟩
      rw [Finset.mem_range]; change n - 1 - k.val < n; omega
    obtain ⟨i, hi_m, hi_nm⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun heq ↦ by have hc := congrArg Finset.card heq; simp [hcard] at hc; omega⟩)
    have hlt := Finset.sum_lt_sum_of_subset hsub hi_m hi_nm (Nat.two_pow_pos i)
      (fun _ _ _ ↦ Nat.zero_le _)
    have hfull : ∑ j ∈ Finset.range n, 2 ^ j = modulus n := by
      change Finset.equivBitIndices.symm (Finset.range n) = modulus n
      rw [← Finset.equivBitIndices_two_pow_sub_one n,
        Finset.equivBitIndices.symm_apply_apply, modulus_def]
    simpa [hfull] using hlt
  let toSlice (S : Finset (Fin n)) : ResidueRing n :=
    ((Finset.equivBitIndices.symm (S.map bitPos) : ℕ) : ResidueRing n)
  have hinj : Set.InjOn toSlice ((Finset.univ : Finset (Fin n)).powersetCard w) :=
    fun S₁ hS₁ S₂ hS₂ heq ↦ Finset.map_injective bitPos (Finset.equivBitIndices.symm.injective
      (by have hv := congrArg ZMod.val heq
          rwa [ZMod.val_natCast_of_lt (hsum_lt S₁ hS₁),
            ZMod.val_natCast_of_lt (hsum_lt S₂ hS₂)] at hv))
  have himg :
      ((Finset.univ : Finset (Fin n)).powersetCard w).image toSlice = hammingSlice n w := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · rcases Finset.mem_image.mp hx with ⟨S, hS, rfl⟩
      rw [mem_hammingSlice_iff hn1, hammingWeight_def, ZMod.val_natCast_of_lt (hsum_lt S hS),
        Nat.popcount_def, Finset.equivBitIndices.apply_symm_apply, Finset.card_map]
      exact (Finset.mem_powersetCard.mp hS).2
    · rw [Finset.card_image_of_injOn hinj, card_hammingSlice hw, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin]
  rw [← himg, Finset.sum_image hinj]; refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [bitSeqPhase]; congr 3; rw [truncatedFrac_def]
  refine Finset.sum_bij (fun m hm ↦ (⟨m - 1, by rw [Finset.mem_Icc] at hm; omega⟩ : Fin u))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun m₁ hm₁ m₂ hm₂ h ↦ by
      have h1 : m₁ - 1 = m₂ - 1 := congrArg Fin.val h; rw [Finset.mem_Icc] at hm₁ hm₂; omega)
    (fun (j : Fin u) _ ↦ ⟨j.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ext; simp⟩)
    (fun m hm ↦ ?_)
  rw [Finset.mem_Icc] at hm; rw [show m - 1 + 1 = m by omega]; congr 1
  rw [msbBit_def, ZMod.val_natCast_of_lt (hsum_lt S hS),
    show n - m = bitPos (Fin.castLE hun ⟨m - 1, by omega⟩) by
      change n - m = n - 1 - (Fin.castLE hun ⟨m - 1, by omega⟩).val
      rw [Fin.val_castLE]; dsimp; omega]
  change ((if (∑ i ∈ S.map bitPos, 2 ^ i).testBit (bitPos (Fin.castLE hun ⟨m - 1, by omega⟩))
    then 1 else 0 : ℕ) : ℝ) = _
  simp only [Nat.testBit_sum_two_pow, Finset.mem_map', decide_eq_true_eq]
  split_ifs <;> norm_num

private lemma pow_le_descFactorial_add_choose_two {n u : ℕ} (hu1 : 1 ≤ u) (hun : u ≤ n) :
    n ^ u ≤ n.descFactorial u + u.choose 2 * n ^ (u - 1) := by
  induction u, hu1 using Nat.le_induction with
  | base => simp
  | succ u hu1 ih =>
    have hu_le : u ≤ n := by omega
    have hmul := Nat.mul_le_mul_right n (ih hu_le)
    rw [Nat.add_mul, ← pow_succ, Nat.mul_assoc, ← pow_succ, Nat.sub_add_cancel hu1,
      show n.descFactorial u * n = n.descFactorial (u + 1) + u * n.descFactorial u by
        rw [Nat.descFactorial_succ, ← Nat.add_mul, Nat.sub_add_cancel hu_le, mul_comm]] at hmul
    have hdesc_le := Nat.mul_le_mul_left u (Nat.descFactorial_le_pow n u)
    have hch : (u + 1).choose 2 = u.choose 2 + u := by
      have := Nat.choose_succ_succ u 1; simp at this; omega
    calc n ^ (u + 1) ≤ n.descFactorial (u + 1) + u * n ^ u + u.choose 2 * n ^ u := by omega
      _ = n.descFactorial (u + 1) + (u + 1).choose 2 * n ^ u := by rw [hch]; ring

/-- **Claim 7.4** (`\label{clm:iid-u}`, `lower.tex` lines 131--135, 188--221): collision coupling
bound `‖𝔼[exp(2π i θ_u)] - 𝔼[exp(2π i · 0.Y_1 ... Y_u)]‖ ≤ u^2 n^{-1}`. -/
theorem iid_u_approx {n u : ℕ} (hn : 5 ≤ n) (hu1 : 1 ≤ u) (hun : u ≤ n) :
    ‖sliceExpectationTruncated n (optimalWeight n) u - iidTruncatedExpectation n u‖ ≤
      (u : ℝ) ^ 2 * (n : ℝ)⁻¹ := by
  set w := optimalWeight n; have hw : w ∈ weightRange n := optimalWeight_mem_weightRange hn
  have hwn : w ≤ n := (mem_weightRange.mp hw).le
  set P := (Finset.univ : Finset (Fin n)).powersetCard w
  set S₀ : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ k.val < w)
  set Inj : Finset (Fin u → Fin n) := Finset.univ.filter Function.Injective
  set NonInj : Finset (Fin u → Fin n) := Finset.univ.filter (fun f ↦ ¬ Function.Injective f)
  let embToFn : (Fin u ↪ Fin n) ↪ (Fin u → Fin n) := ⟨fun f ↦ f, DFunLike.coe_injective⟩
  have hInj_map : Finset.univ.map embToFn = Inj := by
    ext f
    simp only [Inj, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter,
      embToFn, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ g.injective, fun hf ↦ ⟨⟨f, hf⟩, rfl⟩⟩
  have hemb_card : Fintype.card (Fin u ↪ Fin n) = n.descFactorial u := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have hInj_card : Inj.card = n.descFactorial u := by
    rw [← hInj_map, Finset.card_map, Finset.card_univ, hemb_card]
  have hpart_card : Inj.card + NonInj.card = n ^ u := by
    simpa [Inj, NonInj, Fintype.card_pi] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin u → Fin n))) (p := Function.Injective)
  have hNonInj_le : NonInj.card ≤ u.choose 2 * n ^ (u - 1) := by
    have := pow_le_descFactorial_add_choose_two hu1 hun; rw [hInj_card] at hpart_card; omega
  have hrow : ∀ f : Fin u ↪ Fin n,
      ∑ S ∈ P, bitSeqPhase u (fun j ↦ decide (f j ∈ S)) =
        ∑ S ∈ P, bitSeqPhase u (fun j ↦ decide (Fin.castLE hun j ∈ S)) := fun f ↦ by
    let e₀ := Fin.castLEEmb hun
    let eU := (embImageEquiv e₀).symm.trans (embImageEquiv f)
    let τ : Equiv.Perm (Fin n) := eU.extendSubtype
    have hτ : ∀ j : Fin u, τ (Fin.castLE hun j) = f j := fun j ↦ by
      change eU.extendSubtype (embImageEquiv e₀ j).1 = f j
      rw [eU.extendSubtype_apply_of_mem _ (embImageEquiv e₀ j).2]
      change ((embImageEquiv f) ((embImageEquiv e₀).symm (embImageEquiv e₀ j))).1 = f j
      rw [Equiv.symm_apply_apply]; rfl
    symm; refine Finset.sum_bij (fun S _ ↦ S.map τ.toEmbedding)
      (fun S hS ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        (Finset.card_map _).trans (Finset.mem_powersetCard.mp hS).2⟩)
      (fun _ _ _ _ h ↦ Finset.map_injective τ.toEmbedding h)
      (fun T hT ↦ ⟨T.map τ.symm.toEmbedding, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        (Finset.card_map _).trans (Finset.mem_powersetCard.mp hT).2⟩, by
        ext x; simp [Equiv.toEmbedding]⟩)
      (fun S _ ↦ by congr 1; ext j; simp [← hτ j])
  have hcol : ∀ S ∈ P,
      ∑ f : Fin u ↪ Fin n, bitSeqPhase u (fun j ↦ decide (f j ∈ S)) =
        ∑ f : Fin u ↪ Fin n, bitSeqPhase u (fun j ↦ decide ((f j).val < w)) := fun S hS ↦ by
    let e := Finset.equivOfCardEq ((Finset.mem_powersetCard.mp hS).2.trans (card_fin_lt hwn).symm)
    let σ : Equiv.Perm (Fin n) := e.extendSubtype
    have hσ : ∀ y : Fin n, σ.symm y ∈ S ↔ y.val < w := fun y ↦ by
      have hm : ∀ x, σ x ∈ S₀ ↔ x ∈ S := fun x ↦
        ⟨fun h ↦ by_contra fun hx ↦ e.extendSubtype_not_mem x hx h, e.extendSubtype_mem x⟩
      rw [← hm, σ.apply_symm_apply]; simp [S₀]
    symm; refine Fintype.sum_equiv
      { toFun := fun f ↦ f.trans σ.symm.toEmbedding, invFun := fun f ↦ f.trans σ.toEmbedding
        left_inv := fun f ↦ by ext j; simp, right_inv := fun f ↦ by ext j; simp } _ _ fun f ↦ ?_
    congr 1; ext j; simp [hσ]
  have hdbl := Finset.sum_comm (s := (Finset.univ : Finset (Fin u ↪ Fin n))) (t := P)
    (f := fun f S ↦ bitSeqPhase u (fun j ↦ decide (f j ∈ S)))
  rw [Finset.sum_congr rfl (fun f _ ↦ hrow f), Finset.sum_const, Finset.card_univ, hemb_card,
    nsmul_eq_mul, Finset.sum_congr rfl hcol, Finset.sum_const,
    show P.card = n.choose w by simp [P], nsmul_eq_mul] at hdbl
  have hchoose_ne : ((n.choose w : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hwn).ne'
  have hInj_eq : ∑ f ∈ Inj, bitSeqPhase u (fun j ↦ decide ((f j).val < w)) =
      (n.descFactorial u : ℂ) * sliceExpectationTruncated n w u := by
    rw [← hInj_map, Finset.sum_map, sliceExpectationTruncated_def, card_hammingSlice hw,
      sum_slice_truncated_eq_sum_powersetCard hw hun]
    apply mul_left_cancel₀ hchoose_ne; dsimp [P, embToFn] at hdbl ⊢
    rw [← hdbl]; field_simp [hchoose_ne]
  have hnu_c : ((n ^ u : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero u (by omega))
  have hiid_eq : iidTruncatedExpectation n u = ((n ^ u : ℕ) : ℂ)⁻¹ *
      ((n.descFactorial u : ℂ) * sliceExpectationTruncated n w u +
        ∑ f ∈ NonInj, bitSeqPhase u (fun j ↦ decide ((f j).val < w))) := by
    rw [iidTruncatedExpectation_def, ← hInj_eq]; congr 1
    have hterm : ∀ f : Fin u → Fin n, Complex.exp (2 * Real.pi * Complex.I *
        (∑ j : Fin u, (if (f j).val < optimalWeight n then (1 : ℝ) else 0) *
          (2 : ℝ) ^ (-((j.val + 1 : ℕ) : ℤ)) : ℂ)) =
        bitSeqPhase u (fun j ↦ decide ((f j).val < w)) := fun f ↦ by
      rw [bitSeqPhase]; congr 2; push_cast
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [w, decide_eq_true_eq]
    simp_rw [hterm]
    exact (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin u → Fin n))
      Function.Injective _).symm
  have hdiff : sliceExpectationTruncated n w u - iidTruncatedExpectation n u =
      ((n ^ u : ℕ) : ℂ)⁻¹ * ((NonInj.card : ℂ) * sliceExpectationTruncated n w u -
        ∑ f ∈ NonInj, bitSeqPhase u (fun j ↦ decide ((f j).val < w))) := by
    have hc_part : (n.descFactorial u : ℂ) + (NonInj.card : ℂ) = ((n ^ u : ℕ) : ℂ) := by
      exact_mod_cast (hInj_card ▸ hpart_card)
    apply mul_left_cancel₀ hnu_c
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hnu_c, one_mul, hiid_eq, ← mul_assoc,
      mul_inv_cancel₀ hnu_c, one_mul, ← hc_part]; ring
  have hslice_norm : ‖sliceExpectationTruncated n w u‖ ≤ 1 := by
    have hc_pos : (0 : ℝ) < ((hammingSlice n w).card : ℝ) :=
      Nat.cast_pos.mpr (card_hammingSlice_optimalWeight_pos hn)
    rw [sliceExpectationTruncated_def, sum_slice_truncated_eq_sum_powersetCard hw hun,
      norm_mul, norm_inv, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)).trans
      (inv_mul_cancel₀ hc_pos.ne').le
    simp_rw [norm_bitSeqPhase]; rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, card_hammingSlice hw, nsmul_eq_mul, mul_one]
  have htri : ‖(NonInj.card : ℂ) * sliceExpectationTruncated n w u -
      ∑ f ∈ NonInj, bitSeqPhase u (fun j ↦ decide ((f j).val < w))‖ ≤ 2 * (NonInj.card : ℝ) := by
    have hN_norm : ‖∑ f ∈ NonInj, bitSeqPhase u (fun j ↦ decide ((f j).val < w))‖ ≤ NonInj.card :=
      (norm_sum_le _ _).trans (by simp_rw [norm_bitSeqPhase]; simp)
    refine (norm_sub_le _ _).trans ?_; rw [norm_mul, Complex.norm_natCast]
    linarith [mul_le_of_le_one_right (Nat.cast_nonneg NonInj.card) hslice_norm]
  have h2card : 2 * (NonInj.card : ℝ) ≤ (u : ℝ) ^ 2 * (n : ℝ) ^ (u - 1) := by
    have hch2 : 2 * u.choose 2 ≤ u ^ 2 := by
      rw [Nat.choose_two_right, pow_two]
      exact (Nat.mul_div_le (u * (u - 1)) 2).trans (Nat.mul_le_mul_left u (Nat.sub_le u 1))
    exact_mod_cast (Nat.mul_le_mul_left 2 hNonInj_le).trans
      (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hch2)
  rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (htri.trans h2card) (by positivity)).trans_eq ?_
  have hn_r : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_pow, show (n : ℝ) ^ u = (n : ℝ) ^ (u - 1) * (n : ℝ) by
    rw [← pow_succ, Nat.sub_add_cancel hu1]]
  field_simp [hn_r, pow_ne_zero (u - 1) hn_r]

private lemma euler_cos_prod {u : ℕ} (hu1 : 1 ≤ u) :
    (2 : ℝ) ^ (u - 1) * Real.sin (Real.pi / (2 : ℝ) ^ u) *
      ∏ j ∈ Finset.Icc 2 u, Real.cos (Real.pi / (2 : ℝ) ^ j) = 1 := by
  induction u, hu1 using Nat.le_induction with
  | base => simp [Real.sin_pi_div_two]
  | succ u hu1 ih =>
    have hins : Finset.Icc 2 (u + 1) = insert (u + 1) (Finset.Icc 2 u) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsin : Real.sin (Real.pi / (2 : ℝ) ^ u) =
        2 * Real.sin (Real.pi / (2 : ℝ) ^ (u + 1)) * Real.cos (Real.pi / (2 : ℝ) ^ (u + 1)) := by
      rw [← Real.sin_two_mul]; congr 1; rw [pow_succ]; ring
    rw [hins, Finset.prod_insert (by simp), Nat.add_sub_cancel,
      show (2 : ℝ) ^ u = (2 : ℝ) ^ (u - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel hu1]]
    linear_combination ih - (2 : ℝ) ^ (u - 1) * (∏ j ∈ Finset.Icc 2 u,
      Real.cos (Real.pi / (2 : ℝ) ^ j)) * hsin

/-- **Claim 7.5** (`\label{clm:ideal-est}`, `lower.tex` lines 143--147, 228--267): Euler-product
lower bound `‖P(u)‖ ≥ (2 / π) |1 - 2 p_n|` and `|1 - 2 p_n| ≥ (4 / 7) n^{-1/2}`. -/
theorem idealProduct_lower_bound {n u : ℕ} (hn : 3 ≤ n) (hu1 : 1 ≤ u) :
    (2 / Real.pi) * |1 - 2 * biasProb n| ≤ ‖idealProduct n u‖ ∧
      (4 / 7 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ |1 - 2 * biasProb n| := by
  set p := biasProb n; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hp0 : 0 ≤ p := by dsimp [p]; rw [biasProb_def]; positivity
  have hp1 : p ≤ 1 := by
    dsimp [p]; rw [biasProb_def, div_le_one hn_pos]; exact_mod_cast optimalWeight_le n
  have hcos_nn : ∀ j ∈ Finset.Icc 2 u, 0 ≤ Real.cos (Real.pi / (2 : ℝ) ^ j) := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj
    have h2j : (2 : ℝ) ≤ (2 : ℝ) ^ j :=
      (pow_one (2 : ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have hα0 : (0 : ℝ) ≤ Real.pi / (2 : ℝ) ^ j := by positivity
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) h2j⟩
  constructor
  · have hins : Finset.Icc 1 u = insert 1 (Finset.Icc 2 u) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [idealProduct_def, hins, Finset.prod_insert (by simp), norm_mul, norm_prod]
    have hj1 : ‖((1 - p : ℝ) : ℂ) +
        (p : ℂ) * Complex.exp (2 * Real.pi * Complex.I / (2 : ℂ) ^ 1)‖ = |1 - 2 * p| := by
      rw [pow_one, show 2 * (Real.pi : ℂ) * Complex.I / 2 = (Real.pi : ℂ) * Complex.I by ring,
        Complex.exp_pi_mul_I, show ((1 - p : ℝ) : ℂ) + (p : ℂ) * (-1) = ((1 - 2 * p : ℝ) : ℂ) by
          push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
    have hj_ge2 : ∀ j ∈ Finset.Icc 2 u, Real.cos (Real.pi / (2 : ℝ) ^ j) ≤
        ‖((1 - p : ℝ) : ℂ) +
          (p : ℂ) * Complex.exp (2 * Real.pi * Complex.I / (2 : ℂ) ^ j)‖ := fun j hj ↦ by
      set α : ℝ := Real.pi / (2 : ℝ) ^ j
      set z : ℂ :=
        ((1 - p : ℝ) : ℂ) + (p : ℂ) * Complex.exp (2 * Real.pi * Complex.I / (2 : ℂ) ^ j)
      have hz_nsq : Complex.normSq z =
          (1 - p + p * Real.cos (2 * α)) ^ 2 + (p * Real.sin (2 * α)) ^ 2 := by
        have hexp : Complex.exp (2 * Real.pi * Complex.I / (2 : ℂ) ^ j) =
            (Real.cos (2 * α) : ℂ) + (Real.sin (2 * α) : ℂ) * Complex.I := by
          rw [show 2 * (Real.pi : ℂ) * Complex.I / (2 : ℂ) ^ j = ((2 * α : ℝ) : ℂ) * Complex.I by
            dsimp [α]; push_cast; ring, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
        rw [show z = ((1 - p + p * Real.cos (2 * α) : ℝ) : ℂ) +
          ((p * Real.sin (2 * α) : ℝ) : ℂ) * Complex.I by dsimp [z]; rw [hexp]; push_cast; ring,
          Complex.normSq_add_mul_I]
      rw [Complex.norm_def, ← Real.sqrt_sq (hcos_nn j hj)]; apply Real.sqrt_le_sqrt
      rw [hz_nsq, mul_pow, Real.sin_sq, Real.cos_two_mul]
      have hsc := Real.sin_sq_add_cos_sq α
      nlinarith [sq_nonneg ((2 * p - 1) * Real.sin α)]
    have hsin_le : (2 : ℝ) ^ (u - 1) * Real.sin (Real.pi / (2 : ℝ) ^ u) ≤ Real.pi / 2 :=
      (mul_le_mul_of_nonneg_left (Real.sin_le (by positivity)) (by positivity)).trans_eq (by
        rw [show (2 : ℝ) ^ u = (2 : ℝ) ^ (u - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel hu1]]
        field_simp [pow_ne_zero (u - 1) (by norm_num : (2 : ℝ) ≠ 0)])
    have hprod_pi : 2 / Real.pi ≤ ∏ j ∈ Finset.Icc 2 u, Real.cos (Real.pi / (2 : ℝ) ^ j) := by
      rw [div_le_iff₀ Real.pi_pos]
      have hnn := Finset.prod_nonneg hcos_nn
      linarith [euler_cos_prod hu1, mul_le_mul_of_nonneg_left hsin_le hnn]
    rw [hj1, mul_comm (2 / Real.pi)]
    exact mul_le_mul_of_nonneg_left
      (hprod_pi.trans (Finset.prod_le_prod₀ hcos_nn hj_ge2)) (abs_nonneg _)
  · have hw_gt : (n : ℝ) / 2 + Real.sqrt n - 1 < (optimalWeight n : ℝ) := by
      have h := Nat.lt_floor_add_one ((n : ℝ) / 2 + Real.sqrt n); rw [← optimalWeight_def] at h
      linarith
    have hsq : (14 : ℝ) ^ 2 ≤ (10 * Real.sqrt n) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]; nlinarith [show (3 : ℝ) ≤ n by exact_mod_cast hn]
    have hnum : (4 / 7 : ℝ) * Real.sqrt n ≤ 2 * (optimalWeight n : ℝ) - n := by
      linarith [(abs_le_of_sq_le_sq' hsq (by positivity)).2]
    have hrpow : Real.sqrt n / (n : ℝ) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← sqrt_rpow_neg_half, div_eq_mul_inv]; field_simp [hn_pos.ne']
      linarith [Real.mul_self_sqrt hn_pos.le]
    have hd := div_le_div_of_nonneg_right hnum hn_pos.le
    have hrew : (2 * (optimalWeight n : ℝ) - n) / (n : ℝ) = 2 * p - 1 := by
      dsimp [p]; rw [biasProb_def]; field_simp [hn_pos.ne']
    exact (show (4 / 7 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * p - 1 by
      rw [← hrpow, ← mul_div_assoc]; linarith).trans
      ((le_abs_self (2 * p - 1)).trans (by rw [abs_sub_comm]))

private lemma pow_six_le_two_pow {k : ℕ} (hk : 32 ≤ k) : k ^ 6 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk_int : (32 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
    have hstep : (k + 1) ^ 6 ≤ 2 * k ^ 6 := by
      exact_mod_cast (show ((k : ℤ) + 1) ^ 6 ≤ 2 * (k : ℤ) ^ 6 by
        linarith [show (0 : ℤ) ≤ ((k : ℤ) - 32) * ((k : ℤ) ^ 5 + 26 * (k : ℤ) ^ 4 +
          817 * (k : ℤ) ^ 3 + 26124 * (k : ℤ) ^ 2 + 835953 * (k : ℤ) + 26750490) + 856015679
          by positivity])
    exact hstep.trans ((Nat.mul_le_mul_left 2 ih).trans_eq (pow_succ' 2 k).symm)

/-- **Claim 7.2** (`\label{clm:hypergeom-lower}`, `lower.tex` lines 47--51, 149--160): for all
sufficiently large `n`, `‖𝔼_{X ∈ S_{w_n}}[e_N(X)]‖ ≫ n^{-1/2}`. -/
theorem hypergeom_expectation_lower :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      c * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖sliceExpectationChar n (optimalWeight n)‖ := by
  refine ⟨1 / 7, by positivity, 2 ^ 57, fun n hn ↦ ?_⟩
  have hn5 : 5 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set u := Nat.clog 2 n; have hpow_u : n ≤ 2 ^ u := Nat.le_pow_clog (by omega) n
  have hu_ge : 57 ≤ u := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp (hn.trans hpow_u)
  have hu1 : 1 ≤ u := by omega
  set k := u - 1
  have h2k_lt : 2 ^ k < n := by
    by_contra! hle; have := (Nat.clog_le_iff_le_pow (by omega)).mpr hle; omega
  have hu4_lt : 196 * u ^ 4 < n :=
    calc 196 * u ^ 4 ≤ 196 * (2 * k) ^ 4 :=
          Nat.mul_le_mul_left 196 (Nat.pow_le_pow_left (by omega) 4)
      _ = 56 * 56 * k ^ 4 := by ring
      _ ≤ k * k * k ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
      _ ≤ 2 ^ k := (by ring : k * k * k ^ 4 = k ^ 6).trans_le (pow_six_le_two_pow (by omega))
      _ < n := h2k_lt
  have hun : u ≤ n := by nlinarith [Nat.one_le_pow 3 u (by omega)]
  have herr1 : 2 * Real.pi * (2 : ℝ) ^ (-(u : ℤ)) ≤
      (1 / 14 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [zpow_neg, zpow_natCast, ← sqrt_rpow_neg_half]
    have hsq : (112 : ℝ) ^ 2 ≤ (Real.sqrt n) ^ 2 := by
      rw [Real.sq_sqrt hn_pos.le]
      linarith [show (16384 : ℝ) ≤ n by exact_mod_cast (by omega : 16384 ≤ n)]
    refine (mul_le_mul (by linarith [Real.pi_le_four] : 2 * Real.pi ≤ 8)
      (inv_anti₀ hn_pos (by exact_mod_cast hpow_u)) (by positivity) (by positivity)).trans ?_
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hn_pos (Real.sqrt_pos.mpr hn_pos)]
    nlinarith [Real.mul_self_sqrt hn_pos.le, (abs_le_of_sq_le_sq' hsq (by positivity)).2]
  have herr2 : (u : ℝ) ^ 2 * (n : ℝ)⁻¹ ≤ (1 / 14 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← sqrt_rpow_neg_half, ← div_eq_mul_inv, ← div_eq_mul_inv,
      div_le_div_iff₀ hn_pos (Real.sqrt_pos.mpr hn_pos)]
    have hsq : (14 * (u : ℝ) ^ 2) ^ 2 ≤ (Real.sqrt n) ^ 2 := by
      rw [Real.sq_sqrt hn_pos.le]
      linarith [show (196 : ℝ) * (u : ℝ) ^ 4 ≤ n by exact_mod_cast hu4_lt.le]
    nlinarith [Real.mul_self_sqrt hn_pos.le, (abs_le_of_sq_le_sq' hsq (by positivity)).2]
  have hid_lb := idealProduct_lower_bound (n := n) (u := u) (by omega) hu1
  have hmain : (2 / 7 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖idealProduct n u‖ :=
    ((by ring : (2 / 7 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) =
      (2 / 4 : ℝ) * ((4 / 7 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)))).trans_le
      (mul_le_mul (div_le_div_of_nonneg_left (by positivity) Real.pi_pos Real.pi_le_four)
        hid_lb.2 (by positivity) (by positivity))).trans hid_lb.1
  have hf1 := first_u_approx hn5 hu1 hun; have hf2 := iid_u_approx hn5 hu1 hun
  rw [iidTruncatedExpectation_eq_idealProduct (by omega)] at hf2
  have h1 := norm_sub_le (sliceExpectationChar n (optimalWeight n))
    (sliceExpectationChar n (optimalWeight n) - sliceExpectationTruncated n (optimalWeight n) u)
  have h2 := norm_sub_le (sliceExpectationTruncated n (optimalWeight n) u)
    (sliceExpectationTruncated n (optimalWeight n) u - idealProduct n u)
  rw [sub_sub_cancel] at h1 h2; linarith

/-! ### 4. Theorem 4: optimality of the slice fourth-moment and excess-energy bounds -/

/-- **Theorem 4, fourth-moment form** (`\label{thm:lower}`, `intro.tex` lines 135--140,
`lower.tex` lines 4--11, 53): for `w_n = ⌊n / 2 + √n⌋₊` and every `n ≥ 5`,
`∑_{t ≠ 0} ‖Ŝ_{w_n}(t)‖^4 ≫ n^{-3}`. -/
theorem nonzero_fourth_moment_lower :
    ∃ c > 0, ∀ n : ℕ, 5 ≤ n →
      c * (n : ℝ) ^ (-3 : ℝ) ≤
        ∑ t ∈ nonzeroResidues n, ‖sliceFourier n (optimalWeight n) t‖ ^ 4 := by
  obtain ⟨ce, hce, N₀, hN₀⟩ := hypergeom_expectation_lower
  obtain ⟨_, _, cb, hcb, hbinom⟩ := binom_optimalWeight_asymp
  set M := max 6 N₀; let S_fin : Finset ℕ := Finset.Ico 5 M
  have hS_ne : S_fin.Nonempty := ⟨5, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  let ratio (n : ℕ) : ℝ :=
    (∑ t ∈ nonzeroResidues n, ‖sliceFourier n (optimalWeight n) t‖ ^ 4) / (n : ℝ) ^ (-3 : ℝ)
  let c_fin : ℝ := S_fin.inf' hS_ne ratio
  have hc_fin : 0 < c_fin := (Finset.lt_inf'_iff hS_ne).mpr fun n hn_mem ↦
    div_pos (sum_nonzero_sliceFourier_pow_four_pos (Finset.mem_Ico.mp hn_mem).1)
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by have := (Finset.mem_Ico.mp hn_mem).1; omega)) _)
  let c : ℝ := min ((cb * ce) ^ 4) c_fin
  refine ⟨c, lt_min (by positivity) hc_fin, fun n hn5 ↦ ?_⟩
  by_cases hnM : n < M
  · exact (le_div_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)).mp
      ((min_le_right _ _).trans (Finset.inf'_le ratio (Finset.mem_Ico.mpr ⟨hn5, hnM⟩)))
  · push Not at hnM; have hw := optimalWeight_mem_weightRange hn5
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hd_lb : cb * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        (n.choose (optimalWeight n) : ℝ) / (modulus n : ℝ) :=
      (le_div_iff₀ (modulus_cast_pos (by omega))).mpr (by linarith [(hbinom n hn5).2.1])
    have hneg1 : cb * ce * (n : ℝ) ^ (-1 : ℝ) ≤ ‖sliceFourier n (optimalWeight n) (-1)‖ := by
      rw [sliceFourier_neg_one_eq hw, norm_mul, norm_div, Complex.norm_natCast,
        Complex.norm_natCast]
      have hrpow_mul : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) =
          (n : ℝ) ^ (-1 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      exact ((by rw [← hrpow_mul]; ring : cb * ce * (n : ℝ) ^ (-1 : ℝ) =
        (cb * (n : ℝ) ^ (-(1 / 2 : ℝ))) * (ce * (n : ℝ) ^ (-(1 / 2 : ℝ))))).trans_le
        (mul_le_mul hd_lb (hN₀ n (by omega)) (by positivity) (by positivity))
    have hrpow4 : (n : ℝ) * ((n : ℝ) ^ (-1 : ℝ)) ^ 4 = (n : ℝ) ^ (-3 : ℝ) := by
      rw [Real.rpow_neg_one, inv_pow, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hn_pos.le, Real.rpow_natCast]; field_simp [hn_pos.ne']
    exact ((mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_eq
      (by rw [← hrpow4]; ring : (cb * ce) ^ 4 * (n : ℝ) ^ (-3 : ℝ) =
        (n : ℝ) * (cb * ce * (n : ℝ) ^ (-1 : ℝ)) ^ 4)).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hneg1 4) hn_pos.le).trans
        (mul_norm_sliceFourier_neg_one_pow_four_le (by omega) hw))

/-- **Theorem 4, additive-energy form** (`\label{thm:lower}`, `intro.tex` lines 141--145): for
`w_n = ⌊n / 2 + √n⌋₊` and every `n ≥ 5`, `E(S_{w_n}) - |S_{w_n}|^4 / N ≫ N^3 n^{-3}`. -/
theorem excess_addEnergy_lower :
    ∃ c > 0, ∀ n : ℕ, 5 ≤ n →
      c * (modulus n : ℝ) ^ 3 * (n : ℝ) ^ (-3 : ℝ) ≤
        (Finset.addEnergy (hammingSlice n (optimalWeight n))
          (hammingSlice n (optimalWeight n)) : ℝ) -
          ((hammingSlice n (optimalWeight n)).card : ℝ) ^ 4 / (modulus n : ℝ) := by
  obtain ⟨c, hc, hmom⟩ := nonzero_fourth_moment_lower
  refine ⟨c, hc, fun n hn5 ↦ ?_⟩
  have hid := addEnergy_eq_baseline_add_nonzero_fourth_moment (by omega : 1 ≤ n)
    (hammingSlice n (optimalWeight n))
  simp_rw [← sliceFourier_apply] at hid; rw [hid, add_sub_cancel_left]
  exact ((by ring : c * (modulus n : ℝ) ^ 3 * (n : ℝ) ^ (-3 : ℝ) =
    (modulus n : ℝ) ^ 3 * (c * (n : ℝ) ^ (-3 : ℝ)))).trans_le
    (mul_le_mul_of_nonneg_left (hmom n hn5) (by positivity))

end Papers.arxiv_2609_08056
