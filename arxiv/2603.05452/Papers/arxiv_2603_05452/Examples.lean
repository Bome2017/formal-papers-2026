module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tathagata Gupta, Ankith Mohan, Shayeef
   Murshid, Vincent Russo, Jamie Sikora, Alice Zheng, "Local strategies are pretty good at
   computing Boolean properties of quantum sequences", arXiv:2603.05452,
   https://arxiv.org/abs/2603.05452. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Papers.arxiv_2603_05452.Necessity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Examples (AND and Majority) and Intended-Domain Non-Vacuity Witnesses

This module formalizes Appendix C (`app:examples`) of `arXiv:2603.05452` (finite formulas and the
`AND` asymptotic limit; the `MAJ` asymptotic limit is proved in `MajAsymptotic.lean`) together with
concrete intended-domain non-vacuity witnesses for the main definitions and theorems:
1. The `AND` function (`andBool n := Cslib.threshold n n`): non-affineness for `n ≥ 2`, the exact
   greedy success probability `P(n, AND, s, greedy) = 1 - (1 - p^n) / 2^{n-1}` (`main.tex:1210`),
   and exponential convergence of both `greedySuccessProb` and `globalSuccessProb` to `1` as
   `n → ∞` (`main.tex:1224-1230`).
2. The majority function (`majBool k := Cslib.majority (2 * k + 1)`): balancedness, non-affineness
   for `k ≥ 1`, conditional success probability `γ_j` (`majCondSuccessProb`, `main.tex:1270-1280`),
   symmetry `γ_j = γ_{2k+1-j}` (`main.tex:1282`), and both greedy probability formulas
   (`main.tex:1289-1290`).
3. Concrete non-degenerate intended-domain witnesses instantiating `QuantumEnsemble`,
   `IsQubitEncoding`, `IsAffine`, `¬ IsAffine`, `GramRelation`, and `IsHypercubeFlipPartition`.

## Main definitions

* `Papers.arxiv_2603_05452.andBool`: the `n`-bit `AND` function (`Cslib.threshold n n`).
* `Papers.arxiv_2603_05452.majBool`: the `(2k + 1)`-bit majority function
  (`Cslib.majority (2 * k + 1)`).
* `Papers.arxiv_2603_05452.majCondSuccessProb`: conditional greedy success probability `γ_j`
  given Hamming weight `j` (`main.tex:1270-1280`).

## Main results

* `Papers.arxiv_2603_05452.not_isAffine_andBool`,
  `Papers.arxiv_2603_05452.greedySuccessProb_andBool`,
  `Papers.arxiv_2603_05452.tendsto_greedySuccessProb_andBool`,
  `Papers.arxiv_2603_05452.tendsto_globalSuccessProb_andBool`: Appendix C.1 results for `AND`.
* `Papers.arxiv_2603_05452.isBalanced_majBool`,
  `Papers.arxiv_2603_05452.not_isAffine_majBool`,
  `Papers.arxiv_2603_05452.majCondSuccessProb_symm`,
  `Papers.arxiv_2603_05452.greedySuccessProb_majBool`: Appendix C.2 finite formulas for `MAJ`.
-/

public section

namespace Papers.arxiv_2603_05452

open Finset Filter Cslib Cslib.BitString
open scoped Topology

section AffineAndLocalHelpers

/-- Every affine Boolean function is either constant or balanced. -/
theorem isConstant_or_isBalanced_of_isAffine {n : ℕ} {f : BooleanFunction n}
    (hf : IsAffine f) : IsConstant f ∨ IsBalanced f := by
  obtain ⟨b₀, b, hfb⟩ := isAffine_iff.mp hf
  by_cases hzero : ∀ i : Fin n, b i = false
  · left
    refine isConstant_iff_exists.mpr ⟨b₀, fun x ↦ ?_⟩
    rw [hfb x, evalAffine_eq]
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ b i = true ∧ x i = true) = ∅ := by
      ext i; simp [hzero i]
    rw [hfilt, Finset.card_empty]
    cases b₀ <;> simp
  · right
    push Not at hzero
    obtain ⟨i, hi⟩ := hzero
    have hbi : b i = true := by cases h : b i <;> simp_all
    have hflip : ∀ x : BitString n, f (flipBit x i) = !f x := by
      intro x
      rw [hfb (flipBit x i), hfb x, evalAffine_eq, evalAffine_eq]
      let Sx := Finset.univ.filter fun j : Fin n ↦ b j = true ∧ x j = true
      let Sf := Finset.univ.filter fun j : Fin n ↦ b j = true ∧ flipBit x i j = true
      have herase : Sf.erase i = Sx.erase i := by
        ext j
        simp only [Finset.mem_erase, Sf, Sx, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> rintro ⟨hji, hb, hx⟩ <;>
          exact ⟨hji, hb, by simpa [flipBit_ne, hji] using hx⟩
      have hcard_parity : Odd Sf.card ↔ ¬ Odd Sx.card := by
        cases hxi : x i
        · have hni : i ∉ Sx := by simp [Sx, hxi]
          have hi_f : i ∈ Sf := by simp [Sf, hbi, flipBit_self, hxi]
          have h1 := Finset.card_erase_add_one hi_f
          rw [herase, Finset.erase_eq_of_notMem hni] at h1
          rw [← h1, Nat.odd_add_one]
        · have hi_x : i ∈ Sx := by simp [Sx, hbi, hxi]
          have hni : i ∉ Sf := by simp [Sf, flipBit_self, hxi]
          have h1 := Finset.card_erase_add_one hi_x
          rw [← herase, Finset.erase_eq_of_notMem hni] at h1
          rw [← h1, Nat.odd_add_one, not_not]
      change xor b₀ (decide (Odd Sf.card)) = !xor b₀ (decide (Odd Sx.card))
      have hdec : decide (Odd Sf.card) = !decide (Odd Sx.card) := by
        by_cases hodd : Odd Sx.card
        · have hnot : ¬ Odd Sf.card := fun h ↦ (hcard_parity.mp h) hodd
          simp [hodd, hnot]
        · have hodd' : Odd Sf.card := hcard_parity.mpr hodd
          simp [hodd, hodd']
      rw [hdec]
      cases b₀ <;> cases decide (Odd Sx.card) <;> rfl
    rw [isBalanced_iff]
    refine Finset.card_bij (fun x _ ↦ flipBit x i) ?_ ?_ ?_
    · intro x hx
      rw [mem_preimageSet, hflip x, mem_preimageSet.mp hx]; rfl
    · intro x₁ _ x₂ _ h
      have h' := congrArg (fun w ↦ flipBit w i) h
      simpa [flipBit_flipBit_self] using h'
    · intro y hy
      refine ⟨flipBit y i, ?_, flipBit_flipBit_self y i⟩
      rw [mem_preimageSet, hflip y, mem_preimageSet.mp hy]; rfl

/-- Normalization identity: for any `x : BitString n` and any real `p`,
`∑ y, p^(n - d(x, y)) * (1 - p)^d(x, y) = 1`. -/
private theorem sum_hamming_binom_eq_one {n : ℕ} (x : BitString n) (p : ℝ) :
    ∑ y : BitString n, p ^ (n - hammingDist x y) * (1 - p) ^ hammingDist x y = 1 := by
  have hprod : ∀ y : BitString n,
      p ^ (n - hammingDist x y) * (1 - p) ^ hammingDist x y =
        ∏ i : Fin n, if x i = y i then p else 1 - p := by
    intro y
    have h1 : ∏ i : Fin n, (if x i = y i then p else 1 - p) =
        ∏ i : Fin n, (if x i ≠ y i then 1 - p else p) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases h : x i = y i <;> simp [h]
    rw [h1, Finset.prod_ite, Finset.prod_const, Finset.prod_const, mul_comm]
    congr 2
    have hcard : (Finset.univ.filter fun i : Fin n ↦ ¬x i ≠ y i).card +
        (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i).card = n := by
      simpa [not_not] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (p := fun i ↦ ¬x i ≠ y i)
    unfold hammingDist
    omega
  rw [Finset.sum_congr rfl fun y _ ↦ hprod y,
    ← Fintype.prod_sum fun i yi ↦ if x i = yi then p else 1 - p]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [Fintype.sum_bool]
  cases x i <;> simp

end AffineAndLocalHelpers

section AndExample

/-- The `n`-bit `AND` Boolean function (`main.tex:1187-1190`), defined via `Cslib.threshold n n`. -/
abbrev andBool (n : ℕ) : BooleanFunction n := Cslib.threshold n n

/-- `andBool n x = true` if and only if all bits of `x` are `true`. -/
theorem andBool_eq_true_iff {n : ℕ} {x : BitString n} :
    andBool n x = true ↔ ∀ i : Fin n, x i = true := by
  rw [andBool, Cslib.threshold_self, decide_eq_true_eq]

/-- `S₁(AND)` is the singleton `{11…1}` (`main.tex:1192`). -/
theorem preimageSet_andBool_true (n : ℕ) :
    preimageSet (andBool n) true = {fun _ : Fin n ↦ true} := by
  ext x
  simp only [mem_preimageSet, andBool_eq_true_iff, Finset.mem_singleton]
  exact ⟨fun h ↦ funext h, fun h i ↦ by rw [h]⟩

/-- `|S₀(AND)| = 2^n - 1` (`main.tex:1192`). -/
theorem card_preimageSet_andBool_false (n : ℕ) :
    (preimageSet (andBool n) false).card = 2 ^ n - 1 := by
  have hadd := card_preimageSet_add (andBool n)
  rw [preimageSet_andBool_true, Finset.card_singleton] at hadd
  omega

/-- For `n ≥ 2`, `AND` is not an affine Boolean function (`main.tex:1180`). -/
theorem not_isAffine_andBool {n : ℕ} (hn : 2 ≤ n) : ¬ IsAffine (andBool n) := by
  intro haff
  have h1 : (preimageSet (andBool n) true).card = 1 := by
    rw [preimageSet_andBool_true, Finset.card_singleton]
  have h0 : (preimageSet (andBool n) false).card = 2 ^ n - 1 := card_preimageSet_andBool_false n
  have hpow : 4 ≤ 2 ^ n := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  rcases isConstant_or_isBalanced_of_isAffine haff with hc | hbal
  · obtain ⟨c, hcx⟩ := isConstant_iff_exists.mp hc
    have hfalse : andBool n (fun _ ↦ false) = false := by
      cases hval : andBool n (fun _ ↦ false)
      · rfl
      · exfalso
        have hall := andBool_eq_true_iff.mp hval ⟨0, by omega⟩
        exact Bool.false_ne_true hall
    have htrue : andBool n (fun _ ↦ true) = true := andBool_eq_true_iff.mpr fun _ ↦ rfl
    rw [hcx _] at hfalse htrue
    rw [hfalse] at htrue
    exact Bool.false_ne_true htrue
  · rw [isBalanced_iff] at hbal; omega

/-- **Appendix C.1 exact formula** (`main.tex:1210`): for `n ≥ 1` and `s ∈ (0, 1)`,
`P(n, AND, s, greedy) = 1 - (1 - p^n) / 2^{n-1}` where `p = singleQubitOptProb s`. -/
theorem greedySuccessProb_andBool {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    greedySuccessProb n (andBool n) s =
      1 - (1 - (singleQubitOptProb s) ^ n) / (2 ^ (n - 1) : ℝ) := by
  let p := singleQubitOptProb s
  let all1 : BitString n := fun _ ↦ true
  rw [greedySuccessProb_eq]
  have hS1 : preimageSet (andBool n) true = {all1} := preimageSet_andBool_true n
  have hS0 : preimageSet (andBool n) false = Finset.univ.erase all1 := by
    ext x
    simp only [mem_preimageSet, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
    constructor
    · intro hfx heq
      have h1 : andBool n x = true := by rw [heq, andBool_eq_true_iff]; intro _; rfl
      rw [hfx] at h1; exact Bool.false_ne_true h1
    · intro hne
      cases hfx : andBool n x
      · rfl
      · exact (hne (funext (andBool_eq_true_iff.mp hfx))).elim
  have hall1_val : andBool n all1 = true := andBool_eq_true_iff.mpr fun _ ↦ rfl
  have hsum_all1 :
      ∑ y ∈ preimageSet (andBool n) (andBool n all1),
          p ^ (n - hammingDist all1 y) * (1 - p) ^ hammingDist all1 y = p ^ n := by
    rw [hall1_val, hS1, Finset.sum_singleton, hammingDist_self, Nat.sub_zero, pow_zero, mul_one]
  have hsum_ne : ∀ x ∈ Finset.univ.erase all1,
      ∑ y ∈ preimageSet (andBool n) (andBool n x),
          p ^ (n - hammingDist x y) * (1 - p) ^ hammingDist x y =
        1 - p ^ (n - hammingDist x all1) * (1 - p) ^ hammingDist x all1 := by
    intro x hx
    have hfx : andBool n x = false := by
      have hmem : x ∈ preimageSet (andBool n) false := by rw [hS0]; exact hx
      exact mem_preimageSet.mp hmem
    rw [hfx, hS0]
    have htot := sum_hamming_binom_eq_one x p
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ all1)] at htot
    linarith
  have htot_outer :
      ∑ x : BitString n, ∑ y ∈ preimageSet (andBool n) (andBool n x),
          p ^ (n - hammingDist x y) * (1 - p) ^ hammingDist x y =
        (2 ^ n : ℝ) - 2 * (1 - p ^ n) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ all1), hsum_all1,
      Finset.sum_congr rfl hsum_ne, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ all1), Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hsum_err :
        ∑ x ∈ Finset.univ.erase all1,
            p ^ (n - hammingDist x all1) * (1 - p) ^ hammingDist x all1 = 1 - p ^ n := by
      have htot := sum_hamming_binom_eq_one all1 p
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ all1), hammingDist_self, Nat.sub_zero,
        pow_zero, mul_one] at htot
      have hcomm :
          ∑ x ∈ Finset.univ.erase all1,
              p ^ (n - hammingDist x all1) * (1 - p) ^ hammingDist x all1 =
            ∑ x ∈ Finset.univ.erase all1,
              p ^ (n - hammingDist all1 x) * (1 - p) ^ hammingDist all1 x := by
        refine Finset.sum_congr rfl fun x _ ↦ by rw [hammingDist_comm]
      rw [hcomm]
      linarith
    rw [hsum_err]
    have hpow_ge : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    rw [Nat.cast_sub hpow_ge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    ring
  rw [htot_outer]
  have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    have h : n = (n - 1) + 1 := by omega
    conv_lhs => rw [h, pow_succ, mul_comm]
  have h2nm1_ne : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
  rw [h2n]
  field_simp [h2nm1_ne]
  ring

/-- **Appendix C.1 asymptotic limit** (`main.tex:1224`): for any fixed `s ∈ (0, 1)`,
`P(n, AND, s, greedy) → 1` as `n → ∞`. -/
theorem tendsto_greedySuccessProb_andBool {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ greedySuccessProb n (andBool n) s) atTop (𝓝 1) := by
  have hp := singleQubitOptProb_mem_Ioo hs
  have hp_pow : Tendsto (fun n ↦ (singleQubitOptProb s) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [hp.1]) hp.2
  have hhalf_pow : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ (n - 1)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ ↦ ((2 : ℝ)⁻¹) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact h0.comp (tendsto_sub_atTop_nat 1)
  have hlim : Tendsto (fun n : ℕ ↦ 1 - (1 - (singleQubitOptProb s) ^ n) / (2 ^ (n - 1) : ℝ))
      atTop (𝓝 1) := by
    have heq : (fun n : ℕ ↦ 1 - (1 - (singleQubitOptProb s) ^ n) / (2 ^ (n - 1) : ℝ)) =
        fun n : ℕ ↦ 1 - (1 - (singleQubitOptProb s) ^ n) * ((2 : ℝ)⁻¹) ^ (n - 1) := by
      ext n; rw [div_eq_mul_inv, inv_pow]
    rw [heq]
    have h1 : Tendsto (fun n : ℕ ↦ (1 - (singleQubitOptProb s) ^ n) * ((2 : ℝ)⁻¹) ^ (n - 1))
        atTop (𝓝 ((1 - 0) * 0)) := (tendsto_const_nhds.sub hp_pow).mul hhalf_pow
    simpa using tendsto_const_nhds.sub h1
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (greedySuccessProb_andBool hn s).symm

/-- **Appendix C.1 global asymptotic limit** (`main.tex:1229-1230`): for any fixed `s ∈ (0, 1)`,
`P(n, AND, s, global) → 1` as `n → ∞`. -/
theorem tendsto_globalSuccessProb_andBool {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ globalSuccessProb n (andBool n) s) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_greedySuccessProb_andBool hs) tendsto_const_nhds
    (fun n ↦ greedySuccessProb_le_globalSuccessProb (andBool n) hs) (fun n ↦ ?_)
  have hψ := isQubitEncoding_canonicalQubitState ⟨by linarith [hs.1], hs.2.le⟩
  rw [globalSuccessProb_eq_optSuccessProb (andBool n) hs hψ]
  exact (booleanEnsemble (andBool n) _ hψ).optSuccessProb_le_one

end AndExample

section MajorityExample

/-- The `(2k + 1)`-bit majority Boolean function (`main.tex:1236-1239`), defined via
`Cslib.majority (2 * k + 1)`. -/
abbrev majBool (k : ℕ) : BooleanFunction (2 * k + 1) := Cslib.majority (2 * k + 1)

/-- `majBool k x = true` if and only if `k < weight x` (`main.tex:1237`). -/
theorem majBool_eq_true_iff {k : ℕ} {x : BitString (2 * k + 1)} :
    majBool k x = true ↔ k < weight x := by
  rw [majBool, Cslib.majority_eq_true_iff]
  omega

/-- `majBool k x = false` if and only if `weight x ≤ k` (`main.tex:1238`). -/
theorem majBool_eq_false_iff {k : ℕ} {x : BitString (2 * k + 1)} :
    majBool k x = false ↔ weight x ≤ k := by
  rw [← Bool.not_eq_true, majBool_eq_true_iff]
  omega

/-- Bit-complement flips the value of `majBool k`. -/
theorem majBool_not (k : ℕ) (x : BitString (2 * k + 1)) :
    majBool k (fun i ↦ !x i) = !majBool k x := by
  rw [majBool, Cslib.majority_eq_strictMajority, Cslib.strictMajority_not,
    ← Cslib.majority_eq_strictMajority]

/-- Majority on `2k + 1` bits is balanced (`main.tex:1241`). -/
theorem isBalanced_majBool (k : ℕ) : IsBalanced (majBool k) := by
  rw [isBalanced_iff]
  refine Finset.card_bij (fun x _ ↦ fun i ↦ !x i) ?_ ?_ ?_
  · intro x hx
    rw [mem_preimageSet, majBool_not, mem_preimageSet.mp hx]; rfl
  · intro x₁ _ x₂ _ h
    ext i
    have hi := congrFun h i
    exact Bool.not_inj hi
  · intro y hy
    refine ⟨fun i ↦ !y i, ?_, by ext i; simp⟩
    rw [mem_preimageSet, majBool_not, mem_preimageSet.mp hy]; rfl

/-- For `k ≥ 1` (i.e. `n ≥ 3`), `MAJ` is not an affine Boolean function (`main.tex:1180`). -/
theorem not_isAffine_majBool {k : ℕ} (hk : 1 ≤ k) : ¬ IsAffine (majBool k) := by
  intro haff
  obtain ⟨b₀, b, hfb⟩ := isAffine_iff.mp haff
  let z0 : BitString (2 * k + 1) := fun _ ↦ false
  have hz0_w : weight z0 = 0 := by
    rw [weight_eq_sum_toNat]
    simp [z0]
  have hz0_f : majBool k z0 = false := majBool_eq_false_iff.mpr (by omega)
  have hb0 : b₀ = false := by
    have h := hfb z0
    rw [hz0_f, evalAffine_eq] at h
    have hfilt : (Finset.univ.filter fun i : Fin (2 * k + 1) ↦ b i = true ∧ z0 i = true) = ∅ := by
      ext i; simp [z0]
    rw [hfilt, Finset.card_empty] at h
    cases b₀
    · rfl
    · simp at h
  have hb_zero : ∀ i : Fin (2 * k + 1), b i = false := by
    intro i
    let ei : BitString (2 * k + 1) := flipBit z0 i
    have hei_w : weight ei = 1 := by
      rw [weight_eq_sum_toNat, Finset.sum_eq_single i]
      · simp [ei, flipBit_self, z0]
      · intro j _ hji; simp [ei, flipBit_ne, hji, z0]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hei_f : majBool k ei = false := majBool_eq_false_iff.mpr (by omega)
    have h := hfb ei
    rw [hei_f, evalAffine_eq, hb0] at h
    cases hbi : b i
    · rfl
    · exfalso
      have hfilt : (Finset.univ.filter fun j : Fin (2 * k + 1) ↦ b j = true ∧ ei j = true) =
          {i} := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [hbi, ei, flipBit_self, z0]
        · simp [ei, flipBit_ne, hji, z0]
      rw [hfilt, Finset.card_singleton] at h
      simp at h
  -- Now `majBool k (fun _ ↦ true)` must be `false`, contradicting `weight = 2k + 1 > k`.
  let all1 : BitString (2 * k + 1) := fun _ ↦ true
  have hall1_w : weight all1 = 2 * k + 1 := by
    rw [weight_eq_sum_toNat]; simp [all1]
  have hall1_t : majBool k all1 = true := majBool_eq_true_iff.mpr (by omega)
  have h := hfb all1
  rw [hall1_t, evalAffine_eq, hb0] at h
  have hfilt : (Finset.univ.filter fun j : Fin (2 * k + 1) ↦ b j = true ∧ all1 j = true) = ∅ := by
    ext j; simp [hb_zero j]
  rw [hfilt, Finset.card_empty] at h
  simp at h

/-- **Appendix C.2 conditional success probability `γ_j`** (`main.tex:1270-1280`): the probability
that the greedy strategy correctly computes `MAJ` on a `(2k + 1)`-bit input of Hamming weight `j`,
expressed as the exact binomial double sum over `Y₁ ~ Binom(j, p)` and
`Y₂ ~ Binom(2k + 1 - j, 1 - p)`. -/
def majCondSuccessProb (k : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  if j ≤ k then
    ∑ a ∈ Finset.range (j + 1),
      ∑ b ∈ Finset.range (min (2 * k + 1 - j) (k - a) + 1),
        (j.choose a : ℝ) * p ^ a * (1 - p) ^ (j - a) *
          ((2 * k + 1 - j).choose b : ℝ) * (1 - p) ^ b * p ^ (2 * k + 1 - j - b)
  else
    ∑ a ∈ Finset.range (j + 1),
      ∑ b ∈ Finset.Icc (k + 1 - a) (2 * k + 1 - j),
        (j.choose a : ℝ) * p ^ a * (1 - p) ^ (j - a) *
          ((2 * k + 1 - j).choose b : ℝ) * (1 - p) ^ b * p ^ (2 * k + 1 - j - b)

/-- Given a fixed input `x : BitString (2k + 1)` of Hamming weight `j`, the greedy inner sum equals
`majCondSuccessProb k p j` (`main.tex:1267-1280`). -/
private theorem sum_maj_fixed_weight (k : ℕ) (p : ℝ) (x : BitString (2 * k + 1)) :
    ∑ y ∈ preimageSet (majBool k) (majBool k x),
        p ^ (2 * k + 1 - hammingDist x y) * (1 - p) ^ hammingDist x y =
      majCondSuccessProb k p (weight x) := by
  let j := weight x
  have hj_le : j ≤ 2 * k + 1 := weight_le_length x
  let I1 := {i : Fin (2 * k + 1) // x i = true}
  let I0 := {i : Fin (2 * k + 1) // x i = false}
  have hcard1 : Fintype.card I1 = j := (weight_eq_card_subtype x).symm
  have hcard0 : Fintype.card I0 = 2 * k + 1 - j := by
    have h := card_filter_eq_false_eq_card_sub_weight x
    simpa [I0, Fintype.card_subtype, j] using h
  -- Equivalence between `BitString (2k + 1)` and `(I1 → Bool) × (I0 → Bool)`.
  let e : BitString (2 * k + 1) ≃ (I1 → Bool) × (I0 → Bool) :=
    { toFun := fun y ↦ (fun i ↦ y i.1, fun i ↦ y i.1)
      invFun := fun pair i ↦
        if h : x i = true then pair.1 ⟨i, h⟩ else pair.2 ⟨i, Bool.eq_false_iff.mpr h⟩
      left_inv := fun y ↦ by
        ext i; by_cases h : x i = true <;> simp [h]
      right_inv := fun ⟨y1, y0⟩ ↦ by
        ext i
        · simp [i.2]
        · simp [i.2] }
  have hweight_e : ∀ y : BitString (2 * k + 1),
      weight y = weight (e y).1 + weight (e y).2 := by
    intro y
    rw [weight_eq_sum_toNat, weight_eq_sum_toNat, weight_eq_sum_toNat]
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin (2 * k + 1) ↦ x i = true)
        (Finset.univ.filter fun i : Fin (2 * k + 1) ↦ x i = false) := by
      rw [Finset.disjoint_left]
      intro i h1 h0
      have h1' := (Finset.mem_filter.mp h1).2
      have h0' := (Finset.mem_filter.mp h0).2
      rw [h1'] at h0'; exact Bool.false_ne_true h0'.symm
    have hunion : (Finset.univ.filter fun i : Fin (2 * k + 1) ↦ x i = true) ∪
        (Finset.univ.filter fun i : Fin (2 * k + 1) ↦ x i = false) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases x i <;> simp
    rw [← hunion, Finset.sum_union hdisj]
    congr 1
    · exact Finset.sum_subtype (p := fun i ↦ x i = true)
        (Finset.univ.filter fun i : Fin (2 * k + 1) ↦ x i = true)
        (fun i ↦ by simp) (fun i ↦ (y i).toNat)
    · exact Finset.sum_subtype (p := fun i ↦ x i = false)
        (Finset.univ.filter fun i : Fin (2 * k + 1) ↦ x i = false)
        (fun i ↦ by simp) (fun i ↦ (y i).toNat)
  have hdist_e : ∀ y : BitString (2 * k + 1),
      hammingDist x y = (j - weight (e y).1) + weight (e y).2 := by
    intro y
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin (2 * k + 1) ↦ x i ≠ y i ∧ x i = true)
        (Finset.univ.filter fun i : Fin (2 * k + 1) ↦ x i ≠ y i ∧ x i = false) := by
      rw [Finset.disjoint_left]
      intro i h1 h0
      have h1' := (Finset.mem_filter.mp h1).2.2
      have h0' := (Finset.mem_filter.mp h0).2.2
      rw [h1'] at h0'; exact Bool.false_ne_true h0'.symm
    have hunion :
        (Finset.univ.filter fun i : Fin (2 * k + 1) ↦ x i ≠ y i ∧ x i = true) ∪
          (Finset.univ.filter fun i : Fin (2 * k + 1) ↦ x i ≠ y i ∧ x i = false) =
        Finset.univ.filter fun i : Fin (2 * k + 1) ↦ x i ≠ y i := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases x i <;> simp
    change (Finset.univ.filter fun i : Fin (2 * k + 1) ↦ x i ≠ y i).card = _
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
    congr 1
    · have h1 : (Finset.univ.filter fun i : Fin (2 * k + 1) ↦ x i ≠ y i ∧ x i = true).card =
          (Finset.univ.filter fun i : I1 ↦ (e y).1 i = false).card := by
        refine Finset.card_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2.2⟩) ?_ ?_ ?_
        · intro i hi
          have ⟨hne, hxt⟩ := (Finset.mem_filter.mp hi).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          change y i = false
          cases hy : y i <;> simp_all
        · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
        · intro ⟨i, hxt⟩ hi
          have hyf : y i = false := (Finset.mem_filter.mp hi).2
          exact ⟨i, by simp [hxt, hyf], rfl⟩
      rw [h1, card_filter_eq_false_eq_card_sub_weight, hcard1]
    · have h2 : (Finset.univ.filter fun i : Fin (2 * k + 1) ↦ x i ≠ y i ∧ x i = false).card =
          (Finset.univ.filter fun i : I0 ↦ (e y).2 i = true).card := by
        refine Finset.card_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2.2⟩) ?_ ?_ ?_
        · intro i hi
          have ⟨hne, hxf⟩ := (Finset.mem_filter.mp hi).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          change y i = true
          cases hy : y i <;> simp_all
        · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
        · intro ⟨i, hxf⟩ hi
          have hyt : y i = true := (Finset.mem_filter.mp hi).2
          exact ⟨i, by simp [hxf, hyt], rfl⟩
      rw [h2]
      exact (weight_eq_sum_toNat (e y).2 ▸ by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        cases (e y).2 i <;> simp)
  have hterm : ∀ y : BitString (2 * k + 1),
      p ^ (2 * k + 1 - hammingDist x y) * (1 - p) ^ hammingDist x y =
        p ^ weight (e y).1 * (1 - p) ^ (j - weight (e y).1) *
          (1 - p) ^ weight (e y).2 * p ^ (2 * k + 1 - j - weight (e y).2) := by
    intro y
    have hw1 : weight (e y).1 ≤ j := hcard1 ▸ weight_le (e y).1
    have hw2 : weight (e y).2 ≤ 2 * k + 1 - j := hcard0 ▸ weight_le (e y).2
    rw [hdist_e y]
    have hcomp : 2 * k + 1 - (j - weight (e y).1 + weight (e y).2) =
        weight (e y).1 + (2 * k + 1 - j - weight (e y).2) := by omega
    rw [hcomp, pow_add, pow_add]
    ring
  -- Transport sum over `y` to `(y1, y0) : (I1 → Bool) × (I0 → Bool)` and group by weights.
  let P_pred : ℕ → ℕ → Prop := fun a b ↦ if j ≤ k then a + b ≤ k else k < a + b
  have hiff_mem : ∀ y : BitString (2 * k + 1),
      y ∈ preimageSet (majBool k) (majBool k x) ↔ P_pred (weight (e y).1) (weight (e y).2) := by
    intro y
    rw [mem_preimageSet]
    dsimp only [P_pred]
    split_ifs with hjk
    · have hfx : majBool k x = false := majBool_eq_false_iff.mpr hjk
      rw [hfx, majBool_eq_false_iff, hweight_e y]
    · have hfx : majBool k x = true := majBool_eq_true_iff.mpr (by omega)
      rw [hfx, majBool_eq_true_iff, hweight_e y]
  have hbij :
      ∑ y ∈ preimageSet (majBool k) (majBool k x),
          p ^ (2 * k + 1 - hammingDist x y) * (1 - p) ^ hammingDist x y =
        ∑ y1 : I1 → Bool, ∑ y0 : I0 → Bool,
          if P_pred (weight y1) (weight y0) then
            p ^ weight y1 * (1 - p) ^ (j - weight y1) *
              (1 - p) ^ weight y0 * p ^ (2 * k + 1 - j - weight y0)
          else 0 := by
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y,
      show preimageSet (majBool k) (majBool k x) =
        Finset.univ.filter (fun y ↦ P_pred (weight (e y).1) (weight (e y).2)) from by
          ext y; simp [hiff_mem],
      Finset.sum_filter, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv e _ _ fun y ↦ rfl
  rw [hbij]
  -- Group the inner and outer sums by Hamming weight using `card_filter_weight_eq`.
  have hgroup :
      (∑ y1 : I1 → Bool, ∑ y0 : I0 → Bool,
          if P_pred (weight y1) (weight y0) then
            p ^ weight y1 * (1 - p) ^ (j - weight y1) *
              (1 - p) ^ weight y0 * p ^ (2 * k + 1 - j - weight y0)
          else 0) =
        ∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (2 * k + 1 - j + 1),
          if P_pred a b then
            (j.choose a : ℝ) * p ^ a * (1 - p) ^ (j - a) *
              ((2 * k + 1 - j).choose b : ℝ) * (1 - p) ^ b * p ^ (2 * k + 1 - j - b)
          else 0 := by
    have hinner : ∀ y1 : I1 → Bool,
        (∑ y0 : I0 → Bool,
            if P_pred (weight y1) (weight y0) then
              p ^ weight y1 * (1 - p) ^ (j - weight y1) *
                (1 - p) ^ weight y0 * p ^ (2 * k + 1 - j - weight y0)
            else 0) =
          ∑ b ∈ Finset.range (2 * k + 1 - j + 1),
            if P_pred (weight y1) b then
              p ^ weight y1 * (1 - p) ^ (j - weight y1) *
                ((2 * k + 1 - j).choose b : ℝ) * (1 - p) ^ b * p ^ (2 * k + 1 - j - b)
            else 0 := by
      intro y1
      rw [← Finset.sum_fiberwise_of_maps_to (g := weight)
        (t := Finset.range (2 * k + 1 - j + 1))
        (fun y0 _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hcard0 ▸ weight_le y0)))]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hcongr :
          ∑ y0 ∈ Finset.univ.filter (fun y0 : I0 → Bool ↦ weight y0 = b),
              (if P_pred (weight y1) (weight y0) then
                p ^ weight y1 * (1 - p) ^ (j - weight y1) *
                  (1 - p) ^ weight y0 * p ^ (2 * k + 1 - j - weight y0)
              else 0) =
            ∑ _y0 ∈ Finset.univ.filter (fun y0 : I0 → Bool ↦ weight y0 = b),
              (if P_pred (weight y1) b then
                p ^ weight y1 * (1 - p) ^ (j - weight y1) *
                  (1 - p) ^ b * p ^ (2 * k + 1 - j - b)
              else 0) := by
        refine Finset.sum_congr rfl fun y0 hy0 ↦ ?_
        rw [(Finset.mem_filter.mp hy0).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_filter_weight_eq, hcard0]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun y1 _ ↦ hinner y1]
    rw [← Finset.sum_fiberwise_of_maps_to (g := weight) (t := Finset.range (j + 1))
      (fun y1 _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hcard1 ▸ weight_le y1)))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hcongr :
        ∑ y1 ∈ Finset.univ.filter (fun y1 : I1 → Bool ↦ weight y1 = a),
            (∑ b ∈ Finset.range (2 * k + 1 - j + 1),
              if P_pred (weight y1) b then
                p ^ weight y1 * (1 - p) ^ (j - weight y1) *
                  ((2 * k + 1 - j).choose b : ℝ) * (1 - p) ^ b * p ^ (2 * k + 1 - j - b)
              else 0) =
          ∑ _y1 ∈ Finset.univ.filter (fun y1 : I1 → Bool ↦ weight y1 = a),
            (∑ b ∈ Finset.range (2 * k + 1 - j + 1),
              if P_pred a b then
                p ^ a * (1 - p) ^ (j - a) *
                  ((2 * k + 1 - j).choose b : ℝ) * (1 - p) ^ b * p ^ (2 * k + 1 - j - b)
              else 0) := by
      refine Finset.sum_congr rfl fun y1 hy1 ↦ ?_
      rw [(Finset.mem_filter.mp hy1).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_filter_weight_eq, hcard1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> ring
  rw [hgroup]
  change _ = majCondSuccessProb k p j
  rw [majCondSuccessProb]
  split_ifs with hjk
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha_le : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun b _ ↦ rfl
    ext b
    simp only [Finset.mem_filter, Finset.mem_range, P_pred, hjk, ↓reduceIte]
    omega
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun b _ ↦ rfl
    ext b
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, P_pred, hjk, ↓reduceIte]
    omega

/-- **Appendix C.2 symmetry** (`main.tex:1282`): `γ_j = γ_{2k + 1 - j}` for all `j ≤ 2k + 1`. -/
theorem majCondSuccessProb_symm (k : ℕ) (p : ℝ) {j : ℕ} (hj : j ≤ 2 * k + 1) :
    majCondSuccessProb k p j = majCondSuccessProb k p (2 * k + 1 - j) := by
  obtain ⟨x, hx⟩ := weightLayer_nonempty hj
  have hwx : weight x = j := mem_weightLayer.mp hx
  let x' : BitString (2 * k + 1) := fun i ↦ !x i
  have hwx' : weight x' = 2 * k + 1 - j := by
    have h := weight_not x
    simpa [x', hwx] using h
  rw [← hwx', ← hwx, ← sum_maj_fixed_weight k p x, ← sum_maj_fixed_weight k p x']
  refine Finset.sum_bij (fun y _ ↦ fun i ↦ !y i) ?_ ?_ ?_ ?_
  · intro y hy
    rw [mem_preimageSet, majBool_not, majBool_not, mem_preimageSet.mp hy]
  · intro y₁ _ y₂ _ h
    ext i; exact Bool.not_inj (congrFun h i)
  · intro y' hy'
    refine ⟨fun i ↦ !y' i, ?_, by ext i; simp⟩
    rw [mem_preimageSet] at hy' ⊢
    have h := congrArg Bool.not hy'
    simpa [x', majBool_not] using h
  · intro y _
    have hdist : hammingDist x y = hammingDist x' (fun i ↦ !y i) := by
      unfold hammingDist
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, x', ne_eq]
      cases x i <;> cases y i <;> simp
    rw [hdist]

/-- **Appendix C.2 greedy success probability formulas** (`main.tex:1289-1290`): for every `k : ℕ`
and `s : ℝ`, `P(2k + 1, MAJ, s, greedy)` equals both the full weight sum and the folded half-sum
obtained from `γ_j = γ_{2k + 1 - j}`. -/
theorem greedySuccessProb_majBool (k : ℕ) (s : ℝ) :
    greedySuccessProb (2 * k + 1) (majBool k) s =
        ∑ j ∈ Finset.range (2 * k + 2),
          (2 ^ (2 * k + 1) : ℝ)⁻¹ * (((2 * k + 1).choose j : ℝ)) *
            majCondSuccessProb k (singleQubitOptProb s) j ∧
      greedySuccessProb (2 * k + 1) (majBool k) s =
        ∑ j ∈ Finset.range (k + 1),
          (2 ^ (2 * k) : ℝ)⁻¹ * (((2 * k + 1).choose j : ℝ)) *
            majCondSuccessProb k (singleQubitOptProb s) j := by
  let p := singleQubitOptProb s
  have hfull :
      greedySuccessProb (2 * k + 1) (majBool k) s =
        ∑ j ∈ Finset.range (2 * k + 2),
          (2 ^ (2 * k + 1) : ℝ)⁻¹ * (((2 * k + 1).choose j : ℝ)) *
            majCondSuccessProb k p j := by
    rw [greedySuccessProb_eq, Finset.sum_congr rfl fun x _ ↦ sum_maj_fixed_weight k p x]
    rw [← Finset.sum_fiberwise_of_maps_to (g := weight) (t := Finset.range (2 * k + 2))
      (fun x _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (weight_le_length x))),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcongr :
        ∑ x ∈ Finset.univ.filter (fun x : BitString (2 * k + 1) ↦ weight x = j),
            majCondSuccessProb k p (weight x) =
          ∑ _x ∈ Finset.univ.filter (fun x : BitString (2 * k + 1) ↦ weight x = j),
            majCondSuccessProb k p j := by
      refine Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_filter_weight_eq, Fintype.card_fin]
    ring
  refine ⟨hfull, ?_⟩
  rw [hfull]
  have hsplit : Finset.range (2 * k + 2) =
      Finset.range (k + 1) ∪ Finset.Icc (k + 1) (2 * k + 1) := by
    ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Icc (k + 1) (2 * k + 1)) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_range] at h1
    simp only [Finset.mem_Icc] at h2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hupper :
      ∑ j ∈ Finset.Icc (k + 1) (2 * k + 1),
          (2 ^ (2 * k + 1) : ℝ)⁻¹ * (((2 * k + 1).choose j : ℝ)) * majCondSuccessProb k p j =
        ∑ j ∈ Finset.range (k + 1),
          (2 ^ (2 * k + 1) : ℝ)⁻¹ * (((2 * k + 1).choose j : ℝ)) * majCondSuccessProb k p j := by
    refine Finset.sum_bij (fun j _ ↦ 2 * k + 1 - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      refine ⟨2 * k + 1 - j, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      rw [Nat.choose_symm hj.2, majCondSuccessProb_symm k p hj.2]
  rw [hupper, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_succ, mul_inv]
  ring

end MajorityExample

section NonVacuityWitnesses

/-- Concrete intended-domain non-vacuity witness for `thm:sufficient`, `thm:pgm-local`, `thm:PGM`,
and `lem:gram-structure` on the 2-bit `XOR` function at `s = 1 / 2`: `XOR` is affine, non-constant,
and balanced, with `P(2, XOR, 1/2, greedy) = P(2, XOR, 1/2, global) = P(2, XOR, 1/2, PGM) = 7/8`. -/
theorem witness_xor2_optimal :
    let f : BooleanFunction 2 := evalAffine false (fun _ ↦ true)
    IsAffine f ∧ ¬ IsConstant f ∧ IsBalanced f ∧
      (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      greedySuccessProb 2 f (1 / 2) = 7 / 8 ∧
      globalSuccessProb 2 f (1 / 2) = 7 / 8 ∧
      pgmBooleanSuccessProb 2 f (1 / 2) = 7 / 8 ∧
      GramRelation 2 f (1 / 2) := by
  dsimp only
  let f : BooleanFunction 2 := evalAffine false (fun _ ↦ true)
  have hs : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have haff : IsAffine f := isAffine_iff.mpr ⟨false, fun _ ↦ true, fun _ ↦ rfl⟩
  have hcard_b : (Finset.univ.filter fun i : Fin 2 ↦ (fun _ : Fin 2 ↦ true) i = true).card = 2 := by
    simp
  have heq := affine_successProb_eq false (fun _ : Fin 2 ↦ true) hs
  dsimp only at heq
  rw [hcard_b] at heq
  have hval : 1 / 2 + (Real.sqrt (1 - (1 / 2 : ℝ) ^ 2)) ^ 2 / 2 = 7 / 8 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ 2)]
    norm_num
  have hgr : greedySuccessProb 2 f (1 / 2) = 7 / 8 := heq.1.trans hval
  have hgl : globalSuccessProb 2 f (1 / 2) = 7 / 8 := heq.2.trans hval
  have hpgm : pgmBooleanSuccessProb 2 f (1 / 2) = 7 / 8 := (pgm_eq_greedy f hs).trans hgr
  have hnc : ¬ IsConstant f := by
    intro hc
    obtain ⟨c, hcx⟩ := isConstant_iff_exists.mp hc
    have h00 : f (fun _ ↦ false) = false := by
      simp [f, evalAffine_eq]
    have h01 : f (fun i ↦ decide (i = 0)) = true := by
      rw [show f (fun i ↦ decide (i = 0)) = evalAffine false (fun _ ↦ true) (fun i ↦ decide (i = 0))
        from rfl, evalAffine_eq]
      have hfilt :
          (Finset.univ.filter fun i : Fin 2 ↦ true = true ∧ decide (i = 0) = true) = {0} := by
        ext i; simp
      rw [hfilt, Finset.card_singleton]
      decide
    rw [hcx _] at h00 h01
    rw [h00] at h01
    exact Bool.false_ne_true h01
  have hbal : IsBalanced f := (isConstant_or_isBalanced_of_isAffine haff).resolve_left hnc
  have hgram : GramRelation 2 f (1 / 2) :=
    gramRelation_of_greedy_optimal hs (hgr.trans hgl.symm)
  exact ⟨haff, hnc, hbal, hs, hgr, hgl, hpgm, hgram⟩

/-- Concrete intended-domain non-vacuity witness for `thm:necessary` and Appendix C.1 on `AND₂`
and `MAJ₃`: both are non-affine, `MAJ₃` is balanced, and both admit `s ∈ (0, 1)` where
`greedySuccessProb < globalSuccessProb`. -/
theorem witness_nonAffine_examples :
    ¬ IsAffine (andBool 2) ∧ ¬ IsAffine (majBool 1) ∧ IsBalanced (majBool 1) ∧
      (∃ s ∈ Set.Ioo (0 : ℝ) 1,
        greedySuccessProb 2 (andBool 2) s < globalSuccessProb 2 (andBool 2) s) ∧
      (∃ s ∈ Set.Ioo (0 : ℝ) 1,
        greedySuccessProb 3 (majBool 1) s < globalSuccessProb 3 (majBool 1) s) := by
  have hand : ¬ IsAffine (andBool 2) := not_isAffine_andBool (by norm_num)
  have hmaj : ¬ IsAffine (majBool 1) := not_isAffine_majBool (by norm_num)
  have hbal : IsBalanced (majBool 1) := isBalanced_majBool 1
  have hex_and : ∃ s ∈ Set.Ioo (0 : ℝ) 1,
      greedySuccessProb 2 (andBool 2) s < globalSuccessProb 2 (andBool 2) s := by
    obtain ⟨F, hF_fin, hlt⟩ := greedySuccessProb_lt_globalSuccessProb_of_not_isAffine hand
    obtain ⟨s, hsI, hsF⟩ :=
      ((Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).sdiff hF_fin).nonempty
    exact ⟨s, hsI, hlt s hsI hsF⟩
  have hex_maj : ∃ s ∈ Set.Ioo (0 : ℝ) 1,
      greedySuccessProb 3 (majBool 1) s < globalSuccessProb 3 (majBool 1) s := by
    obtain ⟨F, hF_fin, hlt⟩ := greedySuccessProb_lt_globalSuccessProb_of_not_isAffine hmaj
    obtain ⟨s, hsI, hsF⟩ :=
      ((Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).sdiff hF_fin).nonempty
    exact ⟨s, hsI, hlt s hsI hsF⟩
  exact ⟨hand, hmaj, hbal, hex_and, hex_maj⟩

end NonVacuityWitnesses

end Papers.arxiv_2603_05452
