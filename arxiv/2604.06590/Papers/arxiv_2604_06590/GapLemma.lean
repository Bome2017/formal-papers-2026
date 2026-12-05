module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pritish Kamath, Ravi Kumar, Pasin
   Manurangsi, "When Majority Fails: Tight Bounds for Correlation Distillation Conjectures",
   arXiv:2604.06590, https://arxiv.org/abs/2604.06590. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06590.Binomial
import CslibFrontier.Foundations.BooleanAnalysis.Majority
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generic Gap Lemmata and Sign-Flip Reductions (`arXiv:2604.06590`, Section 5.1)

This module proves the shared sign-flip reductions and generic gap lemmata of Section 5.1
(`arXiv:2604.06590`):
- `exists_monotone_comp_add_of_isUnate` (unate functions become monotone after input sign flips),
- `exists_comp_add_fourierCoeff_singleton_nonneg` (aligning degree-one Fourier signs),
- Lemma `lem:maj-diff` (`main.tex:496-500`),
- Lemma `lem:qvalue` (`main.tex:514-522`),
- Lemma `lem:gap` (`main.tex:546-558`) with reusable level-1 and level-2 bounds, and
- Lemma `lem:small` (`main.tex:677-681`).

## Main definitions

* `Papers.arxiv_2604_06590.gapFunctional`: the binomial-weighted subset gap functional `G_q[f]`.

## Main results

* `Papers.arxiv_2604_06590.exists_monotone_comp_add_of_isUnate`
* `Papers.arxiv_2604_06590.sum_expect_mul_majority_sub_ge`: Lemma `lem:maj-diff`.
* `Papers.arxiv_2604_06590.qvalue_pos`: Lemma `lem:qvalue`.
* `Papers.arxiv_2604_06590.gap_level_one_ge`, `Papers.arxiv_2604_06590.gap_level_two_ge`,
  `Papers.arxiv_2604_06590.gap_ge_qvalue`, `Papers.arxiv_2604_06590.gap_pos_of_bounds`:
  Lemma `lem:gap`.
* `Papers.arxiv_2604_06590.expect_majority_sub_mul_decoder_ge`: Lemma `lem:small`.
-/

public section

namespace Papers.arxiv_2604_06590

open Cslib Cslib.BitString Finset
open scoped BigOperators

/-! ### Sign-flip reductions -/

/-- Every unate Boolean function on a finite cube becomes monotone after flipping a subset of
input coordinates. -/
theorem exists_monotone_comp_add_of_isUnate {ι : Type*} [Finite ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} (hf : IsUnate f) :
    ∃ a : ι → Bool, Monotone fun x ↦ f (x + a) := by
  classical
  have := Fintype.ofFinite ι
  let a : ι → Bool := fun i ↦
    decide (¬ ∀ x : ι → Bool, f (Function.update x i false) ≤ f (Function.update x i true))
  refine ⟨a, fun x y hxy ↦ ?_⟩
  have hstep (i : ι) (z : ι → Bool) :
      f (Function.update z i false + a) ≤ f (Function.update z i true + a) := by
    have hupd (b : Bool) : Function.update z i b + a = Function.update (z + a) i (b ^^ a i) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [Pi.add_apply, Bool.add_eq_xor]
      · simp [Pi.add_apply, Bool.add_eq_xor, hj]
    rw [hupd false, hupd true]
    by_cases hinc : ∀ w : ι → Bool, f (Function.update w i false) ≤ f (Function.update w i true)
    · have hai : a i = false := decide_eq_false (not_not.2 hinc)
      simp only [hai, Bool.xor_false]
      exact hinc (z + a)
    · have hai : a i = true := decide_eq_true hinc
      have hdec : ∀ w : ι → Bool, f (Function.update w i true) ≤ f (Function.update w i false) :=
        (hf i).resolve_left hinc
      simp only [hai, Bool.xor_true, Bool.not_false, Bool.not_true]
      exact hdec (z + a)
  suffices ∀ (S : Finset ι) (x y : ι → Bool), x ≤ y → (∀ i, x i ≠ y i → i ∈ S) →
      f (x + a) ≤ f (y + a) from
    this univ x y hxy fun _ _ ↦ mem_univ _
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro x y _ hdiff
    have heq : x = y := funext fun i ↦ by
      by_contra hne; exact notMem_empty i (hdiff i hne)
    rw [heq]
  | insert i S hi ih =>
    intro x y hxy hdiff
    let x' : ι → Bool := Function.update x i (y i)
    have hxx' : f (x + a) ≤ f (x' + a) := by
      by_cases hxi : x i = y i
      · have : x' = x := Function.update_eq_self_iff.2 hxi.symm
        rw [this]
      · have hxy_i := hxy i
        have hx0 : x i = false := by
          cases hx : x i <;> cases hy : y i <;> simp_all [Bool.le_iff_imp]
        have hy1 : y i = true := by
          cases hy : y i <;> simp_all [Bool.le_iff_imp]
        have hxf : Function.update x i false = x := Function.update_eq_self_iff.2 hx0.symm
        have hxt : Function.update x i true = x' := by simp [x', hy1]
        rw [← hxf, ← hxt]
        exact hstep i x
    have hx'y : x' ≤ y := by
      intro j
      by_cases hj : j = i
      · subst hj; simp [x']
      · simp [x', hj, hxy j]
    have hdiff' : ∀ j, x' j ≠ y j → j ∈ S := by
      intro j hj
      have hji : j ≠ i := by rintro rfl; simp [x'] at hj
      have hxj : x j ≠ y j := by simpa [x', hji] using hj
      exact (mem_insert.1 (hdiff j hxj)).resolve_left hji
    exact hxx'.trans (ih x' y hx'y hdiff')

/-- Every Boolean function admits a coordinate sign-flip mask `a` making all degree-one Fourier
coefficients nonnegative (`main.tex:675-676`). -/
theorem exists_comp_add_fourierCoeff_singleton_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    ∃ a : ι → Bool, ∀ i : ι, 0 ≤ fourierCoeff (fun x ↦ signVal (f (x + a))) {i} := by
  classical
  let a : ι → Bool := fun i ↦ decide (fourierCoeff (fun x ↦ signVal (f x)) {i} < 0)
  refine ⟨a, fun i ↦ ?_⟩
  have hfc :
      fourierCoeff (fun x ↦ signVal (f (x + a))) {i} =
        signVal (a i) * fourierCoeff (fun x ↦ signVal (f x)) {i} := by
    simp only [fourierCoeff, chi_singleton]
    have h1 :
        (𝔼 x : ι → Bool, signVal (f (x + a)) * signVal (x i)) =
          𝔼 y : ι → Bool, signVal (f y) * signVal ((y + a) i) := by
      have hl :
          (fun x : ι → Bool ↦ signVal (f (x + a)) * signVal (x i)) =
            fun x ↦ (fun y ↦ signVal (f y) * signVal ((y + a) i)) (a + x) := by
        funext x
        have hxa : a + x = x + a := add_comm a x
        have hax : (x + a + a) i = x i := by
          change ((x i ^^ a i) ^^ a i) = x i
          cases x i <;> cases a i <;> rfl
        dsimp only
        rw [hxa, hax]
      rw [hl]
      exact Fintype.expect_add_left (fun y : ι → Bool ↦ signVal (f y) * signVal ((y + a) i)) a
    rw [h1, mul_expect]
    refine expect_congr rfl fun y _ ↦ ?_
    change signVal (f y) * signVal (y i ^^ a i) = signVal (a i) * (signVal (f y) * signVal (y i))
    rw [signVal_xor]
    ring
  rw [hfc]
  by_cases hlt : fourierCoeff (fun x ↦ signVal (f x)) {i} < 0
  · have hai : a i = true := decide_eq_true hlt
    rw [hai, signVal_true]
    linarith
  · have hai : a i = false := decide_eq_false hlt
    rw [hai, signVal_false]
    linarith

/-! ### Lemmata `lem:maj-diff`, `lem:qvalue`, `lem:gap`, and `lem:small` -/

/-- **Lemma `lem:maj-diff` (`main.tex:496-500`)**: for odd `n` and any Boolean function `f`,
`∑_{i ∈ [n]} 𝔼_x [x_i (Maj_n(x) - f(x))] ≥ 2 μ_f`. -/
theorem sum_expect_mul_majority_sub_ge {n : ℕ} (hn : Odd n) (f : BooleanFunction n) :
    2 * disagreementProb f ≤
      ∑ i : Fin n, 𝔼 x : BitString n,
        signVal (x i) * (signVal (majority n x) - signVal (f x)) := by
  have hsum :
      ∑ i : Fin n, 𝔼 x : BitString n,
        signVal (x i) * (signVal (majority n x) - signVal (f x)) =
      𝔼 x : BitString n,
        (∑ i : Fin n, signVal (x i)) * (signVal (majority n x) - signVal (f x)) := by
    rw [← expect_sum_comm]
    refine expect_congr rfl fun x _ ↦ (sum_mul ..).symm
  rw [hsum, disagreementProb_eq_expect, mul_expect]
  refine expect_le_expect fun x _ ↦ ?_
  by_cases hfx : f x = majority n x
  · simp [hfx]
  · simp only [ne_eq, hfx, not_false_eq_true, ↓reduceIte, mul_one]
    have hdiff : signVal (majority n x) - signVal (f x) = 2 * signVal (majority n x) := by
      cases hf : f x <;> cases hm : majority n x <;>
        simp [hf, hm] at hfx ⊢ <;> norm_num
    rw [hdiff]
    have hnonneg := signVal_majority_mul_sum_signVal_nonneg x
    have habs : signVal (majority n x) * (∑ i : Fin n, signVal (x i)) =
        |∑ i : Fin n, signVal (x i)| := by
      rw [← abs_of_nonneg hnonneg, abs_mul, abs_signVal, one_mul]
    have hge1 : (1 : ℝ) ≤ |∑ i : Fin n, signVal (x i)| := by
      rw [sum_signVal_eq_card_sub_two_mul_weight, Fintype.card_fin]
      obtain ⟨k, rfl⟩ := hn
      have hne : ((2 * k + 1 : ℕ) : ℤ) - 2 * (weight x : ℤ) ≠ 0 := by omega
      have hint : (1 : ℤ) ≤ |((2 * k + 1 : ℕ) : ℤ) - 2 * (weight x : ℤ)| := Int.one_le_abs hne
      have hcast : ((((2 * k + 1 : ℕ) : ℤ) - 2 * (weight x : ℤ) : ℤ) : ℝ) =
          ((2 * k + 1 : ℕ) : ℝ) - 2 * (weight x : ℝ) := by push_cast; ring
      rw [← hcast, ← Int.cast_abs]
      exact_mod_cast hint
    linarith [show (∑ i : Fin n, signVal (x i)) * (2 * signVal (majority n x)) =
      2 * (signVal (majority n x) * ∑ i : Fin n, signVal (x i)) by ring]

/-- **Lemma `lem:qvalue` (`main.tex:514-522`)**: for `n ≥ 5` and
`q < 4 / ((n + 7)(n - 1))`,
`2(1 - q)^{n - 1} - q(1 - q)^{n - 2} (n - 1)^2 / 2 - q^2 · 2 C(n, 3) > 0`. -/
theorem qvalue_pos {n : ℕ} (hn5 : 5 ≤ n) {q : ℝ} (hq : q < gammaThreshold n) :
    0 < 2 * (1 - q) ^ (n - 1) - q * (1 - q) ^ (n - 2) * ((n : ℝ) - 1) ^ 2 / 2 -
      q ^ 2 * (2 * (n.choose 3 : ℝ)) := by
  have hnr : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
  have hden_pos : (0 : ℝ) < ((n : ℝ) + 7) * ((n : ℝ) - 1) := by nlinarith
  have hq_mul : q * (((n : ℝ) + 7) * ((n : ℝ) - 1)) < 4 := by
    rw [gammaThreshold_val] at hq
    exact (lt_div_iff₀ hden_pos).1 hq
  have hq_lt1 : q < 1 := by nlinarith
  have hterm_pos : 0 < 2 - q * ((n : ℝ) ^ 2 - 2 * (n : ℝ) + 5) / 2 := by
    rcases le_or_gt q 0 with hq0 | hq0
    · have hpos : (0 : ℝ) < (n : ℝ) ^ 2 - 2 * (n : ℝ) + 5 := by nlinarith
      nlinarith
    · have hcmp : (n : ℝ) ^ 2 - 2 * (n : ℝ) + 5 ≤ ((n : ℝ) + 7) * ((n : ℝ) - 1) := by nlinarith
      have : q * ((n : ℝ) ^ 2 - 2 * (n : ℝ) + 5) ≤ q * (((n : ℝ) + 7) * ((n : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hcmp hq0.le
      linarith
  have hbern : 1 - ((n : ℝ) - 2) * q ≤ (1 - q) ^ (n - 2) := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -q by linarith) (n - 2)
    have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
    rw [hcast] at hb
    simpa only [← sub_eq_add_neg, mul_neg] using hb
  have hchoose3 : (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
    have hnat : n.choose 3 * 6 = n * (n - 1) * (n - 2) := by
      have h3 := Nat.choose_mul_factorial_mul_factorial (by omega : 3 ≤ n)
      have hfact : n.factorial = n * (n - 1) * (n - 2) * (n - 3).factorial := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ n)
        have h0 : 3 + k - 3 = k := by omega
        have h1 : 3 + k - 1 = k + 2 := by omega
        have h2 : 3 + k - 2 = k + 1 := by omega
        have h3k : 3 + k = k + 3 := by omega
        rw [h0, h1, h2, h3k, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
        ring
      have hpos : 0 < (n - 3).factorial := Nat.factorial_pos _
      have h3f : (3 : ℕ).factorial = 6 := by decide
      rw [h3f, hfact] at h3
      exact Nat.eq_of_mul_eq_mul_right hpos (by linarith)
    have hreal : (n.choose 3 : ℝ) * 6 = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
      have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      have h2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
      rw [← h1, ← h2]
      exact_mod_cast hnat
    linarith
  have hpow : (1 - q) ^ (n - 1) = (1 - q) ^ (n - 2) * (1 - q) := by
    have he : n - 1 = (n - 2) + 1 := by omega
    rw [he, pow_succ]
  have hstep1 :
      2 * (1 - q) ^ (n - 1) - q * (1 - q) ^ (n - 2) * ((n : ℝ) - 1) ^ 2 / 2 -
        q ^ 2 * (2 * (n.choose 3 : ℝ)) =
      (1 - q) ^ (n - 2) * (2 - q * ((n : ℝ) ^ 2 - 2 * (n : ℝ) + 5) / 2) -
        q ^ 2 * (2 * (n.choose 3 : ℝ)) := by
    rw [hpow]; ring
  have hstep2 :
      (1 - ((n : ℝ) - 2) * q) * (2 - q * ((n : ℝ) ^ 2 - 2 * (n : ℝ) + 5) / 2) -
        q ^ 2 * (2 * (n.choose 3 : ℝ)) ≤
      (1 - q) ^ (n - 2) * (2 - q * ((n : ℝ) ^ 2 - 2 * (n : ℝ) + 5) / 2) -
        q ^ 2 * (2 * (n.choose 3 : ℝ)) := by
    nlinarith
  have hstep3 :
      (1 - ((n : ℝ) - 2) * q) * (2 - q * ((n : ℝ) ^ 2 - 2 * (n : ℝ) + 5) / 2) -
        q ^ 2 * (2 * (n.choose 3 : ℝ)) =
      2 - q * (((n : ℝ) + 3) * ((n : ℝ) - 1)) / 2 +
        q ^ 2 * ((n : ℝ) - 2) * (((n : ℝ) ^ 2 - 4 * (n : ℝ) + 15) / 6) := by
    rw [hchoose3]; ring
  have hquad_nn : 0 ≤ q ^ 2 * ((n : ℝ) - 2) * (((n : ℝ) ^ 2 - 4 * (n : ℝ) + 15) / 6) := by
    have h1 : (0 : ℝ) ≤ (n : ℝ) - 2 := by linarith
    have h2 : (0 : ℝ) ≤ ((n : ℝ) ^ 2 - 4 * (n : ℝ) + 15) / 6 := by nlinarith
    positivity
  have hlin_pos : 0 < 2 - q * (((n : ℝ) + 3) * ((n : ℝ) - 1)) / 2 := by
    rcases le_or_gt q 0 with hq0 | hq0
    · have hpos : (0 : ℝ) < ((n : ℝ) + 3) * ((n : ℝ) - 1) := by nlinarith
      nlinarith
    · have hcmp : ((n : ℝ) + 3) * ((n : ℝ) - 1) ≤ ((n : ℝ) + 7) * ((n : ℝ) - 1) := by nlinarith
      have : q * (((n : ℝ) + 3) * ((n : ℝ) - 1)) ≤ q * (((n : ℝ) + 7) * ((n : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hcmp hq0.le
      linarith
  linarith

/-- Generic binomial-weighted subset gap functional (`eq:gap-generic`, `main.tex:542`):
`G_q[f] = ∑_{k=1}^n q^k (1 - q)^{n - k} ∑_{|S| = k} G_S(f)`. -/
noncomputable def gapFunctional {n : ℕ} (q : ℝ) (G : Finset (Fin n) → ℝ) : ℝ :=
  ∑ k ∈ Icc 1 n, q ^ k * (1 - q) ^ (n - k) * ∑ S ∈ univ.powersetCard k, G S

/-- Expansion of `gapFunctional` as a binomial-weighted sum over subsets of size `1 ≤ k ≤ n`. -/
theorem gapFunctional_eq_sum {n : ℕ} (q : ℝ) (G : Finset (Fin n) → ℝ) :
    gapFunctional q G =
      ∑ k ∈ Icc 1 n, q ^ k * (1 - q) ^ (n - k) * ∑ S ∈ univ.powersetCard k, G S := by
  rfl

/-- Splitting a uniform cube expectation across the two equal-sized events `x i = x j` and
`x i ≠ x j` for distinct coordinates `i ≠ j`. -/
theorem expect_eq_half_filter_eq_add_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (φ : BitString n → ℝ) :
    𝔼 x, φ x =
      (1 / 2) * (𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i = x j), φ x) +
        (1 / 2) * (𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i ≠ x j), φ x) := by
  have hcard_eq : #{x : BitString n | x i = x j} = #{x : BitString n | x i ≠ x j} := by
    refine card_bij (fun x _ ↦ Function.update x j (!x j)) ?_ ?_ ?_
    · intro x hx
      have h1 := (mem_filter.1 hx).2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      simp only [Function.update_of_ne hij, Function.update_self, h1]
      cases x j <;> decide
    · intro x₁ _ x₂ _ h
      funext k
      by_cases hk : k = j
      · subst hk
        have := congrFun h k
        simp only [Function.update_self] at this
        cases hx1 : x₁ k <;> cases hx2 : x₂ k <;> simp [hx1, hx2] at this ⊢
      · have := congrFun h k
        simpa [Function.update_of_ne hk] using this
    · intro y hy
      have h1 := (mem_filter.1 hy).2
      refine ⟨Function.update y j (!y j), mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
      · simp only [Function.update_of_ne hij, Function.update_self]
        cases h1i : y i <;> cases h1j : y j <;> simp [h1i, h1j] at h1 ⊢
      · funext k
        by_cases hk : k = j
        · subst hk; simp
        · simp [hk]
  have hcard_add := card_filter_add_card_filter_not (s := (univ : Finset (BitString n)))
    (fun x ↦ x i = x j)
  have hcard_half : 2 * (#{x : BitString n | x i = x j} : ℝ) = Fintype.card (BitString n) := by
    have : 2 * #{x : BitString n | x i = x j} = Fintype.card (BitString n) := by
      have : #{x : BitString n | ¬ x i = x j} = #{x : BitString n | x i ≠ x j} := rfl
      rw [card_univ] at hcard_add
      omega
    exact_mod_cast this
  have hcard_eq_r : (#{x : BitString n | x i = x j} : ℝ) = #{x : BitString n | x i ≠ x j} := by
    exact_mod_cast hcard_eq
  have hpos : (0 : ℝ) < Fintype.card (BitString n) := by positivity
  have hce0 : (#{x : BitString n | x i = x j} : ℝ) ≠ 0 := by linarith
  have hcn0 : (#{x : BitString n | x i ≠ x j} : ℝ) ≠ 0 := by linarith
  rw [Fintype.expect_eq_sum_div_card, expect_eq_sum_div_card, expect_eq_sum_div_card]
  have hsum := sum_filter_add_sum_filter_not (s := (univ : Finset (BitString n)))
    (p := fun x ↦ x i = x j) (f := φ)
  have hsum' :
      (∑ x with x i = x j, φ x) + (∑ x with x i ≠ x j, φ x) = ∑ x, φ x := hsum
  rw [← hsum', ← hcard_eq_r, ← hcard_half]
  field_simp [hce0]

/-- Rewriting a sum over unordered 2-element subsets as half the sum over ordered distinct pairs. -/
theorem two_mul_sum_powersetCard_two {n : ℕ} (F : Finset (Fin n) → ℝ) :
    2 * ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2, F S =
      ∑ i : Fin n, ∑ j ∈ univ.erase i, F {i, j} := by
  let P : Finset (Fin n × Fin n) := ((univ : Finset (Fin n)) ×ˢ univ).filter fun p ↦ p.1 ≠ p.2
  have h1 : ∑ i : Fin n, ∑ j ∈ univ.erase i, F {i, j} = ∑ p ∈ P, F {p.1, p.2} := by
    simp only [P, sum_filter, sum_product]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_filter]
    refine sum_congr (by ext j; simp [ne_comm]) fun _ _ ↦ rfl
  rw [h1]
  rw [← sum_fiberwise_of_maps_to (g := fun p : Fin n × Fin n ↦ ({p.1, p.2} : Finset (Fin n)))
    (t := (univ : Finset (Fin n)).powersetCard 2)]
  · rw [mul_sum]
    refine sum_congr rfl fun S hS ↦ ?_
    rw [mem_powersetCard] at hS
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hS.2
    have hfib :
        P.filter (fun p : Fin n × Fin n ↦ ({p.1, p.2} : Finset (Fin n)) = {a, b}) =
          {(a, b), (b, a)} := by
      ext ⟨u, v⟩
      simp only [P, mem_filter, mem_product, mem_univ, and_self, true_and, mem_insert,
        mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨huv, heq⟩
        have hu : u ∈ ({a, b} : Finset (Fin n)) := heq ▸ mem_insert_self u {v}
        have hv : v ∈ ({a, b} : Finset (Fin n)) := heq ▸ mem_insert_of_mem (mem_singleton_self v)
        simp only [mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact absurd rfl huv
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl huv
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hab, rfl⟩
        · exact ⟨hab.symm, pair_comm _ _⟩
    rw [sum_congr rfl fun p hp ↦ by rw [(mem_filter.1 hp).2], hfib, sum_const,
      card_pair (by intro h; exact hab (Prod.mk.inj h).1), nsmul_eq_mul, Nat.cast_ofNat]
  · intro ⟨u, v⟩ hp
    rw [mem_filter] at hp
    exact mem_powersetCard.2 ⟨subset_univ _, card_pair hp.2⟩

/-- Level-1 lower bound in `lem:gap` (`main.tex:560-566`): valid for all odd `n ≥ 1`. -/
theorem gap_level_one_ge {n : ℕ} (hn : Odd n) (f : BooleanFunction n) (G : Finset (Fin n) → ℝ)
    {c : ℝ} (hc : 0 < c)
    (h1 : ∀ i : Fin n, G {i} = c * 𝔼 x, signVal (x i) * (signVal (majority n x) - signVal (f x))) :
    2 * c * disagreementProb f ≤ ∑ S ∈ (univ : Finset (Fin n)).powersetCard 1, G S := by
  have hmap : (univ : Finset (Fin n)).powersetCard 1 =
      univ.map ⟨fun i ↦ {i}, singleton_injective⟩ := by
    ext S
    simp only [mem_powersetCard, subset_univ, true_and, mem_map, Function.Embedding.coeFn_mk,
      card_eq_one]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, mem_univ i, hi.symm⟩, fun ⟨i, _, hi⟩ ↦ ⟨i, hi.symm⟩⟩
  rw [hmap, sum_map]
  simp only [Function.Embedding.coeFn_mk, h1, ← mul_sum]
  have hmaj := sum_expect_mul_majority_sub_ge hn f
  nlinarith

/-- Level-2 lower bound in `lem:gap` (`main.tex:568-595`): valid for all odd `n ≥ 3`. -/
theorem gap_level_two_ge {n : ℕ} (hn : Odd n) (f : BooleanFunction n) (G : Finset (Fin n) → ℝ)
    {c : ℝ} (hc : 0 < c)
    (h2 : ∀ i j : Fin n, i ≠ j →
      c * ((1 / 4) * (𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i = x j),
          (signVal (x i) + signVal (x j)) * (signVal (majority n x) - signVal (f x))) -
        (𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i ≠ x j),
          if f x ≠ majority n x then (1 : ℝ) else 0)) ≤ G {i, j}) :
    -c * ((n : ℝ) - 1) ^ 2 / 2 * disagreementProb f ≤
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2, G S := by
  suffices h2x :
      -c * ((n : ℝ) - 1) ^ 2 * disagreementProb f ≤
        ∑ i : Fin n, ∑ j ∈ univ.erase i, G {i, j} by
    have ht := two_mul_sum_powersetCard_two G
    linarith
  have hn1 : 1 ≤ n := by obtain ⟨k, rfl⟩ := hn; omega
  have hpart1 :
      2 * c * ((n : ℝ) - 1) * disagreementProb f ≤
        ∑ i : Fin n, ∑ j ∈ univ.erase i,
          c * ((1 / 4) * (𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i = x j),
            (signVal (x i) + signVal (x j)) * (signVal (majority n x) - signVal (f x)))) := by
    have hdrop (i j : Fin n) (hij : i ≠ j) :
        (1 / 4) * (𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i = x j),
            (signVal (x i) + signVal (x j)) * (signVal (majority n x) - signVal (f x))) =
          (1 / 2) * (𝔼 x : BitString n,
            (signVal (x i) + signVal (x j)) * (signVal (majority n x) - signVal (f x))) := by
      have hsp := expect_eq_half_filter_eq_add_ne hij
        (fun x ↦ (signVal (x i) + signVal (x j)) * (signVal (majority n x) - signVal (f x)))
      have hzero :
          (𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i ≠ x j),
            (signVal (x i) + signVal (x j)) * (signVal (majority n x) - signVal (f x))) = 0 := by
        refine expect_eq_zero fun x hx ↦ ?_
        have hne := (mem_filter.1 hx).2
        cases hxi : x i <;> cases hxj : x j <;> simp [hxi, hxj] at hne ⊢
      rw [hzero, mul_zero, add_zero] at hsp
      linarith
    have hsum_eq :
        (∑ i : Fin n, ∑ j ∈ univ.erase i,
          c * ((1 / 4) * (𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i = x j),
            (signVal (x i) + signVal (x j)) * (signVal (majority n x) - signVal (f x))))) =
        c * ((n : ℝ) - 1) *
          ∑ i : Fin n, 𝔼 x : BitString n,
            signVal (x i) * (signVal (majority n x) - signVal (f x)) := by
      have hinner :
          (∑ i : Fin n, ∑ j ∈ univ.erase i,
            (𝔼 x : BitString n,
              (signVal (x i) + signVal (x j)) * (signVal (majority n x) - signVal (f x)))) =
          2 * ((n : ℝ) - 1) *
            ∑ i : Fin n, 𝔼 x : BitString n,
              signVal (x i) * (signVal (majority n x) - signVal (f x)) := by
        have hsplit (i j : Fin n) :
            (𝔼 x : BitString n,
              (signVal (x i) + signVal (x j)) * (signVal (majority n x) - signVal (f x))) =
            (𝔼 x : BitString n, signVal (x i) * (signVal (majority n x) - signVal (f x))) +
            (𝔼 x : BitString n, signVal (x j) * (signVal (majority n x) - signVal (f x))) := by
          rw [← expect_add_distrib]
          refine expect_congr rfl fun x _ ↦ by ring
        simp_rw [hsplit, sum_add_distrib]
        let A : Fin n → ℝ := fun i ↦
          𝔼 x : BitString n, signVal (x i) * (signVal (majority n x) - signVal (f x))
        have hcard (i : Fin n) : ((univ.erase i).card : ℝ) = (n : ℝ) - 1 := by
          rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
            Nat.cast_sub hn1, Nat.cast_one]
        have hleft : ∑ i : Fin n, ∑ _j ∈ univ.erase i, A i = ((n : ℝ) - 1) * ∑ i : Fin n, A i := by
          simp_rw [sum_const, nsmul_eq_mul, hcard, ← mul_sum]
        have hright :
            ∑ i : Fin n, ∑ j ∈ univ.erase i, A j = ((n : ℝ) - 1) * ∑ j : Fin n, A j := by
          simp_rw [sum_erase_eq_sub (mem_univ _), sum_sub_distrib, sum_const, card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring
        change (∑ i : Fin n, ∑ _j ∈ univ.erase i, A i) + (∑ i : Fin n, ∑ j ∈ univ.erase i, A j) =
          2 * ((n : ℝ) - 1) * ∑ i : Fin n, A i
        rw [hleft, hright]
        ring
      calc ∑ i : Fin n, ∑ j ∈ univ.erase i,
              c * ((1 / 4) * (𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i = x j),
                (signVal (x i) + signVal (x j)) * (signVal (majority n x) - signVal (f x))))
          = ∑ i : Fin n, ∑ j ∈ univ.erase i,
              (c * (1 / 2)) * (𝔼 x : BitString n,
                (signVal (x i) + signVal (x j)) * (signVal (majority n x) - signVal (f x))) := by
            refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j hj ↦ ?_
            rw [hdrop i j (mem_erase.1 hj).1.symm]; ring
        _ = (c * (1 / 2)) * ∑ i : Fin n, ∑ j ∈ univ.erase i,
              (𝔼 x : BitString n,
                (signVal (x i) + signVal (x j)) * (signVal (majority n x) - signVal (f x))) := by
            simp_rw [← mul_sum]
        _ = _ := by rw [hinner]; ring
    rw [hsum_eq]
    have hmaj := sum_expect_mul_majority_sub_ge hn f
    have hn1r : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    have hcn : 0 ≤ c * ((n : ℝ) - 1) := mul_nonneg hc.le hn1r
    nlinarith
  have hpart2 :
      ∑ i : Fin n, ∑ j ∈ univ.erase i,
          (𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i ≠ x j),
            if f x ≠ majority n x then (1 : ℝ) else 0) ≤
        ((n : ℝ) ^ 2 - 1) * disagreementProb f := by
    have hcond (i j : Fin n) (hij : i ≠ j) :
        (𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i ≠ x j),
            if f x ≠ majority n x then (1 : ℝ) else 0) =
          2 * (𝔼 x : BitString n,
            if f x ≠ majority n x ∧ x i ≠ x j then (1 : ℝ) else 0) := by
      have hsp := expect_eq_half_filter_eq_add_ne hij
        (fun x ↦ if f x ≠ majority n x ∧ x i ≠ x j then (1 : ℝ) else 0)
      have hzero :
          (𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i = x j),
            if f x ≠ majority n x ∧ x i ≠ x j then (1 : ℝ) else 0) = 0 := by
        refine expect_eq_zero fun x hx ↦ ?_
        simp [(mem_filter.1 hx).2]
      have hsame :
          (𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i ≠ x j),
            if f x ≠ majority n x ∧ x i ≠ x j then (1 : ℝ) else 0) =
          (𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i ≠ x j),
            if f x ≠ majority n x then (1 : ℝ) else 0) :=
        expect_congr rfl fun x hx ↦ by simp [(mem_filter.1 hx).2]
      rw [hzero, mul_zero, zero_add, hsame] at hsp
      linarith
    have hrew :
        (∑ i : Fin n, ∑ j ∈ univ.erase i,
          (𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i ≠ x j),
            if f x ≠ majority n x then (1 : ℝ) else 0)) =
        𝔼 x : BitString n,
          (if f x ≠ majority n x then (1 : ℝ) else 0) *
            (2 * (∑ i : Fin n, ∑ j ∈ univ.erase i, if x i ≠ x j then (1 : ℝ) else 0)) := by
      calc ∑ i : Fin n, ∑ j ∈ univ.erase i,
              (𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i ≠ x j),
                if f x ≠ majority n x then (1 : ℝ) else 0)
          = ∑ i : Fin n, ∑ j ∈ univ.erase i,
              (𝔼 x : BitString n,
                (if f x ≠ majority n x then (1 : ℝ) else 0) *
                  (2 * if x i ≠ x j then (1 : ℝ) else 0)) := by
            refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j hj ↦ ?_
            rw [hcond i j (mem_erase.1 hj).1.symm, mul_expect]
            refine expect_congr rfl fun x _ ↦ by split_ifs <;> simp_all
        _ = ∑ i : Fin n, 𝔼 x : BitString n, ∑ j ∈ univ.erase i,
              (if f x ≠ majority n x then (1 : ℝ) else 0) *
                (2 * if x i ≠ x j then (1 : ℝ) else 0) := by
            refine sum_congr rfl fun i _ ↦ (expect_sum_comm _ _ _).symm
        _ = 𝔼 x : BitString n, ∑ i : Fin n, ∑ j ∈ univ.erase i,
              (if f x ≠ majority n x then (1 : ℝ) else 0) *
                (2 * if x i ≠ x j then (1 : ℝ) else 0) := (expect_sum_comm _ _ _).symm
        _ = _ := by
            refine expect_congr rfl fun x _ ↦ ?_
            simp_rw [← mul_sum]
    rw [hrew, disagreementProb_eq_expect, mul_expect]
    refine expect_le_expect fun x _ ↦ ?_
    have hcnt :
        ∑ i : Fin n, ∑ j ∈ univ.erase i, (if x i ≠ x j then (1 : ℝ) else 0) =
          2 * (weight x : ℝ) * ((n : ℝ) - (weight x : ℝ)) := by
      have h1 :
          ∑ i : Fin n, ∑ j ∈ univ.erase i, (if x i ≠ x j then (1 : ℝ) else 0) =
            ∑ i : Fin n, ∑ j : Fin n, (if x i ≠ x j then (1 : ℝ) else 0) := by
        refine sum_congr rfl fun i _ ↦ ?_
        rw [← sum_erase_add _ _ (mem_univ i)]
        simp
      rw [h1]
      have h2 (i : Fin n) :
          ∑ j : Fin n, (if x i ≠ x j then (1 : ℝ) else 0) =
            if x i = true then (n : ℝ) - (weight x : ℝ) else (weight x : ℝ) := by
        cases hxi : x i
        · simp only [Bool.false_eq_true, ↓reduceIte]
          simp only [ne_eq, eq_comm (a := false), Bool.not_eq_false]
          rw [sum_boole, weight]
        · simp only [↓reduceIte, ne_eq, eq_comm (a := true), Bool.not_eq_true]
          rw [sum_boole, card_filter_eq_false_eq_card_sub_weight, Fintype.card_fin,
            Nat.cast_sub (weight_le_length x)]
      simp_rw [h2, sum_ite, sum_const, nsmul_eq_mul]
      have hc1 : (#{i : Fin n | x i = true} : ℝ) = (weight x : ℝ) := rfl
      have hc2 : (#{i : Fin n | ¬ x i = true} : ℝ) = (n : ℝ) - (weight x : ℝ) := by
        have : #{i : Fin n | ¬ x i = true} = #{i : Fin n | x i = false} := by
          simp [Bool.not_eq_true]
        rw [this, card_filter_eq_false_eq_card_sub_weight, Fintype.card_fin,
          Nat.cast_sub (weight_le_length x)]
      rw [hc1, hc2]
      ring
    have hbound : 2 * (2 * (weight x : ℝ) * ((n : ℝ) - (weight x : ℝ))) ≤ (n : ℝ) ^ 2 - 1 := by
      obtain ⟨k, rfl⟩ := hn
      have hodd : (1 : ℤ) ≤ (((2 * k + 1 : ℕ) : ℤ) - 2 * (weight x : ℤ)) ^ 2 := by
        have hne : ((2 * k + 1 : ℕ) : ℤ) - 2 * (weight x : ℤ) ≠ 0 := by omega
        have habs : 1 ≤ |((2 * k + 1 : ℕ) : ℤ) - 2 * (weight x : ℤ)| := Int.one_le_abs hne
        nlinarith [sq_abs (((2 * k + 1 : ℕ) : ℤ) - 2 * (weight x : ℤ))]
      have hoddR : (1 : ℝ) ≤ (((2 * k + 1 : ℕ) : ℝ) - 2 * (weight x : ℝ)) ^ 2 := by
        have hcast : ((2 * k + 1 : ℕ) : ℝ) - 2 * (weight x : ℝ) =
            ((((2 * k + 1 : ℕ) : ℤ) - 2 * (weight x : ℤ)) : ℝ) := by push_cast; ring
        rw [hcast]
        exact_mod_cast hodd
      nlinarith
    rw [hcnt]
    split_ifs
    · linarith
    · simp
  have hsum_le :
      (∑ i : Fin n, ∑ j ∈ univ.erase i,
          c * ((1 / 4) * (𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i = x j),
            (signVal (x i) + signVal (x j)) * (signVal (majority n x) - signVal (f x))))) -
        c * (∑ i : Fin n, ∑ j ∈ univ.erase i,
          (𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i ≠ x j),
            if f x ≠ majority n x then (1 : ℝ) else 0)) ≤
      ∑ i : Fin n, ∑ j ∈ univ.erase i, G {i, j} := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun j hj ↦ ?_
    have := h2 i j (mem_erase.1 hj).1.symm
    linarith
  have hcomb :
      2 * c * ((n : ℝ) - 1) * disagreementProb f - c * (((n : ℝ) ^ 2 - 1) * disagreementProb f) =
        -c * ((n : ℝ) - 1) ^ 2 * disagreementProb f := by ring
  nlinarith

/-- Quantitative lower bound in **Lemma `lem:gap`** (`main.tex:608`). -/
theorem gap_ge_qvalue {n : ℕ} (hn : Odd n) (hn5 : 5 ≤ n) (f : BooleanFunction n)
    (G : Finset (Fin n) → ℝ) {c : ℝ} (hc : 0 < c)
    (h1 : ∀ i : Fin n, G {i} = c * 𝔼 x, signVal (x i) * (signVal (majority n x) - signVal (f x)))
    (h2 : ∀ i j : Fin n, i ≠ j →
      c * ((1 / 4) * (𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i = x j),
          (signVal (x i) + signVal (x j)) * (signVal (majority n x) - signVal (f x))) -
        (𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i ≠ x j),
          if f x ≠ majority n x then (1 : ℝ) else 0)) ≤ G {i, j})
    (h3 : ∀ S : Finset (Fin n), 3 ≤ S.card → -2 * c * disagreementProb f ≤ G S)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    c * disagreementProb f * q *
      (2 * (1 - q) ^ (n - 1) - q * (1 - q) ^ (n - 2) * ((n : ℝ) - 1) ^ 2 / 2 -
        q ^ 2 * (2 * (n.choose 3 : ℝ))) ≤ gapFunctional q G := by
  have h1q : 0 ≤ 1 - q := by linarith
  have hsplit :
      gapFunctional q G =
        q * (1 - q) ^ (n - 1) * (∑ S ∈ (univ : Finset (Fin n)).powersetCard 1, G S) +
        q ^ 2 * (1 - q) ^ (n - 2) * (∑ S ∈ (univ : Finset (Fin n)).powersetCard 2, G S) +
        ∑ k ∈ Icc 3 n, q ^ k * (1 - q) ^ (n - k) * ∑ S ∈ univ.powersetCard k, G S := by
    unfold gapFunctional
    have hIcc : Icc 1 n = insert 1 (insert 2 (Icc 3 n)) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp), sum_insert (by simp), pow_one, add_assoc]
  have hk1 :
      q * (1 - q) ^ (n - 1) * (2 * c * disagreementProb f) ≤
        q * (1 - q) ^ (n - 1) * ∑ S ∈ (univ : Finset (Fin n)).powersetCard 1, G S :=
    mul_le_mul_of_nonneg_left (gap_level_one_ge hn f G hc h1) (by positivity)
  have hk2 :
      q ^ 2 * (1 - q) ^ (n - 2) * (-c * ((n : ℝ) - 1) ^ 2 / 2 * disagreementProb f) ≤
        q ^ 2 * (1 - q) ^ (n - 2) * ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2, G S :=
    mul_le_mul_of_nonneg_left (gap_level_two_ge hn f G hc h2) (by positivity)
  have hk3 :
      -2 * c * disagreementProb f * ((n.choose 3 : ℝ) * q ^ 3) ≤
        ∑ k ∈ Icc 3 n, q ^ k * (1 - q) ^ (n - k) * ∑ S ∈ univ.powersetCard k, G S := by
    have hstep1 :
        ∑ k ∈ Icc 3 n, q ^ k * (1 - q) ^ (n - k) *
          ((n.choose k : ℝ) * (-2 * c * disagreementProb f)) ≤
        ∑ k ∈ Icc 3 n, q ^ k * (1 - q) ^ (n - k) * ∑ S ∈ univ.powersetCard k, G S := by
      refine sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (n.choose k : ℝ) * (-2 * c * disagreementProb f)
          = ∑ _S ∈ (univ : Finset (Fin n)).powersetCard k, (-2 * c * disagreementProb f) := by
            rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ S ∈ univ.powersetCard k, G S :=
            sum_le_sum fun S hS ↦ h3 S ((mem_powersetCard.1 hS).2 ▸ (mem_Icc.1 hk).1)
    have hstep2 :
        ∑ k ∈ Icc 3 n, q ^ k * (1 - q) ^ (n - k) *
          ((n.choose k : ℝ) * (-2 * c * disagreementProb f)) =
        (-2 * c * disagreementProb f) *
          ∑ k ∈ Icc 3 n, (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ ↦ by ring
    have htail := sum_choose_tail_le (by omega : 3 ≤ n) hq0 hq1
    have hneg : -2 * c * disagreementProb f ≤ 0 := by
      have := disagreementProb_nonneg f
      nlinarith
    have hmul := mul_le_mul_of_nonpos_left htail hneg
    linarith
  rw [hsplit]
  linarith [show c * disagreementProb f * q *
      (2 * (1 - q) ^ (n - 1) - q * (1 - q) ^ (n - 2) * ((n : ℝ) - 1) ^ 2 / 2 -
        q ^ 2 * (2 * (n.choose 3 : ℝ))) =
      q * (1 - q) ^ (n - 1) * (2 * c * disagreementProb f) +
      q ^ 2 * (1 - q) ^ (n - 2) * (-c * ((n : ℝ) - 1) ^ 2 / 2 * disagreementProb f) +
      (-2 * c * disagreementProb f * ((n.choose 3 : ℝ) * q ^ 3)) by ring]

/-- **Lemma `lem:gap` (`main.tex:546-558`)**: under (i)–(iii) with `c > 0`, odd `n ≥ 5`,
`f ≠ majority n`, and `0 < q < 4 / ((n + 7)(n - 1))`, we have `G_q[f] > 0`. -/
theorem gap_pos_of_bounds {n : ℕ} (hn : Odd n) (hn5 : 5 ≤ n) {f : BooleanFunction n}
    (hf_ne : f ≠ majority n) (G : Finset (Fin n) → ℝ) {c : ℝ} (hc : 0 < c)
    (h1 : ∀ i : Fin n, G {i} = c * 𝔼 x, signVal (x i) * (signVal (majority n x) - signVal (f x)))
    (h2 : ∀ i j : Fin n, i ≠ j →
      c * ((1 / 4) * (𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i = x j),
          (signVal (x i) + signVal (x j)) * (signVal (majority n x) - signVal (f x))) -
        (𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i ≠ x j),
          if f x ≠ majority n x then (1 : ℝ) else 0)) ≤ G {i, j})
    (h3 : ∀ S : Finset (Fin n), 3 ≤ S.card → -2 * c * disagreementProb f ≤ G S)
    {q : ℝ} (hq0 : 0 < q) (hq : q < gammaThreshold n) :
    0 < gapFunctional q G := by
  have hnr : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
  have hq1 : q ≤ 1 := by
    have hd : (48 : ℝ) ≤ ((n : ℝ) + 7) * ((n : ℝ) - 1) := by nlinarith
    have hlt : gammaThreshold n ≤ 4 / 48 := by
      rw [gammaThreshold_val]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd
    linarith
  have hge := gap_ge_qvalue hn hn5 f G hc h1 h2 h3 hq0.le hq1
  have hqv := qvalue_pos hn5 hq
  have hmu : 0 < disagreementProb f := (disagreementProb_pos_iff f).2 hf_ne
  exact lt_of_lt_of_le (mul_pos (mul_pos (mul_pos hc hmu) hq0) hqv) hge

/-- **Lemma `lem:small` (`main.tex:677-681`)**: for any event `C : Finset (BitString n)` and any
`[-1, 1]`-bounded function `g : BitString n → ℝ`,
`𝔼_{x ∈ C} [(Maj_n(x) - f(x)) g(x)] ≥ -2 Pr[x ∈ E_f | x ∈ C]`. -/
theorem expect_majority_sub_mul_decoder_ge {n : ℕ} (f : BooleanFunction n)
    (C : Finset (BitString n)) (g : BitString n → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    -2 * (𝔼 x ∈ C, if f x ≠ majority n x then (1 : ℝ) else 0) ≤
      𝔼 x ∈ C, (signVal (majority n x) - signVal (f x)) * g x := by
  rw [mul_expect]
  refine expect_le_expect fun x _ ↦ ?_
  by_cases hfx : f x = majority n x
  · simp [hfx]
  · simp only [ne_eq, hfx, not_false_eq_true, ↓reduceIte, mul_one]
    have hbd := abs_le.1 (hg x)
    cases h1 : f x <;> cases h2 : majority n x <;>
      simp [h1, h2] at hfx ⊢ <;> linarith

end Papers.arxiv_2604_06590
