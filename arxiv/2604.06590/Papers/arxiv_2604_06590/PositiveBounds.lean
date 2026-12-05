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

public import Papers.arxiv_2604_06590.GapLemma
import CslibFrontier.Foundations.BooleanAnalysis.Majority
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive Regimes for Correlation Distillation Conjectures (`arXiv:2604.06590`, Section 5.2)

This module proves Section 5.2 and Theorem `thm:main-example` (`main.tex:304-317`) of
*When Majority Fails: Tight Bounds for Correlation Distillation Conjectures* (`arXiv:2604.06590`),
together with a counterexample theorem (`gammaPrimeThreshold_lt_two_div_sq`) documenting the
reversed inline algebraic inequality `γ'_n ≥ 2 / n^2` at `main.tex:315`.

## Main definitions

* `Papers.arxiv_2604_06590.stabSubsetGap`: subset gap `G_S(f)` for `Stab_{1 - 2q}[f] - Stab[Maj]`.
* `Papers.arxiv_2604_06590.canonicalOptimalDecoder`: explicit optimal decoder `g⋆` with
  canonical tie-breaking on masks of sizes `1` and `2`.
* `Papers.arxiv_2604_06590.erasureSubsetGap`: subset gap `G_S(f)` for `Φ_p[Maj] - Φ_p[f]`.

## Main results

* `Papers.arxiv_2604_06590.main_example_stab`: Theorem `thm:main-example` (i).
* `Papers.arxiv_2604_06590.main_example_erasure_unate`: Theorem `thm:main-example` (ii).
* `Papers.arxiv_2604_06590.main_example_erasure_general`: Theorem `thm:main-example` (iii).
* `Papers.arxiv_2604_06590.main_example`: combined Theorem `thm:main-example` (i)–(iii).
* `Papers.arxiv_2604_06590.gammaPrimeThreshold_lt_two_div_sq`: counterexample to the reversed
  inline inequality `γ'_n ≥ 2 / n^2` at `main.tex:315`.
-/

public section

namespace Papers.arxiv_2604_06590

open Cslib Cslib.BitString Finset
open scoped BigOperators

/-! ### Bounds on the Gaps for `Stab_ρ` -/

/-- Subset gap `G_S(f) = 𝔼_x [f(x) f(x^{⊕ S}) - Maj_n(x) Maj_n(x^{⊕ S})]` for noise stability
(`main.tex:622-624`). -/
noncomputable def stabSubsetGap {n : ℕ} (f : BooleanFunction n) (S : Finset (Fin n)) : ℝ :=
  𝔼 x : BitString n,
    (signVal (f x) * signVal (f (flipOn S x)) -
      signVal (majority n x) * signVal (majority n (flipOn S x)))

/-- Absolute-difference rewriting of `stabSubsetGap` (`main.tex:624`). -/
theorem stabSubsetGap_eq_abs {n : ℕ} (f : BooleanFunction n) (S : Finset (Fin n)) :
    stabSubsetGap f S =
      𝔼 x : BitString n,
        (|signVal (majority n x) - signVal (majority n (flipOn S x))| -
          |signVal (f x) - signVal (f (flipOn S x))|) := by
  unfold stabSubsetGap
  refine expect_congr rfl fun x _ ↦ ?_
  cases f x <;> cases f (flipOn S x) <;> cases majority n x <;>
    cases majority n (flipOn S x) <;> norm_num

/-- `Stab_{1 - 2q}[f] - Stab_{1 - 2q}[Maj_n]` equals `gapFunctional q (stabSubsetGap f)`
(`main.tex:618`). -/
theorem noiseStability_sub_majority_eq_gap {n : ℕ} (f : BooleanFunction n) (q : ℝ) :
    noiseStability (1 - 2 * q) (fun x ↦ signVal (f x)) -
      noiseStability (1 - 2 * q) (fun x ↦ signVal (majority n x)) =
      gapFunctional q (stabSubsetGap f) := by
  rw [noiseStability_eq_bernoulliAverage_expect, noiseStability_eq_bernoulliAverage_expect,
    ← bernoulliAverage_sub]
  have hpt (P : BitString n) :
      (𝔼 x, signVal (f x) * signVal (f (x + P))) -
        (𝔼 x, signVal (majority n x) * signVal (majority n (x + P))) =
        stabSubsetGap f (univ.filter fun i ↦ P i = true) := by
    rw [← expect_sub_distrib, stabSubsetGap]
    refine expect_congr rfl fun x _ ↦ ?_
    have hflip : x + P = flipOn (univ.filter fun i ↦ P i = true) x := by
      rw [← add_indicator_eq_flipOn, mask_eq_decide_mem_filter]
    rw [hflip]
  simp_rw [hpt]
  rw [bernoulliAverage_eq_sum_powersetCard, Fintype.card_fin]
  have hzero : ∑ S ∈ (univ : Finset (Fin n)).powersetCard 0, stabSubsetGap f S = 0 := by
    rw [powersetCard_zero, sum_singleton, stabSubsetGap]
    refine expect_eq_zero fun x _ ↦ ?_
    simp [signVal_mul_self]
  rw [sum_range_eq_add_Ico _ (Nat.zero_lt_succ n), hzero, mul_zero, zero_add, gapFunctional_eq_sum]
  exact sum_congr (by ext k; simp only [mem_Ico, mem_Icc]; omega) fun _ _ ↦ rfl

private theorem signVal_antitone_of_le {a b : Bool} (h : a ≤ b) : signVal b ≤ signVal a := by
  cases a <;> cases b
  · norm_num
  · norm_num
  · exact absurd h (by decide)
  · norm_num

/-- Monotone Boolean function `|h(x) - h(x^{⊕ i})|` identity for `|S| = 1` (`main.tex:629`). -/
theorem stabSubsetGap_singleton_of_monotone {n : ℕ} {f : BooleanFunction n} (hf : Monotone f)
    (i : Fin n) :
    stabSubsetGap f {i} =
      2 * 𝔼 x : BitString n, signVal (x i) * (signVal (majority n x) - signVal (f x)) := by
  have hmono_abs (h : BooleanFunction n) (hh : Monotone h) :
      𝔼 x : BitString n, |signVal (h x) - signVal (h (flipOn {i} x))| =
        2 * 𝔼 x : BitString n, signVal (x i) * signVal (h x) := by
    have hpt (x : BitString n) :
        |signVal (h x) - signVal (h (flipOn {i} x))| =
          signVal (x i) * (signVal (h x) - signVal (h (flipOn {i} x))) := by
      rw [flipOn_singleton]
      cases hxi : x i
      · have hle : h x ≤ h (Function.update x i true) := by
          refine hh fun j ↦ ?_
          by_cases hj : j = i
          · subst hj; simp [hxi]
          · simp [hj]
        have hsv := signVal_antitone_of_le hle
        simp [abs_of_nonneg (sub_nonneg.2 hsv)]
      · have hle : h (Function.update x i false) ≤ h x := by
          refine hh fun j ↦ ?_
          by_cases hj : j = i
          · subst hj; simp [hxi]
          · simp [hj]
        have hsv := signVal_antitone_of_le hle
        simp [abs_of_nonpos (sub_nonpos.2 hsv)]
    simp_rw [hpt, mul_sub, expect_sub_distrib]
    have hflip :
        𝔼 x : BitString n, signVal (x i) * signVal (h (flipOn {i} x)) =
          -𝔼 x : BitString n, signVal (x i) * signVal (h x) := by
      rw [← expect_neg_distrib, ← expect_update_not i]
      refine expect_congr rfl fun x _ ↦ ?_
      rw [flipOn_singleton, Function.update_idem, Function.update_self, Bool.not_not,
        Function.update_eq_self, signVal_not]
      ring
    rw [hflip]
    ring
  rw [stabSubsetGap_eq_abs, expect_sub_distrib, hmono_abs (majority n) monotone_majority,
    hmono_abs f hf, ← mul_sub, ← expect_sub_distrib]
  congr 1
  refine expect_congr rfl fun x _ ↦ by ring

/-- Pair bound for `stabSubsetGap` on monotone `f` (`main.tex:630-648`, `c = 2`). -/
theorem stabSubsetGap_pair_ge_of_monotone {n : ℕ} {f : BooleanFunction n} (hf : Monotone f)
    {i j : Fin n} (hij : i ≠ j) :
    2 * ((1 / 4) * (𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i = x j),
        (signVal (x i) + signVal (x j)) * (signVal (majority n x) - signVal (f x))) -
      (𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i ≠ x j),
        if f x ≠ majority n x then (1 : ℝ) else 0)) ≤ stabSubsetGap f {i, j} := by
  rw [stabSubsetGap_eq_abs, expect_eq_half_filter_eq_add_ne hij]
  have heq_part :
      (1 / 2) * (𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i = x j),
        (|signVal (majority n x) - signVal (majority n (flipOn {i, j} x))| -
          |signVal (f x) - signVal (f (flipOn {i, j} x))|)) =
      (1 / 2) * (𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i = x j),
        (signVal (x i) + signVal (x j)) * (signVal (majority n x) - signVal (f x))) := by
    have hmono2 (h : BooleanFunction n) (hh : Monotone h) :
        𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i = x j),
          |signVal (h x) - signVal (h (flipOn {i, j} x))| =
        𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i = x j),
          (signVal (x i) + signVal (x j)) * signVal (h x) := by
      have hpt (x : BitString n) (hx : x ∈ univ.filter fun x : BitString n ↦ x i = x j) :
          |signVal (h x) - signVal (h (flipOn {i, j} x))| =
            ((signVal (x i) + signVal (x j)) / 2) *
              (signVal (h x) - signVal (h (flipOn {i, j} x))) := by
        have hxy := (mem_filter.1 hx).2
        cases hxi : x i
        · have hxj : x j = false := hxy.symm.trans hxi
          have hle : h x ≤ h (flipOn {i, j} x) := by
            refine hh fun k ↦ ?_
            by_cases hk1 : k = i
            · subst hk1; simp [flipOn, hxi]
            · by_cases hk2 : k = j
              · subst hk2; simp [flipOn, hxj]
              · simp [flipOn, hk1, hk2]
          rw [abs_of_nonneg (sub_nonneg.2 (signVal_antitone_of_le hle)), hxj, signVal_false]
          ring
        · have hxj : x j = true := hxy.symm.trans hxi
          have hle : h (flipOn {i, j} x) ≤ h x := by
            refine hh fun k ↦ ?_
            by_cases hk1 : k = i
            · subst hk1; simp [flipOn, hxi]
            · by_cases hk2 : k = j
              · subst hk2; simp [flipOn, hxj]
              · simp [flipOn, hk1, hk2]
          rw [abs_of_nonpos (sub_nonpos.2 (signVal_antitone_of_le hle)), hxj, signVal_true]
          ring
      rw [expect_congr rfl hpt]
      simp_rw [mul_sub, expect_sub_distrib]
      have hflip :
          (𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i = x j),
            ((signVal (x i) + signVal (x j)) / 2) * signVal (h (flipOn {i, j} x))) =
          -(𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i = x j),
            ((signVal (x i) + signVal (x j)) / 2) * signVal (h x)) := by
        rw [← expect_neg_distrib]
        refine expect_nbij' (flipOn {i, j}) (flipOn {i, j}) ?_ ?_
          (fun x _ ↦ flipOn_flipOn {i, j} x) (fun x _ ↦ flipOn_flipOn {i, j} x) ?_
        · intro x hx; exact mem_filter.2 ⟨mem_univ _, by simp [flipOn, (mem_filter.1 hx).2]⟩
        · intro x hx; exact mem_filter.2 ⟨mem_univ _, by simp [flipOn, (mem_filter.1 hx).2]⟩
        · intro x _
          simp only [flipOn_apply, mem_insert, mem_singleton, true_or, ↓reduceIte, or_true,
            signVal_not]
          ring
      rw [hflip, sub_neg_eq_add, ← expect_add_distrib]
      refine expect_congr rfl fun x _ ↦ by ring
    rw [expect_sub_distrib, hmono2 (majority n) monotone_majority, hmono2 f hf,
      ← expect_sub_distrib]
    congr 1
    refine expect_congr rfl fun x _ ↦ by ring
  have hne_part :
      -2 * (𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i ≠ x j),
          if f x ≠ majority n x then (1 : ℝ) else 0) ≤
        (1 / 2) * (𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i ≠ x j),
          (|signVal (majority n x) - signVal (majority n (flipOn {i, j} x))| -
            |signVal (f x) - signVal (f (flipOn {i, j} x))|)) := by
    have hmaj_inv (x : BitString n) (hx : x ∈ univ.filter fun x : BitString n ↦ x i ≠ x j) :
        majority n (flipOn {i, j} x) = majority n x := by
      have hne := (mem_filter.1 hx).2
      have hweq : weight (flipOn {i, j} x) = weight x := by
        simp only [weight_eq_sum_toNat]
        have hpair (z : BitString n) :
            ∑ k : Fin n, (z k).toNat =
              (z j).toNat + ((z i).toNat + ∑ k ∈ (univ.erase j).erase i, (z k).toNat) := by
          rw [← add_sum_erase _ _ (mem_univ j),
            ← add_sum_erase _ _ (mem_erase.2 ⟨hij, mem_univ i⟩)]
        rw [hpair (flipOn {i, j} x), hpair x]
        have hrest :
            ∑ k ∈ (univ.erase j).erase i, (flipOn {i, j} x k).toNat =
              ∑ k ∈ (univ.erase j).erase i, (x k).toNat := by
          refine sum_congr rfl fun k hk ↦ ?_
          have hki : k ≠ i := (mem_erase.1 hk).1
          have hkj : k ≠ j := (mem_erase.1 (mem_erase.1 hk).2).1
          simp [flipOn, hki, hkj]
        rw [hrest]
        simp only [flipOn_apply, mem_insert, mem_singleton, true_or, ↓reduceIte, or_true]
        cases h1 : x i <;> cases h2 : x j <;> simp [h1, h2] at hne ⊢
      exact isSymmetric_majority _ _ hweq
    have hpt (x : BitString n) (hx : x ∈ univ.filter fun x : BitString n ↦ x i ≠ x j) :
        -2 * ((if f x ≠ majority n x then (1 : ℝ) else 0) +
            (if f (flipOn {i, j} x) ≠ majority n (flipOn {i, j} x) then (1 : ℝ) else 0)) ≤
          |signVal (majority n x) - signVal (majority n (flipOn {i, j} x))| -
            |signVal (f x) - signVal (f (flipOn {i, j} x))| := by
      rw [hmaj_inv x hx, sub_self, abs_zero, zero_sub]
      by_cases h1 : f x = majority n x
      · by_cases h2 : f (flipOn {i, j} x) = majority n x
        · simp [h1, h2]
        · simp only [ne_eq, h1, not_true_eq_false, ↓reduceIte, h2, not_false_eq_true, zero_add,
            mul_one, neg_le_neg_iff]
          cases majority n x <;> cases f (flipOn {i, j} x) <;> norm_num
      · simp only [ne_eq, h1, not_false_eq_true, ↓reduceIte]
        have hnn : (0 : ℝ) ≤ if f (flipOn {i, j} x) ≠ majority n x then 1 else 0 := by
          split_ifs <;> norm_num
        have hle2 : |signVal (f x) - signVal (f (flipOn {i, j} x))| ≤ 2 := by
          cases f x <;> cases f (flipOn {i, j} x) <;> norm_num
        linarith
    have hflip_eq :
        (𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i ≠ x j),
          if f (flipOn {i, j} x) ≠ majority n (flipOn {i, j} x) then (1 : ℝ) else 0) =
        (𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i ≠ x j),
          if f x ≠ majority n x then (1 : ℝ) else 0) := by
      refine expect_nbij' (flipOn {i, j}) (flipOn {i, j}) ?_ ?_
        (fun x _ ↦ flipOn_flipOn {i, j} x) (fun x _ ↦ flipOn_flipOn {i, j} x)
        (fun _ _ ↦ rfl)
      · intro x hx
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        simp only [flipOn_apply, mem_insert, mem_singleton, true_or, ↓reduceIte, or_true]
        have hne := (mem_filter.1 hx).2
        cases h1 : x i <;> cases h2 : x j <;> simp [h1, h2] at hne ⊢
      · intro x hx
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        simp only [flipOn_apply, mem_insert, mem_singleton, true_or, ↓reduceIte, or_true]
        have hne := (mem_filter.1 hx).2
        cases h1 : x i <;> cases h2 : x j <;> simp [h1, h2] at hne ⊢
    have hle := expect_le_expect hpt
    simp_rw [← mul_expect, expect_add_distrib, hflip_eq] at hle
    linarith
  linarith

/-- Higher-order subset bound for `stabSubsetGap` (`main.tex:649-655`, `c = 2`). -/
theorem stabSubsetGap_ge {n : ℕ} (f : BooleanFunction n) (S : Finset (Fin n)) :
    -4 * disagreementProb f ≤ stabSubsetGap f S := by
  rw [stabSubsetGap_eq_abs, disagreementProb_eq_expect]
  have hpt (x : BitString n) :
      -2 * ((if f x ≠ majority n x then (1 : ℝ) else 0) +
          (if f (flipOn S x) ≠ majority n (flipOn S x) then (1 : ℝ) else 0)) ≤
        |signVal (majority n x) - signVal (majority n (flipOn S x))| -
          |signVal (f x) - signVal (f (flipOn S x))| := by
    by_cases h1 : f x = majority n x
    · by_cases h2 : f (flipOn S x) = majority n (flipOn S x)
      · simp [h1, h2]
      · simp only [ne_eq, h1, not_true_eq_false, ↓reduceIte, h2, not_false_eq_true, zero_add,
          mul_one]
        have hle2 : |signVal (majority n x) - signVal (f (flipOn S x))| ≤ 2 := by
          cases majority n x <;> cases f (flipOn S x) <;> norm_num
        linarith [abs_nonneg (signVal (majority n x) - signVal (majority n (flipOn S x)))]
    · simp only [ne_eq, h1, not_false_eq_true, ↓reduceIte]
      have hnn : (0 : ℝ) ≤ if f (flipOn S x) ≠ majority n (flipOn S x) then 1 else 0 := by
        split_ifs <;> norm_num
      have hle2 : |signVal (f x) - signVal (f (flipOn S x))| ≤ 2 := by
        cases f x <;> cases f (flipOn S x) <;> norm_num
      linarith [abs_nonneg (signVal (majority n x) - signVal (majority n (flipOn S x)))]
  have hflip_eq :
      (𝔼 x : BitString n, if f (flipOn S x) ≠ majority n (flipOn S x) then (1 : ℝ) else 0) =
        𝔼 x : BitString n, if f x ≠ majority n x then (1 : ℝ) else 0 :=
    Fintype.expect_equiv (flipOn_involutive S).toPerm _ _ fun _ ↦ rfl
  have hle := expect_le_expect (s := (univ : Finset (BitString n))) fun x _ ↦ hpt x
  simp_rw [← mul_expect, expect_add_distrib, hflip_eq] at hle
  linarith

/-- **Theorem `thm:main-example` (i) (`main.tex:304-310, 317`)**: for every odd `n ≥ 5`, every
unate Boolean function `f` (not necessarily unbiased), and every `ρ ∈ (1 - 2 γ_n, 1)`,
`Stab_ρ[Maj_n] ≤ Stab_ρ[f]`, strictly whenever `f` is not `Maj_n` up to sign flips. -/
theorem main_example_stab {n : ℕ} (hn : Odd n) (hn5 : 5 ≤ n) {f : BooleanFunction n}
    (hf : IsUnate f) {ρ : ℝ} (hρ_lo : 1 - 2 * gammaThreshold n < ρ) (hρ_hi : ρ < 1) :
    noiseStability ρ (fun x ↦ signVal (majority n x)) ≤ noiseStability ρ (fun x ↦ signVal (f x)) ∧
      (¬ IsMajorityUpToSignFlips f →
        noiseStability ρ (fun x ↦ signVal (majority n x)) <
          noiseStability ρ (fun x ↦ signVal (f x))) := by
  obtain ⟨a, hmono⟩ := exists_monotone_comp_add_of_isUnate hf
  let f' : BooleanFunction n := fun x ↦ f (x + a)
  have hstab_eq : noiseStability ρ (fun x ↦ signVal (f' x)) =
      noiseStability ρ (fun x ↦ signVal (f x)) :=
    noiseStability_comp_add ρ (fun x ↦ signVal (f x)) a
  rw [← hstab_eq]
  set q : ℝ := (1 - ρ) / 2
  have hρeq : ρ = 1 - 2 * q := by simp only [q]; ring
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq_hi : q < gammaThreshold n := by dsimp only [q]; linarith
  rw [hρeq]
  by_cases hfeq : f' = majority n
  · refine ⟨by rw [hfeq], fun hnot ↦ False.elim (hnot ?_)⟩
    exact (isMajorityUpToSignFlips_comp_add f a).1 ⟨0, by simpa [f'] using hfeq⟩
  · have hpos : 0 < gapFunctional q (stabSubsetGap f') :=
      gap_pos_of_bounds hn hn5 hfeq (stabSubsetGap f') (by norm_num : (0 : ℝ) < 2)
        (stabSubsetGap_singleton_of_monotone hmono)
        (fun i j hij ↦ stabSubsetGap_pair_ge_of_monotone hmono hij)
        (fun S _ ↦ by linarith [stabSubsetGap_ge f' S])
        hq0 hq_hi
    rw [← noiseStability_sub_majority_eq_gap f' q] at hpos
    exact ⟨by linarith, fun _ ↦ by linarith⟩

/-! ### Bounds on the Gaps for `Φ_p` -/

/-- Explicit canonical optimal decoder `g⋆` for `f`: takes the sign of `𝔼[f | x_S]` whenever
nonzero, and breaks ties on `|S| = 1` by `x_i`, on `|S| = 2` by `(x_i + x_j) / 2`, and `1`
otherwise (`main.tex:662, 676, 699`). -/
noncomputable def canonicalOptimalDecoder {n : ℕ} (f : BooleanFunction n)
    (s x : BitString n) : ℝ :=
  let m := projectionAverage (fun y ↦ signVal (f y)) s x
  if 0 < m then 1
  else if m < 0 then -1
  else if weight s = 1 then ∑ i : Fin n, if s i then signVal (x i) else 0
  else if weight s = 2 then (∑ i : Fin n, if s i then signVal (x i) else 0) / 2
  else 1

/-- `canonicalOptimalDecoder f` is an optimal decoder for `f`. -/
theorem canonicalOptimalDecoder_isOptimal {n : ℕ} (f : BooleanFunction n) :
    IsOptimalDecoder f (canonicalOptimalDecoder f) := by
  have hproj_dep (s x y : BitString n) (hxy : ∀ i, s i = true → x i = y i) :
      projectionAverage (fun z ↦ signVal (f z)) s x =
        projectionAverage (fun z ↦ signVal (f z)) s y := by
    simp only [projectionAverage]
    refine expect_congr rfl fun z _ ↦ congrArg (fun u ↦ signVal (f u)) (funext fun i ↦ ?_)
    simp only [resample_apply]
    split_ifs with hi
    · exact hxy i hi
    · rfl
  refine ⟨fun s x y hxy ↦ ?_, fun s x ↦ ?_, fun s x ↦ ?_⟩
  · unfold canonicalOptimalDecoder
    dsimp only
    rw [hproj_dep s x y hxy]
    have hsum : (∑ i : Fin n, if s i then signVal (x i) else 0) =
        ∑ i : Fin n, if s i then signVal (y i) else 0 :=
      sum_congr rfl fun i _ ↦ by split_ifs with hi <;> [rw [hxy i hi]; rfl]
    rw [hsum]
  · unfold canonicalOptimalDecoder
    dsimp only
    split_ifs with h1 h2 h3 h4
    · norm_num
    · norm_num
    · have hle : |∑ i : Fin n, if s i then signVal (x i) else 0| ≤
          ∑ i : Fin n, |if s i then signVal (x i) else 0| := abs_sum_le_sum_abs _ _
      have hcard : ∑ i : Fin n, |if s i then signVal (x i) else 0| = (weight s : ℝ) := by
        rw [weight, natCast_card_filter]
        refine sum_congr rfl fun i _ ↦ by split_ifs <;> simp
      rw [hcard, h3] at hle
      simpa using hle
    · have hle : |∑ i : Fin n, if s i then signVal (x i) else 0| ≤
          ∑ i : Fin n, |if s i then signVal (x i) else 0| := abs_sum_le_sum_abs _ _
      have hcard : ∑ i : Fin n, |if s i then signVal (x i) else 0| = (weight s : ℝ) := by
        rw [weight, natCast_card_filter]
        refine sum_congr rfl fun i _ ↦ by split_ifs <;> simp
      rw [hcard, h4] at hle
      norm_num at hle
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · norm_num
  · unfold canonicalOptimalDecoder
    dsimp only
    set m := projectionAverage (fun y ↦ signVal (f y)) s x
    split_ifs with h1 h2
    · rw [one_mul, abs_of_pos h1]
    · rw [neg_one_mul, abs_of_neg h2]
    all_goals
      have hm0 : m = 0 := by linarith
      simp [hm0]

/-- Subset gap `G_S(f) = 𝔼_x [(Maj_n(x) - f(x)) g(S, x)]` for erasure correlation
(`main.tex:671`). -/
noncomputable def erasureSubsetGap {n : ℕ} (f : BooleanFunction n)
    (g : BitString n → BitString n → ℝ) (S : Finset (Fin n)) : ℝ :=
  𝔼 x : BitString n, (signVal (majority n x) - signVal (f x)) * g (fun i ↦ decide (i ∈ S)) x

/-- Expectation formula for `erasureSubsetGap`. -/
theorem erasureSubsetGap_eq_expect {n : ℕ} (f : BooleanFunction n)
    (g : BitString n → BitString n → ℝ) (S : Finset (Fin n)) :
    erasureSubsetGap f g S =
      𝔼 x : BitString n,
        (signVal (majority n x) - signVal (f x)) * g (fun i ↦ decide (i ∈ S)) x := by
  rfl

/-- Lower bound `Φ_p[Maj_n] - Φ_p[f] ≥ G_p[f]` (`main.tex:664-673`). -/
theorem erasureCorrelation_majority_sub_ge_gap {n : ℕ} (hn : Odd n) {f : BooleanFunction n}
    (hf : IsUnbiased f) {g : BitString n → BitString n → ℝ} (hg : IsOptimalDecoder f g)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    gapFunctional p (erasureSubsetGap f g) ≤
      erasureCorrelation p (majority n) - erasureCorrelation p f := by
  have hmaj_le := expect_mul_decoder_le_erasureCorrelation hp0 hp1 (majority n) g hg.depends_on
    hg.abs_le_one
  have hf_eq :
      bernoulliAverage p (fun s ↦ 𝔼 x, signVal (f x) * g s x) = erasureCorrelation p f := by
    rw [erasureCorrelation_eq_bernoulliAverage]
    congr 1
    funext s
    rw [expect_mul_eq_expect_projectionAverage_mul _ g hg.depends_on s]
    exact expect_congr rfl fun x _ ↦ by rw [mul_comm, hg.mul_projectionAverage_eq_abs s x]
  have hdiff :
      bernoulliAverage p (fun s ↦ 𝔼 x, (signVal (majority n x) - signVal (f x)) * g s x) ≤
        erasureCorrelation p (majority n) - erasureCorrelation p f := by
    have hrew :
        bernoulliAverage p (fun s ↦ 𝔼 x, (signVal (majority n x) - signVal (f x)) * g s x) =
        bernoulliAverage p (fun s ↦ 𝔼 x, signVal (majority n x) * g s x) -
          bernoulliAverage p (fun s ↦ 𝔼 x, signVal (f x) * g s x) := by
      rw [← bernoulliAverage_sub]
      congr 1
      funext s
      rw [← expect_sub_distrib]
      exact expect_congr rfl fun x _ ↦ by ring
    rw [hrew, hf_eq]
    linarith
  refine le_trans ?_ hdiff
  have hpt (s : BitString n) :
      (𝔼 x, (signVal (majority n x) - signVal (f x)) * g s x) =
        erasureSubsetGap f g (univ.filter fun i ↦ s i = true) := by
    rw [erasureSubsetGap, mask_eq_decide_mem_filter]
  simp_rw [hpt]
  rw [bernoulliAverage_eq_sum_powersetCard, Fintype.card_fin]
  have hzero : ∑ S ∈ (univ : Finset (Fin n)).powersetCard 0, erasureSubsetGap f g S = 0 := by
    rw [powersetCard_zero, sum_singleton, erasureSubsetGap]
    have hconst : ∀ x : BitString n,
        g (fun i ↦ decide (i ∈ (∅ : Finset (Fin n)))) x =
          g (fun i ↦ decide (i ∈ (∅ : Finset (Fin n)))) (fun _ ↦ false) := fun x ↦
      hg.depends_on _ x (fun _ ↦ false) fun i hi ↦ by simp at hi
    simp_rw [hconst, ← expect_mul, expect_sub_distrib]
    have hm0 : 𝔼 x : BitString n, signVal (majority n x) = 0 :=
      (isUnbiased_majority hn).expect_signVal_eq_zero
    have hf0 : 𝔼 x : BitString n, signVal (f x) = 0 := hf.expect_signVal_eq_zero
    rw [hm0, hf0, sub_self, zero_mul]
  rw [sum_range_eq_add_Ico _ (Nat.zero_lt_succ n), hzero, mul_zero, zero_add, gapFunctional_eq_sum]
  exact le_of_eq (sum_congr (by ext k; simp only [mem_Ico, mem_Icc]; omega) fun _ _ ↦ rfl).symm

/-- For an unbiased function with nonnegative degree-one Fourier coefficients,
`canonicalOptimalDecoder` returns `signVal (x i)` on singleton masks (`main.tex:676`). -/
theorem canonicalOptimalDecoder_singleton {n : ℕ} {f : BooleanFunction n}
    (hf : IsUnbiased f) (hfc : ∀ i : Fin n, 0 ≤ fourierCoeff (fun x ↦ signVal (f x)) {i})
    (i : Fin n) (x : BitString n) :
    canonicalOptimalDecoder f (fun k ↦ decide (k = i)) x = signVal (x i) := by
  let s : BitString n := fun k ↦ decide (k = i)
  have hws : weight s = 1 := by
    rw [weight]
    have : (univ.filter fun k : Fin n ↦ s k = true) = {i} := by ext k; simp [s]
    rw [this, card_singleton]
  have hsum : ∑ k : Fin n, (if s k then signVal (x k) else 0) = signVal (x i) := by
    rw [sum_eq_single i]
    · simp [s]
    · intro k _ hki; simp [s, hki]
    · intro hi; exact absurd (mem_univ i) hi
  have hproj :
      projectionAverage (fun y ↦ signVal (f y)) s x =
        signVal (x i) * fourierCoeff (fun y ↦ signVal (f y)) {i} := by
    have hres (y : BitString n) : resample s y x = Function.update y i (x i) := by
      funext k
      by_cases hk : k = i
      · subst hk; simp [s, resample]
      · simp [s, resample, hk]
    have hsplit (b : Bool) :
        (𝔼 y : BitString n, signVal (f (Function.update y i b))) =
          (𝔼 y : BitString n, signVal (f y)) +
            signVal b * (𝔼 y : BitString n, signVal (f y) * signVal (y i)) := by
      have h1 :
          (𝔼 y : BitString n, signVal (f y) * (1 + signVal b * signVal (y i))) =
            𝔼 y : BitString n, signVal (f (Function.update y i b)) := by
        have hsum_eq := sum_update_false_add_update_true i
          (fun y : BitString n ↦ signVal (f y) * (1 + signVal b * signVal (y i)))
        have hpair (y : BitString n) :
            signVal (f (Function.update y i false)) *
              (1 + signVal b * signVal (Function.update y i false i)) +
            signVal (f (Function.update y i true)) *
              (1 + signVal b * signVal (Function.update y i true i)) =
              2 * signVal (f (Function.update y i b)) := by
          simp only [Function.update_self]
          cases b <;> simp <;> ring
        simp_rw [hpair, ← mul_sum] at hsum_eq
        have hsum2 :
            ∑ y : BitString n, signVal (f y) * (1 + signVal b * signVal (y i)) =
              ∑ y : BitString n, signVal (f (Function.update y i b)) := by
          linarith
        rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, hsum2]
      rw [← h1]
      have hexp :
          (fun y : BitString n ↦ signVal (f y) * (1 + signVal b * signVal (y i))) =
            fun y ↦ signVal (f y) + signVal b * (signVal (f y) * signVal (y i)) :=
        funext fun y ↦ by ring
      rw [hexp, expect_add_distrib, ← mul_expect]
    have hunb : 𝔼 y : BitString n, signVal (f y) = 0 := hf.expect_signVal_eq_zero
    simp only [projectionAverage, hres, hsplit (x i), hunb, zero_add, fourierCoeff, chi_singleton]
  unfold canonicalOptimalDecoder
  dsimp only
  change (if 0 < projectionAverage (fun y ↦ signVal (f y)) s x then 1
    else if projectionAverage (fun y ↦ signVal (f y)) s x < 0 then -1
    else if weight s = 1 then ∑ k : Fin n, if s k then signVal (x k) else 0
    else if weight s = 2 then (∑ k : Fin n, if s k then signVal (x k) else 0) / 2
    else 1) = signVal (x i)
  rw [hproj, hws, hsum]
  have hfi := hfc i
  rcases hfi.eq_or_lt with hzero | hpos
  · rw [← hzero, mul_zero]; simp
  · cases hxi : x i
    · simp [hpos]
    · simp [hpos, not_lt.2 (neg_nonpos.2 hpos.le)]

/-- On a pair `{i, j}` with `x i = x j`, `canonicalOptimalDecoder` equals
`(signVal (x i) + signVal (x j)) / 2` whenever `signVal (x i) * projectionAverage f s x ≥ 0`. -/
theorem canonicalOptimalDecoder_pair_of_signVal_mul_proj_nonneg {n : ℕ} (f : BooleanFunction n)
    {i j : Fin n} (hij : i ≠ j) {x : BitString n} (hxy : x i = x j)
    (hnn : 0 ≤ signVal (x i) *
      projectionAverage (fun y ↦ signVal (f y)) (fun k ↦ decide (k = i ∨ k = j)) x) :
    canonicalOptimalDecoder f (fun k ↦ decide (k = i ∨ k = j)) x =
      (signVal (x i) + signVal (x j)) / 2 := by
  let s : BitString n := fun k ↦ decide (k = i ∨ k = j)
  have hws : weight s = 2 := by
    rw [weight]
    have : (univ.filter fun k : Fin n ↦ s k = true) = {i, j} := by ext k; simp [s]
    rw [this, card_pair hij]
  have hsum :
      (∑ k : Fin n, if s k then signVal (x k) else 0) = signVal (x i) + signVal (x j) := by
    have : (∑ k : Fin n, if s k then signVal (x k) else 0) =
        ∑ k ∈ ({i, j} : Finset (Fin n)), signVal (x k) := by
      rw [← sum_filter]; exact sum_congr (by ext k; simp [s]) fun _ _ ↦ rfl
    rw [this, sum_pair hij]
  unfold canonicalOptimalDecoder
  dsimp only
  change (if 0 < projectionAverage (fun y ↦ signVal (f y)) s x then 1
    else if projectionAverage (fun y ↦ signVal (f y)) s x < 0 then -1
    else if weight s = 1 then ∑ k : Fin n, if s k then signVal (x k) else 0
    else if weight s = 2 then (∑ k : Fin n, if s k then signVal (x k) else 0) / 2
    else 1) = (signVal (x i) + signVal (x j)) / 2
  rw [hws, hsum]
  cases hxi : x i
  · have hxj : x j = false := hxy.symm.trans hxi
    rw [hxi, signVal_false, one_mul] at hnn
    rcases hnn.eq_or_lt with h0 | hpos
    · rw [← h0, hxj]; norm_num
    · rw [ite_eq_left hpos, hxj]; norm_num
  · have hxj : x j = true := hxy.symm.trans hxi
    rw [hxi, signVal_true, neg_one_mul, neg_nonneg] at hnn
    rcases hnn.eq_or_lt with h0 | hneg
    · rw [h0, hxj]; norm_num
    · rw [ite_eq_right (not_lt.2 hneg.le), ite_eq_left hneg, hxj]; norm_num

/-- For a monotone unbiased function, on a pair `{i, j}` with `x i = x j`,
`canonicalOptimalDecoder` equals `(signVal (x i) + signVal (x j)) / 2` (`main.tex:699`). -/
theorem canonicalOptimalDecoder_pair_of_monotone {n : ℕ} {f : BooleanFunction n}
    (hf_unb : IsUnbiased f) (hf_mono : Monotone f) {i j : Fin n} (hij : i ≠ j)
    {x : BitString n} (hxy : x i = x j) :
    canonicalOptimalDecoder f (fun k ↦ decide (k = i ∨ k = j)) x =
      (signVal (x i) + signVal (x j)) / 2 := by
  refine canonicalOptimalDecoder_pair_of_signVal_mul_proj_nonneg f hij hxy ?_
  have hunb : 𝔼 y : BitString n, signVal (f y) = 0 := hf_unb.expect_signVal_eq_zero
  cases hxi : x i
  · have hxj : x j = false := hxy.symm.trans hxi
    rw [signVal_false, one_mul, ← hunb, projectionAverage]
    refine expect_le_expect fun y _ ↦ signVal_antitone_of_le (hf_mono fun k ↦ ?_)
    simp only [resample_apply]
    by_cases hk : k = i ∨ k = j
    · rcases hk with rfl | rfl <;> simp [hxi, hxj]
    · simp [hk]
  · have hxj : x j = true := hxy.symm.trans hxi
    rw [signVal_true, neg_one_mul, neg_nonneg, ← hunb, projectionAverage]
    refine expect_le_expect fun y _ ↦ signVal_antitone_of_le (hf_mono fun k ↦ ?_)
    simp only [resample_apply]
    by_cases hk : k = i ∨ k = j
    · rcases hk with rfl | rfl <;> simp [hxi, hxj]
    · simp [hk]

/-- Pair lower bound for `erasureSubsetGap` on any decoder satisfying property (ii)
(`main.tex:698-711`, `c = 1`). Used for both Section 5 and Section 6 (`n = 3`). -/
theorem erasureSubsetGap_pair_ge {n : ℕ} (f : BooleanFunction n)
    (g : BitString n → BitString n → ℝ) (hbdd : ∀ s x, |g s x| ≤ 1)
    {i j : Fin n} (hij : i ≠ j)
    (hpair : ∀ x : BitString n, x i = x j →
      g (fun k ↦ decide (k = i ∨ k = j)) x = (signVal (x i) + signVal (x j)) / 2) :
    1 * ((1 / 4) * (𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i = x j),
        (signVal (x i) + signVal (x j)) * (signVal (majority n x) - signVal (f x))) -
      (𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i ≠ x j),
        if f x ≠ majority n x then (1 : ℝ) else 0)) ≤ erasureSubsetGap f g {i, j} := by
  have hmask : (fun k : Fin n ↦ decide (k ∈ ({i, j} : Finset (Fin n)))) =
      fun k ↦ decide (k = i ∨ k = j) := by
    funext k; simp
  rw [erasureSubsetGap, hmask, expect_eq_half_filter_eq_add_ne hij]
  have heq_part :
      (1 / 2) * (𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i = x j),
        (signVal (majority n x) - signVal (f x)) * g (fun k ↦ decide (k = i ∨ k = j)) x) =
      (1 / 4) * (𝔼 x ∈ univ.filter (fun x : BitString n ↦ x i = x j),
        (signVal (x i) + signVal (x j)) * (signVal (majority n x) - signVal (f x))) := by
    rw [show (1 / 4 : ℝ) = (1 / 2) * (1 / 2) by norm_num, mul_assoc]
    congr 1
    rw [mul_expect]
    refine expect_congr rfl fun x hx ↦ ?_
    rw [hpair x (mem_filter.1 hx).2]
    ring
  have hne_part := expect_majority_sub_mul_decoder_ge f
    (univ.filter fun x : BitString n ↦ x i ≠ x j)
    (g (fun k ↦ decide (k = i ∨ k = j))) (hbdd _)
  linarith

/-- **Theorem `thm:main-example` (ii) (`main.tex:304-312, 317`)**: for every odd `n ≥ 5`, every
unate unbiased `f`, and `p ∈ (0, γ_n)`, `Φ_p[Maj_n] ≥ Φ_p[f]`, strictly unless `f` is `Maj_n`
up to sign flips. -/
theorem main_example_erasure_unate {n : ℕ} (hn : Odd n) (hn5 : 5 ≤ n) {f : BooleanFunction n}
    (hf_unate : IsUnate f) (hf_unb : IsUnbiased f) {p : ℝ}
    (hp0 : 0 < p) (hp_hi : p < gammaThreshold n) :
    erasureCorrelation p f ≤ erasureCorrelation p (majority n) ∧
      (¬ IsMajorityUpToSignFlips f →
        erasureCorrelation p f < erasureCorrelation p (majority n)) := by
  obtain ⟨a, hmono⟩ := exists_monotone_comp_add_of_isUnate hf_unate
  let f' : BooleanFunction n := fun x ↦ f (x + a)
  have hphi_eq : erasureCorrelation p f' = erasureCorrelation p f :=
    erasureCorrelation_comp_add p f a
  have hunb' : IsUnbiased f' := (isUnbiased_comp_add f a).2 hf_unb
  rw [← hphi_eq]
  have hnr : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
  have hp1 : p ≤ 1 := by
    have hd : (48 : ℝ) ≤ ((n : ℝ) + 7) * ((n : ℝ) - 1) := by nlinarith
    have hlt : gammaThreshold n ≤ 4 / 48 := by
      rw [gammaThreshold_val]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd
    linarith
  by_cases hfeq : f' = majority n
  · refine ⟨by rw [hfeq], fun hnot ↦ False.elim (hnot ?_)⟩
    exact (isMajorityUpToSignFlips_comp_add f a).1 ⟨0, by simpa [f'] using hfeq⟩
  · let g := canonicalOptimalDecoder f'
    have hg_opt := canonicalOptimalDecoder_isOptimal f'
    have hge := erasureCorrelation_majority_sub_ge_gap hn hunb' hg_opt hp0.le hp1
    have hpos : 0 < gapFunctional p (erasureSubsetGap f' g) := by
      refine gap_pos_of_bounds hn hn5 hfeq (erasureSubsetGap f' g) one_pos ?_ ?_ ?_ hp0 hp_hi
      · intro i
        have hmask : (fun k : Fin n ↦ decide (k ∈ ({i} : Finset (Fin n)))) =
            fun k ↦ decide (k = i) := by funext k; simp
        rw [erasureSubsetGap, hmask, one_mul]
        refine expect_congr rfl fun x _ ↦ ?_
        dsimp only [g]
        rw [canonicalOptimalDecoder_singleton hunb'
          (fourierCoeff_singleton_nonneg_of_monotone hmono), mul_comm]
      · intro i j hij
        exact erasureSubsetGap_pair_ge f' g hg_opt.abs_le_one hij
          (fun x hxy ↦ canonicalOptimalDecoder_pair_of_monotone hunb' hmono hij hxy)
      · intro S _
        have hs := expect_majority_sub_mul_decoder_ge f' univ
          (g (fun i ↦ decide (i ∈ S))) (hg_opt.abs_le_one _)
        rw [disagreementProb_eq_expect, erasureSubsetGap]
        linarith
    exact ⟨by linarith, fun _ ↦ by linarith⟩

/-- **Theorem `thm:main-example` (iii) (`main.tex:313-317`)**: for every odd `n ≥ 5`, every
(possibly non-unate) unbiased `f`, and `p ∈ (0, γ'_n)` where `γ'_n = 2 / ((n + 2)(n - 1))`,
`Φ_p[Maj_n] ≥ Φ_p[f]`, strictly unless `f` is `Maj_n` up to sign flips. -/
theorem main_example_erasure_general {n : ℕ} (hn : Odd n) (hn5 : 5 ≤ n) {f : BooleanFunction n}
    (hf_unb : IsUnbiased f) {p : ℝ} (hp0 : 0 < p) (hp_hi : p < gammaPrimeThreshold n) :
    erasureCorrelation p f ≤ erasureCorrelation p (majority n) ∧
      (¬ IsMajorityUpToSignFlips f →
        erasureCorrelation p f < erasureCorrelation p (majority n)) := by
  obtain ⟨a, hfc⟩ := exists_comp_add_fourierCoeff_singleton_nonneg f
  let f' : BooleanFunction n := fun x ↦ f (x + a)
  have hphi_eq : erasureCorrelation p f' = erasureCorrelation p f :=
    erasureCorrelation_comp_add p f a
  have hunb' : IsUnbiased f' := (isUnbiased_comp_add f a).2 hf_unb
  rw [← hphi_eq]
  have hnr : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
  have hden_pos : (0 : ℝ) < ((n : ℝ) + 2) * ((n : ℝ) - 1) := by nlinarith
  have hp_mul : p * (((n : ℝ) + 2) * ((n : ℝ) - 1)) < 2 := by
    rw [gammaPrimeThreshold_val] at hp_hi
    exact (lt_div_iff₀ hden_pos).1 hp_hi
  have hp1 : p ≤ 1 := by nlinarith
  have h1p : 0 ≤ 1 - p := by linarith
  by_cases hfeq : f' = majority n
  · refine ⟨by rw [hfeq], fun hnot ↦ False.elim (hnot ?_)⟩
    exact (isMajorityUpToSignFlips_comp_add f a).1 ⟨0, by simpa [f'] using hfeq⟩
  · let g := canonicalOptimalDecoder f'
    have hg_opt := canonicalOptimalDecoder_isOptimal f'
    have hge := erasureCorrelation_majority_sub_ge_gap hn hunb' hg_opt hp0.le hp1
    have hsplit :
        gapFunctional p (erasureSubsetGap f' g) =
          p * (1 - p) ^ (n - 1) *
            (∑ S ∈ (univ : Finset (Fin n)).powersetCard 1, erasureSubsetGap f' g S) +
          ∑ k ∈ Icc 2 n, p ^ k * (1 - p) ^ (n - k) *
            ∑ S ∈ univ.powersetCard k, erasureSubsetGap f' g S := by
      rw [gapFunctional_eq_sum]
      have hIcc : Icc 1 n = insert 1 (Icc 2 n) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp), pow_one]
    have hk1 :
        p * (1 - p) ^ (n - 1) * (2 * disagreementProb f') ≤
          p * (1 - p) ^ (n - 1) *
            ∑ S ∈ (univ : Finset (Fin n)).powersetCard 1, erasureSubsetGap f' g S := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 := gap_level_one_ge hn f' (erasureSubsetGap f' g) one_pos fun i ↦ by
        have hmask : (fun k : Fin n ↦ decide (k ∈ ({i} : Finset (Fin n)))) =
            fun k ↦ decide (k = i) := by funext k; simp
        rw [erasureSubsetGap, hmask, one_mul]
        refine expect_congr rfl fun x _ ↦ ?_
        dsimp only [g]
        rw [canonicalOptimalDecoder_singleton hunb' hfc, mul_comm]
      simpa using h1
    have hk2 :
        -2 * disagreementProb f' * ((n.choose 2 : ℝ) * p ^ 2) ≤
          ∑ k ∈ Icc 2 n, p ^ k * (1 - p) ^ (n - k) *
            ∑ S ∈ univ.powersetCard k, erasureSubsetGap f' g S := by
      have hstep1 :
          ∑ k ∈ Icc 2 n, p ^ k * (1 - p) ^ (n - k) *
            ((n.choose k : ℝ) * (-2 * disagreementProb f')) ≤
          ∑ k ∈ Icc 2 n, p ^ k * (1 - p) ^ (n - k) *
            ∑ S ∈ univ.powersetCard k, erasureSubsetGap f' g S := by
        refine sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc (n.choose k : ℝ) * (-2 * disagreementProb f')
            = ∑ _S ∈ (univ : Finset (Fin n)).powersetCard k, (-2 * disagreementProb f') := by
              rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ ∑ S ∈ univ.powersetCard k, erasureSubsetGap f' g S := by
              refine sum_le_sum fun S _ ↦ ?_
              have hs := expect_majority_sub_mul_decoder_ge f' univ
                (g (fun i ↦ decide (i ∈ S))) (hg_opt.abs_le_one _)
              rw [disagreementProb_eq_expect, erasureSubsetGap]
              linarith
      have hstep2 :
          ∑ k ∈ Icc 2 n, p ^ k * (1 - p) ^ (n - k) *
            ((n.choose k : ℝ) * (-2 * disagreementProb f')) =
          (-2 * disagreementProb f') *
            ∑ k ∈ Icc 2 n, (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ ↦ by ring
      have htail := sum_choose_tail_le (by omega : 2 ≤ n) hp0.le hp1
      have hneg : -2 * disagreementProb f' ≤ 0 := by linarith [disagreementProb_nonneg f']
      have hmul := mul_le_mul_of_nonpos_left htail hneg
      linarith
    have hchoose2 : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      have hdiv : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
      have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hnat : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' hdiv
      have hreal : 2 * ((n * (n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [h1] at hreal
      linarith
    have hbern : 1 - ((n : ℝ) - 1) * p ≤ (1 - p) ^ (n - 1) := by
      have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -p by linarith) (n - 1)
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast] at hb
      simpa only [← sub_eq_add_neg, mul_neg] using hb
    have hlin_pos : 0 < 2 * (1 - p) ^ (n - 1) - p * (n : ℝ) * ((n : ℝ) - 1) := by
      nlinarith
    have hmu : 0 < disagreementProb f' := (disagreementProb_pos_iff f').2 hfeq
    have hgap_pos : 0 < gapFunctional p (erasureSubsetGap f' g) := by
      have h1 :
          disagreementProb f' * p * (2 * (1 - p) ^ (n - 1) - p * (n : ℝ) * ((n : ℝ) - 1)) ≤
            gapFunctional p (erasureSubsetGap f' g) := by
        rw [hsplit]
        have hid :
            p * (1 - p) ^ (n - 1) * (2 * disagreementProb f') +
              (-2 * disagreementProb f' * ((n.choose 2 : ℝ) * p ^ 2)) =
            disagreementProb f' * p * (2 * (1 - p) ^ (n - 1) - p * (n : ℝ) * ((n : ℝ) - 1)) := by
          rw [hchoose2]; ring
        linarith
      exact lt_of_lt_of_le (mul_pos (mul_pos hmu hp0) hlin_pos) h1
    exact ⟨by linarith, fun _ ↦ by linarith⟩

/-- **Theorem `thm:main-example` (`main.tex:304-317`)**: combined positive bounds for odd `n ≥ 5`,
with strictness whenever `f` is not `Maj_n` up to sign flips. (See
`gammaPrimeThreshold_lt_two_div_sq` regarding the reversed inline inequality `γ'_n ≥ 2 / n^2` at
`main.tex:315`.) -/
theorem main_example {n : ℕ} (hn : Odd n) (hn5 : 5 ≤ n) :
    (∀ (f : BooleanFunction n), IsUnate f → IsUnbiased f →
      (∀ ρ : ℝ, 1 - 2 * gammaThreshold n < ρ → ρ < 1 →
        noiseStability ρ (fun x ↦ signVal (majority n x)) ≤
          noiseStability ρ (fun x ↦ signVal (f x)) ∧
        (¬ IsMajorityUpToSignFlips f →
          noiseStability ρ (fun x ↦ signVal (majority n x)) <
            noiseStability ρ (fun x ↦ signVal (f x)))) ∧
      (∀ p : ℝ, 0 < p → p < gammaThreshold n →
        erasureCorrelation p f ≤ erasureCorrelation p (majority n) ∧
        (¬ IsMajorityUpToSignFlips f →
          erasureCorrelation p f < erasureCorrelation p (majority n)))) ∧
    (∀ (f : BooleanFunction n), IsUnbiased f →
      ∀ p : ℝ, 0 < p → p < gammaPrimeThreshold n →
        erasureCorrelation p f ≤ erasureCorrelation p (majority n) ∧
        (¬ IsMajorityUpToSignFlips f →
          erasureCorrelation p f < erasureCorrelation p (majority n))) :=
  ⟨fun _ hfu hfunb ↦
    ⟨fun _ hlo hhi ↦ main_example_stab hn hn5 hfu hlo hhi,
     fun _ hlo hhi ↦ main_example_erasure_unate hn hn5 hfu hfunb hlo hhi⟩,
   fun _ hfunb _ hlo hhi ↦ main_example_erasure_general hn hn5 hfunb hlo hhi⟩

/-! ### Formalization Note Counterexample for `main.tex:315` -/

/-- Counterexample to the reversed inline inequality `γ'_n ≥ 2 / n^2` stated in Theorem
`thm:main-example` (iii) (`main.tex:315`): for every `n ≥ 3`, `(n + 2)(n - 1) = n^2 + n - 2 > n^2`,
so `γ'_n = 2 / ((n + 2)(n - 1)) < 2 / n^2` (matching `main.tex:190`, which writes
`(2 - o(1)) / n^2`). -/
theorem gammaPrimeThreshold_lt_two_div_sq {n : ℕ} (hn3 : 3 ≤ n) :
    gammaPrimeThreshold n < 2 / (n : ℝ) ^ 2 := by
  have hnr : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  rw [gammaPrimeThreshold_val]
  exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)

/-- Concrete `n = 5` witness showing `¬ (2 / 5^2 ≤ γ'_5)` (`1 / 14 < 2 / 25`). -/
theorem not_gammaPrimeThreshold_ge_two_div_sq_five :
    ¬ (2 / (5 : ℝ) ^ 2 ≤ gammaPrimeThreshold 5) :=
  not_le.2 (gammaPrimeThreshold_lt_two_div_sq (by decide : 3 ≤ 5))

end Papers.arxiv_2604_06590
