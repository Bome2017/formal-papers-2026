module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Aksenov, Eve Bodnia, Michael H.
   Freedman, Michael Mulligan, "Compression is all you need: Modeling Mathematics",
   arXiv:2603.20396 (v1), https://arxiv.org/abs/2603.20396. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2603_20396.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Place-Notation Macro Sets in the Free Abelian Monoid

This module formalizes Theorem 1 (`\label{thm:abelian-place}`, Section 2.1,
`arxiv_version.tex:385-424`) and the Section 3.5.1 regime-discrimination benchmarks
(`arxiv_version.tex:1052-1058`) of *Compression is all you need: Modeling Mathematics*
(`arXiv:2603.20396v1`), proving under standard Lean axioms that in the free abelian monoid
`A_n = Fin n →₀ ℕ`, the place-notation macro set
`M = {b ^ j • a_i : i : Fin n, 1 ≤ j}` for any integer base `b ≥ 2`:

1. Has exact ball count `|(M ∩ B_G(r))| = n * ⌊log_b r⌋₊` and logarithmic density
   `|(M ∩ B_G(r))| ≤ n * log_b r` for all `r ≥ 1`.
2. Achieves exponential expansion `f_{G'}(s) = Θ(b^{s / (n (b - 1))})`, specifically
   `b^{s / (n (b - 1)) - 1} ≤ f_{G'}(s) ≤ n b * b^{s / (n (b - 1))}` for all `s ≥ 1`.
3. In `A_1`, each macro `b ^ j • a_0` (`j ≥ 1`) has constant wrapped length `b` and
   recursive monoid depth `j`.

## Main declarations

- `Papers.arxiv_2603_20396.placeMacroSet`: the base-`b` place-notation macro set in `A_n`.
- `Papers.arxiv_2603_20396.placeMacroSet_ncard_inter_abelianBall`: exact macro count in `B_G(r)`.
- `Papers.arxiv_2603_20396.placeMacroSet_card_le`: logarithmic density bound.
- `Papers.arxiv_2603_20396.abelian_place_expansion`: exponential expansion bounds.
- `Papers.arxiv_2603_20396.abelianWrappedLength_placeMacro`: flat wrapped length `b` in `A_1`.
- `Papers.arxiv_2603_20396.abelianDepth_placeMacro`: linear monoid depth `j` in `A_1`.

## Source correspondence

- Theorem 1 (`\label{thm:abelian-place}`, `arxiv_version.tex:385-424`):
  `placeMacroSet`, `placeMacroSet_ncard_inter_abelianBall`, `placeMacroSet_card_le`, and
  `abelian_place_expansion`.
- Section 3.5.1 (`\label{sec:regime-discrimination}`, `arxiv_version.tex:1052-1058`):
  `abelianWrappedLength_placeMacro` and `abelianDepth_placeMacro`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_20396

/-- The base-`b` place-notation macro set `M = {b ^ j • a_i : i : Fin n, 1 ≤ j}` in `A_n`. -/
noncomputable def placeMacroSet (n b : ℕ) : Set (Fin n →₀ ℕ) :=
  {w | ∃ (i : Fin n) (j : ℕ), 1 ≤ j ∧ w = b ^ j • abelianGen i}

/-- Definitional unfolding of `placeMacroSet`. -/
theorem placeMacroSet_def (n b : ℕ) :
    placeMacroSet n b = {w | ∃ (i : Fin n) (j : ℕ), 1 ≤ j ∧ w = b ^ j • abelianGen i} := by
  unfold placeMacroSet
  rfl

/-- Membership characterization for `placeMacroSet`. -/
@[simp, grind =]
theorem mem_placeMacroSet_iff {n b : ℕ} {w : Fin n →₀ ℕ} :
    w ∈ placeMacroSet n b ↔ ∃ (i : Fin n) (j : ℕ), 1 ≤ j ∧ w = b ^ j • abelianGen i := by
  unfold placeMacroSet
  rfl

/-- Exact macro count in `B_G(r)` for the place-notation macro set: for `2 ≤ b` and `1 ≤ r`,
exactly `n * ⌊log_b r⌋₊` macros have `G`-length at most `r`. -/
theorem placeMacroSet_ncard_inter_abelianBall {n b r : ℕ} (hb : 2 ≤ b) (hr : 1 ≤ r) :
    (placeMacroSet n b ∩ abelianBall n r).ncard = n * ⌊Real.logb b r⌋₊ := by
  classical
  have hb_real : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hb)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)
  have hr_ge_one : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  let J : ℕ := ⌊Real.logb b r⌋₊
  let f : Fin n × ℕ → (Fin n →₀ ℕ) := fun p ↦ b ^ p.2 • abelianGen p.1
  let S : Finset (Fin n →₀ ℕ) := (Finset.univ ×ˢ Finset.Icc 1 J).image f
  have hf_inj : Function.Injective f := by
    intro p₁ p₂ h
    have heval := congrFun (congrArg DFunLike.coe h) p₁.1
    simp only [f, Finsupp.smul_apply, smul_eq_mul, abelianGen_apply, ↓reduceIte, mul_one] at heval
    have hp1 : p₂.1 = p₁.1 := by
      by_contra hne
      simp only [hne, ↓reduceIte, mul_zero] at heval
      exact (pow_pos (by omega : 0 < b) p₁.2).ne' heval
    simp only [hp1, ↓reduceIte, mul_one] at heval
    exact Prod.ext hp1.symm (Nat.pow_right_injective hb heval)
  have heq : placeMacroSet n b ∩ abelianBall n r = (S : Set (Fin n →₀ ℕ)) := by
    ext w
    constructor
    · rintro ⟨⟨i, j, hj1, rfl⟩, hball⟩
      have hlen : b ^ j ≤ r := by simpa [mem_abelianBall_iff] using hball
      have hpow_le : (b : ℝ) ^ (j : ℝ) ≤ (r : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast hlen
      have hj_le_log : (j : ℝ) ≤ Real.logb b r :=
        (Real.le_logb_iff_rpow_le hb_real hr_pos).mpr hpow_le
      rw [Finset.mem_coe]
      exact Finset.mem_image.mpr
        ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_Icc.mpr
          ⟨hj1, Nat.le_floor hj_le_log⟩⟩, rfl⟩
    · intro hw
      rw [Finset.mem_coe, Finset.mem_image] at hw
      obtain ⟨⟨i, j⟩, hp, rfl⟩ := hw
      rw [Finset.mem_product, Finset.mem_Icc] at hp
      refine ⟨⟨i, j, hp.2.1, rfl⟩, ?_⟩
      have hJ_le : (J : ℝ) ≤ Real.logb b r :=
        Nat.floor_le (Real.logb_nonneg hb_real hr_ge_one)
      have hj_le_log : (j : ℝ) ≤ Real.logb b r :=
        (Nat.cast_le.mpr hp.2.2).trans hJ_le
      have hpow_le : (b : ℝ) ^ (j : ℝ) ≤ (r : ℝ) :=
        (Real.le_logb_iff_rpow_le hb_real hr_pos).mp hj_le_log
      rw [Real.rpow_natCast] at hpow_le
      have hlen : b ^ j ≤ r := by exact_mod_cast hpow_le
      simpa [f, mem_abelianBall_iff] using hlen
  rw [heq, Set.ncard_coe_finset]
  dsimp only [S]
  rw [Finset.card_image_of_injective _ hf_inj, Finset.card_product]
  simp [Nat.card_Icc, J]

/-- Logarithmic density bound for the place-notation macro set: for `2 ≤ b` and `1 ≤ r`,
at most `n * log_b r` macros have `G`-length at most `r`. -/
theorem placeMacroSet_card_le {n b r : ℕ} (hb : 2 ≤ b) (hr : 1 ≤ r) :
    ((placeMacroSet n b ∩ abelianBall n r).ncard : ℝ) ≤ (n : ℝ) * Real.logb b r := by
  rw [placeMacroSet_ncard_inter_abelianBall hb hr, Nat.cast_mul]
  have hb_real : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hb)
  have hr_ge_one : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  gcongr
  exact Nat.floor_le (Real.logb_nonneg hb_real hr_ge_one)

/-! ### Private Helpers for Exponential Expansion Bounds -/

private theorem smul_mem_placeMacroSet {n b : ℕ} {y : Fin n →₀ ℕ}
    (hy : y ∈ abelianAugSet n (placeMacroSet n b)) :
    b • y ∈ placeMacroSet n b := by
  rcases hy with ⟨i, rfl⟩ | ⟨i, j, hj, rfl⟩
  · exact ⟨i, 1, le_rfl, by simp⟩
  · refine ⟨i, j + 1, by omega, ?_⟩
    rw [pow_succ', mul_smul]

private theorem exists_place_rep_of_le_pow {n b : ℕ} (hb : 2 ≤ b) (i : Fin n) :
    ∀ {q x : ℕ}, 1 ≤ q → x ≤ b ^ q →
      ∃ l : List (Fin n →₀ ℕ),
        (∀ y ∈ l, y ∈ abelianAugSet n (placeMacroSet n b)) ∧
        l.sum = x • abelianGen i ∧
        l.length ≤ q * (b - 1)
  | 0, _, hq, _ => by omega
  | 1, x, _, hx => by
    rw [pow_one] at hx
    rcases eq_or_lt_of_le hx with hxb | hlt
    · rw [hxb]
      refine ⟨[b ^ 1 • abelianGen i], ?_, by simp, ?_⟩
      · intro y hy
        rw [List.mem_singleton] at hy
        subst hy
        exact Or.inr ⟨i, 1, le_rfl, rfl⟩
      · simp; omega
    · refine ⟨List.replicate x (abelianGen i), ?_, by simp, ?_⟩
      · intro y hy
        rw [List.mem_replicate] at hy
        exact Or.inl ⟨i, hy.2.symm⟩
      · simp; omega
  | q + 2, x, _, hx => by
    rcases eq_or_lt_of_le hx with rfl | hlt
    · refine ⟨[b ^ (q + 2) • abelianGen i], ?_, by simp, ?_⟩
      · intro y hy
        rw [List.mem_singleton] at hy
        subst hy
        exact Or.inr ⟨i, q + 2, by omega, rfl⟩
      · simp only [List.length_cons, List.length_nil, zero_add]
        have hb1 : 1 ≤ b - 1 := by omega
        calc
          1 ≤ (q + 2) * 1 := by omega
          _ ≤ (q + 2) * (b - 1) := Nat.mul_le_mul_left _ hb1
    · have hb_pos : 0 < b := by omega
      have hdiv_le : x / b ≤ b ^ (q + 1) := by
        rw [Nat.div_le_iff_le_mul_add_pred hb_pos]
        rw [pow_succ'] at hlt
        omega
      have hmod_le : x % b ≤ b - 1 := by
        have := Nat.mod_lt x hb_pos
        omega
      obtain ⟨l₁, hl₁, hsum₁, hlen₁⟩ :=
        exists_place_rep_of_le_pow hb i (q := q + 1) (x := x / b) (by omega) hdiv_le
      let l₁' := l₁.map (fun y ↦ b • y)
      let l₂ := List.replicate (x % b) (abelianGen i)
      refine ⟨l₁' ++ l₂, ?_, ?_, ?_⟩
      · intro y hy
        rcases List.mem_append.mp hy with hy₁ | hy₂
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy₁
          exact Or.inr (smul_mem_placeMacroSet (hl₁ z hz))
        · rw [List.mem_replicate] at hy₂
          exact Or.inl ⟨i, hy₂.2.symm⟩
      · have hsum₁' : l₁'.sum = (b * (x / b)) • abelianGen i := by
          have hmap : ∀ l : List (Fin n →₀ ℕ), (l.map (fun y ↦ b • y)).sum = b • l.sum := by
            intro l
            induction l with
            | nil => simp
            | cons a t ih => simp [ih, smul_add]
          rw [hmap, hsum₁, ← mul_smul]
        have hsum₂ : l₂.sum = (x % b) • abelianGen i := by simp [l₂]
        rw [List.sum_append, hsum₁', hsum₂, ← add_smul, Nat.div_add_mod]
      · simp only [l₁', l₂, List.length_append, List.length_map, List.length_replicate]
        calc
          l₁.length + x % b ≤ (q + 1) * (b - 1) + (b - 1) := Nat.add_le_add hlen₁ hmod_le
          _ = (q + 2) * (b - 1) := by ring

private theorem abelianBall_pow_subset_abelianAugBall {n b q s : ℕ}
    (hb : 2 ≤ b) (hq : 1 ≤ q) (hs : q * (n * (b - 1)) ≤ s) :
    abelianBall n (b ^ q) ⊆ abelianAugBall n (placeMacroSet n b) s := by
  intro w hw
  have hrep : ∀ i : Fin n, ∃ l : List (Fin n →₀ ℕ),
      (∀ y ∈ l, y ∈ abelianAugSet n (placeMacroSet n b)) ∧
      l.sum = w i • abelianGen i ∧
      l.length ≤ q * (b - 1) := fun i ↦
    exists_place_rep_of_le_pow hb i hq ((coord_le_abelianLength w i).trans hw)
  choose f hf_mem hf_sum hf_len using hrep
  refine ⟨(List.finRange n).flatMap f, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, _, hyi⟩ := List.mem_flatMap.mp hy
    exact hf_mem i y hyi
  · have hsum_aux : ∀ L : List (Fin n), (L.flatMap f).sum = (L.map (fun i ↦ (f i).sum)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons a t ih => simp [ih]
    rw [hsum_aux]
    simp only [hf_sum]
    have hfin : ((List.finRange n).map (fun i : Fin n ↦ w i • abelianGen i)).sum =
        ∑ i : Fin n, w i • abelianGen i := by
      rw [← Fin.sum_univ_def]
    rw [hfin, ← eq_sum_smul_abelianGen]
  · have hlen_aux : ∀ L : List (Fin n),
        (L.flatMap f).length = (L.map (fun i ↦ (f i).length)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons a t ih => simp [ih]
    rw [hlen_aux]
    have hfin : ((List.finRange n).map (fun i : Fin n ↦ (f i).length)).sum =
        ∑ i : Fin n, (f i).length := by
      rw [← Fin.sum_univ_def]
    rw [hfin]
    calc
      ∑ i : Fin n, (f i).length ≤ ∑ _i : Fin n, q * (b - 1) :=
        Finset.sum_le_sum fun i _ ↦ hf_len i
      _ = n * (q * (b - 1)) := by simp
      _ = q * (n * (b - 1)) := by ring
      _ ≤ s := hs

private def digitSum (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    if hb : 2 ≤ b then
      (m + 1) % b + digitSum b ((m + 1) / b)
    else 0
termination_by m => m
decreasing_by
  exact Nat.div_lt_self (Nat.succ_pos m) hb

private theorem digitSum_zero (b : ℕ) : digitSum b 0 = 0 := by
  simp [digitSum]

private theorem digitSum_eq_mod_add_div {b m : ℕ} (hb : 2 ≤ b) (hm : m ≠ 0) :
    digitSum b m = m % b + digitSum b (m / b) := by
  cases m with
  | zero => exact (hm rfl).elim
  | succ k => simp [digitSum, hb]

private theorem digitSum_succ_le {b : ℕ} (hb : 2 ≤ b) :
    ∀ m : ℕ, digitSum b (m + 1) ≤ digitSum b m + 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hb_pos : 0 < b := by omega
    rw [digitSum_eq_mod_add_div hb (Nat.succ_ne_zero m)]
    by_cases hwrap : m % b + 1 < b
    · have hmod : (m + 1) % b = m % b + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < b), Nat.mod_eq_of_lt hwrap]
      have hdiv : (m + 1) / b = m / b := by
        have h1 := Nat.div_add_mod m b
        have h2 := Nat.div_add_mod (m + 1) b
        have hmul_eq : b * ((m + 1) / b) = b * (m / b) := by omega
        exact Nat.eq_of_mul_eq_mul_left hb_pos hmul_eq
      rw [hmod, hdiv]
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [digitSum_zero]
      · rw [digitSum_eq_mod_add_div hb hm0]
        omega
    · have hmod_eq : m % b = b - 1 := by
        have := Nat.mod_lt m hb_pos
        omega
      have hmod : (m + 1) % b = 0 := by
        rw [Nat.add_mod, hmod_eq, Nat.mod_eq_of_lt (by omega : 1 < b)]
        have : b - 1 + 1 = b := by omega
        rw [this, Nat.mod_self]
      have hdiv : (m + 1) / b = m / b + 1 := by
        have h1 := Nat.div_add_mod m b
        have h2 := Nat.div_add_mod (m + 1) b
        have hmul_eq : b * ((m + 1) / b) = b * (m / b + 1) := by
          rw [Nat.mul_add, mul_one]
          omega
        exact Nat.eq_of_mul_eq_mul_left hb_pos hmul_eq
      rw [hmod, hdiv, zero_add]
      rcases eq_or_ne m 0 with rfl | hm0
      · simp only [Nat.zero_div, zero_add, digitSum_zero]
        rw [digitSum_eq_mod_add_div hb Nat.one_ne_zero,
          Nat.mod_eq_of_lt (by omega : 1 < b), Nat.div_eq_of_lt (by omega : 1 < b), digitSum_zero]
      · rw [digitSum_eq_mod_add_div hb hm0]
        have hlt : m / b < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) hb
        have hih := ih (m / b) hlt
        omega

private theorem digitSum_add_le {b : ℕ} (hb : 2 ≤ b) :
    ∀ N x y : ℕ, x + y ≤ N → digitSum b (x + y) ≤ digitSum b x + digitSum b y := by
  intro N
  induction N with
  | zero =>
    intro x y hxy
    have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    subst hx; subst hy
    simp [digitSum_zero]
  | succ N ih =>
    intro x y hxy
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [digitSum_zero]
    rcases eq_or_ne y 0 with rfl | hy0
    · simp [digitSum_zero]
    have hb_pos : 0 < b := by omega
    rw [digitSum_eq_mod_add_div hb (by omega : x + y ≠ 0),
      digitSum_eq_mod_add_div hb hx0, digitSum_eq_mod_add_div hb hy0]
    have hxq : x / b < x := Nat.div_lt_self (Nat.pos_of_ne_zero hx0) hb
    have hyq : y / b < y := Nat.div_lt_self (Nat.pos_of_ne_zero hy0) hb
    have hsum_le : x / b + y / b ≤ N := by omega
    by_cases hcarry : x % b + y % b < b
    · have hmod : (x + y) % b = x % b + y % b := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt hcarry]
      have hdiv : (x + y) / b = x / b + y / b := by
        have h1 := Nat.div_add_mod x b
        have h2 := Nat.div_add_mod y b
        have h3 := Nat.div_add_mod (x + y) b
        have hmul_eq : b * ((x + y) / b) = b * (x / b + y / b) := by
          rw [Nat.mul_add]
          omega
        exact Nat.eq_of_mul_eq_mul_left hb_pos hmul_eq
      rw [hmod, hdiv]
      have hih := ih (x / b) (y / b) hsum_le
      omega
    · have hxr := Nat.mod_lt x hb_pos
      have hyr := Nat.mod_lt y hb_pos
      have hmod : (x + y) % b = x % b + y % b - b := by
        rw [Nat.add_mod]
        have hlt2 : x % b + y % b - b < b := by omega
        have heq : x % b + y % b = (x % b + y % b - b) + b := by omega
        conv_lhs => rw [heq, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt hlt2
      have hdiv : (x + y) / b = x / b + y / b + 1 := by
        have h1 := Nat.div_add_mod x b
        have h2 := Nat.div_add_mod y b
        have h3 := Nat.div_add_mod (x + y) b
        have hmul_eq : b * ((x + y) / b) = b * (x / b + y / b + 1) := by
          rw [Nat.mul_add, Nat.mul_add, mul_one]
          omega
        exact Nat.eq_of_mul_eq_mul_left hb_pos hmul_eq
      rw [hmod, hdiv]
      have hstep1 := digitSum_succ_le hb (x / b + y / b)
      have hstep2 := ih (x / b) (y / b) hsum_le
      omega

private theorem digitSum_pow {b : ℕ} (hb : 2 ≤ b) (j : ℕ) : digitSum b (b ^ j) = 1 := by
  induction j with
  | zero =>
    rw [pow_zero, digitSum_eq_mod_add_div hb Nat.one_ne_zero,
      Nat.mod_eq_of_lt (by omega : 1 < b), Nat.div_eq_of_lt (by omega : 1 < b), digitSum_zero]
  | succ j ih =>
    have hpos : 0 < b ^ (j + 1) := pow_pos (by omega) _
    rw [digitSum_eq_mod_add_div hb hpos.ne', pow_succ', Nat.mul_mod_right,
      Nat.mul_div_right _ (by omega : 0 < b), zero_add, ih]

private theorem digitSum_pow_sub_one {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    digitSum b (b ^ k - 1) = (b - 1) * k := by
  induction k with
  | zero => simp [digitSum_zero]
  | succ k ih =>
    have hpow_ge : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)
    have hpow_succ_ge : 1 ≤ b ^ (k + 1) := Nat.one_le_pow (k + 1) b (by omega)
    have hadd1 : b * (b ^ k - 1) + (b - 1) + 1 = b ^ (k + 1) := by
      calc
        b * (b ^ k - 1) + (b - 1) + 1 = b * (b ^ k - 1) + b := by omega
        _ = b * (b ^ k - 1 + 1) := by ring
        _ = b * b ^ k := by
          congr 1
          omega
        _ = b ^ (k + 1) := (pow_succ' b k).symm
    have hsplit : b ^ (k + 1) - 1 = b * (b ^ k - 1) + (b - 1) := by omega
    have hne : b ^ (k + 1) - 1 ≠ 0 := by omega
    rw [digitSum_eq_mod_add_div hb hne, hsplit, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega : b - 1 < b), Nat.mul_add_div (by omega : 0 < b),
      Nat.div_eq_of_lt (by omega : b - 1 < b), add_zero, ih]
    ring

private noncomputable def totalDigitSum {n : ℕ} (b : ℕ) (w : Fin n →₀ ℕ) : ℕ :=
  ∑ i : Fin n, digitSum b (w i)

private theorem totalDigitSum_add_le {n b : ℕ} (hb : 2 ≤ b) (u v : Fin n →₀ ℕ) :
    totalDigitSum b (u + v) ≤ totalDigitSum b u + totalDigitSum b v := by
  simp only [totalDigitSum, Finsupp.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ digitSum_add_le hb (u i + v i) (u i) (v i) le_rfl

private theorem totalDigitSum_list_sum {n b : ℕ} (hb : 2 ≤ b) (l : List (Fin n →₀ ℕ)) :
    totalDigitSum b l.sum ≤ (l.map (totalDigitSum b)).sum := by
  induction l with
  | nil => simp [totalDigitSum, digitSum_zero]
  | cons a t ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (totalDigitSum_add_le hb a t.sum).trans (Nat.add_le_add_left ih _)

private theorem totalDigitSum_le_one_of_mem_augSet {n b : ℕ} (hb : 2 ≤ b)
    {y : Fin n →₀ ℕ} (hy : y ∈ abelianAugSet n (placeMacroSet n b)) :
    totalDigitSum b y ≤ 1 := by
  rcases hy with ⟨i, rfl⟩ | ⟨i, j, _, rfl⟩
  · have hsum : totalDigitSum b (abelianGen i) = digitSum b 1 := by
      simp only [totalDigitSum, abelianGen_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hxi
        simp [Ne.symm hxi, digitSum_zero]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    have h1 : digitSum b 1 = 1 := by
      have h0 := digitSum_pow hb 0
      rwa [pow_zero] at h0
    rw [hsum, h1]
  · have hsum : totalDigitSum b (b ^ j • abelianGen i) = digitSum b (b ^ j) := by
      simp only [totalDigitSum, Finsupp.smul_apply, smul_eq_mul, abelianGen_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hxi
        simp [Ne.symm hxi, digitSum_zero]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    rw [hsum, digitSum_pow hb j]

/-- Exponential expansion of `A_n` augmented with the base-`b` place-notation macro set:
for `1 ≤ n`, `2 ≤ b`, and `1 ≤ s`,
`b^{s / (n (b - 1)) - 1} ≤ f_{G'}(s) ≤ n b * b^{s / (n (b - 1))}`. -/
theorem abelian_place_expansion {n b s : ℕ} (hn : 1 ≤ n) (hb : 2 ≤ b) (hs : 1 ≤ s) :
    ∃ fVal : ℕ,
      abelianExpansion n (placeMacroSet n b) s = fVal ∧
      (b : ℝ) ^ ((s : ℝ) / ((n : ℝ) * ((b : ℝ) - 1)) - 1) ≤ (fVal : ℝ) ∧
      (fVal : ℝ) ≤ (n * b : ℝ) * (b : ℝ) ^ ((s : ℝ) / ((n : ℝ) * ((b : ℝ) - 1))) := by
  have hb_real : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hb)
  have hb_ge_one : (1 : ℝ) ≤ (b : ℝ) := hb_real.le
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hb_sub_pos : (0 : ℝ) < (b : ℝ) - 1 := by linarith
  have hnb_pos : (0 : ℝ) < (n : ℝ) * ((b : ℝ) - 1) := mul_pos hn_pos hb_sub_pos
  have hnb_nat_pos : 0 < n * (b - 1) := Nat.mul_pos (by omega) (by omega)
  let q : ℕ := s / (n * (b - 1))
  let k : ℕ := q + 1
  let wk : Fin n →₀ ℕ := ∑ i : Fin n, (b ^ k - 1) • abelianGen i
  have hwk_apply : ∀ x : Fin n, wk x = b ^ k - 1 := by
    intro x
    simp [wk]
  have hwk_not_aug : wk ∉ abelianAugBall n (placeMacroSet n b) s := by
    rintro ⟨l, hl, hsum, hlen⟩
    have htds_wk : totalDigitSum b wk = n * ((b - 1) * k) := by
      simp [totalDigitSum, hwk_apply, digitSum_pow_sub_one hb k]
    have htds_le : totalDigitSum b l.sum ≤ l.length := by
      calc
        totalDigitSum b l.sum ≤ (l.map (totalDigitSum b)).sum := totalDigitSum_list_sum hb l
        _ ≤ (l.map (fun _ ↦ 1)).sum :=
          List.sum_le_sum fun y hy ↦ totalDigitSum_le_one_of_mem_augSet hb (hl y hy)
        _ = l.length := by simp
    rw [hsum, htds_wk] at htds_le
    have hsk : s < n * ((b - 1) * k) := by
      have hdiv : s < s / (n * (b - 1)) * (n * (b - 1)) + n * (b - 1) :=
        Nat.lt_div_mul_add hnb_nat_pos
      have hmul : s / (n * (b - 1)) * (n * (b - 1)) + n * (b - 1) = n * ((b - 1) * k) := by
        dsimp [k, q]
        ring
      rw [hmul] at hdiv
      exact hdiv
    omega
  have hwk_ball : wk ∈ abelianBall n (n * b ^ k) := by
    rw [mem_abelianBall_iff]
    have hlen_wk : abelianLength wk = n * (b ^ k - 1) := by
      rw [abelianLength_def]
      simp [hwk_apply]
    rw [hlen_wk]
    exact Nat.mul_le_mul_left n (Nat.sub_le _ _)
  have hnot_sub : ¬ abelianBall n (n * b ^ k) ⊆ abelianAugBall n (placeMacroSet n b) s :=
    fun hsub ↦ hwk_not_aug (hsub hwk_ball)
  have hexp_lt : abelianExpansion n (placeMacroSet n b) s < ((n * b ^ k : ℕ) : ℕ∞) :=
    abelianExpansion_lt_of_not_subset hnot_sub
  have hexp_ne_top : abelianExpansion n (placeMacroSet n b) s ≠ ⊤ :=
    ne_of_lt (lt_of_lt_of_le hexp_lt le_top)
  let fVal : ℕ := (abelianExpansion n (placeMacroSet n b) s).toNat
  have hfVal_eq : abelianExpansion n (placeMacroSet n b) s = (fVal : ℕ∞) :=
    (ENat.natCast_toNat hexp_ne_top).symm
  refine ⟨fVal, hfVal_eq, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos q with hq0 | hq_pos
    · have hs_lt : s < n * (b - 1) := by
        by_contra hge
        have : 1 ≤ s / (n * (b - 1)) := Nat.div_pos (Nat.not_lt.mp hge) hnb_nat_pos
        omega
      have hs_lt_real : (s : ℝ) < (n : ℝ) * ((b : ℝ) - 1) := by
        have hcast : ((n * (b - 1) : ℕ) : ℝ) = (n : ℝ) * ((b : ℝ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
        rw [← hcast]
        exact_mod_cast hs_lt
      have hexp_nonpos : (s : ℝ) / ((n : ℝ) * ((b : ℝ) - 1)) - 1 ≤ 0 := by
        have : (s : ℝ) / ((n : ℝ) * ((b : ℝ) - 1)) < 1 := (div_lt_one hnb_pos).mpr hs_lt_real
        linarith
      have hpow_le_one : (b : ℝ) ^ ((s : ℝ) / ((n : ℝ) * ((b : ℝ) - 1)) - 1) ≤ 1 := by
        calc
          (b : ℝ) ^ ((s : ℝ) / ((n : ℝ) * ((b : ℝ) - 1)) - 1) ≤ (b : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hb_ge_one hexp_nonpos
          _ = 1 := Real.rpow_zero _
      have hs_le_fVal : s ≤ fVal := by
        have h := natCast_le_abelianExpansion (n := n) (s := s) (placeMacroSet n b)
        rw [hfVal_eq, Nat.cast_le] at h
        exact h
      have hs_ge_one : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      have sf_le : (s : ℝ) ≤ (fVal : ℝ) := by exact_mod_cast hs_le_fVal
      linarith
    · have hsub_q : abelianBall n (b ^ q) ⊆ abelianAugBall n (placeMacroSet n b) s :=
        abelianBall_pow_subset_abelianAugBall hb hq_pos (Nat.div_mul_le_self s (n * (b - 1)))
      have hpow_le_fVal : b ^ q ≤ fVal := by
        have h := natCast_le_abelianExpansion_of_subset hsub_q
        rw [hfVal_eq, Nat.cast_le] at h
        exact h
      have hlt_k : s < k * (n * (b - 1)) := by
        have hdiv : s < q * (n * (b - 1)) + n * (b - 1) := Nat.lt_div_mul_add hnb_nat_pos
        dsimp [k]
        linarith
      have hlt_k_real : (s : ℝ) < ((q : ℝ) + 1) * ((n : ℝ) * ((b : ℝ) - 1)) := by
        have hcast : ((k * (n * (b - 1)) : ℕ) : ℝ) =
            ((q : ℝ) + 1) * ((n : ℝ) * ((b : ℝ) - 1)) := by
          dsimp [k]
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
            Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
        rw [← hcast]
        exact_mod_cast hlt_k
      have hexp_le_q : (s : ℝ) / ((n : ℝ) * ((b : ℝ) - 1)) - 1 ≤ (q : ℝ) := by
        have : (s : ℝ) / ((n : ℝ) * ((b : ℝ) - 1)) < (q : ℝ) + 1 :=
          (div_lt_iff₀ hnb_pos).mpr hlt_k_real
        linarith
      calc
        (b : ℝ) ^ ((s : ℝ) / ((n : ℝ) * ((b : ℝ) - 1)) - 1) ≤ (b : ℝ) ^ (q : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hb_ge_one hexp_le_q
        _ = ((b ^ q : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow]
        _ ≤ (fVal : ℝ) := by exact_mod_cast hpow_le_fVal
  · have hfVal_lt : fVal < n * b ^ k := by
      rw [hfVal_eq, Nat.cast_lt] at hexp_lt
      exact hexp_lt
    have hq_le_div : (q : ℝ) * ((n : ℝ) * ((b : ℝ) - 1)) ≤ (s : ℝ) := by
      have hcast : ((q * (n * (b - 1)) : ℕ) : ℝ) = (q : ℝ) * ((n : ℝ) * ((b : ℝ) - 1)) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
      rw [← hcast]
      exact_mod_cast Nat.div_mul_le_self s (n * (b - 1))
    have hk_le : (k : ℝ) ≤ (s : ℝ) / ((n : ℝ) * ((b : ℝ) - 1)) + 1 := by
      have : (q : ℝ) ≤ (s : ℝ) / ((n : ℝ) * ((b : ℝ) - 1)) :=
        (le_div_iff₀ hnb_pos).mpr hq_le_div
      dsimp [k]
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    calc
      (fVal : ℝ) ≤ ((n * b ^ k : ℕ) : ℝ) := by exact_mod_cast hfVal_lt.le
      _ = (n : ℝ) * (b : ℝ) ^ (k : ℝ) := by
        rw [Nat.cast_mul, Real.rpow_natCast, Nat.cast_pow]
      _ ≤ (n : ℝ) * (b : ℝ) ^ ((s : ℝ) / ((n : ℝ) * ((b : ℝ) - 1)) + 1) := by
        gcongr
      _ = (n : ℝ) * ((b : ℝ) ^ ((s : ℝ) / ((n : ℝ) * ((b : ℝ) - 1))) * (b : ℝ)) := by
        rw [Real.rpow_add_one hb_pos.ne']
      _ = (n * b : ℝ) * (b : ℝ) ^ ((s : ℝ) / ((n : ℝ) * ((b : ℝ) - 1))) := by ring

/-! ### Section 3.5.1 Regime-Discrimination Benchmarks in `A_1` -/

private theorem eval_zero_list_sum (l : List (Fin 1 →₀ ℕ)) :
    l.sum 0 = (l.map (· 0)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

private theorem fin1_eq_smul_abelianGen (y : Fin 1 →₀ ℕ) :
    y = y 0 • abelianGen 0 := by
  ext
  simp

private theorem sum_le_length_mul {c : ℕ} :
    ∀ {as : List ℕ}, (∀ a ∈ as, a ≤ c) → as.sum ≤ as.length * c
  | [], _ => by simp
  | a :: as, hle => by
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha := hle a List.mem_cons_self
    have has := sum_le_length_mul (fun y hy ↦ hle y (List.mem_cons_of_mem a hy))
    omega

private theorem eq_of_le_of_sum_eq_length_mul {c : ℕ} :
    ∀ {as : List ℕ}, (∀ a ∈ as, a ≤ c) → as.sum = as.length * c → ∀ a ∈ as, a = c
  | [], _, _, _, ha => absurd ha List.not_mem_nil
  | a :: as, hle, hsum, x, hx => by
    have ha : a ≤ c := hle a List.mem_cons_self
    have has_le : as.sum ≤ as.length * c :=
      sum_le_length_mul (fun y hy ↦ hle y (List.mem_cons_of_mem a hy))
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul] at hsum
    have ha_eq : a = c := by omega
    have has_eq : as.sum = as.length * c := by omega
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ha_eq
    · exact eq_of_le_of_sum_eq_length_mul
        (fun y hy ↦ hle y (List.mem_cons_of_mem a hy)) has_eq x hmem

private theorem coord_le_pow_pred_of_place_rep {b j : ℕ} (hb : 2 ≤ b) (hj : 1 ≤ j)
    {l : List (Fin 1 →₀ ℕ)}
    (hl : ∀ y ∈ l, y ∈ abelianAugSet 1 (placeMacroSet 1 b \ {b ^ j • abelianGen 0}))
    (hsum : l.sum = b ^ j • abelianGen 0) :
    ∀ y ∈ l, y 0 ≤ b ^ (j - 1) := by
  intro y hy
  have hy_le_sum : y 0 ≤ b ^ j := by
    have h1 : y 0 ≤ (l.map (· 0)).sum := List.le_sum_of_mem (List.mem_map_of_mem hy)
    have h2 : l.sum 0 = b ^ j := by simp [hsum]
    rwa [← eval_zero_list_sum, h2] at h1
  rcases hl y hy with ⟨i, rfl⟩ | ⟨⟨i, k, _, rfl⟩, hne⟩
  · rw [Subsingleton.elim i 0]
    simp only [abelianGen_apply, ↓reduceIte]
    exact Nat.one_le_pow _ _ (by omega)
  · rw [Subsingleton.elim i 0] at hne hy_le_sum ⊢
    simp only [Finsupp.smul_apply, smul_eq_mul, abelianGen_apply, ↓reduceIte, mul_one]
      at hy_le_sum ⊢
    have hkj_le : k ≤ j := (Nat.pow_le_pow_iff_right (by omega : 1 < b)).mp hy_le_sum
    have hkj_ne : k ≠ j := fun h ↦ hne (by simp [h])
    exact Nat.pow_le_pow_right (by omega) (by omega)

private theorem length_ge_of_place_rep {b j : ℕ} (hb : 2 ≤ b) (hj : 1 ≤ j)
    {l : List (Fin 1 →₀ ℕ)}
    (hl : ∀ y ∈ l, y ∈ abelianAugSet 1 (placeMacroSet 1 b \ {b ^ j • abelianGen 0}))
    (hsum : l.sum = b ^ j • abelianGen 0) :
    b ≤ l.length := by
  have hcoord := coord_le_pow_pred_of_place_rep hb hj hl hsum
  have hbj : b * b ^ (j - 1) = b ^ j := by
    conv_rhs => rw [← Nat.sub_add_cancel hj, pow_succ']
  have hsum_le : b * b ^ (j - 1) ≤ l.length * b ^ (j - 1) := by
    calc
      b * b ^ (j - 1) = b ^ j := hbj
      _ = l.sum 0 := by simp [hsum]
      _ = (l.map (· 0)).sum := eval_zero_list_sum l
      _ ≤ (l.map (· 0)).length * b ^ (j - 1) :=
        sum_le_length_mul fun a ha ↦ by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
          exact hcoord y hy
      _ = l.length * b ^ (j - 1) := by simp
  exact Nat.le_of_mul_le_mul_right hsum_le (pow_pos (by omega) _)

/-- In `A_1`, every place-notation macro `b ^ j • abelianGen 0` (`2 ≤ b`, `1 ≤ j`) has
wrapped length `b`, independent of `j`. -/
theorem abelianWrappedLength_placeMacro {b j : ℕ} (hb : 2 ≤ b) (hj : 1 ≤ j) :
    abelianWrappedLength 1 (placeMacroSet 1 b) (b ^ j • abelianGen 0) = b := by
  rw [abelianWrappedLength_def]
  apply le_antisymm
  · let v : Fin 1 →₀ ℕ := b ^ (j - 1) • abelianGen 0
    have hv_mem :
        v ∈ abelianAugSet 1 (placeMacroSet 1 b \ {b ^ j • abelianGen 0}) := by
      by_cases hj1 : j = 1
      · subst hj1
        exact Or.inl ⟨0, by simp [v]⟩
      · refine Or.inr ⟨⟨0, j - 1, by omega, rfl⟩, ?_⟩
        intro heq
        have heval := congrFun (congrArg DFunLike.coe heq) 0
        simp only [v, Finsupp.smul_apply, smul_eq_mul, abelianGen_apply, ↓reduceIte,
          mul_one] at heval
        have := Nat.pow_right_injective hb heval
        omega
    have hrep := abelianAugLength_le_of_rep (l := List.replicate b v)
      (M := placeMacroSet 1 b \ {b ^ j • abelianGen 0}) (w := b ^ j • abelianGen 0)
      (fun y hy ↦ (List.mem_replicate.mp hy).2 ▸ hv_mem)
      (by
        simp only [v, List.sum_replicate, ← mul_smul]
        congr 1
        conv_rhs => rw [← Nat.sub_add_cancel hj, pow_succ'])
    simpa using hrep
  · obtain ⟨l, hl, hsum, hlen⟩ :=
      abelianAugLength_spec 1 (placeMacroSet 1 b \ {b ^ j • abelianGen 0})
        (b ^ j • abelianGen 0)
    exact hlen ▸ length_ge_of_place_rep hb hj hl hsum

private theorem mem_eq_pow_pred_of_optimal_place_rep {b j : ℕ} (hb : 2 ≤ b) (hj : 1 ≤ j)
    {l : List (Fin 1 →₀ ℕ)}
    (hl : ∀ y ∈ l, y ∈ abelianAugSet 1 (placeMacroSet 1 b \ {b ^ j • abelianGen 0}))
    (hsum : l.sum = b ^ j • abelianGen 0) (hlen : l.length = b) :
    ∀ y ∈ l, y = b ^ (j - 1) • abelianGen 0 := by
  have hcoord := coord_le_pow_pred_of_place_rep hb hj hl hsum
  have hmap_le : ∀ a ∈ l.map (· 0), a ≤ b ^ (j - 1) := by
    intro a ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
    exact hcoord y hy
  have hmap_sum : (l.map (· 0)).sum = (l.map (· 0)).length * b ^ (j - 1) := by
    rw [← eval_zero_list_sum, hsum, List.length_map, hlen]
    simp only [Finsupp.smul_apply, smul_eq_mul, abelianGen_apply, ↓reduceIte, mul_one]
    conv_lhs => rw [← Nat.sub_add_cancel hj, pow_succ']
  intro y hy
  have hy0 : y 0 = b ^ (j - 1) :=
    eq_of_le_of_sum_eq_length_mul hmap_le hmap_sum (y 0) (List.mem_map_of_mem hy)
  rw [fin1_eq_smul_abelianGen y, hy0]

private theorem foldr_const_zero {α : Type*} (l : List α) {p : α → Prop}
    {inst : ∀ a, Decidable (p a)} (f : α → ℕ) (hfalse : ∀ x ∈ l, ¬ p x) :
    l.foldr (fun v acc ↦ @dite ℕ (p v) (inst v) (fun _ ↦ max (f v) acc) (fun _ ↦ acc)) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have hna : ¬ p a := hfalse a List.mem_cons_self
    simp only [List.foldr_cons, hna, ↓reduceDIte]
    exact ih (fun x hx ↦ hfalse x (List.mem_cons_of_mem a hx))

private theorem foldr_le_const_val {α : Type*} {v₀ : α} (l : List α)
    (heq : ∀ x ∈ l, x = v₀) {p : α → Prop} {inst : ∀ a, Decidable (p a)}
    (hp : p v₀) (f : α → ℕ) :
    l.foldr (fun v acc ↦ @dite ℕ (p v) (inst v) (fun _ ↦ max (f v) acc) (fun _ ↦ acc)) 0 ≤
      f v₀ := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : a = v₀ := heq a List.mem_cons_self
    subst ha
    simp only [List.foldr_cons, hp, ↓reduceDIte]
    exact max_le le_rfl (ih (fun x hx ↦ heq x (List.mem_cons_of_mem a hx)))

private theorem foldr_const_val {α : Type*} {v₀ : α} {l : List α} (hne : l ≠ [])
    (heq : ∀ x ∈ l, x = v₀) {p : α → Prop} {inst : ∀ a, Decidable (p a)}
    (hp : p v₀) (f : α → ℕ) :
    l.foldr (fun v acc ↦ @dite ℕ (p v) (inst v) (fun _ ↦ max (f v) acc) (fun _ ↦ acc)) 0 =
      f v₀ := by
  have hle := foldr_le_const_val (inst := inst) l heq hp f
  cases l with
  | nil => exact absurd rfl hne
  | cons a t =>
    have ha : a = v₀ := heq a List.mem_cons_self
    subst ha
    have hge : f a ≤ (a :: t).foldr
        (fun v acc ↦ @dite ℕ (p v) (inst v) (fun _ ↦ max (f v) acc) (fun _ ↦ acc)) 0 := by
      simp only [List.foldr_cons, hp, ↓reduceDIte]
      exact le_max_left _ _
    exact le_antisymm hle hge

private theorem abelianDepth_placeMacro_succ {b : ℕ} (hb : 2 ≤ b) :
    ∀ k : ℕ, abelianDepth 1 (placeMacroSet 1 b) (b ^ (k + 1) • abelianGen 0) = k + 1
  | 0 => by
    let M := placeMacroSet 1 b
    let u : Fin 1 →₀ ℕ := b ^ 1 • abelianGen 0
    have hu_len : abelianLength u = b := by simp [u]
    have hnot : ¬ (u ∈ abelianGenSet 1 ∨ abelianLength u = 0) := by
      rintro (⟨i, hi⟩ | h0)
      · have h1 : abelianLength (abelianGen i) = 1 := abelianLength_abelianGen i
        rw [hi, hu_len] at h1
        omega
      · omega
    change abelianDepth 1 M u = 1
    rw [abelianDepth_def]
    simp only [hnot, ↓reduceIte]
    let l := Classical.choose (abelianAugLength_spec 1 (M \ {u}) u)
    have hspec := Classical.choose_spec (abelianAugLength_spec 1 (M \ {u}) u)
    have hlen_b : l.length = b :=
      hspec.2.2.trans (abelianWrappedLength_placeMacro hb le_rfl)
    have hall : ∀ y ∈ l, y = abelianGen 0 := by
      intro y hy
      simpa using mem_eq_pow_pred_of_optimal_place_rep hb le_rfl hspec.1 hspec.2.1 hlen_b y hy
    have hfalse : ∀ x ∈ l, ¬ (x ∈ M \ {u} ∧ abelianLength x < abelianLength u) := by
      intro x hx hcond
      rw [hall x hx] at hcond
      obtain ⟨_, m, hm1, hm_eq⟩ := hcond.1.1
      have hlen_m := congrArg abelianLength hm_eq
      simp only [abelianLength_abelianGen, abelianLength_smul, mul_one] at hlen_m
      have : b ≤ b ^ m := by
        simpa using Nat.pow_le_pow_right (by omega : 0 < b) hm1
      omega
    rw [foldr_const_zero l _ hfalse]
  | m + 1 => by
    let M := placeMacroSet 1 b
    let u : Fin 1 →₀ ℕ := b ^ (m + 2) • abelianGen 0
    let v₀ : Fin 1 →₀ ℕ := b ^ (m + 1) • abelianGen 0
    have hu_len : abelianLength u = b ^ (m + 2) := by simp [u]
    have hv_len : abelianLength v₀ = b ^ (m + 1) := by simp [v₀]
    have hlt_pow : b ^ (m + 1) < b ^ (m + 2) :=
      Nat.pow_lt_pow_right (by omega : 1 < b) (by omega)
    have hnot : ¬ (u ∈ abelianGenSet 1 ∨ abelianLength u = 0) := by
      have hge2 : 2 ≤ b ^ (m + 2) := by
        calc
          2 ≤ b ^ 1 := by simpa using hb
          _ ≤ b ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      rintro (⟨i, hi⟩ | h0)
      · have h1 : abelianLength (abelianGen i) = 1 := abelianLength_abelianGen i
        rw [hi, hu_len] at h1
        omega
      · omega
    change abelianDepth 1 M u = m + 2
    rw [abelianDepth_def]
    simp only [hnot, ↓reduceIte]
    let l := Classical.choose (abelianAugLength_spec 1 (M \ {u}) u)
    have hspec := Classical.choose_spec (abelianAugLength_spec 1 (M \ {u}) u)
    have hlen_b : l.length = b :=
      hspec.2.2.trans (abelianWrappedLength_placeMacro hb (by omega))
    have hne_nil : l ≠ [] := by
      intro hnil
      rw [hnil, List.length_nil] at hlen_b
      omega
    have hall : ∀ y ∈ l, y = v₀ :=
      mem_eq_pow_pred_of_optimal_place_rep hb (by omega) hspec.1 hspec.2.1 hlen_b
    have hp : v₀ ∈ M \ {u} ∧ abelianLength v₀ < abelianLength u := by
      refine ⟨⟨⟨0, m + 1, by omega, rfl⟩, ?_⟩, by omega⟩
      intro heq
      have := congrArg abelianLength heq
      omega
    rw [foldr_const_val hne_nil hall hp _, abelianDepth_placeMacro_succ hb m]
    omega

/-- In `A_1`, every place-notation macro `b ^ j • abelianGen 0` (`2 ≤ b`, `1 ≤ j`) has
recursive monoid depth `j`. -/
theorem abelianDepth_placeMacro {b j : ℕ} (hb : 2 ≤ b) (hj : 1 ≤ j) :
    abelianDepth 1 (placeMacroSet 1 b) (b ^ j • abelianGen 0) = j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [add_comm 1 k]
  exact abelianDepth_placeMacro_succ hb k

end Papers.arxiv_2603_20396
