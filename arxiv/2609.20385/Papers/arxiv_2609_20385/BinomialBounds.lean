module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuang-Shuang Li, Ya-Ting Xu, Xiao-Hui Yan,
   "A problem of Yang and Chen on weighted representation functions", arXiv:2609.20385,
   https://arxiv.org/abs/2609.20385v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shuang-Shuang Li, Ya-Ting Xu, and Xiao-Hui Yan,
"A problem of Yang and Chen on weighted representation functions", arXiv:2609.20385 (v1),
https://arxiv.org/abs/2609.20385v1. Original paper copyright (c) 2026 Shuang-Shuang Li, Ya-Ting Xu,
and Xiao-Hui Yan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2609_20385/README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Card

import PaperLib.Combinatorics.Enumerative.CentralBinomial

/-!
# Sign-Sum Counting and Near-Central Binomial Asymptotics

This module formalizes the exact counting formula for fixed-sum sign vectors in $\{-1, 1\}^M$,
two-sided Wallis bounds for the middle binomial coefficient $\binom{M}{\lfloor M / 2 \rfloor}$,
and uniform asymptotic bounds for near-central binomial coefficients $\binom{M}{(M + h) / 2}$ in the
regime $h \equiv M \pmod{2}$ and $|h| \le H \sqrt{M}$.

For downstream block-counting arguments over finite subsets $P \subseteq \mathbb{N}$, we also
provide the finite-support sign-sequence slice `NumberTheory.finsetSignSumSet` and identify its
cardinality with `NumberTheory.signSumSet`.

## Main declarations

- `NumberTheory.signSumSet`, `NumberTheory.signSumSet_def`, `NumberTheory.mem_signSumSet_iff`,
  `NumberTheory.finite_signSumSet`: fixed-sum sign vectors in $\{-1, 1\}^M$ and finiteness.
- `NumberTheory.finsetSignSumSet`, `NumberTheory.finsetSignSumSet_def`,
  `NumberTheory.mem_finsetSignSumSet_iff`, `NumberTheory.finite_finsetSignSumSet`,
  `NumberTheory.ncard_finsetSignSumSet_eq`: finite-support sign sequences on
  $P \subseteq \mathbb{N}$ and cardinality reduction to `NumberTheory.signSumSet`.
- `NumberTheory.middleChoose_le_two_pow_div_sqrt`,
  `NumberTheory.exists_two_pow_div_sqrt_le_middleChoose`,
  `NumberTheory.isTheta_middleChoose`: two-sided Wallis bounds and $\Theta(2^M / \sqrt{M})$
  asymptotics for $\binom{M}{\lfloor M / 2 \rfloor}$.
- `NumberTheory.ncard_signSumSet`, `NumberTheory.ncard_signSumSet_le_two_pow_div_sqrt`,
  `NumberTheory.exists_ncard_signSumSet_le`: exact binomial formula and uniform $O(2^M / \sqrt{M})$
  upper bound for `#signSumSet M h`.
- `NumberTheory.nearCentralChoose_asymp`, `NumberTheory.isTheta_nearCentralChoose`: uniform
  two-sided bounds and sequential $\Theta$-asymptotics for $\binom{M}{(M + h) / 2}$ when
  $h \equiv M \pmod{2}$ and $|h| \le H \sqrt{M}$.
- `NumberTheory.ncard_signSumSet_four_zero`, `NumberTheory.ncard_signSumSet_four_one`: concrete
  benchmark evaluations for $M = 4$.

## Source correspondence

Source file: `BAMS_preview.tex` (`arXiv:2609.20385v1`):

- `\label{lem:binomial}`: `NumberTheory.ncard_signSumSet`,
  `NumberTheory.ncard_signSumSet_le_two_pow_div_sqrt`, `NumberTheory.exists_ncard_signSumSet_le`,
  `NumberTheory.middleChoose_le_two_pow_div_sqrt`,
  `NumberTheory.exists_two_pow_div_sqrt_le_middleChoose`, `NumberTheory.isTheta_middleChoose`.
- `\label{lem:binomial2}`: `NumberTheory.nearCentralChoose_asymp`,
  `NumberTheory.isTheta_nearCentralChoose`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Asymptotics

namespace NumberTheory

/-! ### Fixed-sum sign-vector slices and finiteness -/

/-- The set of sign vectors $\delta \in \{-1, 1\}^M$ whose coordinates sum to $h$. -/
def signSumSet (M : ℕ) (h : ℤ) : Set (Fin M → ℤ) :=
  {δ : Fin M → ℤ | (∀ i, δ i = -1 ∨ δ i = 1) ∧ ∑ i, δ i = h}

/-- Unfolding identity for `NumberTheory.signSumSet`. -/
theorem signSumSet_def (M : ℕ) (h : ℤ) :
    signSumSet M h = {δ : Fin M → ℤ | (∀ i, δ i = -1 ∨ δ i = 1) ∧ ∑ i, δ i = h} :=
  rfl

@[simp, grind =]
theorem mem_signSumSet_iff {M : ℕ} {h : ℤ} {δ : Fin M → ℤ} :
    δ ∈ signSumSet M h ↔ (∀ i, δ i = -1 ∨ δ i = 1) ∧ ∑ i, δ i = h :=
  Iff.rfl

/-- Every fixed-sum sign-vector slice in $\{-1, 1\}^M$ is finite. -/
theorem finite_signSumSet (M : ℕ) (h : ℤ) : (signSumSet M h).Finite := by
  have hamb : {f : Fin M → ℤ | ∀ i, f i ∈ ({-1, 1} : Set ℤ)}.Finite :=
    Set.Finite.pi' fun _ ↦ (Set.finite_singleton 1).insert (-1)
  refine hamb.subset fun δ hδ i ↦ ?_
  simpa using hδ.1 i

/-- The set of integer sequences supported on a finite subset $P \subseteq \mathbb{N}$, taking
values in $\{1, -1\}$ on $P$ and $0$ outside $P$, whose sum over $P$ equals $h$. -/
def finsetSignSumSet (P : Finset ℕ) (h : ℤ) : Set (ℕ → ℤ) :=
  {ε : ℕ → ℤ | (∀ x ∈ P, ε x = 1 ∨ ε x = -1) ∧ (∀ x ∉ P, ε x = 0) ∧ ∑ x ∈ P, ε x = h}

/-- Unfolding identity for `NumberTheory.finsetSignSumSet`. -/
theorem finsetSignSumSet_def (P : Finset ℕ) (h : ℤ) :
    finsetSignSumSet P h =
      {ε : ℕ → ℤ | (∀ x ∈ P, ε x = 1 ∨ ε x = -1) ∧ (∀ x ∉ P, ε x = 0) ∧ ∑ x ∈ P, ε x = h} :=
  rfl

@[simp, grind =]
theorem mem_finsetSignSumSet_iff {P : Finset ℕ} {h : ℤ} {ε : ℕ → ℤ} :
    ε ∈ finsetSignSumSet P h ↔
      (∀ x ∈ P, ε x = 1 ∨ ε x = -1) ∧ (∀ x ∉ P, ε x = 0) ∧ ∑ x ∈ P, ε x = h :=
  Iff.rfl

private noncomputable def extendSignVec (P : Finset ℕ) (δ : Fin P.card → ℤ) (x : ℕ) : ℤ :=
  if hx : x ∈ P then δ (P.equivFin ⟨x, hx⟩) else 0

private lemma injective_extendSignVec (P : Finset ℕ) :
    Function.Injective (extendSignVec P) := by
  intro δ₁ δ₂ hEq
  funext i
  let x := P.equivFin.symm i
  have hx := congr_fun hEq x.1
  simpa [extendSignVec, x.2, x] using hx

private lemma image_extendSignVec_signSumSet (P : Finset ℕ) (h : ℤ) :
    extendSignVec P '' signSumSet P.card h = finsetSignSumSet P h := by
  ext ε
  constructor
  · rintro ⟨δ, hδ, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [extendSignVec, hx, ↓reduceDIte]
      exact (hδ.1 (P.equivFin ⟨x, hx⟩)).symm
    · intro x hx
      simp [extendSignVec, hx]
    · rw [← P.sum_attach, P.attach_eq_univ]
      have hsum : ∑ x : ↥P, extendSignVec P δ x.1 = ∑ x : ↥P, δ (P.equivFin x) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp [extendSignVec, x.2]
      rw [hsum, Equiv.sum_comp P.equivFin δ]
      exact hδ.2
  · intro hε
    rcases hε with ⟨hin, hout, hsum⟩
    refine ⟨fun i ↦ ε (P.equivFin.symm i).1, ⟨?_, ?_⟩, ?_⟩
    · intro i
      exact (hin _ (P.equivFin.symm i).2).symm
    · have hcomp := Equiv.sum_comp P.equivFin.symm fun x : ↥P ↦ ε x.1
      rw [hcomp, ← P.attach_eq_univ, P.sum_attach]
      exact hsum
    · funext x
      by_cases hx : x ∈ P
      · simp [extendSignVec, hx]
      · simp [extendSignVec, hx, hout x hx]

/-- Every finite-support fixed-sum sign slice on $P \subseteq \mathbb{N}$ is finite. -/
theorem finite_finsetSignSumSet (P : Finset ℕ) (h : ℤ) : (finsetSignSumSet P h).Finite := by
  rw [← image_extendSignVec_signSumSet P h]
  exact (finite_signSumSet P.card h).image (extendSignVec P)

/-- The number of fixed-sum sign sequences supported on $P$ depends only on `#P` and $h$. -/
theorem ncard_finsetSignSumSet_eq (P : Finset ℕ) (h : ℤ) :
    (finsetSignSumSet P h).ncard = (signSumSet P.card h).ncard := by
  rw [← image_extendSignVec_signSumSet P h]
  exact Set.ncard_image_of_injective (signSumSet P.card h) (injective_extendSignVec P)

/-! ### Wallis two-sided bounds for the middle binomial coefficient -/

private lemma two_mul_odd_middleChoose (m : ℕ) :
    2 * (2 * m + 1).choose m = (2 * (m + 1)).choose (m + 1) := by
  have hsymm : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    have h := Nat.choose_symm (by omega : m ≤ 2 * m + 1)
    rwa [show 2 * m + 1 - m = m + 1 by omega] at h
  have hpasc : (2 * (m + 1)).choose (m + 1) =
      (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
    exact Nat.choose_succ_succ (2 * m + 1) m
  omega

/-- Upper Wallis bound for the middle binomial coefficient:
$\binom{M}{\lfloor M / 2 \rfloor} \le 2^M / \sqrt{M}$ for every integer $M \ge 1$. -/
theorem middleChoose_le_two_pow_div_sqrt {M : ℕ} (hM : 1 ≤ M) :
    (M.choose (M / 2) : ℝ) ≤ (2 : ℝ) ^ M / Real.sqrt M := by
  rcases Nat.even_or_odd' M with ⟨m, rfl | rfl⟩
  · have hm : 1 ≤ m := by omega
    rw [show 2 * m / 2 = m by omega]
    have hlt := (Nat.two_mul_choose_lt_four_pow_div_sqrt_pi_mul hm).le
    have hpow : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    have hm_pos : (0 : ℝ) < (2 * m : ℕ) := by exact_mod_cast (by omega : 0 < 2 * m)
    have hsqrt : Real.sqrt (2 * m : ℕ) ≤ Real.sqrt (Real.pi * m) := by
      apply Real.sqrt_le_sqrt
      push_cast
      have hpi := Real.two_le_pi
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    calc ((2 * m).choose m : ℝ)
        ≤ (4 : ℝ) ^ m / Real.sqrt (Real.pi * m) := hlt
      _ = (2 : ℝ) ^ (2 * m) / Real.sqrt (Real.pi * m) := by rw [hpow]
      _ ≤ (2 : ℝ) ^ (2 * m) / Real.sqrt (2 * m : ℕ) :=
          div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hm_pos) hsqrt
  · rw [show (2 * m + 1) / 2 = m by omega]
    have hlt := Nat.two_mul_choose_lt_four_pow_div_sqrt_pi_mul (Nat.succ_pos m)
    have hchoose : ((2 * (m + 1)).choose (m + 1) : ℝ) = 2 * ((2 * m + 1).choose m : ℝ) := by
      exact_mod_cast (two_mul_odd_middleChoose m).symm
    have hpow : (4 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ (2 * m + 1) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
        show 2 * (m + 1) = 1 + (2 * m + 1) by omega, pow_add, pow_one]
    have hhalf : ((2 * m + 1).choose m : ℝ) ≤
        (2 : ℝ) ^ (2 * m + 1) / Real.sqrt (Real.pi * ((m + 1 : ℕ) : ℝ)) := by
      rw [hchoose, hpow, mul_div_assoc] at hlt
      linarith
    have hm_pos : (0 : ℝ) < (2 * m + 1 : ℕ) := by exact_mod_cast (by omega : 0 < 2 * m + 1)
    have hsqrt : Real.sqrt (2 * m + 1 : ℕ) ≤ Real.sqrt (Real.pi * ((m + 1 : ℕ) : ℝ)) := by
      apply Real.sqrt_le_sqrt
      push_cast
      have hpi := Real.two_le_pi
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    exact hhalf.trans
      (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hm_pos) hsqrt)

private lemma one_third_mul_two_pow_div_sqrt_le_middleChoose {M : ℕ} (hM : 1 ≤ M) :
    (1 / 3 : ℝ) * ((2 : ℝ) ^ M / Real.sqrt M) ≤ (M.choose (M / 2) : ℝ) := by
  rcases Nat.even_or_odd' M with ⟨m, rfl | rfl⟩
  · have hm : 1 ≤ m := by omega
    rw [show 2 * m / 2 = m by omega]
    have hlow := (Nat.four_pow_div_sqrt_pi_mul_lt_two_mul_choose m).le
    have hpow : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    have hpih_pos : (0 : ℝ) < Real.pi * ((m : ℝ) + 1 / 2) := by
      have hpi := Real.two_le_pi
      positivity
    have hsqrt : Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) ≤ 3 * Real.sqrt (2 * m : ℕ) := by
      have h3 : (3 : ℝ) = Real.sqrt 9 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
      rw [h3, ← Real.sqrt_mul (by norm_num)]
      apply Real.sqrt_le_sqrt
      push_cast
      have hpi := Real.pi_le_four
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    have hdiv : (2 : ℝ) ^ (2 * m) / (3 * Real.sqrt (2 * m : ℕ)) ≤
        (4 : ℝ) ^ m / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) := by
      rw [hpow]
      exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hpih_pos) hsqrt
    have hrew : (1 / 3 : ℝ) * ((2 : ℝ) ^ (2 * m) / Real.sqrt (2 * m : ℕ)) =
        (2 : ℝ) ^ (2 * m) / (3 * Real.sqrt (2 * m : ℕ)) := by ring
    linarith
  · rw [show (2 * m + 1) / 2 = m by omega]
    have hlow := (Nat.four_pow_div_sqrt_pi_mul_lt_two_mul_choose (m + 1)).le
    have hchoose : ((2 * (m + 1)).choose (m + 1) : ℝ) = 2 * ((2 * m + 1).choose m : ℝ) := by
      exact_mod_cast (two_mul_odd_middleChoose m).symm
    have hpow : (4 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ (2 * m + 1) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
        show 2 * (m + 1) = 1 + (2 * m + 1) by omega, pow_add, pow_one]
    have hhalf : (2 : ℝ) ^ (2 * m + 1) /
        Real.sqrt (Real.pi * (((m + 1 : ℕ) : ℝ) + 1 / 2)) ≤ ((2 * m + 1).choose m : ℝ) := by
      rw [hchoose, hpow, mul_div_assoc] at hlow
      linarith
    have hpih_pos : (0 : ℝ) < Real.pi * (((m + 1 : ℕ) : ℝ) + 1 / 2) := by
      have hpi := Real.two_le_pi
      positivity
    have hsqrt : Real.sqrt (Real.pi * (((m + 1 : ℕ) : ℝ) + 1 / 2)) ≤
        3 * Real.sqrt (2 * m + 1 : ℕ) := by
      have h3 : (3 : ℝ) = Real.sqrt 9 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
      rw [h3, ← Real.sqrt_mul (by norm_num)]
      apply Real.sqrt_le_sqrt
      push_cast
      have hpi := Real.pi_le_four
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    have hdiv : (2 : ℝ) ^ (2 * m + 1) / (3 * Real.sqrt (2 * m + 1 : ℕ)) ≤
        (2 : ℝ) ^ (2 * m + 1) / Real.sqrt (Real.pi * (((m + 1 : ℕ) : ℝ) + 1 / 2)) :=
      div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hpih_pos) hsqrt
    have hrew : (1 / 3 : ℝ) * ((2 : ℝ) ^ (2 * m + 1) / Real.sqrt (2 * m + 1 : ℕ)) =
        (2 : ℝ) ^ (2 * m + 1) / (3 * Real.sqrt (2 * m + 1 : ℕ)) := by ring
    linarith

/-- Lower Wallis bound for the middle binomial coefficient: there exists an absolute constant
$c_0 > 0$ such that $c_0 \cdot 2^M / \sqrt{M} \le \binom{M}{\lfloor M / 2 \rfloor}$ for every
integer $M \ge 1$. -/
theorem exists_two_pow_div_sqrt_le_middleChoose :
    ∃ c₀ > 0, ∀ ⦃M : ℕ⦄, 1 ≤ M → c₀ * ((2 : ℝ) ^ M / Real.sqrt M) ≤ (M.choose (M / 2) : ℝ) :=
  ⟨1 / 3, by norm_num, fun _ hM ↦ one_third_mul_two_pow_div_sqrt_le_middleChoose hM⟩

/-- The middle binomial coefficient satisfies
$\binom{M}{\lfloor M / 2 \rfloor} = \Theta(2^M / \sqrt{M})$ as $M \to \infty$. -/
theorem isTheta_middleChoose :
    (fun M : ℕ ↦ (M.choose (M / 2) : ℝ)) =Θ[Filter.atTop]
      (fun M : ℕ ↦ (2 : ℝ) ^ M / Real.sqrt M) := by
  refine ⟨Asymptotics.IsBigO.of_bound 1 ?_, Asymptotics.IsBigO.of_bound 3 ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have h1 := middleChoose_le_two_pow_div_sqrt hM
    have hpos1 : (0 : ℝ) ≤ (M.choose (M / 2) : ℝ) := Nat.cast_nonneg _
    have hpos2 : (0 : ℝ) ≤ (2 : ℝ) ^ M / Real.sqrt M := by positivity
    rw [Real.norm_of_nonneg hpos1, Real.norm_of_nonneg hpos2, one_mul]
    exact h1
  · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have h2 := one_third_mul_two_pow_div_sqrt_le_middleChoose hM
    have hpos1 : (0 : ℝ) ≤ (M.choose (M / 2) : ℝ) := Nat.cast_nonneg _
    have hpos2 : (0 : ℝ) ≤ (2 : ℝ) ^ M / Real.sqrt M := by positivity
    rw [Real.norm_of_nonneg hpos1, Real.norm_of_nonneg hpos2]
    linarith

/-! ### Exact formula and upper bound for `#signSumSet M h` -/

private lemma ncard_signSumSet_one (h : ℤ) :
    (signSumSet 1 h).ncard =
      if h ≡ (1 : ℤ) [ZMOD 2] ∧ |h| ≤ (1 : ℤ) then
        (1 : ℕ).choose (((1 : ℤ) + h).natAbs / 2)
      else 0 := by
  by_cases h1 : h = 1
  · subst h1
    have hset : signSumSet 1 1 = {fun _ ↦ 1} := by
      ext δ
      simp only [mem_signSumSet_iff, Fin.forall_fin_one, Fin.sum_univ_one, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, h0⟩
        funext i
        rw [Subsingleton.elim i 0]
        exact h0
      · rintro rfl
        simp
    have hcond : (1 : ℤ) ≡ 1 [ZMOD 2] ∧ |(1 : ℤ)| ≤ 1 := ⟨Int.ModEq.refl 1, by norm_num⟩
    rw [hset, Set.ncard_singleton, ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    norm_num
  · by_cases hm1 : h = -1
    · subst hm1
      have hset : signSumSet 1 (-1) = {fun _ ↦ -1} := by
        ext δ
        simp only [mem_signSumSet_iff, Fin.forall_fin_one, Fin.sum_univ_one, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, h0⟩
          funext i
          rw [Subsingleton.elim i 0]
          exact h0
        · rintro rfl
          simp
      have hcond : (-1 : ℤ) ≡ 1 [ZMOD 2] ∧ |(-1 : ℤ)| ≤ 1 := ⟨by decide, by norm_num⟩
      rw [hset, Set.ncard_singleton, ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      norm_num
    · have hset : signSumSet 1 h = ∅ := by
        ext δ
        simp only [mem_signSumSet_iff, Fin.forall_fin_one, Fin.sum_univ_one,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨hpm, rfl⟩
        rcases hpm with h0 | h0
        · exact hm1 h0
        · exact h1 h0
      have hcond : ¬ (h ≡ (1 : ℤ) [ZMOD 2] ∧ |h| ≤ (1 : ℤ)) := by
        rintro ⟨hmod, habs⟩
        rw [Int.ModEq] at hmod
        rw [abs_le] at habs
        omega
      rw [hset, Set.ncard_empty, ite_eq_right_of_eq_false _ _ (eq_false hcond)]

private lemma ncard_signSumSet_succ (M : ℕ) (h : ℤ) :
    (signSumSet (M + 1) h).ncard =
      (signSumSet M (h - 1)).ncard + (signSumSet M (h + 1)).ncard := by
  let f₁ : (Fin M → ℤ) → (Fin (M + 1) → ℤ) := fun δ ↦ Fin.snoc δ 1
  let f₂ : (Fin M → ℤ) → (Fin (M + 1) → ℤ) := fun δ ↦ Fin.snoc δ (-1)
  have hf₁ : Function.Injective f₁ := by
    intro δ₁ δ₂ hEq
    funext i
    have hi := congr_fun hEq i.castSucc
    simpa [f₁] using hi
  have hf₂ : Function.Injective f₂ := by
    intro δ₁ δ₂ hEq
    funext i
    have hi := congr_fun hEq i.castSucc
    simpa [f₂] using hi
  have hdisj : Disjoint (f₁ '' signSumSet M (h - 1)) (f₂ '' signSumSet M (h + 1)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨δ₁, _, rfl⟩ ⟨δ₂, _, hEq⟩
    have hlast := congr_fun hEq (Fin.last M)
    simp [f₁, f₂] at hlast
  have hunion : signSumSet (M + 1) h =
      (f₁ '' signSumSet M (h - 1)) ∪ (f₂ '' signSumSet M (h + 1)) := by
    ext δ
    constructor
    · rintro ⟨hpm, hsum⟩
      rw [Fin.sum_univ_castSucc] at hsum
      rcases hpm (Fin.last M) with hlast | hlast
      · right
        refine ⟨fun i ↦ δ i.castSucc, ⟨fun i ↦ hpm i.castSucc, by linarith⟩, ?_⟩
        funext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp [f₂, hlast]
        · simp [f₂]
      · left
        refine ⟨fun i ↦ δ i.castSucc, ⟨fun i ↦ hpm i.castSucc, by linarith⟩, ?_⟩
        funext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp [f₁, hlast]
        · simp [f₁]
    · rintro (⟨δ', ⟨hpm, hsum⟩, rfl⟩ | ⟨δ', ⟨hpm, hsum⟩, rfl⟩)
      · refine ⟨fun j ↦ ?_, ?_⟩
        · refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simp [f₁]
          · simpa [f₁] using hpm i
        · rw [Fin.sum_univ_castSucc]
          simp only [f₁, Fin.snoc_castSucc, Fin.snoc_last]
          linarith
      · refine ⟨fun j ↦ ?_, ?_⟩
        · refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simp [f₂]
          · simpa [f₂] using hpm i
        · rw [Fin.sum_univ_castSucc]
          simp only [f₂, Fin.snoc_castSucc, Fin.snoc_last]
          linarith
  rw [hunion, Set.ncard_union_eq hdisj ((finite_signSumSet M (h - 1)).image f₁)
    ((finite_signSumSet M (h + 1)).image f₂),
    Set.ncard_image_of_injective _ hf₁, Set.ncard_image_of_injective _ hf₂]

/-- Exact binomial formula for the number of sign vectors $\delta \in \{-1, 1\}^M$ with
$\sum_{i=1}^M \delta_i = h$ for every integer $M \ge 1$ and $h \in \mathbb{Z}$. -/
theorem ncard_signSumSet {M : ℕ} (hM : 1 ≤ M) (h : ℤ) :
    (signSumSet M h).ncard =
      if h ≡ (M : ℤ) [ZMOD 2] ∧ |h| ≤ (M : ℤ) then
        M.choose (((M : ℤ) + h).natAbs / 2)
      else 0 := by
  induction M, hM using Nat.le_induction generalizing h with
  | base => exact ncard_signSumSet_one h
  | succ M hM ih =>
    rw [ncard_signSumSet_succ, ih (h - 1), ih (h + 1)]
    by_cases hcond : h ≡ ((M + 1 : ℕ) : ℤ) [ZMOD 2] ∧ |h| ≤ ((M + 1 : ℕ) : ℤ)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      rcases hcond with ⟨hmod, habs⟩
      rw [Int.ModEq] at hmod
      rw [abs_le] at habs
      by_cases htop : h = ((M + 1 : ℕ) : ℤ)
      · subst htop
        have hc1 : (((M + 1 : ℕ) : ℤ) - 1) ≡ (M : ℤ) [ZMOD 2] ∧
            |(((M + 1 : ℕ) : ℤ) - 1)| ≤ (M : ℤ) := by
          rw [Int.ModEq, abs_le]
          omega
        have hc2 : ¬ ((((M + 1 : ℕ) : ℤ) + 1) ≡ (M : ℤ) [ZMOD 2] ∧
            |(((M + 1 : ℕ) : ℤ) + 1)| ≤ (M : ℤ)) := by
          rw [Int.ModEq, abs_le]
          omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc1), ite_eq_right_of_eq_false _ _ (eq_false hc2),
          add_zero,
          show ((M : ℤ) + (((M + 1 : ℕ) : ℤ) - 1)).natAbs / 2 = M by omega,
          show (((M + 1 : ℕ) : ℤ) + ((M + 1 : ℕ) : ℤ)).natAbs / 2 = M + 1 by omega,
          Nat.choose_self, Nat.choose_self]
      · by_cases hbot : h = -((M + 1 : ℕ) : ℤ)
        · subst hbot
          have hc1 : ¬ ((-((M + 1 : ℕ) : ℤ) - 1) ≡ (M : ℤ) [ZMOD 2] ∧
              |-((M + 1 : ℕ) : ℤ) - 1| ≤ (M : ℤ)) := by
            rw [Int.ModEq, abs_le]
            omega
          have hc2 : (-((M + 1 : ℕ) : ℤ) + 1) ≡ (M : ℤ) [ZMOD 2] ∧
              |-((M + 1 : ℕ) : ℤ) + 1| ≤ (M : ℤ) := by
            rw [Int.ModEq, abs_le]
            omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ite_eq_left_of_eq_true _ _ (eq_true hc2),
            zero_add,
            show ((M : ℤ) + (-((M + 1 : ℕ) : ℤ) + 1)).natAbs / 2 = 0 by omega,
            show (((M + 1 : ℕ) : ℤ) + -((M + 1 : ℕ) : ℤ)).natAbs / 2 = 0 by omega,
            Nat.choose_zero_right, Nat.choose_zero_right]
        · have hc1 : (h - 1) ≡ (M : ℤ) [ZMOD 2] ∧ |h - 1| ≤ (M : ℤ) := by
            rw [Int.ModEq, abs_le]
            omega
          have hc2 : (h + 1) ≡ (M : ℤ) [ZMOD 2] ∧ |h + 1| ≤ (M : ℤ) := by
            rw [Int.ModEq, abs_le]
            omega
          rw [ite_eq_left_of_eq_true _ _ (eq_true hc1), ite_eq_left_of_eq_true _ _ (eq_true hc2)]
          set k := ((M : ℤ) + (h - 1)).natAbs / 2
          have hk1 : ((M : ℤ) + (h + 1)).natAbs / 2 = k + 1 := by omega
          have hk2 : (((M + 1 : ℕ) : ℤ) + h).natAbs / 2 = k + 1 := by omega
          rw [hk1, hk2]
          exact (Nat.choose_succ_succ M k).symm
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
      have hc1 : ¬ ((h - 1) ≡ (M : ℤ) [ZMOD 2] ∧ |h - 1| ≤ (M : ℤ)) := by
        rintro ⟨hm1, ha1⟩
        apply hcond
        rw [Int.ModEq] at hm1 ⊢
        rw [abs_le] at ha1 ⊢
        omega
      have hc2 : ¬ ((h + 1) ≡ (M : ℤ) [ZMOD 2] ∧ |h + 1| ≤ (M : ℤ)) := by
        rintro ⟨hm2, ha2⟩
        apply hcond
        rw [Int.ModEq] at hm2 ⊢
        rw [abs_le] at ha2 ⊢
        omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hc1),
        ite_eq_right_of_eq_false _ _ (eq_false hc2)]

/-- Uniform Wallis upper bound on `#signSumSet M h`: for every integer $M \ge 1$ and every
$h \in \mathbb{Z}$, the number of sign vectors in $\{-1, 1\}^M$ summing to $h$ is at most
$2^M / \sqrt{M}$. -/
theorem ncard_signSumSet_le_two_pow_div_sqrt {M : ℕ} (hM : 1 ≤ M) (h : ℤ) :
    ((signSumSet M h).ncard : ℝ) ≤ (2 : ℝ) ^ M / Real.sqrt M := by
  rw [ncard_signSumSet hM h]
  split_ifs with hcond
  · have hmid : (M.choose (((M : ℤ) + h).natAbs / 2) : ℝ) ≤ (M.choose (M / 2) : ℝ) := by
      exact_mod_cast Nat.choose_le_middle (((M : ℤ) + h).natAbs / 2) M
    exact hmid.trans (middleChoose_le_two_pow_div_sqrt hM)
  · push_cast
    positivity

/-- Uniform $O(2^M / \sqrt{M})$ upper bound for `#signSumSet M h` over all $M \ge 1$ and
$h \in \mathbb{Z}$. -/
theorem exists_ncard_signSumSet_le :
    ∃ C > 0, ∀ ⦃M : ℕ⦄, 1 ≤ M → ∀ h : ℤ,
      ((signSumSet M h).ncard : ℝ) ≤ C * ((2 : ℝ) ^ M / Real.sqrt M) := by
  refine ⟨1, zero_lt_one, fun M hM h ↦ ?_⟩
  rw [one_mul]
  exact ncard_signSumSet_le_two_pow_div_sqrt hM h

/-! ### Uniform near-central binomial bounds and sequential asymptotics -/

private lemma middleChoose_le_pow_ratio_mul_choose_add {M d : ℕ} (hd : 4 * d < M) :
    (M.choose (M / 2) : ℝ) ≤
      (((M : ℝ) / 2 + d) / ((M : ℝ) / 2 - d)) ^ d * (M.choose (M / 2 + d) : ℝ) := by
  have hden_pos : 0 < (M : ℝ) / 2 - d := by
    have hM : (4 : ℝ) * d < M := by exact_mod_cast hd
    linarith
  suffices hstep_all : ∀ j ≤ d, (M.choose (M / 2) : ℝ) ≤
      (((M : ℝ) / 2 + d) / ((M : ℝ) / 2 - d)) ^ j * (M.choose (M / 2 + j) : ℝ) from
    hstep_all d le_rfl
  intro j hj
  induction j with
  | zero => simp
  | succ i ih =>
    have hi_lt : i < d := Nat.lt_of_succ_le hj
    have ih' := ih (Nat.le_of_lt hi_lt)
    let k := M / 2 + i
    have habs_nat := Nat.choose_succ_right_eq M k
    have habs : ((M.choose (k + 1) : ℝ)) * ((k : ℝ) + 1) =
        ((M.choose k : ℝ)) * (((M - k : ℕ) : ℝ)) := by
      exact_mod_cast habs_nat
    have hk_le : k ≤ M := by omega
    have hMk : ((M - k : ℕ) : ℝ) = (M : ℝ) - k := Nat.cast_sub hk_le
    rw [hMk] at habs
    have hhalf_ge : (M : ℝ) / 2 - i ≤ (M : ℝ) - k := by
      have hdiv : 2 * (M / 2) ≤ M := Nat.mul_div_le M 2
      have hdiv_r : 2 * ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hdiv
      have hk_r : (k : ℝ) = (M / 2 : ℕ) + i := by push_cast [k]; ring
      linarith
    have hnum_ge : (M : ℝ) / 2 - d ≤ (M : ℝ) - k := by
      have hi_r : (i : ℝ) ≤ d := by exact_mod_cast hi_lt.le
      linarith
    have hk1_le : (k : ℝ) + 1 ≤ (M : ℝ) / 2 + d := by
      have hdiv : M / 2 + i + 1 ≤ M / 2 + d := by omega
      have hdiv2 : 2 * (M / 2) ≤ M := Nat.mul_div_le M 2
      have h1 : ((M / 2 : ℕ) : ℝ) + i + 1 ≤ (M / 2 : ℕ) + d := by exact_mod_cast hdiv
      have h2 : 2 * ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hdiv2
      have hk_r : (k : ℝ) = (M / 2 : ℕ) + i := by push_cast [k]; ring
      linarith
    have hMk_pos : 0 < (M : ℝ) - k := hden_pos.trans_le hnum_ge
    have hchoose_step : (M.choose k : ℝ) ≤
        (((M : ℝ) / 2 + d) / ((M : ℝ) / 2 - d)) * (M.choose (k + 1) : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
      have hck_nonneg : (0 : ℝ) ≤ M.choose (k + 1) := Nat.cast_nonneg _
      have hcross : ((k : ℝ) + 1) * ((M : ℝ) / 2 - d) ≤
          ((M : ℝ) / 2 + d) * ((M : ℝ) - k) := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hcross hck_nonneg
      nlinarith [habs]
    have hr_nonneg : 0 ≤ (((M : ℝ) / 2 + d) / ((M : ℝ) / 2 - d)) ^ i := by
      apply pow_nonneg
      exact div_nonneg (by positivity) hden_pos.le
    calc (M.choose (M / 2) : ℝ)
        ≤ (((M : ℝ) / 2 + d) / ((M : ℝ) / 2 - d)) ^ i * (M.choose k : ℝ) := ih'
      _ ≤ (((M : ℝ) / 2 + d) / ((M : ℝ) / 2 - d)) ^ i *
            ((((M : ℝ) / 2 + d) / ((M : ℝ) / 2 - d)) * (M.choose (k + 1) : ℝ)) :=
          mul_le_mul_of_nonneg_left hchoose_step hr_nonneg
      _ = (((M : ℝ) / 2 + d) / ((M : ℝ) / 2 - d)) ^ (i + 1) *
            (M.choose (M / 2 + (i + 1)) : ℝ) := by
          rw [show M / 2 + (i + 1) = k + 1 by omega, pow_succ]
          ring

private lemma nearCentralChoose_lower_nonneg {H : ℝ} {M : ℕ}
    (hM16 : 16 ≤ M) (hMH : (2 * H + 4) * Real.sqrt M ≤ M) {h : ℤ}
    (hh0 : 0 ≤ h) (hpar : h ≡ (M : ℤ) [ZMOD 2]) (hbd : |(h : ℝ)| ≤ H * Real.sqrt M) :
    (Real.exp (-2 * (H + 1) ^ 2) / 3) * ((2 : ℝ) ^ M / Real.sqrt M) ≤
      (M.choose (((M : ℤ) + h).natAbs / 2) : ℝ) := by
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt M := by
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    exact_mod_cast (by omega : 1 ≤ M)
  have hsqrt_ge4 : (4 : ℝ) ≤ Real.sqrt M := by
    have h4 : (4 : ℝ) = Real.sqrt 16 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    rw [h4]
    apply Real.sqrt_le_sqrt
    exact_mod_cast hM16
  have hh_r : (h : ℝ) ≤ H * Real.sqrt M := (le_abs_self (h : ℝ)).trans hbd
  have h2h_r : 2 * (h : ℝ) + 16 ≤ (M : ℝ) := by nlinarith
  have h2h_z : 2 * h + 16 ≤ (M : ℤ) := by exact_mod_cast h2h_r
  rw [Int.ModEq] at hpar
  let u := ((M : ℤ) + h).natAbs / 2
  have hu_ge : M / 2 ≤ u := by omega
  let d := u - M / 2
  have hu_eq : u = M / 2 + d := by omega
  have hd_lt : 4 * d < M := by omega
  have h2d_le : 2 * d ≤ h.natAbs + 1 := by omega
  have hstep := middleChoose_le_pow_ratio_mul_choose_add hd_lt
  have hden_pos : 0 < (M : ℝ) / 2 - d := by
    have : (4 : ℝ) * d < M := by exact_mod_cast hd_lt
    linarith
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hratio_le : ((M : ℝ) / 2 + d) / ((M : ℝ) / 2 - d) ≤ 1 + 8 * (d : ℝ) / M := by
    rw [div_le_iff₀ hden_pos]
    have hd_r : 4 * (d : ℝ) ≤ M := by exact_mod_cast hd_lt.le
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hmul : (M : ℝ) * ((M : ℝ) / 2 + d) ≤
        ((M : ℝ) + 8 * d) * ((M : ℝ) / 2 - d) := by nlinarith
    have hrew : (1 + 8 * (d : ℝ) / M) * ((M : ℝ) / 2 - d) =
        (((M : ℝ) + 8 * d) * ((M : ℝ) / 2 - d)) / M := by
      field_simp [hM_pos.ne']
    rw [hrew, le_div_iff₀ hM_pos]
    linarith
  have hexp1 : ((M : ℝ) / 2 + d) / ((M : ℝ) / 2 - d) ≤ Real.exp (8 * (d : ℝ) / M) := by
    have h1 := Real.add_one_le_exp (8 * (d : ℝ) / M)
    linarith
  have hpow_exp : (((M : ℝ) / 2 + d) / ((M : ℝ) / 2 - d)) ^ d ≤
      Real.exp (8 * (d : ℝ) ^ 2 / M) := by
    calc (((M : ℝ) / 2 + d) / ((M : ℝ) / 2 - d)) ^ d
        ≤ (Real.exp (8 * (d : ℝ) / M)) ^ d :=
          pow_le_pow_left₀ (div_nonneg (by positivity) hden_pos.le) hexp1 d
      _ = Real.exp ((d : ℝ) * (8 * (d : ℝ) / M)) := (Real.exp_nat_mul _ d).symm
      _ = Real.exp (8 * (d : ℝ) ^ 2 / M) := by congr 1; ring
  have hd_sqrt : 2 * (d : ℝ) ≤ (H + 1) * Real.sqrt M := by
    have h2d_r : 2 * (d : ℝ) ≤ (h.natAbs : ℝ) + 1 := by exact_mod_cast h2d_le
    have hnatabs : (h.natAbs : ℝ) = (h : ℝ) := by
      have hz : (h.natAbs : ℤ) = h := Int.natAbs_of_nonneg hh0
      simpa using congrArg (Int.cast (R := ℝ)) hz
    nlinarith
  have hd_sq : 8 * (d : ℝ) ^ 2 / M ≤ 2 * (H + 1) ^ 2 := by
    rw [div_le_iff₀ hM_pos]
    have hsq : (2 * (d : ℝ)) ^ 2 ≤ ((H + 1) * Real.sqrt M) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hd_sqrt 2
    have hrhs : ((H + 1) * Real.sqrt M) ^ 2 = (H + 1) ^ 2 * M := by
      rw [mul_pow, Real.sq_sqrt hM_pos.le]
    nlinarith
  have hexp2 : (((M : ℝ) / 2 + d) / ((M : ℝ) / 2 - d)) ^ d ≤
      Real.exp (2 * (H + 1) ^ 2) :=
    hpow_exp.trans (Real.exp_le_exp.2 hd_sq)
  have hmid := one_third_mul_two_pow_div_sqrt_le_middleChoose (by omega : 1 ≤ M)
  have hcu_nonneg : (0 : ℝ) ≤ (M.choose u : ℝ) := Nat.cast_nonneg _
  have hbound : (M.choose (M / 2) : ℝ) ≤ Real.exp (2 * (H + 1) ^ 2) * (M.choose u : ℝ) := by
    rw [hu_eq]
    exact hstep.trans (mul_le_mul_of_nonneg_right hexp2 (Nat.cast_nonneg _))
  have hexp_inv : Real.exp (-2 * (H + 1) ^ 2) * Real.exp (2 * (H + 1) ^ 2) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hmul := mul_le_mul_of_nonneg_left (hmid.trans hbound)
    (Real.exp_pos (-2 * (H + 1) ^ 2)).le
  calc (Real.exp (-2 * (H + 1) ^ 2) / 3) * ((2 : ℝ) ^ M / Real.sqrt M)
      = Real.exp (-2 * (H + 1) ^ 2) * ((1 / 3 : ℝ) * ((2 : ℝ) ^ M / Real.sqrt M)) := by ring
    _ ≤ Real.exp (-2 * (H + 1) ^ 2) * (Real.exp (2 * (H + 1) ^ 2) * (M.choose u : ℝ)) := hmul
    _ = (Real.exp (-2 * (H + 1) ^ 2) * Real.exp (2 * (H + 1) ^ 2)) * (M.choose u : ℝ) := by ring
    _ = (M.choose u : ℝ) := by rw [hexp_inv, one_mul]

/-- Uniform two-sided bounds for near-central binomial coefficients: for every $H > 0$, there exist
constants $c_1, c_2 > 0$ and a threshold $M_0 \ge 1$ such that whenever $M \ge M_0$,
$h \equiv M \pmod{2}$, and $|h| \le H \sqrt{M}$,
$$c_1 \frac{2^M}{\sqrt{M}} \le \binom{M}{(M + h) / 2} \le c_2 \frac{2^M}{\sqrt{M}}.$$ -/
theorem nearCentralChoose_asymp {H : ℝ} (hH : 0 < H) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ M₀ : ℕ, 1 ≤ M₀ ∧
      ∀ ⦃M : ℕ⦄, M₀ ≤ M → ∀ ⦃h : ℤ⦄,
        h ≡ (M : ℤ) [ZMOD 2] → |(h : ℝ)| ≤ H * Real.sqrt M →
          c₁ * ((2 : ℝ) ^ M / Real.sqrt M) ≤
            (M.choose (((M : ℤ) + h).natAbs / 2) : ℝ) ∧
          (M.choose (((M : ℤ) + h).natAbs / 2) : ℝ) ≤
            c₂ * ((2 : ℝ) ^ M / Real.sqrt M) := by
  let M₀ : ℕ := max 16 ⌈(2 * H + 4) ^ 2⌉₊
  refine ⟨Real.exp (-2 * (H + 1) ^ 2) / 3, by positivity, 1, zero_lt_one, M₀, by omega, ?_⟩
  intro M hM h hpar hbd
  have hM16 : 16 ≤ M := le_trans (le_max_left _ _) hM
  have hM_ceil : ⌈(2 * H + 4) ^ 2⌉₊ ≤ M := le_trans (le_max_right _ _) hM
  have hsq_le : (2 * H + 4) ^ 2 ≤ (M : ℝ) :=
    (Nat.le_ceil ((2 * H + 4) ^ 2)).trans (by exact_mod_cast hM_ceil)
  have h2H4_le_sqrt : 2 * H + 4 ≤ Real.sqrt M := by
    have hpos : 0 ≤ 2 * H + 4 := by positivity
    rw [← Real.sqrt_sq hpos]
    exact Real.sqrt_le_sqrt hsq_le
  have hMH : (2 * H + 4) * Real.sqrt M ≤ M := by
    have hsqrt_nonneg : 0 ≤ Real.sqrt M := Real.sqrt_nonneg M
    calc (2 * H + 4) * Real.sqrt M
        ≤ Real.sqrt M * Real.sqrt M := mul_le_mul_of_nonneg_right h2H4_le_sqrt hsqrt_nonneg
      _ = M := Real.mul_self_sqrt (Nat.cast_nonneg M)
  refine ⟨?_, ?_⟩
  · by_cases hh0 : 0 ≤ h
    · exact nearCentralChoose_lower_nonneg hM16 hMH hh0 hpar hbd
    · push Not at hh0
      have hh'_nonneg : 0 ≤ -h := by omega
      have hpar' : (-h) ≡ (M : ℤ) [ZMOD 2] := by
        rw [Int.ModEq] at hpar ⊢
        omega
      have hbd' : |((-h : ℤ) : ℝ)| ≤ H * Real.sqrt M := by
        simpa using hbd
      have hlow' := nearCentralChoose_lower_nonneg hM16 hMH hh'_nonneg hpar' hbd'
      have hsqrt_ge4 : (4 : ℝ) ≤ Real.sqrt M := by
        have h4 : (4 : ℝ) = Real.sqrt 16 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
        rw [h4]
        apply Real.sqrt_le_sqrt
        exact_mod_cast hM16
      have hneg_le : -(h : ℝ) ≤ |(h : ℝ)| := neg_le_abs (h : ℝ)
      have habs_r : 2 * -(h : ℝ) + 16 ≤ (M : ℝ) := by nlinarith
      have habs_z : 2 * (-h) + 16 ≤ (M : ℤ) := by exact_mod_cast habs_r
      rw [Int.ModEq] at hpar
      have hu_le : ((M : ℤ) + -h).natAbs / 2 ≤ M := by omega
      have hsum_u : M - ((M : ℤ) + -h).natAbs / 2 = ((M : ℤ) + h).natAbs / 2 := by omega
      have hsymm : M.choose (((M : ℤ) + h).natAbs / 2) =
          M.choose (((M : ℤ) + -h).natAbs / 2) := by
        rw [← hsum_u]
        exact Nat.choose_symm hu_le
      have hsymm_r : (M.choose (((M : ℤ) + h).natAbs / 2) : ℝ) =
          (M.choose (((M : ℤ) + -h).natAbs / 2) : ℝ) := by
        exact_mod_cast hsymm
      rwa [hsymm_r]
  · rw [one_mul]
    have hmid : (M.choose (((M : ℤ) + h).natAbs / 2) : ℝ) ≤ (M.choose (M / 2) : ℝ) := by
      exact_mod_cast Nat.choose_le_middle (((M : ℤ) + h).natAbs / 2) M
    exact hmid.trans (middleChoose_le_two_pow_div_sqrt (by omega : 1 ≤ M))

/-- Sequential $\Theta(2^M / \sqrt{M})$ asymptotics for near-central binomial coefficients along any
shift sequence $h : \mathbb{N} \to \mathbb{Z}$ eventually satisfying $h(M) \equiv M \pmod{2}$ and
$|h(M)| \le H \sqrt{M}$. -/
theorem isTheta_nearCentralChoose {H : ℝ} (hH : 0 < H) {h : ℕ → ℤ}
    (hpar : ∀ᶠ M in Filter.atTop, h M ≡ (M : ℤ) [ZMOD 2])
    (hbd : ∀ᶠ M in Filter.atTop, |(h M : ℝ)| ≤ H * Real.sqrt M) :
    (fun M : ℕ ↦ (M.choose (((M : ℤ) + h M).natAbs / 2) : ℝ)) =Θ[Filter.atTop]
      (fun M : ℕ ↦ (2 : ℝ) ^ M / Real.sqrt M) := by
  obtain ⟨c₁, hc₁, c₂, _, M₀, _, hasymp⟩ := nearCentralChoose_asymp hH
  refine ⟨Asymptotics.IsBigO.of_bound c₂ ?_, Asymptotics.IsBigO.of_bound c₁⁻¹ ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop M₀, hpar, hbd] with M hM hparM hbdM
    have hup := (hasymp hM hparM hbdM).2
    have hpos1 : (0 : ℝ) ≤ (M.choose (((M : ℤ) + h M).natAbs / 2) : ℝ) := Nat.cast_nonneg _
    have hpos2 : (0 : ℝ) ≤ (2 : ℝ) ^ M / Real.sqrt M := by positivity
    rw [Real.norm_of_nonneg hpos1, Real.norm_of_nonneg hpos2]
    exact hup
  · filter_upwards [Filter.eventually_ge_atTop M₀, hpar, hbd] with M hM hparM hbdM
    have hlow := (hasymp hM hparM hbdM).1
    have hpos1 : (0 : ℝ) ≤ (M.choose (((M : ℤ) + h M).natAbs / 2) : ℝ) := Nat.cast_nonneg _
    have hpos2 : (0 : ℝ) ≤ (2 : ℝ) ^ M / Real.sqrt M := by positivity
    rw [Real.norm_of_nonneg hpos1, Real.norm_of_nonneg hpos2]
    exact (le_inv_mul_iff₀ hc₁).2 (by linarith)

/-! ### Concrete benchmark evaluations -/

/-- Benchmark check: among the $2^4 = 16$ sign vectors in $\{-1, 1\}^4$, exactly $\binom{4}{2} = 6$
have coordinate sum $0$. -/
theorem ncard_signSumSet_four_zero : (signSumSet 4 0).ncard = 6 := by
  rw [ncard_signSumSet (by omega : 1 ≤ 4) 0]
  decide

/-- Benchmark check: no sign vector in $\{-1, 1\}^4$ has odd coordinate sum $1$. -/
theorem ncard_signSumSet_four_one : (signSumSet 4 1).ncard = 0 := by
  rw [ncard_signSumSet (by omega : 1 ≤ 4) 1]
  decide

end NumberTheory
