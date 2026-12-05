module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zach Hunter, Aleksa Milojević, Benny
   Sudakov, Istvan Tomon, "Communication Complexity of Disjointness under Product
   Distributions", arXiv:2603.19490 (v1), https://arxiv.org/abs/2603.19490v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Disjoint Combinatorial Rectangles under Product Distributions

This module formalizes Section 2 of Zach Hunter, Aleksa Milojević, Benny Sudakov, and Istvan
Tomon, *Communication Complexity of Disjointness under Product Distributions*
(`arXiv:2603.19490v1`), establishing the main combinatorial rectangle extraction lemma for
disjointness under independent product distributions:

1. **Product distributions and random subset unions**: `pmfPi` constructs the independent
   $\ell$-fold product probability mass function on `Fin ℓ → α`, and `randUnion` forms the union
   $\bigcup_{i=1}^\ell A_i \subseteq [n]$ of an $\ell$-tuple of subsets of `Fin n`.
2. **Large disjoint combinatorial rectangles**: for any distributions $\mu_A, \mu_B$ on
   $2^{[n]}$ and $\varepsilon \in (2^{-n}, 1/2)$ such that
   $\mathbb{P}_{A \sim \mu_A, B \sim \mu_B}[A \cap B = \varnothing] \ge \varepsilon$, there exist
   families $\mathcal{A}, \mathcal{B} \subseteq 2^{[n]}$ that are completely cross-disjoint
   ($A \cap B = \varnothing$ for all $A \in \mathcal{A}, B \in \mathcal{B}$) and satisfy
   $\mu_A(\mathcal{A}), \mu_B(\mathcal{B}) \ge 2^{-C\sqrt{n \log_2(1/\varepsilon)}}$, proved both
   with the explicit constant $C = 6$ (`exists_disjoint_rectangle_measure_ge`) and in the
   existential form (`exists_disjoint_rectangle_large_measure`).
3. **Sharp tail bound and counterexample for the intermediate step**:
   `prob_measB_ge_gt_two_pow_neg_succ` proves the lower bound
   $\mathbb{P}[\mu_B(\mathcal{B}) \ge \varepsilon^\ell / 2] > 2^{-(n+1)}$, while
   `exists_counterexample_prob_measB_gt_two_pow_neg_n` exhibits an explicit instance
   ($n = 2$, $\varepsilon = 7/20$, $\ell = 1$) where this probability equals $6/25 \le 2^{-2}$.

## Main declarations

- `Papers.arxiv_2603_19490.pmfPi`, `Papers.arxiv_2603_19490.pmfPi_def`,
  `Papers.arxiv_2603_19490.pmfPi_apply`, `Papers.arxiv_2603_19490.pmfPi_toReal_apply`.
- `Papers.arxiv_2603_19490.randUnion`, `Papers.arxiv_2603_19490.randUnion_def`,
  `Papers.arxiv_2603_19490.mem_randUnion`, `Papers.arxiv_2603_19490.randUnion_subset_iff`.
- `Papers.arxiv_2603_19490.exists_disjoint_rectangle_measure_ge`.
- `Papers.arxiv_2603_19490.exists_disjoint_rectangle_large_measure`.
- `Papers.arxiv_2603_19490.prob_measB_ge_gt_two_pow_neg_succ`.
- `Papers.arxiv_2603_19490.exists_counterexample_prob_measB_gt_two_pow_neg_n`.

## Source correspondence

- `main.tex` (`arXiv:2603.19490v1`), Section 2
  (`\label{sec:disjoint}`, lines 187–213):
  - Random union $U = \bigcup_{i=1}^\ell A_i$ of $\ell$ i.i.d. draws from $\mu_A$ (line 193):
    `pmfPi` and `randUnion`.
  - Main combinatorial rectangle lemma (`\label{lemma:main}`, lines 189–213):
    `exists_disjoint_rectangle_measure_ge` and `exists_disjoint_rectangle_large_measure`.

## Formalization Notes

- In `main.tex` (`arXiv:2603.19490v1`), Section 2, line 197 (inside
  the proof of Lemma 3), the intermediate statement previews
  $\mathbb{P}[\mu_B(\mathcal{B}) \ge \varepsilon^\ell / 2] > 2^{-n}$, whereas line 205 proves the
  weaker bound $\mathbb{P}[\mu_B(\mathcal{B}) \ge \varepsilon^\ell / 2] > \varepsilon^\ell / 2 \ge
  2^{-n-1}$ (which still suffices for line 207 since $(1 - 2^{-2n}) + 2^{-n-1} > 1$ for
  $n \ge 2$). `prob_measB_ge_gt_two_pow_neg_succ` establishes the repaired bound $> 2^{-(n+1)}$,
  and `exists_counterexample_prob_measB_gt_two_pow_neg_n` constructs an explicit instance on
  $n = 2$, $\varepsilon = 7/20$ ($\ell = 1$) where the probability is $6/25 \le 2^{-2}$.
-/

public section

noncomputable section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2603_19490

/-! ### Independent product distributions and random subset unions -/

/-- The independent `ℓ`-fold product distribution on `Fin ℓ → α` induced by `μ : PMF α`. -/
@[expose] def pmfPi {α : Type*} [Fintype α] (ℓ : ℕ) (μ : PMF α) : PMF (Fin ℓ → α) :=
  PMF.ofFintype (fun f : Fin ℓ → α ↦ ∏ i : Fin ℓ, μ (f i)) (by
    classical
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ ↦ (tsum_fintype (fun a ↦ μ a)).symm.trans μ.tsum_coe)

/-- Unfolding lemma for `pmfPi`. -/
theorem pmfPi_def {α : Type*} [Fintype α] (ℓ : ℕ) (μ : PMF α) :
    pmfPi ℓ μ = PMF.ofFintype (fun f : Fin ℓ → α ↦ ∏ i : Fin ℓ, μ (f i)) (by
      classical
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun i _ ↦ (tsum_fintype (fun a ↦ μ a)).symm.trans μ.tsum_coe) :=
  rfl

/-- Pointwise evaluation of the independent `ℓ`-fold product distribution `pmfPi`. -/
@[simp]
theorem pmfPi_apply {α : Type*} [Fintype α] (ℓ : ℕ) (μ : PMF α) (f : Fin ℓ → α) :
    pmfPi ℓ μ f = ∏ i : Fin ℓ, μ (f i) :=
  rfl

/-- Real-valued pointwise mass of the independent `ℓ`-fold product distribution `pmfPi`. -/
theorem pmfPi_toReal_apply {α : Type*} [Fintype α] (ℓ : ℕ) (μ : PMF α) (f : Fin ℓ → α) :
    (pmfPi ℓ μ f).toReal = ∏ i : Fin ℓ, (μ (f i)).toReal := by
  rw [pmfPi_apply, ENNReal.toReal_prod]

/-- The union of an `ℓ`-tuple of subsets of `Fin n`. -/
@[expose] def randUnion {n ℓ : ℕ} (f : Fin ℓ → Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.biUnion f

/-- Unfolding lemma for `randUnion`. -/
theorem randUnion_def {n ℓ : ℕ} (f : Fin ℓ → Finset (Fin n)) :
    randUnion f = Finset.univ.biUnion f :=
  rfl

/-- Membership characterization for `randUnion`. -/
@[simp]
theorem mem_randUnion {n ℓ : ℕ} {f : Fin ℓ → Finset (Fin n)} {x : Fin n} :
    x ∈ randUnion f ↔ ∃ i : Fin ℓ, x ∈ f i := by
  simp [randUnion]

/-- Subset characterization for `randUnion`. -/
@[simp]
theorem randUnion_subset_iff {n ℓ : ℕ} {f : Fin ℓ → Finset (Fin n)} {U : Finset (Fin n)} :
    randUnion f ⊆ U ↔ ∀ i : Fin ℓ, f i ⊆ U := by
  simp [randUnion]

/-! ### Combinatorial and probabilistic helper lemmas -/

private lemma disjoint_of_mem_powerset_randUnion {n ℓ : ℕ}
    {f : Fin ℓ → Finset (Fin n)} {A B : Finset (Fin n)}
    (hA : A ∈ (randUnion f).powerset) (hB : B ∈ (randUnion f)ᶜ.powerset) :
    Disjoint A B := by
  rw [Finset.mem_powerset] at hA hB
  exact Finset.disjoint_left.mpr fun x hxA hxB ↦
    Finset.mem_compl.mp (hB hxB) (hA hxA)

private lemma mem_compl_powerset_randUnion_iff {n ℓ : ℕ}
    (f : Fin ℓ → Finset (Fin n)) (B : Finset (Fin n)) :
    B ∈ (randUnion f)ᶜ.powerset ↔ ∀ i : Fin ℓ, f i ∈ Bᶜ.powerset := by
  simp only [Finset.mem_powerset]
  exact ⟨fun h i x hxf ↦ Finset.mem_compl.mpr fun hxB ↦
      Finset.mem_compl.mp (h hxB) (mem_randUnion.mpr ⟨i, hxf⟩),
    fun h x hxB ↦ Finset.mem_compl.mpr fun hru ↦
      let ⟨i, hxf⟩ := mem_randUnion.mp hru
      Finset.mem_compl.mp (h i hxf) hxB⟩

private lemma mem_compl_powerset_iff_disjoint {n : ℕ} (A B : Finset (Fin n)) :
    A ∈ Bᶜ.powerset ↔ Disjoint A B := by
  rw [Finset.mem_powerset]
  exact ⟨fun h ↦ Finset.disjoint_left.mpr fun x hxA hxB ↦ Finset.mem_compl.mp (h hxA) hxB,
    fun h x hxA ↦ Finset.mem_compl.mpr (Finset.disjoint_left.mp h hxA)⟩

private lemma sum_pmfPi_toReal_forall_mem {α : Type*} [Fintype α] [DecidableEq α]
    (ℓ : ℕ) (μ : PMF α) (S : Finset α) :
    (∑ f : Fin ℓ → α, if ∀ i : Fin ℓ, f i ∈ S then (pmfPi ℓ μ f).toReal else 0) =
      (∑ a ∈ S, (μ a).toReal) ^ ℓ := by
  have hprod : ∀ f : Fin ℓ → α,
      (if ∀ i : Fin ℓ, f i ∈ S then (pmfPi ℓ μ f).toReal else 0) =
        ∏ i : Fin ℓ, if f i ∈ S then (μ (f i)).toReal else 0 := by
    intro f
    split_ifs with hf
    · rw [pmfPi_toReal_apply]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · rfl
      · exact absurd (hf i) hi
    · push Not at hf
      obtain ⟨i, hi⟩ := hf
      refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
      split_ifs
      rfl
  simp_rw [hprod]
  rw [← Fintype.sum_pow (fun a : α ↦ if a ∈ S then (μ a).toReal else 0)]
  congr 1
  rw [← Finset.sum_filter]
  congr 1
  ext a
  simp

/-! ### Parameter and exponent estimates -/

private lemma two_le_of_zpow_lt_lt_half {n : ℕ} {ε : ℝ}
    (hε₀ : (2 : ℝ) ^ (-(n : ℤ)) < ε) (hε₁ : ε < 1 / 2) : 2 ≤ n := by
  by_contra hn
  have hle : (2 : ℝ) ^ (-(1 : ℤ)) ≤ (2 : ℝ) ^ (-(n : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hlt : (2 : ℝ) ^ (-(1 : ℤ)) < 1 / 2 := hle.trans_lt (hε₀.trans hε₁)
  rw [zpow_neg, zpow_one] at hlt
  norm_num at hlt

private lemma logb_bounds {n : ℕ} {ε : ℝ}
    (hε₀ : (2 : ℝ) ^ (-(n : ℤ)) < ε) (hε₁ : ε < 1 / 2) :
    0 < ε ∧ 1 < Real.logb 2 (1 / ε) ∧ Real.logb 2 (1 / ε) < (n : ℝ) ∧
      (2 : ℝ) ^ (-Real.logb 2 (1 / ε)) = ε := by
  have hε : 0 < ε := lt_trans (zpow_pos (by norm_num) _) hε₀
  have h2 : (2 : ℝ) < 1 / ε := by
    have h := one_div_lt_one_div_of_lt hε hε₁
    linarith [show (1 : ℝ) / (1 / 2) = 2 by norm_num]
  have hL1 : 1 < Real.logb 2 (1 / ε) :=
    (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm.trans_lt
      (Real.logb_lt_logb (by norm_num) (by norm_num) h2)
  have hLn : Real.logb 2 (1 / ε) < (n : ℝ) := by
    have hpow : 1 / ε < (2 : ℝ) ^ n := by
      have h := one_div_lt_one_div_of_lt (zpow_pos (by norm_num) (-(n : ℤ))) hε₀
      rwa [zpow_neg, zpow_natCast, one_div ((2 : ℝ) ^ n)⁻¹, inv_inv] at h
    have hlog := Real.logb_lt_logb (b := 2) (by norm_num) (one_div_pos.mpr hε) hpow
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  have h2L : (2 : ℝ) ^ (-Real.logb 2 (1 / ε)) = ε := by
    rw [Real.rpow_neg (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (one_div_pos.mpr hε), one_div, inv_inv]
  exact ⟨hε, hL1, hLn, h2L⟩

private lemma floor_sqrt_bounds {n : ℕ} {ε : ℝ}
    (hε₀ : (2 : ℝ) ^ (-(n : ℤ)) < ε) (hε₁ : ε < 1 / 2) :
    let L := Real.logb 2 (1 / ε)
    let ℓ := Nat.floor (Real.sqrt ((n : ℝ) / L))
    1 ≤ ℓ ∧ (ℓ : ℝ) ≤ Real.sqrt ((n : ℝ) / L) ∧ Real.sqrt ((n : ℝ) / L) < 2 * (ℓ : ℝ) ∧
      (ℓ : ℝ) * L ≤ Real.sqrt ((n : ℝ) * L) ∧ Real.sqrt ((n : ℝ) * L) < (n : ℝ) := by
  dsimp only
  obtain ⟨_, hL1, hLn, _⟩ := logb_bounds hε₀ hε₁
  have hn2 : 2 ≤ n := two_le_of_zpow_lt_lt_half hε₀ hε₁
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL0 : 0 < Real.logb 2 (1 / ε) := lt_trans zero_lt_one hL1
  set L := Real.logb 2 (1 / ε)
  set x := Real.sqrt ((n : ℝ) / L)
  set ℓ := Nat.floor x
  have hx1 : 1 < x :=
    Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one ((one_lt_div hL0).mpr hLn))
  have hℓ1 : 1 ≤ ℓ := by
    have hlt := Nat.lt_floor_add_one x
    have h0 : (0 : ℝ) < (ℓ : ℝ) := by dsimp only [ℓ]; linarith
    exact Nat.succ_le_iff.mpr (Nat.cast_pos.mp h0)
  have hℓ_le : (ℓ : ℝ) ≤ x := Nat.floor_le (Real.sqrt_nonneg _)
  have hx_lt : x < 2 * (ℓ : ℝ) := by
    have hlt := Nat.lt_floor_add_one x
    have h1ℓ : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ1
    linarith
  have hℓL_le : (ℓ : ℝ) * L ≤ Real.sqrt ((n : ℝ) * L) := by
    calc (ℓ : ℝ) * L ≤ x * L := mul_le_mul_of_nonneg_right hℓ_le hL0.le
      _ = Real.sqrt ((n : ℝ) / L) * Real.sqrt (L ^ 2) := by rw [Real.sqrt_sq hL0.le]
      _ = Real.sqrt ((n : ℝ) / L * L ^ 2) :=
          (Real.sqrt_mul (div_nonneg hn0.le hL0.le) _).symm
      _ = Real.sqrt ((n : ℝ) * L) := by congr 1; field_simp
  have hS_lt : Real.sqrt ((n : ℝ) * L) < (n : ℝ) := by
    calc Real.sqrt ((n : ℝ) * L) < Real.sqrt ((n : ℝ) ^ 2) :=
          Real.sqrt_lt_sqrt (mul_nonneg hn0.le hL0.le) (by nlinarith)
      _ = (n : ℝ) := Real.sqrt_sq hn0.le
  exact ⟨hℓ1, hℓ_le, hx_lt, hℓL_le, hS_lt⟩

private lemma exp_bounds {n : ℕ} {ε : ℝ}
    (hε₀ : (2 : ℝ) ^ (-(n : ℤ)) < ε) (hε₁ : ε < 1 / 2) :
    let L := Real.logb 2 (1 / ε)
    let ℓ := Nat.floor (Real.sqrt ((n : ℝ) / L))
    let S := Real.sqrt ((n : ℝ) * L)
    (2 : ℝ) ^ (-(n + 1 : ℤ)) < ε ^ ℓ / 2 ∧
      (2 : ℝ) ^ (-6 * S) ≤ (2 : ℝ) ^ (-3 * (n : ℝ) / (ℓ : ℝ)) ∧
      (2 : ℝ) ^ (-6 * S) ≤ ε ^ ℓ / 2 := by
  dsimp only
  obtain ⟨_, hL1, _, h2L⟩ := logb_bounds hε₀ hε₁
  obtain ⟨hℓ1, _, hx_lt, hℓL_le, hS_lt⟩ := floor_sqrt_bounds hε₀ hε₁
  set L := Real.logb 2 (1 / ε)
  set ℓ := Nat.floor (Real.sqrt ((n : ℝ) / L))
  set S := Real.sqrt ((n : ℝ) * L)
  have hn2 : 2 ≤ n := two_le_of_zpow_lt_lt_half hε₀ hε₁
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL0 : 0 < L := lt_trans zero_lt_one hL1
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hℓ1)
  have hε_pow : ε ^ ℓ / 2 = (2 : ℝ) ^ (-((ℓ : ℝ) * L + 1)) := by
    calc ε ^ ℓ / 2
        = ((2 : ℝ) ^ (-L)) ^ ℓ * (2 : ℝ) ^ (-1 : ℝ) := by
          rw [← h2L, div_eq_mul_inv, Real.rpow_neg_one]
      _ = (2 : ℝ) ^ ((-L) * (ℓ : ℝ)) * (2 : ℝ) ^ (-1 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ = (2 : ℝ) ^ ((-L) * (ℓ : ℝ) + (-1 : ℝ)) :=
          (Real.rpow_add (by norm_num) _ _).symm
      _ = (2 : ℝ) ^ (-((ℓ : ℝ) * L + 1)) := by ring_nf
  have h_gt_succ : (2 : ℝ) ^ (-(n + 1 : ℤ)) < ε ^ ℓ / 2 := by
    rw [hε_pow, ← Real.rpow_intCast]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    push_cast
    linarith
  have hS1 : 1 ≤ S :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
  have hxS : Real.sqrt ((n : ℝ) / L) * S = (n : ℝ) := by
    calc Real.sqrt ((n : ℝ) / L) * Real.sqrt ((n : ℝ) * L)
        = Real.sqrt ((n : ℝ) / L * ((n : ℝ) * L)) :=
          (Real.sqrt_mul (div_nonneg hn0.le hL0.le) _).symm
      _ = Real.sqrt ((n : ℝ) ^ 2) := by congr 1; field_simp
      _ = (n : ℝ) := Real.sqrt_sq hn0.le
  have h_le_A : (2 : ℝ) ^ (-6 * S) ≤ (2 : ℝ) ^ (-3 * (n : ℝ) / (ℓ : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hS0 : 0 < S := lt_of_lt_of_le zero_lt_one hS1
    have hn_lt : (n : ℝ) < (2 * (ℓ : ℝ)) * S := by
      rw [← hxS]
      exact mul_lt_mul_of_pos_right hx_lt hS0
    have hdiv_lt : (n : ℝ) / (ℓ : ℝ) < 2 * S := by
      rw [div_lt_iff₀ hℓ_pos]
      linarith
    have hrew : -3 * (n : ℝ) / (ℓ : ℝ) = -3 * ((n : ℝ) / (ℓ : ℝ)) := by ring
    linarith
  have h_le_B : (2 : ℝ) ^ (-6 * S) ≤ ε ^ ℓ / 2 := by
    rw [hε_pow]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith
  exact ⟨h_gt_succ, h_le_A, h_le_B⟩

/-! ### Measure bounds for the random families `𝒜` and `ℬ` -/

private lemma prob_measA_ge {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (μA : PMF (Finset (Fin n))) :
    1 - (2 : ℝ) ^ (-2 * (n : ℝ)) ≤
      ∑ f : Fin ℓ → Finset (Fin n),
        if (2 : ℝ) ^ (-3 * (n : ℝ) / (ℓ : ℝ)) ≤ ∑ A ∈ (randUnion f).powerset, (μA A).toReal
        then (pmfPi ℓ μA f).toReal else 0 := by
  classical
  set tA := (2 : ℝ) ^ (-3 * (n : ℝ) / (ℓ : ℝ))
  have htot :
      (∑ f : Fin ℓ → Finset (Fin n),
          if tA ≤ ∑ A ∈ (randUnion f).powerset, (μA A).toReal
          then (pmfPi ℓ μA f).toReal else 0) +
        (∑ f : Fin ℓ → Finset (Fin n),
          if ¬ tA ≤ ∑ A ∈ (randUnion f).powerset, (μA A).toReal
          then (pmfPi ℓ μA f).toReal else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ f : Fin ℓ → Finset (Fin n),
        (if tA ≤ ∑ A ∈ (randUnion f).powerset, (μA A).toReal
          then (pmfPi ℓ μA f).toReal else 0) +
        (if ¬ tA ≤ ∑ A ∈ (randUnion f).powerset, (μA A).toReal
          then (pmfPi ℓ μA f).toReal else 0) = (pmfPi ℓ μA f).toReal := by
      intro f
      by_cases h : tA ≤ ∑ A ∈ (randUnion f).powerset, (μA A).toReal <;> simp [h]
    simp_rw [h1]
    exact PMF.sum_toReal_eq_one (pmfPi ℓ μA)
  suffices hbad :
      (∑ f : Fin ℓ → Finset (Fin n),
        if ¬ tA ≤ ∑ A ∈ (randUnion f).powerset, (μA A).toReal
        then (pmfPi ℓ μA f).toReal else 0) ≤ (2 : ℝ) ^ (-2 * (n : ℝ)) by
    linarith
  set badU : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun U ↦ ∑ A ∈ U.powerset, (μA A).toReal < tA)
  have hpt : ∀ f : Fin ℓ → Finset (Fin n),
      (if ¬ tA ≤ ∑ A ∈ (randUnion f).powerset, (μA A).toReal
        then (pmfPi ℓ μA f).toReal else 0) ≤
      ∑ U ∈ badU, if ∀ i : Fin ℓ, f i ∈ U.powerset then (pmfPi ℓ μA f).toReal else 0 := by
    intro f
    by_cases hf : tA ≤ ∑ A ∈ (randUnion f).powerset, (μA A).toReal
    · rw [ite_eq_right (fun nh ↦ absurd hf nh)]
      exact Finset.sum_nonneg fun U _ ↦ by split_ifs <;> positivity
    · rw [ite_eq_left (fun h ↦ absurd h hf)]
      have hU0 : randUnion f ∈ badU :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hf⟩
      have hall : ∀ i : Fin ℓ, f i ∈ (randUnion f).powerset := fun i ↦
        Finset.mem_powerset.mpr (Finset.subset_biUnion_of_mem f (Finset.mem_univ i))
      calc (pmfPi ℓ μA f).toReal
          = if ∀ i : Fin ℓ, f i ∈ (randUnion f).powerset
            then (pmfPi ℓ μA f).toReal else 0 := by
            rw [ite_eq_left]
            exact hall
        _ ≤ ∑ U ∈ badU, if ∀ i : Fin ℓ, f i ∈ U.powerset
            then (pmfPi ℓ μA f).toReal else 0 :=
          Finset.single_le_sum
            (f := fun U ↦ if ∀ i : Fin ℓ, f i ∈ U.powerset then (pmfPi ℓ μA f).toReal else 0)
            (fun U _ ↦ by split_ifs <;> positivity) hU0
  have htA_pow : tA ^ ℓ = (2 : ℝ) ^ (-3 * (n : ℝ)) := by
    have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc tA ^ ℓ
        = (2 : ℝ) ^ ((-3 * (n : ℝ) / (ℓ : ℝ)) * (ℓ : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ = (2 : ℝ) ^ (-3 * (n : ℝ)) := by rw [div_mul_cancel₀ _ hℓ_ne]
  have hbad_term : ∀ U ∈ badU,
      (∑ f : Fin ℓ → Finset (Fin n),
        if ∀ i : Fin ℓ, f i ∈ U.powerset then (pmfPi ℓ μA f).toReal else 0) ≤
      (2 : ℝ) ^ (-3 * (n : ℝ)) := by
    intro U hU
    rw [sum_pmfPi_toReal_forall_mem ℓ μA U.powerset, ← htA_pow]
    have hlt : ∑ A ∈ U.powerset, (μA A).toReal < tA := (Finset.mem_filter.mp hU).2
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) hlt.le ℓ
  calc
    (∑ f : Fin ℓ → Finset (Fin n),
        if ¬ tA ≤ ∑ A ∈ (randUnion f).powerset, (μA A).toReal
        then (pmfPi ℓ μA f).toReal else 0)
      ≤ ∑ f : Fin ℓ → Finset (Fin n),
          ∑ U ∈ badU, if ∀ i : Fin ℓ, f i ∈ U.powerset then (pmfPi ℓ μA f).toReal else 0 :=
        Finset.sum_le_sum fun f _ ↦ hpt f
    _ = ∑ U ∈ badU,
          ∑ f : Fin ℓ → Finset (Fin n),
            if ∀ i : Fin ℓ, f i ∈ U.powerset then (pmfPi ℓ μA f).toReal else 0 :=
        Finset.sum_comm
    _ ≤ ∑ _U ∈ badU, (2 : ℝ) ^ (-3 * (n : ℝ)) := Finset.sum_le_sum hbad_term
    _ = (badU.card : ℝ) * (2 : ℝ) ^ (-3 * (n : ℝ)) := by simp
    _ ≤ (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-3 * (n : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by norm_num) _)
        have hcard : badU.card ≤ 2 ^ n := by
          calc badU.card ≤ (Finset.univ : Finset (Finset (Fin n))).card := Finset.card_le_univ _
            _ = Fintype.card (Finset (Fin n)) := Finset.card_univ
            _ = 2 ^ Fintype.card (Fin n) := Fintype.card_finset
            _ = 2 ^ n := by rw [Fintype.card_fin]
        exact_mod_cast (by simpa [Real.rpow_natCast] using hcard)
    _ = (2 : ℝ) ^ (-2 * (n : ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1
        ring

private lemma expectation_measB {n ℓ : ℕ} (μA μB : PMF (Finset (Fin n))) :
    (∑ f : Fin ℓ → Finset (Fin n),
      (pmfPi ℓ μA f).toReal * (∑ B ∈ (randUnion f)ᶜ.powerset, (μB B).toReal)) =
    ∑ B : Finset (Fin n), (μB B).toReal * (∑ A ∈ Bᶜ.powerset, (μA A).toReal) ^ ℓ := by
  classical
  have hinner : ∀ f : Fin ℓ → Finset (Fin n),
      (∑ B ∈ (randUnion f)ᶜ.powerset, (μB B).toReal) =
        ∑ B : Finset (Fin n), if B ∈ (randUnion f)ᶜ.powerset then (μB B).toReal else 0 := by
    intro f
    rw [← Finset.sum_filter]
    congr 1
    ext B
    simp
  simp_rw [hinner, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  have hswap : ∀ f : Fin ℓ → Finset (Fin n),
      (pmfPi ℓ μA f).toReal * (if B ∈ (randUnion f)ᶜ.powerset then (μB B).toReal else 0) =
        (μB B).toReal * (if ∀ i : Fin ℓ, f i ∈ Bᶜ.powerset then (pmfPi ℓ μA f).toReal else 0) := by
    intro f
    have hiff := mem_compl_powerset_randUnion_iff f B
    split_ifs with h1 h2 h2
    · exact mul_comm _ _
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · simp
  simp_rw [hswap, ← Finset.mul_sum, sum_pmfPi_toReal_forall_mem ℓ μA Bᶜ.powerset]

private lemma expectation_measB_ge_pow {n ℓ : ℕ} (μA μB : PMF (Finset (Fin n))) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hdisj : ε ≤ ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
      if Disjoint A B then (μA A).toReal * (μB B).toReal else 0) :
    ε ^ ℓ ≤ ∑ f : Fin ℓ → Finset (Fin n),
      (pmfPi ℓ μA f).toReal * (∑ B ∈ (randUnion f)ᶜ.powerset, (μB B).toReal) := by
  classical
  rw [expectation_measB]
  have hjensen := (convexOn_pow ℓ : ConvexOn ℝ (Set.Ici 0) fun x : ℝ ↦ x ^ ℓ).map_sum_le
    (t := Finset.univ)
    (w := fun B : Finset (Fin n) ↦ (μB B).toReal)
    (p := fun B : Finset (Fin n) ↦ ∑ A ∈ Bᶜ.powerset, (μA A).toReal)
    (fun _ _ ↦ ENNReal.toReal_nonneg)
    (PMF.sum_toReal_eq_one μB)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
  simp only [smul_eq_mul] at hjensen
  have hsum_eq :
      (∑ B : Finset (Fin n), (μB B).toReal * (∑ A ∈ Bᶜ.powerset, (μA A).toReal)) =
      ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
        if Disjoint A B then (μA A).toReal * (μB B).toReal else 0 := by
    have hB : ∀ B : Finset (Fin n),
        (∑ A ∈ Bᶜ.powerset, (μA A).toReal) =
          ∑ A : Finset (Fin n), if Disjoint A B then (μA A).toReal else 0 := by
      intro B
      rw [← Finset.sum_filter]
      congr 1
      ext A
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact mem_compl_powerset_iff_disjoint A B
    simp_rw [hB, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
    by_cases h : Disjoint A B <;> simp [h, mul_comm]
  exact (pow_le_pow_left₀ hε (hdisj.trans_eq hsum_eq.symm) ℓ).trans hjensen

private lemma prob_measB_ge_gt_half_pow {n ℓ : ℕ} (μA μB : PMF (Finset (Fin n))) {ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε < 1 / 2) (hℓ : 1 ≤ ℓ)
    (hdisj : ε ≤ ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
      if Disjoint A B then (μA A).toReal * (μB B).toReal else 0) :
    ε ^ ℓ / 2 < ∑ f : Fin ℓ → Finset (Fin n),
      if ε ^ ℓ / 2 ≤ ∑ B ∈ (randUnion f)ᶜ.powerset, (μB B).toReal
      then (pmfPi ℓ μA f).toReal else 0 := by
  classical
  set Y : (Fin ℓ → Finset (Fin n)) → ℝ :=
    fun f ↦ ∑ B ∈ (randUnion f)ᶜ.powerset, (μB B).toReal
  set p := ∑ f : Fin ℓ → Finset (Fin n),
    if ε ^ ℓ / 2 ≤ Y f then (pmfPi ℓ μA f).toReal else 0
  set q := ∑ f : Fin ℓ → Finset (Fin n),
    if ¬ ε ^ ℓ / 2 ≤ Y f then (pmfPi ℓ μA f).toReal else 0
  have hpq : p + q = 1 := by
    dsimp only [p, q]
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ f : Fin ℓ → Finset (Fin n),
        (if ε ^ ℓ / 2 ≤ Y f then (pmfPi ℓ μA f).toReal else 0) +
        (if ¬ ε ^ ℓ / 2 ≤ Y f then (pmfPi ℓ μA f).toReal else 0) = (pmfPi ℓ μA f).toReal := by
      intro f
      by_cases h : ε ^ ℓ / 2 ≤ Y f <;> simp [h]
    simp_rw [h1]
    exact PMF.sum_toReal_eq_one (pmfPi ℓ μA)
  have hY_le : ∀ f : Fin ℓ → Finset (Fin n), Y f ≤ 1 := fun f ↦
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg).trans
      (PMF.sum_toReal_eq_one μB).le
  have hpt : ∀ f : Fin ℓ → Finset (Fin n),
      (pmfPi ℓ μA f).toReal * Y f ≤
        (if ε ^ ℓ / 2 ≤ Y f then (pmfPi ℓ μA f).toReal else 0) +
        (if ¬ ε ^ ℓ / 2 ≤ Y f then (pmfPi ℓ μA f).toReal else 0) * (ε ^ ℓ / 2) := by
    intro f
    split_ifs with hf
    · rw [zero_mul, add_zero]
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hY_le f)
    · rw [zero_add]
      exact mul_le_mul_of_nonneg_left (not_le.mp hf).le ENNReal.toReal_nonneg
  have hexp_le : ε ^ ℓ ≤ p + (1 - p) * (ε ^ ℓ / 2) := by
    calc ε ^ ℓ ≤ ∑ f : Fin ℓ → Finset (Fin n), (pmfPi ℓ μA f).toReal * Y f :=
          expectation_measB_ge_pow μA μB hε.le hdisj
      _ ≤ ∑ f : Fin ℓ → Finset (Fin n),
            ((if ε ^ ℓ / 2 ≤ Y f then (pmfPi ℓ μA f).toReal else 0) +
             (if ¬ ε ^ ℓ / 2 ≤ Y f then (pmfPi ℓ μA f).toReal else 0) * (ε ^ ℓ / 2)) :=
          Finset.sum_le_sum fun f _ ↦ hpt f
      _ = p + q * (ε ^ ℓ / 2) := by rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = p + (1 - p) * (ε ^ ℓ / 2) := by rw [show q = 1 - p by linarith]
  have hpow_pos : 0 < ε ^ ℓ := pow_pos hε ℓ
  have hpow_lt : ε ^ ℓ < 1 := pow_lt_one₀ hε.le (by linarith) (by omega)
  nlinarith [sq_pos_of_pos (half_pos hpow_pos)]

/-! ### Main theorems and counterexample -/

/-- Repaired lower bound on the probability that `ℬ = (randUnion f)ᶜ.powerset` has `μB`-measure
at least `ε ^ ℓ / 2` under the hypotheses of the disjoint rectangle lemma. -/
theorem prob_measB_ge_gt_two_pow_neg_succ (n : ℕ)
    (μA μB : PMF (Finset (Fin n))) {ε : ℝ}
    (hε₀ : (2 : ℝ) ^ (-(n : ℤ)) < ε) (hε₁ : ε < 1 / 2)
    (hdisj : ε ≤ ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
      if Disjoint A B then (μA A).toReal * (μB B).toReal else 0) :
    let ℓ := Nat.floor (Real.sqrt ((n : ℝ) / Real.logb 2 (1 / ε)))
    (2 : ℝ) ^ (-(n + 1 : ℤ)) < ∑ f : Fin ℓ → Finset (Fin n),
      if ε ^ ℓ / 2 ≤ ∑ B ∈ (randUnion f)ᶜ.powerset, (μB B).toReal
      then (pmfPi ℓ μA f).toReal else 0 := by
  dsimp only
  obtain ⟨hε, _, _, _⟩ := logb_bounds hε₀ hε₁
  obtain ⟨hℓ1, _, _, _, _⟩ := floor_sqrt_bounds hε₀ hε₁
  obtain ⟨h_gt_succ, _, _⟩ := exp_bounds hε₀ hε₁
  exact h_gt_succ.trans (prob_measB_ge_gt_half_pow μA μB hε hε₁ hℓ1 hdisj)

/-- Explicit-constant disjoint rectangle lemma (`C = 6`): if two independent random subsets
`A ~ μA` and `B ~ μB` of `Fin n` are disjoint with probability at least `ε ∈ (2 ^ (-n), 1 / 2)`,
then there exist cross-disjoint families `𝒜, ℬ ⊆ 2 ^ [n]` each of measure at least
`2 ^ (-6 * √(n * logb 2 (1 / ε)))`. -/
theorem exists_disjoint_rectangle_measure_ge (n : ℕ)
    (μA μB : PMF (Finset (Fin n))) {ε : ℝ}
    (hε₀ : (2 : ℝ) ^ (-(n : ℤ)) < ε) (hε₁ : ε < 1 / 2)
    (hdisj : ε ≤ ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
      if Disjoint A B then (μA A).toReal * (μB B).toReal else 0) :
    ∃ (𝒜 ℬ : Finset (Finset (Fin n))),
      (2 : ℝ) ^ (-6 * Real.sqrt ((n : ℝ) * Real.logb 2 (1 / ε))) ≤
        ∑ A ∈ 𝒜, (μA A).toReal ∧
      (2 : ℝ) ^ (-6 * Real.sqrt ((n : ℝ) * Real.logb 2 (1 / ε))) ≤
        ∑ B ∈ ℬ, (μB B).toReal ∧
      ∀ A ∈ 𝒜, ∀ B ∈ ℬ, Disjoint A B := by
  classical
  have hn2 : 2 ≤ n := two_le_of_zpow_lt_lt_half hε₀ hε₁
  obtain ⟨hℓ1, _, _, _, _⟩ := floor_sqrt_bounds hε₀ hε₁
  obtain ⟨_, h_le_A, h_le_B⟩ := exp_bounds hε₀ hε₁
  set ℓ := Nat.floor (Real.sqrt ((n : ℝ) / Real.logb 2 (1 / ε)))
  set tA := (2 : ℝ) ^ (-3 * (n : ℝ) / (ℓ : ℝ))
  have hpA := prob_measA_ge hℓ1 μA
  have hpB : (2 : ℝ) ^ (-(n + 1 : ℤ)) < ∑ f : Fin ℓ → Finset (Fin n),
      if ε ^ ℓ / 2 ≤ ∑ B ∈ (randUnion f)ᶜ.powerset, (μB B).toReal
      then (pmfPi ℓ μA f).toReal else 0 :=
    prob_measB_ge_gt_two_pow_neg_succ n μA μB hε₀ hε₁ hdisj
  have h2n_le : (2 : ℝ) ^ (-2 * (n : ℝ)) ≤ (2 : ℝ) ^ (-(n + 1 : ℤ)) := by
    rw [← Real.rpow_intCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn2
    linarith
  have hexists : ∃ f : Fin ℓ → Finset (Fin n),
      tA ≤ ∑ A ∈ (randUnion f).powerset, (μA A).toReal ∧
      ε ^ ℓ / 2 ≤ ∑ B ∈ (randUnion f)ᶜ.powerset, (μB B).toReal := by
    by_contra hno
    push Not at hno
    have hpt : ∀ f : Fin ℓ → Finset (Fin n),
        (if tA ≤ ∑ A ∈ (randUnion f).powerset, (μA A).toReal
          then (pmfPi ℓ μA f).toReal else 0) +
        (if ε ^ ℓ / 2 ≤ ∑ B ∈ (randUnion f)ᶜ.powerset, (μB B).toReal
          then (pmfPi ℓ μA f).toReal else 0) ≤ (pmfPi ℓ μA f).toReal := by
      intro f
      by_cases hA : tA ≤ ∑ A ∈ (randUnion f).powerset, (μA A).toReal
      · have hB := not_le.mpr (hno f hA)
        simp only [hA, hB, ite_true, ite_false, add_zero, le_rfl]
      · simp only [hA, ite_false, zero_add]
        split_ifs
        · exact le_rfl
        · exact ENNReal.toReal_nonneg
    have hsum_le :
        (∑ f : Fin ℓ → Finset (Fin n),
          if tA ≤ ∑ A ∈ (randUnion f).powerset, (μA A).toReal
          then (pmfPi ℓ μA f).toReal else 0) +
        (∑ f : Fin ℓ → Finset (Fin n),
          if ε ^ ℓ / 2 ≤ ∑ B ∈ (randUnion f)ᶜ.powerset, (μB B).toReal
          then (pmfPi ℓ μA f).toReal else 0) ≤ 1 := by
      rw [← Finset.sum_add_distrib]
      exact (Finset.sum_le_sum fun f _ ↦ hpt f).trans (PMF.sum_toReal_eq_one (pmfPi ℓ μA)).le
    linarith
  obtain ⟨f, hfA, hfB⟩ := hexists
  exact ⟨(randUnion f).powerset, (randUnion f)ᶜ.powerset,
    h_le_A.trans hfA, h_le_B.trans hfB, fun _ hA _ hB ↦ disjoint_of_mem_powerset_randUnion hA hB⟩

/-- Existential disjoint rectangle lemma: there exists an absolute constant `C > 0` such that
whenever two independent random subsets `A ~ μA` and `B ~ μB` of `Fin n` are disjoint with
probability at least `ε ∈ (2 ^ (-n), 1 / 2)`, there exist cross-disjoint families
`𝒜, ℬ ⊆ 2 ^ [n]` each of measure at least `2 ^ (-C * √(n * logb 2 (1 / ε)))`. -/
theorem exists_disjoint_rectangle_large_measure :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (μA μB : PMF (Finset (Fin n))) (ε : ℝ),
      (2 : ℝ) ^ (-(n : ℤ)) < ε → ε < 1 / 2 →
      (ε ≤ ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
        if Disjoint A B then (μA A).toReal * (μB B).toReal else 0) →
      ∃ (𝒜 ℬ : Finset (Finset (Fin n))),
        (2 : ℝ) ^ (-C * Real.sqrt ((n : ℝ) * Real.logb 2 (1 / ε))) ≤
          ∑ A ∈ 𝒜, (μA A).toReal ∧
        (2 : ℝ) ^ (-C * Real.sqrt ((n : ℝ) * Real.logb 2 (1 / ε))) ≤
          ∑ B ∈ ℬ, (μB B).toReal ∧
        ∀ A ∈ 𝒜, ∀ B ∈ ℬ, Disjoint A B :=
  ⟨6, by norm_num, fun n μA μB ε hε₀ hε₁ hdisj ↦
    exists_disjoint_rectangle_measure_ge n μA μB hε₀ hε₁ hdisj⟩

/-! ### Concrete counterexample to the intermediate `> 2 ^ (-n)` preview bound -/

private lemma univ_finset_fin2 :
    (Finset.univ : Finset (Finset (Fin 2))) =
      {∅, ({0} : Finset (Fin 2)), ({1} : Finset (Fin 2)), ({0, 1} : Finset (Fin 2))} := by
  ext A
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  by_cases h0 : (0 : Fin 2) ∈ A <;> by_cases h1 : (1 : Fin 2) ∈ A
  · right; right; right; ext x; fin_cases x <;> simp [h0, h1]
  · right; left; ext x; fin_cases x <;> simp [h0, h1]
  · right; right; left; ext x; fin_cases x <;> simp [h0, h1]
  · left; ext x; fin_cases x <;> simp [h0, h1]

private lemma sum_finset_fin2 {β : Type*} [AddCommMonoid β] (g : Finset (Fin 2) → β) :
    (∑ A : Finset (Fin 2), g A) = g ∅ + g {0} + g {1} + g {0, 1} := by
  rw [univ_finset_fin2]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

private def counterexampleMuAFun (A : Finset (Fin 2)) : ℝ≥0∞ :=
  if A = ∅ then 6 / 25 else if A = {0} then 19 / 25 else 0

private def counterexampleMuBFun (B : Finset (Fin 2)) : ℝ≥0∞ :=
  if B = {1} then 3 / 20 else if B = {0, 1} then 17 / 20 else 0

private def counterexampleMuA : PMF (Finset (Fin 2)) :=
  PMF.ofFintype counterexampleMuAFun (by
    rw [sum_finset_fin2]
    simp only [counterexampleMuAFun, ite_true, show ({0} : Finset (Fin 2)) ≠ ∅ by decide,
      show ({1} : Finset (Fin 2)) ≠ ∅ by decide, show ({1} : Finset (Fin 2)) ≠ {0} by decide,
      show ({0, 1} : Finset (Fin 2)) ≠ ∅ by decide,
      show ({0, 1} : Finset (Fin 2)) ≠ {0} by decide, ite_false, add_zero]
    rw [← ENNReal.add_div, show (6 : ℝ≥0∞) + 19 = 25 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num))

private def counterexampleMuB : PMF (Finset (Fin 2)) :=
  PMF.ofFintype counterexampleMuBFun (by
    rw [sum_finset_fin2]
    simp only [counterexampleMuBFun, ite_true, show (∅ : Finset (Fin 2)) ≠ {1} by decide,
      show (∅ : Finset (Fin 2)) ≠ {0, 1} by decide,
      show ({0} : Finset (Fin 2)) ≠ {1} by decide,
      show ({0} : Finset (Fin 2)) ≠ {0, 1} by decide,
      show ({0, 1} : Finset (Fin 2)) ≠ {1} by decide, ite_false, zero_add]
    rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 17 = 20 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num))

private lemma counterexampleMuA_toReal (A : Finset (Fin 2)) :
    (counterexampleMuA A).toReal =
      if A = ∅ then 6 / 25 else if A = {0} then 19 / 25 else 0 := by
  change (counterexampleMuAFun A).toReal = _
  dsimp only [counterexampleMuAFun]
  split_ifs <;> norm_num [ENNReal.toReal_div]

private lemma counterexampleMuB_toReal (B : Finset (Fin 2)) :
    (counterexampleMuB B).toReal =
      if B = {1} then 3 / 20 else if B = {0, 1} then 17 / 20 else 0 := by
  change (counterexampleMuBFun B).toReal = _
  dsimp only [counterexampleMuBFun]
  split_ifs <;> norm_num [ENNReal.toReal_div]

private lemma counterexample_ell_eq_one :
    Nat.floor (Real.sqrt ((2 : ℝ) / Real.logb 2 (1 / (7 / 20 : ℝ)))) = 1 := by
  rw [Nat.floor_eq_iff (Real.sqrt_nonneg _)]
  push_cast
  have h1 : (1 : ℝ) < Real.logb 2 (1 / (7 / 20 : ℝ)) :=
    (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm.trans_lt
      (Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num) (by norm_num))
  have h2 : Real.logb 2 (1 / (7 / 20 : ℝ)) < 2 := by
    have hlt := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num)
      (by norm_num : 1 / (7 / 20 : ℝ) < (2 : ℝ) ^ (2 : ℕ))
    have hlog2 : Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) = 2 := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      norm_num
    exact hlt.trans_eq hlog2
  have hL0 : 0 < Real.logb 2 (1 / (7 / 20 : ℝ)) := lt_trans zero_lt_one h1
  refine ⟨?_, ?_⟩
  · exact Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt ((one_le_div hL0).mpr h2.le))
  · have hlt4 : (2 : ℝ) / Real.logb 2 (1 / (7 / 20 : ℝ)) < 4 := by
      rw [div_lt_iff₀ hL0]
      linarith
    have h4 : Real.sqrt 4 = 1 + 1 := by
      norm_num
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    exact (Real.sqrt_lt_sqrt (div_nonneg (by norm_num) hL0.le) hlt4).trans_eq h4

private lemma counterexample_disj_prob :
    (∑ A : Finset (Fin 2), ∑ B : Finset (Fin 2),
      if Disjoint A B then (counterexampleMuA A).toReal * (counterexampleMuB B).toReal else 0) =
      177 / 500 := by
  simp_rw [sum_finset_fin2, counterexampleMuA_toReal, counterexampleMuB_toReal]
  have hd01 : Disjoint (∅ : Finset (Fin 2)) {1} := Finset.disjoint_empty_left _
  have hd001 : Disjoint (∅ : Finset (Fin 2)) {0, 1} := Finset.disjoint_empty_left _
  have hd11 : Disjoint ({0} : Finset (Fin 2)) {1} := by decide
  have hnd101 : ¬ Disjoint ({0} : Finset (Fin 2)) {0, 1} := by decide
  simp only [hd01, hd001, hd11, hnd101, ite_true, ite_false,
    show ({0} : Finset (Fin 2)) ≠ ∅ by decide,
    show ({1} : Finset (Fin 2)) ≠ ∅ by decide, show ({1} : Finset (Fin 2)) ≠ {0} by decide,
    show ({0, 1} : Finset (Fin 2)) ≠ ∅ by decide, show ({0, 1} : Finset (Fin 2)) ≠ {0} by decide,
    show (∅ : Finset (Fin 2)) ≠ {1} by decide, show (∅ : Finset (Fin 2)) ≠ {0, 1} by decide,
    show ({0} : Finset (Fin 2)) ≠ {1} by decide, show ({0} : Finset (Fin 2)) ≠ {0, 1} by decide,
    show ({0, 1} : Finset (Fin 2)) ≠ {1} by decide]
  norm_num

private lemma counterexample_measB_eval (U : Finset (Fin 2)) :
    (∑ B ∈ Uᶜ.powerset, (counterexampleMuB B).toReal) =
      if U = ∅ then 1 else if U = {0} then 3 / 20 else 0 := by
  have hrew : (∑ B ∈ Uᶜ.powerset, (counterexampleMuB B).toReal) =
      ∑ B : Finset (Fin 2), if B ⊆ Uᶜ then (counterexampleMuB B).toReal else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext B
    simp [Finset.mem_powerset]
  rw [hrew, sum_finset_fin2]
  simp only [counterexampleMuB_toReal,
    show (∅ : Finset (Fin 2)) ≠ {1} by decide, show (∅ : Finset (Fin 2)) ≠ {0, 1} by decide,
    show ({0} : Finset (Fin 2)) ≠ {1} by decide, show ({0} : Finset (Fin 2)) ≠ {0, 1} by decide,
    show ({0, 1} : Finset (Fin 2)) ≠ {1} by decide, ite_true, ite_false]
  have hU_mem : U ∈ ({∅, ({0} : Finset (Fin 2)), ({1} : Finset (Fin 2)),
      ({0, 1} : Finset (Fin 2))} : Finset (Finset (Fin 2))) := by
    rw [← univ_finset_fin2]
    exact Finset.mem_univ U
  simp only [Finset.mem_insert, Finset.mem_singleton] at hU_mem
  rcases hU_mem with hU | hU | hU | hU
  · rw [hU]
    have h1 : ({1} : Finset (Fin 2)) ⊆ (∅ : Finset (Fin 2))ᶜ := by decide
    have h01 : ({0, 1} : Finset (Fin 2)) ⊆ (∅ : Finset (Fin 2))ᶜ := by decide
    simp only [h1, h01, ite_true]
    norm_num
  · rw [hU]
    have h1 : ({1} : Finset (Fin 2)) ⊆ ({0} : Finset (Fin 2))ᶜ := by decide
    have h01 : ¬ ({0, 1} : Finset (Fin 2)) ⊆ ({0} : Finset (Fin 2))ᶜ := by decide
    simp only [h1, h01, ite_true, ite_false, show ({0} : Finset (Fin 2)) ≠ ∅ by decide]
    norm_num
  · rw [hU]
    have h1 : ¬ ({1} : Finset (Fin 2)) ⊆ ({1} : Finset (Fin 2))ᶜ := by decide
    have h01 : ¬ ({0, 1} : Finset (Fin 2)) ⊆ ({1} : Finset (Fin 2))ᶜ := by decide
    simp only [h1, h01, ite_false, show ({1} : Finset (Fin 2)) ≠ ∅ by decide,
      show ({1} : Finset (Fin 2)) ≠ {0} by decide]
    norm_num
  · rw [hU]
    have h1 : ¬ ({1} : Finset (Fin 2)) ⊆ ({0, 1} : Finset (Fin 2))ᶜ := by decide
    have h01 : ¬ ({0, 1} : Finset (Fin 2)) ⊆ ({0, 1} : Finset (Fin 2))ᶜ := by decide
    simp only [h1, h01, ite_false, show ({0, 1} : Finset (Fin 2)) ≠ ∅ by decide,
      show ({0, 1} : Finset (Fin 2)) ≠ {0} by decide]
    norm_num

/-- Counterexample showing that the intermediate preview bound `> 2 ^ (-n)` in the proof of the
disjoint rectangle lemma does not hold in general: for `n = 2` and `ε = 7 / 20` (where `ℓ = 1`),
`μA` supported on `{∅, {0}}` with weights `(6/25, 19/25)` and `μB` supported on `{{1}, {0, 1}}`
with weights `(3/20, 17/20)` satisfy all hypotheses (`177/500 ≥ 7/20`), yet the probability that
`μB((randUnion f)ᶜ.powerset) ≥ ε ^ ℓ / 2` equals `6/25 ≤ 2 ^ (-2)`. -/
theorem exists_counterexample_prob_measB_gt_two_pow_neg_n :
    ∃ (n : ℕ) (μA μB : PMF (Finset (Fin n))) (ε : ℝ),
      (2 : ℝ) ^ (-(n : ℤ)) < ε ∧ ε < 1 / 2 ∧
      (ε ≤ ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
        if Disjoint A B then (μA A).toReal * (μB B).toReal else 0) ∧
      let ℓ := Nat.floor (Real.sqrt ((n : ℝ) / Real.logb 2 (1 / ε)))
      (∑ f : Fin ℓ → Finset (Fin n),
        if ε ^ ℓ / 2 ≤ ∑ B ∈ (randUnion f)ᶜ.powerset, (μB B).toReal
        then (pmfPi ℓ μA f).toReal else 0) ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
  refine ⟨2, counterexampleMuA, counterexampleMuB, 7 / 20, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · rw [counterexample_disj_prob]
    norm_num
  · dsimp only
    generalize hℓ : Nat.floor (Real.sqrt ((2 : ℝ) / Real.logb 2 (1 / (7 / 20 : ℝ)))) = ℓ
    have hℓ1 : ℓ = 1 := hℓ.symm.trans counterexample_ell_eq_one
    subst hℓ1
    have hequiv :
        (∑ f : Fin 1 → Finset (Fin 2),
          if (7 / 20 : ℝ) ^ 1 / 2 ≤ ∑ B ∈ (randUnion f)ᶜ.powerset, (counterexampleMuB B).toReal
          then (pmfPi 1 counterexampleMuA f).toReal else 0) =
        ∑ U : Finset (Fin 2),
          if (7 / 20 : ℝ) ^ 1 / 2 ≤ ∑ B ∈ Uᶜ.powerset, (counterexampleMuB B).toReal
          then (counterexampleMuA U).toReal else 0 := by
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Finset (Fin 2))) _ _ fun f ↦ ?_
      have hru : randUnion f = f 0 := by
        ext x
        simp [randUnion]
      have hpmf : (pmfPi 1 counterexampleMuA f).toReal = (counterexampleMuA (f 0)).toReal := by
        simp
      rw [hru, hpmf]
      rfl
    rw [hequiv, sum_finset_fin2]
    simp_rw [counterexample_measB_eval, counterexampleMuA_toReal]
    simp only [ite_true, show ({0} : Finset (Fin 2)) ≠ ∅ by decide,
      show ({1} : Finset (Fin 2)) ≠ ∅ by decide, show ({1} : Finset (Fin 2)) ≠ {0} by decide,
      show ({0, 1} : Finset (Fin 2)) ≠ ∅ by decide, show ({0, 1} : Finset (Fin 2)) ≠ {0} by decide,
      ite_false]
    norm_num

end Papers.arxiv_2603_19490
