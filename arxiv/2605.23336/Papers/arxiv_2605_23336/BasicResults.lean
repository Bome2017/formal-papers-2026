module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samruddhi Pednekar, Supartha Podder, "On
   the Approximate Non-Deterministic Degree of Total Boolean Functions", arXiv:2605.23336,
   https://arxiv.org/abs/2605.23336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23336.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Dimension
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sign degree, almost all Boolean functions, and approximate rational degree

This module formalizes Sections 3.1 and 3.2 of Pednekar–Podder (`arXiv:2605.23336`), proving all
results unconditionally under standard Lean axioms.

## Main results

- `signDegree_le_two_mul_maxApproxNdeg` (Fact 1): `M_ε(f) ≥ (1 / 2) * deg_±(f)`.
- `complexity_le_of_signDegree_ge` (Lemma 3): high sign degree implies `D(f) ≤ O(M_ε(f)^{1/α})`.
- `card_signDegree_le_le_sum_choose`, `fraction_signDegree_lt_half_le`,
  `almost_all_boolean_functions_satisfy_bound` (Corollary 1): almost all Boolean functions have
  `deg_±(f) ≥ ⌊n / 2⌋` and satisfy `D(f) ≤ 5 * M_ε(f)` (proved via Radon's theorem, Sauer–Shelah,
  and the binomial second moment).
- `approxRationalDeg_le_two_mul_maxApproxNdeg` (Section 3.2 Lemma): `rdeg_ε(f) ≤ 2 * M_ε(f)`.
-/

public section

namespace Papers.arxiv_2605_23336

open Cslib Cslib.BitString Cslib.QueryComplexity Cslib.DecisionTree Finset Real
open scoped BigOperators

/-! ### Sign degree lower bound and almost all Boolean functions (Section 3.1) -/

/-- **Fact 1** (`lem:sign-degree-lower-bound`): for every Boolean function `f` and `0 < ε < 1`,
`deg_±(f) ≤ 2 * M_ε(f)`, i.e. `M_ε(f) ≥ (1 / 2) * deg_±(f)`. -/
theorem signDegree_le_two_mul_maxApproxNdeg {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {n : ℕ} (f : BooleanFunction n) :
    signDegree f ≤ 2 * maxApproxNdeg ε f := by
  obtain ⟨p, hp_deg, hp0, hp1⟩ := exists_mem_lowDegree_approxNdeg hε0.le f
  obtain ⟨q, hq_deg, hq0, hq1⟩ := exists_mem_lowDegree_approxNdeg hε0.le (negBool f)
  set r : BitString n → ℝ := q ^ 2 - p ^ 2
  have hp_le : p ∈ lowDegree ℝ (Fin n) (maxApproxNdeg ε f) :=
    lowDegree_mono (le_max_left _ _) hp_deg
  have hq_le : q ∈ lowDegree ℝ (Fin n) (maxApproxNdeg ε f) :=
    lowDegree_mono (le_max_right _ _) hq_deg
  have hr_deg : r ∈ lowDegree ℝ (Fin n) (2 * maxApproxNdeg ε f) :=
    Submodule.sub_mem _ (pow_mem_lowDegree hq_le 2) (pow_mem_lowDegree hp_le 2)
  have hεsq : ε ^ 2 < 1 := by nlinarith
  refine signDegree_le_of_mem_lowDegree hr_deg (StrictSignRepresents.signRepresents ⟨?_, ?_⟩)
  · intro x hx
    have hp_ge : 1 ≤ |p x| := hp1 x hx
    have hq_le' : |q x| ≤ ε := hq0 x (by simp [negBool_apply, hx])
    have hp_sq : 1 ≤ p x ^ 2 := by nlinarith [sq_abs (p x)]
    have hq_sq : q x ^ 2 ≤ ε ^ 2 := by nlinarith [sq_abs (q x), abs_nonneg (q x)]
    simp only [r, Pi.sub_apply, Pi.pow_apply]
    linarith
  · intro x hx
    have hq_ge : 1 ≤ |q x| := hq1 x (by simp [negBool_apply, hx])
    have hp_le' : |p x| ≤ ε := hp0 x hx
    have hq_sq : 1 ≤ q x ^ 2 := by nlinarith [sq_abs (q x)]
    have hp_sq : p x ^ 2 ≤ ε ^ 2 := by nlinarith [sq_abs (p x), abs_nonneg (p x)]
    simp only [r, Pi.sub_apply, Pi.pow_apply]
    linarith

/-- **Lemma 3** (`lem:high-sign-degree`): if `deg_±(f) ≥ c * n ^ α` (`c, α > 0`), then
`D(f) ≤ (2 / c) ^ (1 / α) * M_ε(f) ^ (1 / α)` for every `0 < ε < 1`. -/
theorem complexity_le_of_signDegree_ge {ε c α : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hc : 0 < c) (hα : 0 < α) {n : ℕ} {f : BooleanFunction n}
    (hsign : c * (n : ℝ) ^ α ≤ (signDegree f : ℝ)) :
    (complexity f : ℝ) ≤ (2 / c) ^ (1 / α) * (maxApproxNdeg ε f : ℝ) ^ (1 / α) := by
  have hM : (signDegree f : ℝ) ≤ 2 * (maxApproxNdeg ε f : ℝ) := by
    exact_mod_cast signDegree_le_two_mul_maxApproxNdeg hε0 hε1 f
  have h1 : (n : ℝ) ^ α ≤ (2 / c) * (maxApproxNdeg ε f : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have h2 : (n : ℝ) ≤ ((2 / c) * (maxApproxNdeg ε f : ℝ)) ^ (1 / α) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) α) h1
      (one_div_nonneg.2 hα.le)
    rw [← Real.rpow_mul (Nat.cast_nonneg n), mul_one_div_cancel hα.ne', Real.rpow_one] at hpow
    exact hpow
  rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _)] at h2
  have hD : (complexity f : ℝ) ≤ n := by
    have := complexity_le_card f
    simpa [Fintype.card_fin] using (show (complexity f : ℝ) ≤ Fintype.card (Fin n) from
      Nat.cast_le.2 this)
  exact hD.trans h2

/-- Radon / linear-dependence bound: no set of more than `dim V` inputs can be shattered by
sign-representing functions from `V = lowDegree ℝ (Fin n) d`. -/
private theorem not_shatters_signSupport_of_finrank_lt (n d : ℕ)
    (𝒜 : Finset (Finset (BitString n)))
    (h𝒜 : ∀ A ∈ 𝒜, ∃ p ∈ lowDegree ℝ (Fin n) d, ∀ x, p x < 0 ↔ x ∈ A)
    (S : Finset (BitString n))
    (hS : Module.finrank ℝ (lowDegree ℝ (Fin n) d) < #S) :
    ¬ 𝒜.Shatters S := by
  classical
  intro hshat
  let ev : S → Module.Dual ℝ (lowDegree ℝ (Fin n) d) :=
    fun x => ⟨⟨fun p => p.1 x.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hdep : ¬ LinearIndependent ℝ ev := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, Subspace.dual_finrank_eq] at hcard
    omega
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨coeff, hsum, x₀, hx₀⟩ := hdep
  have hpos_ex : ∃ c : S → ℝ, (∑ x : S, c x • ev x = 0) ∧ ∃ x₁ : S, 0 < c x₁ := by
    rcases lt_or_gt_of_ne hx₀ with hlt | hgt
    · refine ⟨fun x => -coeff x, ?_, x₀, neg_pos.2 hlt⟩
      have hneg := congrArg Neg.neg hsum
      simpa [neg_smul, Finset.sum_neg_distrib] using hneg
    · exact ⟨coeff, hsum, x₀, hgt⟩
  obtain ⟨c, hc_sum, x₁, hx₁_pos⟩ := hpos_ex
  let T : Finset (BitString n) := S.filter fun x => ∃ hx : x ∈ S, 0 < c ⟨x, hx⟩
  have hT_sub : T ⊆ S := filter_subset _ _
  obtain ⟨A, hA_mem, hSA⟩ := hshat hT_sub
  obtain ⟨p, hp_mem, hp_sign⟩ := h𝒜 A hA_mem
  have hzero : ∑ x : S, c x * p x.1 = 0 := by
    have heval := congrArg (fun f : Module.Dual ℝ (lowDegree ℝ (Fin n) d) => f ⟨p, hp_mem⟩) hc_sum
    simpa [ev, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using heval
  have hterm_le : ∀ x : S, c x * p x.1 ≤ 0 := by
    intro x
    by_cases hcx : 0 < c x
    · have hxT : x.1 ∈ T := mem_filter.2 ⟨x.2, ⟨x.2, hcx⟩⟩
      have hxA : x.1 ∈ A := by
        rw [← hSA] at hxT
        exact (mem_inter.1 hxT).2
      have hpx : p x.1 < 0 := (hp_sign x.1).2 hxA
      exact (mul_neg_of_pos_of_neg hcx hpx).le
    · push Not at hcx
      have hxT : x.1 ∉ T := by
        intro hmem
        obtain ⟨_, hx', hgt⟩ := mem_filter.1 hmem
        exact not_lt.2 hcx hgt
      have hxA : x.1 ∉ A := fun hmem => hxT (by rw [← hSA]; exact mem_inter.2 ⟨x.2, hmem⟩)
      have hpx : 0 ≤ p x.1 := not_lt.1 fun hlt => hxA ((hp_sign x.1).1 hlt)
      exact mul_nonpos_of_nonpos_of_nonneg hcx hpx
  have hstrict : c x₁ * p x₁.1 < 0 := by
    have hxT : x₁.1 ∈ T := mem_filter.2 ⟨x₁.2, ⟨x₁.2, hx₁_pos⟩⟩
    have hxA : x₁.1 ∈ A := by
      rw [← hSA] at hxT
      exact (mem_inter.1 hxT).2
    exact mul_neg_of_pos_of_neg hx₁_pos ((hp_sign x₁.1).2 hxA)
  have hsum_neg : ∑ x : S, c x * p x.1 < 0 := by
    have hlt : ∑ x : S, c x * p x.1 < ∑ _x : S, (0 : ℝ) :=
      sum_lt_sum (fun x _ => hterm_le x) ⟨x₁, mem_univ x₁, hstrict⟩
    simpa using hlt
  linarith

/-- **Anthony (1995) / Saks (1993) counting bound**: the number of Boolean functions on `n` bits
with `signDegree f ≤ d` is at most `∑_{k ≤ D} (2^n).choose k`, where `D = ∑_{j ≤ d} n.choose j`. -/
theorem card_signDegree_le_le_sum_choose (n d : ℕ) :
    #{f : BooleanFunction n | signDegree f ≤ d} ≤
      ∑ k ∈ Iic #{S : Finset (Fin n) | #S ≤ d}, (2 ^ n).choose k := by
  classical
  let 𝒜 : Finset (Finset (BitString n)) :=
    univ.filter fun A => ∃ p ∈ lowDegree ℝ (Fin n) d, ∀ x, p x < 0 ↔ x ∈ A
  have hinj : #{f : BooleanFunction n | signDegree f ≤ d} ≤ #𝒜 := by
    refine card_le_card_of_injOn (fun f => univ.filter fun x => f x = true) ?_ ?_
    · intro f hf
      have hdeg : signDegree f ≤ d := (mem_filter.1 hf).2
      obtain ⟨p, hp, hpsign⟩ := exists_mem_lowDegree_signDegree f
      exact mem_filter.2 ⟨mem_univ _, ⟨p, lowDegree_mono hdeg hp, fun x => by simpa using hpsign x⟩⟩
    · intro f _ g _ hfg
      funext x
      have hfg' : (univ.filter fun y => f y = true) = (univ.filter fun y => g y = true) := hfg
      have hx : x ∈ univ.filter (fun y => f y = true) ↔ x ∈ univ.filter (fun y => g y = true) := by
        rw [hfg']
      simpa using hx
  have hvc : 𝒜.vcDim ≤ #{S : Finset (Fin n) | #S ≤ d} := by
    have hfr : Module.finrank ℝ (lowDegree ℝ (Fin n) d) = #{S : Finset (Fin n) | #S ≤ d} := by
      convert finrank_lowDegree (K := ℝ) (ι := Fin n) d
    rw [← hfr]
    refine Finset.sup_le fun S hS => ?_
    by_contra hgt
    push Not at hgt
    exact not_shatters_signSupport_of_finrank_lt n d 𝒜 (fun _ hA => (mem_filter.1 hA).2)
      S hgt (Finset.mem_shatterer.1 hS)
  have hcard_bs : Fintype.card (BitString n) = 2 ^ n := by
    simp [BitString]
  have hstep : #{f : BooleanFunction n | signDegree f ≤ d} ≤
      ∑ k ∈ Iic #{S : Finset (Fin n) | #S ≤ d}, (2 ^ n).choose k :=
    calc #{f : BooleanFunction n | signDegree f ≤ d}
        ≤ #𝒜 := hinj
      _ ≤ #𝒜.shatterer := Finset.card_le_card_shatterer 𝒜
      _ ≤ ∑ k ∈ Iic 𝒜.vcDim, (Fintype.card (BitString n)).choose k :=
          Finset.card_shatterer_le_sum_vcDim
      _ ≤ ∑ k ∈ Iic #{S : Finset (Fin n) | #S ≤ d}, (2 ^ n).choose k := by
          rw [hcard_bs]
          exact sum_le_sum_of_subset (Finset.Iic_subset_Iic.2 hvc)
  convert hstep

/-- Binomial second-moment identity: `∑_{k=0}^N (2k - N)² C(N, k) = N * 2^N`. -/
private theorem sum_two_mul_sub_sq_mul_choose (N : ℕ) :
    ∑ k ∈ range (N + 1), (2 * (k : ℝ) - (N : ℝ)) ^ 2 * (N.choose k : ℝ) =
      (N : ℝ) * 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsum0 : ∑ k ∈ range (N + 1), (N.choose k : ℝ) = 2 ^ N := by
      exact_mod_cast Nat.sum_range_choose N
    have hsplit : ∑ k ∈ range (N + 2),
        (2 * (k : ℝ) - ((N + 1 : ℕ) : ℝ)) ^ 2 * ((N + 1).choose k : ℝ) =
        ∑ k ∈ range (N + 1), ((2 * (k : ℝ) - (N : ℝ) - 1) ^ 2 * (N.choose k : ℝ) +
          (2 * (k : ℝ) - (N : ℝ) + 1) ^ 2 * (N.choose k : ℝ)) := by
      rw [sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_zero, mul_zero, zero_sub, Nat.cast_one, mul_one]
      have hbody : ∑ k ∈ range (N + 1),
          (2 * ((k + 1 : ℕ) : ℝ) - ((N + 1 : ℕ) : ℝ)) ^ 2 * ((N + 1).choose (k + 1) : ℝ) =
          ∑ k ∈ range (N + 1), (2 * ((k + 1 : ℕ) : ℝ) - ((N + 1 : ℕ) : ℝ)) ^ 2 *
            ((N.choose k : ℝ) + (N.choose (k + 1) : ℝ)) := by
        refine sum_congr rfl fun k _ => by
          rw [Nat.choose_succ_succ]
          push_cast
          rfl
      rw [hbody]
      have hsplit2 : ∑ k ∈ range (N + 1),
          (2 * ((k + 1 : ℕ) : ℝ) - ((N + 1 : ℕ) : ℝ)) ^ 2 *
            ((N.choose k : ℝ) + (N.choose (k + 1) : ℝ)) =
          (∑ k ∈ range (N + 1), (2 * (k : ℝ) - (N : ℝ) + 1) ^ 2 * (N.choose k : ℝ)) +
          (∑ k ∈ range (N + 1), (2 * ((k + 1 : ℕ) : ℝ) - (N : ℝ) - 1) ^ 2 *
            (N.choose (k + 1) : ℝ)) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun k _ => by push_cast; ring
      rw [hsplit2]
      have hshift :
          (∑ k ∈ range (N + 1), (2 * ((k + 1 : ℕ) : ℝ) - (N : ℝ) - 1) ^ 2 *
            (N.choose (k + 1) : ℝ)) + (-((N + 1 : ℕ) : ℝ)) ^ 2 =
          ∑ k ∈ range (N + 1), (2 * (k : ℝ) - (N : ℝ) - 1) ^ 2 * (N.choose k : ℝ) := by
        have hstep := sum_range_succ'
          (fun k => (2 * (k : ℝ) - (N : ℝ) - 1) ^ 2 * (N.choose k : ℝ)) (N + 1)
        have hlast : (2 * ((N + 1 : ℕ) : ℝ) - (N : ℝ) - 1) ^ 2 * (N.choose (N + 1) : ℝ) = 0 := by
          simp
        have hsucc := sum_range_succ
          (fun k => (2 * (k : ℝ) - (N : ℝ) - 1) ^ 2 * (N.choose k : ℝ)) (N + 1)
        rw [hlast, add_zero] at hsucc
        rw [← hsucc, hstep]
        simp only [Nat.cast_zero, mul_zero, zero_sub, Nat.choose_zero_right, Nat.cast_one, mul_one]
        push_cast
        ring
      rw [sum_add_distrib]
      linarith
    rw [hsplit]
    have hsimp : ∑ k ∈ range (N + 1), ((2 * (k : ℝ) - (N : ℝ) - 1) ^ 2 * (N.choose k : ℝ) +
          (2 * (k : ℝ) - (N : ℝ) + 1) ^ 2 * (N.choose k : ℝ)) =
        2 * (∑ k ∈ range (N + 1), (2 * (k : ℝ) - (N : ℝ)) ^ 2 * (N.choose k : ℝ)) +
        2 * (∑ k ∈ range (N + 1), (N.choose k : ℝ)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => by ring
    rw [hsimp, ih, hsum0]
    push_cast
    ring

/-- Upper bound on the dimension of `lowDegree ℝ (Fin n) (n / 2 - 1)` for `n ≥ 2`. -/
private theorem card_lowDegree_lt_half_le (n : ℕ) (hn : 2 ≤ n) :
    2 * #{S : Finset (Fin n) | #S ≤ n / 2 - 1} + n.choose (n / 2) ≤ 2 ^ n := by
  have hsum : #{S : Finset (Fin n) | #S ≤ n / 2 - 1} =
      ∑ k ∈ range (n / 2), n.choose k := by
    have hpart : (univ.filter fun S : Finset (Fin n) => #S ≤ n / 2 - 1) =
        (range (n / 2)).biUnion (fun k => (univ : Finset (Fin n)).powersetCard k) := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range, mem_powersetCard]
      exact ⟨fun h => ⟨#S, by omega, subset_univ S, rfl⟩, fun ⟨k, hk, _, hSk⟩ => by omega⟩
    rw [hpart, card_biUnion]
    · refine sum_congr rfl fun k _ => ?_
      rw [card_powersetCard, card_fin]
    · intro a _ b _ hab
      exact Finset.disjoint_left.2 fun S hSa hSb =>
        hab ((mem_powersetCard.1 hSa).2.symm.trans (mem_powersetCard.1 hSb).2)
  rw [hsum]
  have htotal : ∑ k ∈ range (n + 1), n.choose k = 2 ^ n := Nat.sum_range_choose n
  let A : Finset ℕ := range (n / 2)
  let B : Finset ℕ := (range (n / 2)).image (fun k => n - k)
  let C : Finset ℕ := {n / 2}
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hxB
    rw [mem_range] at hxA hk
    omega
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_singleton_right, mem_range]
    omega
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_singleton_right, mem_image]
    rintro ⟨k, hk, heq⟩
    rw [mem_range] at hk
    omega
  have hsub : A ∪ B ∪ C ⊆ range (n + 1) := by
    intro x hx
    simp only [mem_union, A, B, C, mem_range, mem_image, mem_singleton] at hx ⊢
    rcases hx with (h | ⟨k, hk, rfl⟩) | rfl <;> omega
  have hsum_B : ∑ k ∈ B, n.choose k = ∑ k ∈ A, n.choose k := by
    rw [sum_image (fun a ha b hb hab => by
      rw [Finset.mem_coe, mem_range] at ha hb; omega)]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    exact Nat.choose_symm (by omega)
  have hle : ∑ k ∈ A ∪ B ∪ C, n.choose k ≤ ∑ k ∈ range (n + 1), n.choose k :=
    sum_le_sum_of_subset hsub
  rw [sum_union (Finset.disjoint_union_left.2 ⟨hAC, hBC⟩), sum_union hAB, hsum_B,
    sum_singleton, htotal] at hle
  simp only [A] at hle
  omega

/-- **Corollary 1** (`cor:almost-all-functions`, quantitative finite-`n` form): for every `n ≥ 2`,
the fraction of Boolean functions `f : {0,1}ⁿ → {0,1}` with `deg_±(f) < ⌊n / 2⌋` is at most
`(n + 1)² / 2^n`. -/
theorem fraction_signDegree_lt_half_le (n : ℕ) (hn : 2 ≤ n) :
    (#{f : BooleanFunction n | signDegree f < n / 2} : ℝ) / (2 : ℝ) ^ (2 ^ n) ≤
      ((n : ℝ) + 1) ^ 2 / (2 : ℝ) ^ n := by
  set D := #{S : Finset (Fin n) | #S ≤ n / 2 - 1}
  set N := 2 ^ n
  have hle_deg : #{f : BooleanFunction n | signDegree f < n / 2} ≤
      #{f : BooleanFunction n | signDegree f ≤ n / 2 - 1} :=
    card_le_card fun f hf => mem_filter.2 ⟨mem_univ f, by have := (mem_filter.1 hf).2; omega⟩
  have hcount : (#{f : BooleanFunction n | signDegree f < n / 2} : ℝ) ≤
      ∑ k ∈ Iic D, (N.choose k : ℝ) := by
    exact_mod_cast hle_deg.trans (card_signDegree_le_le_sum_choose n (n / 2 - 1))
  have hmid_lb : (N : ℝ) ≤ ((n : ℝ) + 1) * (n.choose (n / 2) : ℝ) := by
    have h1 : 2 ^ n = ∑ r ∈ range (n + 1), n.choose r := (Nat.sum_range_choose n).symm
    have h2 : ∑ r ∈ range (n + 1), n.choose r ≤ ∑ _r ∈ range (n + 1), n.choose (n / 2) :=
      sum_le_sum fun r _ => Nat.choose_le_middle r n
    simp only [sum_const, card_range, smul_eq_mul] at h2
    exact_mod_cast h1.le.trans h2
  have hD_gap : (n.choose (n / 2) : ℝ) ≤ (N : ℝ) - 2 * (D : ℝ) := by
    have := card_lowDegree_lt_half_le n hn
    have hcast : 2 * (D : ℝ) + (n.choose (n / 2) : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
    linarith
  have hgap_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
    Nat.cast_pos.2 (Nat.choose_pos (Nat.div_le_self n 2))
  have hD_le_N : D ≤ N := by
    have := card_lowDegree_lt_half_le n hn
    omega
  have hcheb : (n.choose (n / 2) : ℝ) ^ 2 * (∑ k ∈ Iic D, (N.choose k : ℝ)) ≤
      (N : ℝ) * (2 : ℝ) ^ N := by
    rw [mul_sum]
    calc ∑ k ∈ Iic D, (n.choose (n / 2) : ℝ) ^ 2 * (N.choose k : ℝ)
        ≤ ∑ k ∈ Iic D, (2 * (k : ℝ) - (N : ℝ)) ^ 2 * (N.choose k : ℝ) := by
          refine sum_le_sum fun k hk => ?_
          have hkD : (k : ℝ) ≤ D := by exact_mod_cast Finset.mem_Iic.1 hk
          have hdiff : (n.choose (n / 2) : ℝ) ≤ (N : ℝ) - 2 * (k : ℝ) := by linarith
          have hsq : (n.choose (n / 2) : ℝ) ^ 2 ≤ (2 * (k : ℝ) - (N : ℝ)) ^ 2 := by
            nlinarith
          exact mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _)
      _ ≤ ∑ k ∈ range (N + 1), (2 * (k : ℝ) - (N : ℝ)) ^ 2 * (N.choose k : ℝ) := by
          refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ => by positivity)
          exact mem_range.2 (Nat.lt_succ_of_le ((Finset.mem_Iic.1 hk).trans hD_le_N))
      _ = (N : ℝ) * (2 : ℝ) ^ N := sum_two_mul_sub_sq_mul_choose N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hmid_sq : (N : ℝ) ^ 2 ≤ (((n : ℝ) + 1) * (n.choose (n / 2) : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hN_pos.le hmid_lb 2
  have hmain : (#{f : BooleanFunction n | signDegree f < n / 2} : ℝ) * (N : ℝ) ≤
      ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ N := by
    have hmul : (n.choose (n / 2) : ℝ) ^ 2 *
        (#{f : BooleanFunction n | signDegree f < n / 2} : ℝ) ≤ (N : ℝ) * (2 : ℝ) ^ N :=
      (mul_le_mul_of_nonneg_left hcount (sq_nonneg _)).trans hcheb
    nlinarith [sq_nonneg ((n : ℝ) + 1)]
  have hN_eq : (2 : ℝ) ^ n = (N : ℝ) := by simp [N]
  rw [hN_eq, div_le_div_iff₀ h2N_pos hN_pos]
  exact hmain

/-- **Corollary 1** (`cor:almost-all-functions`, asymptotic form): for every fixed `0 < ε < 1`,
as `n → ∞`, the fraction of total Boolean functions `f : {0,1}ⁿ → {0,1}` satisfying
`D(f) ≤ 5 * M_ε(f)` tends to `1`. -/
theorem almost_all_boolean_functions_satisfy_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Filter.Tendsto
      (fun n : ℕ =>
        (#{f : BooleanFunction n | complexity f ≤ 5 * maxApproxNdeg ε f} : ℝ) /
          (2 : ℝ) ^ (2 ^ n))
      Filter.atTop (nhds 1) := by
  have hgood : ∀ n : ℕ, 2 ≤ n →
      1 - ((n : ℝ) + 1) ^ 2 / (2 : ℝ) ^ n ≤
        (#{f : BooleanFunction n | complexity f ≤ 5 * maxApproxNdeg ε f} : ℝ) /
          (2 : ℝ) ^ (2 ^ n) := by
    intro n hn
    have hsub : (univ.filter fun f : BooleanFunction n => n / 2 ≤ signDegree f) ⊆
        (univ.filter fun f : BooleanFunction n => complexity f ≤ 5 * maxApproxNdeg ε f) := by
      intro f hf
      have hsd : n / 2 ≤ signDegree f := (mem_filter.1 hf).2
      have hM := signDegree_le_two_mul_maxApproxNdeg hε0 hε1 f
      have hD : complexity f ≤ n := by
        simpa [Fintype.card_fin] using complexity_le_card f
      have hM1 : 1 ≤ maxApproxNdeg ε f := by omega
      exact mem_filter.2 ⟨mem_univ f, by omega⟩
    have hcard_total : #(univ : Finset (BooleanFunction n)) = 2 ^ (2 ^ n) := by
      simp [BooleanFunction, BitString]
    have hcompl : #{f : BooleanFunction n | n / 2 ≤ signDegree f} +
        #{f : BooleanFunction n | signDegree f < n / 2} = 2 ^ (2 ^ n) := by
      have hdisj : Disjoint (univ.filter fun f : BooleanFunction n => n / 2 ≤ signDegree f)
          (univ.filter fun f : BooleanFunction n => signDegree f < n / 2) := by
        rw [Finset.disjoint_left]
        intro f hf1 hf2
        have h1 := (mem_filter.1 hf1).2
        have h2 := (mem_filter.1 hf2).2
        omega
      have hunion : (univ.filter fun f : BooleanFunction n => n / 2 ≤ signDegree f) ∪
          (univ.filter fun f : BooleanFunction n => signDegree f < n / 2) = univ := by
        ext f
        simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
        omega
      rw [← card_union_of_disjoint hdisj, hunion, hcard_total]
    have hle_good : #{f : BooleanFunction n | n / 2 ≤ signDegree f} ≤
        #{f : BooleanFunction n | complexity f ≤ 5 * maxApproxNdeg ε f} := card_le_card hsub
    have hbad := fraction_signDegree_lt_half_le n hn
    have h2N : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n) := by positivity
    have hcomplR : (#{f : BooleanFunction n | n / 2 ≤ signDegree f} : ℝ) +
        (#{f : BooleanFunction n | signDegree f < n / 2} : ℝ) = (2 : ℝ) ^ (2 ^ n) := by
      exact_mod_cast hcompl
    have hge : 1 - (#{f : BooleanFunction n | signDegree f < n / 2} : ℝ) / (2 : ℝ) ^ (2 ^ n) ≤
        (#{f : BooleanFunction n | complexity f ≤ 5 * maxApproxNdeg ε f} : ℝ) /
          (2 : ℝ) ^ (2 ^ n) := by
      have hcast : (#{f : BooleanFunction n | n / 2 ≤ signDegree f} : ℝ) ≤
          (#{f : BooleanFunction n | complexity f ≤ 5 * maxApproxNdeg ε f} : ℝ) := by
        exact_mod_cast hle_good
      rw [sub_div' h2N.ne', div_le_div_iff_of_pos_right h2N]
      linarith
    linarith
  have hle1 : ∀ n : ℕ,
      (#{f : BooleanFunction n | complexity f ≤ 5 * maxApproxNdeg ε f} : ℝ) /
        (2 : ℝ) ^ (2 ^ n) ≤ 1 := by
    intro n
    have h2N : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n) := by positivity
    rw [div_le_one h2N]
    have hcard : #{f : BooleanFunction n | complexity f ≤ 5 * maxApproxNdeg ε f} ≤ 2 ^ (2 ^ n) := by
      calc #{f : BooleanFunction n | complexity f ≤ 5 * maxApproxNdeg ε f}
          ≤ #(univ : Finset (BooleanFunction n)) := card_le_card (subset_univ _)
        _ = 2 ^ (2 ^ n) := by simp [BooleanFunction, BitString]
    exact_mod_cast hcard
  have htail : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2 / (2 : ℝ) ^ n)
      Filter.atTop (nhds 0) := by
    have hbound : ∀ n : ℕ, 10 ≤ n → ((n : ℝ) + 1) ^ 2 / (2 : ℝ) ^ n ≤ 24 / (n : ℝ) := by
      intro n hn
      have hbin : (n.choose 3 : ℝ) ≤ (2 : ℝ) ^ n := by
        have h1 : n.choose 3 ≤ ∑ k ∈ range (n + 1), n.choose k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))
        rw [Nat.sum_range_choose] at h1
        exact_mod_cast h1
      have hch3 : (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
        have hnat : n.choose 3 * 6 = n * (n - 1) * (n - 2) := by
          have := Nat.descFactorial_eq_factorial_mul_choose n 3
          simp [Nat.descFactorial_succ, Nat.factorial] at this
          linarith
        have hR : (n.choose 3 : ℝ) * 6 = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
          have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ n by omega)
          have h2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
            simpa using Nat.cast_sub (R := ℝ) (show 2 ≤ n by omega)
          have hcast := congrArg (Nat.cast (R := ℝ)) hnat
          push_cast [h1, h2] at hcast
          linarith
        linarith
      have hnR : (10 : ℝ) ≤ n := by exact_mod_cast hn
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hdiv : Filter.Tendsto (fun n : ℕ => (24 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv ?_ ?_
    · exact Filter.Eventually.of_forall fun n => by positivity
    · exact Filter.eventually_atTop.2 ⟨10, hbound⟩
  have h1 : Filter.Tendsto (fun n : ℕ => 1 - ((n : ℝ) + 1) ^ 2 / (2 : ℝ) ^ n)
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub htail
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds
    (Filter.eventually_atTop.2 ⟨2, hgood⟩) (Filter.Eventually.of_forall hle1)

/-! ### Relation with approximate rational degree (Section 3.2) -/

/-- **Section 3.2 Lemma**: for every Boolean function `f` and `0 ≤ ε ≤ 1`,
`rdeg_ε(f) ≤ 2 * max(N_ε(f), N_ε(¬f))`. -/
theorem approxRationalDeg_le_two_mul_maxApproxNdeg {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {n : ℕ} (f : BooleanFunction n) :
    approxRationalDeg ε f ≤ 2 * maxApproxNdeg ε f := by
  obtain ⟨p, hp_deg, hp0, hp1⟩ := exists_mem_lowDegree_approxNdeg hε0 f
  obtain ⟨q, hq_deg, hq0, hq1⟩ := exists_mem_lowDegree_approxNdeg hε0 (negBool f)
  have hp_le : p ∈ lowDegree ℝ (Fin n) (maxApproxNdeg ε f) :=
    lowDegree_mono (le_max_left _ _) hp_deg
  have hq_le : q ∈ lowDegree ℝ (Fin n) (maxApproxNdeg ε f) :=
    lowDegree_mono (le_max_right _ _) hq_deg
  set P : BitString n → ℝ := p ^ 2
  set Q : BitString n → ℝ := p ^ 2 + q ^ 2
  have hP_deg : P ∈ lowDegree ℝ (Fin n) (2 * maxApproxNdeg ε f) := pow_mem_lowDegree hp_le 2
  have hQ_deg : Q ∈ lowDegree ℝ (Fin n) (2 * maxApproxNdeg ε f) :=
    Submodule.add_mem _ (pow_mem_lowDegree hp_le 2) (pow_mem_lowDegree hq_le 2)
  have hQ_pos : ∀ x, 1 ≤ Q x := by
    intro x
    cases hx : f x with
    | false =>
      have hq_ge : 1 ≤ |q x| := hq1 x (by simp [negBool_apply, hx])
      have hq_sq : 1 ≤ q x ^ 2 := by nlinarith [sq_abs (q x)]
      simp only [Q, Pi.add_apply, Pi.pow_apply]
      nlinarith [sq_nonneg (p x)]
    | true =>
      have hp_ge : 1 ≤ |p x| := hp1 x hx
      have hp_sq : 1 ≤ p x ^ 2 := by nlinarith [sq_abs (p x)]
      simp only [Q, Pi.add_apply, Pi.pow_apply]
      nlinarith [sq_nonneg (q x)]
  refine approxRationalDeg_le_of_mem_lowDegree hP_deg hQ_deg
    ⟨fun x => (lt_of_lt_of_le zero_lt_one (hQ_pos x)).ne', fun x => ?_⟩
  have hεsq : ε ^ 2 ≤ ε := by nlinarith
  have hQx : 0 < Q x := lt_of_lt_of_le zero_lt_one (hQ_pos x)
  cases hx : f x with
  | false =>
    have hp_sq : p x ^ 2 ≤ ε ^ 2 := by nlinarith [sq_abs (p x), abs_nonneg (p x), hp0 x hx]
    simp only [bitVal_false, zero_sub, abs_neg, P, Pi.pow_apply]
    rw [abs_of_nonneg (div_nonneg (sq_nonneg (p x)) hQx.le)]
    calc p x ^ 2 / Q x ≤ p x ^ 2 / 1 :=
          div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_one (hQ_pos x)
      _ = p x ^ 2 := div_one _
      _ ≤ ε := hp_sq.trans hεsq
  | true =>
    have hq_sq : q x ^ 2 ≤ ε ^ 2 := by
      nlinarith [sq_abs (q x), abs_nonneg (q x), hq0 x (by simp [negBool_apply, hx])]
    have hQx' : p x ^ 2 + q x ^ 2 ≠ 0 := hQx.ne'
    have hsub : 1 - P x / Q x = q x ^ 2 / Q x := by
      simp only [P, Q, Pi.add_apply, Pi.pow_apply]
      field_simp [hQx']
      ring
    rw [bitVal_true, hsub, abs_of_nonneg (div_nonneg (sq_nonneg (q x)) hQx.le)]
    calc q x ^ 2 / Q x ≤ q x ^ 2 / 1 :=
          div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_one (hQ_pos x)
      _ = q x ^ 2 := div_one _
      _ ≤ ε := hq_sq.trans hεsq

end Papers.arxiv_2605_23336
