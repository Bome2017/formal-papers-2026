module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjan Cornelissen, Nikhil S. Mande, Nithish
   Raja, "Subcube Stifling", arXiv:2607.04850, https://arxiv.org/abs/2607.04850. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2607_04850.Defs
public import TauCeti.InformationTheory.Coding.EuclideanDual

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# Random Functions, Binary Entropy, and Random Binary Linear Codes

This module formalizes Section 4 and Appendix A of Arjan Cornelissen, Nikhil S. Mande, and
Nithish Raja, *Subcube Stifling* (`arXiv:2607.04850`):

## Main definitions

* `Papers.arxiv_2607_04850.uniformProb`: uniform probability of a predicate on
  `BooleanFunction n`.
* `Papers.arxiv_2607_04850.binaryEntropy`: binary entropy
  `H₂(x) = -x log₂ x - (1 - x) log₂(1 - x)`.

## Main results

* `Papers.arxiv_2607_04850.prob_subcubeStiflingNumber_ge_le`,
  `Papers.arxiv_2607_04850.claim_4_1_literal_counterexample`,
  `Papers.arxiv_2607_04850.tendsto_prob_subcubeStiflingNumber_mem_pair`: Claim 4.1
  (`claim:subcube_stifling_of_random_func`), including a standard-Lean-axioms disproof of the
  literal set `{⌈log₂ n⌉ - 1, ⌊log₂ n⌋}` at `n = 2^m + 1` and the sharp repaired theorem
  `μ(f) ∈ {⌊log₂ n⌋ - 1, ⌊log₂ n⌋}` w.h.p.
* `Papers.arxiv_2607_04850.sum_choose_le_rpow_binaryEntropy`: Fact A.1 (`fact: binom`).
* `Papers.arxiv_2607_04850.exists_linearCode_linear_dist_and_dualDist`: Theorem 2.17
  (`thm: dim random`, Breuckmann–Eberhardt 2021, Theorem 18), proved in Appendix A.
-/

public section

open scoped NNReal

namespace Papers.arxiv_2607_04850

open Cslib Cslib.BitString Finset

/-! ### Section 4: Subcube stifling number of a uniformly random Boolean function (Claim 4.1) -/

/-- Uniform probability of a decidable predicate on `BooleanFunction n`. -/
noncomputable def uniformProb {n : ℕ} (P : BooleanFunction n → Prop) [DecidablePred P] : ℝ :=
  (#(Finset.univ.filter P) : ℝ) / (Fintype.card (BooleanFunction n) : ℝ)

private theorem card_subtype_ne {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
  rw [Fintype.card_subtype]
  have h : (Finset.univ.filter fun x : α => x ≠ a) = Finset.univ.erase a := by
    ext x; simp
  rw [h, card_erase_of_mem (mem_univ a), card_univ]

private def splitBitStringEquiv {n : ℕ} (S : Finset (Fin n)) :
    BitString n ≃ (S → Bool) × ((Sᶜ : Finset (Fin n)) → Bool) where
  toFun x := (fun i => x i.1, fun j => x j.1)
  invFun p := patchString S p.1 p.2
  left_inv x := by
    funext i
    by_cases hi : i ∈ S
    · exact patchString_of_mem hi
    · exact patchString_of_notMem hi
  right_inv p := Prod.ext
    (funext fun i => patchString_of_mem i.2)
    (funext fun j => patchString_of_notMem (Finset.mem_compl.mp j.2))

private def sliceBooleanFunEquiv {n : ℕ} (S : Finset (Fin n)) :
    BooleanFunction n ≃ (((Sᶜ : Finset (Fin n)) → Bool) → ((S → Bool) → Bool)) where
  toFun f c y := restrictOutside f S c y
  invFun g x := g (fun j => x j.1) (fun i => x i.1)
  left_inv f := by
    funext x
    simp only [restrictOutside_apply]
    exact congrArg f ((splitBitStringEquiv S).left_inv x)
  right_inv g := by
    funext c y
    simp only [restrictOutside_apply]
    have h1 : (fun j : (Sᶜ : Finset (Fin n)) => patchString S y c j.1) = c :=
      funext fun j => patchString_of_notMem (Finset.mem_compl.mp j.2)
    have h2 : (fun i : S => patchString S y c i.1) = y :=
      funext fun i => patchString_of_mem i.2
    rw [h1, h2]

private theorem card_filter_restrictOutside_eq {n : ℕ} (S : Finset (Fin n))
    (b : S → Bool) (c : (Sᶜ : Finset (Fin n)) → Bool) :
    (#(Finset.univ.filter fun f : BooleanFunction n =>
        restrictOutside f S c = pointIndicator S b) : ℝ) /
      (Fintype.card (BooleanFunction n) : ℝ) = ((2 : ℝ) ^ (2 ^ #S))⁻¹ := by
  let A := ((Sᶜ : Finset (Fin n)) → Bool)
  let B := ((S → Bool) → Bool)
  have hcardB : Fintype.card B = 2 ^ (2 ^ #S) := by
    simp [B]
  have hcardA : Fintype.card A = 2 ^ (n - #S) := by
    simp [A]
  have hcard_total : Fintype.card (BooleanFunction n) = Fintype.card B ^ Fintype.card A := by
    rw [Fintype.card_congr (sliceBooleanFunEquiv S), Fintype.card_fun]
  have hbij : #(Finset.univ.filter fun f : BooleanFunction n =>
      restrictOutside f S c = pointIndicator S b) =
      #(Finset.univ.filter fun g : A → B => g c = pointIndicator S b) := by
    refine Finset.card_bij (fun f _ => sliceBooleanFunEquiv S f) ?_ ?_ ?_
    · intro f hf
      simp only [mem_filter, mem_univ, true_and] at hf ⊢
      exact hf
    · intro f₁ _ f₂ _ h; exact (sliceBooleanFunEquiv S).injective h
    · intro g hg
      simp only [mem_filter, mem_univ, true_and] at hg
      refine ⟨(sliceBooleanFunEquiv S).symm g, ?_, (sliceBooleanFunEquiv S).apply_symm_apply g⟩
      simp only [mem_filter, mem_univ, true_and]
      have := congrFun ((sliceBooleanFunEquiv S).apply_symm_apply g) c
      exact this.trans hg
  have hcard_fix : #(Finset.univ.filter fun g : A → B => g c = pointIndicator S b) =
      Fintype.card B ^ (Fintype.card A - 1) := by
    let e : {g : A → B // g c = pointIndicator S b} ≃ ({a : A // a ≠ c} → B) :=
      { toFun := fun g a => g.1 a.1
        invFun := fun h => ⟨fun a => if ha : a = c then pointIndicator S b else h ⟨a, ha⟩, by simp⟩
        left_inv := fun g => Subtype.ext <| funext fun a => by
          by_cases ha : a = c
          · subst ha; simp [g.2]
          · simp [ha]
        right_inv := fun h => funext fun a => by simp [a.2] }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, card_subtype_ne]
  have hA_pos : 1 ≤ Fintype.card A := by
    rw [hcardA]; exact Nat.one_le_pow _ 2 (by norm_num)
  rw [hbij, hcard_fix, hcard_total]
  have hsplit : (Fintype.card B : ℝ) ^ Fintype.card A =
      (Fintype.card B : ℝ) ^ (Fintype.card A - 1) * (Fintype.card B : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hA_pos]
  have hB_pos : (0 : ℝ) < Fintype.card B := by rw [hcardB]; positivity
  push_cast
  rw [hsplit, ← div_div, div_self (pow_ne_zero _ hB_pos.ne'), one_div, hcardB]
  push_cast; rfl

private theorem card_filter_forall_restrictOutside_ne {n : ℕ} (S : Finset (Fin n)) (b : S → Bool) :
    (#(Finset.univ.filter fun f : BooleanFunction n =>
        ∀ c : (Sᶜ : Finset (Fin n)) → Bool, restrictOutside f S c ≠ pointIndicator S b) : ℝ) /
      (Fintype.card (BooleanFunction n) : ℝ) =
      (1 - ((2 : ℝ) ^ (2 ^ #S))⁻¹) ^ (2 ^ (n - #S)) := by
  let A := ((Sᶜ : Finset (Fin n)) → Bool)
  let B := ((S → Bool) → Bool)
  have hcardB : Fintype.card B = 2 ^ (2 ^ #S) := by
    simp [B]
  have hcardA : Fintype.card A = 2 ^ (n - #S) := by
    simp [A]
  have hcard_total : Fintype.card (BooleanFunction n) = Fintype.card B ^ Fintype.card A := by
    rw [Fintype.card_congr (sliceBooleanFunEquiv S), Fintype.card_fun]
  have hbij : #(Finset.univ.filter fun f : BooleanFunction n =>
      ∀ c : A, restrictOutside f S c ≠ pointIndicator S b) =
      #(Finset.univ.filter fun g : A → B => ∀ c : A, g c ≠ pointIndicator S b) := by
    refine Finset.card_bij (fun f _ => sliceBooleanFunEquiv S f) ?_ ?_ ?_
    · intro f hf
      simp only [mem_filter, mem_univ, true_and] at hf ⊢
      exact hf
    · intro f₁ _ f₂ _ h; exact (sliceBooleanFunEquiv S).injective h
    · intro g hg
      simp only [mem_filter, mem_univ, true_and] at hg
      refine ⟨(sliceBooleanFunEquiv S).symm g, ?_, (sliceBooleanFunEquiv S).apply_symm_apply g⟩
      simp only [mem_filter, mem_univ, true_and]
      intro c
      have := congrFun ((sliceBooleanFunEquiv S).apply_symm_apply g) c
      change (sliceBooleanFunEquiv S) ((sliceBooleanFunEquiv S).symm g) c ≠ pointIndicator S b
      rw [this]; exact hg c
  have hcard_avoid : #(Finset.univ.filter fun g : A → B => ∀ c : A, g c ≠ pointIndicator S b) =
      (Fintype.card B - 1) ^ Fintype.card A := by
    let e : {g : A → B // ∀ c : A, g c ≠ pointIndicator S b} ≃
        (A → {h : B // h ≠ pointIndicator S b}) :=
      { toFun := fun g c => ⟨g.1 c, g.2 c⟩
        invFun := fun k => ⟨fun c => (k c).1, fun c => (k c).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, card_subtype_ne]
  have hB1 : 1 ≤ Fintype.card B := by
    rw [hcardB]; exact Nat.one_le_pow _ 2 (by norm_num)
  have hB_pos : (0 : ℝ) < Fintype.card B := Nat.cast_pos.mpr hB1
  rw [hbij, hcard_avoid, hcard_total]
  push_cast
  rw [← div_pow, Nat.cast_sub hB1, Nat.cast_one, sub_div, div_self hB_pos.ne', one_div,
    hcardB, hcardA]
  push_cast; rfl

/-- Markov upper bound from Claim 4.1 (`arxiv-v1.tex:491`): for every `n ≥ 1` and `1 ≤ k ≤ n`,
`Pr_f[μ(f) ≥ k] ≤ 2^{n - k - 2^k}`. -/
theorem prob_subcubeStiflingNumber_ge_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    uniformProb (fun f : BooleanFunction n => k ≤ subcubeStiflingNumber f) ≤
      (2 : ℝ) ^ ((n : ℤ) - (k : ℤ) - (2 ^ k : ℤ)) := by
  let Nk : BooleanFunction n → ℕ := fun f =>
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ∑ b : S → Bool,
        ∑ c : (Sᶜ : Finset (Fin n)) → Bool,
          if restrictOutside f S c = pointIndicator S b then 1 else 0
  have hge_Nk : ∀ f : BooleanFunction n, k ≤ subcubeStiflingNumber f →
      n.choose k * 2 ^ k ≤ Nk f := by
    intro f hf
    have hstif : IsSubcubeStifled f k := isSubcubeStifled_of_pos_le_subcubeStiflingNumber hk1 hf
    calc n.choose k * 2 ^ k
        = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∑ _b : S → Bool, 1 := by
          have hinner : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              (∑ _b : S → Bool, (1 : ℕ)) = 2 ^ k := fun S hS => by
            simp [(mem_powersetCard.mp hS).2]
          rw [sum_congr rfl hinner, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
            smul_eq_mul]
      _ ≤ Nk f := by
          refine sum_le_sum fun S hS => ?_
          have hSc : #S = k := (mem_powersetCard.mp hS).2
          refine sum_le_sum fun b _ => ?_
          obtain ⟨c, hc⟩ := hstif S hSc.le b
          calc (1 : ℕ) = if restrictOutside f S c = pointIndicator S b then 1 else 0 := by
                simp [hc]
            _ ≤ ∑ c' : (Sᶜ : Finset (Fin n)) → Bool,
                  if restrictOutside f S c' = pointIndicator S b then 1 else 0 :=
                single_le_sum (f := fun c' : (Sᶜ : Finset (Fin n)) → Bool =>
                  if restrictOutside f S c' = pointIndicator S b then 1 else 0)
                  (fun _ _ => Nat.zero_le _) (mem_univ c)
  have hsum_Nk : (∑ f : BooleanFunction n, (Nk f : ℝ)) /
      (Fintype.card (BooleanFunction n) : ℝ) =
      (n.choose k : ℝ) * (2 : ℝ) ^ ((n : ℤ) - (2 ^ k : ℤ)) := by
    simp only [Nk, Nat.cast_sum]
    rw [sum_comm]
    have h1 : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (∑ f : BooleanFunction n,
          ∑ b : S → Bool, ∑ c : (Sᶜ : Finset (Fin n)) → Bool,
            ((if restrictOutside f S c = pointIndicator S b then (1 : ℕ) else 0 : ℕ) : ℝ)) /
          (Fintype.card (BooleanFunction n) : ℝ) =
        (2 : ℝ) ^ ((n : ℤ) - (2 ^ k : ℤ)) := by
      intro S hS
      have hSc : #S = k := (mem_powersetCard.mp hS).2
      rw [sum_comm]
      have h2 : ∀ b : S → Bool,
          (∑ f : BooleanFunction n, ∑ c : (Sᶜ : Finset (Fin n)) → Bool,
            ((if restrictOutside f S c = pointIndicator S b then (1 : ℕ) else 0 : ℕ) : ℝ)) /
            (Fintype.card (BooleanFunction n) : ℝ) =
          (2 : ℝ) ^ (n - k) * ((2 : ℝ) ^ (2 ^ k))⁻¹ := by
        intro b
        rw [sum_comm, sum_div]
        have h3 : ∀ c : (Sᶜ : Finset (Fin n)) → Bool,
            (∑ f : BooleanFunction n,
              ((if restrictOutside f S c = pointIndicator S b then (1 : ℕ) else 0 : ℕ) : ℝ)) /
              (Fintype.card (BooleanFunction n) : ℝ) = ((2 : ℝ) ^ (2 ^ k))⁻¹ := by
          intro c
          have hsum_f : (∑ f : BooleanFunction n,
              ((if restrictOutside f S c = pointIndicator S b then (1 : ℕ) else 0 : ℕ) : ℝ)) =
              (#(Finset.univ.filter fun f : BooleanFunction n =>
                restrictOutside f S c = pointIndicator S b) : ℝ) := by
            rw [Finset.card_filter, Nat.cast_sum]
          rw [hsum_f, card_filter_restrictOutside_eq S b c, hSc]
        simp_rw [h3, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
          Finset.card_compl, Fintype.card_fin, hSc, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [sum_div]
      simp_rw [h2, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
        hSc, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← pow_add,
        Nat.add_sub_of_le hkn]
      rw [zpow_sub₀ two_ne_zero, zpow_natCast, div_eq_mul_inv]
      rfl
    rw [sum_div, sum_congr rfl h1, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hmarkov : (n.choose k : ℝ) * (2 : ℝ) ^ k *
      uniformProb (fun f : BooleanFunction n => k ≤ subcubeStiflingNumber f) ≤
      (∑ f : BooleanFunction n, (Nk f : ℝ)) / (Fintype.card (BooleanFunction n) : ℝ) := by
    dsimp [uniformProb]
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    have hnat : n.choose k * 2 ^ k *
        #(Finset.univ.filter fun f : BooleanFunction n => k ≤ subcubeStiflingNumber f) ≤
        ∑ f : BooleanFunction n, Nk f := by
      calc n.choose k * 2 ^ k *
            #(Finset.univ.filter fun f : BooleanFunction n => k ≤ subcubeStiflingNumber f)
          = ∑ _f ∈ Finset.univ.filter (fun f : BooleanFunction n => k ≤ subcubeStiflingNumber f),
              n.choose k * 2 ^ k := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ f ∈ Finset.univ.filter (fun f : BooleanFunction n => k ≤ subcubeStiflingNumber f),
              Nk f := sum_le_sum fun f hf => hge_Nk f (mem_filter.mp hf).2
        _ ≤ ∑ f : BooleanFunction n, Nk f :=
            sum_le_sum_of_subset (subset_univ _)
    exact_mod_cast hnat
  rw [hsum_Nk] at hmarkov
  have hpos : (0 : ℝ) < (n.choose k : ℝ) * (2 : ℝ) ^ k :=
    mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hkn)) (by positivity)
  have hdiv : ((n.choose k : ℝ) * (2 : ℝ) ^ ((n : ℤ) - (2 ^ k : ℤ))) /
      ((n.choose k : ℝ) * (2 : ℝ) ^ k) =
      (2 : ℝ) ^ ((n : ℤ) - (k : ℤ) - (2 ^ k : ℤ)) := by
    have hch : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
    rw [mul_div_mul_left _ _ hch, ← zpow_natCast (2 : ℝ) k, ← zpow_sub₀ two_ne_zero]
    congr 1; omega
  exact (le_div_iff₀' hpos).mpr hmarkov |>.trans_eq hdiv

/-- **Counterexample to the literal range of Claim 4.1 (`arxiv-v1.tex:455–460`)**:
the paper states that w.h.p. `μ(f) ∈ {⌈log₂ n⌉ - 1, ⌊log₂ n⌋}`. However, for every `m ≥ 2` and
`n = 2^m + 1`, we have `⌈log₂ n⌉ - 1 = m = ⌊log₂ n⌋`, while the probability that `μ(f) = m` is at
most `2^{1 - m} → 0`. -/
theorem claim_4_1_literal_counterexample {m : ℕ} (hm : 2 ≤ m) :
    let n := 2 ^ m + 1
    Nat.clog 2 n - 1 = m ∧ Nat.log 2 n = m ∧
      uniformProb (fun f : BooleanFunction n =>
        subcubeStiflingNumber f = Nat.clog 2 n - 1 ∨
        subcubeStiflingNumber f = Nat.log 2 n) ≤ (2 : ℝ) ^ (1 - (m : ℤ)) := by
  intro n
  have hlog : Nat.log 2 n = m := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · dsimp [n]; omega
    · dsimp [n]
      have h2m : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ]; omega
  have hclog : Nat.clog 2 n = m + 1 := by
    apply le_antisymm
    · rw [Nat.clog_le_iff_le_pow (by norm_num)]
      dsimp [n]
      have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
      rw [pow_succ]; omega
    · by_contra hlt
      have hle : Nat.clog 2 n ≤ m := by omega
      have := (Nat.clog_le_iff_le_pow (by norm_num)).mp hle
      dsimp [n] at this; omega
  refine ⟨by omega, hlog, ?_⟩
  have hmn : m ≤ n := by
    have : m < 2 ^ m := Nat.lt_two_pow_self
    dsimp [n]; omega
  have hsub : uniformProb (fun f : BooleanFunction n =>
        subcubeStiflingNumber f = Nat.clog 2 n - 1 ∨
        subcubeStiflingNumber f = Nat.log 2 n) ≤
      uniformProb (fun f : BooleanFunction n => m ≤ subcubeStiflingNumber f) := by
    dsimp [uniformProb]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_le_card fun f hf => by
      simp only [mem_filter, mem_univ, true_and] at hf ⊢
      omega
  refine hsub.trans ((prob_subcubeStiflingNumber_ge_le (by omega) hmn).trans ?_)
  have hexp : (n : ℤ) - (m : ℤ) - (2 ^ m : ℤ) = 1 - (m : ℤ) := by
    dsimp [n]; ring
  rw [hexp]

/-- Union bound for the lower tail of `μ(f)` (`arxiv-v1.tex:475`): for every `k < n`,
`Pr_f[μ(f) < k] ≤ ∑_{s=0}^k C(n, s) 2^s exp(-2^{n - s - 2^s})`. -/
theorem prob_subcubeStiflingNumber_lt_le {n k : ℕ} (hkn : k < n) :
    uniformProb (fun f : BooleanFunction n => subcubeStiflingNumber f < k) ≤
      ∑ s ∈ range (k + 1), (n.choose s : ℝ) * (2 : ℝ) ^ s *
        Real.exp (-((2 : ℝ) ^ ((n : ℤ) - (s : ℤ) - (2 ^ s : ℤ)))) := by
  let bad : Finset (BooleanFunction n) :=
    Finset.univ.filter fun f => subcubeStiflingNumber f < k
  let idx := (Finset.univ : Finset (Finset (Fin n))).filter (fun S => #S ≤ k)
  have hbad_sub : bad ⊆ idx.biUnion fun S =>
      (Finset.univ : Finset (S → Bool)).biUnion fun b =>
        Finset.univ.filter fun f : BooleanFunction n =>
          ∀ c : (Sᶜ : Finset (Fin n)) → Bool, restrictOutside f S c ≠ pointIndicator S b := by
    intro f hf
    have hlt : subcubeStiflingNumber f < k := (mem_filter.mp hf).2
    have hnot : ¬ IsSubcubeStifled f k := fun h => by
      have := le_subcubeStiflingNumber_of_isSubcubeStifled hkn.le h
      omega
    change ¬ ∀ S : Finset (Fin n), #S ≤ k → ∀ b : S → Bool,
      ∃ c : (Sᶜ : Finset (Fin n)) → Bool, restrictOutside f S c = pointIndicator S b at hnot
    push Not at hnot
    obtain ⟨S, hSk, b, hb⟩ := hnot
    simp only [mem_biUnion, idx, mem_filter, mem_univ, true_and]
    exact ⟨S, hSk, b, hb⟩
  have hcard_le : (#bad : ℝ) ≤
      ∑ S ∈ idx, ∑ b : S → Bool,
        (#(Finset.univ.filter fun f : BooleanFunction n =>
          ∀ c : (Sᶜ : Finset (Fin n)) → Bool,
            restrictOutside f S c ≠ pointIndicator S b) : ℝ) := by
    have hnat : #bad ≤ ∑ S ∈ idx, ∑ b : S → Bool,
        #(Finset.univ.filter fun f : BooleanFunction n =>
          ∀ c : (Sᶜ : Finset (Fin n)) → Bool, restrictOutside f S c ≠ pointIndicator S b) := by
      refine (Finset.card_le_card hbad_sub).trans (card_biUnion_le.trans ?_)
      exact sum_le_sum fun S _ => card_biUnion_le
    exact_mod_cast hnat
  have hprob_le : uniformProb (fun f : BooleanFunction n => subcubeStiflingNumber f < k) ≤
      ∑ S ∈ idx, (2 : ℝ) ^ #S * Real.exp (-((2 : ℝ) ^ ((n : ℤ) - (#S : ℤ) - (2 ^ #S : ℤ)))) := by
    dsimp [uniformProb]
    refine (div_le_div_of_nonneg_right hcard_le (Nat.cast_nonneg _)).trans ?_
    rw [sum_div]
    refine sum_le_sum fun S hS => ?_
    have hSk : #S ≤ k := (mem_filter.mp hS).2
    rw [sum_div]
    have hterm : ∀ b : S → Bool,
        (#(Finset.univ.filter fun f : BooleanFunction n =>
          ∀ c : (Sᶜ : Finset (Fin n)) → Bool,
            restrictOutside f S c ≠ pointIndicator S b) : ℝ) /
          (Fintype.card (BooleanFunction n) : ℝ) ≤
        Real.exp (-((2 : ℝ) ^ ((n : ℤ) - (#S : ℤ) - (2 ^ #S : ℤ)))) := by
      intro b
      rw [card_filter_forall_restrictOutside_ne S b]
      have h1 : 1 - ((2 : ℝ) ^ (2 ^ #S))⁻¹ ≤ Real.exp (-((2 : ℝ) ^ (2 ^ #S))⁻¹) := by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-((2 : ℝ) ^ (2 ^ #S))⁻¹)
      have hnn : 0 ≤ 1 - ((2 : ℝ) ^ (2 ^ #S))⁻¹ := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (2 ^ #S) := one_le_pow₀ (by norm_num)
        have : ((2 : ℝ) ^ (2 ^ #S))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
        linarith
      calc (1 - ((2 : ℝ) ^ (2 ^ #S))⁻¹) ^ (2 ^ (n - #S))
          ≤ (Real.exp (-((2 : ℝ) ^ (2 ^ #S))⁻¹)) ^ (2 ^ (n - #S)) :=
            pow_le_pow_left₀ hnn h1 _
        _ = Real.exp ((2 ^ (n - #S) : ℕ) * (-((2 : ℝ) ^ (2 ^ #S))⁻¹)) := by
            rw [← Real.exp_nat_mul]
        _ = Real.exp (-((2 : ℝ) ^ ((n : ℤ) - (#S : ℤ) - (2 ^ #S : ℤ)))) := by
            congr 1
            have hSn : #S ≤ n := by omega
            have hcast : ((2 ^ (n - #S) : ℕ) : ℝ) = (2 : ℝ) ^ ((n : ℤ) - (#S : ℤ)) := by
              rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, Nat.cast_sub hSn]
            rw [mul_neg, hcast, ← zpow_natCast (2 : ℝ) (2 ^ #S), ← zpow_neg,
              ← zpow_add₀ two_ne_zero]
            congr 1
    calc ∑ b : S → Bool, _ ≤ ∑ _b : S → Bool,
            Real.exp (-((2 : ℝ) ^ ((n : ℤ) - (#S : ℤ) - (2 ^ #S : ℤ)))) :=
          sum_le_sum fun b _ => hterm b
      _ = (2 : ℝ) ^ #S * Real.exp (-((2 : ℝ) ^ ((n : ℤ) - (#S : ℤ) - (2 ^ #S : ℤ)))) := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  refine hprob_le.trans_eq ?_
  have hpart : idx = (range (k + 1)).biUnion fun s =>
      (Finset.univ : Finset (Fin n)).powersetCard s := by
    ext S
    simp only [idx, mem_filter, mem_univ, true_and, mem_biUnion, mem_range, mem_powersetCard,
      subset_univ]
    exact ⟨fun h => ⟨#S, Nat.lt_succ_of_le h, rfl⟩, fun ⟨s, hs, hEq⟩ => hEq ▸ Nat.lt_succ_iff.mp hs⟩
  have hdisj : (range (k + 1) : Set ℕ).PairwiseDisjoint
      (fun s => (Finset.univ : Finset (Fin n)).powersetCard s) := by
    intro s₁ _ s₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro S h1 h2
    exact hne ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)
  rw [hpart, sum_biUnion hdisj]
  refine sum_congr rfl fun s _ => ?_
  calc ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        (2 : ℝ) ^ #S * Real.exp (-((2 : ℝ) ^ ((n : ℤ) - (#S : ℤ) - (2 ^ #S : ℤ))))
      = ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          (2 : ℝ) ^ s * Real.exp (-((2 : ℝ) ^ ((n : ℤ) - (s : ℤ) - (2 ^ s : ℤ)))) :=
        sum_congr rfl fun S hS => by rw [(mem_powersetCard.mp hS).2]
    _ = (n.choose s : ℝ) * (2 : ℝ) ^ s *
          Real.exp (-((2 : ℝ) ^ ((n : ℤ) - (s : ℤ) - (2 ^ s : ℤ)))) := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- **Sharp repaired Claim 4.1 (`claim:subcube_stifling_of_random_func`)**:
for a uniformly random Boolean function `f : {0,1}^n → {0,1}`,
`Pr[μ(f) ∈ {⌊log₂ n⌋ - 1, ⌊log₂ n⌋}] → 1` as `n → ∞`. -/
theorem tendsto_prob_subcubeStiflingNumber_mem_pair :
    Filter.Tendsto
      (fun n : ℕ =>
        uniformProb (fun f : BooleanFunction n =>
          subcubeStiflingNumber f = Nat.log 2 n - 1 ∨
          subcubeStiflingNumber f = Nat.log 2 n))
      Filter.atTop (nhds 1) := by
  have h2pow_quad : ∀ m : ℕ, 12 ≤ m → (4 * m + 4) ^ 2 + 4 * m + 4 ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hstep : (4 * (m + 1) + 4) ^ 2 + 4 * (m + 1) + 4 ≤
          2 * ((4 * m + 4) ^ 2 + 4 * m + 4) := by nlinarith
      calc (4 * (m + 1) + 4) ^ 2 + 4 * (m + 1) + 4
          ≤ 2 * ((4 * m + 4) ^ 2 + 4 * m + 4) := hstep
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1) := by rw [pow_succ']
  have hlog_le : ∀ n : ℕ, 16 ≤ n → 4 * Nat.log 2 n ≤ n := by
    intro n hn
    have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have h4k : ∀ k : ℕ, 4 ≤ k → 4 * k ≤ 2 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ih => rw [pow_succ]; omega
    by_cases h4 : 4 ≤ Nat.log 2 n
    · exact (h4k _ h4).trans hpow
    · omega
  have h1_sub : ∀ n : ℕ, 64 ≤ n →
      1 - uniformProb (fun f : BooleanFunction n =>
        subcubeStiflingNumber f = Nat.log 2 n - 1 ∨
        subcubeStiflingNumber f = Nat.log 2 n) ≤
      (2 : ℝ) / (n : ℝ) := by
    intro n hn
    let k := Nat.log 2 n - 1
    have hlog_ge : 6 ≤ Nat.log 2 n := by
      rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]
      norm_num; omega
    have hk_lt : k < n := by
      have := hlog_le n (by omega); dsimp [k]; omega
    have hk1_le : Nat.log 2 n + 1 ≤ n := by
      have := hlog_le n (by omega); omega
    have hcompl : 1 - uniformProb (fun f : BooleanFunction n =>
          subcubeStiflingNumber f = Nat.log 2 n - 1 ∨
          subcubeStiflingNumber f = Nat.log 2 n) ≤
        uniformProb (fun f : BooleanFunction n => subcubeStiflingNumber f < k) +
        uniformProb (fun f : BooleanFunction n => Nat.log 2 n + 1 ≤ subcubeStiflingNumber f) := by
      dsimp [uniformProb]
      have hcard_pos : (0 : ℝ) < Fintype.card (BooleanFunction n) := by positivity
      rw [← add_div, sub_le_iff_le_add, ← add_div, one_le_div hcard_pos]
      have hnat : Fintype.card (BooleanFunction n) ≤
          (#(Finset.univ.filter fun f : BooleanFunction n => subcubeStiflingNumber f < k) +
          #(Finset.univ.filter fun f : BooleanFunction n =>
              Nat.log 2 n + 1 ≤ subcubeStiflingNumber f)) +
          #(Finset.univ.filter fun f : BooleanFunction n =>
              subcubeStiflingNumber f = Nat.log 2 n - 1 ∨
              subcubeStiflingNumber f = Nat.log 2 n) := by
        rw [← Finset.card_univ]
        refine (Finset.card_le_card (t :=
            ((Finset.univ.filter fun f : BooleanFunction n => subcubeStiflingNumber f < k) ∪
             (Finset.univ.filter fun f : BooleanFunction n =>
              Nat.log 2 n + 1 ≤ subcubeStiflingNumber f)) ∪
            (Finset.univ.filter fun f : BooleanFunction n =>
              subcubeStiflingNumber f = Nat.log 2 n - 1 ∨
              subcubeStiflingNumber f = Nat.log 2 n)) ?_).trans
          (card_union_le _ _ |>.trans (Nat.add_le_add_right (card_union_le _ _) _))
        intro f _
        simp only [mem_union, mem_filter, mem_univ, true_and]
        dsimp [k]; omega
      exact_mod_cast hnat
    have hupper : uniformProb (fun f : BooleanFunction n =>
        Nat.log 2 n + 1 ≤ subcubeStiflingNumber f) ≤ 1 / (n : ℝ) := by
      refine (prob_subcubeStiflingNumber_ge_le (by omega) hk1_le).trans ?_
      have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      have hltZ : (n : ℤ) < (2 ^ (Nat.log 2 n + 1) : ℤ) := by exact_mod_cast hlt
      have hpow_le : (2 : ℝ) ^ ((n : ℤ) - ((Nat.log 2 n + 1 : ℕ) : ℤ) -
          (2 ^ (Nat.log 2 n + 1) : ℤ)) ≤ (2 : ℝ) ^ (-((Nat.log 2 n + 1 : ℕ) : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      refine hpow_le.trans ?_
      rw [zpow_neg, zpow_natCast, inv_eq_one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast hlt.le
    have hlower : uniformProb (fun f : BooleanFunction n => subcubeStiflingNumber f < k) ≤
        1 / (n : ℝ) := by
      refine (prob_subcubeStiflingNumber_lt_le hk_lt).trans ?_
      have h2k_le : 2 ^ k ≤ n / 2 := by
        have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
        have h2 : 2 ^ Nat.log 2 n = 2 * 2 ^ k := by
          have : Nat.log 2 n = k + 1 := by dsimp [k]; omega
          rw [this, pow_succ']
        omega
      have hexp_s : ∀ s ∈ range (k + 1),
          Real.exp (-((2 : ℝ) ^ ((n : ℤ) - (s : ℤ) - (2 ^ s : ℤ)))) ≤
          (1 / 2 : ℝ) ^ (2 ^ (n / 4)) := by
        intro s hs
        have hsk : s ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hs)
        have h2s : 2 ^ s ≤ n / 2 := (Nat.pow_le_pow_right (by norm_num) hsk).trans h2k_le
        have h4l : 4 * Nat.log 2 n ≤ n := hlog_le n (by omega)
        have hge : (n / 4 : ℕ) ≤ n - s - 2 ^ s := by dsimp [k] at hsk; omega
        have hexp_ge : ((2 ^ (n / 4) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℤ) - (s : ℤ) - (2 ^ s : ℤ)) := by
          have hsub : (n : ℤ) - (s : ℤ) - (2 ^ s : ℤ) = ((n - s - 2 ^ s : ℕ) : ℤ) := by
            have hle1 : s ≤ n := by dsimp [k] at hsk; omega
            have hle2 : 2 ^ s ≤ n - s := by dsimp [k] at hsk; omega
            rw [Nat.cast_sub hle2, Nat.cast_sub hle1]; push_cast; ring
          rw [hsub, zpow_natCast]
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) hge
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by
          have := Real.add_one_le_exp (1 : ℝ); linarith
        have hinv : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num) h2e
        calc Real.exp (-((2 : ℝ) ^ ((n : ℤ) - (s : ℤ) - (2 ^ s : ℤ))))
            ≤ Real.exp (-((2 ^ (n / 4) : ℕ) : ℝ)) := Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp (-1)) ^ (2 ^ (n / 4)) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ (1 / 2 : ℝ) ^ (2 ^ (n / 4)) :=
              pow_le_pow_left₀ (Real.exp_pos _).le hinv _
      have hchoose_le_pow : ∀ s : ℕ, n.choose s ≤ n ^ s := by
        intro s
        induction s with
        | zero => simp
        | succ s ih =>
          have hmul : n.choose (s + 1) * (s + 1) ≤ n ^ (s + 1) := by
            have h1 : n.choose (s + 1) * (s + 1) = n.choose s * (n - s) := by
              have := Nat.choose_succ_right_eq n s; linarith
            rw [h1, pow_succ]
            exact Nat.mul_le_mul ih (Nat.sub_le n s)
          exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos s)).trans hmul
      have hsum_le : ∑ s ∈ range (k + 1), (n.choose s : ℝ) * (2 : ℝ) ^ s ≤
          (2 : ℝ) ^ ((n / 4 + 2) ^ 2) := by
        have hnat : ∑ s ∈ range (k + 1), n.choose s * 2 ^ s ≤ 2 ^ ((n / 4 + 2) ^ 2) := by
          have h2n : n ≤ 2 ^ (Nat.log 2 n + 1) := (Nat.lt_pow_succ_log_self (by norm_num) n).le
          calc ∑ s ∈ range (k + 1), n.choose s * 2 ^ s
              ≤ ∑ _s ∈ range (k + 1), n ^ k * 2 ^ k := by
                refine sum_le_sum fun s hs => ?_
                have hsk : s ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hs)
                refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right (by norm_num) hsk)
                exact (hchoose_le_pow s).trans (Nat.pow_le_pow_right (by omega) hsk)
            _ = (k + 1) * (n ^ k * 2 ^ k) := by rw [sum_const, card_range, smul_eq_mul]
            _ ≤ 2 ^ (Nat.log 2 n + 1) * ((2 ^ (Nat.log 2 n + 1)) ^ (Nat.log 2 n) *
                  2 ^ (Nat.log 2 n)) := by
                have hk_le : k ≤ Nat.log 2 n := by dsimp [k]; omega
                have hk1_le' : k + 1 ≤ 2 ^ (Nat.log 2 n + 1) := by
                  have : Nat.log 2 n < 2 ^ Nat.log 2 n := Nat.lt_two_pow_self
                  rw [pow_succ]; dsimp [k]; omega
                refine Nat.mul_le_mul hk1_le' (Nat.mul_le_mul ?_
                  (Nat.pow_le_pow_right (by norm_num) hk_le))
                exact (Nat.pow_le_pow_left h2n k).trans
                  (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by norm_num)) hk_le)
            _ = 2 ^ ((Nat.log 2 n + 1) + (Nat.log 2 n + 1) * Nat.log 2 n + Nat.log 2 n) := by
                rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
            _ ≤ 2 ^ ((n / 4 + 2) ^ 2) := by
                refine Nat.pow_le_pow_right (by norm_num) ?_
                have h4l : 4 * Nat.log 2 n ≤ n := hlog_le n (by omega)
                have hl_le : Nat.log 2 n ≤ n / 4 := by omega
                nlinarith
        exact_mod_cast hnat
      calc ∑ s ∈ range (k + 1), (n.choose s : ℝ) * (2 : ℝ) ^ s *
              Real.exp (-((2 : ℝ) ^ ((n : ℤ) - (s : ℤ) - (2 ^ s : ℤ))))
          ≤ ∑ s ∈ range (k + 1), (n.choose s : ℝ) * (2 : ℝ) ^ s *
              (1 / 2 : ℝ) ^ (2 ^ (n / 4)) :=
            sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hexp_s s hs) (by positivity)
        _ = (∑ s ∈ range (k + 1), (n.choose s : ℝ) * (2 : ℝ) ^ s) *
              (1 / 2 : ℝ) ^ (2 ^ (n / 4)) := (sum_mul ..).symm
        _ ≤ (2 : ℝ) ^ ((n / 4 + 2) ^ 2) * (1 / 2 : ℝ) ^ (2 ^ (n / 4)) :=
            mul_le_mul_of_nonneg_right hsum_le (by positivity)
        _ ≤ 1 / (n : ℝ) := by
            have hn4 : n ≤ 4 * (n / 4) + 3 := by omega
            have hq := h2pow_quad (n / 4) (by omega)
            have hexp_ge : (n / 4 + 2) ^ 2 + n ≤ 2 ^ (n / 4) := by nlinarith
            have h2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by
              exact_mod_cast Nat.lt_two_pow_self.le
            have h1 : (2 : ℝ) ^ ((n / 4 + 2) ^ 2) * (n : ℝ) ≤
                (2 : ℝ) ^ ((n / 4 + 2) ^ 2 + n) := by
              rw [pow_add]; exact mul_le_mul_of_nonneg_left h2n (by positivity)
            have h2 : (2 : ℝ) ^ ((n / 4 + 2) ^ 2 + n) ≤ (2 : ℝ) ^ (2 ^ (n / 4)) :=
              pow_le_pow_right₀ (by norm_num) hexp_ge
            rw [one_div, inv_pow, ← div_eq_mul_inv,
              div_le_div_iff₀ (by positivity) (by positivity), one_mul]
            exact h1.trans h2
    have h2div : (1 : ℝ) / (n : ℝ) + 1 / (n : ℝ) = 2 / (n : ℝ) := by ring
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  refine ⟨max 64 (max N 1), fun n hn => ?_⟩
  have hn64 : 64 ≤ n := (le_max_left _ _).trans hn
  have hnN : N ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hle1 : uniformProb (fun f : BooleanFunction n =>
        subcubeStiflingNumber f = Nat.log 2 n - 1 ∨
        subcubeStiflingNumber f = Nat.log 2 n) ≤ 1 := by
    dsimp [uniformProb]
    rw [div_le_one (by positivity)]
    exact_mod_cast Finset.card_filter_le _ _
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
  have hbd := h1_sub n hn64
  have h2n : (2 : ℝ) / (n : ℝ) < ε := by
    rw [div_lt_iff₀ hn_pos]
    have hN' : 2 / ε < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hnN)
    have := (div_lt_iff₀ hε).mp hN'
    linarith
  linarith

/-! ### Appendix A: Binary entropy and random linear codes (Fact A.1 & Theorem 2.17) -/

/-- Binary entropy function `H₂(x) = -x log₂ x - (1 - x) log₂ (1 - x)`. -/
noncomputable def binaryEntropy (x : ℝ) : ℝ :=
  -(x * Real.logb 2 x + (1 - x) * Real.logb 2 (1 - x))

/-- **Fact A.1 (`fact: binom`, `arxiv-v1.tex:827–832`)**:
for all positive integers `n` and `k ≤ n / 2`, `∑_{i=0}^k C(n, i) ≤ 2^{H₂(k/n) · n}`. -/
theorem sum_choose_le_rpow_binaryEntropy {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n / 2) :
    ∑ i ∈ range (k + 1), (n.choose i : ℝ) ≤
      (2 : ℝ) ^ (binaryEntropy ((k : ℝ) / (n : ℝ)) * (n : ℝ)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp [binaryEntropy]
  let p : ℝ := (k : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp_pos : 0 < p := div_pos (Nat.cast_pos.mpr hk_pos) hn_pos
  have h2k : 2 * k ≤ n := by omega
  have hp_le : p ≤ 1 / 2 := by
    dsimp [p]; rw [div_le_div_iff₀ hn_pos (by norm_num)]
    have : (2 * k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2k
    linarith
  have h1p_pos : 0 < 1 - p := by linarith
  have hratio : p / (1 - p) ≤ 1 := by rw [div_le_one h1p_pos]; linarith
  have hkn : k ≤ n := by omega
  have hterm : ∀ i ∈ range (k + 1),
      p ^ k * (1 - p) ^ (n - k) ≤ p ^ i * (1 - p) ^ (n - i) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hin : i ≤ n := hik.trans hkn
    have hpow : (p / (1 - p)) ^ k ≤ (p / (1 - p)) ^ i :=
      pow_le_pow_of_le_one (by positivity) hratio hik
    have h1 : p ^ k / (1 - p) ^ k ≤ p ^ i / (1 - p) ^ i := by
      simpa [div_pow] using hpow
    have hmul := mul_le_mul_of_nonneg_right h1 (pow_nonneg h1p_pos.le n)
    have heq : ∀ j ≤ n, p ^ j / (1 - p) ^ j * (1 - p) ^ n = p ^ j * (1 - p) ^ (n - j) := by
      intro j hj
      have hsplit : (1 - p) ^ n = (1 - p) ^ j * (1 - p) ^ (n - j) := by
        rw [← pow_add, Nat.add_sub_of_le hj]
      rw [hsplit, div_mul_eq_mul_div, ← mul_assoc, mul_comm (p ^ j), mul_assoc,
        mul_div_cancel_left₀ _ (pow_ne_zero j h1p_pos.ne')]
    rw [heq k hkn, heq i hin] at hmul
    exact hmul
  have hbin : ∑ i ∈ range (k + 1), (n.choose i : ℝ) * (p ^ i * (1 - p) ^ (n - i)) ≤ 1 := by
    have hsub : range (k + 1) ⊆ range (n + 1) := by
      intro i hi; simp only [mem_range] at hi ⊢; omega
    calc ∑ i ∈ range (k + 1), (n.choose i : ℝ) * (p ^ i * (1 - p) ^ (n - i))
        ≤ ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (p ^ i * (1 - p) ^ (n - i)) :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (p + (1 - p)) ^ n := by
          rw [add_pow]
          refine sum_congr rfl fun i _ => by ring
      _ = 1 := by rw [add_sub_cancel, one_pow]
  have hprod_le : p ^ k * (1 - p) ^ (n - k) * ∑ i ∈ range (k + 1), (n.choose i : ℝ) ≤ 1 := by
    calc p ^ k * (1 - p) ^ (n - k) * ∑ i ∈ range (k + 1), (n.choose i : ℝ)
        = ∑ i ∈ range (k + 1), (n.choose i : ℝ) * (p ^ k * (1 - p) ^ (n - k)) := by
          rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ i ∈ range (k + 1), (n.choose i : ℝ) * (p ^ i * (1 - p) ^ (n - i)) :=
          sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hterm i hi) (Nat.cast_nonneg _)
      _ ≤ 1 := hbin
  have h2pow : p ^ k * (1 - p) ^ (n - k) =
      (2 : ℝ) ^ (-(binaryEntropy p * (n : ℝ))) := by
    have hp2 : (2 : ℝ) ^ Real.logb 2 p = p := Real.rpow_logb (by norm_num) (by norm_num) hp_pos
    have h1p2 : (2 : ℝ) ^ Real.logb 2 (1 - p) = 1 - p :=
      Real.rpow_logb (by norm_num) (by norm_num) h1p_pos
    have hpk : p ^ k = (2 : ℝ) ^ ((k : ℝ) * Real.logb 2 p) := by
      conv_lhs => rw [← hp2]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
    have h1pk : (1 - p) ^ (n - k) = (2 : ℝ) ^ (((n - k : ℕ) : ℝ) * Real.logb 2 (1 - p)) := by
      conv_lhs => rw [← h1p2]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
    rw [hpk, h1pk, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    have hk_eq : p * (n : ℝ) = (k : ℝ) := div_mul_cancel₀ _ hn_pos.ne'
    have hnk_eq : (1 - p) * (n : ℝ) = ((n - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hkn]; linarith
    dsimp [binaryEntropy]
    rw [← hk_eq, ← hnk_eq]; ring
  rw [h2pow, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hprod_le
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (binaryEntropy p * (n : ℝ)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  rwa [inv_mul_le_iff₀ hpos, mul_one] at hprod_le

private theorem binaryEntropy_eleven_hundredths_lt_half :
    binaryEntropy (11 / 100 : ℝ) < 1 / 2 := by
  have hnum : (100 : ℝ) ^ 100 < (2 : ℝ) ^ 50 * (11 : ℝ) ^ 11 * (89 : ℝ) ^ 89 := by norm_num
  have hlog : Real.logb 2 ((100 : ℝ) ^ 100) <
      Real.logb 2 ((2 : ℝ) ^ 50 * (11 : ℝ) ^ 11 * (89 : ℝ) ^ 89) :=
    Real.logb_lt_logb (by norm_num) (by positivity) hnum
  have hlhs : Real.logb 2 ((100 : ℝ) ^ 100) = 100 * Real.logb 2 100 := by
    rw [Real.logb_pow]; norm_num
  have hrhs : Real.logb 2 ((2 : ℝ) ^ 50 * (11 : ℝ) ^ 11 * (89 : ℝ) ^ 89) =
      50 + 11 * Real.logb 2 11 + 89 * Real.logb 2 89 := by
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [hlhs, hrhs] at hlog
  dsimp [binaryEntropy]
  have h1 : (1 - 11 / 100 : ℝ) = 89 / 100 := by norm_num
  rw [h1, Real.logb_div (by norm_num) (by norm_num), Real.logb_div (by norm_num) (by norm_num)]
  linarith

private theorem exists_linearEquiv_map_eq {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2), e x = y := by
  let Lx := Submodule.span (ZMod 2) ({x} : Set (Fin n → ZMod 2))
  let Ly := Submodule.span (ZMod 2) ({y} : Set (Fin n → ZMod 2))
  obtain ⟨Ux, hUx⟩ := Submodule.exists_isCompl Lx
  obtain ⟨Uy, hUy⟩ := Submodule.exists_isCompl Ly
  have hdimLx : Module.finrank (ZMod 2) Lx = 1 := finrank_span_singleton hx
  have hdimLy : Module.finrank (ZMod 2) Ly = 1 := finrank_span_singleton hy
  have haddx := Submodule.finrank_add_eq_of_isCompl hUx
  have haddy := Submodule.finrank_add_eq_of_isCompl hUy
  have hdimU : Module.finrank (ZMod 2) Ux = Module.finrank (ZMod 2) Uy := by omega
  let eU : Ux ≃ₗ[ZMod 2] Uy := LinearEquiv.ofFinrankEq Ux Uy hdimU
  let ex : Lx ≃ₗ[ZMod 2] ZMod 2 := (LinearEquiv.toSpanNonzeroSingleton (ZMod 2) _ x hx).symm
  let ey : ZMod 2 ≃ₗ[ZMod 2] Ly := LinearEquiv.toSpanNonzeroSingleton (ZMod 2) _ y hy
  let eL : Lx ≃ₗ[ZMod 2] Ly := ex.trans ey
  let e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
    (Submodule.prodEquivOfIsCompl Lx Ux hUx).symm.trans
      ((LinearEquiv.prodCongr eL eU).trans (Submodule.prodEquivOfIsCompl Ly Uy hUy))
  refine ⟨e, ?_⟩
  have hxL : x ∈ Lx := Submodule.mem_span_singleton_self x
  have h1 : (Submodule.prodEquivOfIsCompl Lx Ux hUx).symm x = (⟨x, hxL⟩, 0) := by
    apply (Submodule.prodEquivOfIsCompl Lx Ux hUx).injective
    rw [LinearEquiv.apply_symm_apply]
    change x = (Lx.subtype.coprod Ux.subtype) (⟨x, hxL⟩, 0)
    simp
  have h2 : eL ⟨x, hxL⟩ = ⟨y, Submodule.mem_span_singleton_self y⟩ := by
    dsimp [eL, ex, ey]
    have h1' : (LinearEquiv.toSpanNonzeroSingleton (ZMod 2) _ x hx) 1 = ⟨x, hxL⟩ := by
      ext i; simp [LinearEquiv.toSpanNonzeroSingleton]
    rw [← h1', LinearEquiv.symm_apply_apply]
    ext i; simp [LinearEquiv.toSpanNonzeroSingleton]
  simp only [e, LinearEquiv.trans_apply, h1, LinearEquiv.prodCongr_apply, h2, map_zero]
  change (Ly.subtype.coprod Uy.subtype) (⟨y, Submodule.mem_span_singleton_self y⟩, 0) = y
  simp

private noncomputable def grassmannian (n k : ℕ) :
    Finset (TauCeti.LinearCode (ZMod 2) (Fin n)) := by
  classical
  have : Finite (TauCeti.LinearCode (ZMod 2) (Fin n)) :=
    Finite.of_injective (fun S : TauCeti.LinearCode (ZMod 2) (Fin n) => (S : Set (Fin n → ZMod 2)))
      SetLike.coe_injective
  let _ : Fintype (TauCeti.LinearCode (ZMod 2) (Fin n)) := Fintype.ofFinite _
  exact Finset.univ.filter fun S => Module.finrank (ZMod 2) S = k

private theorem mem_grassmannian {n k : ℕ} {S : TauCeti.LinearCode (ZMod 2) (Fin n)} :
    S ∈ grassmannian n k ↔ Module.finrank (ZMod 2) S = k := by
  classical
  simp [grassmannian]

private theorem grassmannian_mem_count {n k : ℕ} (_hkn : k ≤ n) (x : Fin n → ZMod 2) (hx : x ≠ 0)
    [DecidablePred fun S : TauCeti.LinearCode (ZMod 2) (Fin n) => x ∈ S] :
    (#((grassmannian n k).filter fun S => x ∈ S) : ℕ) * (2 ^ n - 1) =
      #(grassmannian n k) * (2 ^ k - 1) := by
  classical
  let Gr := grassmannian n k
  have hsame : ∀ y : Fin n → ZMod 2, y ≠ 0 →
      #(Gr.filter fun S => x ∈ S) = #(Gr.filter fun S => y ∈ S) := by
    intro y hy
    obtain ⟨e, he⟩ := exists_linearEquiv_map_eq hx hy
    have hmap_left : ∀ M : Submodule (ZMod 2) (Fin n → ZMod 2),
        (M.map e.toLinearMap).map e.symm.toLinearMap = M := fun M => by
      ext v; simp
    have hmap_right : ∀ M : Submodule (ZMod 2) (Fin n → ZMod 2),
        (M.map e.symm.toLinearMap).map e.toLinearMap = M := fun M => by
      ext v; simp
    refine Finset.card_bij (fun S _ => S.map e.toLinearMap) ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, Gr, mem_grassmannian] at hS ⊢
      refine ⟨?_, ⟨x, hS.2, he⟩⟩
      rw [LinearEquiv.finrank_map_eq, hS.1]
    · intro S₁ _ S₂ _ h
      have h' := congrArg (fun M : Submodule (ZMod 2) (Fin n → ZMod 2) =>
        M.map e.symm.toLinearMap) h
      simpa [hmap_left] using h'
    · intro T hT
      simp only [mem_filter, Gr, mem_grassmannian] at hT
      refine ⟨T.map e.symm.toLinearMap, ?_, hmap_right T⟩
      simp only [mem_filter, Gr, mem_grassmannian]
      refine ⟨by rw [LinearEquiv.finrank_map_eq, hT.1], ?_⟩
      exact ⟨y, hT.2, by simpa [he] using e.symm_apply_apply x⟩
  let NZ := (Finset.univ : Finset (Fin n → ZMod 2)).filter (fun v => v ≠ 0)
  have hcard_NZ : #NZ = 2 ^ n - 1 := by
    have : NZ = Finset.univ.erase 0 := by ext v; simp [NZ]
    rw [this, card_erase_of_mem (mem_univ 0), card_univ, Fintype.card_fun, Fintype.card_fin,
      ZMod.card]
  have hdc1 : ∑ S ∈ Gr, #(NZ.filter fun v => v ∈ S) = #Gr * (2 ^ k - 1) := by
    have hS : ∀ S ∈ Gr, #(NZ.filter fun v => v ∈ S) = 2 ^ k - 1 := by
      intro S hS
      have hdim : Module.finrank (ZMod 2) S = k := mem_grassmannian.mp hS
      have hcardS : Fintype.card S = 2 ^ k := by
        have := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := S)
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card, hdim] at this
        exact this
      have hbij : #(NZ.filter fun v => v ∈ S) = Fintype.card {u : S // u ≠ 0} := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun u => ⟨⟨u.1, (mem_filter.mp u.2).2⟩, by
              intro h0
              have := (mem_filter.mp (mem_filter.mp u.2).1).2
              exact this (congrArg Subtype.val h0)⟩
            invFun := fun u => ⟨u.1.1, by
              simp only [mem_filter, NZ, mem_univ, true_and]
              exact ⟨fun h0 => u.2 (Subtype.ext h0), u.1.2⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [hbij, card_subtype_ne, hcardS]
    rw [sum_congr rfl hS, sum_const, smul_eq_mul]
  have hdc2 : ∑ S ∈ Gr, #(NZ.filter fun v => v ∈ S) =
      #(Gr.filter fun S => x ∈ S) * (2 ^ n - 1) := by
    simp only [Finset.card_filter]
    rw [sum_comm]
    have hy : ∀ y ∈ NZ, ∑ S ∈ Gr, (if y ∈ S then 1 else 0) = #(Gr.filter fun S => x ∈ S) := by
      intro y hy
      rw [← Finset.card_filter, ← hsame y (mem_filter.mp hy).2]
    rw [sum_congr rfl hy, sum_const, hcard_NZ, smul_eq_mul, mul_comm, Finset.card_filter]
  convert hdc2.symm.trans hdc1 using 2

private theorem grassmannian_nonempty {n k : ℕ} (hkn : k ≤ n) :
    (grassmannian n k).Nonempty := by
  let S : TauCeti.LinearCode (ZMod 2) (Fin n) :=
    Submodule.pi {i : Fin n | k ≤ i.1} fun _ => (⊥ : Submodule (ZMod 2) (ZMod 2))
  refine ⟨S, mem_grassmannian.mpr ?_⟩
  let e : S ≃ₗ[ZMod 2] ({i : Fin n // i.1 < k} → ZMod 2) :=
    { toFun := fun v i => v.1 i.1
      invFun := fun w => ⟨fun i => if hi : i.1 < k then w ⟨i, hi⟩ else 0, by
        intro i hi
        have hnot : ¬ i.1 < k := by
          have : k ≤ i.1 := hi
          omega
        simp [hnot]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => Subtype.ext <| funext fun i => by
        by_cases hi : i.1 < k
        · simp [hi]
        · have hv : v.1 i = 0 := by
            have := v.2 i (by change k ≤ i.1; omega)
            simpa using this
          simp [hi, hv]
      right_inv := fun w => funext fun i => by simp [i.2] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_fintype_fun_eq_card]
  have hcard : Fintype.card {i : Fin n // i.1 < k} = k := by
    rw [Fintype.card_subtype]
    have hbij : #(Finset.univ.filter fun i : Fin n => i.1 < k) = #(range k) := by
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi; exact mem_range.mpr (mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro j hj; exact ⟨⟨j, (mem_range.mp hj).trans_le hkn⟩,
          mem_filter.mpr ⟨mem_univ _, mem_range.mp hj⟩, rfl⟩
    rw [hbij, card_range]
  exact hcard

/-- **Theorem 2.17 (`thm: dim random`, Breuckmann–Eberhardt 2021, Theorem 18, proved in
Appendix A)**: for every `0 < δ < 0.11`, for all sufficiently large `n`, there exists a binary
linear code `S ≤ (Fin n → ZMod 2)` of dimension `⌊n/2⌋` with both `d(S) ≥ δ n` and
`d(S^⊥) ≥ δ n`. -/
theorem exists_linearCode_linear_dist_and_dualDist {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 11 / 100) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ S : TauCeti.LinearCode (ZMod 2) (Fin n),
        Module.finrank (ZMod 2) S = n / 2 ∧
        S ≠ ⊥ ∧ S.euclideanDual ≠ ⊥ ∧
        δ * (n : ℝ) ≤ ((codeDist S).toNat : ℝ) ∧
        δ * (n : ℝ) ≤ ((codeDist S.euclideanDual).toNat : ℝ) := by
  classical
  have hHlt : binaryEntropy (11 / 100 : ℝ) < 1 / 2 := binaryEntropy_eleven_hundredths_lt_half
  let gap : ℝ := 1 / 2 - binaryEntropy (11 / 100 : ℝ)
  have hgap : 0 < gap := by dsimp [gap]; linarith
  have htend : Filter.Tendsto (fun n : ℕ => 3 * (2 : ℝ) ^ (-(gap * (n : ℝ))))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => ((2 : ℝ) ^ (-gap)) ^ n) Filter.atTop (nhds 0) := by
      refine tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ?_
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hgap)
    have h2 : (fun n : ℕ => 3 * (2 : ℝ) ^ (-(gap * (n : ℝ)))) =
        fun n : ℕ => 3 * ((2 : ℝ) ^ (-gap)) ^ n := by
      funext n
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-gap)) n, ← Real.rpow_mul (by positivity)]
      congr 2; ring
    rw [h2]
    simpa using h1.const_mul 3
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp htend) 1 zero_lt_one
  refine ⟨max N1 100, fun n hn => ?_⟩
  have hn100 : 100 ≤ n := (le_max_right _ _).trans hn
  have hnN1 : N1 ≤ n := (le_max_left _ _).trans hn
  let k : ℕ := n / 2
  have hk_pos : 1 ≤ k := by dsimp [k]; omega
  have hkn : k ≤ n := Nat.div_le_self n 2
  have hnk_pos : 1 ≤ n - k := by dsimp [k]; omega
  let Gr := grassmannian n k
  have hGr_pos : (0 : ℝ) < #Gr := Nat.cast_pos.mpr (card_pos.mpr (grassmannian_nonempty hkn))
  let t : ℕ := Nat.floor (δ * (n : ℝ))
  have ht_le : (t : ℝ) ≤ (11 / 100 : ℝ) * (n : ℝ) := by
    calc (t : ℝ) ≤ δ * (n : ℝ) := Nat.floor_le (by positivity)
      _ ≤ (11 / 100 : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hδ1.le (Nat.cast_nonneg n)
  have ht_half : t ≤ n / 2 := by
    have : (2 * t : ℝ) ≤ (n : ℝ) := by linarith
    have : 2 * t ≤ n := by exact_mod_cast this
    omega
  -- Monotonicity of `H₂` on `[0, 1/2]` gives `H₂(t/n) ≤ H₂(11/100)`
  have hH_le : binaryEntropy ((t : ℝ) / (n : ℝ)) ≤ binaryEntropy (11 / 100 : ℝ) := by
    by_cases ht0 : t = 0
    · rw [ht0]
      simp only [Nat.cast_zero, zero_div, binaryEntropy, zero_mul, sub_zero, Real.logb_one,
        mul_zero, add_zero, neg_zero]
      have h1 : Real.logb 2 (11 / 100 : ℝ) < 0 :=
        Real.logb_neg (by norm_num) (by norm_num) (by norm_num)
      have h2 : Real.logb 2 (1 - 11 / 100 : ℝ) < 0 :=
        Real.logb_neg (by norm_num) (by norm_num) (by norm_num)
      nlinarith
    · have htn_pos : 0 < (t : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht0))
        (by positivity)
      have htn_le : (t : ℝ) / (n : ℝ) ≤ 11 / 100 := by
        rw [div_le_iff₀ (by positivity)]; exact ht_le
      have hdiff_mono : ∀ x y : ℝ, 0 < x → x ≤ y → y ≤ 1 / 2 →
          binaryEntropy x ≤ binaryEntropy y := by
        intro x y hx hxy hy
        have hderiv : ∀ u ∈ Set.Icc x y,
            HasDerivAt binaryEntropy (Real.log ((1 - u) / u) / Real.log 2) u := by
          intro u hu
          have hu0 : 0 < u := lt_of_lt_of_le hx hu.1
          have hu1 : 0 < 1 - u := by linarith [hu.2, hy]
          have hlog1 : HasDerivAt (fun s => s * Real.logb 2 s)
              ((Real.log u + 1) / Real.log 2) u := by
            have := ((hasDerivAt_id u).mul (Real.hasDerivAt_log hu0.ne')).div_const (Real.log 2)
            convert this using 1
            · funext s; simp [Real.logb, mul_div_assoc]
            · dsimp only [id]; field_simp [hu0.ne']
          have hlog2 : HasDerivAt (fun s => (1 - s) * Real.logb 2 (1 - s))
              (-((Real.log (1 - u) + 1) / Real.log 2)) u := by
            have h1s : HasDerivAt (fun s : ℝ => 1 - s) (-1) u := by
              convert (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u) using 1
              · funext s; rfl
              · ring
            have hln : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - u)) u := by
              simpa [div_eq_mul_inv] using h1s.log hu1.ne'
            have := (h1s.mul hln).div_const (Real.log 2)
            convert this using 1
            · funext s; simp [Real.logb, mul_div_assoc]
            · field_simp [hu1.ne']; ring
          have hsum := (hlog1.add hlog2).neg
          convert hsum using 1
          · funext s; simp [binaryEntropy]
          · rw [Real.log_div hu1.ne' hu0.ne']
            ring
        have hmono := monotoneOn_of_deriv_nonneg (convex_Icc x y)
          (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
          (fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            rw [(hderiv u (interior_subset hu)).deriv]
            have hu' := interior_subset hu
            have hu0 : 0 < u := lt_of_lt_of_le hx hu'.1
            have hge1 : 1 ≤ (1 - u) / u := by rw [le_div_iff₀ hu0]; linarith [hu'.2, hy]
            exact div_nonneg (Real.log_nonneg hge1) (Real.log_pos one_lt_two).le)
        exact hmono ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
      exact hdiff_mono _ _ htn_pos htn_le (by norm_num)
  -- Count small-weight nonzero vectors: `#{x ≠ 0 | wt(x) < δ n} ≤ 2^{H₂(11/100) n}`
  let small := (Finset.univ : Finset (Fin n → ZMod 2)).filter
    fun x => x ≠ 0 ∧ (hammingNorm x : ℝ) < δ * (n : ℝ)
  have hsmall_card : (#small : ℝ) ≤ (2 : ℝ) ^ (binaryEntropy (11 / 100 : ℝ) * (n : ℝ)) := by
    have hnat : #small ≤ ∑ i ∈ range (t + 1), n.choose i := by
      have hsub : small ⊆ (range (t + 1)).biUnion fun i =>
          (Finset.univ : Finset (Fin n → ZMod 2)).filter fun x => hammingNorm x = i := by
        intro x hx
        have hlt := (mem_filter.mp hx).2.2
        have hle : hammingNorm x ≤ t := Nat.le_floor hlt.le
        exact mem_biUnion.mpr ⟨hammingNorm x, mem_range.mpr (Nat.lt_succ_of_le hle),
          mem_filter.mpr ⟨mem_univ x, rfl⟩⟩
      refine (Finset.card_le_card hsub).trans (card_biUnion_le.trans ?_)
      refine sum_le_sum fun i _ => ?_
      have hbij : #(Finset.univ.filter fun x : Fin n → ZMod 2 => hammingNorm x = i) =
          #((Finset.univ : Finset (Fin n)).powersetCard i) := by
        refine Finset.card_bij (fun x _ => Finset.univ.filter fun j => x j ≠ 0) ?_ ?_ ?_
        · intro x hx
          simp only [mem_filter, mem_univ, true_and] at hx
          simp only [mem_powersetCard, subset_univ, true_and]
          exact hx
        · intro x₁ _ x₂ _ h
          funext j
          have hj : (x₁ j ≠ 0) ↔ (x₂ j ≠ 0) := by
            have := Finset.ext_iff.mp h j
            simpa using this
          have hz : ∀ a b : ZMod 2, (a ≠ 0 ↔ b ≠ 0) → a = b := by decide
          exact hz (x₁ j) (x₂ j) hj
        · intro A hA
          simp only [mem_powersetCard, subset_univ, true_and] at hA
          refine ⟨fun j => if j ∈ A then 1 else 0, ?_, ?_⟩
          · simp only [mem_filter, mem_univ, true_and, hammingNorm]
            convert hA using 2; ext j; simp
          · ext j; simp
      rw [hbij, card_powersetCard, card_univ, Fintype.card_fin]
    calc (#small : ℝ) ≤ ∑ i ∈ range (t + 1), (n.choose i : ℝ) := by exact_mod_cast hnat
      _ ≤ (2 : ℝ) ^ (binaryEntropy ((t : ℝ) / (n : ℝ)) * (n : ℝ)) :=
          sum_choose_le_rpow_binaryEntropy (by omega) ht_half
      _ ≤ (2 : ℝ) ^ (binaryEntropy (11 / 100 : ℝ) * (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_right hH_le (Nat.cast_nonneg n))
  -- Union bound over `S ∈ Gr` with `S` bad or `S^⊥` bad
  let bad1 := Gr.filter fun S => ∃ x ∈ small, x ∈ S
  let bad2 := Gr.filter fun S => ∃ x ∈ small, x ∈ S.euclideanDual
  have hbad1 : (#bad1 : ℝ) ≤ (#Gr : ℝ) * ((#small : ℝ) * (2 : ℝ) ^ (-(n - k : ℤ))) := by
    have hnat : #bad1 * (2 ^ n - 1) ≤ #Gr * (2 ^ k - 1) * #small := by
      have hsub : bad1 ⊆ small.biUnion fun x => Gr.filter fun S => x ∈ S := by
        intro S hS
        obtain ⟨hSGr, x, hx, hxS⟩ := mem_filter.mp hS
        exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨hSGr, hxS⟩⟩
      calc #bad1 * (2 ^ n - 1)
          ≤ (∑ x ∈ small, #(Gr.filter fun S => x ∈ S)) * (2 ^ n - 1) :=
            Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans card_biUnion_le)
        _ = ∑ x ∈ small, #(Gr.filter fun S => x ∈ S) * (2 ^ n - 1) := sum_mul ..
        _ = ∑ _x ∈ small, #Gr * (2 ^ k - 1) :=
            sum_congr rfl fun x hx => grassmannian_mem_count hkn x (mem_filter.mp hx).2.1
        _ = #Gr * (2 ^ k - 1) * #small := by rw [sum_const, smul_eq_mul, mul_comm]
    have hreal : (#bad1 : ℝ) * ((2 : ℝ) ^ n - 1) ≤
        (#Gr : ℝ) * ((2 : ℝ) ^ k - 1) * (#small : ℝ) := by
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
      have h2 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      have hcast : ((#bad1 * (2 ^ n - 1) : ℕ) : ℝ) ≤ ((#Gr * (2 ^ k - 1) * #small : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast [Nat.cast_sub h1, Nat.cast_sub h2] at hcast
      exact hcast
    have hratio : ((2 : ℝ) ^ k - 1) / ((2 : ℝ) ^ n - 1) ≤ (2 : ℝ) ^ (-(n - k : ℤ)) := by
      have h2n1 : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by
        have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have hsub_nk : (n : ℤ) - (k : ℤ) = ((n - k : ℕ) : ℤ) := by omega
      rw [div_le_iff₀ h2n1, zpow_neg, hsub_nk, zpow_natCast, ← div_eq_inv_mul,
        le_div_iff₀ (by positivity)]
      have hsplit : (2 : ℝ) ^ k * (2 : ℝ) ^ (n - k) = (2 : ℝ) ^ n := by
        rw [← pow_add, Nat.add_sub_of_le hkn]
      have hnk : (1 : ℝ) ≤ (2 : ℝ) ^ (n - k) := one_le_pow₀ (by norm_num)
      nlinarith
    have h2n1 : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    rw [← le_div_iff₀ h2n1] at hreal
    calc (#bad1 : ℝ) ≤ (#Gr : ℝ) * (#small : ℝ) * (((2 : ℝ) ^ k - 1) / ((2 : ℝ) ^ n - 1)) := by
          linarith [show (#Gr : ℝ) * ((2 : ℝ) ^ k - 1) * (#small : ℝ) / ((2 : ℝ) ^ n - 1) =
            (#Gr : ℝ) * (#small : ℝ) * (((2 : ℝ) ^ k - 1) / ((2 : ℝ) ^ n - 1)) by ring]
      _ ≤ (#Gr : ℝ) * (#small : ℝ) * (2 : ℝ) ^ (-(n - k : ℤ)) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (#Gr : ℝ) * ((#small : ℝ) * (2 : ℝ) ^ (-(n - k : ℤ))) := by ring
  have hbad2 : (#bad2 : ℝ) ≤ (#Gr : ℝ) * ((#small : ℝ) * (2 : ℝ) ^ (-(k : ℤ))) := by
    let Gr' := grassmannian n (n - k)
    have hGr_eq : #Gr' = #Gr := by
      refine Finset.card_bij (fun S _ => S.euclideanDual) ?_ ?_ ?_
      · intro S hS
        simp only [Gr, Gr', mem_grassmannian] at hS ⊢
        have := Submodule.finrank_add_finrank_euclideanDual S
        rw [Fintype.card_fin] at this; omega
      · intro _ _ _ _ h; exact Submodule.euclideanDual_injective h
      · intro S hS
        refine ⟨S.euclideanDual, ?_, Submodule.euclideanDual_euclideanDual S⟩
        simp only [Gr, Gr', mem_grassmannian] at hS ⊢
        have := Submodule.finrank_add_finrank_euclideanDual S
        rw [Fintype.card_fin] at this; omega
    let bad2' := Gr'.filter fun S => ∃ x ∈ small, x ∈ S
    have hbad2_eq : #bad2 = #bad2' := by
      refine Finset.card_bij (fun S _ => S.euclideanDual) ?_ ?_ ?_
      · intro S hS
        simp only [mem_filter, bad2, bad2', Gr, Gr', mem_grassmannian] at hS ⊢
        have := Submodule.finrank_add_finrank_euclideanDual S
        rw [Fintype.card_fin] at this
        exact ⟨by omega, hS.2⟩
      · intro _ _ _ _ h; exact Submodule.euclideanDual_injective h
      · intro S hS
        refine ⟨S.euclideanDual, ?_, Submodule.euclideanDual_euclideanDual S⟩
        simp only [mem_filter, bad2, bad2', Gr, Gr', mem_grassmannian] at hS ⊢
        have := Submodule.finrank_add_finrank_euclideanDual S
        rw [Fintype.card_fin] at this
        exact ⟨by omega, by simpa [Submodule.euclideanDual_euclideanDual] using hS.2⟩
    have hnat : #bad2' * (2 ^ n - 1) ≤ #Gr' * (2 ^ (n - k) - 1) * #small := by
      have hsub : bad2' ⊆ small.biUnion fun x => Gr'.filter fun S => x ∈ S := by
        intro S hS
        obtain ⟨hSGr, x, hx, hxS⟩ := mem_filter.mp hS
        exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨hSGr, hxS⟩⟩
      calc #bad2' * (2 ^ n - 1)
          ≤ (∑ x ∈ small, #(Gr'.filter fun S => x ∈ S)) * (2 ^ n - 1) :=
            Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans card_biUnion_le)
        _ = ∑ x ∈ small, #(Gr'.filter fun S => x ∈ S) * (2 ^ n - 1) := sum_mul ..
        _ = ∑ _x ∈ small, #Gr' * (2 ^ (n - k) - 1) :=
            sum_congr rfl fun x hx =>
              grassmannian_mem_count (Nat.sub_le n k) x (mem_filter.mp hx).2.1
        _ = #Gr' * (2 ^ (n - k) - 1) * #small := by rw [sum_const, smul_eq_mul, mul_comm]
    rw [← hbad2_eq, hGr_eq] at hnat
    have hreal : (#bad2 : ℝ) * ((2 : ℝ) ^ n - 1) ≤
        (#Gr : ℝ) * ((2 : ℝ) ^ (n - k) - 1) * (#small : ℝ) := by
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
      have h2 : 1 ≤ 2 ^ (n - k) := Nat.one_le_pow (n - k) 2 (by norm_num)
      have hcast : ((#bad2 * (2 ^ n - 1) : ℕ) : ℝ) ≤
          ((#Gr * (2 ^ (n - k) - 1) * #small : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast [Nat.cast_sub h1, Nat.cast_sub h2] at hcast
      exact hcast
    have hratio : ((2 : ℝ) ^ (n - k) - 1) / ((2 : ℝ) ^ n - 1) ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
      have h2n1 : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by
        have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      rw [div_le_iff₀ h2n1, zpow_neg, zpow_natCast, ← div_eq_inv_mul,
        le_div_iff₀ (by positivity)]
      have hsplit : (2 : ℝ) ^ (n - k) * (2 : ℝ) ^ k = (2 : ℝ) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hkn]
      have hk1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    have h2n1 : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    rw [← le_div_iff₀ h2n1] at hreal
    calc (#bad2 : ℝ) ≤ (#Gr : ℝ) * (#small : ℝ) *
            (((2 : ℝ) ^ (n - k) - 1) / ((2 : ℝ) ^ n - 1)) := by
          linarith [show (#Gr : ℝ) * ((2 : ℝ) ^ (n - k) - 1) * (#small : ℝ) / ((2 : ℝ) ^ n - 1) =
            (#Gr : ℝ) * (#small : ℝ) * (((2 : ℝ) ^ (n - k) - 1) / ((2 : ℝ) ^ n - 1)) by ring]
      _ ≤ (#Gr : ℝ) * (#small : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (#Gr : ℝ) * ((#small : ℝ) * (2 : ℝ) ^ (-(k : ℤ))) := by ring
  have hsum_lt : (#bad1 : ℝ) + (#bad2 : ℝ) < (#Gr : ℝ) := by
    have hpow_sum : (2 : ℝ) ^ (-(n - k : ℤ)) + (2 : ℝ) ^ (-(k : ℤ)) ≤
        3 * (2 : ℝ) ^ (-((n : ℝ) / 2)) := by
      have h1 : (2 : ℝ) ^ (-(n - k : ℤ)) ≤ (2 : ℝ) ^ (-((n : ℝ) / 2)) := by
        rw [← Real.rpow_intCast]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hnkR : (n : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) := by
          have : n ≤ 2 * (n - k) := by dsimp [k]; omega
          have : (n : ℝ) ≤ 2 * ((n - k : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        rw [Nat.cast_sub hkn] at hnkR
        push_cast; linarith
      have h2 : (2 : ℝ) ^ (-(k : ℤ)) ≤ 2 * (2 : ℝ) ^ (-((n : ℝ) / 2)) := by
        rw [← Real.rpow_intCast]
        have hrhs : (2 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) / 2)) = (2 : ℝ) ^ (1 + -((n : ℝ) / 2)) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
        rw [hrhs]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have : (n : ℝ) / 2 - 1 ≤ (k : ℝ) := by
          have : n ≤ 2 * k + 1 := by dsimp [k]; omega
          have : (n : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast this
          linarith
        push_cast; linarith
      linarith
    have hlt1 : 3 * (2 : ℝ) ^ (-(gap * (n : ℝ))) < 1 := by
      have := hN1 n hnN1
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this
      exact this
    have hcomb : (#small : ℝ) * ((2 : ℝ) ^ (-(n - k : ℤ)) + (2 : ℝ) ^ (-(k : ℤ))) < 1 := by
      calc (#small : ℝ) * ((2 : ℝ) ^ (-(n - k : ℤ)) + (2 : ℝ) ^ (-(k : ℤ)))
          ≤ (2 : ℝ) ^ (binaryEntropy (11 / 100 : ℝ) * (n : ℝ)) *
              (3 * (2 : ℝ) ^ (-((n : ℝ) / 2))) :=
            mul_le_mul hsmall_card hpow_sum (by positivity) (by positivity)
        _ = 3 * (2 : ℝ) ^ (-(gap * (n : ℝ))) := by
            rw [mul_left_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 2; dsimp [gap]; ring
        _ < 1 := hlt1
    nlinarith
  have hgood_nonempty : (Gr \ (bad1 ∪ bad2)).Nonempty := by
    rw [← Finset.card_pos]
    have h1 : #(bad1 ∪ bad2) ≤ #bad1 + #bad2 := card_union_le bad1 bad2
    have h2 : #bad1 + #bad2 < #Gr := by exact_mod_cast hsum_lt
    have hsub : bad1 ∪ bad2 ⊆ Gr := union_subset (filter_subset _ _) (filter_subset _ _)
    rw [card_sdiff_of_subset hsub]
    omega
  obtain ⟨S, hS⟩ := hgood_nonempty
  obtain ⟨hSGr, hSnot⟩ := mem_sdiff.mp hS
  have hdimS : Module.finrank (ZMod 2) S = k := mem_grassmannian.mp hSGr
  have hdimDual : Module.finrank (ZMod 2) S.euclideanDual = n - k := by
    have := Submodule.finrank_add_finrank_euclideanDual S
    rw [Fintype.card_fin, hdimS] at this; omega
  have hSne : S ≠ ⊥ := by
    intro h0; rw [h0, finrank_bot] at hdimS; omega
  have hDne : S.euclideanDual ≠ ⊥ := by
    intro h0; rw [h0, finrank_bot] at hdimDual; omega
  have hnot1 : S ∉ bad1 := fun h => hSnot (mem_union_left _ h)
  have hnot2 : S ∉ bad2 := fun h => hSnot (mem_union_right _ h)
  have hdist1 : δ * (n : ℝ) ≤ ((codeDist S).toNat : ℝ) := by
    rw [codeDist_of_ne_bot hSne, ENat.toNat_natCast]
    obtain ⟨x, hxS, hx0, hwt⟩ :=
      Set.exists_hammingNorm_eq_hammingMinDist (E := S.toAddSubgroup) (by
        intro h0; apply hSne; ext v; simpa using congrArg (v ∈ ·) h0)
    change δ * (n : ℝ) ≤ ((S.toAddSubgroup : Set (Fin n → ZMod 2)).hammingMinDist : ℝ)
    rw [← hwt]
    by_contra hlt
    push Not at hlt
    exact hnot1 (mem_filter.mpr ⟨hSGr, x, mem_filter.mpr ⟨mem_univ x, hx0, hlt⟩, hxS⟩)
  have hdist2 : δ * (n : ℝ) ≤ ((codeDist S.euclideanDual).toNat : ℝ) := by
    rw [codeDist_of_ne_bot hDne, ENat.toNat_natCast]
    obtain ⟨x, hxD, hx0, hwt⟩ :=
      Set.exists_hammingNorm_eq_hammingMinDist (E := S.euclideanDual.toAddSubgroup) (by
        intro h0; apply hDne; ext v; simpa using congrArg (v ∈ ·) h0)
    change δ * (n : ℝ) ≤
      ((S.euclideanDual.toAddSubgroup : Set (Fin n → ZMod 2)).hammingMinDist : ℝ)
    rw [← hwt]
    by_contra hlt
    push Not at hlt
    exact hnot2 (mem_filter.mpr ⟨hSGr, x, mem_filter.mpr ⟨mem_univ x, hx0, hlt⟩, hxD⟩)
  exact ⟨S, hdimS, hSne, hDne, hdist1, hdist2⟩

end Papers.arxiv_2607_04850
