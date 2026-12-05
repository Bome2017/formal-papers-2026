module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amey Bhangale, Yezhou Zhang, "A
   4.509-Approximation Algorithm for Generalized Min Sum Set Cover", arXiv:2605.10031,
   https://arxiv.org/abs/2605.10031. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.PoissonBinomial.Basic

import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hoeffding's Binomial Lower-Tail Bound for Sums of Independent Bernoulli Random Variables

This module formalizes **Lemma 2.1** (`\label{lemma:Hoeffdingbound}`, Hoeffding 1956, Theorem 4)
from Amey Bhangale and Yezhou Zhang, *"A 4.509-Approximation Algorithm for Generalized Min Sum
Set Cover"* (`arXiv:2605.10031`), proving all three regimes (`0 ≤ c ≤ np - 1`, `np - 1 < c < np`,
and `np ≤ c ≤ n`) in full independent (non-identically distributed) generality on
`TauCeti.Probability.poissonBinomialMeasure` and `ProbabilityTheory.iIndepFun`.
-/

public section

namespace Papers.arxiv_2605_10031

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal unitInterval

/-- The Binomial lower-tail CDF `∑_{i=0}^c C(n, i) p^i (1 - p)^{n - i}`. -/
@[expose]
def binomTail (n c : ℕ) (p : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (c + 1), (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i)

/-- Exact Poisson-binomial lower-tail polynomial `∑_{|s| ≤ c} (∏_{i ∈ s} p_i)(∏_{i ∉ s} (1 - p_i))`
as a multilinear polynomial on `Fin n → ℝ`. -/
@[expose]
def pbLowerTail (n c : ℕ) (p : Fin n → ℝ) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card ≤ c),
    (∏ i ∈ s, p i) * ∏ i ∈ sᶜ, (1 - p i)

/-- Relation between `TauCeti.Probability.poissonBinomialMeasure` and `pbLowerTail`. -/
theorem poissonBinomialMeasure_real_Iic_eq_pbLowerTail {n : ℕ} (c : ℕ)
    (p : Fin n → unitInterval) :
    (TauCeti.Probability.poissonBinomialMeasure p).real (Set.Iic c) =
      pbLowerTail n c (fun i ↦ (p i : ℝ)) := by
  have hmeas := TauCeti.Probability.poissonBinomialMeasure_apply p (Set.Iic c)
  rw [Measure.real, hmeas, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.coe_ne_top)]
  simp only [ENNReal.coe_toReal, pbLowerTail]
  refine Finset.sum_congr (by ext s; simp) fun s _ ↦ ?_
  rw [TauCeti.Probability.poissonBinomialWeight_def]
  push_cast
  rfl

/-- On constant probability vectors, `pbLowerTail` reduces to `binomTail`. -/
theorem pbLowerTail_const (n c : ℕ) (q : ℝ) :
    pbLowerTail n c (fun _ ↦ q) = binomTail n c q := by
  simp only [pbLowerTail, binomTail]
  have hpart : Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card ≤ c) =
      (Finset.range (c + 1)).biUnion fun k ↦ Finset.univ.powersetCard k := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro h; exact ⟨s.card, Nat.lt_succ_of_le h, rfl⟩
    · rintro ⟨k, hk, rfl⟩; omega
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hterm : ∀ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (∏ _i ∈ s, q) * ∏ _i ∈ sᶜ, (1 - q) = q ^ k * (1 - q) ^ (n - k) := by
      intro s hs
      rw [Finset.mem_powersetCard] at hs
      rw [Finset.prod_const, Finset.prod_const, hs.2, Finset.card_compl, Fintype.card_fin, hs.2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro s hsi hsj
    rw [Finset.mem_powersetCard] at hsi hsj
    exact hij (hsi.2.symm.trans hsj.2)

/-- Explicit finite-sum representation of the binomial lower-tail CDF `binomTail n c p`. -/
theorem binomTail_eq_sum (n c : ℕ) (p : ℝ) :
    binomTail n c p =
      ∑ i ∈ Finset.range (c + 1), (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) := rfl

/-- Appending a zero success probability leaves `pbLowerTail` unchanged. -/
theorem pbLowerTail_snoc_zero {n c : ℕ} (p : Fin n → ℝ) :
    pbLowerTail (n + 1) c (Fin.snoc p 0) = pbLowerTail n c p := by
  simp only [pbLowerTail]
  let f : Finset (Fin n) → Finset (Fin (n + 1)) := fun s ↦ s.map Fin.castSuccEmb
  have hlast : ∀ s : Finset (Fin (n + 1)), Fin.last n ∈ s →
      (∏ i ∈ s, Fin.snoc p 0 i) * ∏ i ∈ sᶜ, (1 - Fin.snoc p 0 i) = 0 := by
    intro s hs
    rw [Finset.prod_eq_zero hs (by simp), zero_mul]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun s : Finset (Fin (n + 1)) ↦ Fin.last n ∉ s)]
  have hzero : ∑ s ∈ (Finset.univ.filter fun s : Finset (Fin (n + 1)) ↦ s.card ≤ c).filter
      (fun s ↦ ¬ Fin.last n ∉ s),
      (∏ i ∈ s, Fin.snoc p 0 i) * ∏ i ∈ sᶜ, (1 - Fin.snoc p 0 i) = 0 :=
    Finset.sum_eq_zero fun s hs ↦ hlast s (not_not.mp (Finset.mem_filter.mp hs).2)
  rw [hzero, add_zero]
  refine (Finset.sum_bij (fun s _ ↦ f s) ?_ ?_ ?_ ?_).symm
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Finset.card_map,
      Finset.mem_map] at hs ⊢
    refine ⟨hs, ?_⟩
    rintro ⟨a, _, ha⟩
    exact Fin.castSucc_ne_last a ha
  · intro s₁ _ s₂ _ h
    exact Finset.map_injective Fin.castSuccEmb h
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    let s : Finset (Fin n) := Finset.univ.filter fun i ↦ i.castSucc ∈ t
    have hfs : f s = t := by
      ext j
      simp only [f, s, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.coe_castSuccEmb]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hj
        refine Fin.lastCases (fun h ↦ absurd h ht.2) (fun i hi ↦ ⟨i, hi, rfl⟩) j hj
    refine ⟨s, ?_, hfs⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← Finset.card_map Fin.castSuccEmb, show s.map Fin.castSuccEmb = t from hfs]
    exact ht.1
  · intro s _
    have hp1 : ∏ i ∈ f s, Fin.snoc p 0 i = ∏ i ∈ s, p i := by
      simp [f, Finset.prod_map]
    have hcompl : (f s)ᶜ = insert (Fin.last n) (f sᶜ) := by
      ext j
      simp only [f, Finset.mem_compl, Finset.mem_insert, Finset.mem_map, Fin.coe_castSuccEmb]
      refine Fin.lastCases ?_ ?_ j
      · simp [Fin.castSucc_ne_last]
      · intro i
        simp [Fin.castSucc_ne_last]
    have hnot : Fin.last n ∉ f sᶜ := by
      simp only [f, Finset.mem_map, Fin.coe_castSuccEmb, not_exists, not_and]
      intro i _; exact Fin.castSucc_ne_last i
    have hp2 : ∏ i ∈ (f s)ᶜ, (1 - Fin.snoc p 0 i) = ∏ i ∈ sᶜ, (1 - p i) := by
      rw [hcompl, Finset.prod_insert hnot]
      simp [f, Finset.prod_map]
    rw [hp1, hp2]

/-- `binomTail n c p ≥ 0` for `p ∈ [0, 1]`. -/
theorem binomTail_nonneg {n c : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binomTail n c p := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have h1 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

private lemma pbLowerTail_continuous (n c : ℕ) : Continuous (pbLowerTail n c) := by
  have hprod : ∀ s : Finset (Fin n), Continuous fun p : Fin n → ℝ ↦
      (∏ i ∈ s, p i) * ∏ i ∈ sᶜ, (1 - p i) := by
    intro s
    have hp1 : Continuous fun p : Fin n → ℝ ↦ ∏ i ∈ s, p i := by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.prod_empty]; exact continuous_const
      | insert a s ha ih =>
        have : (fun p : Fin n → ℝ ↦ ∏ i ∈ insert a s, p i) =
            fun p ↦ p a * ∏ i ∈ s, p i := by ext p; exact Finset.prod_insert ha
        rw [this]; exact (continuous_apply a).mul ih
    have hp2 : Continuous fun p : Fin n → ℝ ↦ ∏ i ∈ sᶜ, (1 - p i) := by
      induction sᶜ using Finset.induction_on with
      | empty => simp only [Finset.prod_empty]; exact continuous_const
      | insert a t ha ih =>
        have : (fun p : Fin n → ℝ ↦ ∏ i ∈ insert a t, (1 - p i)) =
            fun p ↦ (1 - p a) * ∏ i ∈ t, (1 - p i) := by ext p; exact Finset.prod_insert ha
        rw [this]; exact (continuous_const.sub (continuous_apply a)).mul ih
    exact hp1.mul hp2
  have hsum : ∀ A : Finset (Finset (Fin n)), Continuous fun p : Fin n → ℝ ↦
      ∑ s ∈ A, (∏ i ∈ s, p i) * ∏ i ∈ sᶜ, (1 - p i) := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | insert a A ha ih =>
      have : (fun p : Fin n → ℝ ↦ ∑ s ∈ insert a A, (∏ i ∈ s, p i) * ∏ i ∈ sᶜ, (1 - p i)) =
          fun p ↦ (∏ i ∈ a, p i) * (∏ i ∈ aᶜ, (1 - p i)) +
            ∑ s ∈ A, (∏ i ∈ s, p i) * ∏ i ∈ sᶜ, (1 - p i) := by ext p; exact Finset.sum_insert ha
      rw [this]; exact (hprod a).add ih
  exact hsum _

private def subWeight {n : ℕ} (p : Fin n → ℝ) (i j : Fin n) (t : Finset (Fin n)) : ℝ :=
  (∏ k ∈ t, p k) * ∏ k ∈ ((Finset.univ.erase i).erase j) \ t, (1 - p k)

private def subProb {n : ℕ} (p : Fin n → ℝ) (i j : Fin n) (k : ℕ) : ℝ :=
  ∑ t ∈ ((Finset.univ.erase i).erase j).powersetCard k, subWeight p i j t

private lemma pbLowerTail_term_factor {n : ℕ} (p : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j)
    (s : Finset (Fin n)) :
    (∏ k ∈ s, p k) * ∏ k ∈ sᶜ, (1 - p k) =
      (if i ∈ s then p i else 1 - p i) * (if j ∈ s then p j else 1 - p j) *
        subWeight p i j ((s.erase i).erase j) := by
  let U : Finset (Fin n) := (Finset.univ.erase i).erase j
  let t := (s.erase i).erase j
  have h1 : ∏ k ∈ s, p k = (if i ∈ s then p i else 1) * (if j ∈ s then p j else 1) *
      ∏ k ∈ t, p k := by
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
    · have hje : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
      simp only [hi, hj, ↓reduceIte, t]
      rw [← Finset.mul_prod_erase s p hi, ← Finset.mul_prod_erase (s.erase i) p hje, mul_assoc]
    · have hje : j ∉ s.erase i := fun h ↦ hj (Finset.mem_of_mem_erase h)
      simp only [hi, hj, ↓reduceIte, mul_one, t, Finset.erase_eq_of_notMem hje]
      exact (Finset.mul_prod_erase s p hi).symm
    · have hie : s.erase i = s := Finset.erase_eq_of_notMem hi
      simp only [hi, hj, ↓reduceIte, one_mul, t, hie]
      exact (Finset.mul_prod_erase s p hj).symm
    · have hie : s.erase i = s := Finset.erase_eq_of_notMem hi
      have hje : s.erase j = s := Finset.erase_eq_of_notMem hj
      simp only [hi, hj, ↓reduceIte, one_mul, t, hie, hje]
  have h2 : ∏ k ∈ sᶜ, (1 - p k) = (if i ∈ s then 1 else 1 - p i) *
      (if j ∈ s then 1 else 1 - p j) * ∏ k ∈ U \ t, (1 - p k) := by
    have hUt : U \ t = (sᶜ.erase i).erase j := by
      ext k
      simp only [U, t, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_compl]
      tauto
    rw [hUt]
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
    · have hi' : i ∉ sᶜ := by simp [hi]
      have hj' : j ∉ sᶜ := by simp [hj]
      simp only [hi, hj, ↓reduceIte, one_mul, Finset.erase_eq_of_notMem hi',
        Finset.erase_eq_of_notMem hj']
    · have hi' : i ∉ sᶜ := by simp [hi]
      have hj' : j ∈ sᶜ := by simp [hj]
      simp only [hi, hj, ↓reduceIte, one_mul, Finset.erase_eq_of_notMem hi']
      exact (Finset.mul_prod_erase sᶜ (fun k ↦ 1 - p k) hj').symm
    · have hi' : i ∈ sᶜ := by simp [hi]
      have hj' : j ∉ sᶜ.erase i := by simp [hj]
      simp only [hi, hj, ↓reduceIte, mul_one, Finset.erase_eq_of_notMem hj']
      exact (Finset.mul_prod_erase sᶜ (fun k ↦ 1 - p k) hi').symm
    · have hi' : i ∈ sᶜ := by simp [hi]
      have hj' : j ∈ sᶜ.erase i := Finset.mem_erase.mpr ⟨hij.symm, by simp [hj]⟩
      simp only [hi, hj, ↓reduceIte]
      rw [← Finset.mul_prod_erase sᶜ (fun k ↦ 1 - p k) hi',
        ← Finset.mul_prod_erase (sᶜ.erase i) (fun k ↦ 1 - p k) hj', mul_assoc]
  rw [h1, h2]
  simp only [subWeight, U, t]
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp only [hi, hj, ↓reduceIte] <;> ring

private lemma pbLowerTail_decomp {n c : ℕ} (p : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    pbLowerTail n c p =
      (∑ k ∈ Finset.range (c - 1), if 2 ≤ c then subProb p i j k else 0) +
      (if 1 ≤ c then (1 - p i * p j) * subProb p i j (c - 1) else 0) +
      (1 - p i) * (1 - p j) * subProb p i j c := by
  let U : Finset (Fin n) := (Finset.univ.erase i).erase j
  have hiU : i ∉ U := by simp [U]
  have hjU : j ∉ U := by simp [U]
  have hgroup : pbLowerTail n c p =
      ∑ t ∈ U.powerset,
        (if t.card + 2 ≤ c then 1
         else if t.card + 1 = c then 1 - p i * p j
         else if t.card = c then (1 - p i) * (1 - p j)
         else 0) * subWeight p i j t := by
    simp only [pbLowerTail]
    have hmap : ∀ t ∈ U.powerset,
        (∑ s ∈ (Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card ≤ c)).filter
            (fun s ↦ (s.erase i).erase j = t),
          (∏ k ∈ s, p k) * ∏ k ∈ sᶜ, (1 - p k)) =
        (if t.card + 2 ≤ c then 1
         else if t.card + 1 = c then 1 - p i * p j
         else if t.card = c then (1 - p i) * (1 - p j)
         else 0) * subWeight p i j t := by
      intro t ht
      rw [Finset.mem_powerset] at ht
      have hit : i ∉ t := fun h ↦ hiU (ht h)
      have hjt : j ∉ t := fun h ↦ hjU (ht h)
      have h4 : (Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card ≤ c)).filter
          (fun s ↦ (s.erase i).erase j = t) =
          ({t, insert i t, insert j t, insert i (insert j t)} : Finset (Finset (Fin n))).filter
            (fun s ↦ s.card ≤ c) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hc, rfl⟩
          refine ⟨?_, hc⟩
          by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
          · right; right; right
            ext k; simp only [Finset.mem_insert, Finset.mem_erase]
            by_cases hki : k = i <;> by_cases hkj : k = j <;>
              simp [hki, hkj, hi, hj, hij, hij.symm]
          · right; left
            ext k; simp only [Finset.mem_insert, Finset.mem_erase]
            by_cases hki : k = i <;> by_cases hkj : k = j <;>
              simp [hki, hkj, hi, hj, hij, hij.symm]
          · right; right; left
            ext k; simp only [Finset.mem_insert, Finset.mem_erase]
            by_cases hki : k = i <;> by_cases hkj : k = j <;>
              simp [hki, hkj, hi, hj, hij, hij.symm]
          · left
            ext k; simp only [Finset.mem_erase]
            by_cases hki : k = i <;> by_cases hkj : k = j <;>
              simp [hki, hkj, hi, hj, hij, hij.symm]
        · rintro ⟨hmem, hc⟩
          refine ⟨hc, ?_⟩
          have hi_jt : i ∉ insert j t := by simp [hit, hij]
          rcases hmem with rfl | rfl | rfl | rfl
          · rw [Finset.erase_eq_of_notMem hit, Finset.erase_eq_of_notMem hjt]
          · rw [Finset.erase_insert hit, Finset.erase_eq_of_notMem hjt]
          · rw [Finset.erase_eq_of_notMem hi_jt, Finset.erase_insert hjt]
          · rw [Finset.erase_insert hi_jt, Finset.erase_insert hjt]
      rw [h4]
      have hd10 : (insert i t).card = t.card + 1 := Finset.card_insert_of_notMem hit
      have hd01 : (insert j t).card = t.card + 1 := Finset.card_insert_of_notMem hjt
      have hd11 : (insert i (insert j t)).card = t.card + 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hit, hij]), Finset.card_insert_of_notMem hjt]
      have hne01 : t ≠ insert i t := fun h ↦ by
        have : i ∈ t := by rw [h]; exact Finset.mem_insert_self i t
        exact hit this
      have hne02 : t ≠ insert j t := fun h ↦ by
        have : j ∈ t := by rw [h]; exact Finset.mem_insert_self j t
        exact hjt this
      have hne03 : t ≠ insert i (insert j t) := fun h ↦ by
        have : i ∈ t := by rw [h]; exact Finset.mem_insert_self i _
        exact hit this
      have hne12 : insert i t ≠ insert j t := fun h ↦ by
        have : i ∈ insert j t := by rw [← h]; exact Finset.mem_insert_self i t
        simp [hij, hit] at this
      have hne13 : insert i t ≠ insert i (insert j t) := fun h ↦ by
        have : j ∈ insert i t := by
          rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self j t)
        simp [hij.symm, hjt] at this
      have hne23 : insert j t ≠ insert i (insert j t) := fun h ↦ by
        have : i ∈ insert j t := by rw [h]; exact Finset.mem_insert_self i _
        simp [hij, hit] at this
      rw [Finset.sum_filter,
        Finset.sum_insert (by simp [hne01, hne02, hne03]),
        Finset.sum_insert (by simp [hne12, hne13]),
        Finset.sum_insert (by simp [hne23]), Finset.sum_singleton]
      have hw00 : (∏ k ∈ t, p k) * ∏ k ∈ tᶜ, (1 - p k) =
          (1 - p i) * (1 - p j) * subWeight p i j t := by
        rw [pbLowerTail_term_factor p hij t,
          Finset.erase_eq_of_notMem hit, Finset.erase_eq_of_notMem hjt]
        simp [hit, hjt]
      have hw10 : (∏ k ∈ insert i t, p k) * ∏ k ∈ (insert i t)ᶜ, (1 - p k) =
          p i * (1 - p j) * subWeight p i j t := by
        rw [pbLowerTail_term_factor p hij (insert i t),
          Finset.erase_insert hit, Finset.erase_eq_of_notMem hjt]
        simp [hjt, hij.symm]
      have hi_jt : i ∉ insert j t := by simp [hit, hij]
      have hw01 : (∏ k ∈ insert j t, p k) * ∏ k ∈ (insert j t)ᶜ, (1 - p k) =
          (1 - p i) * p j * subWeight p i j t := by
        rw [pbLowerTail_term_factor p hij (insert j t),
          Finset.erase_eq_of_notMem hi_jt, Finset.erase_insert hjt]
        simp [hit, hij]
      have hw11 : (∏ k ∈ insert i (insert j t), p k) * ∏ k ∈ (insert i (insert j t))ᶜ, (1 - p k) =
          p i * p j * subWeight p i j t := by
        rw [pbLowerTail_term_factor p hij (insert i (insert j t)),
          Finset.erase_insert hi_jt, Finset.erase_insert hjt]
        simp
      rw [hd10, hd01, hd11, hw00, hw10, hw01, hw11]
      split_ifs <;> try omega
      all_goals ring
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun s : Finset (Fin n) ↦ (s.erase i).erase j)
      (t := U.powerset) (fun s _ ↦ Finset.mem_powerset.mpr fun k hk ↦ by
        simp only [U, Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢; exact ⟨hk.1, hk.2.1⟩)]
    exact Finset.sum_congr rfl hmap
  rw [hgroup]
  have hpow : U.powerset = (Finset.range (U.card + 1)).biUnion fun k ↦ U.powersetCard k := by
    ext t
    simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨fun ht ↦ ⟨t.card, Nat.lt_succ_of_le (Finset.card_le_card ht), ht, rfl⟩,
      fun ⟨_, _, ht, _⟩ ↦ ht⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (U.card + 1)) : Set ℕ)
      (fun k ↦ U.powersetCard k) := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro t ha hb
    rw [Finset.mem_powersetCard] at ha hb
    exact hab (ha.2.symm.trans hb.2)
  rw [hpow, Finset.sum_biUnion hdisj]
  have hterm_k : ∀ k : ℕ,
      (∑ t ∈ U.powersetCard k,
        (if t.card + 2 ≤ c then 1
         else if t.card + 1 = c then 1 - p i * p j
         else if t.card = c then (1 - p i) * (1 - p j)
         else 0) * subWeight p i j t) =
      (if k + 2 ≤ c then 1
       else if k + 1 = c then 1 - p i * p j
       else if k = c then (1 - p i) * (1 - p j)
       else 0) * subProb p i j k := by
    intro k
    rw [subProb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [(Finset.mem_powersetCard.mp ht).2]
  simp only [hterm_k]
  have hsub_zero : ∀ k, U.card < k → subProb p i j k = 0 := by
    intro k hk
    simp only [subProb]
    rw [Finset.powersetCard_eq_empty.mpr hk, Finset.sum_empty]
  let N := max (U.card + 1) (c + 1)
  have hext : ∀ (M : ℕ) (f : ℕ → ℝ), (∀ k ≥ M, f k = 0) → ∀ M' ≥ M,
      ∑ k ∈ Finset.range M, f k = ∑ k ∈ Finset.range M', f k := by
    intro M f hf M' hM'
    exact Finset.sum_subset (Finset.range_mono hM') fun k _ hk ↦
      hf k (by simp only [Finset.mem_range] at hk; omega)
  have h0 : ∑ k ∈ Finset.range (U.card + 1),
      (if k + 2 ≤ c then 1
       else if k + 1 = c then 1 - p i * p j
       else if k = c then (1 - p i) * (1 - p j)
       else 0) * subProb p i j k =
      ∑ k ∈ Finset.range (c + 1),
      (if k + 2 ≤ c then 1
       else if k + 1 = c then 1 - p i * p j
       else if k = c then (1 - p i) * (1 - p j)
       else 0) * subProb p i j k := by
    have h1 := hext (U.card + 1) (fun k ↦ (if k + 2 ≤ c then 1
        else if k + 1 = c then 1 - p i * p j
        else if k = c then (1 - p i) * (1 - p j)
        else 0) * subProb p i j k)
      (fun k hk ↦ by rw [hsub_zero k (by omega), mul_zero]) N (le_max_left _ _)
    have h2 := hext (c + 1) (fun k ↦ (if k + 2 ≤ c then 1
        else if k + 1 = c then 1 - p i * p j
        else if k = c then (1 - p i) * (1 - p j)
        else 0) * subProb p i j k)
      (fun k hk ↦ by
        have : ¬ (k + 2 ≤ c) ∧ ¬ (k + 1 = c) ∧ ¬ (k = c) := by omega
        simp [this.1, this.2.1, this.2.2]) N (le_max_right _ _)
    exact h1.trans h2.symm
  rw [h0]
  rcases c with _ | _ | c
  · simp
  · simp [Finset.sum_range_succ]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hlow : ∑ k ∈ Finset.range (c + 1),
        (if k + 2 ≤ c + 2 then 1
         else if k + 1 = c + 2 then 1 - p i * p j
         else if k = c + 2 then (1 - p i) * (1 - p j)
         else 0) * subProb p i j k =
        ∑ k ∈ Finset.range (c + 1), subProb p i j k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hle : k + 2 ≤ c + 2 := by omega
      simp [hle]
    rw [hlow]
    have h1 : ¬ ((c + 1) + 2 ≤ c + 2) := by omega
    have h2 : ¬ ((c + 2) + 2 ≤ c + 2) := by omega
    simp [h1, h2]

private lemma pbLowerTail_update_swap {n c : ℕ} (p : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j)
    (ε : ℝ) :
    let p' := Function.update (Function.update p i (p i + ε)) j (p j - ε)
    pbLowerTail n c p' - pbLowerTail n c p =
      ε * (p j - p i - ε) * (subProb p i j c - if 1 ≤ c then subProb p i j (c - 1) else 0) := by
  intro p'
  have hsp : ∀ k, subProb p' i j k = subProb p i j k := by
    intro k
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_powersetCard] at ht
    simp only [subWeight]
    congr 1
    · refine Finset.prod_congr rfl fun m hm ↦ ?_
      have hmU := ht.1 hm
      simp only [Finset.mem_erase] at hmU
      simp [p', Function.update_of_ne hmU.1, Function.update_of_ne hmU.2.1]
    · refine Finset.prod_congr rfl fun m hm ↦ ?_
      simp only [Finset.mem_sdiff, Finset.mem_erase] at hm
      simp [p', Function.update_of_ne hm.1.1, Function.update_of_ne hm.1.2.1]
  have hpi : p' i = p i + ε := by simp [p', Function.update_of_ne hij]
  have hpj : p' j = p j - ε := by simp [p']
  rw [pbLowerTail_decomp p' hij, pbLowerTail_decomp p hij]
  simp only [hsp, hpi, hpj]
  split_ifs <;> ring

private lemma sum_update_swap {n : ℕ} (p : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) (ε : ℝ) :
    ∑ k, Function.update (Function.update p i (p i + ε)) j (p j - ε) k = ∑ k, p k := by
  let p' := Function.update (Function.update p i (p i + ε)) j (p j - ε)
  have hji : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  have h1 : ∑ k, p' k = (p j - ε) + (p i + ε) +
      ∑ k ∈ (Finset.univ.erase j).erase i, p k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ hji, ← add_assoc]
    have hp'j : p' j = p j - ε := by simp [p']
    have hp'i : p' i = p i + ε := by simp [p', Function.update_of_ne hij]
    rw [hp'j, hp'i]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [p', Function.update_of_ne hkj, Function.update_of_ne hki]
  have h2 : ∑ k, p k = p j + p i + ∑ k ∈ (Finset.univ.erase j).erase i, p k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ hji, ← add_assoc]
  linarith

private lemma subProb_three_values {n : ℕ} (p : Fin n → ℝ) (i j : Fin n)
    {q : ℝ} (hval : ∀ k, p k = 0 ∨ p k = 1 ∨ p k = q)
    (hq0 : 0 < q) (hq1 : q < 1) :
    let U := (Finset.univ.erase i).erase j
    let s' := (U.filter fun k ↦ p k = 1).card
    let m' := (U.filter fun k ↦ p k = q).card
    ∀ k : ℕ, subProb p i j k =
      if s' ≤ k then (m'.choose (k - s') : ℝ) * q ^ (k - s') * (1 - q) ^ (m' - (k - s'))
      else 0 := by
  intro U s' m' k
  let S1 := U.filter fun a ↦ p a = 1
  let Sq := U.filter fun a ↦ p a = q
  let S0 := U.filter fun a ↦ p a = 0
  have hs'_eq : s' = S1.card := rfl
  have hm'_eq : m' = Sq.card := rfl
  have hdisj1q : Disjoint S1 Sq := by
    rw [Finset.disjoint_left]
    intro a h1 hq
    simp only [S1, Sq, Finset.mem_filter] at h1 hq
    linarith [h1.2, hq.2]
  have hrec : ∀ t : Finset (Fin n), t ⊆ U → S1 ⊆ t → Disjoint S0 t → t = S1 ∪ (t ∩ Sq) := by
    intro t htu h1 hd
    ext a
    simp only [Finset.mem_union, Finset.mem_inter, S1, Sq, Finset.mem_filter]
    constructor
    · intro hat
      have haU := htu hat
      rcases hval a with h0 | h1' | hq
      · exfalso; exact Finset.disjoint_left.mp hd (Finset.mem_filter.mpr ⟨haU, h0⟩) hat
      · exact Or.inl ⟨haU, h1'⟩
      · exact Or.inr ⟨hat, haU, hq⟩
    · rintro (h1' | ⟨hat, _⟩)
      · exact h1 (Finset.mem_filter.mpr h1')
      · exact hat
  have hsubW : ∀ t ∈ U.powersetCard k,
      subWeight p i j t =
        if S1 ⊆ t ∧ Disjoint S0 t then q ^ (k - s') * (1 - q) ^ (m' - (k - s')) else 0 := by
    intro t ht
    rw [Finset.mem_powersetCard] at ht
    split_ifs with hgood
    · have ht_split := hrec t ht.1 hgood.1 hgood.2
      have hdisj_t : Disjoint S1 (t ∩ Sq) := hdisj1q.mono_right Finset.inter_subset_right
      have hcard_tSq : (t ∩ Sq).card = k - s' := by
        have h := congrArg Finset.card ht_split
        rw [ht.2, Finset.card_union_of_disjoint hdisj_t] at h
        omega
      have hut_split : U \ t = S0 ∪ (Sq \ t) := by
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_union, S0, Sq, Finset.mem_filter]
        constructor
        · rintro ⟨haU, hat⟩
          rcases hval a with h0 | h1 | hq
          · exact Or.inl ⟨haU, h0⟩
          · exfalso; exact hat (hgood.1 (Finset.mem_filter.mpr ⟨haU, h1⟩))
          · exact Or.inr ⟨⟨haU, hq⟩, hat⟩
        · rintro (⟨haU, h0⟩ | ⟨⟨haU, _⟩, hat⟩)
          · exact ⟨haU, fun hat ↦
              Finset.disjoint_left.mp hgood.2 (Finset.mem_filter.mpr ⟨haU, h0⟩) hat⟩
          · exact ⟨haU, hat⟩
      have hdisj_ut : Disjoint S0 (Sq \ t) := by
        rw [Finset.disjoint_left]
        intro a h0 hq
        simp only [S0, Sq, Finset.mem_sdiff, Finset.mem_filter] at h0 hq
        linarith [h0.2, hq.1.2]
      have hcard_Sq_sdiff : (Sq \ t).card = m' - (k - s') := by
        have hpart : (Sq ∩ t).card + (Sq \ t).card = Sq.card := Finset.card_inter_add_card_sdiff _ _
        rw [Finset.inter_comm, hcard_tSq] at hpart
        omega
      change (∏ a ∈ t, p a) * ∏ a ∈ U \ t, (1 - p a) = _
      rw [hut_split, Finset.prod_union hdisj_ut]
      conv_lhs => arg 1; rw [ht_split, Finset.prod_union hdisj_t]
      have hp1 : ∏ a ∈ S1, p a = 1 :=
        Finset.prod_eq_one fun a ha ↦ (Finset.mem_filter.mp ha).2
      have hpq : ∏ a ∈ t ∩ Sq, p a = q ^ (k - s') := by
        rw [← hcard_tSq, ← Finset.prod_const]
        exact Finset.prod_congr rfl fun a ha ↦ (Finset.mem_filter.mp (Finset.mem_inter.mp ha).2).2
      have hp0 : ∏ a ∈ S0, (1 - p a) = 1 :=
        Finset.prod_eq_one fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2, sub_zero]
      have hpq' : ∏ a ∈ Sq \ t, (1 - p a) = (1 - q) ^ (m' - (k - s')) := by
        rw [← hcard_Sq_sdiff, ← Finset.prod_const]
        exact Finset.prod_congr rfl fun a ha ↦ by
          rw [(Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2]
      rw [hp1, hpq, hp0, hpq', one_mul, one_mul]
    · simp only [subWeight]
      by_cases h1 : S1 ⊆ t
      · have hnd : ¬ Disjoint S0 t := fun hd ↦ hgood ⟨h1, hd⟩
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨a, ha0, hat⟩ := hnd
        rw [Finset.prod_eq_zero hat (Finset.mem_filter.mp ha0).2, zero_mul]
      · obtain ⟨a, ha1, hat⟩ := Finset.not_subset.mp h1
        have haU : a ∈ U := (Finset.mem_filter.mp ha1).1
        rw [Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨haU, hat⟩)
          (by rw [(Finset.mem_filter.mp ha1).2, sub_self]), mul_zero]
  simp only [subProb]
  rw [Finset.sum_congr rfl hsubW, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul]
  split_ifs with hsk
  · have hbij : ((U.powersetCard k).filter fun t ↦ S1 ⊆ t ∧ Disjoint S0 t).card =
        (Sq.powersetCard (k - s')).card := by
      refine Finset.card_bij (fun t _ ↦ t ∩ Sq) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_powersetCard] at ht
        refine Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, ?_⟩
        have hcard := congrArg Finset.card (hrec t ht.1.1 ht.2.1 ht.2.2)
        have hdj := hdisj1q.mono_right (Finset.inter_subset_right (s₁ := t))
        rw [ht.1.2, Finset.card_union_of_disjoint hdj] at hcard
        omega
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_filter, Finset.mem_powersetCard] at ht₁ ht₂
        rw [hrec t₁ ht₁.1.1 ht₁.2.1 ht₁.2.2, hrec t₂ ht₂.1.1 ht₂.2.1 ht₂.2.2, heq]
      · intro A hA
        rw [Finset.mem_powersetCard] at hA
        have hdA : Disjoint S1 A := hdisj1q.mono_right hA.1
        refine ⟨S1 ∪ A, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.union_subset (Finset.filter_subset _ _)
            (hA.1.trans (Finset.filter_subset _ _)), ?_⟩, Finset.subset_union_left, ?_⟩
          · rw [Finset.card_union_of_disjoint hdA, hA.2]; omega
          · rw [Finset.disjoint_left]
            intro a ha0 haU
            simp only [S0, Finset.mem_filter] at ha0
            rcases Finset.mem_union.mp haU with h1 | hAq
            · linarith [(Finset.mem_filter.mp h1).2, ha0.2]
            · linarith [(Finset.mem_filter.mp (hA.1 hAq)).2, ha0.2]
        · ext a
          simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨h, hAq⟩ ↦ h.elim
              (fun h1 ↦ absurd hAq (Finset.disjoint_left.mp hdisj1q h1)) id,
            fun hAa ↦ ⟨Or.inr hAa, hA.1 hAa⟩⟩
    rw [hbij, Finset.card_powersetCard, ← hm'_eq, mul_assoc]
  · have hemp : (U.powersetCard k).filter (fun t ↦ S1 ⊆ t ∧ Disjoint S0 t) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro t ht hgood
      have hcard := Finset.card_le_card hgood.1
      rw [(Finset.mem_powersetCard.mp ht).2] at hcard
      exact hsk hcard
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul]

private lemma binom_diff_pos {m c s : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hsc : s ≤ c) (hcm : c - s ≤ m) (hmean : ((c - s : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) * q) :
    (if 1 ≤ c then
      (if s ≤ c - 1 then
        (m.choose (c - 1 - s) : ℝ) * q ^ (c - 1 - s) * (1 - q) ^ (m - (c - 1 - s))
       else 0)
     else 0) <
    (m.choose (c - s) : ℝ) * q ^ (c - s) * (1 - q) ^ (m - (c - s)) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  by_cases heq : s = c
  · subst heq
    have hlt : ¬ (s ≤ s - 1) ∨ ¬ (1 ≤ s) := by omega
    have hlhs : (if 1 ≤ s then
        (if s ≤ s - 1 then
          (m.choose (s - 1 - s) : ℝ) * q ^ (s - 1 - s) * (1 - q) ^ (m - (s - 1 - s))
         else 0)
       else 0) = 0 := by
      rcases hlt with h | h <;> simp [h]
    rw [hlhs, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
    positivity
  · have hc1 : 1 ≤ c := by omega
    have hsc1 : s ≤ c - 1 := by omega
    simp only [hc1, hsc1, ↓reduceIte]
    set a := c - s
    have ha1 : 1 ≤ a := by omega
    have ha_pred : c - 1 - s = a - 1 := by omega
    rw [ha_pred]
    have hch : (m.choose a : ℝ) * (a : ℝ) = (m.choose (a - 1) : ℝ) * ((m - (a - 1) : ℕ) : ℝ) := by
      have hnat : a * m.choose a = (m - (a - 1)) * m.choose (a - 1) := by
        have := Nat.choose_succ_right_eq m (a - 1)
        have ha' : a - 1 + 1 = a := by omega
        rw [ha'] at this
        linarith
      exact_mod_cast (by linarith : m.choose a * a = m.choose (a - 1) * (m - (a - 1)))
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    suffices hmul : (m.choose (a - 1) : ℝ) * q ^ (a - 1) * (1 - q) ^ (m - (a - 1)) * (a : ℝ) <
        (m.choose a : ℝ) * q ^ a * (1 - q) ^ (m - a) * (a : ℝ) from
      lt_of_mul_lt_mul_right hmul (le_of_lt ha_pos)
    have hpq : q ^ a = q ^ (a - 1) * q := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
    have hp1q : (1 - q) ^ (m - (a - 1)) = (1 - q) ^ (m - a) * (1 - q) := by
      conv_lhs => rw [show m - (a - 1) = (m - a) + 1 by omega, pow_succ]
    rw [hpq, hp1q]
    have hfactor : (m.choose a : ℝ) * (q ^ (a - 1) * q) * (1 - q) ^ (m - a) * (a : ℝ) -
        (m.choose (a - 1) : ℝ) * q ^ (a - 1) * ((1 - q) ^ (m - a) * (1 - q)) * (a : ℝ) =
        (m.choose (a - 1) : ℝ) * q ^ (a - 1) * (1 - q) ^ (m - a) *
          (((m + 1 : ℕ) : ℝ) * q - (a : ℝ)) := by
      have hm_cast : ((m - (a - 1) : ℕ) : ℝ) = (m : ℝ) + 1 - (a : ℝ) := by
        have : m - (a - 1) + a = m + 1 := by omega
        have h' : ((m - (a - 1) : ℕ) : ℝ) + (a : ℝ) = (m : ℝ) + 1 := by exact_mod_cast this
        linarith
      calc (m.choose a : ℝ) * (q ^ (a - 1) * q) * (1 - q) ^ (m - a) * (a : ℝ) -
            (m.choose (a - 1) : ℝ) * q ^ (a - 1) * ((1 - q) ^ (m - a) * (1 - q)) * (a : ℝ)
          = ((m.choose a : ℝ) * (a : ℝ)) * q ^ (a - 1) * q * (1 - q) ^ (m - a) -
            (m.choose (a - 1) : ℝ) * q ^ (a - 1) * (1 - q) ^ (m - a) * (1 - q) * (a : ℝ) := by
              ring
        _ = (m.choose (a - 1) : ℝ) * ((m - (a - 1) : ℕ) : ℝ) * q ^ (a - 1) * q *
              (1 - q) ^ (m - a) -
            (m.choose (a - 1) : ℝ) * q ^ (a - 1) * (1 - q) ^ (m - a) * (1 - q) * (a : ℝ) := by
              rw [hch]
        _ = (m.choose (a - 1) : ℝ) * q ^ (a - 1) * (1 - q) ^ (m - a) *
              (((m + 1 : ℕ) : ℝ) * q - (a : ℝ)) := by
              rw [hm_cast]; push_cast; ring
    have hch_pos : (0 : ℝ) < (m.choose (a - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : a - 1 ≤ m)
    have hdiff_pos : 0 < ((m + 1 : ℕ) : ℝ) * q - (a : ℝ) := sub_pos.mpr hmean
    have hprod_pos : 0 < (m.choose (a - 1) : ℝ) * q ^ (a - 1) * (1 - q) ^ (m - a) *
        (((m + 1 : ℕ) : ℝ) * q - (a : ℝ)) := by positivity
    linarith

private lemma pbLowerTail_three_values_eq {n c : ℕ} (p : Fin n → ℝ)
    {q : ℝ} (hval : ∀ k, p k = 0 ∨ p k = 1 ∨ p k = q) (hq0 : 0 < q) (hq1 : q < 1) :
    let s := (Finset.univ.filter fun k ↦ p k = 1).card
    let m := (Finset.univ.filter fun k ↦ p k = q).card
    pbLowerTail n c p = if s ≤ c then binomTail m (c - s) q else 0 := by
  intro s m
  let S1 := Finset.univ.filter fun k : Fin n ↦ p k = 1
  let Sq := Finset.univ.filter fun k : Fin n ↦ p k = q
  let S0 := Finset.univ.filter fun k : Fin n ↦ p k = 0
  have hs_eq : s = S1.card := rfl
  have hm_eq : m = Sq.card := rfl
  have hdisj1q : Disjoint S1 Sq := by
    rw [Finset.disjoint_left]
    intro a h1 hq
    simp only [S1, Sq, Finset.mem_filter] at h1 hq
    linarith [h1.2, hq.2]
  have hrec : ∀ t : Finset (Fin n), S1 ⊆ t → Disjoint S0 t → t = S1 ∪ (t ∩ Sq) := by
    intro t h1 hd
    ext a
    simp only [Finset.mem_union, Finset.mem_inter, S1, Sq, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro hat
      rcases hval a with h0 | h1' | hq
      · exfalso; exact Finset.disjoint_left.mp hd (by simp [S0, h0]) hat
      · exact Or.inl h1'
      · exact Or.inr ⟨hat, hq⟩
    · rintro (h1' | ⟨hat, _⟩)
      · exact h1 (by simp [S1, h1'])
      · exact hat
  have hterm : ∀ t : Finset (Fin n),
      (∏ a ∈ t, p a) * ∏ a ∈ tᶜ, (1 - p a) =
        if S1 ⊆ t ∧ Disjoint S0 t then
          q ^ (t.card - s) * (1 - q) ^ (m - (t.card - s))
        else 0 := by
    intro t
    split_ifs with hgood
    · have ht_eq := hrec t hgood.1 hgood.2
      have hdisj_t : Disjoint S1 (t ∩ Sq) := hdisj1q.mono_right Finset.inter_subset_right
      have hcard_tSq : (t ∩ Sq).card = t.card - s := by
        have h := congrArg Finset.card ht_eq
        rw [Finset.card_union_of_disjoint hdisj_t] at h
        omega
      have htc_eq : tᶜ = S0 ∪ (Sq \ t) := by
        ext a
        simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff, S0, Sq, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · intro hat
          rcases hval a with h0 | h1 | hq
          · exact Or.inl h0
          · exfalso; exact hat (hgood.1 (by simp [S1, h1]))
          · exact Or.inr ⟨hq, hat⟩
        · rintro (h0 | ⟨_, hat⟩)
          · exact fun hat ↦ Finset.disjoint_left.mp hgood.2 (by simp [S0, h0]) hat
          · exact hat
      have hdisj_tc : Disjoint S0 (Sq \ t) := by
        rw [Finset.disjoint_left]
        intro a h0 hq
        simp only [S0, Sq, Finset.mem_sdiff, Finset.mem_filter] at h0 hq
        linarith [h0.2, hq.1.2]
      have hcard_sdiff : (Sq \ t).card = m - (t.card - s) := by
        have hpart := Finset.card_inter_add_card_sdiff Sq t
        rw [Finset.inter_comm, hcard_tSq] at hpart
        omega
      rw [htc_eq, Finset.prod_union hdisj_tc]
      conv_lhs => arg 1; rw [ht_eq, Finset.prod_union hdisj_t]
      have hp1 : ∏ a ∈ S1, p a = 1 :=
        Finset.prod_eq_one fun a ha ↦ (Finset.mem_filter.mp ha).2
      have hpq : ∏ a ∈ t ∩ Sq, p a = q ^ (t.card - s) := by
        rw [← hcard_tSq, ← Finset.prod_const]
        exact Finset.prod_congr rfl fun a ha ↦ (Finset.mem_filter.mp (Finset.mem_inter.mp ha).2).2
      have hp0 : ∏ a ∈ S0, (1 - p a) = 1 :=
        Finset.prod_eq_one fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2, sub_zero]
      have hpq' : ∏ a ∈ Sq \ t, (1 - p a) = (1 - q) ^ (m - (t.card - s)) := by
        rw [← hcard_sdiff, ← Finset.prod_const]
        exact Finset.prod_congr rfl fun a ha ↦ by
          rw [(Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2]
      rw [hp1, hpq, hp0, hpq', one_mul, one_mul]
    · by_cases h1 : S1 ⊆ t
      · have hnd : ¬ Disjoint S0 t := fun hd ↦ hgood ⟨h1, hd⟩
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨a, ha0, hat⟩ := hnd
        rw [Finset.prod_eq_zero hat (Finset.mem_filter.mp ha0).2, zero_mul]
      · obtain ⟨a, ha1, hat⟩ := Finset.not_subset.mp h1
        rw [Finset.prod_eq_zero (Finset.mem_compl.mpr hat)
          (by rw [(Finset.mem_filter.mp ha1).2, sub_self]), mul_zero]
  simp only [pbLowerTail]
  rw [Finset.sum_congr rfl (fun t _ ↦ hterm t), Finset.sum_ite, Finset.sum_const_zero, add_zero]
  split_ifs with hsc
  · simp only [binomTail]
    have hbij : ∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) ↦ t.card ≤ c).filter
        (fun t ↦ S1 ⊆ t ∧ Disjoint S0 t), q ^ (t.card - s) * (1 - q) ^ (m - (t.card - s)) =
        ∑ A ∈ Sq.powerset.filter (fun A ↦ A.card ≤ c - s), q ^ A.card * (1 - q) ^ (m - A.card) := by
      refine Finset.sum_bij (fun t _ ↦ t ∩ Sq) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset] at ht ⊢
        refine ⟨Finset.inter_subset_right, ?_⟩
        have hcard : S1.card + (t ∩ Sq).card ≤ t.card := by
          rw [← Finset.card_union_of_disjoint (hdisj1q.mono_right Finset.inter_subset_right)]
          exact Finset.card_le_card (Finset.union_subset ht.2.1 Finset.inter_subset_left)
        omega
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
        rw [hrec t₁ ht₁.2.1 ht₁.2.2, hrec t₂ ht₂.2.1 ht₂.2.2, heq]
      · intro A hA
        simp only [Finset.mem_filter, Finset.mem_powerset] at hA
        have hdA : Disjoint S1 A := hdisj1q.mono_right hA.1
        refine ⟨S1 ∪ A, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, Finset.subset_union_left, ?_⟩
          · rw [Finset.card_union_of_disjoint hdA]; omega
          · rw [Finset.disjoint_left]
            intro a ha0 haU
            simp only [S0, Finset.mem_filter] at ha0
            rcases Finset.mem_union.mp haU with h1 | hAq
            · linarith [(Finset.mem_filter.mp h1).2, ha0.2]
            · linarith [(Finset.mem_filter.mp (hA.1 hAq)).2, ha0.2]
        · ext a
          simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨h, hAq⟩ ↦ h.elim
              (fun h1 ↦ absurd hAq (Finset.disjoint_left.mp hdisj1q h1)) id,
            fun hAa ↦ ⟨Or.inr hAa, hA.1 hAa⟩⟩
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        have hcard := congrArg Finset.card (hrec t ht.2.1 ht.2.2)
        rw [Finset.card_union_of_disjoint (hdisj1q.mono_right Finset.inter_subset_right)] at hcard
        have heq : (t ∩ Sq).card = t.card - s := by omega
        rw [heq]
    rw [hbij]
    have hpart : Sq.powerset.filter (fun A ↦ A.card ≤ c - s) =
        (Finset.range (c - s + 1)).biUnion fun k ↦ Sq.powersetCard k := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard]
      exact ⟨fun ⟨hA, hc⟩ ↦ ⟨A.card, Nat.lt_succ_of_le hc, hA, rfl⟩,
        fun ⟨_, hk, hA, heq⟩ ↦ ⟨hA, by omega⟩⟩
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hconst : ∀ A ∈ Sq.powersetCard k,
          q ^ A.card * (1 - q) ^ (m - A.card) = q ^ k * (1 - q) ^ (m - k) := by
        intro A hA; rw [(Finset.mem_powersetCard.mp hA).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, ← hm_eq,
        nsmul_eq_mul, mul_assoc]
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro A ha hb
      exact hab ((Finset.mem_powersetCard.mp ha).2.symm.trans (Finset.mem_powersetCard.mp hb).2)
  · apply Finset.sum_eq_zero
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    exfalso
    exact hsc (le_trans (Finset.card_le_card ht.2.1) ht.1)

private lemma pbLowerTail_maximizer_structure {n c : ℕ} {μ : ℝ} {p₀ : Fin n → ℝ}
    (hp₀0 : ∀ i, 0 ≤ p₀ i) (hp₀1 : ∀ i, p₀ i ≤ 1) (hsum₀ : ∑ i, p₀ i = μ) :
    ∃ p : Fin n → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧ ∑ i, p i = μ ∧
      pbLowerTail n c p₀ ≤ pbLowerTail n c p ∧
      (∀ p' : Fin n → ℝ, (∀ i, 0 ≤ p' i ∧ p' i ≤ 1) → ∑ i, p' i = μ →
        pbLowerTail n c p' ≤ pbLowerTail n c p) ∧
      ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ i, p i = 0 ∨ p i = 1 ∨ p i = q := by
  let K : Set (Fin n → ℝ) := {p | (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧ ∑ i, p i = μ}
  have hK_sub : K ⊆ Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1 :=
    fun p hp i _ ↦ hp.1 i
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {p : Fin n → ℝ | ∀ i, 0 ≤ p i ∧ p i ≤ 1} := by
      have : {p : Fin n → ℝ | ∀ i, 0 ≤ p i ∧ p i ≤ 1} =
          ⋂ i, {p | 0 ≤ p i} ∩ {p | p i ≤ 1} := by ext; simp
      rw [this]
      exact isClosed_iInter fun i ↦
        (isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_le (continuous_apply i) continuous_const)
    have hsum_cont : Continuous fun p : Fin n → ℝ ↦ ∑ i, p i := by fun_prop
    exact h1.inter (isClosed_eq hsum_cont continuous_const)
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hK_closed hK_sub
  have hK_ne : K.Nonempty := ⟨p₀, fun i ↦ ⟨hp₀0 i, hp₀1 i⟩, hsum₀⟩
  obtain ⟨pM, hpM_mem, hpM_max⟩ :=
    hK_compact.exists_isMaxOn hK_ne (pbLowerTail_continuous n c).continuousOn
  let Kstar : Set (Fin n → ℝ) := {p ∈ K | pbLowerTail n c p = pbLowerTail n c pM}
  have hKs_closed : IsClosed Kstar :=
    hK_closed.inter (isClosed_eq (pbLowerTail_continuous n c) continuous_const)
  have hKs_compact : IsCompact Kstar :=
    hK_compact.of_isClosed_subset hKs_closed fun _ h ↦ h.1
  have hKs_ne : Kstar.Nonempty := ⟨pM, hpM_mem, rfl⟩
  have hsq_cont : Continuous fun p : Fin n → ℝ ↦ ∑ i, (p i) ^ 2 := by fun_prop
  obtain ⟨p, hp_mem, hp_sq⟩ := hKs_compact.exists_isMaxOn hKs_ne hsq_cont.continuousOn
  have hp_max : ∀ p' ∈ K, pbLowerTail n c p' ≤ pbLowerTail n c p := by
    intro p' hp'; rw [hp_mem.2]; exact hpM_max hp'
  have hint_eq : ∀ i j, 0 < p i → p i < 1 → 0 < p j → p j < 1 → p i = p j := by
    intro i j hi0 hi1 hj0 hj1
    by_contra hne
    wlog hlt : p i < p j generalizing i j
    · exact this j i hj0 hj1 hi0 hi1 (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hij : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hlt
    set D := subProb p i j c - if 1 ≤ c then subProb p i j (c - 1) else 0
    have hupd_mem : ∀ ε : ℝ, 0 ≤ p i + ε → p i + ε ≤ 1 → 0 ≤ p j - ε → p j - ε ≤ 1 →
        Function.update (Function.update p i (p i + ε)) j (p j - ε) ∈ K := by
      intro ε h1 h2 h3 h4
      refine ⟨fun k ↦ ?_, (sum_update_swap p hij ε).trans hp_mem.1.2⟩
      by_cases hkj : k = j
      · subst hkj; simp [h3, h4]
      · by_cases hki : k = i
        · subst hki; simp [Function.update_of_ne hij, h1, h2]
        · simp [Function.update_of_ne hkj, Function.update_of_ne hki, hp_mem.1.1 k]
    rcases lt_trichotomy D 0 with hDlt | hDeq | hDgt
    · set δ := min (p i) (1 - p j)
      have hδ : 0 < δ := lt_min hi0 (sub_pos.mpr hj1)
      have hδ1 : δ ≤ p i := min_le_left _ _
      have hδ2 : δ ≤ 1 - p j := min_le_right _ _
      set ε := -δ
      have hmem := hupd_mem ε (by linarith) (by linarith) (by linarith) (by linarith)
      have hdiff : pbLowerTail n c (Function.update (Function.update p i (p i + ε)) j (p j - ε)) -
          pbLowerTail n c p = ε * (p j - p i - ε) * D :=
        pbLowerTail_update_swap (c := c) p hij ε
      have hpos : 0 < ε * (p j - p i - ε) * D := by
        have h1 : ε < 0 := by linarith
        have h2 : 0 < p j - p i - ε := by linarith
        exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos h1 h2) hDlt
      linarith [hp_max _ hmem]
    · set δ := min (p i) (1 - p j)
      have hδ : 0 < δ := lt_min hi0 (sub_pos.mpr hj1)
      have hδ1 : δ ≤ p i := min_le_left _ _
      have hδ2 : δ ≤ 1 - p j := min_le_right _ _
      set ε := -δ
      let p' := Function.update (Function.update p i (p i + ε)) j (p j - ε)
      have hmem : p' ∈ K := hupd_mem ε (by linarith) (by linarith) (by linarith) (by linarith)
      have hdiff : pbLowerTail n c p' - pbLowerTail n c p = ε * (p j - p i - ε) * D :=
        pbLowerTail_update_swap (c := c) p hij ε
      have hFeq : pbLowerTail n c p' = pbLowerTail n c pM := by
        have : pbLowerTail n c p' = pbLowerTail n c p := by
          rw [hDeq, mul_zero] at hdiff; linarith
        rw [this, hp_mem.2]
      have hKs : p' ∈ Kstar := ⟨hmem, hFeq⟩
      have hsq_lt : ∑ k, (p k) ^ 2 < ∑ k, (p' k) ^ 2 := by
        have hji : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
        have h1 : ∑ k, (p k) ^ 2 = (p j) ^ 2 + (p i) ^ 2 +
            ∑ k ∈ (Finset.univ.erase j).erase i, (p k) ^ 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ _ hji, ← add_assoc]
        have h2 : ∑ k, (p' k) ^ 2 = (p j - ε) ^ 2 + (p i + ε) ^ 2 +
            ∑ k ∈ (Finset.univ.erase j).erase i, (p k) ^ 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ _ hji, ← add_assoc]
          have hp'j : p' j = p j - ε := by simp [p']
          have hp'i : p' i = p i + ε := by simp [p', Function.update_of_ne hij]
          rw [hp'j, hp'i]
          congr 1
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hki : k ≠ i := (Finset.mem_erase.mp hk).1
          have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [p', Function.update_of_ne hkj, Function.update_of_ne hki]
        rw [h1, h2]
        nlinarith
      have hsq_le : ∑ k, (p' k) ^ 2 ≤ ∑ k, (p k) ^ 2 := hp_sq hKs
      linarith
    · set ε := (p j - p i) / 2 with hε_def
      have hε : 0 < ε := by linarith
      have hmem := hupd_mem ε (by linarith) (by linarith) (by linarith) (by linarith)
      have hdiff : pbLowerTail n c (Function.update (Function.update p i (p i + ε)) j (p j - ε)) -
          pbLowerTail n c p = ε * (p j - p i - ε) * D :=
        pbLowerTail_update_swap (c := c) p hij ε
      have hpos : 0 < ε * (p j - p i - ε) * D :=
        mul_pos (mul_pos hε (by linarith)) hDgt
      linarith [hp_max _ hmem]
  refine ⟨p, hp_mem.1.1, hp_mem.1.2, hp_max p₀ ⟨fun i ↦ ⟨hp₀0 i, hp₀1 i⟩, hsum₀⟩,
    fun p' h1 h2 ↦ hp_max p' ⟨h1, h2⟩, ?_⟩
  by_cases hex : ∃ i, 0 < p i ∧ p i < 1
  · obtain ⟨i₀, hi₀0, hi₀1⟩ := hex
    refine ⟨p i₀, hi₀0, hi₀1, fun i ↦ ?_⟩
    rcases eq_or_lt_of_le (hp_mem.1.1 i).1 with h0 | hpos
    · exact Or.inl h0.symm
    · rcases eq_or_lt_of_le (hp_mem.1.1 i).2 with h1 | hlt1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (hint_eq i i₀ hpos hlt1 hi₀0 hi₀1))
  · push Not at hex
    refine ⟨1 / 2, by norm_num, by norm_num, fun i ↦ ?_⟩
    rcases eq_or_lt_of_le (hp_mem.1.1 i).1 with h0 | hpos
    · exact Or.inl h0.symm
    · exact Or.inr (Or.inl (le_antisymm (hp_mem.1.1 i).2 (hex i hpos)))

private lemma three_values_partition_stats {n : ℕ} (p : Fin n → ℝ) {q μ : ℝ}
    (hsum : ∑ i, p i = μ) (hq0 : 0 < q) (hq1 : q < 1)
    (hval : ∀ i, p i = 0 ∨ p i = 1 ∨ p i = q) :
    let s := (Finset.univ.filter fun k ↦ p k = 1).card
    let m := (Finset.univ.filter fun k ↦ p k = q).card
    let r := (Finset.univ.filter fun k ↦ p k = 0).card
    s + m + r = n ∧ (s : ℝ) + (m : ℝ) * q = μ := by
  intro s m r
  let S1 := Finset.univ.filter fun k : Fin n ↦ p k = 1
  let Sq := Finset.univ.filter fun k : Fin n ↦ p k = q
  let S0 := Finset.univ.filter fun k : Fin n ↦ p k = 0
  have hdisj1q : Disjoint S1 Sq := by
    rw [Finset.disjoint_left]; intro a h1 hq
    simp only [S1, Sq, Finset.mem_filter] at h1 hq; linarith
  have hdisj1q0 : Disjoint (S1 ∪ Sq) S0 := by
    rw [Finset.disjoint_left]; intro a h1q h0
    simp only [S1, Sq, S0, Finset.mem_union, Finset.mem_filter] at h1q h0
    rcases h1q with h1 | hq <;> linarith
  have huniv : S1 ∪ Sq ∪ S0 = Finset.univ := by
    ext a
    simp only [S1, Sq, S0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases hval a with h0 | h1 | hq
    · exact Or.inr h0
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr hq)
  refine ⟨?_, ?_⟩
  · have h := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint hdisj1q0, Finset.card_union_of_disjoint hdisj1q,
      Finset.card_univ, Fintype.card_fin] at h
    exact h
  · rw [← hsum, ← huniv, Finset.sum_union hdisj1q0, Finset.sum_union hdisj1q]
    have h1 : ∑ a ∈ S1, p a = (s : ℝ) := by
      rw [Finset.sum_congr rfl fun a ha ↦ (Finset.mem_filter.mp ha).2, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    have hq' : ∑ a ∈ Sq, p a = (m : ℝ) * q := by
      rw [Finset.sum_congr rfl fun a ha ↦ (Finset.mem_filter.mp ha).2, Finset.sum_const,
        nsmul_eq_mul]
    have h0 : ∑ a ∈ S0, p a = 0 :=
      Finset.sum_eq_zero fun a ha ↦ (Finset.mem_filter.mp ha).2
    rw [h1, hq', h0, add_zero]

private lemma maximizer_no_zeros {n c : ℕ} {p : Fin n → ℝ} {q μ : ℝ}
    (hp01 : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hsum : ∑ i, p i = μ)
    (hmax : ∀ p' : Fin n → ℝ, (∀ i, 0 ≤ p' i ∧ p' i ≤ 1) → ∑ i, p' i = μ →
      pbLowerTail n c p' ≤ pbLowerTail n c p)
    (hq0 : 0 < q) (hq1 : q < 1) (hval : ∀ i, p i = 0 ∨ p i = 1 ∨ p i = q)
    (hcμ : (c : ℝ) < μ) (hsc : (Finset.univ.filter fun k ↦ p k = 1).card ≤ c) :
    (Finset.univ.filter fun k ↦ p k = 0).card = 0 := by
  let S1 := Finset.univ.filter fun k : Fin n ↦ p k = 1
  let Sq := Finset.univ.filter fun k : Fin n ↦ p k = q
  let S0 := Finset.univ.filter fun k : Fin n ↦ p k = 0
  have ⟨_, hsum_val⟩ := three_values_partition_stats p hsum hq0 hq1 hval
  have hm_pos : 1 ≤ Sq.card := by
    by_contra hm0
    have hm_eq : Sq.card = 0 := by omega
    rw [hm_eq, Nat.cast_zero, zero_mul, add_zero] at hsum_val
    have : (S1.card : ℝ) ≤ (c : ℝ) := by exact_mod_cast hsc
    linarith
  by_contra hr_ne
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hr_ne)
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < Sq.card)
  have hpi : p i = 0 := (Finset.mem_filter.mp hi).2
  have hpj : p j = q := (Finset.mem_filter.mp hj).2
  have hij : i ≠ j := fun h ↦ by subst h; linarith
  let U := (Finset.univ.erase i).erase j
  have hs' : (U.filter fun k ↦ p k = 1).card = S1.card := by
    congr 1; ext k
    simp only [U, S1, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨fun hkj ↦ by linarith [hkj ▸ hpj],
      fun hki ↦ by linarith [hki ▸ hpi]⟩, h⟩⟩
  have hm' : (U.filter fun k ↦ p k = q).card = Sq.card - 1 := by
    have heq : U.filter (fun k ↦ p k = q) = Sq.erase j := by
      ext k
      simp only [U, Sq, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
      exact ⟨fun ⟨⟨hkj, _⟩, hk⟩ ↦ ⟨hkj, hk⟩,
        fun ⟨hkj, hk⟩ ↦ ⟨⟨hkj, fun hki ↦ by linarith [hki ▸ hpi]⟩, hk⟩⟩
    rw [heq, Finset.card_erase_of_mem hj]
  have hsub := subProb_three_values p i j hval hq0 hq1
  have hD_pos : 0 < subProb p i j c - if 1 ≤ c then subProb p i j (c - 1) else 0 := by
    rw [hsub c]
    have hsub' : (if 1 ≤ c then subProb p i j (c - 1) else 0) =
        if 1 ≤ c then
          (if S1.card ≤ c - 1 then
            ((Sq.card - 1).choose (c - 1 - S1.card) : ℝ) * q ^ (c - 1 - S1.card) *
              (1 - q) ^ ((Sq.card - 1) - (c - 1 - S1.card))
           else 0)
        else 0 := by
      by_cases hc1 : 1 ≤ c
      · simp only [hc1, ↓reduceIte]; rw [hsub (c - 1), hs', hm']
      · simp only [hc1, ↓reduceIte]
    rw [hsub', hs', hm', ite_eq_left_iff.mpr fun nh ↦ absurd hsc nh]
    have hcm : c - S1.card ≤ Sq.card - 1 := by
      have h1 : ((c - S1.card : ℕ) : ℝ) < (Sq.card : ℝ) * q := by
        rw [Nat.cast_sub hsc]; linarith
      have h2 : (Sq.card : ℝ) * q ≤ (Sq.card : ℝ) := by nlinarith
      have hnat : c - S1.card < Sq.card := by exact_mod_cast lt_of_lt_of_le h1 h2
      omega
    have hmean : ((c - S1.card : ℕ) : ℝ) < (((Sq.card - 1) + 1 : ℕ) : ℝ) * q := by
      rw [show (Sq.card - 1) + 1 = Sq.card by omega, Nat.cast_sub hsc]; linarith
    exact sub_pos.mpr (binom_diff_pos hq0 hq1 hsc hcm hmean)
  set ε := q / 2 with hε_def
  let p' := Function.update (Function.update p i (p i + ε)) j (p j - ε)
  have hp'01 : ∀ k, 0 ≤ p' k ∧ p' k ≤ 1 := by
    intro k
    by_cases hkj : k = j
    · subst hkj; simp only [p', Function.update_self, hpj]; constructor <;> linarith
    · by_cases hki : k = i
      · subst hki; simp only [p', Function.update_of_ne hij, Function.update_self, hpi]
        constructor <;> linarith
      · simp only [p', Function.update_of_ne hkj, Function.update_of_ne hki]; exact hp01 k
  have hp'sum : ∑ k, p' k = μ := (sum_update_swap p hij ε).trans hsum
  have hdiff : pbLowerTail n c p' - pbLowerTail n c p =
      ε * (p j - p i - ε) * (subProb p i j c - if 1 ≤ c then subProb p i j (c - 1) else 0) :=
    pbLowerTail_update_swap (c := c) p hij ε
  have hpos : 0 < ε * (p j - p i - ε) *
      (subProb p i j c - if 1 ≤ c then subProb p i j (c - 1) else 0) := by
    rw [hpi, hpj]
    exact mul_pos (mul_pos (by linarith) (by linarith)) hD_pos
  linarith [hmax p' hp'01 hp'sum]

/-- **Hoeffding (1956), Theorem 4 — intermediate branch** (`\label{lemma:Hoeffdingbound}`,
case `np - 1 < c < np`): for any independent Bernoulli probabilities `p_1, …, p_n ∈ [0, 1]` with
sum `μ = ∑ p_i` and `c < μ`, `Pr[S ≤ c]` is bounded by the maximum over `0 ≤ s ≤ c` of
`binomTail (n - s) (c - s) ((μ - s) / (n - s))`. -/
theorem hoeffding_intermediate {n c : ℕ} {p₀ : Fin n → ℝ}
    (hp₀0 : ∀ i, 0 ≤ p₀ i) (hp₀1 : ∀ i, p₀ i ≤ 1) (hcμ : (c : ℝ) < ∑ i, p₀ i) :
    pbLowerTail n c p₀ ≤
      (Finset.range (c + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ c)⟩
        fun s ↦ binomTail (n - s) (c - s) ((∑ i, p₀ i - (s : ℝ)) / ((n - s : ℕ) : ℝ)) := by
  set μ := ∑ i, p₀ i
  obtain ⟨p, hp01, hsum, hle, hmax, q, hq0, hq1, hval⟩ :=
    pbLowerTail_maximizer_structure (c := c) hp₀0 hp₀1 rfl
  have ⟨hpart_card, hsum_val⟩ := three_values_partition_stats p hsum hq0 hq1 hval
  set s := (Finset.univ.filter fun k ↦ p k = 1).card
  set m := (Finset.univ.filter fun k ↦ p k = q).card
  set r := (Finset.univ.filter fun k ↦ p k = 0).card
  rw [pbLowerTail_three_values_eq p hval hq0 hq1] at hle
  change pbLowerTail n c p₀ ≤ if s ≤ c then binomTail m (c - s) q else 0 at hle
  by_cases hsc : s ≤ c
  · simp only [hsc, ↓reduceIte] at hle
    have hr0 : r = 0 := maximizer_no_zeros hp01 hsum hmax hq0 hq1 hval hcμ hsc
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      rw [hm_eq, Nat.cast_zero, zero_mul, add_zero] at hsum_val
      have : (s : ℝ) ≤ (c : ℝ) := by exact_mod_cast hsc
      linarith
    have hm_eq : m = n - s := by omega
    have hq_eq : q = (μ - (s : ℝ)) / ((n - s : ℕ) : ℝ) := by
      have hm_pos' : (0 : ℝ) < ((n - s : ℕ) : ℝ) := by
        rw [← hm_eq]; exact_mod_cast (by omega : 0 < m)
      rw [eq_div_iff (ne_of_gt hm_pos'), ← hm_eq]; linarith
    rw [hm_eq, hq_eq] at hle
    exact le_trans hle (Finset.le_sup' (f := fun s ↦
      binomTail (n - s) (c - s) ((μ - (s : ℝ)) / ((n - s : ℕ) : ℝ)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hsc)))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsc] at hle
    refine le_trans hle (le_trans ?_ (Finset.le_sup' (f := fun s ↦
      binomTail (n - s) (c - s) ((μ - (s : ℝ)) / ((n - s : ℕ) : ℝ)))
      (Finset.mem_range.mpr (Nat.zero_lt_succ c))))
    simp only [Nat.sub_zero, Nat.cast_zero, sub_zero]
    have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun i _ ↦ hp₀0 i
    have hμn : μ ≤ (n : ℝ) := by
      have := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦ hp₀1 i
      simpa using this
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : (0 : ℝ) < μ := lt_of_le_of_lt (Nat.cast_nonneg c) hcμ
      linarith
    exact binomTail_nonneg (div_nonneg hμ0 (le_of_lt hn_pos)) ((div_le_one hn_pos).mpr hμn)

private lemma hoeffding_strict {n c : ℕ} {p₀ : Fin n → ℝ}
    (hp₀0 : ∀ i, 0 ≤ p₀ i) (hp₀1 : ∀ i, p₀ i ≤ 1) (hcμ : (c : ℝ) + 1 < ∑ i, p₀ i) :
    pbLowerTail n c p₀ ≤ binomTail n c ((∑ i, p₀ i) / (n : ℝ)) := by
  set μ := ∑ i, p₀ i
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun i _ ↦ hp₀0 i
  have hμn : μ ≤ (n : ℝ) := by
    have := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦ hp₀1 i
    simpa using this
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) c]
  obtain ⟨p, hp01, hsum, hle, hmax, q, hq0, hq1, hval⟩ :=
    pbLowerTail_maximizer_structure (c := c) hp₀0 hp₀1 rfl
  have ⟨hpart_card, hsum_val⟩ := three_values_partition_stats p hsum hq0 hq1 hval
  let S1 := Finset.univ.filter fun k : Fin n ↦ p k = 1
  let Sq := Finset.univ.filter fun k : Fin n ↦ p k = q
  set s := S1.card
  set m := Sq.card
  set r := (Finset.univ.filter fun k ↦ p k = 0).card
  rw [pbLowerTail_three_values_eq p hval hq0 hq1] at hle
  change pbLowerTail n c p₀ ≤ if s ≤ c then binomTail m (c - s) q else 0 at hle
  by_cases hsc : s ≤ c
  · simp only [hsc, ↓reduceIte] at hle
    have hr0 : r = 0 := maximizer_no_zeros hp01 hsum hmax hq0 hq1 hval (by linarith) hsc
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      rw [hm_eq, Nat.cast_zero, zero_mul, add_zero] at hsum_val
      have : (s : ℝ) ≤ (c : ℝ) := by exact_mod_cast hsc
      linarith
    have hs0 : s = 0 := by
      by_contra hs_ne
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hs_ne)
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < Sq.card)
      have hpi : p i = q := (Finset.mem_filter.mp hi).2
      have hpj : p j = 1 := (Finset.mem_filter.mp hj).2
      have hij : i ≠ j := fun h ↦ by subst h; linarith
      let U := (Finset.univ.erase i).erase j
      have hs' : (U.filter fun k ↦ p k = 1).card = s - 1 := by
        have heq : U.filter (fun k ↦ p k = 1) = S1.erase j := by
          ext k
          simp only [U, S1, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
            and_true]
          exact ⟨fun ⟨⟨hkj, _⟩, hk⟩ ↦ ⟨hkj, hk⟩,
            fun ⟨hkj, hk⟩ ↦ ⟨⟨hkj, fun hki ↦ by linarith [hki ▸ hpi]⟩, hk⟩⟩
        rw [heq, Finset.card_erase_of_mem hj]
      have hm' : (U.filter fun k ↦ p k = q).card = m - 1 := by
        have heq : U.filter (fun k ↦ p k = q) = Sq.erase i := by
          ext k
          simp only [U, Sq, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
            and_true]
          exact ⟨fun ⟨⟨_, hki⟩, hk⟩ ↦ ⟨hki, hk⟩,
            fun ⟨hki, hk⟩ ↦ ⟨⟨fun hkj ↦ by linarith [hkj ▸ hpj], hki⟩, hk⟩⟩
        rw [heq, Finset.card_erase_of_mem hi]
      have hsub := subProb_three_values p i j hval hq0 hq1
      have hs1_le : s - 1 ≤ c := by omega
      have hD_pos : 0 < subProb p i j c - if 1 ≤ c then subProb p i j (c - 1) else 0 := by
        rw [hsub c]
        have hsub' : (if 1 ≤ c then subProb p i j (c - 1) else 0) =
            if 1 ≤ c then
              (if s - 1 ≤ c - 1 then
                ((m - 1).choose (c - 1 - (s - 1)) : ℝ) * q ^ (c - 1 - (s - 1)) *
                  (1 - q) ^ ((m - 1) - (c - 1 - (s - 1)))
               else 0)
            else 0 := by
          by_cases hc1 : 1 ≤ c
          · simp only [hc1, ↓reduceIte]; rw [hsub (c - 1), hs', hm']
          · simp only [hc1, ↓reduceIte]
        rw [hsub', hs', hm', ite_eq_left_iff.mpr fun nh ↦ absurd hs1_le nh]
        have hcs1 : ((c - (s - 1) : ℕ) : ℝ) = (c : ℝ) - (s : ℝ) + 1 := by
          have : c - (s - 1) + s = c + 1 := by omega
          have h' : ((c - (s - 1) : ℕ) : ℝ) + (s : ℝ) = (c : ℝ) + 1 := by exact_mod_cast this
          linarith
        have hcm : c - (s - 1) ≤ m - 1 := by
          have h1 : ((c - (s - 1) : ℕ) : ℝ) < (m : ℝ) * q := by rw [hcs1]; linarith
          have h2 : (m : ℝ) * q ≤ (m : ℝ) := by nlinarith
          have hnat : c - (s - 1) < m := by exact_mod_cast lt_of_lt_of_le h1 h2
          omega
        have hmean : ((c - (s - 1) : ℕ) : ℝ) < (((m - 1) + 1 : ℕ) : ℝ) * q := by
          rw [show (m - 1) + 1 = m by omega, hcs1]; linarith
        exact sub_pos.mpr (binom_diff_pos hq0 hq1 hs1_le hcm hmean)
      set ε := (1 - q) / 2 with hε_def
      let p' := Function.update (Function.update p i (p i + ε)) j (p j - ε)
      have hp'01 : ∀ k, 0 ≤ p' k ∧ p' k ≤ 1 := by
        intro k
        by_cases hkj : k = j
        · subst hkj; simp only [p', Function.update_self, hpj]; constructor <;> linarith
        · by_cases hki : k = i
          · subst hki; simp only [p', Function.update_of_ne hij, Function.update_self, hpi]
            constructor <;> linarith
          · simp only [p', Function.update_of_ne hkj, Function.update_of_ne hki]; exact hp01 k
      have hp'sum : ∑ k, p' k = μ := (sum_update_swap p hij ε).trans hsum
      have hdiff : pbLowerTail n c p' - pbLowerTail n c p =
          ε * (p j - p i - ε) * (subProb p i j c - if 1 ≤ c then subProb p i j (c - 1) else 0) :=
        pbLowerTail_update_swap (c := c) p hij ε
      have hpos : 0 < ε * (p j - p i - ε) *
          (subProb p i j c - if 1 ≤ c then subProb p i j (c - 1) else 0) := by
        rw [hpi, hpj]
        exact mul_pos (mul_pos (by linarith) (by linarith)) hD_pos
      linarith [hmax p' hp'01 hp'sum]
    have hm_eq : m = n := by omega
    have hq_eq : q = μ / (n : ℝ) := by
      rw [eq_div_iff (ne_of_gt hn_pos), ← hm_eq, mul_comm]
      rw [hs0, Nat.cast_zero, zero_add] at hsum_val
      exact hsum_val
    rw [hm_eq, hs0, Nat.sub_zero, hq_eq] at hle
    exact hle
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsc] at hle
    exact le_trans hle (binomTail_nonneg (div_nonneg hμ0 (le_of_lt hn_pos))
      ((div_le_one hn_pos).mpr hμn))

/-- **Hoeffding (1956), Theorem 4 — main lower-tail branch** (`\label{lemma:Hoeffdingbound}`,
case `0 ≤ c ≤ np - 1`): for independent Bernoulli probabilities `p_1, …, p_n ∈ [0, 1]` with
`c ≤ ∑ p_i - 1`, `Pr[S ≤ c] ≤ binomTail n c ((∑ p_i) / n)`. -/
theorem hoeffding_lower_tail {n c : ℕ} {p₀ : Fin n → ℝ}
    (hp₀0 : ∀ i, 0 ≤ p₀ i) (hp₀1 : ∀ i, p₀ i ≤ 1) (hcμ : (c : ℝ) + 1 ≤ ∑ i, p₀ i) :
    pbLowerTail n c p₀ ≤ binomTail n c ((∑ i, p₀ i) / (n : ℝ)) := by
  rcases lt_or_eq_of_le hcμ with hlt | heq
  · exact hoeffding_strict hp₀0 hp₀1 hlt
  · set μ := ∑ i, p₀ i
    have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun i _ ↦ hp₀0 i
    have hμn : μ ≤ (n : ℝ) := by
      have := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦ hp₀1 i
      simpa using this
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) c]
    by_cases hex : ∃ j : Fin n, p₀ j < 1
    · obtain ⟨j, hj1⟩ := hex
      let γ : ℝ → Fin n → ℝ := fun t ↦ Function.update p₀ j (p₀ j + t)
      have hγ_sum : ∀ t, ∑ i, γ t i = μ + t := by
        intro t
        have h1 : ∑ i, γ t i = (p₀ j + t) + ∑ i ∈ Finset.univ.erase j, p₀ i := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          simp only [γ, Function.update_self]
          congr 1
          exact Finset.sum_congr rfl fun i hi ↦
            Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
        have h2 : ∑ i, p₀ i = p₀ j + ∑ i ∈ Finset.univ.erase j, p₀ i := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        linarith
      have hbound : ∀ t : ℝ, 0 < t → t ≤ 1 - p₀ j →
          pbLowerTail n c (γ t) ≤ binomTail n c ((μ + t) / (n : ℝ)) := by
        intro t ht0 ht1
        have h0 : ∀ i, 0 ≤ γ t i := by
          intro i
          by_cases hi : i = j
          · subst hi; simp only [γ, Function.update_self]; linarith [hp₀0 i]
          · simp only [γ, Function.update_of_ne hi]; exact hp₀0 i
        have h1 : ∀ i, γ t i ≤ 1 := by
          intro i
          by_cases hi : i = j
          · subst hi; simp only [γ, Function.update_self]; linarith
          · simp only [γ, Function.update_of_ne hi]; exact hp₀1 i
        have hstr := hoeffding_strict (c := c) h0 h1 (by rw [hγ_sum t]; linarith)
        rw [hγ_sum t] at hstr
        exact hstr
      let tseq : ℕ → ℝ := fun k ↦ (1 - p₀ j) / ((k : ℝ) + 1)
      have htseq_tendsto : Tendsto tseq atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hγ_cont : Continuous γ := by
        refine continuous_pi fun i ↦ ?_
        by_cases hi : i = j
        · subst hi; simp only [γ, Function.update_self]; fun_prop
        · simp only [γ, Function.update_of_ne hi]; exact continuous_const
      have hγ0 : γ 0 = p₀ := by ext i; by_cases hi : i = j <;> simp [γ, hi]
      have hlhs : Tendsto (fun k ↦ pbLowerTail n c (γ (tseq k))) atTop
          (𝓝 (pbLowerTail n c p₀)) := by
        have h1 := ((pbLowerTail_continuous n c).comp hγ_cont).continuousAt.tendsto.comp
          htseq_tendsto
        simpa only [Function.comp_def, hγ0] using h1
      have hbt_cont : Continuous (binomTail n c) := by
        unfold binomTail; fun_prop
      have hrhs : Tendsto (fun k ↦ binomTail n c ((μ + tseq k) / (n : ℝ))) atTop
          (𝓝 (binomTail n c (μ / (n : ℝ)))) := by
        have hinner : Tendsto (fun k ↦ (μ + tseq k) / (n : ℝ)) atTop (𝓝 ((μ + 0) / (n : ℝ))) :=
          (tendsto_const_nhds.add htseq_tendsto).div_const _
        simpa only [Function.comp_def, add_zero] using hbt_cont.continuousAt.tendsto.comp hinner
      refine le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun k ↦ ?_)
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      exact hbound (tseq k) (div_pos (sub_pos.mpr hj1) hk_pos)
        (div_le_self (sub_nonneg.mpr (le_of_lt hj1)) (by linarith [Nat.cast_nonneg (α := ℝ) k]))
    · push Not at hex
      have hall1 : ∀ i, p₀ i = 1 := fun i ↦ le_antisymm (hp₀1 i) (hex i)
      have hsum_n : μ = (n : ℝ) := by
        change ∑ i : Fin n, p₀ i = (n : ℝ)
        simp [hall1]
      have hcn : c < n := by
        have : (c : ℝ) < (n : ℝ) := by linarith
        exact_mod_cast this
      have hzero : pbLowerTail n c p₀ = 0 := by
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        have hne : sᶜ.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hem
          have hcard := congrArg Finset.card hem
          rw [Finset.card_compl, Fintype.card_fin, Finset.card_empty] at hcard
          omega
        obtain ⟨i, hi⟩ := hne
        rw [Finset.prod_eq_zero hi (by rw [hall1 i, sub_self]), mul_zero]
      rw [hzero]
      exact binomTail_nonneg (div_nonneg hμ0 (le_of_lt hn_pos)) ((div_le_one hn_pos).mpr hμn)

/-- **Lemma 2.1 (`\label{lemma:Hoeffdingbound}`, Hoeffding 1956)** on a general probability space:
if `Y_1, …, Y_n` are independent Bernoulli random variables with `E[∑ Y_i] = n p`, then all three
branches of Lemma 2.1 hold for `S = ∑ Y_i` (generalizing the paper's "i.i.d." wording to arbitrary
independent Bernoulli variables). -/
theorem lemma_hoeffding_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {Y : Fin n → Ω → ℕ} {q : Fin n → unitInterval}
    (hindep : iIndepFun Y P) (hY : ∀ i, HasLaw (Y i) Ber((1 : ℕ), 0, q i) P)
    (c : ℕ) (p : ℝ) (hmean : ∑ i : Fin n, (q i : ℝ) = (n : ℝ) * p) :
    ((c : ℝ) ≤ (n : ℝ) * p - 1 →
      P.real {ω | ∑ i, Y i ω ≤ c} ≤ binomTail n c p) ∧
    ((n : ℝ) * p - 1 < (c : ℝ) → (c : ℝ) < (n : ℝ) * p →
      P.real {ω | ∑ i, Y i ω ≤ c} ≤
        (Finset.range (c + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ c)⟩
          fun s ↦ binomTail (n - s) (c - s) (((n : ℝ) * p - (s : ℝ)) / ((n - s : ℕ) : ℝ))) ∧
    ((n : ℝ) * p ≤ (c : ℝ) → P.real {ω | ∑ i, Y i ω ≤ c} ≤ 1) := by
  have hlaw : HasLaw (fun ω ↦ ∑ i, Y i ω) (TauCeti.Probability.poissonBinomialMeasure q) P :=
    hindep.hasLaw_sum_poissonBinomialMeasure hY
  have hprob : P.real {ω | ∑ i, Y i ω ≤ c} = pbLowerTail n c (fun i ↦ (q i : ℝ)) := by
    have hpre : {ω | ∑ i, Y i ω ≤ c} = (fun ω ↦ ∑ i, Y i ω) ⁻¹' Set.Iic c := rfl
    rw [hpre, ← poissonBinomialMeasure_real_Iic_eq_pbLowerTail c q, ← hlaw.map_eq,
      Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iic]
  have hq0 : ∀ i, 0 ≤ (q i : ℝ) := fun i ↦ (q i).2.1
  have hq1 : ∀ i, (q i : ℝ) ≤ 1 := fun i ↦ (q i).2.2
  refine ⟨?_, ?_, ?_⟩
  · intro hc
    have hn_ne : (n : ℝ) ≠ 0 := by
      intro hn0
      rw [hn0, zero_mul] at hc
      linarith [Nat.cast_nonneg (α := ℝ) c]
    rw [hprob]
    have h := hoeffding_lower_tail hq0 hq1 (by linarith)
    rwa [hmean, mul_div_cancel_left₀ p hn_ne] at h
  · intro _ hlt
    rw [hprob]
    have h := hoeffding_intermediate hq0 hq1 (by linarith)
    simpa only [hmean] using h
  · intro _
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := P))

end Papers.arxiv_2605_10031
