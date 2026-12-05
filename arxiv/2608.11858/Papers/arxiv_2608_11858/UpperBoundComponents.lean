module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "A Tight Scale-Locality
   Bound for Partial Detection in Non-Adaptive Group Testing", arXiv:2608.11858,
   https://arxiv.org/abs/2608.11858. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11858.Defs

import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_11858.UpperRefutationHelpers

/-!
# Algorithmic Components for Non-Adaptive Partial Detection

Self-contained constructions and finite-sample failure-probability bounds for the three
non-adaptive group testing primitives used to prove the sharp upper bounds in
`Papers.arxiv_2608_11858.UpperBound`:

1. **Non-adaptive defective-count estimator** (`estimatorSeedDist`, `estimatorTests`,
   `estimatorDecode`, `estimator_succeeds`): achieves a constant-factor scale estimate
   `⌊log₂ |I|⌋ - 1 ≤ k̂ ≤ ⌊log₂ |I|⌋ + 1` with failure probability at most `5 * (91 / 100) ^ r`
   using `(K + 1) * (2 * r)` tests, with no `log log n` overhead (matching Lemma 9 of
   Bshouty–Haddad-Zaknoon 2023).
2. **Known-scale random isolator** (`isolatorAlg`, `isolatorAlg_succeeds`): for any defective set
   `I` with `2 * ℓ ≤ |I|` and `D / 4 ≤ |I| < 8 * D`, finds `ℓ` distinct defectives with
   zero false positives and failure probability at most `(1023 / 1024) ^ R * 2 ^ ℓ` using
   `R * (2 * (⌊log₂(max 1 (n / (16 * D)))⌋ + 1))` tests.
3. **COMP partial detector** (`compAlg`, `compAlg_succeeds`): for any `ℓ ≤ |I| ≤ 16 * ℓ`,
   recovers `ℓ` defectives with failure probability at most `n * exp(-M / (64 * ℓ))` using
   `M` i.i.d. `Bernoulli(1 / (32 * ℓ))` tests.
-/

public section

noncomputable section

open Cslib.Probability.PMF
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_11858

/-! ### Helper: selecting `ℓ` elements from a finite set -/

/-- Deterministically select up to `ℓ` elements of `U` in increasing order. -/
def takeFinset {n : ℕ} (ℓ : ℕ) (U : Finset (Fin n)) : Finset (Fin n) :=
  ((U.sort (· ≤ ·)).take ℓ).toFinset

/-- `takeFinset ℓ U` is always a subset of `U`. -/
theorem takeFinset_subset {n : ℕ} (ℓ : ℕ) (U : Finset (Fin n)) :
    takeFinset ℓ U ⊆ U := by
  intro x hx
  unfold takeFinset at hx
  rw [List.mem_toFinset] at hx
  exact (U.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hx)

/-- If `ℓ ≤ U.card`, then `(takeFinset ℓ U).card = ℓ`. -/
theorem card_takeFinset_of_le {n : ℕ} {ℓ : ℕ} {U : Finset (Fin n)} (h : ℓ ≤ U.card) :
    (takeFinset ℓ U).card = ℓ := by
  unfold takeFinset
  have hnd : ((U.sort (· ≤ ·)).take ℓ).Nodup := (U.sort_nodup (· ≤ ·)).take
  rw [List.toFinset_card_of_nodup hnd, List.length_take, U.length_sort]
  exact Nat.min_eq_left h

/-! ### Component 1: Non-adaptive defective-count estimator -/

/-- Scale-`k` inclusion probability `p_k = 1 - exp(-log 2 / 2 ^ k) ∈ [0, 1]`. -/
private def estProb (k : ℕ) : unitInterval :=
  ⟨1 - Real.exp (-Real.log 2 / (2 : ℝ) ^ k), by
    have hpos : 0 < Real.log 2 / (2 : ℝ) ^ k :=
      div_pos (Real.log_pos (by norm_num)) (by positivity)
    have hexp_le : Real.exp (-Real.log 2 / (2 : ℝ) ^ k) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      rw [neg_div]
      linarith
    have hexp_pos : 0 < Real.exp (-Real.log 2 / (2 : ℝ) ^ k) := Real.exp_pos _
    exact ⟨by linarith, by linarith⟩⟩

/-- Seed distribution for the non-adaptive scale estimator across scales `0..K`, using `2 * r`
independent tests per scale. -/
def estimatorSeedDist (n K r : ℕ) : PMF (Fin (K + 1) → Fin (2 * r) → Fin n → Bool) :=
  pi fun k : Fin (K + 1) ↦ iid (bernDist n (estProb k.1)) (2 * r)

/-- Non-adaptive test family of the scale estimator indexed by `Fin ((K + 1) * (2 * r))`. -/
def estimatorTests (n K r : ℕ) (seed : Fin (K + 1) → Fin (2 * r) → Fin n → Bool) :
    Fin ((K + 1) * (2 * r)) → Finset (Fin n) :=
  fun idx ↦
    let p := finProdFinEquiv.symm idx
    vecToSet (seed p.1 p.2)

/-- Decoder for the scale estimator: returns the largest scale `k ∈ Fin (K + 1)` where at least
`r` of the `2 * r` tests returned `true` (or `0` if none do). -/
def estimatorDecode (K r : ℕ) (ans : Fin ((K + 1) * (2 * r)) → Bool) : Fin (K + 1) :=
  let good : Finset (Fin (K + 1)) := Finset.univ.filter fun k ↦
    r ≤ (Finset.univ.filter fun j : Fin (2 * r) ↦ ans (finProdFinEquiv (k, j)) = true).card
  if h : good.Nonempty then good.max' h else ⟨0, Nat.zero_lt_succ K⟩

/-- **Scale estimator guarantee**: for any defective set `I` with `1 ≤ |I| ≤ 2 ^ K` and any
`r ≥ 1`, the decoded scale `k̂` satisfies `⌊log₂ |I|⌋ - 1 ≤ k̂ ≤ ⌊log₂ |I|⌋ + 1` with failure
probability at most `5 * (91 / 100) ^ r`. -/
theorem estimator_succeeds {n K r : ℕ} (hr : 1 ≤ r) (I : Finset (Fin n))
    (hI1 : 1 ≤ I.card) (hIK : I.card ≤ 2 ^ K) :
    let ans : (Fin (K + 1) → Fin (2 * r) → Fin n → Bool) → Fin ((K + 1) * (2 * r)) → Bool :=
      fun seed idx ↦ testResult I (estimatorTests n K r seed idx)
    ((estimatorSeedDist n K r).toOuterMeasure
      {seed | ¬ (Nat.log 2 I.card - 1 ≤ (estimatorDecode K r (ans seed)).1 ∧
        (estimatorDecode K r (ans seed)).1 ≤ Nat.log 2 I.card + 1)}).toReal ≤
      5 * (91 / 100 : ℝ) ^ r := by
  classical
  intro ans
  set d := I.card
  set kstar := Nat.log 2 d
  have hkstar_le_K : kstar ≤ K := by
    have h := Nat.log_mono_right (b := 2) hIK
    rw [Nat.log_pow (by norm_num)] at h
    exact h
  have hd_ge_pow : 2 ^ kstar ≤ d := Nat.pow_log_le_self 2 (by omega)
  have hd_lt_pow : d < 2 ^ (kstar + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
  -- Single-test distribution at scale k.
  let testPMF : Fin (K + 1) → PMF Bool := fun k ↦
    (bernDist n (estProb k.1)).map (fun v ↦ testResult I (vecToSet v))
  have htest_false : ∀ k : Fin (K + 1),
      (testPMF k false).toReal = Real.exp (-(d : ℝ) * Real.log 2 / (2 : ℝ) ^ k.1) := by
    intro k
    have h1 : (testPMF k false).toReal =
        ((bernDist n (estProb k.1)).toOuterMeasure
          {v | testResult I (vecToSet v) = false}).toReal := by
      congr 1
      rw [← PMF.toOuterMeasure_apply_singleton (testPMF k) false, PMF.toOuterMeasure_map_apply]
      rfl
    have hset : {v : Fin n → Bool | testResult I (vecToSet v) = false} =
        {v : Fin n → Bool | ∀ i ∈ I, v i = false} := by
      ext v
      simp only [Set.mem_ofPred_eq, testResult_eq_false_iff_forall, mem_vecToSet]
      constructor
      · intro h i hi; cases hv : v i with
        | false => rfl
        | true => exact (h i hv hi).elim
      · intro h i hv hi; rw [h i hi] at hv; exact Bool.noConfusion hv
    rw [h1, hset, bernDist_prob_disjoint]
    have h1p : 1 - (estProb k.1 : ℝ) = Real.exp (-Real.log 2 / (2 : ℝ) ^ k.1) := by
      simp [estProb]
    rw [h1p, ← Real.exp_nat_mul]
    congr 1; ring
  have htest_true : ∀ k : Fin (K + 1),
      (testPMF k true).toReal = 1 - Real.exp (-(d : ℝ) * Real.log 2 / (2 : ℝ) ^ k.1) := by
    intro k
    have hsum := toReal_true_add_toReal_false (testPMF k)
    linarith [htest_false k]
  -- Marginal of scale k's outcomes equals iid (testPMF k) (2 * r).
  let rowAns : Fin (K + 1) → (Fin (K + 1) → Fin (2 * r) → Fin n → Bool) → Fin (2 * r) → Bool :=
    fun k seed j ↦ testResult I (vecToSet (seed k j))
  have hrow_eq_ans : ∀ k seed j, ans seed (finProdFinEquiv (k, j)) = rowAns k seed j := by
    intro k seed j
    dsimp only [ans, estimatorTests, rowAns]
    rw [Equiv.symm_apply_apply]
  have hrow_map : ∀ k : Fin (K + 1),
      (estimatorSeedDist n K r).map (rowAns k) = iid (testPMF k) (2 * r) := by
    intro k
    unfold estimatorSeedDist
    have hcomp : rowAns k = (fun s : Fin (2 * r) → Fin n → Bool ↦
        fun j ↦ testResult I (vecToSet (s j))) ∘ (fun seed ↦ seed k) := rfl
    rw [hcomp, ← PMF.map_comp, pi_map_eval]
    rw [← piFin_const, ← piFin_const]
    exact (piFin_map (fun _ : Fin (2 * r) ↦ bernDist n (estProb k.1))
      (fun _ v ↦ testResult I (vecToSet v))).symm
  -- Bound the tail at any scale k with true-prob ≤ ε ≤ 1/2.
  have hupper_tail : ∀ (k : Fin (K + 1)) (ε : ℝ),
      (testPMF k true).toReal ≤ ε → ε ≤ 1 / 2 →
      ((estimatorSeedDist n K r).toOuterMeasure
        {seed | r ≤ (Finset.univ.filter fun j ↦ rowAns k seed j = true).card}).toReal ≤
        (4 * ε * (1 - ε)) ^ r := by
    intro k ε hε hεhalf
    have h1 : ((estimatorSeedDist n K r).toOuterMeasure
        {seed | r ≤ (Finset.univ.filter fun j ↦ rowAns k seed j = true).card}).toReal =
        ((iid (testPMF k) (2 * r)).toOuterMeasure
          {v | r ≤ (Finset.univ.filter fun j ↦ v j = true).card}).toReal := by
      congr 1
      rw [← hrow_map k, PMF.toOuterMeasure_map_apply]
      rfl
    rw [h1]
    exact iid_card_ge_le hε hεhalf r
  -- Bound the low scale k* - 1 (when k* ≥ 1).
  have hlow_tail : ∀ (k : Fin (K + 1)), k.1 + 1 = kstar →
      ((estimatorSeedDist n K r).toOuterMeasure
        {seed | (Finset.univ.filter fun j ↦ rowAns k seed j = true).card < r}).toReal ≤
        (91 / 100 : ℝ) ^ r := by
    intro k hk
    have hnot : (testPMF k).map Bool.not true = testPMF k false := by
      rw [PMF.map_apply]
      rw [tsum_eq_single false]
      · simp
      · intro b hb; cases b <;> simp at hb ⊢
    have hε : (((testPMF k).map Bool.not) true).toReal ≤ 1 / 4 := by
      rw [hnot, htest_false k]
      have hratio : (2 : ℝ) ≤ (d : ℝ) / (2 : ℝ) ^ k.1 := by
        rw [le_div_iff₀ (by positivity)]
        have hnat : 2 * 2 ^ k.1 ≤ d := by
          calc 2 * 2 ^ k.1 = 2 ^ (k.1 + 1) := by ring
            _ = 2 ^ kstar := by rw [hk]
            _ ≤ d := hd_ge_pow
        exact_mod_cast hnat
      have hexp :
          Real.exp (-(d : ℝ) * Real.log 2 / (2 : ℝ) ^ k.1) ≤ Real.exp (-2 * Real.log 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hrew : -(d : ℝ) * Real.log 2 / (2 : ℝ) ^ k.1 =
            -(((d : ℝ) / (2 : ℝ) ^ k.1) * Real.log 2) := by
          ring
        rw [hrew]
        nlinarith
      have heval : Real.exp (-2 * Real.log 2) = 1 / 4 := by
        have h1 : (-2 : ℝ) * Real.log 2 = -(((2 : ℕ) : ℝ) * Real.log 2) := by push_cast; ring
        rw [h1, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
        norm_num
      linarith
    have hsub : {seed | (Finset.univ.filter fun j ↦ rowAns k seed j = true).card < r} ⊆
        {seed | r ≤ (Finset.univ.filter fun j ↦ !(rowAns k seed j) = true).card} := by
      intro seed hlt
      simp only [Set.mem_ofPred_eq] at hlt ⊢
      have hcard := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 * r))))
        (fun j ↦ rowAns k seed j = true)
      rw [Finset.card_univ, Fintype.card_fin] at hcard
      have heq : (Finset.univ.filter fun j ↦ !(rowAns k seed j) = true) =
          (Finset.univ.filter fun j ↦ ¬ rowAns k seed j = true) := by
        ext j; simp
      rw [heq]; omega
    have hmono : ((estimatorSeedDist n K r).toOuterMeasure
        {seed | (Finset.univ.filter fun j ↦ rowAns k seed j = true).card < r}).toReal ≤
        ((estimatorSeedDist n K r).toOuterMeasure
          {seed | r ≤ (Finset.univ.filter fun j ↦ !(rowAns k seed j) = true).card}).toReal :=
      ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        ((estimatorSeedDist n K r).toOuterMeasure.mono hsub)
    have hmap2 : ((estimatorSeedDist n K r).toOuterMeasure
        {seed | r ≤ (Finset.univ.filter fun j ↦ !(rowAns k seed j) = true).card}).toReal =
        ((iid ((testPMF k).map Bool.not) (2 * r)).toOuterMeasure
          {v | r ≤ (Finset.univ.filter fun j ↦ v j = true).card}).toReal := by
      congr 1
      have hnot_iid : iid ((testPMF k).map Bool.not) (2 * r) =
          (estimatorSeedDist n K r).map (fun seed j ↦ !(rowAns k seed j)) := by
        rw [← piFin_const, piFin_map (fun _ : Fin (2 * r) ↦ testPMF k) (fun _ b ↦ !b),
          piFin_const, ← hrow_map k, PMF.map_comp]
        rfl
      rw [hnot_iid, PMF.toOuterMeasure_map_apply]
      rfl
    calc ((estimatorSeedDist n K r).toOuterMeasure
            {seed | (Finset.univ.filter fun j ↦ rowAns k seed j = true).card < r}).toReal
        ≤ ((iid ((testPMF k).map Bool.not) (2 * r)).toOuterMeasure
            {v | r ≤ (Finset.univ.filter fun j ↦ v j = true).card}).toReal := hmono.trans_eq hmap2
      _ ≤ (4 * (1 / 4 : ℝ) * (1 - 1 / 4)) ^ r := iid_card_ge_le hε (by norm_num) r
      _ ≤ (91 / 100 : ℝ) ^ r := pow_le_pow_left₀ (by norm_num) (by norm_num) r
  -- Bound scales k ≥ k* + 2.
  have hlog2_lt : Real.log 2 < 7 / 10 := by
    have h := Real.log_two_lt_d9
    norm_num at h ⊢
    linarith
  have htrue_le : ∀ k : Fin (K + 1),
      (testPMF k true).toReal ≤ (d : ℝ) * Real.log 2 / (2 : ℝ) ^ k.1 := by
    intro k
    rw [htest_true k]
    have h := Real.add_one_le_exp (-(d : ℝ) * Real.log 2 / (2 : ℝ) ^ k.1)
    have hneg : -(d : ℝ) * Real.log 2 / (2 : ℝ) ^ k.1 =
        -((d : ℝ) * Real.log 2 / (2 : ℝ) ^ k.1) := by
      ring
    linarith
  have hhigh_tail : ∀ k : Fin (K + 1), kstar + 2 ≤ k.1 →
      ((estimatorSeedDist n K r).toOuterMeasure
        {seed | r ≤ (Finset.univ.filter fun j ↦ rowAns k seed j = true).card}).toReal ≤
        if k.1 ≤ kstar + 3 then (91 / 100 : ℝ) ^ r
        else ((2 : ℝ)⁻¹ ^ r) ^ (k.1 - (kstar + 3)) := by
    intro k hk
    by_cases hk3 : k.1 ≤ kstar + 3
    · simp only [hk3, ite_true]
      have hε : (testPMF k true).toReal ≤ 7 / 20 := by
        have h1 := htrue_le k
        have hratio : (d : ℝ) / (2 : ℝ) ^ k.1 ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]
          have hnat : 2 * d ≤ 2 ^ k.1 := by
            calc 2 * d ≤ 2 * 2 ^ (kstar + 1) := Nat.mul_le_mul_left 2 hd_lt_pow.le
              _ = 2 ^ (kstar + 2) := by ring
              _ ≤ 2 ^ k.1 := Nat.pow_le_pow_right (by norm_num) hk
          have hR : 2 * (d : ℝ) ≤ (2 : ℝ) ^ k.1 := by exact_mod_cast hnat
          linarith
        have hrew : (d : ℝ) * Real.log 2 / (2 : ℝ) ^ k.1 =
            ((d : ℝ) / (2 : ℝ) ^ k.1) * Real.log 2 := by
          ring
        rw [hrew] at h1
        have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
        have h2 : ((d : ℝ) / (2 : ℝ) ^ k.1) * Real.log 2 ≤ (1 / 2) * (7 / 10) :=
          mul_le_mul hratio hlog2_lt.le hlog2_nn (by norm_num)
        linarith
      exact (hupper_tail k (7 / 20) hε (by norm_num)).trans_eq (by norm_num)
    · simp only [hk3, ite_false]
      set t := k.1 - (kstar + 3)
      have ht1 : 1 ≤ t := by omega
      have hk_eq : k.1 = kstar + 3 + t := by omega
      have hε : (testPMF k true).toReal ≤ (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ t := by
        have h1 := htrue_le k
        have hlog2_le1 : Real.log 2 ≤ 1 := by linarith
        have hratio : (d : ℝ) / (2 : ℝ) ^ k.1 ≤ (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ t := by
          rw [hk_eq, pow_add, pow_add]
          have hdR : (d : ℝ) ≤ (2 : ℝ) ^ (kstar + 1) := by exact_mod_cast hd_lt_pow.le
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ kstar := by positivity
          have htpos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
          rw [inv_pow]
          calc (d : ℝ) / ((2 : ℝ) ^ kstar * 2 ^ 3 * 2 ^ t)
              ≤ (2 : ℝ) ^ (kstar + 1) / ((2 : ℝ) ^ kstar * 2 ^ 3 * 2 ^ t) :=
                div_le_div_of_nonneg_right hdR (by positivity)
            _ = (1 / 4 : ℝ) * ((2 : ℝ) ^ t)⁻¹ := by
                rw [pow_succ]; field_simp [h2pos.ne', htpos.ne']; ring
        have hrew : (d : ℝ) * Real.log 2 / (2 : ℝ) ^ k.1 =
            ((d : ℝ) / (2 : ℝ) ^ k.1) * Real.log 2 := by
          ring
        rw [hrew] at h1
        have h2 : ((d : ℝ) / (2 : ℝ) ^ k.1) * Real.log 2 ≤ ((1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ t) * 1 :=
          mul_le_mul hratio hlog2_le1 (Real.log_pos (by norm_num)).le (by positivity)
        linarith
      have hε_half : (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ t ≤ 1 / 2 := by
        have hpow : (2 : ℝ)⁻¹ ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have hbound := hupper_tail k ((1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ t) hε hε_half
      have hfac : 4 * ((1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ t) * (1 - (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ t) ≤
          (2 : ℝ)⁻¹ ^ t := by
        have hnn : 0 ≤ (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ t := by positivity
        nlinarith
      have hbase_nn : 0 ≤ 4 * ((1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ t) * (1 - (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ t) :=
        mul_nonneg (by positivity) (by linarith)
      calc ((estimatorSeedDist n K r).toOuterMeasure
              {seed | r ≤ (Finset.univ.filter fun j ↦ rowAns k seed j = true).card}).toReal
          ≤ (4 * ((1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ t) * (1 - (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ t)) ^ r := hbound
        _ ≤ ((2 : ℝ)⁻¹ ^ t) ^ r := pow_le_pow_left₀ hbase_nn hfac r
        _ = ((2 : ℝ)⁻¹ ^ r) ^ t := by rw [← pow_mul, ← pow_mul, mul_comm]
  -- Define bad scale events and apply union bound.
  let badLow : Finset (Fin (K + 1)) := Finset.univ.filter fun k ↦ k.1 + 1 = kstar
  let badHigh : Finset (Fin (K + 1)) := Finset.univ.filter fun k ↦ kstar + 2 ≤ k.1
  have hpoint : ∀ seed,
      ¬ (kstar - 1 ≤ (estimatorDecode K r (ans seed)).1 ∧
          (estimatorDecode K r (ans seed)).1 ≤ kstar + 1) →
      (∃ k ∈ badLow, (Finset.univ.filter fun j ↦ rowAns k seed j = true).card < r) ∨
      (∃ k ∈ badHigh, r ≤ (Finset.univ.filter fun j ↦ rowAns k seed j = true).card) := by
    intro seed hfail
    by_contra hgood
    push Not at hgood
    obtain ⟨hlow_ok, hhigh_ok⟩ := hgood
    apply hfail
    let good : Finset (Fin (K + 1)) := Finset.univ.filter fun k ↦
      r ≤ (Finset.univ.filter fun j : Fin (2 * r) ↦ ans seed (finProdFinEquiv (k, j)) = true).card
    have hdec_eq : estimatorDecode K r (ans seed) =
        if h : good.Nonempty then good.max' h else ⟨0, Nat.zero_lt_succ K⟩ := rfl
    rw [hdec_eq]
    constructor
    · by_cases hk0 : kstar = 0
      · simp [hk0]
      · have hlt : kstar - 1 < K + 1 := by omega
        let km : Fin (K + 1) := ⟨kstar - 1, hlt⟩
        have hkm_bad : km ∈ badLow :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ km, by dsimp [km]; omega⟩
        have hkm_ge : r ≤ (Finset.univ.filter fun j ↦ rowAns km seed j = true).card :=
          hlow_ok km hkm_bad
        have hkm_good : km ∈ good := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ km, ?_⟩
          simpa only [hrow_eq_ans] using hkm_ge
        have hne : good.Nonempty := ⟨km, hkm_good⟩
        simp only [hne, dite_true]
        exact Finset.le_max' good km hkm_good
    · split_ifs with hne
      · by_contra hgt
        have hmax_mem : good.max' hne ∈ good := Finset.max'_mem good hne
        have hmax_high : good.max' hne ∈ badHigh :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hge : r ≤ (Finset.univ.filter fun j ↦ rowAns (good.max' hne) seed j = true).card := by
          have := (Finset.mem_filter.mp hmax_mem).2
          simpa only [hrow_eq_ans] using this
        exact (not_le_of_gt (hhigh_ok (good.max' hne) hmax_high)) hge
      · simp
  have hunion :
      ((estimatorSeedDist n K r).toOuterMeasure
        {seed | ¬ (kstar - 1 ≤ (estimatorDecode K r (ans seed)).1 ∧
          (estimatorDecode K r (ans seed)).1 ≤ kstar + 1)}).toReal ≤
      (∑ k ∈ badLow, ((estimatorSeedDist n K r).toOuterMeasure
        {seed | (Finset.univ.filter fun j ↦ rowAns k seed j = true).card < r}).toReal) +
      (∑ k ∈ badHigh, ((estimatorSeedDist n K r).toOuterMeasure
        {seed | r ≤ (Finset.univ.filter fun j ↦ rowAns k seed j = true).card}).toReal) := by
    simp_rw [toOuterMeasure_toReal_eq_sum_ite]
    rw [Finset.sum_comm, Finset.sum_comm (s := badHigh), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun seed _ ↦ ?_
    simp only [Set.mem_ofPred_eq]
    have hnn1 : 0 ≤ ∑ k ∈ badLow, (estimatorSeedDist n K r seed).toReal *
        if (Finset.univ.filter fun j ↦ rowAns k seed j = true).card < r
        then (1 : ℝ) else 0 := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    have hnn2 : 0 ≤ ∑ k ∈ badHigh, (estimatorSeedDist n K r seed).toReal *
        if r ≤ (Finset.univ.filter fun j ↦ rowAns k seed j = true).card
        then (1 : ℝ) else 0 := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    by_cases hf : kstar - 1 ≤ (estimatorDecode K r (ans seed)).1 ∧
        (estimatorDecode K r (ans seed)).1 ≤ kstar + 1
    · have hlhs : (if ¬ (kstar - 1 ≤ (estimatorDecode K r (ans seed)).1 ∧
          (estimatorDecode K r (ans seed)).1 ≤ kstar + 1) then (1 : ℝ) else 0) = 0 := by
        simp [hf]
      rw [hlhs, mul_zero]
      linarith
    · have hlhs : (if ¬ (kstar - 1 ≤ (estimatorDecode K r (ans seed)).1 ∧
          (estimatorDecode K r (ans seed)).1 ≤ kstar + 1) then (1 : ℝ) else 0) = 1 :=
        ite_eq_left_of_eq_true _ _ (eq_true hf)
      rw [hlhs, mul_one]
      rcases hpoint seed hf with ⟨k₀, hk₀, hlt₀⟩ | ⟨k₀, hk₀, hge₀⟩
      · have h1 := Finset.single_le_sum (f := fun k ↦ (estimatorSeedDist n K r seed).toReal *
            if (Finset.univ.filter fun j ↦ rowAns k seed j = true).card < r
            then (1 : ℝ) else 0) (fun _ _ ↦ by split_ifs <;> positivity) hk₀
        have ht : (estimatorSeedDist n K r seed).toReal *
            (if (Finset.univ.filter fun j ↦ rowAns k₀ seed j = true).card < r
             then (1 : ℝ) else 0) = (estimatorSeedDist n K r seed).toReal := by
          split_ifs; ring
        linarith
      · have h2 := Finset.single_le_sum (f := fun k ↦ (estimatorSeedDist n K r seed).toReal *
            if r ≤ (Finset.univ.filter fun j ↦ rowAns k seed j = true).card
            then (1 : ℝ) else 0) (fun _ _ ↦ by split_ifs <;> positivity) hk₀
        have ht : (estimatorSeedDist n K r seed).toReal *
            (if r ≤ (Finset.univ.filter fun j ↦ rowAns k₀ seed j = true).card
             then (1 : ℝ) else 0) = (estimatorSeedDist n K r seed).toReal := by
          split_ifs; ring
        linarith
  -- Sum the individual bounds: ≤ 1 + 2 + 2 = 5 times (91 / 100) ^ r.
  have hsum_low :
      (∑ k ∈ badLow, ((estimatorSeedDist n K r).toOuterMeasure
        {seed | (Finset.univ.filter fun j ↦ rowAns k seed j = true).card < r}).toReal) ≤
        (91 / 100 : ℝ) ^ r := by
    have hcard : badLow.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
      have h1 := (Finset.mem_filter.mp ha).2
      have h2 := (Finset.mem_filter.mp hb).2
      exact Fin.ext (by omega)
    calc ∑ k ∈ badLow, ((estimatorSeedDist n K r).toOuterMeasure
            {seed | (Finset.univ.filter fun j ↦ rowAns k seed j = true).card < r}).toReal
        ≤ ∑ _k ∈ badLow, (91 / 100 : ℝ) ^ r :=
          Finset.sum_le_sum fun k hk ↦ hlow_tail k (Finset.mem_filter.mp hk).2
      _ = (badLow.card : ℝ) * (91 / 100 : ℝ) ^ r := by simp
      _ ≤ 1 * (91 / 100 : ℝ) ^ r :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = (91 / 100 : ℝ) ^ r := one_mul _
  have hsum_high :
      (∑ k ∈ badHigh, ((estimatorSeedDist n K r).toOuterMeasure
        {seed | r ≤ (Finset.univ.filter fun j ↦ rowAns k seed j = true).card}).toReal) ≤
        4 * (91 / 100 : ℝ) ^ r := by
    let badMid := badHigh.filter fun k ↦ k.1 ≤ kstar + 3
    let badFar := badHigh.filter fun k ↦ ¬ k.1 ≤ kstar + 3
    have hsplit :
        (∑ k ∈ badHigh, ((estimatorSeedDist n K r).toOuterMeasure
          {seed | r ≤ (Finset.univ.filter fun j ↦ rowAns k seed j = true).card}).toReal) =
        (∑ k ∈ badMid, ((estimatorSeedDist n K r).toOuterMeasure
          {seed | r ≤ (Finset.univ.filter fun j ↦ rowAns k seed j = true).card}).toReal) +
        (∑ k ∈ badFar, ((estimatorSeedDist n K r).toOuterMeasure
          {seed | r ≤ (Finset.univ.filter fun j ↦ rowAns k seed j = true).card}).toReal) :=
      (Finset.sum_filter_add_sum_filter_not badHigh (fun k ↦ k.1 ≤ kstar + 3) _).symm
    rw [hsplit]
    have hmid_card : badMid.card ≤ 2 := by
      have hinj :
          Set.InjOn (fun k : Fin (K + 1) ↦ k.1 - (kstar + 2)) (badMid : Set (Fin (K + 1))) := by
        intro a ha b hb heq
        dsimp only at heq
        have ha1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
        have hb1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
        exact Fin.ext (by omega)
      have him : badMid.image (fun k : Fin (K + 1) ↦ k.1 - (kstar + 2)) ⊆ Finset.range 2 := by
        intro m hm
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
        have h2 := (Finset.mem_filter.mp hk).2
        exact Finset.mem_range.mpr (by omega)
      calc badMid.card = (badMid.image (fun k : Fin (K + 1) ↦ k.1 - (kstar + 2))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range 2).card := Finset.card_le_card him
        _ = 2 := Finset.card_range 2
    have hmid_le :
        (∑ k ∈ badMid, ((estimatorSeedDist n K r).toOuterMeasure
          {seed | r ≤ (Finset.univ.filter fun j ↦ rowAns k seed j = true).card}).toReal) ≤
          2 * (91 / 100 : ℝ) ^ r := by
      calc ∑ k ∈ badMid, ((estimatorSeedDist n K r).toOuterMeasure
              {seed | r ≤ (Finset.univ.filter fun j ↦ rowAns k seed j = true).card}).toReal
          ≤ ∑ _k ∈ badMid, (91 / 100 : ℝ) ^ r := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have h := hhigh_tail k (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
              have hk2 := (Finset.mem_filter.mp hk).2
              simpa only [hk2, ite_true] using h
        _ = (badMid.card : ℝ) * (91 / 100 : ℝ) ^ r := by simp
        _ ≤ 2 * (91 / 100 : ℝ) ^ r :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hmid_card) (by positivity)
    have hfar_le :
        (∑ k ∈ badFar, ((estimatorSeedDist n K r).toOuterMeasure
          {seed | r ≤ (Finset.univ.filter fun j ↦ rowAns k seed j = true).card}).toReal) ≤
          2 * (91 / 100 : ℝ) ^ r := by
      set q : ℝ := (2 : ℝ)⁻¹ ^ r
      have hq_nn : 0 ≤ q := by positivity
      have hq_half : q ≤ 1 / 2 := by
        dsimp only [q]
        calc (2 : ℝ)⁻¹ ^ r ≤ (2 : ℝ)⁻¹ ^ (1 : ℕ) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hr
          _ = 1 / 2 := by norm_num
      have h1 :
          (∑ k ∈ badFar, ((estimatorSeedDist n K r).toOuterMeasure
            {seed | r ≤ (Finset.univ.filter fun j ↦ rowAns k seed j = true).card}).toReal) ≤
            ∑ k ∈ badFar, q ^ (k.1 - (kstar + 3)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have h := hhigh_tail k (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
        have hk2 := (Finset.mem_filter.mp hk).2
        simpa only [hk2, ite_false] using h
      have h2 : ∑ k ∈ badFar, q ^ (k.1 - (kstar + 3)) ≤
          ∑ t ∈ Finset.range (K + 1), q ^ (t + 1) := by
        have hinj :
            Set.InjOn (fun k : Fin (K + 1) ↦ k.1 - (kstar + 4)) (badFar : Set (Fin (K + 1))) := by
          intro a ha b hb heq
          dsimp only at heq
          have ha2 := (Finset.mem_filter.mp ha).2
          have hb2 := (Finset.mem_filter.mp hb).2
          exact Fin.ext (by omega)
        have hrew : ∑ k ∈ badFar, q ^ (k.1 - (kstar + 3)) =
            ∑ t ∈ badFar.image (fun k : Fin (K + 1) ↦ k.1 - (kstar + 4)), q ^ (t + 1) := by
          rw [Finset.sum_image (fun a ha b hb heq ↦ hinj ha hb heq)]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk2 := (Finset.mem_filter.mp hk).2
          congr 1; omega
        rw [hrew]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
        intro t ht
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
        exact Finset.mem_range.mpr (by omega)
      have hgeom : ∑ t ∈ Finset.range (K + 1), q ^ (t + 1) ≤ 2 * q := by
        have hmul : (1 - q) * (∑ t ∈ Finset.range (K + 1), q ^ (t + 1)) = q - q ^ (K + 2) := by
          have h := geom_sum_mul_neg q (K + 1)
          have hpull : ∑ t ∈ Finset.range (K + 1), q ^ (t + 1) =
              q * ∑ t ∈ Finset.range (K + 1), q ^ t := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ ↦ by rw [pow_succ, mul_comm]
          rw [hpull]
          have hpow : q * q ^ (K + 1) = q ^ (K + 2) := by ring
          nlinarith
        have hqnn : 0 ≤ q ^ (K + 2) := by positivity
        have hsum_nn : 0 ≤ ∑ t ∈ Finset.range (K + 1), q ^ (t + 1) :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        nlinarith
      have hq_le : q ≤ (91 / 100 : ℝ) ^ r :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) r
      linarith
    linarith
  linarith

/-! ### Component 2: Known-scale random isolator (`|I| ≥ 2 * ℓ`, `D / 4 ≤ |I| < 8 * D`) -/

/-- Sample size `s = max 1 (n / (16 * D))` for a single isolation round at scale `D`. -/
def isolatorSampleSize (n D : ℕ) : ℕ :=
  max 1 (n / (16 * D))

/-- Bit-width `b = Nat.log 2 (isolatorSampleSize n D) + 1` for a single isolation round. -/
def isolatorBitWidth (n D : ℕ) : ℕ :=
  Nat.log 2 (isolatorSampleSize n D) + 1

/-- Unfolding equality for `isolatorSampleSize`. -/
theorem isolatorSampleSize_eq (n D : ℕ) :
    isolatorSampleSize n D = max 1 (n / (16 * D)) := by
  rfl

/-- Unfolding equality for `isolatorBitWidth`. -/
theorem isolatorBitWidth_eq (n D : ℕ) :
    isolatorBitWidth n D = Nat.log 2 (isolatorSampleSize n D) + 1 := by
  rfl

/-- Single-round `2 * b` tests determined by a map `f : Fin s → Fin n`. -/
private def isolatorRoundTests {n s b : ℕ} (f : Fin s → Fin n) :
    Fin (2 * b) → Finset (Fin n) :=
  fun idx ↦
    let p := finProdFinEquiv.symm idx
    let bitVal : Bool := decide (p.1.1 = 1)
    let j : ℕ := p.2.1
    (Finset.univ.filter fun i : Fin s ↦ Nat.testBit i.1 j = bitVal).image f

/-- Single-round zero-false-positive decoder returning `some x` if every bit-pair has exactly one
positive test and the reconstructed index lies in `Fin s`. -/
private def isolatorRoundDecode {n s b : ℕ} (f : Fin s → Fin n) (y : Fin (2 * b) → Bool) :
    Option (Fin n) :=
  if ∀ j : Fin b,
      y (finProdFinEquiv (⟨1, by norm_num⟩, j)) ≠
        y (finProdFinEquiv (⟨0, by norm_num⟩, j)) then
    let idx := ∑ j : Fin b,
      if y (finProdFinEquiv (⟨1, by norm_num⟩, j)) = true then 2 ^ j.1 else 0
    if h : idx < s then some (f ⟨idx, h⟩) else none
  else none

/-- Reconstructing an integer `< 2 ^ b` from its low `b` bits. -/
private theorem sum_testBit_two_pow :
    ∀ (b m : ℕ), m < 2 ^ b →
      (∑ j : Fin b, if Nat.testBit m j.1 = true then 2 ^ j.1 else 0) = m
  | 0, m, hm => by
    simp only [pow_zero] at hm
    have hm0 : m = 0 := by omega
    simp [hm0]
  | b + 1, m, hm => by
    rw [Fin.sum_univ_succ]
    have hlow : m / 2 < 2 ^ b := by
      have : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
      omega
    have ih := sum_testBit_two_pow b (m / 2) hlow
    have htail :
        (∑ j : Fin b, if Nat.testBit m j.succ.1 = true then 2 ^ j.succ.1 else 0) =
          2 * ∑ j : Fin b, if Nat.testBit (m / 2) j.1 = true then 2 ^ j.1 else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have htb : Nat.testBit m (j.1 + 1) = Nat.testBit (m / 2) j.1 := by
        rw [Nat.testBit_succ]
      simp only [Fin.val_succ, htb, pow_succ]
      split_ifs <;> ring
    rw [htail, ih]
    have h0 : Nat.testBit m 0 = decide (m % 2 = 1) := by
      simp [Nat.testBit_zero]
    simp only [Fin.val_zero, pow_zero, h0]
    by_cases hodd : m % 2 = 1
    · simp only [hodd, decide_true, ite_true]; omega
    · simp only [hodd, decide_false, Bool.false_eq_true, ite_false, zero_add]; omega

/-- Zero-false-positive guarantee: whenever `isolatorRoundDecode` returns `some x`, `x ∈ I`. -/
private theorem isolatorRoundDecode_mem_of_some {n s b : ℕ} (hb : 1 ≤ b) (hsb : s ≤ 2 ^ b)
    (I : Finset (Fin n)) (f : Fin s → Fin n) (x : Fin n)
    (hdec : isolatorRoundDecode f (fun idx : Fin (2 * b) ↦
      testResult I (isolatorRoundTests f idx)) = some x) :
    x ∈ I := by
  unfold isolatorRoundDecode at hdec
  dsimp only at hdec
  split_ifs at hdec with hvalid hidx
  · have hx_eq : x = f ⟨∑ j : Fin b,
        if testResult I (isolatorRoundTests f (finProdFinEquiv (⟨1, by norm_num⟩, j))) = true
        then 2 ^ j.1 else 0, hidx⟩ := (Option.some.inj hdec).symm
    have hb1 : 0 < b := by omega
    have h0 := hvalid ⟨0, hb1⟩
    have hex : ∃ i₀ : Fin s, f i₀ ∈ I := by
      cases hpos1 :
          testResult I (isolatorRoundTests f (finProdFinEquiv (⟨1, by norm_num⟩, ⟨0, hb1⟩)))
      · have hpos0 : testResult I
            (isolatorRoundTests f (finProdFinEquiv (⟨0, by norm_num⟩, ⟨0, hb1⟩))) = true := by
          cases h2 : testResult I
              (isolatorRoundTests f (finProdFinEquiv (⟨0, by norm_num⟩, ⟨0, hb1⟩)))
          · exact (h0 (hpos1.trans h2.symm)).elim
          · rfl
        rw [testResult_eq_true_iff_exists] at hpos0
        obtain ⟨y, hyQ, hyI⟩ := hpos0
        simp only [isolatorRoundTests, Equiv.symm_apply_apply, Finset.mem_image] at hyQ
        obtain ⟨i₀, _, rfl⟩ := hyQ
        exact ⟨i₀, hyI⟩
      · rw [testResult_eq_true_iff_exists] at hpos1
        obtain ⟨y, hyQ, hyI⟩ := hpos1
        simp only [isolatorRoundTests, Equiv.symm_apply_apply, Finset.mem_image] at hyQ
        obtain ⟨i₀, _, rfl⟩ := hyQ
        exact ⟨i₀, hyI⟩
    obtain ⟨i₀, hi₀I⟩ := hex
    have hbit : ∀ j : Fin b,
        testResult I (isolatorRoundTests f (finProdFinEquiv (⟨1, by norm_num⟩, j))) =
          Nat.testBit i₀.1 j.1 := by
      intro j
      cases htb : Nat.testBit i₀.1 j.1
      · have hfalse_pos :
            testResult I (isolatorRoundTests f (finProdFinEquiv (⟨0, by norm_num⟩, j))) = true := by
          rw [testResult_eq_true_iff_exists]
          refine ⟨f i₀, ?_, hi₀I⟩
          simp only [isolatorRoundTests, Equiv.symm_apply_apply, Finset.mem_image,
            Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨i₀, by simpa using htb, rfl⟩
        have hne := hvalid j
        rw [hfalse_pos] at hne
        cases h1 : testResult I (isolatorRoundTests f (finProdFinEquiv (⟨1, by norm_num⟩, j)))
        · rfl
        · exact (hne h1).elim
      · rw [testResult_eq_true_iff_exists]
        refine ⟨f i₀, ?_, hi₀I⟩
        simp only [isolatorRoundTests, Equiv.symm_apply_apply, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨i₀, by simpa using htb, rfl⟩
    have hsum_eq :
        (∑ j : Fin b,
          if testResult I (isolatorRoundTests f (finProdFinEquiv (⟨1, by norm_num⟩, j))) = true
          then 2 ^ j.1 else 0) = i₀.1 := by
      simp_rw [hbit]
      exact sum_testBit_two_pow b i₀.1 (lt_of_lt_of_le i₀.2 hsb)
    have hfin_eq : (⟨∑ j : Fin b,
        if testResult I (isolatorRoundTests f (finProdFinEquiv (⟨1, by norm_num⟩, j))) = true
        then 2 ^ j.1 else 0, hidx⟩ : Fin s) = i₀ := Fin.ext hsum_eq
    rw [hx_eq, hfin_eq]
    exact hi₀I

/-- Exact isolation recovery: if `i₀` is the unique index with `f i₀ ∈ I`, then
`isolatorRoundDecode` returns `some (f i₀)`. -/
private theorem isolatorRoundDecode_eq_some_of_unique {n s b : ℕ} (hsb : s ≤ 2 ^ b)
    (I : Finset (Fin n)) (f : Fin s → Fin n) (i₀ : Fin s)
    (hi₀ : f i₀ ∈ I) (huniq : ∀ i : Fin s, i ≠ i₀ → f i ∉ I) :
    isolatorRoundDecode f (fun idx : Fin (2 * b) ↦
      testResult I (isolatorRoundTests f idx)) = some (f i₀) := by
  have htest_bit : ∀ (j : Fin b) (c : Fin 2),
      testResult I (isolatorRoundTests f (finProdFinEquiv (c, j))) =
        decide (Nat.testBit i₀.1 j.1 = decide (c.1 = 1)) := by
    intro j c
    apply Bool.eq_iff_iff.mpr
    rw [testResult_eq_true_iff_exists, decide_eq_true_iff]
    simp only [isolatorRoundTests, Equiv.symm_apply_apply, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, ⟨i, hi_bit, rfl⟩, hiI⟩
      have hii₀ : i = i₀ := by
        by_contra hne
        exact huniq i hne hiI
      rwa [← hii₀]
    · intro hbit
      exact ⟨f i₀, ⟨i₀, hbit, rfl⟩, hi₀⟩
  have hvalid : ∀ j : Fin b,
      testResult I (isolatorRoundTests f (finProdFinEquiv (⟨1, by norm_num⟩, j))) ≠
        testResult I (isolatorRoundTests f (finProdFinEquiv (⟨0, by norm_num⟩, j))) := by
    intro j
    rw [htest_bit j ⟨1, by norm_num⟩, htest_bit j ⟨0, by norm_num⟩]
    cases Nat.testBit i₀.1 j.1 <;> decide
  have hsum :
      (∑ j : Fin b,
        if testResult I (isolatorRoundTests f (finProdFinEquiv (⟨1, by norm_num⟩, j))) = true
        then 2 ^ j.1 else 0) = i₀.1 := by
    have h1 : ∀ j : Fin b,
        testResult I (isolatorRoundTests f (finProdFinEquiv (⟨1, by norm_num⟩, j))) =
          Nat.testBit i₀.1 j.1 := by
      intro j
      rw [htest_bit j ⟨1, by norm_num⟩]
      cases Nat.testBit i₀.1 j.1 <;> rfl
    simp_rw [h1]
    exact sum_testBit_two_pow b i₀.1 (lt_of_lt_of_le i₀.2 hsb)
  unfold isolatorRoundDecode
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hvalid)]
  have hlt : (∑ j : Fin b,
      if testResult I (isolatorRoundTests f (finProdFinEquiv (⟨1, by norm_num⟩, j))) = true
      then 2 ^ j.1 else 0) < s := hsum.symm ▸ i₀.2
  rw [dite_eq_left_of_eq_true (eq_true hlt)]
  exact congrArg some (congrArg f (Fin.ext hsum))

/-- Accumulate decoded elements across `R` rounds starting from `U₀`. -/
private def accumulateRounds {n s b : ℕ} :
    ∀ (R : ℕ), (Fin R → Fin s → Fin n) → (Fin R → Fin (2 * b) → Bool) → Finset (Fin n)
  | 0, _, _ => ∅
  | R + 1, fseq, yseq =>
      let prev := accumulateRounds R (fun i ↦ fseq i.succ) (fun i ↦ yseq i.succ)
      match isolatorRoundDecode (fseq 0) (yseq 0) with
      | some x => insert x prev
      | none => prev

/-- The accumulated set is always a subset of `I` (zero false positives across all rounds). -/
private theorem accumulateRounds_subset {n s b : ℕ} (hb : 1 ≤ b) (hsb : s ≤ 2 ^ b)
    (I : Finset (Fin n)) :
    ∀ (R : ℕ) (fseq : Fin R → Fin s → Fin n),
      accumulateRounds R fseq
        (fun r (idx : Fin (2 * b)) ↦ testResult I (isolatorRoundTests (fseq r) idx)) ⊆ I
  | 0, _ => Finset.empty_subset I
  | R + 1, fseq => by
    unfold accumulateRounds
    have ih := accumulateRounds_subset hb hsb I R (fun i ↦ fseq i.succ)
    cases hdec : isolatorRoundDecode (fseq 0)
        (fun idx : Fin (2 * b) ↦ testResult I (isolatorRoundTests (fseq 0) idx)) with
    | none => exact ih
    | some x =>
      exact Finset.insert_subset_iff.mpr
        ⟨isolatorRoundDecode_mem_of_some hb hsb I (fseq 0) x hdec, ih⟩

/-- Known-scale random isolator algorithm running `R` independent rounds of `2 * b` tests. -/
def isolatorAlg (n ℓ D R : ℕ) (hn : 0 < n) :
    RandomizedNonAdaptiveAlgorithm n (R * (2 * isolatorBitWidth n D))
      (Fin R → Fin (isolatorSampleSize n D) → Fin n) where
  seedDist :=
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    iid (uniformOfFintype (Fin (isolatorSampleSize n D) → Fin n)) R
  tests fseq idx :=
    let p := finProdFinEquiv.symm idx
    isolatorRoundTests (fseq p.1) p.2
  output fseq y :=
    let yseq : Fin R → Fin (2 * isolatorBitWidth n D) → Bool :=
      fun r j ↦ y (finProdFinEquiv (r, j))
    takeFinset ℓ (accumulateRounds R fseq yseq)

/-- Single-round hit probability: when `2 * ℓ ≤ |I|`, `D / 4 ≤ |I| < 8 * D`, `1 ≤ D`, and
`U ⊆ I` with `|U| < ℓ`, a uniform `f : Fin s → Fin n` yields a new element `x ∈ I \ U` with
probability at least `1 / 512`. -/
private theorem isolator_single_round_hit {n ℓ D : ℕ} [Nonempty (Fin n)] (hn : 0 < n) (hD : 1 ≤ D)
    (I U : Finset (Fin n)) (hUsub : U ⊆ I) (hUlt : U.card < ℓ) (h2ℓ : 2 * ℓ ≤ I.card)
    (hD_lo : D ≤ 4 * I.card) (hD_hi : I.card < 8 * D) :
    let s := isolatorSampleSize n D
    let b := isolatorBitWidth n D
    (1 / 512 : ℝ) ≤
      ((uniformOfFintype (Fin s → Fin n)).toOuterMeasure
        {f | ∃ x ∈ I \ U,
          isolatorRoundDecode f (fun idx : Fin (2 * b) ↦
            testResult I (isolatorRoundTests f idx)) = some x}).toReal := by
  classical
  intro s b
  have hs_pos : 1 ≤ s := le_max_left 1 _
  have hsb : s ≤ 2 ^ b := (Nat.lt_pow_succ_log_self (by norm_num) s).le
  let E : Fin s → Finset (Fin s → Fin n) := fun i₀ ↦
    Finset.univ.filter fun f ↦ f i₀ ∈ I \ U ∧ ∀ i : Fin s, i ≠ i₀ → f i ∉ I
  have hE_disj : ((Finset.univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint E := by
    intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro f h1 h2
    have hf1 := (Finset.mem_filter.mp h1).2
    have hf2 := (Finset.mem_filter.mp h2).2
    have : f i₂ ∈ I := (Finset.mem_sdiff.mp hf2.1).1
    exact hf1.2 i₂ hne.symm this
  have hE_sub :
      Finset.univ.biUnion E ⊆ Finset.univ.filter fun f : Fin s → Fin n ↦
        ∃ x ∈ I \ U,
          isolatorRoundDecode f (fun idx : Fin (2 * b) ↦
            testResult I (isolatorRoundTests f idx)) = some x := by
    intro f hf
    obtain ⟨i₀, _, hfE⟩ := Finset.mem_biUnion.mp hf
    have hprop := (Finset.mem_filter.mp hfE).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ f, f i₀, hprop.1, ?_⟩
    exact isolatorRoundDecode_eq_some_of_unique hsb I f i₀
      (Finset.mem_sdiff.mp hprop.1).1 hprop.2
  -- Exact cardinality of each E i₀: (I \ U).card * (n - I.card) ^ (s - 1).
  have hE_card : ∀ i₀ : Fin s, (E i₀).card = (I \ U).card * (n - I.card) ^ (s - 1) := by
    intro i₀
    let e : (Fin s → Fin n) ≃ Fin n × ({i : Fin s // i ≠ i₀} → Fin n) :=
      { toFun := fun f ↦ (f i₀, fun j ↦ f j.1)
        invFun := fun p i ↦ if hi : i = i₀ then p.1 else p.2 ⟨i, hi⟩
        left_inv := fun f ↦ by funext i; by_cases hi : i = i₀ <;> simp [hi]
        right_inv := fun ⟨a, g⟩ ↦ by
          refine Prod.ext (by simp) ?_
          funext j; simp [j.2] }
    let T : Finset (Fin n × ({i : Fin s // i ≠ i₀} → Fin n)) :=
      (I \ U) ×ˢ (Fintype.piFinset fun _ : {i : Fin s // i ≠ i₀} ↦ Finset.univ \ I)
    have hbij : (E i₀).card = T.card := by
      refine Finset.card_bij (fun f _ ↦ e f) ?_ ?_ ?_
      · intro f hf
        have hprop := (Finset.mem_filter.mp hf).2
        refine Finset.mem_product.mpr ⟨hprop.1, Fintype.mem_piFinset.mpr fun j ↦ ?_⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hprop.2 j.1 j.2⟩
      · intro f₁ _ f₂ _ heq
        exact e.injective heq
      · intro p hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        have h1 := (Finset.mem_product.mp hp).1
        have h2 := Fintype.mem_piFinset.mp (Finset.mem_product.mp hp).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · simpa [e] using h1
        · intro i hi
          have := (Finset.mem_sdiff.mp (h2 ⟨i, hi⟩)).2
          simpa [e, hi] using this
    rw [hbij, Finset.card_product, Fintype.card_piFinset, Finset.prod_const]
    have hsub_card : Fintype.card {i : Fin s // i ≠ i₀} = s - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have hdiff_card : (Finset.univ \ I).card = n - I.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_univ, hsub_card, hdiff_card]
  have hprob_eq :
      ((uniformOfFintype (Fin s → Fin n)).toOuterMeasure
        {f | ∃ x ∈ I \ U,
          isolatorRoundDecode f (fun idx : Fin (2 * b) ↦
            testResult I (isolatorRoundTests f idx)) = some x}).toReal =
      ((Finset.univ.filter fun f : Fin s → Fin n ↦
        ∃ x ∈ I \ U,
          isolatorRoundDecode f (fun idx : Fin (2 * b) ↦
            testResult I (isolatorRoundTests f idx)) = some x).card : ℝ) /
        ((n : ℝ) ^ s) := by
    rw [toOuterMeasure_uniformOfFintype_toReal]
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    rfl
  rw [hprob_eq]
  have hcard_ge : s * (I \ U).card * (n - I.card) ^ (s - 1) ≤
      (Finset.univ.filter fun f : Fin s → Fin n ↦
        ∃ x ∈ I \ U,
          isolatorRoundDecode f (fun idx : Fin (2 * b) ↦
            testResult I (isolatorRoundTests f idx)) = some x).card := by
    have hbi : (Finset.univ.biUnion E).card = s * ((I \ U).card * (n - I.card) ^ (s - 1)) := by
      rw [Finset.card_biUnion hE_disj]
      simp [hE_card]
    calc s * (I \ U).card * (n - I.card) ^ (s - 1)
        = (Finset.univ.biUnion E).card := by rw [hbi]; ring
      _ ≤ _ := Finset.card_le_card hE_sub
  have hIU_ge : I.card ≤ 2 * (I \ U).card := by
    rw [Finset.card_sdiff_of_subset hUsub]
    omega
  have hIn : I.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ I
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hfrac :
      ((s : ℝ) * ((I \ U).card : ℝ) / (n : ℝ)) * (1 - (I.card : ℝ) / (n : ℝ)) ^ (s - 1) ≤
        ((s * (I \ U).card * (n - I.card) ^ (s - 1) : ℕ) : ℝ) / (n : ℝ) ^ s := by
    have hsub : (1 - (I.card : ℝ) / (n : ℝ)) = ((n - I.card : ℕ) : ℝ) / (n : ℝ) := by
      rw [Nat.cast_sub hIn]; field_simp [hn_pos.ne']
    rw [hsub, div_pow]
    have hpow : (n : ℝ) * (n : ℝ) ^ (s - 1) = (n : ℝ) ^ s := by
      have : s = (s - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ]
      ring
    push_cast
    rw [div_mul_div_comm, hpow]
  have hcard_R :
      ((s * (I \ U).card * (n - I.card) ^ (s - 1) : ℕ) : ℝ) / (n : ℝ) ^ s ≤
      ((Finset.univ.filter fun f : Fin s → Fin n ↦
        ∃ x ∈ I \ U,
          isolatorRoundDecode f (fun idx : Fin (2 * b) ↦
            testResult I (isolatorRoundTests f idx)) = some x).card : ℝ) / (n : ℝ) ^ s :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_ge) (by positivity)
  suffices hmain : (1 / 512 : ℝ) ≤
      ((s : ℝ) * ((I \ U).card : ℝ) / (n : ℝ)) * (1 - (I.card : ℝ) / (n : ℝ)) ^ (s - 1) by
    exact hmain.trans (hfrac.trans hcard_R)
  by_cases h16D : 16 * D ≤ n
  · have hs_eq : s = n / (16 * D) := max_eq_right (Nat.div_pos h16D (by omega))
    have h16Ds_le : 16 * D * s ≤ n := hs_eq ▸ Nat.mul_div_le n (16 * D)
    have hn_le_32Ds : n ≤ 32 * D * s := by
      have hrem : n < 16 * D * (s + 1) := by
        rw [hs_eq]; exact Nat.lt_mul_div_succ n (by omega)
      nlinarith
    have hfac1 : (1 / 256 : ℝ) ≤ (s : ℝ) * ((I \ U).card : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      have hnat : n ≤ 256 * (s * (I \ U).card) := by nlinarith
      have hR : (n : ℝ) ≤ 256 * ((s : ℝ) * ((I \ U).card : ℝ)) := by exact_mod_cast hnat
      linarith
    have hfac2 : (1 / 2 : ℝ) ≤ (1 - (I.card : ℝ) / (n : ℝ)) ^ (s - 1) := by
      have hbern : 1 - ((s - 1 : ℕ) : ℝ) * ((I.card : ℝ) / (n : ℝ)) ≤
          (1 - (I.card : ℝ) / (n : ℝ)) ^ (s - 1) := by
        have hx : (-2 : ℝ) ≤ -((I.card : ℝ) / (n : ℝ)) := by
          have : (I.card : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hIn)
          linarith
        have h := one_add_mul_le_pow hx (s - 1)
        have h1 : 1 + ((s - 1 : ℕ) : ℝ) * -((I.card : ℝ) / (n : ℝ)) =
            1 - ((s - 1 : ℕ) : ℝ) * ((I.card : ℝ) / (n : ℝ)) := by ring
        have h2 : 1 + -((I.card : ℝ) / (n : ℝ)) = 1 - (I.card : ℝ) / (n : ℝ) := by ring
        rw [h1, h2] at h
        exact h
      have hsmul : ((s - 1 : ℕ) : ℝ) * ((I.card : ℝ) / (n : ℝ)) ≤ 1 / 2 := by
        rw [mul_div_assoc', div_le_iff₀ hn_pos]
        have hs_sub : s - 1 ≤ s := Nat.sub_le s 1
        have hnat1 : (s - 1) * I.card ≤ s * I.card := Nat.mul_le_mul_right _ hs_sub
        have hnat : 2 * ((s - 1) * I.card) ≤ n := by nlinarith
        have hR : 2 * (((s - 1 : ℕ) : ℝ) * (I.card : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hnat
        linarith
      linarith
    nlinarith
  · have hs_eq : s = 1 := by
      have hdiv0 : n / (16 * D) = 0 := Nat.div_eq_of_lt (by omega)
      simp [s, isolatorSampleSize, hdiv0]
    rw [hs_eq]
    simp only [Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
    rw [le_div_iff₀ hn_pos]
    have hnat : n ≤ 512 * (I \ U).card := by omega
    have hR : (n : ℝ) ≤ 512 * ((I \ U).card : ℝ) := by exact_mod_cast hnat
    linarith

/-- **Known-scale isolator guarantee**: for `2 * ℓ ≤ |I|`, `1 ≤ D`, `D / 4 ≤ |I| < 8 * D`,
the isolator succeeds with probability at least `1 - (1023 / 1024) ^ R * 2 ^ ℓ`. -/
theorem isolatorAlg_succeeds {n ℓ D R : ℕ} (hn : 0 < n) (hD : 1 ≤ D)
    (I : Finset (Fin n)) (h2ℓ : 2 * ℓ ≤ I.card)
    (hD_lo : D ≤ 4 * I.card) (hD_hi : I.card < 8 * D) :
    1 - (1023 / 1024 : ℝ) ^ R * (2 : ℝ) ^ ℓ ≤ (isolatorAlg n ℓ D R hn).successProb ℓ I := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set s := isolatorSampleSize n D
  set b := isolatorBitWidth n D
  have hb1 : 1 ≤ b := Nat.succ_le_succ (Nat.zero_le _)
  have hsb : s ≤ 2 ^ b := (Nat.lt_pow_succ_log_self (by norm_num) s).le
  -- Potential function Φ(U) = if ℓ ≤ |U| then 0 else 2 ^ (ℓ - |U|).
  let Φ : Finset (Fin n) → ℝ := fun U ↦ if ℓ ≤ U.card then 0 else (2 : ℝ) ^ (ℓ - U.card)
  have hΦ_nn : ∀ U, 0 ≤ Φ U := fun U ↦ by dsimp only [Φ]; split_ifs <;> positivity
  let step : Finset (Fin n) → (Fin s → Fin n) → Finset (Fin n) := fun U f ↦
    match isolatorRoundDecode f (fun idx : Fin (2 * b) ↦
        testResult I (isolatorRoundTests f idx)) with
    | some x => insert x U
    | none => U
  -- One-step expected potential contraction: E_f[Φ(step U f)] ≤ (1023 / 1024) * Φ(U).
  have hstep_decay : ∀ U : Finset (Fin n), U ⊆ I →
      (∑ f : Fin s → Fin n,
          (uniformOfFintype (Fin s → Fin n) f).toReal * Φ (step U f)) ≤
        (1023 / 1024 : ℝ) * Φ U := by
    intro U hUsub
    by_cases hUge : ℓ ≤ U.card
    · have h0 : ∀ f, Φ (step U f) = 0 := by
        intro f
        have hsub : U ⊆ step U f := by
          dsimp only [step]
          cases isolatorRoundDecode f _ with
          | none => exact Finset.Subset.refl U
          | some x => exact Finset.subset_insert x U
        have hle : ℓ ≤ (step U f).card := hUge.trans (Finset.card_le_card hsub)
        simp [Φ, hle]
      simp [Φ, hUge, h0]
    · have hUlt : U.card < ℓ := lt_of_not_ge hUge
      let hit : (Fin s → Fin n) → Prop := fun f ↦
        ∃ x ∈ I \ U,
          isolatorRoundDecode f (fun idx : Fin (2 * b) ↦
            testResult I (isolatorRoundTests f idx)) = some x
      have hpoint : ∀ f : Fin s → Fin n,
          Φ (step U f) ≤ Φ U - (if hit f then Φ U / 2 else 0) := by
        intro f
        by_cases hf : hit f
        · simp only [hf, ite_true]
          obtain ⟨x, hxIU, hdec⟩ := hf
          have hxnotU : x ∉ U := (Finset.mem_sdiff.mp hxIU).2
          have hstep_eq : step U f = insert x U := by simp [step, hdec]
          have hcard : (step U f).card = U.card + 1 := by
            rw [hstep_eq, Finset.card_insert_of_notMem hxnotU]
          dsimp only [Φ]
          simp only [hcard, hUge, ite_false]
          split_ifs with hge1
          · have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ (ℓ - U.card) := by positivity
            linarith
          · have hpow : (2 : ℝ) ^ (ℓ - U.card) = 2 * (2 : ℝ) ^ (ℓ - (U.card + 1)) := by
              have : ℓ - U.card = (ℓ - (U.card + 1)) + 1 := by omega
              rw [this, pow_succ]; ring
            linarith
        · simp only [hf, ite_false, sub_zero]
          have hsub : U ⊆ step U f := by
            dsimp only [step]
            cases isolatorRoundDecode f _ with
            | none => exact Finset.Subset.refl U
            | some x => exact Finset.subset_insert x U
          have hle : U.card ≤ (step U f).card := Finset.card_le_card hsub
          dsimp only [Φ]
          simp only [hUge, ite_false]
          split_ifs with hge1
          · positivity
          · exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hsum_le :
          (∑ f : Fin s → Fin n, (uniformOfFintype (Fin s → Fin n) f).toReal * Φ (step U f)) ≤
            Φ U - (Φ U / 2) *
              ((uniformOfFintype (Fin s → Fin n)).toOuterMeasure {f | hit f}).toReal := by
        calc ∑ f : Fin s → Fin n, (uniformOfFintype (Fin s → Fin n) f).toReal * Φ (step U f)
            ≤ ∑ f : Fin s → Fin n, (uniformOfFintype (Fin s → Fin n) f).toReal *
                (Φ U - if hit f then Φ U / 2 else 0) :=
              Finset.sum_le_sum fun f _ ↦ mul_le_mul_of_nonneg_left (hpoint f) ENNReal.toReal_nonneg
          _ = (∑ f : Fin s → Fin n, (uniformOfFintype (Fin s → Fin n) f).toReal * Φ U) -
                ∑ f : Fin s → Fin n, (uniformOfFintype (Fin s → Fin n) f).toReal *
                  (if hit f then Φ U / 2 else 0) := by
              simp_rw [mul_sub, Finset.sum_sub_distrib]
          _ = Φ U - (Φ U / 2) *
                ((uniformOfFintype (Fin s → Fin n)).toOuterMeasure {f | hit f}).toReal := by
              congr 1
              · rw [← Finset.sum_mul, sum_toReal, one_mul]
              · rw [toOuterMeasure_toReal_eq_sum_ite, Finset.mul_sum]
                refine Finset.sum_congr rfl fun f _ ↦ ?_
                simp only [Set.mem_ofPred_eq]
                split_ifs <;> ring
      have hhit := isolator_single_round_hit hn hD I U hUsub hUlt h2ℓ hD_lo hD_hi
      have hΦnn : 0 ≤ Φ U := hΦ_nn U
      nlinarith
  let roundAns : (Fin s → Fin n) → Fin (2 * b) → Bool :=
    fun f idx ↦ testResult I (isolatorRoundTests f idx)
  -- Induct on R to show E[Φ(accumulateRounds R fseq)] ≤ (1023 / 1024) ^ R * 2 ^ ℓ.
  have hexp_bound : ∀ (R' : ℕ),
      (∑ fseq : Fin R' → Fin s → Fin n,
          (iid (uniformOfFintype (Fin s → Fin n)) R' fseq).toReal *
            Φ (accumulateRounds R' fseq (fun r ↦ roundAns (fseq r)))) ≤
        (1023 / 1024 : ℝ) ^ R' * (2 : ℝ) ^ ℓ := by
    intro R'
    induction R' with
    | zero =>
      have hv0 : ∀ v : Fin 0 → Fin s → Fin n, v = Fin.elim0 := fun v ↦ funext fun i ↦ i.elim0
      rw [Finset.sum_eq_single Fin.elim0]
      · have hmass : (iid (uniformOfFintype (Fin s → Fin n)) 0 Fin.elim0).toReal = 1 := by
          simp [iid_apply]
        rw [hmass, one_mul, pow_zero, one_mul]
        dsimp only [accumulateRounds, Φ]
        simp only [Finset.card_empty, Nat.sub_zero]
        by_cases h0 : ℓ ≤ 0
        · simp only [h0, ite_true]; positivity
        · simp only [h0, ite_false]; exact le_rfl
      · intro v _ hne; exact (hne (hv0 v)).elim
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    | succ R' ih =>
      let e : (Fin s → Fin n) × (Fin R' → Fin s → Fin n) ≃ (Fin (R' + 1) → Fin s → Fin n) :=
        { toFun := fun p ↦ Fin.cons (α := fun _ ↦ Fin s → Fin n) p.1 p.2
          invFun := fun fseq ↦ (fseq 0, fun i ↦ fseq i.succ)
          left_inv := fun ⟨f0, ft⟩ ↦ by ext <;> simp
          right_inv := fun fseq ↦ by funext i; refine Fin.cases ?_ ?_ i <;> simp }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      have hmass : ∀ (f0 : Fin s → Fin n) (ft : Fin R' → Fin s → Fin n),
          (iid (uniformOfFintype (Fin s → Fin n)) (R' + 1)
              (Fin.cons (α := fun _ ↦ Fin s → Fin n) f0 ft)).toReal =
            (uniformOfFintype (Fin s → Fin n) f0).toReal *
              (iid (uniformOfFintype (Fin s → Fin n)) R' ft).toReal := by
        intro f0 ft
        rw [iid_apply, iid_apply, Fin.prod_univ_succ, ENNReal.toReal_mul, ENNReal.toReal_prod,
          ENNReal.toReal_prod]
        simp
      have hacc : ∀ (f0 : Fin s → Fin n) (ft : Fin R' → Fin s → Fin n),
          accumulateRounds (R' + 1) (Fin.cons (α := fun _ ↦ Fin s → Fin n) f0 ft)
            (fun r ↦ roundAns (Fin.cons (α := fun _ ↦ Fin s → Fin n) f0 ft r)) =
          step (accumulateRounds R' ft (fun r ↦ roundAns (ft r))) f0 := by
        intro f0 ft
        simp [accumulateRounds, step, roundAns]
      simp only [e, Equiv.coe_fn_mk]
      simp_rw [hmass, hacc]
      rw [Finset.sum_comm]
      calc ∑ ft : Fin R' → Fin s → Fin n, ∑ f0 : Fin s → Fin n,
              (uniformOfFintype (Fin s → Fin n) f0).toReal *
                (iid (uniformOfFintype (Fin s → Fin n)) R' ft).toReal *
                  Φ (step (accumulateRounds R' ft (fun r ↦ roundAns (ft r))) f0)
          = ∑ ft : Fin R' → Fin s → Fin n,
              (iid (uniformOfFintype (Fin s → Fin n)) R' ft).toReal *
                ∑ f0 : Fin s → Fin n, (uniformOfFintype (Fin s → Fin n) f0).toReal *
                  Φ (step (accumulateRounds R' ft (fun r ↦ roundAns (ft r))) f0) := by
              refine Finset.sum_congr rfl fun ft _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun f0 _ ↦ by ring
        _ ≤ ∑ ft : Fin R' → Fin s → Fin n,
              (iid (uniformOfFintype (Fin s → Fin n)) R' ft).toReal *
                ((1023 / 1024 : ℝ) * Φ (accumulateRounds R' ft (fun r ↦ roundAns (ft r)))) := by
              refine Finset.sum_le_sum fun ft _ ↦ mul_le_mul_of_nonneg_left
                (hstep_decay _ (accumulateRounds_subset hb1 hsb I R' ft)) ENNReal.toReal_nonneg
        _ = (1023 / 1024 : ℝ) * ∑ ft : Fin R' → Fin s → Fin n,
              (iid (uniformOfFintype (Fin s → Fin n)) R' ft).toReal *
                Φ (accumulateRounds R' ft (fun r ↦ roundAns (ft r))) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ft _ ↦ by ring
        _ ≤ (1023 / 1024 : ℝ) * ((1023 / 1024 : ℝ) ^ R' * (2 : ℝ) ^ ℓ) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1023 / 1024 : ℝ) ^ (R' + 1) * (2 : ℝ) ^ ℓ := by rw [pow_succ]; ring
  -- Convert Markov inequality on Φ to successProb ≥ 1 - (1023 / 1024) ^ R * 2 ^ ℓ.
  let alg := isolatorAlg n ℓ D R hn
  rw [alg.successProb_eq_toOuterMeasure]
  have hcompl := toOuterMeasure_toReal_add_compl alg.seedDist {fseq | alg.succeeds ℓ I fseq}
  have hfail_le :
      (alg.seedDist.toOuterMeasure {fseq | alg.succeeds ℓ I fseq}ᶜ).toReal ≤
        (1023 / 1024 : ℝ) ^ R * (2 : ℝ) ^ ℓ := by
    rw [toOuterMeasure_toReal_eq_sum_ite]
    have hpt : ∀ fseq : Fin R → Fin s → Fin n,
        (if fseq ∈ {fseq | alg.succeeds ℓ I fseq}ᶜ then (1 : ℝ) else 0) ≤
          Φ (accumulateRounds R fseq (fun r ↦ roundAns (fseq r))) := by
      intro fseq
      change (if ¬ alg.succeeds ℓ I fseq then (1 : ℝ) else 0) ≤ _
      by_cases hsucc : alg.succeeds ℓ I fseq
      · simp only [hsucc, not_true_eq_false, ite_false]
        exact hΦ_nn _
      · simp only [hsucc, not_false_eq_true, ite_true]
        have hlt : (accumulateRounds R fseq (fun r ↦ roundAns (fseq r))).card < ℓ := by
          by_contra hge
          apply hsucc
          rw [alg.succeeds_iff]
          have hsub_I : accumulateRounds R fseq (fun r ↦ roundAns (fseq r)) ⊆ I :=
            accumulateRounds_subset hb1 hsb I R fseq
          have hrew : alg.output fseq (alg.answerVector I fseq) =
              takeFinset ℓ (accumulateRounds R fseq (fun r ↦ roundAns (fseq r))) := by
            have hy : (fun r j ↦ alg.answerVector I fseq (finProdFinEquiv (r, j))) =
                fun r ↦ roundAns (fseq r) := by
              funext r j
              rw [alg.answerVector_apply]
              dsimp only [alg, isolatorAlg, roundAns]
              rw [Equiv.symm_apply_apply]
            change takeFinset ℓ (accumulateRounds R fseq
              (fun r j ↦ alg.answerVector I fseq (finProdFinEquiv (r, j)))) = _
            congr 1
            exact congrArg (accumulateRounds R fseq) hy
          rw [hrew]
          exact ⟨card_takeFinset_of_le (not_lt.mp hge), (takeFinset_subset _ _).trans hsub_I⟩
        dsimp only [Φ]
        split_ifs
        · omega
        · exact one_le_pow₀ (by norm_num)
    calc ∑ fseq : Fin R → Fin s → Fin n, (alg.seedDist fseq).toReal *
            (if fseq ∈ {fseq | alg.succeeds ℓ I fseq}ᶜ then (1 : ℝ) else 0)
        ≤ ∑ fseq : Fin R → Fin s → Fin n, (alg.seedDist fseq).toReal *
            Φ (accumulateRounds R fseq (fun r ↦ roundAns (fseq r))) :=
          Finset.sum_le_sum fun fseq _ ↦ mul_le_mul_of_nonneg_left (hpt fseq) ENNReal.toReal_nonneg
      _ ≤ (1023 / 1024 : ℝ) ^ R * (2 : ℝ) ^ ℓ := hexp_bound R
  linarith

/-! ### Component 3: COMP partial detector (`ℓ ≤ |I| ≤ 16 * ℓ`) -/

/-- Inclusion probability `1 / (32 * ℓ) ∈ [0, 1]` for COMP tests. -/
private def compProb (ℓ : ℕ) : unitInterval :=
  ⟨if ℓ = 0 then 0 else (32 * (ℓ : ℝ))⁻¹, by
    split_ifs with h
    · exact ⟨le_rfl, zero_le_one⟩
    · have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero h)
      exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩⟩

/-- COMP non-adaptive partial-detection algorithm using `M` i.i.d. `Bernoulli(1 / (32 * ℓ))` tests
and returning `takeFinset ℓ` of the uneliminated items. -/
def compAlg (n ℓ M : ℕ) :
    RandomizedNonAdaptiveAlgorithm n M (Fin M → Fin n → Bool) where
  seedDist := iid (bernDist n (compProb ℓ)) M
  tests seed t := vecToSet (seed t)
  output seed y :=
    let U := Finset.univ.filter fun x : Fin n ↦ ∀ t : Fin M, x ∈ vecToSet (seed t) → y t = true
    takeFinset ℓ U

/-- **COMP guarantee**: for `1 ≤ ℓ`, `ℓ ≤ |I| ≤ 16 * ℓ`, `compAlg n ℓ M` succeeds with probability
at least `1 - n * exp(-M / (64 * ℓ))`. -/
theorem compAlg_succeeds {n ℓ M : ℕ} (hℓ : 1 ≤ ℓ) (I : Finset (Fin n))
    (hI_lo : ℓ ≤ I.card) (hI_hi : I.card ≤ 16 * ℓ) :
    1 - (n : ℝ) * Real.exp (-(M : ℝ) / (64 * (ℓ : ℝ))) ≤ (compAlg n ℓ M).successProb ℓ I := by
  classical
  let p := compProb ℓ
  have hp_eq : (p : ℝ) = (32 * (ℓ : ℝ))⁻¹ := by
    have h0 : ℓ ≠ 0 := by omega
    simp [p, compProb, h0]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by rw [hp_eq]; positivity
  -- Single-test probability that a fixed non-defective y ∉ I is eliminated.
  have hsingle_elim : ∀ y : Fin n, y ∉ I →
      (1 / (64 * (ℓ : ℝ))) ≤
        ((bernDist n p).toOuterMeasure
          {v | v y = true ∧ ∀ x ∈ I, v x = false}).toReal := by
    intro y hyI
    have hdisj : Disjoint ({y} : Finset (Fin n)) I := Finset.disjoint_singleton_left.mpr hyI
    have hfact := bernDist_sum_mul_of_disjoint p {y} I hdisj
      (fun v ↦ if v y = true then (1 : ℝ) else 0)
      (fun v ↦ if ∀ x ∈ I, v x = false then (1 : ℝ) else 0)
      (fun v₁ v₂ hvw ↦ by rw [hvw y (Finset.mem_singleton_self y)])
      (fun v₁ v₂ hvw ↦ by
        have : (∀ x ∈ I, v₁ x = false) ↔ (∀ x ∈ I, v₂ x = false) :=
          forall₂_congr fun x hx ↦ by rw [hvw x hx]
        simp [this])
    have heq : ((bernDist n p).toOuterMeasure {v | v y = true ∧ ∀ x ∈ I, v x = false}).toReal =
        (p : ℝ) * (1 - (p : ℝ)) ^ I.card := by
      have h1 : ((bernDist n p).toOuterMeasure {v | v y = true ∧ ∀ x ∈ I, v x = false}).toReal =
          ∑ v : Fin n → Bool, (bernDist n p v).toReal *
            ((if v y = true then (1 : ℝ) else 0) *
              (if ∀ x ∈ I, v x = false then (1 : ℝ) else 0)) := by
        rw [toOuterMeasure_toReal_eq_sum_ite]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        congr 1; by_cases h1 : v y = true <;> by_cases h2 : ∀ x ∈ I, v x = false <;> simp [h1, h2]
      have h2 : (∑ v : Fin n → Bool, (bernDist n p v).toReal *
          if v y = true then (1 : ℝ) else 0) = (p : ℝ) := by
        rw [← bernDist_prob_single_true p y, toOuterMeasure_toReal_eq_sum_ite]; rfl
      have h3 : (∑ v : Fin n → Bool, (bernDist n p v).toReal *
          if ∀ x ∈ I, v x = false then (1 : ℝ) else 0) = (1 - (p : ℝ)) ^ I.card := by
        rw [← bernDist_prob_disjoint p I, toOuterMeasure_toReal_eq_sum_ite]; rfl
      rw [h1, hfact, h2, h3]
    rw [heq]
    have hbern : (1 / 2 : ℝ) ≤ (1 - (p : ℝ)) ^ I.card := by
      have hp1 : (-2 : ℝ) ≤ -(p : ℝ) := by
        have hle : (p : ℝ) ≤ 1 := p.2.2
        linarith
      have h1 := one_add_mul_le_pow hp1 I.card
      have h2 : (I.card : ℝ) * (p : ℝ) ≤ 1 / 2 := by
        rw [hp_eq, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        have hR : (I.card : ℝ) ≤ 16 * (ℓ : ℝ) := by exact_mod_cast hI_hi
        linarith
      have hrew : 1 + (I.card : ℝ) * -(p : ℝ) = 1 - (I.card : ℝ) * (p : ℝ) := by ring
      have hrew2 : 1 + -(p : ℝ) = 1 - (p : ℝ) := by ring
      rw [hrew, hrew2] at h1
      linarith
    have h64 : 1 / (64 * (ℓ : ℝ)) = (p : ℝ) * (1 / 2) := by
      rw [hp_eq]; field_simp [show (ℓ : ℝ) ≠ 0 by positivity]; ring
    rw [h64]
    exact mul_le_mul_of_nonneg_left hbern hp_pos.le
  -- Across M i.i.d. tests, probability that y ∉ I survives all tests is ≤ exp(-M / (64 * ℓ)).
  let survives : Fin n → (Fin M → Fin n → Bool) → Prop := fun y seed ↦
    ∀ t : Fin M, ¬ (seed t y = true ∧ ∀ x ∈ I, seed t x = false)
  have hsurv_le : ∀ y : Fin n, y ∉ I →
      ((iid (bernDist n p) M).toOuterMeasure {seed | survives y seed}).toReal ≤
        Real.exp (-(M : ℝ) / (64 * (ℓ : ℝ))) := by
    intro y hyI
    let goodSingle : (Fin n → Bool) → Prop := fun v ↦ v y = true ∧ ∀ x ∈ I, v x = false
    let qy : PMF Bool := (bernDist n p).map fun v ↦ decide (goodSingle v)
    have hmap : (iid (bernDist n p) M).map (fun seed t ↦ decide (goodSingle (seed t))) =
        iid qy M := by
      rw [← piFin_const, ← piFin_const]
      exact (piFin_map (fun _ : Fin M ↦ bernDist n p) (fun _ v ↦ decide (goodSingle v))).symm
    have hprob_eq : ((iid (bernDist n p) M).toOuterMeasure {seed | survives y seed}).toReal =
        ((qy false).toReal) ^ M := by
      have h1 : ((iid (bernDist n p) M).toOuterMeasure {seed | survives y seed}).toReal =
          ((iid qy M) (fun _ ↦ false)).toReal := by
        congr 1
        rw [← PMF.toOuterMeasure_apply_singleton (iid qy M) (fun _ ↦ false), ← hmap,
          PMF.toOuterMeasure_map_apply]
        congr 1; ext seed
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, survives,
          goodSingle, funext_iff, decide_eq_false_iff_not]
      rw [h1, iid_apply, ENNReal.toReal_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hqfalse : (qy false).toReal ≤ 1 - 1 / (64 * (ℓ : ℝ)) := by
      have hsum := toReal_true_add_toReal_false qy
      have htrue :
          (qy true).toReal = ((bernDist n p).toOuterMeasure {v | goodSingle v}).toReal := by
        congr 1
        rw [← PMF.toOuterMeasure_apply_singleton qy true, PMF.toOuterMeasure_map_apply]
        congr 1; ext v; simp [goodSingle]
      have hge := hsingle_elim y hyI
      linarith
    have hqnn : 0 ≤ (qy false).toReal := ENNReal.toReal_nonneg
    rw [hprob_eq]
    calc ((qy false).toReal) ^ M
        ≤ (1 - 1 / (64 * (ℓ : ℝ))) ^ M := pow_le_pow_left₀ hqnn hqfalse M
      _ ≤ (Real.exp (-(1 / (64 * (ℓ : ℝ))))) ^ M :=
          pow_le_pow_left₀ (by
            have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ
            have : 1 / (64 * (ℓ : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
            linarith) (by linarith [Real.add_one_le_exp (-(1 / (64 * (ℓ : ℝ))))]) M
      _ = Real.exp (-(M : ℝ) / (64 * (ℓ : ℝ))) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  -- If no y ∈ univ \ I survives, then U = I and compAlg succeeds.
  let alg := compAlg n ℓ M
  have hpoint : ∀ seed : Fin M → Fin n → Bool,
      ¬ alg.succeeds ℓ I seed → ∃ y ∈ Finset.univ \ I, survives y seed := by
    intro seed hfail
    by_contra hnone
    push Not at hnone
    apply hfail
    rw [alg.succeeds_iff]
    let U := Finset.univ.filter fun x : Fin n ↦
      ∀ t : Fin M, x ∈ vecToSet (seed t) → alg.answerVector I seed t = true
    have hU_eq : U = I := by
      ext x
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        by_contra hxI
        have hnot := hnone x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxI⟩)
        dsimp only [survives] at hnot
        push Not at hnot
        obtain ⟨t, htx, hdisj⟩ := hnot
        have htrue := hx t ((mem_vecToSet (seed t) x).mpr htx)
        rw [alg.answerVector_apply, testResult_eq_true_iff_exists] at htrue
        obtain ⟨z, hzQ, hzI⟩ := htrue
        have hzt : seed t z = true := (mem_vecToSet (seed t) z).mp hzQ
        rw [hdisj z hzI] at hzt
        exact Bool.noConfusion hzt
      · intro hxI t hxt
        rw [alg.answerVector_apply, testResult_eq_true_iff_exists]
        exact ⟨x, hxt, hxI⟩
    have hout : alg.output seed (alg.answerVector I seed) = takeFinset ℓ I := by
      change takeFinset ℓ U = takeFinset ℓ I
      rw [hU_eq]
    rw [hout]
    exact ⟨card_takeFinset_of_le hI_lo, takeFinset_subset ℓ I⟩
  rw [alg.successProb_eq_toOuterMeasure]
  have hcompl := toOuterMeasure_toReal_add_compl alg.seedDist {seed | alg.succeeds ℓ I seed}
  have hfail_le :
      (alg.seedDist.toOuterMeasure {seed | alg.succeeds ℓ I seed}ᶜ).toReal ≤
        (n : ℝ) * Real.exp (-(M : ℝ) / (64 * (ℓ : ℝ))) := by
    have hunion :
        (alg.seedDist.toOuterMeasure {seed | alg.succeeds ℓ I seed}ᶜ).toReal ≤
          ∑ y ∈ Finset.univ \ I,
            ((iid (bernDist n p) M).toOuterMeasure {seed | survives y seed}).toReal := by
      change ((iid (bernDist n p) M).toOuterMeasure {seed | alg.succeeds ℓ I seed}ᶜ).toReal ≤ _
      simp_rw [toOuterMeasure_toReal_eq_sum_ite]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun seed _ ↦ ?_
      by_cases hsucc : alg.succeeds ℓ I seed
      · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, hsucc, not_true_eq_false, ite_false,
          mul_zero]
        exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
      · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, hsucc, not_false_eq_true, ite_true,
          mul_one]
        obtain ⟨y₀, hy₀, hsurv₀⟩ := hpoint seed hsucc
        have hle := Finset.single_le_sum (f := fun y ↦ (iid (bernDist n p) M seed).toReal *
            if seed ∈ {s | survives y s} then (1 : ℝ) else 0)
          (fun _ _ ↦ by split_ifs <;> positivity) hy₀
        simpa [hsurv₀] using hle
    calc (alg.seedDist.toOuterMeasure {seed | alg.succeeds ℓ I seed}ᶜ).toReal
        ≤ ∑ y ∈ Finset.univ \ I,
            ((iid (bernDist n p) M).toOuterMeasure {seed | survives y seed}).toReal := hunion
      _ ≤ ∑ _y ∈ Finset.univ \ I, Real.exp (-(M : ℝ) / (64 * (ℓ : ℝ))) :=
          Finset.sum_le_sum fun y hy ↦ hsurv_le y (Finset.mem_sdiff.mp hy).2
      _ = ((Finset.univ \ I).card : ℝ) * Real.exp (-(M : ℝ) / (64 * (ℓ : ℝ))) := by simp
      _ ≤ (n : ℝ) * Real.exp (-(M : ℝ) / (64 * (ℓ : ℝ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have hle : (Finset.univ \ I).card ≤ n := by
            simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ \ I)
          exact_mod_cast hle
  linarith

end Papers.arxiv_2608_11858
