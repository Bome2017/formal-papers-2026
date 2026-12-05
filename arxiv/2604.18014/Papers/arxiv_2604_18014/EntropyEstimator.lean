module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijun Feng, Yongzhen Xu, Lvzhou Li, Gongde
   Guo, Song Lin, "Exponential quantum space advantage for Shannon entropy estimation in data
   streams", arXiv:2604.18014, https://arxiv.org/abs/2604.18014. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Streaming.MisraGries
public import CslibFrontier.Computability.Streaming.MultiPass
public import Papers.arxiv_2604_18014.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Suffix-Count Estimator, Entropy Bounds, and Stage 1 Majority Detection (`arXiv:2604.18014`)

This module proves the combinatorial and analytic foundations of the quantum entropy estimator
(`main.tex:231-238`, `409-415`, `586-638`, `789-804`) and Stage 1 majority detection
(`main.tex:291-294`, `556-558`, `586-590`, `812`):

- **Telescoping identity** (`expect_suffixEstimator_eq_streamEntropy`, Eq. `equality:entropy`):
  $\mathbb{E}[X_q] = \frac{1}{m} \sum_{q=0}^{m-1} X_q = H(p)$.
- **Monotonicity and range bounds** (`suffixEstimator_strictAntiOn`, `suffixEstimator_mem_Icc`):
  $r \mapsto X(m, r)$ is strictly decreasing (hence injective) on $\{1, \dots, m\}$, with
  $-\log_2 e \le X(m, r) \le \log_2 m$.
- **Case 1 / Case 2 entropy bounds and decomposition** (`streamEntropy_ge_one_of_no_majority`,
  `nonMajorityExpect_eq_sum`, `nonMajorityExpect_ge_one`, `streamEntropy_eq_majority_decomp`,
  `majority_approx_transfer`).
- **Stage 1 two-pass majority detection** (`stage1MajorityAlg`), built directly on
  `Cslib.Streaming.misraGries 1` with exact 2-pass correctness and `O(log m + log n)` bit space.
-/

public section

namespace Papers.arxiv_2604_18014

open Finset

/-! ### Combinatorial properties of `suffixCount` and telescoping -/

/-- `suffixCount A q` is at least `1` because `A[q]` appears at the head of `A.drop q`. -/
theorem one_le_suffixCount {α : Type*} [DecidableEq α] (A : List α) (q : Fin A.length) :
    1 ≤ suffixCount A q := by
  rw [suffixCount_eq_drop_count, List.drop_eq_getElem_cons q.isLt, List.count_cons_self]
  omega

/-- `suffixCount A q` never exceeds the total frequency `A.count (A[q])`. -/
theorem suffixCount_le_count {α : Type*} [DecidableEq α] (A : List α) (q : Fin A.length) :
    suffixCount A q ≤ A.count (A[q.val]) := by
  rw [suffixCount_eq_drop_count]
  exact (List.drop_sublist q.val A).count_le _

/-- `suffixCount A q` is at most the stream length `A.length`. -/
theorem suffixCount_le_length {α : Type*} [DecidableEq α] (A : List α) (q : Fin A.length) :
    suffixCount A q ≤ A.length :=
  (suffixCount_le_count A q).trans List.count_le_length

/-- Strictly later occurrences of the same symbol have strictly smaller `suffixCount`. -/
theorem suffixCount_lt_of_lt {α : Type*} [DecidableEq α] (A : List α)
    {q₁ q₂ : Fin A.length} (hlt : q₁ < q₂) (heq : A[q₁.val] = A[q₂.val]) :
    suffixCount A q₂ < suffixCount A q₁ := by
  rw [suffixCount_eq_drop_count, suffixCount_eq_drop_count, ← heq]
  have h1 : A.drop q₁.val = A[q₁.val] :: A.drop (q₁.val + 1) := List.drop_eq_getElem_cons q₁.isLt
  have hsub : List.Sublist (A.drop q₂.val) (A.drop (q₁.val + 1)) := by
    have hle : q₁.val + 1 ≤ q₂.val := hlt
    have hsplit : A.drop (q₁.val + 1) =
        (A.drop (q₁.val + 1)).take (q₂.val - (q₁.val + 1)) ++
          (A.drop (q₁.val + 1)).drop (q₂.val - (q₁.val + 1)) :=
      (List.take_append_drop _ _).symm
    rw [List.drop_drop, Nat.add_sub_cancel' hle] at hsplit
    rw [hsplit]
    exact List.sublist_append_right _ _
  rw [h1, List.count_cons_self]
  have hle := hsub.count_le A[q₁.val]
  omega

/-- The number of positions `q : Fin A.length` with `A[q] = x` equals `A.count x`. -/
theorem card_filter_getElem_eq {α : Type*} [DecidableEq α] (A : List α) (x : α) :
    (Finset.univ.filter fun q : Fin A.length => A[q.val] = x).card = A.count x := by
  induction A with
  | nil => simp
  | cons a t ih =>
    rw [List.count_cons]
    have hcard :
        (Finset.univ.filter fun q : Fin (a :: t).length => (a :: t)[q.val] = x).card =
          (if a = x then 1 else 0) +
            (Finset.univ.filter fun q : Fin t.length => t[q.val] = x).card := by
      have hsplit :
          (Finset.univ.filter fun q : Fin (t.length + 1) => (a :: t)[q.val] = x) =
            (if a = x then {0} else ∅) ∪
              ((Finset.univ.filter fun q : Fin t.length => t[q.val] = x).map
                ⟨Fin.succ, Fin.succ_injective _⟩) := by
        ext q
        refine Fin.cases ?_ ?_ q
        · by_cases hax : a = x <;> simp [hax, Fin.succ_ne_zero]
        · intro i
          by_cases hax : a = x <;> simp [hax, Fin.succ_ne_zero]
      have hdisj :
          Disjoint (if a = x then ({0} : Finset (Fin (t.length + 1))) else ∅)
            ((Finset.univ.filter fun q : Fin t.length => t[q.val] = x).map
              ⟨Fin.succ, Fin.succ_injective _⟩) := by
        split_ifs <;> simp
      change (Finset.univ.filter fun q : Fin (t.length + 1) => (a :: t)[q.val] = x).card = _
      rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map]
      split_ifs <;> simp
    rw [hcard, ih]
    by_cases hax : a = x <;> simp [hax, beq_iff_eq, Nat.add_comm]

/-- For each symbol `x`, the suffix counts over positions with `A[q] = x` map bijectively onto
`Finset.Icc 1 (A.count x)`, so the estimator telescopes to `lambdaM A.length (A.count x)`. -/
theorem sum_suffixEstimator_filter_eq {α : Type*} [DecidableEq α] (A : List α) (x : α) :
    ∑ q ∈ Finset.univ.filter (fun q : Fin A.length => A[q.val] = x),
        streamSuffixEstimator A q =
      lambdaM A.length (A.count x) := by
  let P : Finset (Fin A.length) := Finset.univ.filter (fun q : Fin A.length => A[q.val] = x)
  have hinj : Set.InjOn (suffixCount A) (P : Set (Fin A.length)) := by
    intro q₁ hq₁ q₂ hq₂ hEq
    have hx₁ : A[q₁.val] = x := (Finset.mem_filter.mp hq₁).2
    have hx₂ : A[q₂.val] = x := (Finset.mem_filter.mp hq₂).2
    rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
    · exact absurd hEq (ne_of_gt (suffixCount_lt_of_lt A hlt (hx₁.trans hx₂.symm)))
    · rfl
    · exact absurd hEq (ne_of_lt (suffixCount_lt_of_lt A hgt (hx₂.trans hx₁.symm)))
  have hsub : P.image (suffixCount A) ⊆ Finset.Icc 1 (A.count x) := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨q, hq, rfl⟩
    have hqx : A[q.val] = x := (Finset.mem_filter.mp hq).2
    refine Finset.mem_Icc.mpr ⟨one_le_suffixCount A q, ?_⟩
    simpa [hqx] using suffixCount_le_count A q
  have hcard : (Finset.Icc 1 (A.count x)).card ≤ (P.image (suffixCount A)).card := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc, card_filter_getElem_eq]
    omega
  have himg : P.image (suffixCount A) = Finset.Icc 1 (A.count x) :=
    Finset.eq_of_subset_of_card_le hsub hcard
  have hreidx :
      ∑ q ∈ P, streamSuffixEstimator A q =
        ∑ r ∈ P.image (suffixCount A), suffixEstimator A.length r := by
    simp_rw [streamSuffixEstimator_eq]
    symm
    exact Finset.sum_image (f := fun r => suffixEstimator A.length r)
      fun q₁ hq₁ q₂ hq₂ hEq => hinj hq₁ hq₂ hEq
  rw [hreidx, himg]
  suffices htel : ∀ k : ℕ,
      ∑ r ∈ Finset.Icc 1 k, suffixEstimator A.length r = lambdaM A.length k from
    htel (A.count x)
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnotmem, ih, suffixEstimator_eq_sub, Nat.add_sub_cancel]
    ring

/-- **Telescoping identity (Eq. `equality:entropy`, `main.tex:236-238, 409-415`)**:
the average of `X_q` over all positions `q` equals the empirical Shannon entropy `H(p)`. -/
theorem expect_suffixEstimator_eq_streamEntropy {α : Type*} [Fintype α] [DecidableEq α]
    {A : List α} (hA : A ≠ []) :
    (1 / (A.length : ℝ)) * ∑ q : Fin A.length, streamSuffixEstimator A q =
      streamEntropy A := by
  rw [streamEntropy_eq_div_sum hA]
  congr 1
  have hfiber :
      ∑ q : Fin A.length, streamSuffixEstimator A q =
        ∑ x : α, ∑ q ∈ Finset.univ.filter (fun q : Fin A.length => A[q.val] = x),
          streamSuffixEstimator A q := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun q : Fin A.length => A[q.val])
      (fun _ _ => Finset.mem_univ _)]
  rw [hfiber]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_suffixEstimator_filter_eq]
  by_cases hx : A.count x = 0
  · simp [hx]
  · rw [lambdaM_of_pos (Nat.pos_of_ne_zero hx)]

/-! ### Monotonicity and range bounds for `suffixEstimator` (`main.tex:606, 633`) -/

/-- At `r = 1`, `X(m, 1) = log₂ m`. -/
@[simp] theorem suffixEstimator_one (m : ℕ) :
    suffixEstimator m 1 = Real.logb 2 m := by
  rw [suffixEstimator_eq_sub, Nat.sub_self, lambdaM_zero, sub_zero, lambdaM_of_pos Nat.zero_lt_one]
  simp

/-- For `r ≥ 1`, `X(m, r + 1) < X(m, r)` whenever `m > 0`. -/
theorem suffixEstimator_succ_lt {m r : ℕ} (hm : 0 < m) (hr : 1 ≤ r) :
    suffixEstimator m (r + 1) < suffixEstimator m r := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrew : ∀ k : ℕ, 1 ≤ k →
      lambdaM m k = (k : ℝ) * Real.logb 2 m + Real.negMulLog (k : ℝ) / Real.log 2 := by
    intro k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
    rw [lambdaM_of_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hk), Real.logb_div hm_pos.ne' hk_pos.ne',
      Real.negMulLog, Real.logb, Real.logb]
    ring
  rcases eq_or_lt_of_le hr with rfl | hr2
  · rw [suffixEstimator_eq_sub, suffixEstimator_one, Nat.add_sub_cancel,
      hrew 2 (by omega), hrew 1 le_rfl]
    simp only [Nat.cast_ofNat, Nat.cast_one, Real.negMulLog, Real.log_one, mul_zero,
      zero_div, add_zero, one_mul]
    have hdiv2 : (-2 : ℝ) * Real.log 2 / Real.log 2 = -2 := by field_simp [hlog2.ne']
    linarith
  · have hr1_le : 1 ≤ r - 1 := by omega
    have hr_real : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    have hconv := Real.strictConcaveOn_negMulLog.2
      (show (r - 1 : ℝ) ∈ Set.Ici (0 : ℝ) by simp only [Set.mem_Ici]; linarith)
      (show (r + 1 : ℝ) ∈ Set.Ici (0 : ℝ) by simp only [Set.mem_Ici]; linarith)
      (by linarith : (r - 1 : ℝ) ≠ (r + 1 : ℝ))
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hmid : (1 / 2 : ℝ) • (r - 1 : ℝ) + (1 / 2 : ℝ) • (r + 1 : ℝ) = (r : ℝ) := by
      simp only [smul_eq_mul]
      ring
    rw [hmid] at hconv
    simp only [smul_eq_mul] at hconv
    have hcast_sub : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by simpa using Nat.cast_sub hr
    have hcast_add : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; rfl
    rw [suffixEstimator_eq_sub, suffixEstimator_eq_sub, Nat.add_sub_cancel,
      hrew (r + 1) (by omega), hrew r hr, hrew (r - 1) hr1_le, hcast_sub, hcast_add]
    have hdiv :
        (Real.negMulLog ((r : ℝ) - 1) + Real.negMulLog ((r : ℝ) + 1)) / Real.log 2 <
          2 * Real.negMulLog (r : ℝ) / Real.log 2 :=
      div_lt_div_of_pos_right (by linarith) hlog2
    rw [add_div, mul_div_assoc] at hdiv
    linarith

/-- `r ↦ suffixEstimator m r` is strictly antitone on `{r | 1 ≤ r}` whenever `m > 0`. -/
theorem suffixEstimator_strictAntiOn {m : ℕ} (hm : 0 < m) :
    StrictAntiOn (suffixEstimator m) (Set.Ici 1) := by
  intro a ha b hb hab
  have hstep : ∀ d : ℕ, suffixEstimator m (a + d + 1) < suffixEstimator m a := by
    intro d
    induction d with
    | zero => simpa using suffixEstimator_succ_lt hm ha
    | succ d ih => exact (suffixEstimator_succ_lt hm (by omega)).trans ih
  have hEq : a + (b - a - 1) + 1 = b := by omega
  rw [← hEq]
  exact hstep (b - a - 1)

/-- `r ↦ suffixEstimator m r` is injective on `{r | 1 ≤ r}` for `m > 0`. -/
theorem suffixEstimator_injOn {m : ℕ} (hm : 0 < m) :
    Set.InjOn (suffixEstimator m) (Set.Ici 1) :=
  (suffixEstimator_strictAntiOn hm).injOn

/-- **Range bounds on `X(m, r)` (`main.tex:606, 633`)**: for every `1 ≤ r ≤ m`,
`-log₂ e ≤ X(m, r) ≤ log₂ m`. -/
theorem suffixEstimator_mem_Icc {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    -Real.logb 2 (Real.exp 1) ≤ suffixEstimator m r ∧ suffixEstimator m r ≤ Real.logb 2 m := by
  have hm : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (hr1.trans hrm)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hupper : suffixEstimator m r ≤ Real.logb 2 m := by
    rcases eq_or_lt_of_le hr1 with rfl | hgt
    · simp
    · exact ((suffixEstimator_strictAntiOn hm)
        (show (1 : ℕ) ∈ Set.Ici 1 by simp) hr1 hgt).le.trans_eq (suffixEstimator_one m)
  refine ⟨?_, hupper⟩
  rcases eq_or_lt_of_le hr1 with rfl | hr2
  · rw [suffixEstimator_one]
    have h1 : 0 ≤ Real.logb 2 m :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hm)
    have h2 : 0 ≤ Real.logb 2 (Real.exp 1) :=
      Real.logb_nonneg (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
    linarith
  · have hrm1_pos : (0 : ℝ) < (r - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by simpa using Nat.cast_sub hr1
    rw [suffixEstimator_eq_sub, lambdaM_of_pos (by omega), lambdaM_of_pos (by omega)]
    have hsplit :
        (r : ℝ) * Real.logb 2 ((m : ℝ) / r) -
          ((r - 1 : ℕ) : ℝ) * Real.logb 2 ((m : ℝ) / ((r - 1 : ℕ) : ℝ)) =
        Real.logb 2 ((m : ℝ) / r) -
          ((r - 1 : ℕ) : ℝ) * Real.logb 2 ((r : ℝ) / ((r - 1 : ℕ) : ℝ)) := by
      rw [Real.logb_div hm_pos.ne' hr_pos.ne', Real.logb_div hm_pos.ne' hrm1_pos.ne',
        Real.logb_div hr_pos.ne' hrm1_pos.ne', hcast]
      ring
    rw [hsplit]
    have hmr_nonneg : 0 ≤ Real.logb 2 ((m : ℝ) / r) := by
      apply Real.logb_nonneg (by norm_num)
      rw [one_le_div hr_pos]
      exact_mod_cast hrm
    have hlog_le : Real.log ((r : ℝ) / ((r - 1 : ℕ) : ℝ)) ≤ 1 / ((r - 1 : ℕ) : ℝ) := by
      have hsub := Real.log_le_sub_one_of_pos (div_pos hr_pos hrm1_pos)
      have hdiff : (r : ℝ) / ((r - 1 : ℕ) : ℝ) - 1 = 1 / ((r - 1 : ℕ) : ℝ) := by
        rw [hcast]
        field_simp [show (r : ℝ) - 1 ≠ 0 by linarith]
        ring
      linarith
    have hmul_le :
        ((r - 1 : ℕ) : ℝ) * Real.logb 2 ((r : ℝ) / ((r - 1 : ℕ) : ℝ)) ≤
          Real.logb 2 (Real.exp 1) := by
      rw [Real.logb, Real.logb, Real.log_exp]
      have h1 : ((r - 1 : ℕ) : ℝ) * Real.log ((r : ℝ) / ((r - 1 : ℕ) : ℝ)) ≤ 1 := by
        calc ((r - 1 : ℕ) : ℝ) * Real.log ((r : ℝ) / ((r - 1 : ℕ) : ℝ))
            ≤ ((r - 1 : ℕ) : ℝ) * (1 / ((r - 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_le hrm1_pos.le
          _ = 1 := mul_one_div_cancel hrm1_pos.ne'
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right h1 hlog2.le
    linarith

/-- Range bounds specialized to `streamSuffixEstimator A q`. -/
theorem streamSuffixEstimator_mem_Icc {α : Type*} [DecidableEq α]
    (A : List α) (q : Fin A.length) :
    -Real.logb 2 (Real.exp 1) ≤ streamSuffixEstimator A q ∧
      streamSuffixEstimator A q ≤ Real.logb 2 A.length := by
  rw [streamSuffixEstimator_eq]
  exact suffixEstimator_mem_Icc (one_le_suffixCount A q) (suffixCount_le_length A q)

/-! ### Case 1 and Case 2 entropy lower bounds and decomposition (`main.tex:596-638, 789-804`) -/

/-- **Case 1 lower bound (Eq. `lowerbound_1`, `main.tex:598-605`)**: if a nonempty stream `A` has no
strict majority element (`∀ i, 2 * A.count i ≤ A.length`), then `H(p) ≥ 1`. -/
theorem streamEntropy_ge_one_of_no_majority {α : Type*} [Fintype α] [DecidableEq α]
    {A : List α} (hA : A ≠ []) (hno : ∀ i : α, 2 * A.count i ≤ A.length) :
    1 ≤ streamEntropy A := by
  have hm_pos : (0 : ℝ) < A.length := Nat.cast_pos.mpr (List.length_pos_of_ne_nil hA)
  rw [streamEntropy_eq_div_sum hA]
  have hterm : ∀ i : α,
      (A.count i : ℝ) ≤ (A.count i : ℝ) * Real.logb 2 ((A.length : ℝ) / (A.count i : ℝ)) := by
    intro i
    by_cases hc : A.count i = 0
    · simp [hc]
    · have hci_pos : (0 : ℝ) < A.count i := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
      have hge2 : (2 : ℝ) ≤ (A.length : ℝ) / (A.count i : ℝ) := by
        rw [le_div_iff₀ hci_pos]
        exact_mod_cast hno i
      have hlog : (1 : ℝ) ≤ Real.logb 2 ((A.length : ℝ) / (A.count i : ℝ)) := by
        calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
          _ ≤ Real.logb 2 ((A.length : ℝ) / (A.count i : ℝ)) :=
              Real.logb_le_logb_of_le (by norm_num) (by norm_num) hge2
      nlinarith
  have hsum_count : ∑ i : α, (A.count i : ℝ) = (A.length : ℝ) := by
    have h1 : ∑ i : α, A.count i = A.length := by
      have h2 : ∑ i ∈ A.toFinset, A.count i = A.length := by simp
      rw [← h2]
      symm
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
        List.count_eq_zero.mpr (mt List.mem_toFinset.mpr hi)
    exact_mod_cast h1
  calc (1 : ℝ) = (1 / (A.length : ℝ)) * (A.length : ℝ) := (one_div_mul_cancel hm_pos.ne').symm
    _ = (1 / (A.length : ℝ)) * ∑ i : α, (A.count i : ℝ) := by rw [hsum_count]
    _ ≤ (1 / (A.length : ℝ)) *
          ∑ i : α, (A.count i : ℝ) * Real.logb 2 ((A.length : ℝ) / (A.count i : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i) (by positivity)

/-- The conditional expectation `μ' = (1 / (m - m_x)) * ∑_{q : A[q] ≠ x} X_q` over non-majority
positions in Case 2 (`main.tex:621-628`). -/
noncomputable def nonMajorityExpect {α : Type*} [DecidableEq α] (A : List α) (x : α) :
    ℝ :=
  (1 / ((A.length - A.count x : ℕ) : ℝ)) *
    ∑ q ∈ Finset.univ.filter (fun q : Fin A.length => A[q.val] ≠ x),
      streamSuffixEstimator A q

/-- Evaluating `nonMajorityExpect` on `List.ofFn A` as a weighted sum over `Fin m`. -/
theorem nonMajorityExpect_ofFn {m : ℕ} {α : Type*} [DecidableEq α]
    (A : Fin m → α) (x : α) :
    ∑ q : Fin m, (if A q ≠ x then 1 / ((m - (List.ofFn A).count x : ℕ) : ℝ) else 0) *
        streamSuffixEstimator (List.ofFn A) ⟨q.val, by simp⟩ =
      nonMajorityExpect (List.ofFn A) x := by
  unfold nonMajorityExpect
  simp only [List.length_ofFn]
  rw [Finset.mul_sum]
  have h1 :
      ∑ q : Fin m, (if A q ≠ x then 1 / ((m - (List.ofFn A).count x : ℕ) : ℝ) else 0) *
          streamSuffixEstimator (List.ofFn A) ⟨q.val, by simp⟩ =
        ∑ q ∈ Finset.univ.filter (fun q : Fin m => A q ≠ x),
          (1 / ((m - (List.ofFn A).count x : ℕ) : ℝ)) *
            streamSuffixEstimator (List.ofFn A) ⟨q.val, by simp⟩ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> simp
  rw [h1]
  refine Finset.sum_bij (fun q _ => ⟨q.val, by simp⟩) ?_
    (fun a _ b _ h => Fin.ext (congrArg (Fin.val (n := (List.ofFn A).length)) h)) ?_
    (fun _ _ => rfl)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_ofFn] at hq ⊢
    exact hq
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨⟨i.val, by simpa using i.isLt⟩, ?_, by ext; rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [List.getElem_ofFn] using hi

/-- Telescoping formula for `μ'` in Case 2 (Eq. `lowerbound_2`, `main.tex:623-625`):
`μ' = (1 / (m - m_x)) * ∑_{i ≠ x} m_i * log₂ (m / m_i)`. -/
theorem nonMajorityExpect_eq_sum {α : Type*} [Fintype α] [DecidableEq α]
    (A : List α) (x : α) :
    nonMajorityExpect A x =
      (1 / ((A.length - A.count x : ℕ) : ℝ)) *
        ∑ i ∈ Finset.univ.erase x,
          (A.count i : ℝ) * Real.logb 2 ((A.length : ℝ) / (A.count i : ℝ)) := by
  rw [nonMajorityExpect]
  congr 1
  have hpart :
      ∑ q ∈ Finset.univ.filter (fun q : Fin A.length => A[q.val] ≠ x),
          streamSuffixEstimator A q =
        ∑ i ∈ Finset.univ.erase x,
          ∑ q ∈ Finset.univ.filter (fun q : Fin A.length => A[q.val] = i),
            streamSuffixEstimator A q := by
    have hmap : ∀ q ∈ Finset.univ.filter (fun q : Fin A.length => A[q.val] ≠ x),
        A[q.val] ∈ Finset.univ.erase x := fun q hq =>
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hq).2, Finset.mem_univ _⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun q : Fin A.length => A[q.val]) hmap]
    refine Finset.sum_congr rfl fun i hi => ?_
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hix : i ≠ x := (Finset.mem_erase.mp hi).1
    constructor
    · rintro ⟨_, rfl⟩; rfl
    · intro hqi; exact ⟨hqi ▸ hix, hqi⟩
  rw [hpart]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_suffixEstimator_filter_eq]
  by_cases hi : A.count i = 0
  · simp [hi]
  · rw [lambdaM_of_pos (Nat.pos_of_ne_zero hi)]

/-- **Case 2 lower bound (Eq. `lowerbound_2`, `main.tex:621-628`)**: if `x` is a non-trivial
majority element (`m < 2 * m_x` and `m_x < m`), then `μ' ≥ 1`. -/
theorem nonMajorityExpect_ge_one {α : Type*} [Finite α] [DecidableEq α]
    {A : List α} {x : α} (hmaj : A.length < 2 * A.count x) (hlt : A.count x < A.length) :
    1 ≤ nonMajorityExpect A x := by
  let := Fintype.ofFinite α
  rw [nonMajorityExpect_eq_sum]
  have hrem_pos : (0 : ℝ) < ((A.length - A.count x : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
  have hsum_all : ∑ i : α, A.count i = A.length := by
    have h2 : ∑ i ∈ A.toFinset, A.count i = A.length := by simp
    rw [← h2]
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
      List.count_eq_zero.mpr (mt List.mem_toFinset.mpr hi)
  have hsum_rem : ∑ i ∈ Finset.univ.erase x, A.count i = A.length - A.count x := by
    have hadd := Finset.add_sum_erase Finset.univ (fun i : α => A.count i) (Finset.mem_univ x)
    omega
  have hterm : ∀ i ∈ Finset.univ.erase x,
      (A.count i : ℝ) ≤ (A.count i : ℝ) * Real.logb 2 ((A.length : ℝ) / (A.count i : ℝ)) := by
    intro i hi
    by_cases hc : A.count i = 0
    · simp [hc]
    · have hci_pos : (0 : ℝ) < A.count i := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
      have hle_rem : A.count i ≤ A.length - A.count x := by
        rw [← hsum_rem]
        exact Finset.single_le_sum (f := fun j => A.count j) (fun _ _ => Nat.zero_le _) hi
      have h2le : 2 * A.count i ≤ A.length := by omega
      have hge2 : (2 : ℝ) ≤ (A.length : ℝ) / (A.count i : ℝ) := by
        rw [le_div_iff₀ hci_pos]
        exact_mod_cast h2le
      have hlog : (1 : ℝ) ≤ Real.logb 2 ((A.length : ℝ) / (A.count i : ℝ)) := by
        calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
          _ ≤ Real.logb 2 ((A.length : ℝ) / (A.count i : ℝ)) :=
              Real.logb_le_logb_of_le (by norm_num) (by norm_num) hge2
      nlinarith
  calc (1 : ℝ) = (1 / ((A.length - A.count x : ℕ) : ℝ)) * ((A.length - A.count x : ℕ) : ℝ) :=
        (one_div_mul_cancel hrem_pos.ne').symm
    _ = (1 / ((A.length - A.count x : ℕ) : ℝ)) *
          ∑ i ∈ Finset.univ.erase x, (A.count i : ℝ) := by
        rw [← Nat.cast_sum, hsum_rem]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)

/-- **Entropy decomposition with a majority element (`main.tex:637`)**:
when `m_x < m`, `H(p) = ((m - m_x) / m) * μ' + (m_x / m) * log₂ (m / m_x)`. -/
theorem streamEntropy_eq_majority_decomp {α : Type*} [Fintype α] [DecidableEq α]
    {A : List α} {x : α} (hlt : A.count x < A.length) :
    streamEntropy A =
      (((A.length - A.count x : ℕ) : ℝ) / (A.length : ℝ)) * nonMajorityExpect A x +
        ((A.count x : ℝ) / (A.length : ℝ)) * Real.logb 2 ((A.length : ℝ) / (A.count x : ℝ)) := by
  have hA : A ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)
  have hrem_pos : (0 : ℝ) < ((A.length - A.count x : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
  rw [streamEntropy_eq_div_sum hA, nonMajorityExpect_eq_sum,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
  field_simp [hrem_pos.ne']
  ring

/-- When all elements of a nonempty stream equal `x` (`m_x = m`), the entropy is `0`. -/
theorem streamEntropy_eq_zero_of_all_eq {α : Type*} [Fintype α] [DecidableEq α]
    {A : List α} {x : α} (hA : A ≠ []) (hall : A.count x = A.length) :
    streamEntropy A = 0 := by
  rw [streamEntropy_eq_div_sum hA]
  have hsum_all : ∑ i : α, A.count i = A.length := by
    have h2 : ∑ i ∈ A.toFinset, A.count i = A.length := by simp
    rw [← h2]
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
      List.count_eq_zero.mpr (mt List.mem_toFinset.mpr hi)
  have hzero : ∀ i : α, i ≠ x → A.count i = 0 := by
    intro i hix
    have hadd := Finset.add_sum_erase Finset.univ (fun j : α => A.count j) (Finset.mem_univ x)
    have hle : A.count i ≤ ∑ j ∈ Finset.univ.erase x, A.count j :=
      Finset.single_le_sum (f := fun j => A.count j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hix, Finset.mem_univ _⟩)
    omega
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
  have hrest :
      ∑ i ∈ Finset.univ.erase x,
          (A.count i : ℝ) * Real.logb 2 ((A.length : ℝ) / (A.count i : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    simp [hzero i (Finset.mem_erase.mp hi).1]
  have hm_ne : (A.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil hA).ne'
  rw [hrest, add_zero, hall, div_self hm_ne, Real.logb_one, mul_zero, mul_zero]

/-- **Case 2 error transfer (Lemma S1, `main.tex:793-802`)**: if `μHat'` is an `ε`-multiplicative
approximation of `μ'`, then `((m - m_x) / m) * μHat' + (m_x / m) * log₂ (m / m_x)` is an
`ε`-multiplicative approximation of `H(p)`. -/
theorem majority_approx_transfer {α : Type*} [Fintype α] [DecidableEq α]
    {A : List α} {x : α} {ε μHat' : ℝ} (hε : 0 ≤ ε)
    (hlt : A.count x < A.length)
    (happrox : IsApproxValue ε (nonMajorityExpect A x) μHat') :
    IsApproxValue ε (streamEntropy A)
      ((((A.length - A.count x : ℕ) : ℝ) / (A.length : ℝ)) * μHat' +
        ((A.count x : ℝ) / (A.length : ℝ)) * Real.logb 2 ((A.length : ℝ) / (A.count x : ℝ))) := by
  rw [isApproxValue_iff_abs_le] at happrox ⊢
  rw [streamEntropy_eq_majority_decomp hlt]
  have hfac_nonneg : 0 ≤ ((A.length - A.count x : ℕ) : ℝ) / (A.length : ℝ) := by positivity
  have hlog_nonneg :
      0 ≤ ((A.count x : ℝ) / (A.length : ℝ)) *
        Real.logb 2 ((A.length : ℝ) / (A.count x : ℝ)) := by
    by_cases hcx : A.count x = 0
    · simp [hcx]
    · have hcx_pos : (0 : ℝ) < A.count x := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcx)
      refine mul_nonneg (by positivity) (Real.logb_nonneg (by norm_num) ?_)
      rw [one_le_div hcx_pos]
      exact_mod_cast hlt.le
  calc |(((A.length - A.count x : ℕ) : ℝ) / (A.length : ℝ)) * μHat' +
          ((A.count x : ℝ) / (A.length : ℝ)) * Real.logb 2 ((A.length : ℝ) / (A.count x : ℝ)) -
          ((((A.length - A.count x : ℕ) : ℝ) / (A.length : ℝ)) * nonMajorityExpect A x +
          ((A.count x : ℝ) / (A.length : ℝ)) * Real.logb 2 ((A.length : ℝ) / (A.count x : ℝ)))|
      = |(((A.length - A.count x : ℕ) : ℝ) / (A.length : ℝ)) *
          (μHat' - nonMajorityExpect A x)| := by congr 1; ring
    _ = (((A.length - A.count x : ℕ) : ℝ) / (A.length : ℝ)) *
          |μHat' - nonMajorityExpect A x| := by
        rw [abs_mul, abs_of_nonneg hfac_nonneg]
    _ ≤ (((A.length - A.count x : ℕ) : ℝ) / (A.length : ℝ)) *
          (ε * nonMajorityExpect A x) :=
        mul_le_mul_of_nonneg_left happrox hfac_nonneg
    _ ≤ ε * ((((A.length - A.count x : ℕ) : ℝ) / (A.length : ℝ)) * nonMajorityExpect A x +
          ((A.count x : ℝ) / (A.length : ℝ)) * Real.logb 2 ((A.length : ℝ) / (A.count x : ℝ))) := by
        have := mul_nonneg hε hlog_nonneg
        linarith

/-! ### Stage 1: Two-pass classical majority detection (`main.tex:291-294, 556-558, 586-590`) -/

/-- State space of Stage 1 two-pass majority detection:
`Sum.inl c` during pass 1 (a single-counter Misra–Gries / Boyer–Moore summary `c : Multiset α`)
and `Sum.inr (cand, cnt)` during pass 2 (the candidate item and its exact frequency counter). -/
abbrev Stage1State (α : Type*) := Sum (Multiset α) (Option α × ℕ)

/-- Extract an element from a 1-counter Misra–Gries multiset (returning `none` if empty). -/
noncomputable def pickCandidate {α : Type*} [DecidableEq α] (c : Multiset α) : Option α :=
  if h : c.toFinset.Nonempty then some h.choose else none

/-- **Stage 1 two-pass majority detection algorithm** (`main.tex:291-294, 557-558`), formalized
as a `Cslib.Streaming.MultiPass` algorithm reusing `Cslib.Streaming.MisraGries.step 1` in pass 1
and counting the candidate's exact frequency in pass 2. -/
noncomputable def stage1MajorityAlg (α : Type*) [DecidableEq α] :
    Cslib.Streaming.MultiPass (Stage1State α) α (Option α × ℕ) where
  init := Sum.inl 0
  update
    | Sum.inl c, a => Sum.inl (Cslib.Streaming.MisraGries.step 1 c a)
    | Sum.inr (cand, cnt), a => Sum.inr (cand, if cand = some a then cnt + 1 else cnt)
  endPass
    | Sum.inl c => Sum.inr (pickCandidate c, 0)
    | Sum.inr p => Sum.inr p
  output
    | Sum.inl _ => (none, 0)
    | Sum.inr p => p

private theorem stage1_stateFrom_inl {α : Type*} [DecidableEq α]
    (c : Multiset α) (A : List α) :
    (stage1MajorityAlg α).stateFrom (Sum.inl c) A =
      Sum.inl ((Cslib.Streaming.misraGries 1).stateFrom c A) := by
  induction A generalizing c with
  | nil => rfl
  | cons a t ih =>
    simp only [Cslib.Streaming.Algorithm.stateFrom_cons, stage1MajorityAlg,
      Cslib.Streaming.misraGries]
    exact ih _

private theorem stage1_stateFrom_inr {α : Type*} [DecidableEq α]
    (cand : Option α) (cnt : ℕ) (A : List α) :
    (stage1MajorityAlg α).stateFrom (Sum.inr (cand, cnt)) A =
      Sum.inr (cand, cnt + match cand with | none => 0 | some x => A.count x) := by
  induction A generalizing cnt with
  | nil =>
    cases cand <;> simp [Cslib.Streaming.Algorithm.stateFrom_nil]
  | cons a t ih =>
    rw [Cslib.Streaming.Algorithm.stateFrom_cons]
    change (stage1MajorityAlg α).stateFrom
      (Sum.inr (cand, if cand = some a then cnt + 1 else cnt)) t = _
    rw [ih]
    cases cand with
    | none => simp
    | some x =>
      simp only [Option.some.injEq, List.count_cons, beq_iff_eq]
      by_cases hxa : x = a
      · subst hxa; simp; omega
      · have hne : a ≠ x := Ne.symm hxa
        simp [hxa, hne]

/-- After 2 passes of `stage1MajorityAlg` on `A`, the output `(cand, cnt)` accurately reports the
exact count of `cand` (when `some x`), and satisfies `A.length < 2 * cnt` iff `A` has a strict
majority element (in which case `cand = some x` is that unique majority element). -/
theorem stage1MajorityAlg_correct {α : Type*} [DecidableEq α] (A : List α) :
    let res := (stage1MajorityAlg α).run 2 A
    (∀ x, res.1 = some x → res.2 = A.count x) ∧
    (res.1 = none → res.2 = 0) ∧
    (∀ x, A.length < 2 * A.count x → res = (some x, A.count x)) ∧
    (2 * res.2 ≤ A.length → ∀ y, 2 * A.count y ≤ A.length) := by
  have hp1 : (stage1MajorityAlg α).passes A 1 =
      Sum.inr (pickCandidate ((Cslib.Streaming.misraGries 1).state A), 0) := by
    rw [Cslib.Streaming.MultiPass.passes_succ, Cslib.Streaming.MultiPass.passes_zero,
      Cslib.Streaming.MultiPass.pass]
    change (stage1MajorityAlg α).endPass ((stage1MajorityAlg α).stateFrom (Sum.inl 0) A) = _
    rw [stage1_stateFrom_inl]
    rfl
  have hp2 : (stage1MajorityAlg α).run 2 A =
      (pickCandidate ((Cslib.Streaming.misraGries 1).state A),
        match pickCandidate ((Cslib.Streaming.misraGries 1).state A) with
        | none => 0
        | some x => A.count x) := by
    rw [Cslib.Streaming.MultiPass.run, Cslib.Streaming.MultiPass.passes_succ,
      Cslib.Streaming.MultiPass.pass, hp1, stage1_stateFrom_inr]
    simp [stage1MajorityAlg]
  have hmaj_spec : ∀ x, A.length < 2 * A.count x →
      (stage1MajorityAlg α).run 2 A = (some x, A.count x) := by
    intro x hx
    have hsing := Cslib.Streaming.MisraGries.toFinset_state_one_eq hx
    have hpick : pickCandidate ((Cslib.Streaming.misraGries 1).state A) = some x := by
      unfold pickCandidate
      have hne : (((Cslib.Streaming.misraGries 1).state A).toFinset).Nonempty := by
        rw [hsing]; exact Finset.singleton_nonempty x
      rw [dite_eq_left hne]
      congr 1
      have huniq := (Finset.eq_singleton_iff_unique_mem.mp hsing).2
      exact huniq _ hne.choose_spec
    rw [hp2, hpick]
  refine ⟨?_, ?_, hmaj_spec, ?_⟩
  · intro x hx
    rw [hp2] at hx ⊢
    dsimp only at hx ⊢
    rw [hx]
  · intro hnone
    rw [hp2] at hnone ⊢
    dsimp only at hnone ⊢
    rw [hnone]
  · intro hle y
    by_contra hlt
    push Not at hlt
    have hEq := hmaj_spec y hlt
    rw [hEq] at hle
    dsimp only at hle
    omega

/-- **Stage 1 space complexity (`main.tex:812`)**: over a finite alphabet of size `n` and streams
of length at most `m`, `stage1MajorityAlg` uses at most `b` bits of classical memory whenever
`(n * (m + 1) + 1) + (n + 1) * (m + 1) ≤ 2 ^ b` (i.e., `O(log m + log n)` bits). -/
theorem stage1MajorityAlg_spaceLE {α : Type*} [Fintype α] [DecidableEq α] {m b : ℕ}
    (hb : (Fintype.card α * (m + 1) + 1) + (Fintype.card α + 1) * (m + 1) ≤ 2 ^ b) :
    (stage1MajorityAlg α).SpaceLE 2 m b := by
  classical
  let f1 : Option (α × Fin (m + 1)) → Stage1State α := fun o =>
    Sum.inl (o.elim 0 fun p => Multiset.replicate p.2 p.1)
  let f2 : Option α × Fin (m + 1) → Stage1State α := fun p =>
    Sum.inr (p.1, p.2.val)
  let T : Finset (Stage1State α) :=
    (Finset.univ.image f1) ∪ (Finset.univ.image f2)
  have hreach : (stage1MajorityAlg α).reachable 2 m ⊆ (T : Set (Stage1State α)) := by
    rintro q ⟨s, hs, k, hk, t, ht, rfl⟩
    have htl : t.length ≤ m := ht.length_le.trans hs
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · rw [Cslib.Streaming.MultiPass.passes_zero]
      change (stage1MajorityAlg α).stateFrom (Sum.inl 0) t ∈ (T : Set _)
      rw [stage1_stateFrom_inl]
      set c := (Cslib.Streaming.misraGries 1).state t with hc_def
      have hc_eq : (Cslib.Streaming.misraGries 1).stateFrom 0 t = c := rfl
      rw [hc_eq]
      have hcard : c.toFinset.card ≤ 1 := Cslib.Streaming.MisraGries.card_toFinset_state_le t
      have hle : c ≤ (t : Multiset α) := Cslib.Streaming.MisraGries.state_le t
      refine Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image.mpr ?_))
      rcases Multiset.empty_or_exists_mem c with hc0 | ⟨a, ha⟩
      · exact ⟨none, Finset.mem_univ _, by simp [f1, hc0]⟩
      · have hcnt_le : c.count a ≤ m := by
          have h1 := Multiset.count_le_card a c
          have h2 := Multiset.card_le_card hle
          rw [Multiset.coe_card] at h2
          omega
        refine ⟨some (a, ⟨c.count a, Nat.lt_succ_of_le hcnt_le⟩), Finset.mem_univ _, ?_⟩
        simp only [f1, Option.elim_some]
        congr 1
        ext x
        rw [Multiset.count_replicate]
        by_cases hax : a = x
        · subst hax; simp
        · simp only [hax, ↓reduceIte]
          symm
          apply Multiset.count_eq_zero.mpr
          intro hxc
          have h1 : a ∈ c.toFinset := Multiset.mem_toFinset.mpr ha
          have h2 : x ∈ c.toFinset := Multiset.mem_toFinset.mpr hxc
          exact hax (Finset.card_le_one.mp hcard a h1 x h2)
    · have hp1 : (stage1MajorityAlg α).passes s 1 =
          Sum.inr (pickCandidate ((Cslib.Streaming.misraGries 1).state s), 0) := by
        rw [Cslib.Streaming.MultiPass.passes_succ, Cslib.Streaming.MultiPass.passes_zero,
          Cslib.Streaming.MultiPass.pass]
        change (stage1MajorityAlg α).endPass ((stage1MajorityAlg α).stateFrom (Sum.inl 0) s) = _
        rw [stage1_stateFrom_inl]
        rfl
      rw [hp1, stage1_stateFrom_inr]
      set cand := pickCandidate ((Cslib.Streaming.misraGries 1).state s)
      set cnt := 0 + match cand with | none => 0 | some x => t.count x
      have hcnt_le : cnt ≤ m := by
        dsimp only [cnt]
        cases hcand : cand with
        | none => simp
        | some x =>
          have h1 : t.count x ≤ t.length := List.count_le_length
          simpa using h1.trans htl
      refine Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ?_))
      exact ⟨(cand, ⟨cnt, Nat.lt_succ_of_le hcnt_le⟩), Finset.mem_univ _, rfl⟩
  have hTcard : T.card ≤ 2 ^ b := by
    calc T.card ≤ (Finset.univ.image f1).card + (Finset.univ.image f2).card :=
          Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Option (α × Fin (m + 1)))).card +
            (Finset.univ : Finset (Option α × Fin (m + 1))).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = (Fintype.card α * (m + 1) + 1) + (Fintype.card α + 1) * (m + 1) := by
          simp only [Finset.card_univ, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
      _ ≤ 2 ^ b := hb
  exact Cslib.Streaming.Algorithm.exists_injOn_of_subset_finset hreach hTcard

/-! ### Shared estimator range parameters `a = log₂ e`, `b = log₂ m` -/

/-- Lower shift parameter `a = log₂ e` (`main.tex:606, 633`). -/
@[expose] noncomputable def entShiftA : ℝ :=
  Real.logb 2 (Real.exp 1)

/-- Upper bound parameter `b(m) = log₂ m` (`main.tex:606, 633`). -/
@[expose] noncomputable def entBoundB (m : ℕ) : ℝ :=
  Real.logb 2 m

theorem entShiftA_ge_one : 1 ≤ entShiftA := by
  unfold entShiftA
  calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    _ ≤ Real.logb 2 (Real.exp 1) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num)
          (by linarith [Real.add_one_le_exp (1 : ℝ)])

theorem entShiftA_le_two : entShiftA ≤ 2 := by
  unfold entShiftA
  have he : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  calc Real.logb 2 (Real.exp 1) ≤ Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) :=
        Real.logb_le_logb_of_le (by norm_num) (Real.exp_pos 1) (by norm_num; linarith)
    _ = 2 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num

theorem streamSuffixEstimator_mem_entBounds {α : Type*} [DecidableEq α]
    (A : List α) (q : Fin A.length) :
    -entShiftA ≤ streamSuffixEstimator A q ∧ streamSuffixEstimator A q ≤ entBoundB A.length :=
  streamSuffixEstimator_mem_Icc A q

theorem entShiftA_add_entBoundB_le {m : ℕ} (hm : 2 ≤ m) :
    entShiftA + entBoundB m ≤ 3 * Real.logb 2 m := by
  unfold entBoundB
  have h1 : 1 ≤ Real.logb 2 m := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 m :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hm)
  linarith [entShiftA_le_two]

theorem entShiftA_add_entBoundB_pos {m : ℕ} (hm : 1 ≤ m) :
    0 < entShiftA + entBoundB m := by
  unfold entBoundB
  have h0 : 0 ≤ Real.logb 2 m := Real.logb_nonneg (by norm_num) (by exact_mod_cast hm)
  linarith [entShiftA_ge_one]

end Papers.arxiv_2604_18014
