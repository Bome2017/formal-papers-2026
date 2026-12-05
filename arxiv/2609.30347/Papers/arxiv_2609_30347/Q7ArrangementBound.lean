module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Treisman, "Loop content of bond
   percolation on hyperbolic triangulations: an exact identity and a $1/\lambda$ expansion",
   arXiv:2609.30347 (v1), https://arxiv.org/abs/2609.30347v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30347.DeterministicWheel

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative $q = 7$ True-Arrangement Wheel Approximation Bound

Formalizes the Section 4.3 (`\label{sec:bulk}`, line 185) claim of `arXiv:2609.30347v1` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): replacing independent random
vertex types with the true deterministic substitution arrangement `ringWord 7 (n + 2)` changes
$\mu_{\mathrm{wheel}}(1/\lambda(7))$ by less than $10^{-3}$ at $q = 7$ (for all $n \ge 4$, i.e.,
ring sizes $r_{n+2} \ge r_6 = 1008$).

## Main declarations

* `cycVCount_ringWord_q7_three_ge_one`: every cyclic length-3 subword of `ringWord 7 (n + 2)`
  contains at least one `.vType` vertex (`eee` never occurs).
* `ringCount_q7_ratio_bounds`: quantitative rate of convergence
  $0 < 1/\lambda(7) - r_{n+1}/r_{n+2} < 3 \cdot 10^{-5}$ for all $n \ge 4$.
* `detWheel_ringWord_q7_L1_sub_wheelIntegrand_lt`: $L^1([0,1])$ bound `< 1 / 1000` between the
  per-vertex deterministic expectation of `ringWord 7 (n + 2)` and
  `wheelIntegrand (1 / growthRate 7)`.
* `detWheel_ringWord_q7_sub_muWheel_lt`: Section 4.3 claim that the integrated deterministic wheel
  density of `ringWord 7 (n + 2)` differs from `muWheel (1 / growthRate 7)` by less than `1 / 1000`
  for all $n \ge 4$.

## Source correspondence

* `curvature-percolation-homology.tex`, Section 4.3
  (`\label{sec:bulk}`, line 185).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_30347

open Filter Topology MeasureTheory intervalIntegral

/-! ### 1. Combinatorial Constraints on `ringWord 7 (n + 2)` -/

private lemma cycVCount_succ (w : List RingVertexType) (i k : ℕ) :
    cycVCount w i (k + 1) = cycVCount w i k +
      if (w.getD ((i + k) % w.length) .eType == .vType) = true then 1 else 0 := by
  simp only [cycVCount_def, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

private lemma cycVCount_add (w : List RingVertexType) (i a b : ℕ) :
    cycVCount w i (a + b) = cycVCount w i a + cycVCount w (i + a) b := by
  induction b with
  | zero => simp [cycVCount_def]
  | succ m ih =>
    rw [← add_assoc, cycVCount_succ, cycVCount_succ, ih, add_assoc, add_assoc]

private lemma cycVCount_mono (w : List RingVertexType) (i : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    cycVCount w i k₁ ≤ cycVCount w i k₂ := by
  simp only [cycVCount_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hk))

private lemma getD_append_left_q7 {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getD_append_right_q7 {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private lemma ringWordSubst_q7_head {u : List RingVertexType} (hu : u ≠ []) :
    (ringWordSubst 7 u).getD 0 .eType = .vType := by
  cases u with
  | nil => exact absurd rfl hu
  | cons x xs =>
    rw [ringWordSubst_cons]
    cases x with
    | eType => rw [ringSubst_eType]; rfl
    | vType => rw [ringSubst_vType]; rfl

private lemma ringWordSubst_q7_three_window (u : List RingVertexType) (a : ℕ)
    (ha : a + 2 < (ringWordSubst 7 u).length) :
    (ringWordSubst 7 u).getD a .eType = .vType ∨
      (ringWordSubst 7 u).getD (a + 1) .eType = .vType ∨
      (ringWordSubst 7 u).getD (a + 2) .eType = .vType := by
  induction u generalizing a with
  | nil =>
    rw [ringWordSubst_nil, List.length_nil] at ha
    omega
  | cons x xs ih =>
    rw [ringWordSubst_cons, List.length_append] at ha
    rw [ringWordSubst_cons]
    have hxs_ne : (ringWordSubst 7 xs).length ≠ 0 → xs ≠ [] := by
      intro hlen hnil
      rw [hnil, ringWordSubst_nil, List.length_nil] at hlen
      exact hlen rfl
    cases x with
    | eType =>
      have hsub : ringSubst 7 .eType = [.vType, .eType, .eType] := by rw [ringSubst_eType]; rfl
      have hsub_len : (ringSubst 7 .eType).length = 3 := by rw [hsub]; rfl
      rw [hsub_len] at ha
      rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ 3 ≤ a) with rfl | rfl | rfl | ha3
      · left
        rw [getD_append_left_q7 _ _ _ (by rw [hsub_len]; omega), hsub]
        rfl
      · right; right
        have hxs_pos : 0 < (ringWordSubst 7 xs).length := by omega
        rw [getD_append_right_q7 _ _ _ (by rw [hsub_len]), hsub_len, show 1 + 2 - 3 = 0 by omega]
        exact ringWordSubst_q7_head (hxs_ne hxs_pos.ne')
      · right; left
        have hxs_pos : 0 < (ringWordSubst 7 xs).length := by omega
        rw [getD_append_right_q7 _ _ _ (by rw [hsub_len]), hsub_len, show 2 + 1 - 3 = 0 by omega]
        exact ringWordSubst_q7_head (hxs_ne hxs_pos.ne')
      · have ih' := ih (a - 3) (by omega)
        rw [getD_append_right_q7 _ _ _ (by rw [hsub_len]; omega),
          getD_append_right_q7 _ _ _ (by rw [hsub_len]; omega),
          getD_append_right_q7 _ _ _ (by rw [hsub_len]; omega), hsub_len]
        simpa only [show a + 1 - 3 = a - 3 + 1 by omega,
          show a + 2 - 3 = a - 3 + 2 by omega] using ih'
    | vType =>
      have hsub : ringSubst 7 .vType = [.vType, .eType] := by rw [ringSubst_vType]; rfl
      have hsub_len : (ringSubst 7 .vType).length = 2 := by rw [hsub]; rfl
      rw [hsub_len] at ha
      rcases (by omega : a = 0 ∨ a = 1 ∨ 2 ≤ a) with rfl | rfl | ha2
      · left
        rw [getD_append_left_q7 _ _ _ (by rw [hsub_len]; omega), hsub]
        rfl
      · right; left
        have hxs_pos : 0 < (ringWordSubst 7 xs).length := by omega
        rw [getD_append_right_q7 _ _ _ (by rw [hsub_len]), hsub_len, show 1 + 1 - 2 = 0 by omega]
        exact ringWordSubst_q7_head (hxs_ne hxs_pos.ne')
      · have ih' := ih (a - 2) (by omega)
        rw [getD_append_right_q7 _ _ _ (by rw [hsub_len]; omega),
          getD_append_right_q7 _ _ _ (by rw [hsub_len]; omega),
          getD_append_right_q7 _ _ _ (by rw [hsub_len]; omega), hsub_len]
        simpa only [show a + 1 - 2 = a - 2 + 1 by omega,
          show a + 2 - 2 = a - 2 + 2 by omega] using ih'

private lemma ringCount_q7_ge_21 (n : ℕ) : 21 ≤ ringCount 7 (n + 2) := by
  induction n with
  | zero => rw [ringCount_two]
  | succ k ih => exact ih.trans (ringCount_monotone (by norm_num) (k + 1))

/-- Every cyclic length-3 window of `ringWord 7 (n + 2)` contains at least one `.vType` vertex
(no `eee` block occurs around the cycle). -/
theorem cycVCount_ringWord_q7_three_ge_one (n i : ℕ) :
    1 ≤ cycVCount (ringWord 7 (n + 2)) i 3 := by
  set w := ringWord 7 (n + 2)
  have hlen : w.length = ringCount 7 (n + 2) := ringWord_length (by norm_num) (n + 1)
  have hr_ge : 21 ≤ w.length := hlen ▸ ringCount_q7_ge_21 n
  have hpos : 0 < w.length := by omega
  have hu_ne : ringWord 7 (n + 1) ≠ [] := by
    intro hnil
    have hulen : (ringWord 7 (n + 1)).length = ringCount 7 (n + 1) :=
      ringWord_length (by norm_num) n
    rw [hnil, List.length_nil] at hulen
    have hpos_u := ringCount_pos (by norm_num : 7 ≤ 7) (n + 1)
    omega
  have hw_eq : w = ringWordSubst 7 (ringWord 7 (n + 1)) := ringWord_succ_two 7 n
  have hex : ∃ m ∈ Finset.range 3,
      (w.getD ((i + m) % w.length) .eType == .vType) = true := by
    set i' := i % w.length
    have hi' : i' < w.length := Nat.mod_lt _ hpos
    have hmod_shift : ∀ m : ℕ, (i + m) % w.length = (i' + m) % w.length := fun m ↦ by
      dsimp only [i']
      rw [Nat.mod_add_mod]
    by_cases hlt : i' + 2 < w.length
    · have hwin := ringWordSubst_q7_three_window (ringWord 7 (n + 1)) i' (hw_eq ▸ hlt)
      rw [← hw_eq] at hwin
      rcases hwin with h0 | h1 | h2
      · refine ⟨0, by simp, ?_⟩
        rw [hmod_shift 0, add_zero, Nat.mod_eq_of_lt hi', h0]; rfl
      · refine ⟨1, by simp, ?_⟩
        rw [hmod_shift 1, Nat.mod_eq_of_lt (by omega), h1]; rfl
      · refine ⟨2, by simp, ?_⟩
        rw [hmod_shift 2, Nat.mod_eq_of_lt hlt, h2]; rfl
    · have hhead : w.getD 0 .eType = .vType := hw_eq ▸ ringWordSubst_q7_head hu_ne
      rcases (by omega : i' + 1 = w.length ∨ i' + 2 = w.length) with h1 | h2
      · refine ⟨1, by simp, ?_⟩
        rw [hmod_shift 1, h1, Nat.mod_self, hhead]; rfl
      · refine ⟨2, by simp, ?_⟩
        rw [hmod_shift 2, h2, Nat.mod_self, hhead]; rfl
  rw [cycVCount_def, Finset.one_le_card]
  obtain ⟨m, hm1, hm2⟩ := hex
  exact ⟨m, Finset.mem_filter.mpr ⟨hm1, hm2⟩⟩

private lemma cycVCount_ringWord_q7_bounds (n i : ℕ) :
    1 ≤ cycVCount (ringWord 7 (n + 2)) i 3 ∧ cycVCount (ringWord 7 (n + 2)) i 3 ≤ 2 ∧
      1 ≤ cycVCount (ringWord 7 (n + 2)) i 4 ∧ cycVCount (ringWord 7 (n + 2)) i 4 ≤ 2 ∧
      1 ≤ cycVCount (ringWord 7 (n + 2)) i 5 ∧ cycVCount (ringWord 7 (n + 2)) i 5 ≤ 3 := by
  have h1 := cycVCount_ringWord_le_one (by norm_num : 7 ≤ 7) n
  have hg3 := cycVCount_ringWord_q7_three_ge_one n i
  have hg4 : 1 ≤ cycVCount (ringWord 7 (n + 2)) i 4 :=
    hg3.trans (cycVCount_mono _ i (by omega))
  have hg5 : 1 ≤ cycVCount (ringWord 7 (n + 2)) i 5 :=
    hg3.trans (cycVCount_mono _ i (by omega))
  have hl3 : cycVCount (ringWord 7 (n + 2)) i 3 ≤ 2 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, cycVCount_add]
    exact Nat.add_le_add (h1 i 2 (by omega)) (h1 (i + 2) 1 (by omega))
  have hl4 : cycVCount (ringWord 7 (n + 2)) i 4 ≤ 2 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, cycVCount_add]
    exact Nat.add_le_add (h1 i 2 (by omega)) (h1 (i + 2) 2 (by omega))
  have hl5 : cycVCount (ringWord 7 (n + 2)) i 5 ≤ 3 := by
    rw [show (5 : ℕ) = 4 + 1 by rfl, cycVCount_add]
    exact Nat.add_le_add hl4 (h1 (i + 4) 1 (by omega))
  exact ⟨hg3, hl3, hg4, hl4, hg5, hl5⟩

private lemma sum_fin_getD_eq_count (w : List RingVertexType) :
    (∑ j : Fin w.length, if (w.getD j.1 .eType == .vType) = true then 1 else 0) =
      w.count .vType := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, Fin.sum_univ_succ (n := xs.length), List.count_cons]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ, ih]
    cases x <;> simp [add_comm]

private lemma sum_cycVCount_eq_q7 (w : List RingVertexType) (hw : 0 < w.length) (k : ℕ) :
    (∑ i ∈ Finset.range w.length, cycVCount w i k) = k * w.count .vType := by
  simp_rw [cycVCount_def, Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ m ∈ Finset.range k,
      (∑ i ∈ Finset.range w.length,
        if (w.getD ((i + m) % w.length) .eType == .vType) = true then 1 else 0) =
      w.count .vType := fun m _ ↦ by
    rw [← Fin.sum_univ_eq_sum_range]
    have hm : m % w.length < w.length := Nat.mod_lt _ hw
    let e : Fin w.length ≃ Fin w.length :=
      { toFun := fun i ↦ ⟨(i.1 + m) % w.length, Nat.mod_lt _ hw⟩
        invFun := fun j ↦ ⟨(j.1 + (w.length - m % w.length)) % w.length, Nat.mod_lt _ hw⟩
        left_inv := fun i ↦ by
          ext; dsimp only
          rw [← Nat.add_mod_mod i.1 m w.length, Nat.mod_add_mod, add_assoc,
            Nat.add_sub_of_le hm.le, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
        right_inv := fun j ↦ by
          ext; dsimp only
          rw [Nat.mod_add_mod, ← Nat.add_mod_mod, add_assoc,
            Nat.sub_add_cancel hm.le, Nat.add_mod_right, Nat.mod_eq_of_lt j.2] }
    exact (Fintype.sum_equiv e
      (fun i : Fin w.length ↦
        if (w.getD ((i.1 + m) % w.length) .eType == .vType) = true then 1 else 0)
      (fun j : Fin w.length ↦ if (w.getD j.1 .eType == .vType) = true then 1 else 0)
      (fun _ ↦ rfl)).trans (sum_fin_getD_eq_count w)
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-! ### 2. Beta Integrals and Rational Enclosures at $q = 7$ -/

private lemma integral_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ p in (0 : ℝ)..1, p ^ a * (1 - p) ^ b =
      ((Nat.factorial a * Nat.factorial b : ℕ) : ℝ) / (Nat.factorial (a + b + 1) : ℝ) := by
  induction a with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, zero_add]
    have hcont : Continuous (fun p : ℝ ↦ (1 - p) ^ b) := by fun_prop
    have hb_ne : ((b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun p : ℝ ↦ -(1 - p) ^ (b + 1) / ((b + 1 : ℕ) : ℝ)) ((1 - x) ^ b) x := by
      intro x _
      have h1 : HasDerivAt (fun p : ℝ ↦ 1 - p) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
      have h2 := (h1.pow (b + 1)).neg.div_const ((b + 1 : ℕ) : ℝ)
      refine h2.congr_deriv ?_
      simp only [Nat.add_sub_cancel]
      field_simp [hb_ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    have hlhs : -(1 - (1 : ℝ)) ^ (b + 1) / ((b + 1 : ℕ) : ℝ) -
        -(1 - (0 : ℝ)) ^ (b + 1) / ((b + 1 : ℕ) : ℝ) = 1 / ((b + 1 : ℕ) : ℝ) := by
      rw [sub_self, zero_pow (by omega), sub_zero, one_pow]; ring
    rw [hlhs, Nat.factorial_succ b, Nat.cast_mul]
    have hbf_ne : ((Nat.factorial b : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hb_ne, hbf_ne]
  | succ m ih =>
    have hcont1 : Continuous (fun p : ℝ ↦ p ^ m * (1 - p) ^ b) := by fun_prop
    have hcont2 : Continuous (fun p : ℝ ↦ p ^ (m + 1) * (1 - p) ^ b) := by fun_prop
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun p : ℝ ↦ p ^ (m + 1) * (1 - p) ^ (b + 1))
          (((m + 1 : ℕ) : ℝ) * (x ^ m * (1 - x) ^ b) -
            ((m + b + 2 : ℕ) : ℝ) * (x ^ (m + 1) * (1 - x) ^ b)) x := by
      intro x _
      have hA : HasDerivAt (fun p : ℝ ↦ p ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * x ^ m) x :=
        ((hasDerivAt_id x).pow (m + 1)).congr_deriv (by simp)
      have h1 : HasDerivAt (fun p : ℝ ↦ 1 - p) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
      have hB : HasDerivAt (fun p : ℝ ↦ (1 - p) ^ (b + 1))
          (((b + 1 : ℕ) : ℝ) * (1 - x) ^ b * (-1)) x :=
        (h1.pow (b + 1)).congr_deriv (by simp)
      refine (hA.mul hB).congr_deriv ?_
      rw [pow_succ (1 - x) b, pow_succ x m]
      push_cast
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((hcont1.const_mul _).sub (hcont2.const_mul _)).intervalIntegrable 0 1)
    have hzero : (1 : ℝ) ^ (m + 1) * (1 - (1 : ℝ)) ^ (b + 1) -
        (0 : ℝ) ^ (m + 1) * (1 - (0 : ℝ)) ^ (b + 1) = 0 := by
      rw [sub_self, zero_pow (by omega), zero_pow (by omega)]; ring
    rw [hzero, intervalIntegral.integral_sub
        ((hcont1.intervalIntegrable 0 1).const_mul _)
        ((hcont2.intervalIntegrable 0 1).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
    have hden_ne : ((m + b + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hstep : ∫ p in (0 : ℝ)..1, p ^ (m + 1) * (1 - p) ^ b =
        ((m + 1 : ℕ) : ℝ) / ((m + b + 2 : ℕ) : ℝ) *
          ∫ p in (0 : ℝ)..1, p ^ m * (1 - p) ^ b := by
      field_simp [hden_ne]
      linarith
    rw [hstep, ih, show m + 1 + b + 1 = m + b + 2 by omega, Nat.factorial_succ m,
      Nat.factorial_succ (m + b + 1)]
    have hfac1 : ((Nat.factorial (m + b + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hden_ne, hfac1]
    ring

private lemma inv_growthRate_seven_bounds :
    381965 / 1000000 < 1 / growthRate 7 ∧ 1 / growthRate 7 < 381970 / 1000000 := by
  have hsqrt_lo : (223606 / 100000 : ℝ) < Real.sqrt 5 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt_hi : Real.sqrt 5 < 223607 / 100000 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hinv : 1 / growthRate 7 = conjGrowthRate 7 := by
    rw [one_div, conjGrowthRate_eq_inv (by norm_num)]
  have hsum := growthRate_add_conjGrowthRate 7
  have hsub := growthRate_sub_conjGrowthRate 7
  norm_num at hsum hsub
  have hconj : 1 / growthRate 7 = (3 - Real.sqrt 5) / 2 := by
    rw [hinv]; linarith
  rw [hconj]
  constructor <;> linarith

private lemma ringCount_q7_six : ringCount 7 6 = 1008 := by
  have h0 := ringCount_zero 7
  have h1 := ringCount_one 7
  have h2 := ringCount_two 7
  have h3 := ringCount_succ_three 7 0
  have h4 := ringCount_succ_three 7 1
  have h5 := ringCount_succ_three 7 2
  have h6 := ringCount_succ_three 7 3
  rw [h5, h4, h3, h2, h1] at h6
  norm_num at h6
  exact h6

private lemma ringCount_q7_ge_1008 {n : ℕ} (hn : 4 ≤ n) :
    1008 ≤ ringCount 7 (n + 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => exact ringCount_q7_six.ge
  | succ m ih =>
    have hstep := ih (by omega)
    rw [show 4 + (m + 1) + 2 = (4 + m + 1) + 2 by omega]
    exact hstep.trans (ringCount_monotone (by norm_num : 7 ≤ 7) (4 + m + 1))

/-- Quantitative ratio error at $q = 7$: for all $n \ge 4$,
$0 < 1/\lambda(7) - r_{n+1}/r_{n+2} < 3 \cdot 10^{-5}$. -/
theorem ringCount_q7_ratio_bounds {n : ℕ} (hn : 4 ≤ n) :
    0 < 1 / growthRate 7 - (ringCount 7 (n + 1) : ℝ) / (ringCount 7 (n + 2) : ℝ) ∧
      1 / growthRate 7 - (ringCount 7 (n + 1) : ℝ) / (ringCount 7 (n + 2) : ℝ) <
        3 / 100000 := by
  have hq7 : 7 ≤ 7 := le_rfl
  set lam : ℝ := growthRate 7
  set alp : ℝ := 1 / growthRate 7
  have hlam_pos : 0 < lam := growthRate_pos hq7
  have halp_eq : alp = conjGrowthRate 7 := by
    dsimp only [alp]; rw [one_div, conjGrowthRate_eq_inv hq7]
  have halp_pos : 0 < alp := halp_eq ▸ conjGrowthRate_pos hq7
  have halp_lt1 : alp < 1 := halp_eq ▸ conjGrowthRate_lt_one hq7
  have hmul : lam * alp = 1 := by dsimp only [alp, lam]; exact mul_one_div_cancel hlam_pos.ne'
  have hdiff_pos : 0 < lam - conjGrowthRate 7 := growthRate_sub_conjGrowthRate_pos hq7
  have hr1 := ringCount_cast_eq hq7 (by omega : 1 ≤ n + 1)
  have hr2 := ringCount_cast_eq hq7 (by omega : 1 ≤ n + 2)
  have hr2_pos : (0 : ℝ) < (ringCount 7 (n + 2) : ℝ) := by
    exact_mod_cast ringCount_pos hq7 (n + 2)
  have hpow_ne : alp ^ (n + 2) ≠ 0 := pow_ne_zero (n + 2) halp_pos.ne'
  have h1pow : (lam ^ (n + 1) - (conjGrowthRate 7) ^ (n + 1)) * alp ^ (n + 2) =
      alp - alp ^ (2 * n + 3) := by
    rw [← halp_eq, sub_mul]
    congr 1
    · rw [pow_succ alp (n + 1), ← mul_assoc, ← mul_pow, hmul, one_pow, one_mul]
    · rw [← pow_add, show n + 1 + (n + 2) = 2 * n + 3 by omega]
  have h2pow : (lam ^ (n + 2) - (conjGrowthRate 7) ^ (n + 2)) * alp ^ (n + 2) =
      1 - alp ^ (2 * n + 4) := by
    rw [← halp_eq, sub_mul, ← mul_pow, hmul, one_pow, ← pow_add,
      show n + 2 + (n + 2) = 2 * n + 4 by omega]
  have hden_pos : 0 < 1 - alp ^ (2 * n + 4) :=
    sub_pos.mpr (pow_lt_one₀ halp_pos.le halp_lt1 (by omega))
  have hratio_eq : (ringCount 7 (n + 1) : ℝ) / (ringCount 7 (n + 2) : ℝ) =
      (alp - alp ^ (2 * n + 3)) / (1 - alp ^ (2 * n + 4)) := by
    rw [hr1, hr2]
    have hc_ne : ((7 : ℕ) : ℝ) / (lam - conjGrowthRate 7) ≠ 0 :=
      div_ne_zero (by norm_num) hdiff_pos.ne'
    rw [mul_div_mul_left _ _ hc_ne, ← mul_div_mul_right _ _ hpow_ne, h1pow, h2pow]
  have hsub_eq : alp - (ringCount 7 (n + 1) : ℝ) / (ringCount 7 (n + 2) : ℝ) =
      alp ^ (2 * n + 3) * (1 - alp ^ 2) / (1 - alp ^ (2 * n + 4)) := by
    rw [hratio_eq]
    have ha2n4 : alp ^ (2 * n + 4) = alp * alp ^ (2 * n + 3) := by
      rw [← pow_succ', show 2 * n + 3 + 1 = 2 * n + 4 by omega]
    field_simp [hden_pos.ne']
    rw [ha2n4]
    ring
  rw [hsub_eq]
  have h1a2_pos : 0 < 1 - alp ^ 2 := sub_pos.mpr (pow_lt_one₀ halp_pos.le halp_lt1 (by norm_num))
  refine ⟨div_pos (mul_pos (pow_pos halp_pos _) h1a2_pos) hden_pos, ?_⟩
  have ha_ub : alp ≤ 381970 / 1000000 := inv_growthRate_seven_bounds.2.le
  have hpow1 : alp ^ (2 * n + 3) ≤ (381970 / 1000000 : ℝ) ^ 11 := by
    calc alp ^ (2 * n + 3) ≤ alp ^ 11 := pow_le_pow_of_le_one halp_pos.le halp_lt1.le (by omega)
      _ ≤ (381970 / 1000000 : ℝ) ^ 11 := pow_le_pow_left₀ halp_pos.le ha_ub 11
  have hpow2 : alp ^ (2 * n + 4) ≤ (381970 / 1000000 : ℝ) ^ 12 := by
    calc alp ^ (2 * n + 4) ≤ alp ^ 12 := pow_le_pow_of_le_one halp_pos.le halp_lt1.le (by omega)
      _ ≤ (381970 / 1000000 : ℝ) ^ 12 := pow_le_pow_left₀ halp_pos.le ha_ub 12
  have h1a2_le : 1 - alp ^ 2 ≤ 1 := by nlinarith [sq_nonneg alp]
  have hden_ge : 1 - (381970 / 1000000 : ℝ) ^ 12 ≤ 1 - alp ^ (2 * n + 4) := by linarith
  have hnum_le : alp ^ (2 * n + 3) * (1 - alp ^ 2) ≤ (381970 / 1000000 : ℝ) ^ 11 := by
    calc alp ^ (2 * n + 3) * (1 - alp ^ 2) ≤ (381970 / 1000000 : ℝ) ^ 11 * 1 :=
          mul_le_mul hpow1 h1a2_le h1a2_pos.le (by positivity)
      _ = (381970 / 1000000 : ℝ) ^ 11 := mul_one _
  calc alp ^ (2 * n + 3) * (1 - alp ^ 2) / (1 - alp ^ (2 * n + 4))
      ≤ (381970 / 1000000 : ℝ) ^ 11 / (1 - (381970 / 1000000 : ℝ) ^ 12) :=
        div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge
    _ < 3 / 100000 := by norm_num

/-! ### 3. Modular Term-by-Term Error Bounds -/

private noncomputable def q7AvgTerm (n k : ℕ) (p : ℝ) : ℝ :=
  (∑ i ∈ Finset.range (ringWord 7 (n + 2)).length,
    (1 - p) ^ (k + cycVCount (ringWord 7 (n + 2)) i k)) / (ringCount 7 (n + 2) : ℝ)

private noncomputable def q7DetTerm (n k : ℕ) (p : ℝ) : ℝ :=
  (1 - p) ^ 2 * p ^ (k - 1) * q7AvgTerm n k p

private noncomputable def q7WheelTerm (k : ℕ) (p : ℝ) : ℝ :=
  (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ k * (1 - (1 / growthRate 7) * p) ^ k

private lemma avg_cycVCount_three_four {n k : ℕ} (hk : k = 3 ∨ k = 4) (p : ℝ) :
    q7AvgTerm n k p = (1 - p) ^ k *
      (1 - (k : ℝ) * ((ringCount 7 (n + 1) : ℝ) / (ringCount 7 (n + 2) : ℝ)) * p +
        ((k : ℝ) * ((ringCount 7 (n + 1) : ℝ) / (ringCount 7 (n + 2) : ℝ)) - 1) * p ^ 2) := by
  set w := ringWord 7 (n + 2)
  set r := ringCount 7 (n + 2)
  set v := ringCount 7 (n + 1)
  have hlen : w.length = r := ringWord_length (by norm_num) (n + 1)
  have hv : w.count .vType = v := ringWord_count_vType (by norm_num) n
  have hrpos : 0 < r := ringCount_pos (by norm_num) (n + 2)
  have hr_ne : (r : ℝ) ≠ 0 := by positivity
  have hterm : ∀ i ∈ Finset.range w.length,
      (1 - p) ^ (k + cycVCount w i k) =
      (1 - p) ^ k * (1 - (cycVCount w i k : ℝ) * p + ((cycVCount w i k : ℝ) - 1) * p ^ 2) := by
    intro i _
    have hb := cycVCount_ringWord_q7_bounds n i
    have hge : 1 ≤ cycVCount w i k := by
      rcases hk with rfl | rfl
      · exact hb.1
      · exact hb.2.2.1
    have hle : cycVCount w i k ≤ 2 := by
      rcases hk with rfl | rfl
      · exact hb.2.1
      · exact hb.2.2.2.1
    rw [pow_add]
    congr 1
    interval_cases cycVCount w i k <;> push_cast <;> ring
  have hsum_cast : (∑ i ∈ Finset.range w.length, (cycVCount w i k : ℝ)) = (k : ℝ) * (v : ℝ) := by
    have hs := sum_cycVCount_eq_q7 w (hlen ▸ hrpos) k
    rw [hv] at hs
    exact_mod_cast hs
  change (∑ i ∈ Finset.range w.length, (1 - p) ^ (k + cycVCount w i k)) / (r : ℝ) = _
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsum_cast, hlen]
  field_simp [hr_ne]

private lemma one_sub_pow_five_err_bounds {m : ℕ} (hm1 : 1 ≤ m) (hm3 : m ≤ 3)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    0 ≤ (1 - p) ^ m - (1 - (m : ℝ) * p) ∧
      (1 - p) ^ m - (1 - (m : ℝ) * p) ≤ (3 / 2 : ℝ) * ((m : ℝ) - 1) * p ^ 2 := by
  interval_cases m
  · simp
  · constructor <;> · push_cast; nlinarith [sq_nonneg p]
  · constructor
    · push_cast
      have hid : (1 - p) ^ 3 - (1 - 3 * p) = p ^ 2 * (3 - p) := by ring
      rw [hid]
      exact mul_nonneg (sq_nonneg p) (by linarith)
    · push_cast
      have hid : (1 - p) ^ 3 - (1 - 3 * p) = 3 * p ^ 2 - p ^ 3 := by ring
      rw [hid]
      have hp3 : 0 ≤ p ^ 3 := pow_nonneg hp₀ 3
      linarith

private lemma q7_ratio_lt_inv_growthRate (n : ℕ) :
    (ringCount 7 (n + 1) : ℝ) / (ringCount 7 (n + 2) : ℝ) < 1 / growthRate 7 := by
  have h7 : 7 ≤ 7 := le_rfl
  have hlam_pos : 0 < growthRate 7 := growthRate_pos h7
  have hr2_pos : (0 : ℝ) < (ringCount 7 (n + 2) : ℝ) := by
    exact_mod_cast ringCount_pos h7 (n + 2)
  have hr1 := ringCount_cast_eq h7 (by omega : 1 ≤ n + 1)
  have hr2 := ringCount_cast_eq h7 (by omega : 1 ≤ n + 2)
  have hdiff := growthRate_sub_conjGrowthRate_pos h7
  have hlam_mul : growthRate 7 * conjGrowthRate 7 = 1 := growthRate_mul_conjGrowthRate h7
  have hpos_conj : 0 < conjGrowthRate 7 := conjGrowthRate_pos h7
  have hlt1 : conjGrowthRate 7 < 1 := conjGrowthRate_lt_one h7
  have hpos : (ringCount 7 (n + 1) : ℝ) * growthRate 7 < (ringCount 7 (n + 2) : ℝ) := by
    rw [hr1, hr2]
    have h_alg :
        ((7 : ℝ) / (growthRate 7 - conjGrowthRate 7) *
          ((growthRate 7) ^ (n + 1) - (conjGrowthRate 7) ^ (n + 1))) * growthRate 7 =
        (7 : ℝ) / (growthRate 7 - conjGrowthRate 7) *
          ((growthRate 7) ^ (n + 2) - (conjGrowthRate 7) ^ n) := by
      rw [mul_assoc, sub_mul, ← pow_succ, pow_succ (conjGrowthRate 7) n,
        mul_assoc (conjGrowthRate 7 ^ n), mul_comm (conjGrowthRate 7) (growthRate 7),
        hlam_mul, mul_one]
    have h_alg' :
        (((7 : ℕ) : ℝ) / (growthRate 7 - conjGrowthRate 7) *
          ((growthRate 7) ^ (n + 1) - (conjGrowthRate 7) ^ (n + 1))) * growthRate 7 =
        ((7 : ℕ) : ℝ) / (growthRate 7 - conjGrowthRate 7) *
          ((growthRate 7) ^ (n + 2) - (conjGrowthRate 7) ^ n) := by
      simpa using h_alg
    rw [h_alg']
    refine mul_lt_mul_of_pos_left ?_ (div_pos (by norm_num) hdiff)
    have hpow_lt : (conjGrowthRate 7) ^ (n + 2) < (conjGrowthRate 7) ^ n := by
      calc (conjGrowthRate 7) ^ (n + 2)
          = (conjGrowthRate 7) ^ n * (conjGrowthRate 7) ^ 2 := by rw [pow_add]
        _ < (conjGrowthRate 7) ^ n * 1 := by
            refine mul_lt_mul_of_pos_left ?_ (pow_pos hpos_conj n)
            exact pow_lt_one₀ hpos_conj.le hlt1 (by norm_num)
        _ = (conjGrowthRate 7) ^ n := mul_one _
    linarith
  rw [div_lt_div_iff₀ hr2_pos hlam_pos]
  linarith

private lemma q7_term1_diff_le {n : ℕ} (hn : 4 ≤ n) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    |q7DetTerm n 1 p - q7WheelTerm 1 p| ≤ (3 / 100000 : ℝ) * p * (1 - p) ^ 3 := by
  have hratio := ringCount_q7_ratio_bounds hn
  have hr_ne : (ringCount 7 (n + 2) : ℝ) ≠ 0 := by
    exact_mod_cast (ringCount_pos (by norm_num : 7 ≤ 7) (n + 2)).ne'
  have havg : q7AvgTerm n 1 p =
      (1 - p) * (1 - ((ringCount 7 (n + 1) : ℝ) / (ringCount 7 (n + 2) : ℝ)) * p) := by
    dsimp only [q7AvgTerm]
    rw [sum_detWheel_spokeAbsent_eq (by norm_num) n 1 (by norm_num) p]
    field_simp [hr_ne]
    ring
  have heq : q7DetTerm n 1 p - q7WheelTerm 1 p =
      (1 / growthRate 7 - (ringCount 7 (n + 1) : ℝ) / (ringCount 7 (n + 2) : ℝ)) *
        p * (1 - p) ^ 3 := by
    dsimp only [q7DetTerm, q7WheelTerm]
    rw [havg]
    norm_num
    ring
  have h1p3 : 0 ≤ (1 - p) ^ 3 := pow_nonneg (sub_nonneg.mpr hp₁) 3
  rw [heq, abs_of_nonneg (mul_nonneg (mul_nonneg hratio.1.le hp₀) h1p3)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hratio.2.le hp₀) h1p3

private lemma q7_term2_diff_le {n : ℕ} (hn : 4 ≤ n) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    |q7DetTerm n 2 p - q7WheelTerm 2 p| ≤
      2 * (3 / 100000 : ℝ) * p ^ 2 * (1 - p) ^ 4 +
      (381970 / 1000000 : ℝ) ^ 2 * p ^ 3 * (1 - p) ^ 4 := by
  have hratio := ringCount_q7_ratio_bounds hn
  have ha := inv_growthRate_seven_bounds
  have hr_ne : (ringCount 7 (n + 2) : ℝ) ≠ 0 := by
    exact_mod_cast (ringCount_pos (by norm_num : 7 ≤ 7) (n + 2)).ne'
  have havg : q7AvgTerm n 2 p =
      (1 - p) ^ 2 * (1 - 2 * ((ringCount 7 (n + 1) : ℝ) / (ringCount 7 (n + 2) : ℝ)) * p) := by
    dsimp only [q7AvgTerm]
    rw [sum_detWheel_spokeAbsent_eq (by norm_num) n 2 (by norm_num) p]
    field_simp [hr_ne]
    ring
  have heq : q7DetTerm n 2 p - q7WheelTerm 2 p =
      (2 * (1 / growthRate 7 - (ringCount 7 (n + 1) : ℝ) / (ringCount 7 (n + 2) : ℝ)) * p -
        (1 / growthRate 7) ^ 2 * p ^ 2) * (p * (1 - p) ^ 4) := by
    dsimp only [q7DetTerm, q7WheelTerm]
    rw [havg]
    norm_num
    ring
  have hfac_nn : 0 ≤ p * (1 - p) ^ 4 := mul_nonneg hp₀ (pow_nonneg (sub_nonneg.mpr hp₁) 4)
  have ha2 : (1 / growthRate 7) ^ 2 ≤ (381970 / 1000000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by linarith [ha.1]) ha.2.le 2
  have hsub_le : |2 * (1 / growthRate 7 - (ringCount 7 (n + 1) : ℝ) / (ringCount 7 (n + 2) : ℝ)) *
      p - (1 / growthRate 7) ^ 2 * p ^ 2| ≤
      2 * (3 / 100000 : ℝ) * p + (381970 / 1000000 : ℝ) ^ 2 * p ^ 2 := by
    calc |2 * (1 / growthRate 7 - (ringCount 7 (n + 1) : ℝ) / (ringCount 7 (n + 2) : ℝ)) *
          p - (1 / growthRate 7) ^ 2 * p ^ 2|
        ≤ |2 * (1 / growthRate 7 - (ringCount 7 (n + 1) : ℝ) / (ringCount 7 (n + 2) : ℝ)) *
            p| + |(1 / growthRate 7) ^ 2 * p ^ 2| := abs_sub _ _
      _ = 2 * (1 / growthRate 7 - (ringCount 7 (n + 1) : ℝ) / (ringCount 7 (n + 2) : ℝ)) * p +
          (1 / growthRate 7) ^ 2 * p ^ 2 := by
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hratio.1.le) hp₀),
            abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg p))]
      _ ≤ 2 * (3 / 100000 : ℝ) * p + (381970 / 1000000 : ℝ) ^ 2 * p ^ 2 := by
          nlinarith [hratio.2, sq_nonneg p]
  rw [heq, abs_mul, abs_of_nonneg hfac_nn]
  calc |2 * (1 / growthRate 7 - (ringCount 7 (n + 1) : ℝ) / (ringCount 7 (n + 2) : ℝ)) * p -
        (1 / growthRate 7) ^ 2 * p ^ 2| * (p * (1 - p) ^ 4)
      ≤ (2 * (3 / 100000 : ℝ) * p + (381970 / 1000000 : ℝ) ^ 2 * p ^ 2) * (p * (1 - p) ^ 4) :=
        mul_le_mul_of_nonneg_right hsub_le hfac_nn
    _ = 2 * (3 / 100000 : ℝ) * p ^ 2 * (1 - p) ^ 4 +
        (381970 / 1000000 : ℝ) ^ 2 * p ^ 3 * (1 - p) ^ 4 := by ring

private lemma inv_growthRate_seven_sq :
    (1 / growthRate 7) ^ 2 = 3 * (1 / growthRate 7) - 1 := by
  have hinv : 1 / growthRate 7 = conjGrowthRate 7 := by
    rw [one_div, conjGrowthRate_eq_inv (by norm_num)]
  rw [hinv, conjGrowthRate_sq (by norm_num)]
  norm_num

private lemma q7_term3_diff_le {n : ℕ} (hn : 4 ≤ n) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    |q7DetTerm n 3 p - q7WheelTerm 3 p| ≤
      3 * (3 / 100000 : ℝ) * p ^ 3 * (1 - p) ^ 6 +
      2 * (381970 / 1000000 : ℝ) ^ 2 * p ^ 4 * (1 - p) ^ 5 := by
  set α := 1 / growthRate 7
  set αn := (ringCount 7 (n + 1) : ℝ) / (ringCount 7 (n + 2) : ℝ)
  have hratio := ringCount_q7_ratio_bounds hn
  have ha := inv_growthRate_seven_bounds
  have ha0 : 0 ≤ α := by linarith [ha.1]
  have ha_sq : α ^ 2 = 3 * α - 1 := inv_growthRate_seven_sq
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  have heq : q7DetTerm n 3 p - q7WheelTerm 3 p =
      3 * (α - αn) * p ^ 3 * (1 - p) ^ 6 - (2 * α ^ 2 - α ^ 3 * p) * p ^ 4 * (1 - p) ^ 5 := by
    dsimp only [q7DetTerm, q7WheelTerm]
    rw [avg_cycVCount_three_four (Or.inl rfl) p]
    change (1 - p) ^ 2 * p ^ 2 * ((1 - p) ^ 3 * (1 - 3 * αn * p + (3 * αn - 1) * p ^ 2)) -
      (1 - p) ^ 2 * p ^ 2 * (1 - p) ^ 3 * (1 - α * p) ^ 3 = _
    linear_combination -(p ^ 4 * (1 - p) ^ 5) * ha_sq
  have hpoly_nn : 0 ≤ 2 * α ^ 2 - α ^ 3 * p := by
    rw [show 2 * α ^ 2 - α ^ 3 * p = α ^ 2 * (2 - α * p) by ring]
    exact mul_nonneg (sq_nonneg α) (by nlinarith [ha.2])
  have hpoly_le : 2 * α ^ 2 - α ^ 3 * p ≤ 2 * (381970 / 1000000 : ℝ) ^ 2 := by
    have ha2 : α ^ 2 ≤ (381970 / 1000000 : ℝ) ^ 2 := pow_le_pow_left₀ ha0 ha.2.le 2
    have h1 : 0 ≤ α ^ 3 * p := mul_nonneg (pow_nonneg ha0 3) hp₀
    linarith
  rw [heq]
  calc |3 * (α - αn) * p ^ 3 * (1 - p) ^ 6 - (2 * α ^ 2 - α ^ 3 * p) * p ^ 4 * (1 - p) ^ 5|
      ≤ |3 * (α - αn) * p ^ 3 * (1 - p) ^ 6| + |(2 * α ^ 2 - α ^ 3 * p) * p ^ 4 * (1 - p) ^ 5| :=
        abs_sub _ _
    _ = 3 * (α - αn) * p ^ 3 * (1 - p) ^ 6 + (2 * α ^ 2 - α ^ 3 * p) * p ^ 4 * (1 - p) ^ 5 := by
        rw [abs_of_nonneg (by positivity [hratio.1.le]), abs_of_nonneg (by positivity)]
    _ ≤ 3 * (3 / 100000 : ℝ) * p ^ 3 * (1 - p) ^ 6 +
        2 * (381970 / 1000000 : ℝ) ^ 2 * p ^ 4 * (1 - p) ^ 5 := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hratio.2.le (by norm_num)) (pow_nonneg hp₀ 3))
            (pow_nonneg h1p0 6)
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpoly_le
            (pow_nonneg hp₀ 4)) (pow_nonneg h1p0 5)

private lemma q7_term4_diff_le {n : ℕ} (hn : 4 ≤ n) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    |q7DetTerm n 4 p - q7WheelTerm 4 p| ≤
      4 * (3 / 100000 : ℝ) * p ^ 4 * (1 - p) ^ 7 +
      (5 * (381970 / 1000000 : ℝ) ^ 2 - 381965 / 1000000) * p ^ 5 * (1 - p) ^ 6 := by
  set α := 1 / growthRate 7
  set αn := (ringCount 7 (n + 1) : ℝ) / (ringCount 7 (n + 2) : ℝ)
  have hratio := ringCount_q7_ratio_bounds hn
  have ha := inv_growthRate_seven_bounds
  have ha0 : 0 ≤ α := by linarith [ha.1]
  have ha_sq : α ^ 2 = 3 * α - 1 := inv_growthRate_seven_sq
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  have heq : q7DetTerm n 4 p - q7WheelTerm 4 p =
      4 * (α - αn) * p ^ 4 * (1 - p) ^ 7 -
        (5 * α ^ 2 - α - 4 * α ^ 3 * p + α ^ 4 * p ^ 2) * p ^ 5 * (1 - p) ^ 6 := by
    dsimp only [q7DetTerm, q7WheelTerm]
    rw [avg_cycVCount_three_four (Or.inr rfl) p]
    change (1 - p) ^ 2 * p ^ 3 * ((1 - p) ^ 4 * (1 - 4 * αn * p + (4 * αn - 1) * p ^ 2)) -
      (1 - p) ^ 2 * p ^ 3 * (1 - p) ^ 4 * (1 - α * p) ^ 4 = _
    linear_combination -(p ^ 5 * (1 - p) ^ 6) * ha_sq
  have ha_cub : α ^ 3 ≤ (381970 / 1000000 : ℝ) ^ 3 := pow_le_pow_left₀ ha0 ha.2.le 3
  have hpoly_nn : 0 ≤ 5 * α ^ 2 - α - 4 * α ^ 3 * p + α ^ 4 * p ^ 2 := by
    have h5a : 5 * α ^ 2 - α = 14 * α - 5 := by linear_combination 5 * ha_sq
    have h1 : 4 * α ^ 3 * p ≤ 4 * (381970 / 1000000 : ℝ) ^ 3 := by nlinarith
    have h2 : 0 ≤ α ^ 4 * p ^ 2 := by positivity
    linarith [ha.1]
  have hpoly_le : 5 * α ^ 2 - α - 4 * α ^ 3 * p + α ^ 4 * p ^ 2 ≤
      5 * (381970 / 1000000 : ℝ) ^ 2 - 381965 / 1000000 := by
    have h1 : 0 ≤ α ^ 3 * p * (4 - α * p) :=
      mul_nonneg (mul_nonneg (pow_nonneg ha0 3) hp₀) (by nlinarith [ha.2])
    have ha2 : α ^ 2 ≤ (381970 / 1000000 : ℝ) ^ 2 := pow_le_pow_left₀ ha0 ha.2.le 2
    linarith [ha.1, show 4 * α ^ 3 * p - α ^ 4 * p ^ 2 = α ^ 3 * p * (4 - α * p) by ring]
  rw [heq]
  calc |4 * (α - αn) * p ^ 4 * (1 - p) ^ 7 -
        (5 * α ^ 2 - α - 4 * α ^ 3 * p + α ^ 4 * p ^ 2) * p ^ 5 * (1 - p) ^ 6|
      ≤ |4 * (α - αn) * p ^ 4 * (1 - p) ^ 7| +
          |(5 * α ^ 2 - α - 4 * α ^ 3 * p + α ^ 4 * p ^ 2) * p ^ 5 * (1 - p) ^ 6| := abs_sub _ _
    _ = 4 * (α - αn) * p ^ 4 * (1 - p) ^ 7 +
        (5 * α ^ 2 - α - 4 * α ^ 3 * p + α ^ 4 * p ^ 2) * p ^ 5 * (1 - p) ^ 6 := by
        rw [abs_of_nonneg (by positivity [hratio.1.le]), abs_of_nonneg (by positivity)]
    _ ≤ 4 * (3 / 100000 : ℝ) * p ^ 4 * (1 - p) ^ 7 +
        (5 * (381970 / 1000000 : ℝ) ^ 2 - 381965 / 1000000) * p ^ 5 * (1 - p) ^ 6 := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hratio.2.le (by norm_num)) (pow_nonneg hp₀ 4))
            (pow_nonneg h1p0 7)
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpoly_le
            (pow_nonneg hp₀ 5)) (pow_nonneg h1p0 6)

private lemma q7_term5_diff_le {n : ℕ} (hn : 4 ≤ n) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    |q7DetTerm n 5 p - q7WheelTerm 5 p| ≤
      5 * (3 / 100000 : ℝ) * p ^ 5 * (1 - p) ^ 7 +
      10 * (381970 / 1000000 : ℝ) ^ 2 * p ^ 6 * (1 - p) ^ 7 := by
  set w := ringWord 7 (n + 2)
  set r := ringCount 7 (n + 2)
  set v := ringCount 7 (n + 1)
  set α := 1 / growthRate 7
  set αn := (v : ℝ) / (r : ℝ)
  have hlen : w.length = r := ringWord_length (by norm_num) (n + 1)
  have hv : w.count .vType = v := ringWord_count_vType (by norm_num) n
  have hrpos : 0 < r := ringCount_pos (by norm_num) (n + 2)
  have hr_pos_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrpos
  have ha := inv_growthRate_seven_bounds
  have ha0 : 0 ≤ α := by linarith [ha.1]
  have ha1 : α ≤ 1 := by linarith [ha.2]
  have hratio := ringCount_q7_ratio_bounds hn
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  let D : ℕ → ℝ := fun i ↦ (1 - p) ^ cycVCount w i 5 - (1 - (cycVCount w i 5 : ℝ) * p)
  have hD_bounds : ∀ i, 0 ≤ D i ∧ D i ≤ (3 / 2 : ℝ) * ((cycVCount w i 5 : ℝ) - 1) * p ^ 2 :=
    fun i ↦ by
      have hb := cycVCount_ringWord_q7_bounds n i
      exact one_sub_pow_five_err_bounds hb.2.2.2.2.1 hb.2.2.2.2.2 hp₀ hp₁
  have hsum_cast : (∑ i ∈ Finset.range w.length, (cycVCount w i 5 : ℝ)) = 5 * (v : ℝ) := by
    have hs := sum_cycVCount_eq_q7 w (hlen ▸ hrpos) 5
    rw [hv] at hs
    exact_mod_cast hs
  have havg_eq : q7AvgTerm n 5 p =
      (1 - p) ^ 5 * ((1 - 5 * αn * p) + (∑ i ∈ Finset.range w.length, D i) / (r : ℝ)) := by
    change (∑ i ∈ Finset.range w.length, (1 - p) ^ (5 + cycVCount w i 5)) / (r : ℝ) = _
    have hpow : ∀ i ∈ Finset.range w.length,
        (1 - p) ^ (5 + cycVCount w i 5) =
          (1 - p) ^ 5 * ((1 - (cycVCount w i 5 : ℝ) * p) + D i) := fun i _ ↦ by
      rw [pow_add]; dsimp only [D]; ring
    rw [Finset.sum_congr rfl hpow, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul, hsum_cast, hlen]
    dsimp only [αn]
    field_simp [hr_pos_r.ne']
  set Arem : ℝ := (∑ i ∈ Finset.range w.length, D i) / (r : ℝ)
  set Brem : ℝ := (1 - α * p) ^ 5 - (1 - 5 * α * p)
  have hArem_nn : 0 ≤ Arem := div_nonneg (Finset.sum_nonneg fun i _ ↦ (hD_bounds i).1) hr_pos_r.le
  have hArem_le : Arem ≤ 10 * (381970 / 1000000 : ℝ) ^ 2 * p ^ 2 := by
    have hsum_le : (∑ i ∈ Finset.range w.length, D i) ≤
        (3 / 2 : ℝ) * (5 * (v : ℝ) - (r : ℝ)) * p ^ 2 := by
      calc (∑ i ∈ Finset.range w.length, D i)
          ≤ ∑ i ∈ Finset.range w.length, (3 / 2 : ℝ) * ((cycVCount w i 5 : ℝ) - 1) * p ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ (hD_bounds i).2
        _ = (3 / 2 : ℝ) * (∑ i ∈ Finset.range w.length, ((cycVCount w i 5 : ℝ) - 1)) * p ^ 2 := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = (3 / 2 : ℝ) * (5 * (v : ℝ) - (r : ℝ)) * p ^ 2 := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              hsum_cast, hlen, mul_one]
    have h1 : Arem ≤ (3 / 2 : ℝ) * (5 * αn - 1) * p ^ 2 := by
      dsimp only [Arem, αn]
      rw [div_le_iff₀ hr_pos_r]
      calc (∑ i ∈ Finset.range w.length, D i)
          ≤ (3 / 2 : ℝ) * (5 * (v : ℝ) - (r : ℝ)) * p ^ 2 := hsum_le
        _ = (3 / 2 : ℝ) * (5 * ((v : ℝ) / (r : ℝ)) - 1) * p ^ 2 * (r : ℝ) := by
            field_simp [hr_pos_r.ne']
    have h2 : (3 / 2 : ℝ) * (5 * αn - 1) ≤ 10 * (381970 / 1000000 : ℝ) ^ 2 := by
      have h3 : αn ≤ 381970 / 1000000 := (q7_ratio_lt_inv_growthRate n).le.trans ha.2.le
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg p))
  have hBrem_bounds : 0 ≤ Brem ∧ Brem ≤ 10 * (381970 / 1000000 : ℝ) ^ 2 * p ^ 2 := by
    set x : ℝ := α * p
    have hx0 : 0 ≤ x := mul_nonneg ha0 hp₀
    have hx1 : x ≤ 1 := (mul_le_mul ha1 hp₁ hp₀ zero_le_one).trans (one_mul 1).le
    have hB_eq : Brem = x ^ 2 * (10 - 10 * x + 5 * x ^ 2 - x ^ 3) := by dsimp only [Brem, x]; ring
    have hpoly0 : 0 ≤ 10 - 10 * x + 5 * x ^ 2 - x ^ 3 := by
      rw [show 10 - 10 * x + 5 * x ^ 2 - x ^ 3 = 10 * (1 - x) + x ^ 2 * (5 - x) by ring]
      exact add_nonneg (mul_nonneg (by norm_num) (by linarith))
        (mul_nonneg (sq_nonneg x) (by linarith))
    have hpoly10 : 10 - 10 * x + 5 * x ^ 2 - x ^ 3 ≤ 10 := by
      have hpos : 0 ≤ x * ((x - 5 / 2) ^ 2 + 15 / 4) := mul_nonneg hx0 (by positivity)
      linarith [show 10 - (10 - 10 * x + 5 * x ^ 2 - x ^ 3) =
        x * ((x - 5 / 2) ^ 2 + 15 / 4) by ring]
    rw [hB_eq]
    refine ⟨mul_nonneg (sq_nonneg x) hpoly0, ?_⟩
    have ha2 : α ^ 2 ≤ (381970 / 1000000 : ℝ) ^ 2 := pow_le_pow_left₀ ha0 ha.2.le 2
    calc x ^ 2 * (10 - 10 * x + 5 * x ^ 2 - x ^ 3)
        ≤ x ^ 2 * 10 := mul_le_mul_of_nonneg_left hpoly10 (sq_nonneg x)
      _ = 10 * α ^ 2 * p ^ 2 := by dsimp only [x]; ring
      _ ≤ 10 * (381970 / 1000000 : ℝ) ^ 2 * p ^ 2 := by nlinarith [sq_nonneg p]
  have hrem_abs : |Arem - Brem| ≤ 10 * (381970 / 1000000 : ℝ) ^ 2 * p ^ 2 := by
    rw [abs_le]; constructor <;> linarith [hArem_nn, hArem_le, hBrem_bounds.1, hBrem_bounds.2]
  have heq : q7DetTerm n 5 p - q7WheelTerm 5 p =
      (1 - p) ^ 7 * p ^ 4 * (5 * (α - αn) * p + (Arem - Brem)) := by
    dsimp only [q7DetTerm, q7WheelTerm]
    rw [havg_eq]
    dsimp only [Arem, Brem]
    norm_num
    ring
  rw [heq, abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg h1p0 7) (pow_nonneg hp₀ 4))]
  have hinner : |5 * (α - αn) * p + (Arem - Brem)| ≤
      5 * (3 / 100000 : ℝ) * p + 10 * (381970 / 1000000 : ℝ) ^ 2 * p ^ 2 := by
    calc |5 * (α - αn) * p + (Arem - Brem)|
        ≤ |5 * (α - αn) * p| + |Arem - Brem| := abs_add_le _ _
      _ = 5 * (α - αn) * p + |Arem - Brem| := by
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hratio.1.le) hp₀)]
      _ ≤ 5 * (3 / 100000 : ℝ) * p + 10 * (381970 / 1000000 : ℝ) ^ 2 * p ^ 2 := by
          nlinarith [hratio.2]
  calc (1 - p) ^ 7 * p ^ 4 * |5 * (α - αn) * p + (Arem - Brem)|
      ≤ (1 - p) ^ 7 * p ^ 4 *
          (5 * (3 / 100000 : ℝ) * p + 10 * (381970 / 1000000 : ℝ) ^ 2 * p ^ 2) :=
        mul_le_mul_of_nonneg_left hinner (mul_nonneg (pow_nonneg h1p0 7) (pow_nonneg hp₀ 4))
    _ = 5 * (3 / 100000 : ℝ) * p ^ 5 * (1 - p) ^ 7 +
        10 * (381970 / 1000000 : ℝ) ^ 2 * p ^ 6 * (1 - p) ^ 7 := by ring

private lemma q7_term6_diff_le (n : ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    |q7DetTerm n 6 p - q7WheelTerm 6 p| ≤ p ^ 5 * (1 - p) ^ 8 := by
  set w := ringWord 7 (n + 2)
  set r := ringCount 7 (n + 2)
  have hlen : w.length = r := ringWord_length (by norm_num) (n + 1)
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast ringCount_pos (by norm_num) (n + 2)
  have ha := inv_growthRate_seven_bounds
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  have h1p1 : 1 - p ≤ 1 := by linarith
  have hdet_nn : 0 ≤ q7DetTerm n 6 p := by
    dsimp only [q7DetTerm, q7AvgTerm]
    exact mul_nonneg (by positivity)
      (div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) hrpos.le)
  have hdet_le : q7DetTerm n 6 p ≤ p ^ 5 * (1 - p) ^ 8 := by
    dsimp only [q7DetTerm, q7AvgTerm]
    have hsum_le : (∑ i ∈ Finset.range w.length, (1 - p) ^ (6 + cycVCount w i 6)) ≤
        (r : ℝ) * (1 - p) ^ 6 := by
      calc (∑ i ∈ Finset.range w.length, (1 - p) ^ (6 + cycVCount w i 6))
          ≤ ∑ _i ∈ Finset.range w.length, (1 - p) ^ 6 :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [pow_add]
              exact mul_le_of_le_one_right (pow_nonneg h1p0 6) (pow_le_one₀ h1p0 h1p1)
        _ = (r : ℝ) * (1 - p) ^ 6 := by
            rw [Finset.sum_const, Finset.card_range, hlen, nsmul_eq_mul]
    have havg_le : (∑ i ∈ Finset.range w.length, (1 - p) ^ (6 + cycVCount w i 6)) / (r : ℝ) ≤
        (1 - p) ^ 6 := (div_le_iff₀ hrpos).mpr (by linarith)
    calc (1 - p) ^ 2 * p ^ (6 - 1) *
            ((∑ i ∈ Finset.range w.length, (1 - p) ^ (6 + cycVCount w i 6)) / (r : ℝ))
        ≤ (1 - p) ^ 2 * p ^ 5 * (1 - p) ^ 6 := mul_le_mul_of_nonneg_left havg_le (by positivity)
      _ = p ^ 5 * (1 - p) ^ 8 := by ring
  have h1ap0 : 0 ≤ 1 - (1 / growthRate 7) * p := by nlinarith [ha.1, ha.2]
  have h1ap1 : 1 - (1 / growthRate 7) * p ≤ 1 := by nlinarith [ha.1]
  have hwhl_nn : 0 ≤ q7WheelTerm 6 p := by dsimp only [q7WheelTerm]; positivity
  have hwhl_le : q7WheelTerm 6 p ≤ p ^ 5 * (1 - p) ^ 8 := by
    dsimp only [q7WheelTerm]
    calc (1 - p) ^ 2 * p ^ (6 - 1) * (1 - p) ^ 6 * (1 - (1 / growthRate 7) * p) ^ 6
        ≤ (1 - p) ^ 2 * p ^ 5 * (1 - p) ^ 6 * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ h1ap0 h1ap1) (by positivity)
      _ = p ^ 5 * (1 - p) ^ 8 := by ring
  rw [abs_le]; constructor <;> linarith

private lemma wheelIntegrand_series_split_six {α p : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    wheelIntegrand α p =
      (∑ k ∈ Finset.Icc 1 6, (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ k * (1 - α * p) ^ k) +
      (∑' m : ℕ, (1 - p) ^ 2 * p ^ (m + 6) * (1 - p) ^ (m + 7) * (1 - α * p) ^ (m + 7)) := by
  set s : ℝ := (1 - p) * (1 - α * p)
  have h1p₀ : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  have hs₀ : 0 ≤ s := mul_nonneg h1p₀ (by nlinarith)
  have hs₁ : s ≤ 1 :=
    (mul_le_mul (by linarith) (by nlinarith) (by nlinarith) zero_le_one).trans (one_mul 1).le
  have hps₀ : 0 ≤ p * s := mul_nonneg hp₀ hs₀
  have hps_lt : p * s < 1 := by
    by_cases hp1' : p = 1
    · subst hp1'; simp [s]
    · calc p * s ≤ p * 1 := mul_le_mul_of_nonneg_left hs₁ hp₀
        _ = p := mul_one p
        _ < 1 := lt_of_le_of_ne hp₁ hp1'
  have hne1 : 1 - p * s ≠ 0 := by linarith
  have hgeom : (∑' j : ℕ, (1 - p) ^ 2 * s * (p * s) ^ j) = wheelIntegrand α p := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hps₀ hps_lt, wheelIntegrand_apply]
    dsimp only [s]
    field_simp [hne1]
  have hsum : Summable (fun j : ℕ ↦ (1 - p) ^ 2 * s * (p * s) ^ j) :=
    (hasSum_geometric_of_lt_one hps₀ hps_lt).summable.mul_left ((1 - p) ^ 2 * s)
  rw [← hgeom, ← hsum.sum_add_tsum_nat_add 6]
  congr 1
  · refine Finset.sum_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega), by
        rw [Finset.mem_Icc] at hk; omega⟩)
      (fun j _ ↦ by
        rw [Nat.add_sub_cancel, mul_pow]
        dsimp only [s]
        rw [mul_pow, pow_succ]
        ring)
  · refine tsum_congr fun m ↦ ?_
    rw [mul_pow]
    dsimp only [s]
    rw [mul_pow, pow_succ (1 - p) (m + 6), pow_succ (1 - α * p) (m + 6)]
    ring

private lemma q7_tail_diff_le (n : ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    |(∑ i ∈ Finset.range (ringWord 7 (n + 2)).length,
        ∑ k ∈ Finset.Icc 7 (ringCount 7 (n + 2) - 1),
          (1 - p) ^ 2 * p ^ (k - 1) *
            (1 - p) ^ (k + cycVCount (ringWord 7 (n + 2)) i k)) / (ringCount 7 (n + 2) : ℝ) -
      (∑' m : ℕ, (1 - p) ^ 2 * p ^ (m + 6) * (1 - p) ^ (m + 7) *
        (1 - (1 / growthRate 7) * p) ^ (m + 7))| ≤
      (4 / 3 : ℝ) * p ^ 6 * (1 - p) ^ 9 := by
  set w := ringWord 7 (n + 2)
  set r := ringCount 7 (n + 2)
  set α := 1 / growthRate 7
  have hlen : w.length = r := ringWord_length (by norm_num) (n + 1)
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast ringCount_pos (by norm_num) (n + 2)
  have ha := inv_growthRate_seven_bounds
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  have h1p1 : 1 - p ≤ 1 := by linarith
  have hqp : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hpow_ge7 : ∀ k : ℕ, 7 ≤ k →
      (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ k ≤
        (p ^ 6 * (1 - p) ^ 9) * (1 / 4 : ℝ) ^ (k - 7) := fun k hk ↦ by
    have h1 : (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ k =
        (p ^ 6 * (1 - p) ^ 9) * (p * (1 - p)) ^ (k - 7) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [show 7 + d - 1 = 6 + d by omega, show 7 + d - 7 = d by omega,
        pow_add p, pow_add (1 - p), mul_pow p (1 - p)]
      ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hp₀ h1p0) hqp (k - 7)) (by positivity)
  have hgeom_fin : ∀ m : ℕ, (∑ j ∈ Finset.range m, (1 / 4 : ℝ) ^ j) ≤ 4 / 3 := fun m ↦ by
    have hs := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).summable
    calc (∑ j ∈ Finset.range m, (1 / 4 : ℝ) ^ j)
        ≤ ∑' j : ℕ, (1 / 4 : ℝ) ^ j := hs.sum_le_tsum _ (fun _ _ ↦ by positivity)
      _ = (1 - 1 / 4 : ℝ)⁻¹ := tsum_geometric_of_lt_one (by norm_num) (by norm_num)
      _ = 4 / 3 := by norm_num
  have hS2_nn : 0 ≤ (∑ i ∈ Finset.range w.length, ∑ k ∈ Finset.Icc 7 (r - 1),
      (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ (k + cycVCount w i k)) / (r : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) hrpos.le
  have hS2_le : (∑ i ∈ Finset.range w.length, ∑ k ∈ Finset.Icc 7 (r - 1),
      (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ (k + cycVCount w i k)) / (r : ℝ) ≤
      (4 / 3 : ℝ) * p ^ 6 * (1 - p) ^ 9 := by
    have hinner : ∀ i ∈ Finset.range w.length,
        (∑ k ∈ Finset.Icc 7 (r - 1),
          (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ (k + cycVCount w i k)) ≤
        (4 / 3 : ℝ) * p ^ 6 * (1 - p) ^ 9 := fun i _ ↦ by
      calc (∑ k ∈ Finset.Icc 7 (r - 1),
            (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ (k + cycVCount w i k))
          ≤ ∑ k ∈ Finset.Icc 7 (r - 1), (p ^ 6 * (1 - p) ^ 9) * (1 / 4 : ℝ) ^ (k - 7) :=
            Finset.sum_le_sum fun k hk ↦ by
              rw [Finset.mem_Icc] at hk
              calc (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ (k + cycVCount w i k)
                  = (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ k * (1 - p) ^ cycVCount w i k := by
                    rw [pow_add]; ring
                _ ≤ (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ k * 1 :=
                    mul_le_mul_of_nonneg_left (pow_le_one₀ h1p0 h1p1) (by positivity)
                _ = (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ k := mul_one _
                _ ≤ (p ^ 6 * (1 - p) ^ 9) * (1 / 4 : ℝ) ^ (k - 7) := hpow_ge7 k hk.1
        _ = (p ^ 6 * (1 - p) ^ 9) * ∑ k ∈ Finset.Icc 7 (r - 1), (1 / 4 : ℝ) ^ (k - 7) :=
            (Finset.mul_sum _ _ _).symm
        _ = (p ^ 6 * (1 - p) ^ 9) * ∑ j ∈ Finset.range (r - 7), (1 / 4 : ℝ) ^ j := by
            congr 1
            refine Finset.sum_bij (fun k _ ↦ k - 7)
              (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
              (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
              (fun j hj ↦ by
                rw [Finset.mem_range] at hj
                exact ⟨j + 7, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
              (fun _ _ ↦ rfl)
        _ ≤ (p ^ 6 * (1 - p) ^ 9) * (4 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left (hgeom_fin (r - 7)) (by positivity)
        _ = (4 / 3 : ℝ) * p ^ 6 * (1 - p) ^ 9 := by ring
    rw [div_le_iff₀ hrpos]
    calc (∑ i ∈ Finset.range w.length, ∑ k ∈ Finset.Icc 7 (r - 1),
          (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ (k + cycVCount w i k))
        ≤ ∑ _i ∈ Finset.range w.length, ((4 / 3 : ℝ) * p ^ 6 * (1 - p) ^ 9) :=
          Finset.sum_le_sum hinner
      _ = (r : ℝ) * ((4 / 3 : ℝ) * p ^ 6 * (1 - p) ^ 9) := by
          rw [Finset.sum_const, Finset.card_range, hlen, nsmul_eq_mul]
      _ = (4 / 3 : ℝ) * p ^ 6 * (1 - p) ^ 9 * (r : ℝ) := by ring
  have h1ap0 : 0 ≤ 1 - α * p := by nlinarith [ha.1, ha.2]
  have h1ap1 : 1 - α * p ≤ 1 := by nlinarith [ha.1]
  have hT_nn : 0 ≤ ∑' m : ℕ, (1 - p) ^ 2 * p ^ (m + 6) * (1 - p) ^ (m + 7) *
      (1 - α * p) ^ (m + 7) := tsum_nonneg fun _ ↦ by positivity
  have hT_le : (∑' m : ℕ, (1 - p) ^ 2 * p ^ (m + 6) * (1 - p) ^ (m + 7) *
      (1 - α * p) ^ (m + 7)) ≤ (4 / 3 : ℝ) * p ^ 6 * (1 - p) ^ 9 := by
    have hterm_le : ∀ m : ℕ,
        (1 - p) ^ 2 * p ^ (m + 6) * (1 - p) ^ (m + 7) * (1 - α * p) ^ (m + 7) ≤
          (p ^ 6 * (1 - p) ^ 9) * (1 / 4 : ℝ) ^ m := fun m ↦ by
      calc (1 - p) ^ 2 * p ^ (m + 6) * (1 - p) ^ (m + 7) * (1 - α * p) ^ (m + 7)
          ≤ (1 - p) ^ 2 * p ^ (m + 6) * (1 - p) ^ (m + 7) * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ h1ap0 h1ap1) (by positivity)
        _ = (1 - p) ^ 2 * p ^ ((m + 7) - 1) * (1 - p) ^ (m + 7) := by
            rw [show m + 7 - 1 = m + 6 by omega, mul_one]
        _ ≤ (p ^ 6 * (1 - p) ^ 9) * (1 / 4 : ℝ) ^ ((m + 7) - 7) := hpow_ge7 (m + 7) (by omega)
        _ = (p ^ 6 * (1 - p) ^ 9) * (1 / 4 : ℝ) ^ m := by rw [Nat.add_sub_cancel]
    have hsum_dom : Summable (fun m : ℕ ↦ (p ^ 6 * (1 - p) ^ 9) * (1 / 4 : ℝ) ^ m) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).summable.mul_left _
    have hsum_lhs : Summable (fun m : ℕ ↦
        (1 - p) ^ 2 * p ^ (m + 6) * (1 - p) ^ (m + 7) * (1 - α * p) ^ (m + 7)) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le hsum_dom
    calc (∑' m : ℕ, (1 - p) ^ 2 * p ^ (m + 6) * (1 - p) ^ (m + 7) * (1 - α * p) ^ (m + 7))
        ≤ ∑' m : ℕ, (p ^ 6 * (1 - p) ^ 9) * (1 / 4 : ℝ) ^ m :=
          hsum_lhs.tsum_le_tsum hterm_le hsum_dom
      _ = (p ^ 6 * (1 - p) ^ 9) * (1 - 1 / 4 : ℝ)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = (4 / 3 : ℝ) * p ^ 6 * (1 - p) ^ 9 := by ring
  rw [abs_le]; constructor <;> linarith

private lemma q7_S3_le {n : ℕ} (hn : 4 ≤ n) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    |(ringCount 7 (n + 2) : ℝ) * (1 - p) * p ^ (ringCount 7 (n + 2) - 1) *
        (1 - p) ^ (ringCount 7 (n + 2) + (ringWord 7 (n + 2)).count .vType) /
          (ringCount 7 (n + 2) : ℝ) +
      p ^ ringCount 7 (n + 2) *
        (1 - p) ^ (ringCount 7 (n + 2) + (ringWord 7 (n + 2)).count .vType) /
          (ringCount 7 (n + 2) : ℝ)| ≤ (5 / 16777216 : ℝ) := by
  set w := ringWord 7 (n + 2)
  set r := ringCount 7 (n + 2)
  have hr_ge : 1008 ≤ r := ringCount_q7_ge_1008 hn
  have hr_pos_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  have h1p1 : 1 - p ≤ 1 := by linarith
  have hqp : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  rw [abs_of_nonneg (by positivity)]
  have ht1 : (r : ℝ) * (1 - p) * p ^ (r - 1) * (1 - p) ^ (r + w.count .vType) / (r : ℝ) ≤
      (1 / 4 : ℝ) ^ 11 := by
    have heq : (r : ℝ) * (1 - p) * p ^ (r - 1) * (1 - p) ^ (r + w.count .vType) / (r : ℝ) =
        (p * (1 - p)) ^ (r - 1) * (1 - p) ^ (2 + w.count .vType) := by
      have h1 : (1 - p) * (1 - p) ^ (r + w.count .vType) =
          (1 - p) ^ (r - 1) * (1 - p) ^ (2 + w.count .vType) := by
        rw [← pow_succ', ← pow_add,
          show r + w.count .vType + 1 = r - 1 + (2 + w.count .vType) by omega]
      field_simp [hr_pos_r.ne']
      rw [mul_right_comm (1 - p), h1, mul_pow]
      ring
    rw [heq]
    calc (p * (1 - p)) ^ (r - 1) * (1 - p) ^ (2 + w.count .vType)
        ≤ (p * (1 - p)) ^ (r - 1) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ h1p0 h1p1) (by positivity)
      _ = (p * (1 - p)) ^ (r - 1) := mul_one _
      _ ≤ (1 / 4 : ℝ) ^ (r - 1) := pow_le_pow_left₀ (mul_nonneg hp₀ h1p0) hqp (r - 1)
      _ ≤ (1 / 4 : ℝ) ^ 11 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have ht2 : p ^ r * (1 - p) ^ (r + w.count .vType) / (r : ℝ) ≤ (1 / 4 : ℝ) ^ 12 := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    have heq : p ^ r * (1 - p) ^ (r + w.count .vType) =
        (p * (1 - p)) ^ r * (1 - p) ^ (w.count .vType) := by
      rw [pow_add, mul_pow]; ring
    calc p ^ r * (1 - p) ^ (r + w.count .vType) / (r : ℝ)
        ≤ p ^ r * (1 - p) ^ (r + w.count .vType) / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hr1
      _ = (p * (1 - p)) ^ r * (1 - p) ^ (w.count .vType) := by rw [div_one, heq]
      _ ≤ (p * (1 - p)) ^ r * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ h1p0 h1p1) (by positivity)
      _ = (p * (1 - p)) ^ r := mul_one _
      _ ≤ (1 / 4 : ℝ) ^ r := pow_le_pow_left₀ (mul_nonneg hp₀ h1p0) hqp r
      _ ≤ (1 / 4 : ℝ) ^ 12 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hnum : (1 / 4 : ℝ) ^ 11 + (1 / 4 : ℝ) ^ 12 = 5 / 16777216 := by norm_num
  linarith

/-! ### 4. Envelope Integration and Main $q = 7$ Bound -/

private noncomputable def q7ErrorTerms : List (ℝ × ℕ × ℕ) :=
  [ (3 / 100000, 1, 3),
    (2 * (3 / 100000), 2, 4),
    ((381970 / 1000000) ^ 2, 3, 4),
    (3 * (3 / 100000), 3, 6),
    (2 * (381970 / 1000000) ^ 2, 4, 5),
    (4 * (3 / 100000), 4, 7),
    (5 * (381970 / 1000000) ^ 2 - 381965 / 1000000, 5, 6),
    (5 * (3 / 100000), 5, 7),
    (10 * (381970 / 1000000) ^ 2, 6, 7),
    (1, 5, 8),
    (4 / 3, 6, 9),
    (5 / 16777216, 0, 0) ]

private noncomputable def evalTermList (L : List (ℝ × ℕ × ℕ)) (p : ℝ) : ℝ :=
  (L.map fun t ↦ t.1 * p ^ t.2.1 * (1 - p) ^ t.2.2).sum

private lemma continuous_evalTermList (L : List (ℝ × ℕ × ℕ)) :
    Continuous (evalTermList L) := by
  induction L with
  | nil =>
    change Continuous (fun _ : ℝ ↦ (0 : ℝ))
    exact continuous_const
  | cons t ts ih =>
    have hfun : evalTermList (t :: ts) =
        fun p ↦ t.1 * p ^ t.2.1 * (1 - p) ^ t.2.2 + evalTermList ts p := rfl
    rw [hfun]
    exact Continuous.add (by fun_prop) ih

private lemma integral_evalTermList (L : List (ℝ × ℕ × ℕ)) :
    ∫ p in (0 : ℝ)..1, evalTermList L p =
      (L.map fun t ↦ t.1 * (((Nat.factorial t.2.1 * Nat.factorial t.2.2 : ℕ) : ℝ) /
        (Nat.factorial (t.2.1 + t.2.2 + 1) : ℝ))).sum := by
  induction L with
  | nil => simp [evalTermList]
  | cons t ts ih =>
    have hfun : evalTermList (t :: ts) =
        fun p ↦ t.1 * p ^ t.2.1 * (1 - p) ^ t.2.2 + evalTermList ts p := rfl
    have hc1 : IntervalIntegrable (fun p : ℝ ↦ t.1 * p ^ t.2.1 * (1 - p) ^ t.2.2) volume 0 1 :=
      (by fun_prop : Continuous fun p : ℝ ↦
        t.1 * p ^ t.2.1 * (1 - p) ^ t.2.2).intervalIntegrable 0 1
    have hc2 : IntervalIntegrable (evalTermList ts) volume 0 1 :=
      (continuous_evalTermList ts).intervalIntegrable 0 1
    rw [hfun, intervalIntegral.integral_add hc1 hc2, ih]
    have hterm : ∫ p in (0 : ℝ)..1, t.1 * p ^ t.2.1 * (1 - p) ^ t.2.2 =
        t.1 * (((Nat.factorial t.2.1 * Nat.factorial t.2.2 : ℕ) : ℝ) /
          (Nat.factorial (t.2.1 + t.2.2 + 1) : ℝ)) := by
      rw [show (fun p : ℝ ↦ t.1 * p ^ t.2.1 * (1 - p) ^ t.2.2) =
        fun p : ℝ ↦ t.1 * (p ^ t.2.1 * (1 - p) ^ t.2.2) by ext; ring,
        intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow]
    rw [hterm]
    simp

private lemma detWheel_q7_pointwise_le {n : ℕ} (hn : 4 ≤ n) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    |detWheelExpectedComponents p (ringWord 7 (n + 2)) / (ringCount 7 (n + 2) : ℝ) -
      wheelIntegrand (1 / growthRate 7) p| ≤ evalTermList q7ErrorTerms p := by
  set w := ringWord 7 (n + 2)
  set r := ringCount 7 (n + 2)
  set α := 1 / growthRate 7
  have hlen : w.length = r := ringWord_length (by norm_num) (n + 1)
  have hr_ge : 1008 ≤ r := ringCount_q7_ge_1008 hn
  have ha := inv_growthRate_seven_bounds
  have ha0 : 0 ≤ α := by linarith [ha.1]
  have ha1 : α ≤ 1 := by linarith [ha.2]
  let S₂ : ℝ := (∑ i ∈ Finset.range w.length, ∑ k ∈ Finset.Icc 7 (r - 1),
    (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ (k + cycVCount w i k)) / (r : ℝ)
  let S₃ : ℝ := (r : ℝ) * (1 - p) * p ^ (r - 1) * (1 - p) ^ (r + w.count .vType) / (r : ℝ) +
    p ^ r * (1 - p) ^ (r + w.count .vType) / (r : ℝ)
  let T₇ : ℝ := ∑' m : ℕ,
    (1 - p) ^ 2 * p ^ (m + 6) * (1 - p) ^ (m + 7) * (1 - α * p) ^ (m + 7)
  have hIcc_split : ∀ f : ℕ → ℝ,
      (∑ k ∈ Finset.Icc 1 (r - 1), f k) =
      (∑ k ∈ Finset.Icc 1 6, f k) + (∑ k ∈ Finset.Icc 7 (r - 1), f k) := fun f ↦ by
    have hdisj : Disjoint (Finset.Icc 1 6) (Finset.Icc 7 (r - 1)) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
    have hunion : Finset.Icc 1 6 ∪ Finset.Icc 7 (r - 1) = Finset.Icc 1 (r - 1) := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [← hunion, Finset.sum_union hdisj]
  have hdet_eq : detWheelExpectedComponents p w / (r : ℝ) =
      (∑ k ∈ Finset.Icc 1 6, q7DetTerm n k p) + S₂ + S₃ := by
    rw [detWheelExpectedComponents_apply, hlen]
    have hswap1 : (∑ i ∈ Finset.range r, ∑ k ∈ Finset.Icc 1 (r - 1),
        (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ (k + cycVCount w i k)) =
        (∑ k ∈ Finset.Icc 1 6, ∑ i ∈ Finset.range w.length,
          (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ (k + cycVCount w i k)) +
        (∑ i ∈ Finset.range w.length, ∑ k ∈ Finset.Icc 7 (r - 1),
          (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ (k + cycVCount w i k)) := by
      simp_rw [hIcc_split, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm, hlen]
      · rw [hlen]
    rw [hswap1]
    have hdet_sum : (∑ k ∈ Finset.Icc 1 6, ∑ i ∈ Finset.range w.length,
        (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ (k + cycVCount w i k)) / (r : ℝ) =
        ∑ k ∈ Finset.Icc 1 6, q7DetTerm n k p := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [q7DetTerm, q7AvgTerm]
      rw [← Finset.mul_sum]
      ring
    dsimp only [S₂, S₃]
    rw [← hdet_sum, hlen]
    ring
  have hdiff_decomp : detWheelExpectedComponents p w / (r : ℝ) - wheelIntegrand α p =
      (q7DetTerm n 1 p - q7WheelTerm 1 p) + (q7DetTerm n 2 p - q7WheelTerm 2 p) +
      (q7DetTerm n 3 p - q7WheelTerm 3 p) + (q7DetTerm n 4 p - q7WheelTerm 4 p) +
      (q7DetTerm n 5 p - q7WheelTerm 5 p) + (q7DetTerm n 6 p - q7WheelTerm 6 p) +
      (S₂ - T₇) + S₃ := by
    rw [hdet_eq, wheelIntegrand_series_split_six ha0 ha1 hp₀ hp₁]
    have hIcc6 : ∀ g : ℕ → ℝ, (∑ k ∈ Finset.Icc 1 6, g k) =
        g 1 + g 2 + g 3 + g 4 + g 5 + g 6 := fun g ↦ by
      rw [show (Finset.Icc 1 6 : Finset ℕ) = {1, 2, 3, 4, 5, 6} by decide]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
        Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
      ring
    rw [hIcc6 (fun k ↦ q7DetTerm n k p),
      hIcc6 (fun k ↦ (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ k * (1 - α * p) ^ k)]
    dsimp only [q7WheelTerm, T₇, α]
    ring
  have h1 := q7_term1_diff_le hn hp₀ hp₁
  have h2 := q7_term2_diff_le hn hp₀ hp₁
  have h3 := q7_term3_diff_le hn hp₀ hp₁
  have h4 := q7_term4_diff_le hn hp₀ hp₁
  have h5 := q7_term5_diff_le hn hp₀ hp₁
  have h6 := q7_term6_diff_le n hp₀ hp₁
  have h7 := q7_tail_diff_le n hp₀ hp₁
  have h8 := q7_S3_le hn hp₀ hp₁
  rw [hdiff_decomp]
  have htri :
      |(q7DetTerm n 1 p - q7WheelTerm 1 p) + (q7DetTerm n 2 p - q7WheelTerm 2 p) +
        (q7DetTerm n 3 p - q7WheelTerm 3 p) + (q7DetTerm n 4 p - q7WheelTerm 4 p) +
        (q7DetTerm n 5 p - q7WheelTerm 5 p) + (q7DetTerm n 6 p - q7WheelTerm 6 p) +
        (S₂ - T₇) + S₃| ≤
      |q7DetTerm n 1 p - q7WheelTerm 1 p| + |q7DetTerm n 2 p - q7WheelTerm 2 p| +
        |q7DetTerm n 3 p - q7WheelTerm 3 p| + |q7DetTerm n 4 p - q7WheelTerm 4 p| +
        |q7DetTerm n 5 p - q7WheelTerm 5 p| + |q7DetTerm n 6 p - q7WheelTerm 6 p| +
        |S₂ - T₇| + |S₃| := by
    have a7 := abs_add_le
      ((q7DetTerm n 1 p - q7WheelTerm 1 p) + (q7DetTerm n 2 p - q7WheelTerm 2 p) +
        (q7DetTerm n 3 p - q7WheelTerm 3 p) + (q7DetTerm n 4 p - q7WheelTerm 4 p) +
        (q7DetTerm n 5 p - q7WheelTerm 5 p) + (q7DetTerm n 6 p - q7WheelTerm 6 p) +
        (S₂ - T₇)) S₃
    have a6 := abs_add_le
      ((q7DetTerm n 1 p - q7WheelTerm 1 p) + (q7DetTerm n 2 p - q7WheelTerm 2 p) +
        (q7DetTerm n 3 p - q7WheelTerm 3 p) + (q7DetTerm n 4 p - q7WheelTerm 4 p) +
        (q7DetTerm n 5 p - q7WheelTerm 5 p) + (q7DetTerm n 6 p - q7WheelTerm 6 p)) (S₂ - T₇)
    have a5 := abs_add_le
      ((q7DetTerm n 1 p - q7WheelTerm 1 p) + (q7DetTerm n 2 p - q7WheelTerm 2 p) +
        (q7DetTerm n 3 p - q7WheelTerm 3 p) + (q7DetTerm n 4 p - q7WheelTerm 4 p) +
        (q7DetTerm n 5 p - q7WheelTerm 5 p)) (q7DetTerm n 6 p - q7WheelTerm 6 p)
    have a4 := abs_add_le
      ((q7DetTerm n 1 p - q7WheelTerm 1 p) + (q7DetTerm n 2 p - q7WheelTerm 2 p) +
        (q7DetTerm n 3 p - q7WheelTerm 3 p) + (q7DetTerm n 4 p - q7WheelTerm 4 p))
      (q7DetTerm n 5 p - q7WheelTerm 5 p)
    have a3 := abs_add_le
      ((q7DetTerm n 1 p - q7WheelTerm 1 p) + (q7DetTerm n 2 p - q7WheelTerm 2 p) +
        (q7DetTerm n 3 p - q7WheelTerm 3 p)) (q7DetTerm n 4 p - q7WheelTerm 4 p)
    have a2 := abs_add_le
      ((q7DetTerm n 1 p - q7WheelTerm 1 p) + (q7DetTerm n 2 p - q7WheelTerm 2 p))
      (q7DetTerm n 3 p - q7WheelTerm 3 p)
    have a1 := abs_add_le (q7DetTerm n 1 p - q7WheelTerm 1 p) (q7DetTerm n 2 p - q7WheelTerm 2 p)
    linarith
  have heval : evalTermList q7ErrorTerms p =
      (3 / 100000 : ℝ) * p * (1 - p) ^ 3 +
      (2 * (3 / 100000 : ℝ) * p ^ 2 * (1 - p) ^ 4 +
        (381970 / 1000000 : ℝ) ^ 2 * p ^ 3 * (1 - p) ^ 4) +
      (3 * (3 / 100000 : ℝ) * p ^ 3 * (1 - p) ^ 6 +
        2 * (381970 / 1000000 : ℝ) ^ 2 * p ^ 4 * (1 - p) ^ 5) +
      (4 * (3 / 100000 : ℝ) * p ^ 4 * (1 - p) ^ 7 +
        (5 * (381970 / 1000000 : ℝ) ^ 2 - 381965 / 1000000) * p ^ 5 * (1 - p) ^ 6) +
      (5 * (3 / 100000 : ℝ) * p ^ 5 * (1 - p) ^ 7 +
        10 * (381970 / 1000000 : ℝ) ^ 2 * p ^ 6 * (1 - p) ^ 7) +
      p ^ 5 * (1 - p) ^ 8 +
      (4 / 3 : ℝ) * p ^ 6 * (1 - p) ^ 9 +
      (5 / 16777216 : ℝ) := by
    simp only [evalTermList, q7ErrorTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, pow_zero, pow_one, one_mul, mul_one, add_zero]
    ring
  rw [heval]
  linarith

private lemma integral_q7ErrorTerms_lt :
    ∫ p in (0 : ℝ)..1, evalTermList q7ErrorTerms p < 1 / 1000 := by
  rw [integral_evalTermList]
  norm_num [q7ErrorTerms, Nat.factorial]

private lemma wheelIntegrand_q7_continuousOn :
    ContinuousOn (fun p : ℝ ↦ wheelIntegrand (1 / growthRate 7) p) (Set.uIcc 0 1) := by
  have ha0 : 0 ≤ 1 / growthRate 7 := by linarith [inv_growthRate_seven_bounds.1]
  have hfun : (fun p : ℝ ↦ wheelIntegrand (1 / growthRate 7) p) =
      fun p : ℝ ↦ (1 - p) ^ 3 * (1 - (1 / growthRate 7) * p) /
        (1 - p * (1 - p) * (1 - (1 / growthRate 7) * p)) :=
    funext (wheelIntegrand_apply _)
  rw [hfun]
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hp
  have hqp : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  have h1ap : 1 - (1 / growthRate 7) * p ≤ 1 := by nlinarith [hp.1]
  have hprod : p * (1 - p) * (1 - (1 / growthRate 7) * p) ≤ 1 / 4 := by
    calc p * (1 - p) * (1 - (1 / growthRate 7) * p) ≤ p * (1 - p) * 1 :=
          mul_le_mul_of_nonneg_left h1ap (mul_nonneg hp.1 h1p0)
      _ = p * (1 - p) := mul_one _
      _ ≤ 1 / 4 := hqp
  linarith

private lemma detWheel_q7_continuous (n : ℕ) :
    Continuous (fun p : ℝ ↦
      detWheelExpectedComponents p (ringWord 7 (n + 2)) / (ringCount 7 (n + 2) : ℝ)) := by
  have hfun : (fun p : ℝ ↦
      detWheelExpectedComponents p (ringWord 7 (n + 2)) / (ringCount 7 (n + 2) : ℝ)) =
      fun p : ℝ ↦ ((∑ i ∈ Finset.range (ringWord 7 (n + 2)).length,
        ∑ k ∈ Finset.Icc 1 ((ringWord 7 (n + 2)).length - 1),
          (1 - p) ^ 2 * p ^ (k - 1) *
            (1 - p) ^ (k + cycVCount (ringWord 7 (n + 2)) i k)) +
        ((ringWord 7 (n + 2)).length : ℝ) * (1 - p) * p ^ ((ringWord 7 (n + 2)).length - 1) *
          (1 - p) ^ ((ringWord 7 (n + 2)).length + (ringWord 7 (n + 2)).count .vType) +
        p ^ (ringWord 7 (n + 2)).length *
          (1 - p) ^ ((ringWord 7 (n + 2)).length + (ringWord 7 (n + 2)).count .vType)) /
        (ringCount 7 (n + 2) : ℝ) :=
    funext fun p ↦ by rw [detWheelExpectedComponents_apply]
  rw [hfun]
  fun_prop

/-- Sharp $L^1([0,1])$ approximation bound at $q = 7$ (`\label{sec:bulk}`, line 185): for all
$n \ge 4$ (rings of length $r_{n+2} \ge r_6 = 1008$), the $L^1([0,1])$ error between the
deterministic `ringWord 7 (n + 2)` expectation and the independent-type integrand
`wheelIntegrand (1 / growthRate 7)` is strictly less than $10^{-3}$. -/
theorem detWheel_ringWord_q7_L1_sub_wheelIntegrand_lt {n : ℕ} (hn : 4 ≤ n) :
    ∫ p in (0 : ℝ)..1,
      |detWheelExpectedComponents p (ringWord 7 (n + 2)) / (ringCount 7 (n + 2) : ℝ) -
        wheelIntegrand (1 / growthRate 7) p| < 1 / 1000 := by
  have hlhs_int : IntervalIntegrable (fun p : ℝ ↦
      |detWheelExpectedComponents p (ringWord 7 (n + 2)) / (ringCount 7 (n + 2) : ℝ) -
        wheelIntegrand (1 / growthRate 7) p|) volume 0 1 :=
    (((detWheel_q7_continuous n).continuousOn.sub
      wheelIntegrand_q7_continuousOn).abs).intervalIntegrable
  have hrhs_int : IntervalIntegrable (evalTermList q7ErrorTerms) volume 0 1 :=
    (continuous_evalTermList q7ErrorTerms).intervalIntegrable 0 1
  have hmono : (∫ p in (0 : ℝ)..1,
      |detWheelExpectedComponents p (ringWord 7 (n + 2)) / (ringCount 7 (n + 2) : ℝ) -
        wheelIntegrand (1 / growthRate 7) p|) ≤
      ∫ p in (0 : ℝ)..1, evalTermList q7ErrorTerms p :=
    intervalIntegral.integral_mono_on zero_le_one hlhs_int hrhs_int fun _ hp ↦
      detWheel_q7_pointwise_le hn hp.1 hp.2
  exact hmono.trans_lt integral_q7ErrorTerms_lt

/-- Main Section 4.3 arrangement bound at $q = 7$ (`\label{sec:bulk}`, line 185): replacing the
independent vertex-type assumption by the true deterministic substitution word `ringWord 7 (n + 2)`
changes the integrated wheel component density by less than $10^{-3}$ for every $n \ge 4$. -/
theorem detWheel_ringWord_q7_sub_muWheel_lt {n : ℕ} (hn : 4 ≤ n) :
    |(∫ p in (0 : ℝ)..1,
        detWheelExpectedComponents p (ringWord 7 (n + 2)) / (ringCount 7 (n + 2) : ℝ)) -
      muWheel (1 / growthRate 7)| < 1 / 1000 := by
  rw [muWheel_apply]
  have hdet_int : IntervalIntegrable (fun p : ℝ ↦
      detWheelExpectedComponents p (ringWord 7 (n + 2)) / (ringCount 7 (n + 2) : ℝ))
      volume 0 1 :=
    (detWheel_q7_continuous n).intervalIntegrable 0 1
  have hwhl_int : IntervalIntegrable (wheelIntegrand (1 / growthRate 7)) volume 0 1 :=
    wheelIntegrand_q7_continuousOn.intervalIntegrable
  rw [← intervalIntegral.integral_sub hdet_int hwhl_int]
  have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (a := (0 : ℝ)) (b := 1)
    (f := fun p : ℝ ↦ detWheelExpectedComponents p (ringWord 7 (n + 2)) /
      (ringCount 7 (n + 2) : ℝ) - wheelIntegrand (1 / growthRate 7) p) zero_le_one
  exact habs.trans_lt (detWheel_ringWord_q7_L1_sub_wheelIntegrand_lt hn)

end Papers.arxiv_2609_30347
