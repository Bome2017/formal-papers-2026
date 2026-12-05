module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Jerrum, "The antiferromagnetic Ising
   model beyond line graphs", arXiv:2602.14915, https://arxiv.org/abs/2602.14915. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary binomial-entropy, Bonferroni, and permutation-counting lemmas

Shared elementary combinatorial tools used both for cubic bipartite magnifiers (Section 4,
Bassalygo's lemma) and for the constant-degree bipartite amplifiers in the cubic MaxCut
hardness reduction (Lemma 1).
-/

public section

open scoped BigOperators
open Finset

namespace Papers.arxiv_2602_14915

/-- Natural-logarithm binary entropy `H(x) = -x ln x - (1 - x) ln (1 - x)`. -/
@[expose] noncomputable def binEnt (x : ℝ) : ℝ :=
  -x * Real.log x - (1 - x) * Real.log (1 - x)

theorem binEnt_eq (x : ℝ) : binEnt x = -x * Real.log x - (1 - x) * Real.log (1 - x) :=
  rfl

theorem binEnt_zero : binEnt 0 = 0 := by simp [binEnt]

theorem binEnt_one : binEnt 1 = 0 := by simp [binEnt]

theorem binEnt_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ binEnt x := by
  unfold binEnt
  have h1 : x * Real.log x ≤ 0 := by
    rcases eq_or_lt_of_le hx0 with rfl | hpos
    · simp
    · exact mul_nonpos_of_nonneg_of_nonpos hx0 (Real.log_nonpos hpos.le hx1)
  have h2 : (1 - x) * Real.log (1 - x) ≤ 0 := by
    rcases eq_or_lt_of_le (sub_nonneg.2 hx1) with h0 | hpos
    · rw [← h0]; simp
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hx1)
        (Real.log_nonpos hpos.le (by linarith))
  linarith

theorem continuous_binEnt : Continuous binEnt := by
  unfold binEnt
  have h1 : Continuous (fun x : ℝ => -x * Real.log x) := by
    have : (fun x : ℝ => -x * Real.log x) = fun x => -(x * Real.log x) := by ext x; ring
    rw [this]; exact Real.continuous_mul_log.neg
  have h2 : Continuous (fun x : ℝ => (1 - x) * Real.log (1 - x)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  exact h1.sub h2

theorem hasDerivAt_binEnt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt binEnt (Real.log (1 - x) - Real.log x) x := by
  have h1 : HasDerivAt (fun t : ℝ => -t * Real.log t) (-Real.log x - 1) x := by
    have hlog := Real.hasDerivAt_log hx0.ne'
    have hneg : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
    have hmul := hneg.mul hlog
    convert hmul using 1
    field_simp [hx0.ne']
    ring
  have h1x : 0 < 1 - x := sub_pos.2 hx1
  have h2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t)) (-Real.log (1 - x) - 1) x := by
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - x)⁻¹ * -1) x :=
      (Real.hasDerivAt_log h1x.ne').comp x hsub
    have hmul := hsub.mul hlog
    convert hmul using 1
    field_simp [h1x.ne']
    ring
  have hdiff : HasDerivAt (fun t : ℝ => -t * Real.log t - (1 - t) * Real.log (1 - t))
      ((-Real.log x - 1) - (-Real.log (1 - x) - 1)) x := h1.sub h2
  unfold binEnt
  convert hdiff using 1
  ring

/-- Elementary binomial-theorem upper bound:
`C(n, k) ≤ exp(n * binEnt (k / n))` for all `0 ≤ k ≤ n` (`n ≥ 1`). -/
theorem choose_le_exp_binEnt {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    (Nat.choose n k : ℝ) ≤ Real.exp ((n : ℝ) * binEnt ((k : ℝ) / n)) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk0
  · simp [binEnt_zero]
  rcases eq_or_lt_of_le hk with rfl | hkn
  · rw [Nat.choose_self, div_self hnR.ne', binEnt_one]; simp
  set p : ℝ := (k : ℝ) / n
  have hp0 : 0 < p := div_pos (Nat.cast_pos.2 hk0) hnR
  have hp1 : p < 1 := (div_lt_one hnR).2 (Nat.cast_lt.2 hkn)
  have h1p0 : 0 < 1 - p := sub_pos.2 hp1
  have hterm : (Nat.choose n k : ℝ) * (p ^ k * (1 - p) ^ (n - k)) ≤ 1 := by
    have hsum : ∑ m ∈ Finset.range (n + 1),
        p ^ m * (1 - p) ^ (n - m) * (Nat.choose n m : ℝ) = 1 := by
      rw [← add_pow]; simp
    have hle := Finset.single_le_sum
      (f := fun m => p ^ m * (1 - p) ^ (n - m) * (Nat.choose n m : ℝ))
      (fun m _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    linarith [hsum, hle]
  have hexp : Real.exp ((n : ℝ) * binEnt p) = (p ^ k * (1 - p) ^ (n - k))⁻¹ := by
    have hk_eq : (n : ℝ) * p = k := by simp [p, mul_div_cancel₀ _ hnR.ne']
    have hnk_eq : (n : ℝ) * (1 - p) = (n - k : ℕ) := by
      rw [Nat.cast_sub hk]; linarith
    rw [binEnt, mul_sub, show (n : ℝ) * (-p * Real.log p) = -((n : ℝ) * p * Real.log p) by ring,
      show (n : ℝ) * ((1 - p) * Real.log (1 - p)) = (n : ℝ) * (1 - p) * Real.log (1 - p) by ring,
      hk_eq, hnk_eq, sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_neg,
      ← Real.log_pow, ← Real.log_pow, Real.exp_log (pow_pos hp0 _),
      Real.exp_log (pow_pos h1p0 _), mul_inv]
  rw [hexp, ← one_div, le_div_iff₀ (by positivity)]
  exact hterm

/-- Elementary binomial-theorem lower bound:
`exp(n * binEnt (k / n)) ≤ (n + 1) * C(n, k)` for all `0 ≤ k ≤ n` (`n ≥ 1`). -/
theorem exp_binEnt_le_choose {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    Real.exp ((n : ℝ) * binEnt ((k : ℝ) / n)) ≤ (n + 1 : ℝ) * (Nat.choose n k : ℝ) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk0
  · simp [binEnt_zero]
  rcases eq_or_lt_of_le hk with rfl | hkn
  · rw [Nat.choose_self, div_self hnR.ne', binEnt_one]; simp
  set p : ℝ := (k : ℝ) / n
  have hp0 : 0 < p := div_pos (Nat.cast_pos.2 hk0) hnR
  have hp1 : p < 1 := (div_lt_one hnR).2 (Nat.cast_lt.2 hkn)
  have h1p0 : 0 < 1 - p := sub_pos.2 hp1
  let T : ℕ → ℝ := fun m => (Nat.choose n m : ℝ) * p ^ m * (1 - p) ^ (n - m)
  have hstep_up : ∀ m < k, T m ≤ T (m + 1) := by
    intro m hm
    have hmn : m < n := hm.trans hkn
    have hch : (Nat.choose n (m + 1) : ℝ) * (m + 1 : ℝ) = (Nat.choose n m : ℝ) * (n - m : ℝ) := by
      have := Nat.choose_succ_right_eq n m
      have hcast : ((Nat.choose n (m + 1) * (m + 1) : ℕ) : ℝ) =
          ((Nat.choose n m * (n - m) : ℕ) : ℝ) := by exact_mod_cast this
      simpa [Nat.cast_sub hmn.le] using hcast
    have hsub : n - m = (n - (m + 1)) + 1 := by omega
    have hratio : (m + 1 : ℝ) * (1 - p) ≤ (n - m : ℝ) * p := by
      have : (n : ℝ) * ((m + 1 : ℝ) * (1 - p)) ≤ (n : ℝ) * ((n - m : ℝ) * p) := by
        have hnp : (n : ℝ) * p = k := by simp [p, mul_div_cancel₀ _ hnR.ne']
        have h1 : (n : ℝ) * ((m + 1 : ℝ) * (1 - p)) = (m + 1 : ℝ) * (n - k : ℝ) := by
          nlinarith [hnp]
        have h2 : (n : ℝ) * ((n - m : ℝ) * p) = (n - m : ℝ) * (k : ℝ) := by
          nlinarith [hnp]
        rw [h1, h2]
        have hmk : (m + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm
        nlinarith [show (0 : ℝ) ≤ n - k by linarith [show (k : ℝ) ≤ n by exact_mod_cast hk]]
      exact le_of_mul_le_mul_left this hnR
    have hTm : T m * (m + 1 : ℝ) =
        (Nat.choose n m : ℝ) * p ^ m * (1 - p) ^ (n - (m + 1)) * ((m + 1 : ℝ) * (1 - p)) := by
      simp only [T, hsub, pow_succ]; ring
    have hTm1 : T (m + 1) * (m + 1 : ℝ) =
        (Nat.choose n m : ℝ) * p ^ m * (1 - p) ^ (n - (m + 1)) * ((n - m : ℝ) * p) := by
      simp only [T, pow_succ]
      calc (Nat.choose n (m + 1) : ℝ) * (p ^ m * p) * (1 - p) ^ (n - (m + 1)) * (m + 1 : ℝ)
          = ((Nat.choose n (m + 1) : ℝ) * (m + 1 : ℝ)) * (p ^ m * p * (1 - p) ^ (n - (m + 1))) := by
            ring
        _ = ((Nat.choose n m : ℝ) * (n - m : ℝ)) * (p ^ m * p * (1 - p) ^ (n - (m + 1))) := by
            rw [hch]
        _ = _ := by ring
    have hmul : T m * (m + 1 : ℝ) ≤ T (m + 1) * (m + 1 : ℝ) := by
      rw [hTm, hTm1]
      exact mul_le_mul_of_nonneg_left hratio (by positivity)
    exact le_of_mul_le_mul_right hmul (by positivity)
  have hstep_dn : ∀ m, k ≤ m → m < n → T (m + 1) ≤ T m := by
    intro m hm hmn
    have hch : (Nat.choose n (m + 1) : ℝ) * (m + 1 : ℝ) = (Nat.choose n m : ℝ) * (n - m : ℝ) := by
      have := Nat.choose_succ_right_eq n m
      have hcast : ((Nat.choose n (m + 1) * (m + 1) : ℕ) : ℝ) =
          ((Nat.choose n m * (n - m) : ℕ) : ℝ) := by exact_mod_cast this
      simpa [Nat.cast_sub hmn.le] using hcast
    have hsub : n - m = (n - (m + 1)) + 1 := by omega
    have hratio : (n - m : ℝ) * p ≤ (m + 1 : ℝ) * (1 - p) := by
      have : (n : ℝ) * ((n - m : ℝ) * p) ≤ (n : ℝ) * ((m + 1 : ℝ) * (1 - p)) := by
        have hnp : (n : ℝ) * p = k := by simp [p, mul_div_cancel₀ _ hnR.ne']
        have h1 : (n : ℝ) * ((m + 1 : ℝ) * (1 - p)) = (m + 1 : ℝ) * (n - k : ℝ) := by
          nlinarith [hnp]
        have h2 : (n : ℝ) * ((n - m : ℝ) * p) = (n - m : ℝ) * (k : ℝ) := by
          nlinarith [hnp]
        rw [h1, h2]
        have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        nlinarith
      exact le_of_mul_le_mul_left this hnR
    have hTm : T m * (m + 1 : ℝ) =
        (Nat.choose n m : ℝ) * p ^ m * (1 - p) ^ (n - (m + 1)) * ((m + 1 : ℝ) * (1 - p)) := by
      simp only [T, hsub, pow_succ]; ring
    have hTm1 : T (m + 1) * (m + 1 : ℝ) =
        (Nat.choose n m : ℝ) * p ^ m * (1 - p) ^ (n - (m + 1)) * ((n - m : ℝ) * p) := by
      simp only [T, pow_succ]
      calc (Nat.choose n (m + 1) : ℝ) * (p ^ m * p) * (1 - p) ^ (n - (m + 1)) * (m + 1 : ℝ)
          = ((Nat.choose n (m + 1) : ℝ) * (m + 1 : ℝ)) * (p ^ m * p * (1 - p) ^ (n - (m + 1))) := by
            ring
        _ = ((Nat.choose n m : ℝ) * (n - m : ℝ)) * (p ^ m * p * (1 - p) ^ (n - (m + 1))) := by
            rw [hch]
        _ = _ := by ring
    have hmul : T (m + 1) * (m + 1 : ℝ) ≤ T m * (m + 1 : ℝ) := by
      rw [hTm, hTm1]
      exact mul_le_mul_of_nonneg_left hratio (by positivity)
    exact le_of_mul_le_mul_right hmul (by positivity)
  have hmax : ∀ m ≤ n, T m ≤ T k := by
    intro m hmn
    rcases le_total m k with hmk | hkm
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmk
      induction d generalizing m with
      | zero => rw [Nat.add_zero] at hd; rw [hd]
      | succ d ih =>
        have hm1 : m + 1 ≤ k := by omega
        exact (hstep_up m (by omega)).trans (ih (m + 1) (by omega) hm1 (by omega))
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkm
      induction d generalizing m with
      | zero => rw [Nat.add_zero] at hd; rw [hd]
      | succ d ih =>
        have hlt : k + d < n := by omega
        rw [hd, ← Nat.add_assoc]
        exact (hstep_dn (k + d) (by omega) hlt).trans (ih (k + d) (by omega) (by omega) rfl)
  have hsum : (1 : ℝ) ≤ (n + 1 : ℝ) * T k := by
    calc (1 : ℝ) = ∑ m ∈ Finset.range (n + 1), T m := by
          have : ∑ m ∈ Finset.range (n + 1),
              p ^ m * (1 - p) ^ (n - m) * (Nat.choose n m : ℝ) = 1 := by
            rw [← add_pow]; simp
          rw [← this]
          exact Finset.sum_congr rfl fun m _ => by simp only [T]; ring
      _ ≤ ∑ _m ∈ Finset.range (n + 1), T k :=
          Finset.sum_le_sum fun m hm => hmax m (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))
      _ = (n + 1 : ℝ) * T k := by simp
  have hexp : Real.exp ((n : ℝ) * binEnt p) = (p ^ k * (1 - p) ^ (n - k))⁻¹ := by
    have hk_eq : (n : ℝ) * p = k := by simp [p, mul_div_cancel₀ _ hnR.ne']
    have hnk_eq : (n : ℝ) * (1 - p) = (n - k : ℕ) := by
      rw [Nat.cast_sub hk]; linarith
    rw [binEnt, mul_sub, show (n : ℝ) * (-p * Real.log p) = -((n : ℝ) * p * Real.log p) by ring,
      show (n : ℝ) * ((1 - p) * Real.log (1 - p)) = (n : ℝ) * (1 - p) * Real.log (1 - p) by ring,
      hk_eq, hnk_eq, sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_neg,
      ← Real.log_pow, ← Real.log_pow, Real.exp_log (pow_pos hp0 _),
      Real.exp_log (pow_pos h1p0 _), mul_inv]
  rw [hexp, inv_le_iff_one_le_mul₀ (by positivity)]
  have : (n + 1 : ℝ) * (Nat.choose n k : ℝ) * (p ^ k * (1 - p) ^ (n - k)) =
      (n + 1 : ℝ) * T k := by simp only [T]; ring
  linarith

/-- Integer Bonferroni lower bound at order 3:
`1_{m=0} ≥ 1 - C(m, 1) + C(m, 2) - C(m, 3)` for every `m : ℕ`. -/
theorem bonferroni3_int (m : ℕ) :
    (1 : ℤ) - (Nat.choose m 1 : ℤ) + (Nat.choose m 2 : ℤ) - (Nat.choose m 3 : ℤ) ≤
      if m = 0 then 1 else 0 := by
  cases m with
  | zero => decide
  | succ r =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have htel : ∀ k : ℕ,
        (1 : ℤ) - (Nat.choose (k + 1) 1 : ℤ) + (Nat.choose (k + 1) 2 : ℤ) -
          (Nat.choose (k + 1) 3 : ℤ) = -(Nat.choose k 3 : ℤ) := by
      intro k
      induction k with
      | zero => decide
      | succ k ihk =>
        have c (j : ℕ) : (Nat.choose (k + 2) (j + 1) : ℤ) =
            (Nat.choose (k + 1) j : ℤ) + (Nat.choose (k + 1) (j + 1) : ℤ) := by
          exact_mod_cast Nat.choose_succ_succ (k + 1) j
        have c0 : (Nat.choose (k + 1) 0 : ℤ) = 1 := by simp
        have c' (j : ℕ) : (Nat.choose (k + 1) (j + 1) : ℤ) =
            (Nat.choose k j : ℤ) + (Nat.choose k (j + 1) : ℤ) := by
          exact_mod_cast Nat.choose_succ_succ k j
        linarith [c 0, c 1, c 2, c' 0, c' 1, c' 2, c0]
    rw [htel r]
    exact neg_nonpos.2 (Nat.cast_nonneg _)

/-- Integer Bonferroni lower bound at order 5:
`1_{m=0} ≥ 1 - C(m, 1) + C(m, 2) - C(m, 3) + C(m, 4) - C(m, 5)` for every `m : ℕ`. -/
theorem bonferroni5_int (m : ℕ) :
    (1 : ℤ) - (Nat.choose m 1 : ℤ) + (Nat.choose m 2 : ℤ) - (Nat.choose m 3 : ℤ) +
        (Nat.choose m 4 : ℤ) - (Nat.choose m 5 : ℤ) ≤
      if m = 0 then 1 else 0 := by
  cases m with
  | zero => decide
  | succ r =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have htel : ∀ k : ℕ,
        (1 : ℤ) - (Nat.choose (k + 1) 1 : ℤ) + (Nat.choose (k + 1) 2 : ℤ) -
          (Nat.choose (k + 1) 3 : ℤ) + (Nat.choose (k + 1) 4 : ℤ) -
          (Nat.choose (k + 1) 5 : ℤ) = -(Nat.choose k 5 : ℤ) := by
      intro k
      induction k with
      | zero => decide
      | succ k ihk =>
        have c (j : ℕ) : (Nat.choose (k + 2) (j + 1) : ℤ) =
            (Nat.choose (k + 1) j : ℤ) + (Nat.choose (k + 1) (j + 1) : ℤ) := by
          exact_mod_cast Nat.choose_succ_succ (k + 1) j
        have c0 : (Nat.choose (k + 1) 0 : ℤ) = 1 := by simp
        have c' (j : ℕ) : (Nat.choose (k + 1) (j + 1) : ℤ) =
            (Nat.choose k j : ℤ) + (Nat.choose k (j + 1) : ℤ) := by
          exact_mod_cast Nat.choose_succ_succ k j
        linarith [c 0, c 1, c 2, c 3, c 4, c' 0, c' 1, c' 2, c' 3, c' 4, c0]
    rw [htel r]
    exact neg_nonpos.2 (Nat.cast_nonneg _)

/-- Double-counting identity: for any predicate `P : α → Fin n → Prop`,
`∑ a, C(#{i | P a i}, k) = ∑_{I : |I| = k} #{a | ∀ i ∈ I, P a i}`. -/
theorem sum_choose_filter_eq {α : Type*} [Fintype α] {n : ℕ}
    (P : α → Fin n → Prop) [∀ a i, Decidable (P a i)] (k : ℕ) :
    ∑ a : α, Nat.choose (Finset.univ.filter fun i : Fin n => P a i).card k =
      ∑ I ∈ Finset.univ.powersetCard k,
        (Finset.univ.filter fun a : α => ∀ i ∈ I, P a i).card := by
  classical
  have hlhs : ∀ a : α,
      Nat.choose (Finset.univ.filter fun i : Fin n => P a i).card k =
        ∑ I ∈ Finset.univ.powersetCard k, if (∀ i ∈ I, P a i) then 1 else 0 := by
    intro a
    rw [← Finset.card_powersetCard, ← Finset.card_filter]
    congr 1; ext I
    simp only [Finset.mem_powersetCard, Finset.mem_filter]
    constructor
    · rintro ⟨hsub, hcard⟩
      exact ⟨⟨Finset.subset_univ I, hcard⟩, fun i hi => (Finset.mem_filter.1 (hsub hi)).2⟩
    · rintro ⟨⟨-, hcard⟩, hall⟩
      exact ⟨fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, hall i hi⟩, hcard⟩
  simp_rw [hlhs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.card_filter]

/-- Number of permutations of `Fin n` matching a given injective map on a subset `I` of size `k`
is `(n - k)!`. -/
theorem card_perm_agreeOn {n : ℕ} (I : Finset (Fin n)) (f : Fin n → Fin n)
    (hinj : Set.InjOn f I) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ i ∈ I, π i = f i).card =
      Nat.factorial (n - I.card) := by
  classical
  let J : Finset (Fin n) := I.image f
  have hcard : Fintype.card {x : Fin n // x ∉ I} = Fintype.card {y : Fin n // y ∉ J} := by
    have hI : Fintype.card {x : Fin n // x ∉ I} = n - I.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    have hJ : Fintype.card {y : Fin n // y ∉ J} = n - J.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    rw [hI, hJ, Finset.card_image_of_injOn hinj]
  let eC : {x : Fin n // x ∉ I} ≃ {y : Fin n // y ∉ J} := Fintype.equivOfCardEq hcard
  have hfac : Nat.factorial (n - I.card) = Fintype.card (Equiv.Perm {x : Fin n // x ∉ I}) := by
    rw [Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  rw [hfac, ← Finset.card_univ]
  symm
  let build : Equiv.Perm {x : Fin n // x ∉ I} → Equiv.Perm (Fin n) := fun σ =>
    let toF : Fin n → Fin n := fun x =>
      if hx : x ∈ I then f x else (eC (σ ⟨x, hx⟩)).1
    have htoF_inj : Function.Injective toF := by
      intro x₁ x₂ h
      by_cases hx₁ : x₁ ∈ I <;> by_cases hx₂ : x₂ ∈ I
      · simp only [toF, hx₁, hx₂, ↓reduceDIte] at h
        exact hinj hx₁ hx₂ h
      · simp only [toF, hx₁, hx₂, ↓reduceDIte] at h
        exact absurd (h ▸ Finset.mem_image_of_mem f hx₁) (eC (σ ⟨x₂, hx₂⟩)).2
      · simp only [toF, hx₁, hx₂, ↓reduceDIte] at h
        exact absurd (h.symm ▸ Finset.mem_image_of_mem f hx₂) (eC (σ ⟨x₁, hx₁⟩)).2
      · simp only [toF, hx₁, hx₂, ↓reduceDIte] at h
        have h' := σ.injective (eC.injective (Subtype.ext h))
        exact congrArg Subtype.val h'
    Equiv.ofBijective toF (Finite.injective_iff_bijective.1 htoF_inj)
  refine Finset.card_bij (fun σ _ => build σ) ?_ ?_ ?_
  · intro σ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi
    simp [build, hi]
  · intro σ₁ _ σ₂ _ h
    ext ⟨x, hx⟩
    have hx' := congrArg (fun π : Equiv.Perm (Fin n) => π x) h
    simp only [build, Equiv.ofBijective_apply, hx, ↓reduceDIte] at hx'
    exact congrArg (fun y : {y : Fin n // y ∉ I} => y.1.1) (eC.injective (Subtype.ext hx'))
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    have hmem : ∀ x : {x : Fin n // x ∉ I}, π x.1 ∉ J := by
      rintro ⟨x, hx⟩ hJ
      obtain ⟨i, hi, heq⟩ := Finset.mem_image.1 hJ
      rw [← hπ i hi] at heq
      have hix : i = x := π.injective heq
      exact hx (hix ▸ hi)
    let g : {x : Fin n // x ∉ I} → {x : Fin n // x ∉ I} := fun x =>
      eC.symm ⟨π x.1, hmem x⟩
    have hginj : Function.Injective g := by
      intro x₁ x₂ h
      have h1 := congrArg Subtype.val (eC.symm.injective h)
      exact Subtype.ext (π.injective h1)
    let σ : Equiv.Perm {x : Fin n // x ∉ I} :=
      Equiv.ofBijective g (Finite.injective_iff_bijective.1 hginj)
    refine ⟨σ, Finset.mem_univ _, ?_⟩
    ext x
    by_cases hx : x ∈ I
    · simp [build, hx, hπ x hx]
    · simp [build, hx, σ, g]

/-- Exact formula: `#{π : Perm (Fin n) | A.image π ⊆ B} * C(n, |A|) = C(|B|, |A|) * n!`. -/
theorem card_perm_image_subset {n : ℕ} (A B : Finset (Fin n)) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) => A.image π ⊆ B).card *
      Nat.choose n A.card = Nat.choose B.card A.card * Nat.factorial n := by
  classical
  have hpart : (Finset.univ.filter fun π : Equiv.Perm (Fin n) => A.image π ⊆ B) =
      (B.powersetCard A.card).biUnion fun C =>
        Finset.univ.filter fun π : Equiv.Perm (Fin n) => A.image π = C := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard]
    constructor
    · intro hsub
      exact ⟨A.image π, ⟨hsub, Finset.card_image_of_injective A π.injective⟩, rfl⟩
    · rintro ⟨C, ⟨hCB, -⟩, rfl⟩; exact hCB
  have hfib : ∀ C ∈ B.powersetCard A.card,
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) => A.image π = C).card =
        Nat.factorial A.card * Nat.factorial (n - A.card) := by
    intro C hC
    have hCcard : C.card = A.card := (Finset.mem_powersetCard.1 hC).2
    have hA_eq : Fintype.card {x : Fin n // x ∈ A} = Fintype.card {y : Fin n // y ∈ C} := by
      simp [hCcard]
    have hAc_eq : Fintype.card {x : Fin n // x ∉ A} = Fintype.card {y : Fin n // y ∉ C} := by
      simp [Fintype.card_subtype_compl, hCcard]
    let eA : {x : Fin n // x ∈ A} ≃ {y : Fin n // y ∈ C} := Fintype.equivOfCardEq hA_eq
    let eAc : {x : Fin n // x ∉ A} ≃ {y : Fin n // y ∉ C} := Fintype.equivOfCardEq hAc_eq
    have hfac : Nat.factorial A.card * Nat.factorial (n - A.card) =
        Fintype.card (Equiv.Perm {x : Fin n // x ∈ A} × Equiv.Perm {x : Fin n // x ∉ A}) := by
      rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_coe,
        Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    rw [hfac, ← Finset.card_univ]
    symm
    let build : Equiv.Perm {x : Fin n // x ∈ A} × Equiv.Perm {x : Fin n // x ∉ A} →
        Equiv.Perm (Fin n) := fun ⟨σ, τ⟩ =>
      let f : Fin n → Fin n := fun x =>
        if hx : x ∈ A then (eA (σ ⟨x, hx⟩)).1 else (eAc (τ ⟨x, hx⟩)).1
      have hfinj : Function.Injective f := by
        intro x₁ x₂ h
        by_cases hx₁ : x₁ ∈ A <;> by_cases hx₂ : x₂ ∈ A
        · simp only [f, hx₁, hx₂, ↓reduceDIte] at h
          exact congrArg Subtype.val (σ.injective (eA.injective (Subtype.ext h)))
        · simp only [f, hx₁, hx₂, ↓reduceDIte] at h
          exact absurd (h ▸ (eA (σ ⟨x₁, hx₁⟩)).2) (eAc (τ ⟨x₂, hx₂⟩)).2
        · simp only [f, hx₁, hx₂, ↓reduceDIte] at h
          exact absurd (h.symm ▸ (eA (σ ⟨x₂, hx₂⟩)).2) (eAc (τ ⟨x₁, hx₁⟩)).2
        · simp only [f, hx₁, hx₂, ↓reduceDIte] at h
          exact congrArg Subtype.val (τ.injective (eAc.injective (Subtype.ext h)))
      Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj)
    refine Finset.card_bij (fun p _ => build p) ?_ ?_ ?_
    · rintro ⟨σ, τ⟩ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      ext y
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        simp only [build, Equiv.ofBijective_apply, hx, ↓reduceDIte]
        exact (eA (σ ⟨x, hx⟩)).2
      · intro hy
        let pre := σ.symm (eA.symm ⟨y, hy⟩)
        refine ⟨pre.1, pre.2, ?_⟩
        simp [build, pre, pre.2]
    · rintro ⟨σ₁, τ₁⟩ _ ⟨σ₂, τ₂⟩ _ h
      have h1 : σ₁ = σ₂ := by
        ext ⟨x, hx⟩
        have hx' := congrArg (fun π : Equiv.Perm (Fin n) => π x) h
        simp only [build, Equiv.ofBijective_apply, hx, ↓reduceDIte] at hx'
        exact congrArg (fun y : {y : Fin n // y ∈ A} => y.1.1) (eA.injective (Subtype.ext hx'))
      have h2 : τ₁ = τ₂ := by
        ext ⟨x, hx⟩
        have hx' := congrArg (fun π : Equiv.Perm (Fin n) => π x) h
        simp only [build, Equiv.ofBijective_apply, hx, ↓reduceDIte] at hx'
        exact congrArg (fun y : {y : Fin n // y ∉ A} => y.1.1) (eAc.injective (Subtype.ext hx'))
      exact Prod.ext h1 h2
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      have hmemA : ∀ x : {x : Fin n // x ∈ A}, π x.1 ∈ C := fun x =>
        hπ ▸ Finset.mem_image_of_mem π x.2
      have hmemAc : ∀ x : {x : Fin n // x ∉ A}, π x.1 ∉ C := by
        intro x hC'
        rw [← hπ, Finset.mem_image] at hC'
        obtain ⟨a, ha, heq⟩ := hC'
        exact x.2 (π.injective heq ▸ ha)
      let σ : Equiv.Perm {x : Fin n // x ∈ A} :=
        Equiv.ofBijective (fun x => eA.symm ⟨π x.1, hmemA x⟩)
          (Finite.injective_iff_bijective.1 fun x₁ x₂ h =>
            Subtype.ext (π.injective (congrArg Subtype.val (eA.symm.injective h))))
      let τ : Equiv.Perm {x : Fin n // x ∉ A} :=
        Equiv.ofBijective (fun x => eAc.symm ⟨π x.1, hmemAc x⟩)
          (Finite.injective_iff_bijective.1 fun x₁ x₂ h =>
            Subtype.ext (π.injective (congrArg Subtype.val (eAc.symm.injective h))))
      refine ⟨(σ, τ), Finset.mem_univ _, ?_⟩
      ext x
      by_cases hx : x ∈ A
      · simp [build, hx, σ]
      · simp [build, hx, τ]
  rw [hpart, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
    have hAn : A.card ≤ n := (Finset.card_le_univ A).trans (by simp)
    calc Nat.choose B.card A.card * (Nat.factorial A.card * Nat.factorial (n - A.card)) *
            Nat.choose n A.card
        = Nat.choose B.card A.card *
            (Nat.choose n A.card * Nat.factorial A.card * Nat.factorial (n - A.card)) := by ring
      _ = Nat.choose B.card A.card * Nat.factorial n := by
          rw [Nat.choose_mul_factorial_mul_factorial hAn]
  · intro C₁ _ C₂ _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro π h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)

/-- Elementary binomial shift: `C(n, s + d) * s ^ d ≤ C(n, s) * n ^ d`. -/
theorem choose_add_mul_pow_le {n s : ℕ} (d : ℕ) :
    Nat.choose n (s + d) * s ^ d ≤ Nat.choose n s * n ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : Nat.choose n (s + d + 1) * (s + d + 1) = Nat.choose n (s + d) * (n - (s + d)) :=
      Nat.choose_succ_right_eq n (s + d)
    have h1 : Nat.choose n (s + d + 1) * s ≤ Nat.choose n (s + d) * n := by
      calc Nat.choose n (s + d + 1) * s
          ≤ Nat.choose n (s + d + 1) * (s + d + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = Nat.choose n (s + d) * (n - (s + d)) := hstep
        _ ≤ Nat.choose n (s + d) * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    calc Nat.choose n (s + (d + 1)) * s ^ (d + 1)
        = (Nat.choose n (s + d + 1) * s) * s ^ d := by
          rw [← Nat.add_assoc, pow_succ]; ring
      _ ≤ (Nat.choose n (s + d) * n) * s ^ d := Nat.mul_le_mul_right _ h1
      _ = (Nat.choose n (s + d) * s ^ d) * n := by ring
      _ ≤ (Nat.choose n s * n ^ d) * n := Nat.mul_le_mul_right _ ih
      _ = Nat.choose n s * n ^ (d + 1) := by rw [pow_succ]; ring

/-- Elementary lower bound: for `2 * s ≤ n`, `n ^ s ≤ C(n, s) * (2 * s) ^ s`. -/
theorem pow_le_choose_mul_two_mul_pow {n s : ℕ} (h2s : 2 * s ≤ n) :
    n ^ s ≤ Nat.choose n s * (2 * s) ^ s := by
  have hprod : (n - s) ^ s ≤ Nat.choose n s * Nat.factorial s := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    have hdesc : ∀ k ≤ s, (n - s) ^ k ≤ Nat.descFactorial n k := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.descFactorial_succ, pow_succ, mul_comm (n - k)]
        exact Nat.mul_le_mul (ih (by omega)) (by omega)
    exact hdesc s le_rfl
  have hfac : Nat.factorial s ≤ s ^ s := by
    have h : ∀ k ≤ s, Nat.factorial k ≤ s ^ k := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.factorial_succ, pow_succ, mul_comm (k + 1)]
        exact Nat.mul_le_mul (ih (by omega)) hk
    exact h s le_rfl
  calc n ^ s ≤ (2 * (n - s)) ^ s := Nat.pow_le_pow_left (by omega) s
    _ = 2 ^ s * (n - s) ^ s := by rw [mul_pow]
    _ ≤ 2 ^ s * (Nat.choose n s * Nat.factorial s) := Nat.mul_le_mul_left _ hprod
    _ ≤ 2 ^ s * (Nat.choose n s * s ^ s) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hfac)
    _ = Nat.choose n s * (2 * s) ^ s := by rw [mul_pow]; ring

/-! ### Counting collision-free permutation triples (Bonferroni up to `j = 5`) -/

/-- A triple `(π₁, π₂, π₃)` of permutations of `Fin n` is collision-free when the three images of
every `i` are pairwise distinct. -/
@[expose] def IsCollisionFree {n : ℕ} (π₁ π₂ π₃ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, π₁ i ≠ π₂ i ∧ π₁ i ≠ π₃ i ∧ π₂ i ≠ π₃ i

instance {n : ℕ} (π₁ π₂ π₃ : Equiv.Perm (Fin n)) : Decidable (IsCollisionFree π₁ π₂ π₃) := by
  unfold IsCollisionFree; infer_instance

/-- For fixed `I` of size `k`, at most `2 ^ k * (n - k)!` permutations `π₃` satisfy
`∀ i ∈ I, π₃ i = π₁ i ∨ π₃ i = π₂ i`. -/
private theorem card_perm_two_choices_le {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) (I : Finset (Fin n)) :
    (Finset.univ.filter fun π₃ : Equiv.Perm (Fin n) =>
      ∀ i ∈ I, π₃ i = π₁ i ∨ π₃ i = π₂ i).card ≤
      2 ^ I.card * Nat.factorial (n - I.card) := by
  classical
  let choices : Finset (I → Bool) := Finset.univ
  have hcov : (Finset.univ.filter fun π₃ : Equiv.Perm (Fin n) =>
      ∀ i ∈ I, π₃ i = π₁ i ∨ π₃ i = π₂ i) ⊆
      choices.biUnion fun c =>
        Finset.univ.filter fun π₃ : Equiv.Perm (Fin n) =>
          ∀ i (hi : i ∈ I), π₃ i = if c ⟨i, hi⟩ then π₁ i else π₂ i := by
    intro π₃ hπ₃
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ₃
    rw [Finset.mem_biUnion]
    refine ⟨fun i => decide (π₃ i.1 = π₁ i.1), Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi
    rcases hπ₃ i hi with h1 | h2
    · simp [h1]
    · by_cases h1 : π₃ i = π₁ i <;> simp [h1, h2]
  calc _ ≤ (choices.biUnion _).card := Finset.card_le_card hcov
    _ ≤ ∑ c ∈ choices, (Finset.univ.filter fun π₃ : Equiv.Perm (Fin n) =>
          ∀ i (hi : i ∈ I), π₃ i = if c ⟨i, hi⟩ then π₁ i else π₂ i).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ choices, Nat.factorial (n - I.card) := by
        refine Finset.sum_le_sum fun c _ => ?_
        let f : Fin n → Fin n := fun i =>
          if hi : i ∈ I then (if c ⟨i, hi⟩ then π₁ i else π₂ i) else i
        by_cases hinj : Set.InjOn f I
        · have heq : (Finset.univ.filter fun π₃ : Equiv.Perm (Fin n) =>
              ∀ i (hi : i ∈ I), π₃ i = if c ⟨i, hi⟩ then π₁ i else π₂ i) =
              Finset.univ.filter fun π₃ : Equiv.Perm (Fin n) => ∀ i ∈ I, π₃ i = f i := by
            ext π₃
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine forall₂_congr fun i hi => ?_
            simp [f, hi]
          rw [heq, card_perm_agreeOn I f hinj]
        · have hempty : (Finset.univ.filter fun π₃ : Equiv.Perm (Fin n) =>
              ∀ i (hi : i ∈ I), π₃ i = if c ⟨i, hi⟩ then π₁ i else π₂ i) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro π₃ hπ₃
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ₃
            apply hinj
            intro i hi j hj hfeq
            have hi' : i ∈ I := hi
            have hj' : j ∈ I := hj
            simp only [f, hi', hj', ↓reduceDIte] at hfeq
            rw [← hπ₃ i hi', ← hπ₃ j hj'] at hfeq
            exact π₃.injective hfeq
          rw [hempty, Finset.card_empty]
          exact Nat.zero_le _
    _ = 2 ^ I.card * Nat.factorial (n - I.card) := by
        simp [choices]

/-- When `∀ i, π₁ i ≠ π₂ i` and the 2-sets `{π₁ i, π₂ i}` (`i ∈ I`) are pairwise disjoint,
exactly `2 ^ |I| * (n - |I|)!` permutations `π₃` satisfy `∀ i ∈ I, π₃ i ∈ {π₁ i, π₂ i}`. -/
private theorem card_perm_two_choices_eq {n : ℕ} {π₁ π₂ : Equiv.Perm (Fin n)}
    (h12 : ∀ i, π₁ i ≠ π₂ i) {I : Finset (Fin n)}
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → π₁ i ≠ π₂ j) :
    (Finset.univ.filter fun π₃ : Equiv.Perm (Fin n) =>
      ∀ i ∈ I, π₃ i = π₁ i ∨ π₃ i = π₂ i).card =
      2 ^ I.card * Nat.factorial (n - I.card) := by
  classical
  let choices : Finset (I → Bool) := Finset.univ
  have hpart : (Finset.univ.filter fun π₃ : Equiv.Perm (Fin n) =>
      ∀ i ∈ I, π₃ i = π₁ i ∨ π₃ i = π₂ i) =
      choices.biUnion fun c =>
        Finset.univ.filter fun π₃ : Equiv.Perm (Fin n) =>
          ∀ i (hi : i ∈ I), π₃ i = if c ⟨i, hi⟩ then π₁ i else π₂ i := by
    ext π₃
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, choices]
    constructor
    · intro hπ₃
      refine ⟨fun i => decide (π₃ i.1 = π₁ i.1), fun i hi => ?_⟩
      rcases hπ₃ i hi with h1 | h2
      · simp [h1]
      · by_cases h1 : π₃ i = π₁ i <;> simp [h1, h2]
    · rintro ⟨c, hc⟩ i hi
      cases hci : c ⟨i, hi⟩
      · right; simpa [hci] using hc i hi
      · left; simpa [hci] using hc i hi
  rw [hpart, Finset.card_biUnion]
  · have hterm : ∀ c ∈ choices,
        (Finset.univ.filter fun π₃ : Equiv.Perm (Fin n) =>
          ∀ i (hi : i ∈ I), π₃ i = if c ⟨i, hi⟩ then π₁ i else π₂ i).card =
        Nat.factorial (n - I.card) := by
      intro c _
      let f : Fin n → Fin n := fun i =>
        if hi : i ∈ I then (if c ⟨i, hi⟩ then π₁ i else π₂ i) else i
      have hinj : Set.InjOn f I := by
        intro i hi j hj hfeq
        have hi' : i ∈ I := hi
        have hj' : j ∈ I := hj
        by_contra hne
        simp only [f, hi', hj', ↓reduceDIte] at hfeq
        cases hci : c ⟨i, hi'⟩ <;> cases hcj : c ⟨j, hj'⟩
        · simp only [hci, hcj, Bool.false_eq_true, ↓reduceIte] at hfeq
          exact hne (π₂.injective hfeq)
        · simp only [hci, hcj, Bool.false_eq_true, ↓reduceIte] at hfeq
          exact hdisj j hj' i hi' (Ne.symm hne) hfeq.symm
        · simp only [hci, hcj, Bool.false_eq_true, ↓reduceIte] at hfeq
          exact hdisj i hi' j hj' hne hfeq
        · simp only [hci, hcj, ↓reduceIte] at hfeq
          exact hne (π₁.injective hfeq)
      have heq : (Finset.univ.filter fun π₃ : Equiv.Perm (Fin n) =>
          ∀ i (hi : i ∈ I), π₃ i = if c ⟨i, hi⟩ then π₁ i else π₂ i) =
          Finset.univ.filter fun π₃ : Equiv.Perm (Fin n) => ∀ i ∈ I, π₃ i = f i := by
        ext π₃
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine forall₂_congr fun i hi => ?_
        simp [f, hi]
      rw [heq, card_perm_agreeOn I f hinj]
    rw [Finset.sum_congr rfl hterm]
    simp [choices]
  · intro c₁ _ c₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro π₃ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    apply hne
    funext ⟨i, hi⟩
    have e1 := h1 i hi
    have e2 := h2 i hi
    cases hc1 : c₁ ⟨i, hi⟩ <;> cases hc2 : c₂ ⟨i, hi⟩
    · rfl
    · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at e1
      simp only [hc2, ↓reduceIte] at e2
      exact absurd (e2.symm.trans e1) (h12 i)
    · simp only [hc1, ↓reduceIte] at e1
      simp only [hc2, Bool.false_eq_true, ↓reduceIte] at e2
      exact absurd (e1.symm.trans e2) (h12 i)
    · rfl

private theorem card_disjoint_pairs_2 {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) (_hn : 4 ≤ n) :
    n * (n - 3) ≤
      2 * ((Finset.univ.powersetCard 2).filter fun I : Finset (Fin n) =>
        ∀ i ∈ I, ∀ j ∈ I, i ≠ j → π₁ i ≠ π₂ j).card := by
  classical
  let ok (S : Finset (Fin n)) (x : Fin n) : Prop :=
    ∀ a ∈ S, x ≠ a ∧ π₁ a ≠ π₂ x ∧ π₁ x ≠ π₂ a
  have hstep : ∀ (S : Finset (Fin n)),
      n - 3 * S.card ≤ (Finset.univ.filter fun x : Fin n => ok S x).card := by
    intro S
    let bad : Finset (Fin n) :=
      S ∪ S.image (fun a => π₂.symm (π₁ a)) ∪ S.image (fun a => π₁.symm (π₂ a))
    have hbad_le : bad.card ≤ 3 * S.card := by
      have h1 : bad.card ≤ S.card + (S.image fun a => π₂.symm (π₁ a)).card +
          (S.image fun a => π₁.symm (π₂ a)).card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      have h2 : (S.image fun a => π₂.symm (π₁ a)).card ≤ S.card := Finset.card_image_le
      have h3 : (S.image fun a => π₁.symm (π₂ a)).card ≤ S.card := Finset.card_image_le
      omega
    have hsub : Finset.univ \ bad ⊆ Finset.univ.filter fun x : Fin n => ok S x := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, bad, Finset.mem_union,
        Finset.mem_image, not_or, not_exists, not_and] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ok]
      intro a ha
      refine ⟨fun h => hx.1.1 (h ▸ ha), fun h => hx.1.2 a ha (by simp [h]),
        fun h => hx.2 a ha (by simp [← h])⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin] at hle
    omega
  let T2 := Finset.univ.sigma fun a : Fin n => Finset.univ.filter (ok {a})
  have hT2_ge : n * (n - 3) ≤ T2.card := by
    simp only [T2, Finset.card_sigma]
    calc n * (n - 3) = ∑ _a : Fin n, (n - 3) := by simp
      _ ≤ _ := Finset.sum_le_sum fun a _ => by
          have hs := hstep {a}; simpa using hs
  let U := (Finset.univ.powersetCard 2).filter fun I : Finset (Fin n) =>
    ∀ i ∈ I, ∀ j ∈ I, i ≠ j → π₁ i ≠ π₂ j
  let fib (I : Finset (Fin n)) := I.sigma fun a => I \ {a}
  have hfib_card : ∀ I : Finset (Fin n), I.card = 2 → (fib I).card = 2 := by
    intro I hI
    simp only [fib, Finset.card_sigma]
    have h1 : ∀ a ∈ I, (I \ {a}).card = 1 := fun a ha => by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 ha), hI, Finset.card_singleton]
    rw [Finset.sum_congr rfl h1]; simp [hI]
  have hsub : T2 ⊆ U.biUnion fib := by
    rintro ⟨a, b⟩ hmem
    simp only [T2, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hmem
    have hba := hmem a (by simp)
    rw [Finset.mem_biUnion]
    refine ⟨{a, b}, ?_, ?_⟩
    · simp only [U, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨Finset.card_pair hba.1.symm, fun i hi j hj hne => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl hne
      · exact hba.2.1
      · exact hba.2.2
      · exact absurd rfl hne
    · simp [fib, hba.1]
  have hfib_le : T2.card ≤ 2 * U.card := by
    calc T2.card ≤ (U.biUnion fib).card := Finset.card_le_card hsub
      _ ≤ ∑ I ∈ U, (fib I).card := Finset.card_biUnion_le
      _ = ∑ _I ∈ U, 2 := Finset.sum_congr rfl fun I hI =>
          hfib_card I (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hI).1).2
      _ = 2 * U.card := by simp [mul_comm]
  exact hT2_ge.trans hfib_le

private theorem card_disjoint_pairs_4 {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) (_hn : 10 ≤ n) :
    n * (n - 3) * (n - 6) * (n - 9) ≤
      24 * ((Finset.univ.powersetCard 4).filter fun I : Finset (Fin n) =>
        ∀ i ∈ I, ∀ j ∈ I, i ≠ j → π₁ i ≠ π₂ j).card := by
  classical
  let ok (S : Finset (Fin n)) (x : Fin n) : Prop :=
    ∀ a ∈ S, x ≠ a ∧ π₁ a ≠ π₂ x ∧ π₁ x ≠ π₂ a
  have hstep : ∀ (S : Finset (Fin n)),
      n - 3 * S.card ≤ (Finset.univ.filter fun x : Fin n => ok S x).card := by
    intro S
    let bad : Finset (Fin n) :=
      S ∪ S.image (fun a => π₂.symm (π₁ a)) ∪ S.image (fun a => π₁.symm (π₂ a))
    have hbad_le : bad.card ≤ 3 * S.card := by
      have h1 : bad.card ≤ S.card + (S.image fun a => π₂.symm (π₁ a)).card +
          (S.image fun a => π₁.symm (π₂ a)).card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      have h2 : (S.image fun a => π₂.symm (π₁ a)).card ≤ S.card := Finset.card_image_le
      have h3 : (S.image fun a => π₁.symm (π₂ a)).card ≤ S.card := Finset.card_image_le
      omega
    have hsub : Finset.univ \ bad ⊆ Finset.univ.filter fun x : Fin n => ok S x := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, bad, Finset.mem_union,
        Finset.mem_image, not_or, not_exists, not_and] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ok]
      intro a ha
      refine ⟨fun h => hx.1.1 (h ▸ ha), fun h => hx.1.2 a ha (by simp [h]),
        fun h => hx.2 a ha (by simp [← h])⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin] at hle
    omega
  let T4 := Finset.univ.sigma fun a : Fin n =>
    (Finset.univ.filter (ok {a})).sigma fun b =>
      (Finset.univ.filter (ok {a, b})).sigma fun c =>
        Finset.univ.filter (ok {a, b, c})
  have hT4_ge : n * (n - 3) * (n - 6) * (n - 9) ≤ T4.card := by
    simp only [T4, Finset.card_sigma]
    have h1 : ∀ a : Fin n,
        (n - 3) * (n - 6) * (n - 9) ≤
          ∑ b ∈ Finset.univ.filter (ok {a}),
            ∑ c ∈ Finset.univ.filter (ok {a, b}),
              (Finset.univ.filter (ok {a, b, c})).card := by
      intro a
      have h2 : ∀ b ∈ Finset.univ.filter (ok {a}),
          (n - 6) * (n - 9) ≤
            ∑ c ∈ Finset.univ.filter (ok {a, b}),
              (Finset.univ.filter (ok {a, b, c})).card := by
        intro b hb
        have hba : b ≠ a := ((Finset.mem_filter.1 hb).2 a (by simp)).1
        have hcard2 : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair hba.symm
        have h3 : ∀ c ∈ Finset.univ.filter (ok {a, b}),
            n - 9 ≤ (Finset.univ.filter (ok {a, b, c})).card := by
          intro c hc
          have hca : c ≠ a := ((Finset.mem_filter.1 hc).2 a (by simp)).1
          have hcb : c ≠ b := ((Finset.mem_filter.1 hc).2 b (by simp)).1
          have hcard3 : ({a, b, c} : Finset (Fin n)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hcb.symm]
            simp [hba.symm, hca.symm]
          have hs := hstep {a, b, c}
          rw [hcard3] at hs; exact hs
        calc (n - 6) * (n - 9)
            ≤ (Finset.univ.filter (ok {a, b})).card * (n - 9) := by
              have hs := hstep {a, b}; rw [hcard2] at hs
              exact Nat.mul_le_mul_right _ hs
          _ = ∑ _c ∈ Finset.univ.filter (ok {a, b}), (n - 9) := by simp
          _ ≤ _ := Finset.sum_le_sum h3
      calc (n - 3) * (n - 6) * (n - 9)
          = (n - 3) * ((n - 6) * (n - 9)) := by ring
        _ ≤ (Finset.univ.filter (ok {a})).card * ((n - 6) * (n - 9)) := by
            have hs := hstep {a}; simp only [Finset.card_singleton, mul_one] at hs
            exact Nat.mul_le_mul_right _ hs
        _ = ∑ _b ∈ Finset.univ.filter (ok {a}), ((n - 6) * (n - 9)) := by simp
        _ ≤ _ := Finset.sum_le_sum h2
    calc n * (n - 3) * (n - 6) * (n - 9)
        = ∑ _a : Fin n, (n - 3) * (n - 6) * (n - 9) := by
          simp [Finset.sum_const, mul_assoc]
      _ ≤ _ := Finset.sum_le_sum fun a _ => h1 a
  let U := (Finset.univ.powersetCard 4).filter fun I : Finset (Fin n) =>
    ∀ i ∈ I, ∀ j ∈ I, i ≠ j → π₁ i ≠ π₂ j
  let fib (I : Finset (Fin n)) :=
    I.sigma fun a => (I \ {a}).sigma fun b => (I \ {a, b}).sigma fun c => I \ {a, b, c}
  have hfib_card : ∀ I : Finset (Fin n), I.card = 4 → (fib I).card = 24 := by
    intro I hI
    simp only [fib, Finset.card_sigma]
    have h1 : ∀ a ∈ I, ∑ b ∈ I \ {a}, ∑ c ∈ I \ {a, b}, (I \ {a, b, c}).card = 6 := by
      intro a ha
      have hIa : (I \ {a}).card = 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 ha), hI,
          Finset.card_singleton]
      have h2 : ∀ b ∈ I \ {a}, ∑ c ∈ I \ {a, b}, (I \ {a, b, c}).card = 2 := by
        intro b hb
        have hbI : b ∈ I := (Finset.mem_sdiff.1 hb).1
        have hba : b ≠ a := by simpa using (Finset.mem_sdiff.1 hb).2
        have hIab : (I \ {a, b}).card = 2 := by
          rw [Finset.card_sdiff_of_subset, Finset.card_pair hba.symm, hI]
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have h3 : ∀ c ∈ I \ {a, b}, (I \ {a, b, c}).card = 1 := by
          intro c hc
          have hcI : c ∈ I := (Finset.mem_sdiff.1 hc).1
          have hcab : c ≠ a ∧ c ≠ b := by simpa [not_or] using (Finset.mem_sdiff.1 hc).2
          have hsub : ({a, b, c} : Finset (Fin n)) ⊆ I := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have hc3 : ({a, b, c} : Finset (Fin n)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hcab.2.symm]
            simp [hba.symm, hcab.1.symm]
          rw [Finset.card_sdiff_of_subset hsub, hI, hc3]
        rw [Finset.sum_congr rfl h3]; simp [hIab]
      rw [Finset.sum_congr rfl h2]; simp [hIa]
    rw [Finset.sum_congr rfl h1]; simp [hI]
  have hsub : T4 ⊆ U.biUnion fib := by
    rintro ⟨a, b, c, d⟩ hmem
    simp only [T4, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hmem
    obtain ⟨hb, hc, hd⟩ := hmem
    have hba := hb a (by simp)
    have hca := hc a (by simp)
    have hcb := hc b (by simp)
    have hda := hd a (by simp)
    have hdb := hd b (by simp)
    have hdc := hd c (by simp)
    rw [Finset.mem_biUnion]
    refine ⟨{a, b, c, d}, ?_, ?_⟩
    · simp only [U, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      have hcard4 : ({a, b, c, d} : Finset (Fin n)).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_pair hdc.1.symm]
        · simp [hcb.1.symm, hdb.1.symm]
        · simp [hba.1.symm, hca.1.symm, hda.1.symm]
      refine ⟨hcard4, fun i hi j hj hne => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      · exact hba.2.1
      · exact hca.2.1
      · exact hda.2.1
      · exact hba.2.2
      · exact absurd rfl hne
      · exact hcb.2.1
      · exact hdb.2.1
      · exact hca.2.2
      · exact hcb.2.2
      · exact absurd rfl hne
      · exact hdc.2.1
      · exact hda.2.2
      · exact hdb.2.2
      · exact hdc.2.2
      · exact absurd rfl hne
    · simp [fib, hba.1, hca.1, hcb.1, hda.1, hdb.1, hdc.1]
  have hfib_le : T4.card ≤ 24 * U.card := by
    calc T4.card ≤ (U.biUnion fib).card := Finset.card_le_card hsub
      _ ≤ ∑ I ∈ U, (fib I).card := Finset.card_biUnion_le
      _ = ∑ _I ∈ U, 24 := Finset.sum_congr rfl fun I hI =>
          hfib_card I (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hI).1).2
      _ = 24 * U.card := by simp [mul_comm]
  exact hT4_ge.trans hfib_le

/-- Lower bound on the number of derangements of `Fin n`: for `n ≥ 3`,
`3 * #{π : Perm (Fin n) | ∀ i, π i ≠ i} ≥ n!`. -/
theorem card_derangements_ge {n : ℕ} (hn : 3 ≤ n) :
    Nat.factorial n ≤
      3 * (Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ i : Fin n, π i ≠ i).card := by
  classical
  let m : Equiv.Perm (Fin n) → ℕ := fun π => (Finset.univ.filter fun i : Fin n => π i = i).card
  have hbonf : ∑ π : Equiv.Perm (Fin n),
      ((1 : ℤ) - (Nat.choose (m π) 1 : ℤ) + (Nat.choose (m π) 2 : ℤ) - (Nat.choose (m π) 3 : ℤ)) ≤
      ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ i : Fin n, π i ≠ i).card : ℤ) := by
    have hrhs : ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ i : Fin n, π i ≠ i).card : ℤ) =
        ∑ π : Equiv.Perm (Fin n), (if m π = 0 then (1 : ℤ) else 0) := by
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun π _ => ?_
      have hm0 : m π = 0 ↔ ∀ i : Fin n, π i ≠ i := by
        simp [m, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      by_cases h : ∀ i : Fin n, π i ≠ i <;> simp [hm0, h]
    rw [hrhs]
    exact Finset.sum_le_sum fun π _ => bonferroni3_int (m π)
  have hSj : ∀ k ≤ 3,
      (∑ π : Equiv.Perm (Fin n), Nat.choose (m π) k) * Nat.factorial k = Nat.factorial n := by
    intro k hk
    dsimp only [m]
    rw [sum_choose_filter_eq (fun (π : Equiv.Perm (Fin n)) (i : Fin n) => π i = i) k]
    have hterm : ∀ I ∈ Finset.univ.powersetCard k,
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ i ∈ I, π i = i).card =
        Nat.factorial (n - k) := by
      intro I hI
      have hcard := (Finset.mem_powersetCard.1 hI).2
      simpa [hcard] using card_perm_agreeOn I id (fun _ _ _ _ h => h)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hkn : k ≤ n := hk.trans hn
    calc Nat.choose n k * Nat.factorial (n - k) * Nat.factorial k
        = Nat.choose n k * Nat.factorial k * Nat.factorial (n - k) := by ring
      _ = Nat.factorial n := Nat.choose_mul_factorial_mul_factorial hkn
  have hS1 : (∑ π : Equiv.Perm (Fin n), (Nat.choose (m π) 1 : ℤ)) = (Nat.factorial n : ℤ) := by
    have h := hSj 1 (by omega); simp only [Nat.factorial_one, mul_one] at h; exact_mod_cast h
  have hS2 : 2 * (∑ π : Equiv.Perm (Fin n), (Nat.choose (m π) 2 : ℤ)) = (Nat.factorial n : ℤ) := by
    have h := hSj 2 (by omega)
    have h' : 2 * (∑ π : Equiv.Perm (Fin n), Nat.choose (m π) 2) = Nat.factorial n := by
      simpa [Nat.factorial, mul_comm] using h
    exact_mod_cast h'
  have hS3 : 6 * (∑ π : Equiv.Perm (Fin n), (Nat.choose (m π) 3 : ℤ)) = (Nat.factorial n : ℤ) := by
    have h := hSj 3 (by omega)
    have h' : 6 * (∑ π : Equiv.Perm (Fin n), Nat.choose (m π) 3) = Nat.factorial n := by
      simpa [Nat.factorial, mul_comm] using h
    exact_mod_cast h'
  have hS0 : (∑ _π : Equiv.Perm (Fin n), (1 : ℤ)) = (Nat.factorial n : ℤ) := by
    simp [Fintype.card_perm]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hbonf
  have hZ : (Nat.factorial n : ℤ) ≤
      3 * ((Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ i : Fin n, π i ≠ i).card : ℤ) := by
    linarith
  exact_mod_cast hZ

/-- For `n ≥ 1000` and any two pointwise-disjoint permutations `π₁, π₂`, at least `1/20` of all
permutations `π₃` avoid both `π₁` and `π₂` at every coordinate. -/
theorem card_avoiding_two_perms_ge {n : ℕ} (hn : 1000 ≤ n)
    (π₁ π₂ : Equiv.Perm (Fin n)) (h12 : ∀ i, π₁ i ≠ π₂ i) :
    Nat.factorial n ≤
      20 * (Finset.univ.filter fun π₃ : Equiv.Perm (Fin n) =>
        ∀ i : Fin n, π₃ i ≠ π₁ i ∧ π₃ i ≠ π₂ i).card := by
  classical
  let m : Equiv.Perm (Fin n) → ℕ := fun π₃ =>
    (Finset.univ.filter fun i : Fin n => π₃ i = π₁ i ∨ π₃ i = π₂ i).card
  have hbonf : ∑ π₃ : Equiv.Perm (Fin n),
      ((1 : ℤ) - (Nat.choose (m π₃) 1 : ℤ) + (Nat.choose (m π₃) 2 : ℤ) -
        (Nat.choose (m π₃) 3 : ℤ) + (Nat.choose (m π₃) 4 : ℤ) - (Nat.choose (m π₃) 5 : ℤ)) ≤
      ((Finset.univ.filter fun π₃ : Equiv.Perm (Fin n) =>
        ∀ i : Fin n, π₃ i ≠ π₁ i ∧ π₃ i ≠ π₂ i).card : ℤ) := by
    have hrhs : ((Finset.univ.filter fun π₃ : Equiv.Perm (Fin n) =>
        ∀ i : Fin n, π₃ i ≠ π₁ i ∧ π₃ i ≠ π₂ i).card : ℤ) =
        ∑ π₃ : Equiv.Perm (Fin n), (if m π₃ = 0 then (1 : ℤ) else 0) := by
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun π₃ _ => ?_
      have hm0 : m π₃ = 0 ↔ ∀ i : Fin n, π₃ i ≠ π₁ i ∧ π₃ i ≠ π₂ i := by
        simp [m, Finset.card_eq_zero, Finset.filter_eq_empty_iff, not_or]
      by_cases h : ∀ i : Fin n, π₃ i ≠ π₁ i ∧ π₃ i ≠ π₂ i <;> simp [hm0, h]
    rw [hrhs]
    exact Finset.sum_le_sum fun π₃ _ => bonferroni5_int (m π₃)
  have hS_upper : ∀ k ≤ 5,
      (∑ π₃ : Equiv.Perm (Fin n), Nat.choose (m π₃) k) * Nat.factorial k ≤
        2 ^ k * Nat.factorial n := by
    intro k hk
    dsimp only [m]
    rw [sum_choose_filter_eq (fun (π₃ : Equiv.Perm (Fin n)) (i : Fin n) =>
      π₃ i = π₁ i ∨ π₃ i = π₂ i) k]
    calc (∑ I ∈ Finset.univ.powersetCard k,
            (Finset.univ.filter fun π₃ : Equiv.Perm (Fin n) =>
              ∀ i ∈ I, π₃ i = π₁ i ∨ π₃ i = π₂ i).card) * Nat.factorial k
        ≤ (∑ _I ∈ Finset.univ.powersetCard k, 2 ^ k * Nat.factorial (n - k)) *
            Nat.factorial k := by
          refine Nat.mul_le_mul_right _ (Finset.sum_le_sum fun I hI => ?_)
          have hcard := (Finset.mem_powersetCard.1 hI).2
          rw [← hcard]; exact card_perm_two_choices_le π₁ π₂ I
      _ = 2 ^ k * (Nat.choose n k * Nat.factorial k * Nat.factorial (n - k)) := by
          simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]; ring
      _ = 2 ^ k * Nat.factorial n := by
          rw [Nat.choose_mul_factorial_mul_factorial (hk.trans (by omega))]
  have hS1_le : (∑ π₃ : Equiv.Perm (Fin n), (Nat.choose (m π₃) 1 : ℤ)) ≤
      2 * (Nat.factorial n : ℤ) := by
    have h := hS_upper 1 (by omega); simp only [Nat.factorial_one, mul_one, pow_one] at h
    exact_mod_cast h
  have hS3_le : 3 * (∑ π₃ : Equiv.Perm (Fin n), (Nat.choose (m π₃) 3 : ℤ)) ≤
      4 * (Nat.factorial n : ℤ) := by
    have h := hS_upper 3 (by omega)
    have h' : 6 * (∑ π₃ : Equiv.Perm (Fin n), Nat.choose (m π₃) 3) ≤ 8 * Nat.factorial n := by
      simpa [Nat.factorial, mul_comm] using h
    have h'' : 3 * (∑ π₃ : Equiv.Perm (Fin n), Nat.choose (m π₃) 3) ≤ 4 * Nat.factorial n := by
      omega
    exact_mod_cast h''
  have hS5_le : 15 * (∑ π₃ : Equiv.Perm (Fin n), (Nat.choose (m π₃) 5 : ℤ)) ≤
      4 * (Nat.factorial n : ℤ) := by
    have h := hS_upper 5 (by omega)
    have h' : 120 * (∑ π₃ : Equiv.Perm (Fin n), Nat.choose (m π₃) 5) ≤
        32 * Nat.factorial n := by
      simpa [Nat.factorial, mul_comm] using h
    have h'' : 15 * (∑ π₃ : Equiv.Perm (Fin n), Nat.choose (m π₃) 5) ≤
        4 * Nat.factorial n := by omega
    exact_mod_cast h''
  have hS2_ge : 2 * ((n : ℤ) - 3) * (Nat.factorial n : ℤ) ≤
      ((n : ℤ) - 1) * (∑ π₃ : Equiv.Perm (Fin n), (Nat.choose (m π₃) 2 : ℤ)) := by
    have hnat : 2 * (n - 3) * Nat.factorial n ≤
        (n - 1) * (∑ π₃ : Equiv.Perm (Fin n), Nat.choose (m π₃) 2) := by
      dsimp only [m]
      rw [sum_choose_filter_eq (fun (π₃ : Equiv.Perm (Fin n)) (i : Fin n) =>
        π₃ i = π₁ i ∨ π₃ i = π₂ i) 2]
      let U2 := (Finset.univ.powersetCard 2).filter fun I : Finset (Fin n) =>
        ∀ i ∈ I, ∀ j ∈ I, i ≠ j → π₁ i ≠ π₂ j
      have hsub : U2 ⊆ Finset.univ.powersetCard 2 := Finset.filter_subset _ _
      have hsum_ge : 4 * Nat.factorial (n - 2) * U2.card ≤
          ∑ I ∈ Finset.univ.powersetCard 2,
            (Finset.univ.filter fun π₃ : Equiv.Perm (Fin n) =>
              ∀ i ∈ I, π₃ i = π₁ i ∨ π₃ i = π₂ i).card := by
        calc 4 * Nat.factorial (n - 2) * U2.card
            = ∑ _I ∈ U2, 4 * Nat.factorial (n - 2) := by simp [mul_comm]
          _ = ∑ I ∈ U2, (Finset.univ.filter fun π₃ : Equiv.Perm (Fin n) =>
                ∀ i ∈ I, π₃ i = π₁ i ∨ π₃ i = π₂ i).card := by
              refine Finset.sum_congr rfl fun I hI => ?_
              obtain ⟨hI2, hdisj⟩ := Finset.mem_filter.1 hI
              have hc := (Finset.mem_powersetCard.1 hI2).2
              rw [card_perm_two_choices_eq h12 hdisj, hc]; norm_num
          _ ≤ _ := Finset.sum_le_sum_of_subset hsub
      have hd2 := card_disjoint_pairs_2 π₁ π₂ (by omega)
      have hfac2 : n * (n - 1) * Nat.factorial (n - 2) = Nat.factorial n := by
        have hn1 : n = (n - 1) + 1 := by omega
        have hn2 : n - 1 = (n - 2) + 1 := by omega
        conv_rhs => rw [hn1, Nat.factorial_succ, hn2, Nat.factorial_succ]
        rw [← hn2, ← hn1]; ring
      calc 2 * (n - 3) * Nat.factorial n
          = 2 * (n - 3) * (n * (n - 1) * Nat.factorial (n - 2)) := by rw [hfac2]
        _ = (n - 1) * (2 * Nat.factorial (n - 2) * (n * (n - 3))) := by ring
        _ ≤ (n - 1) * (2 * Nat.factorial (n - 2) * (2 * U2.card)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd2)
        _ = (n - 1) * (4 * Nat.factorial (n - 2) * U2.card) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hsum_ge
    have hcast : ((2 * (n - 3) * Nat.factorial n : ℕ) : ℤ) ≤
        (((n - 1) * (∑ π₃ : Equiv.Perm (Fin n), Nat.choose (m π₃) 2) : ℕ) : ℤ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_sub (show 1 ≤ n by omega)] at hcast
    exact hcast
  have hS4_ge : 2 * ((n : ℤ) - 6) * ((n : ℤ) - 9) * (Nat.factorial n : ℤ) ≤
      3 * ((n : ℤ) - 1) * ((n : ℤ) - 2) *
        (∑ π₃ : Equiv.Perm (Fin n), (Nat.choose (m π₃) 4 : ℤ)) := by
    have hnat : 2 * (n - 6) * (n - 9) * Nat.factorial n ≤
        3 * (n - 1) * (n - 2) * (∑ π₃ : Equiv.Perm (Fin n), Nat.choose (m π₃) 4) := by
      dsimp only [m]
      rw [sum_choose_filter_eq (fun (π₃ : Equiv.Perm (Fin n)) (i : Fin n) =>
        π₃ i = π₁ i ∨ π₃ i = π₂ i) 4]
      let U4 := (Finset.univ.powersetCard 4).filter fun I : Finset (Fin n) =>
        ∀ i ∈ I, ∀ j ∈ I, i ≠ j → π₁ i ≠ π₂ j
      have hsub : U4 ⊆ Finset.univ.powersetCard 4 := Finset.filter_subset _ _
      have hsum_ge : 16 * Nat.factorial (n - 4) * U4.card ≤
          ∑ I ∈ Finset.univ.powersetCard 4,
            (Finset.univ.filter fun π₃ : Equiv.Perm (Fin n) =>
              ∀ i ∈ I, π₃ i = π₁ i ∨ π₃ i = π₂ i).card := by
        calc 16 * Nat.factorial (n - 4) * U4.card
            = ∑ _I ∈ U4, 16 * Nat.factorial (n - 4) := by simp [mul_comm]
          _ = ∑ I ∈ U4, (Finset.univ.filter fun π₃ : Equiv.Perm (Fin n) =>
                ∀ i ∈ I, π₃ i = π₁ i ∨ π₃ i = π₂ i).card := by
              refine Finset.sum_congr rfl fun I hI => ?_
              obtain ⟨hI4, hdisj⟩ := Finset.mem_filter.1 hI
              have hc := (Finset.mem_powersetCard.1 hI4).2
              rw [card_perm_two_choices_eq h12 hdisj, hc]; norm_num
          _ ≤ _ := Finset.sum_le_sum_of_subset hsub
      have hd4 := card_disjoint_pairs_4 π₁ π₂ (by omega)
      have hfac4 : n * (n - 1) * (n - 2) * (n - 3) * Nat.factorial (n - 4) = Nat.factorial n := by
        have e1 : n = (n - 1) + 1 := by omega
        have e2 : n - 1 = (n - 2) + 1 := by omega
        have e3 : n - 2 = (n - 3) + 1 := by omega
        have e4 : n - 3 = (n - 4) + 1 := by omega
        conv_rhs => rw [e1, Nat.factorial_succ, e2, Nat.factorial_succ, e3, Nat.factorial_succ,
          e4, Nat.factorial_succ]
        rw [← e4, ← e3, ← e2, ← e1]; ring
      calc 2 * (n - 6) * (n - 9) * Nat.factorial n
          = 2 * (n - 6) * (n - 9) *
              (n * (n - 1) * (n - 2) * (n - 3) * Nat.factorial (n - 4)) := by rw [hfac4]
        _ = 2 * (n - 1) * (n - 2) * Nat.factorial (n - 4) *
              (n * (n - 3) * (n - 6) * (n - 9)) := by ring
        _ ≤ 2 * (n - 1) * (n - 2) * Nat.factorial (n - 4) * (24 * U4.card) :=
            Nat.mul_le_mul_left _ hd4
        _ = 3 * (n - 1) * (n - 2) * (16 * Nat.factorial (n - 4) * U4.card) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hsum_ge
    have hcast : ((2 * (n - 6) * (n - 9) * Nat.factorial n : ℕ) : ℤ) ≤
        ((3 * (n - 1) * (n - 2) *
          (∑ π₃ : Equiv.Perm (Fin n), Nat.choose (m π₃) 4) : ℕ) : ℤ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub (show 6 ≤ n by omega), Nat.cast_sub (show 9 ≤ n by omega),
      Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega)] at hcast
    exact hcast
  have hS0 : (∑ _π₃ : Equiv.Perm (Fin n), (1 : ℤ)) = (Nat.factorial n : ℤ) := by
    simp [Fintype.card_perm]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hbonf
  have hnZ : (1000 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hF_nonneg : (0 : ℤ) ≤ (Nat.factorial n : ℤ) := Nat.cast_nonneg _
  have hpos : (0 : ℤ) < ((n : ℤ) - 1) * ((n : ℤ) - 2) := by nlinarith
  have hmul : 60 * ((n : ℤ) - 1) * ((n : ℤ) - 2) *
      ((Finset.univ.filter fun π₃ : Equiv.Perm (Fin n) =>
        ∀ i : Fin n, π₃ i ≠ π₁ i ∧ π₃ i ≠ π₂ i).card : ℤ) ≥
      (4 * (n : ℤ) ^ 2 - 732 * (n : ℤ) + 2568) * (Nat.factorial n : ℤ) := by
    have h1 : 60 * ((n : ℤ) - 1) * ((n : ℤ) - 2) *
        (∑ π₃ : Equiv.Perm (Fin n), (Nat.choose (m π₃) 1 : ℤ)) ≤
        120 * ((n : ℤ) - 1) * ((n : ℤ) - 2) * (Nat.factorial n : ℤ) := by nlinarith
    have h2 : 120 * ((n : ℤ) - 2) * ((n : ℤ) - 3) * (Nat.factorial n : ℤ) ≤
        60 * ((n : ℤ) - 1) * ((n : ℤ) - 2) *
          (∑ π₃ : Equiv.Perm (Fin n), (Nat.choose (m π₃) 2 : ℤ)) := by
      nlinarith [hS2_ge, show (0 : ℤ) < 60 * ((n : ℤ) - 2) by linarith]
    have h3 : 60 * ((n : ℤ) - 1) * ((n : ℤ) - 2) *
        (∑ π₃ : Equiv.Perm (Fin n), (Nat.choose (m π₃) 3 : ℤ)) ≤
        80 * ((n : ℤ) - 1) * ((n : ℤ) - 2) * (Nat.factorial n : ℤ) := by nlinarith [hS3_le]
    have h4 : 40 * ((n : ℤ) - 6) * ((n : ℤ) - 9) * (Nat.factorial n : ℤ) ≤
        60 * ((n : ℤ) - 1) * ((n : ℤ) - 2) *
          (∑ π₃ : Equiv.Perm (Fin n), (Nat.choose (m π₃) 4 : ℤ)) := by
      nlinarith [hS4_ge]
    have h5 : 60 * ((n : ℤ) - 1) * ((n : ℤ) - 2) *
        (∑ π₃ : Equiv.Perm (Fin n), (Nat.choose (m π₃) 5 : ℤ)) ≤
        16 * ((n : ℤ) - 1) * ((n : ℤ) - 2) * (Nat.factorial n : ℤ) := by nlinarith [hS5_le]
    nlinarith [hbonf, hS0]
  have hpoly : 3 * ((n : ℤ) - 1) * ((n : ℤ) - 2) ≤
      4 * (n : ℤ) ^ 2 - 732 * (n : ℤ) + 2568 := by nlinarith
  have hcomb : 3 * ((n : ℤ) - 1) * ((n : ℤ) - 2) * (Nat.factorial n : ℤ) ≤
      60 * ((n : ℤ) - 1) * ((n : ℤ) - 2) *
        ((Finset.univ.filter fun π₃ : Equiv.Perm (Fin n) =>
          ∀ i : Fin n, π₃ i ≠ π₁ i ∧ π₃ i ≠ π₂ i).card : ℤ) :=
    (mul_le_mul_of_nonneg_right hpoly hF_nonneg).trans hmul
  have hZ : (Nat.factorial n : ℤ) ≤
      20 * ((Finset.univ.filter fun π₃ : Equiv.Perm (Fin n) =>
        ∀ i : Fin n, π₃ i ≠ π₁ i ∧ π₃ i ≠ π₂ i).card : ℤ) := by nlinarith
  exact_mod_cast hZ

/-- For `n ≥ 1000`, at least `(1 / 60)` of all triples `(π₁, π₂, π₃)` are collision-free. -/
theorem card_collisionFree_triples_ge {n : ℕ} (hn : 1000 ≤ n) :
    (Nat.factorial n) ^ 3 ≤
      60 * (Finset.univ.filter fun
          t : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
        IsCollisionFree t.1 t.2.1 t.2.2).card := by
  classical
  have hstep12 : (Nat.factorial n) ^ 2 ≤
      3 * (Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
        ∀ i : Fin n, p.1 i ≠ p.2 i).card := by
    have hsum : (Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
        ∀ i : Fin n, p.1 i ≠ p.2 i).card =
        ∑ π₁ : Equiv.Perm (Fin n),
          (Finset.univ.filter fun π₂ : Equiv.Perm (Fin n) => ∀ i : Fin n, π₁ i ≠ π₂ i).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun π₁ _ => ?_
      rw [Finset.card_filter]
    rw [hsum, Finset.mul_sum]
    have hper : ∀ π₁ : Equiv.Perm (Fin n),
        Nat.factorial n ≤
          3 * (Finset.univ.filter fun π₂ : Equiv.Perm (Fin n) =>
            ∀ i : Fin n, π₁ i ≠ π₂ i).card := by
      intro π₁
      have heq : (Finset.univ.filter fun π₂ : Equiv.Perm (Fin n) =>
            ∀ i : Fin n, π₁ i ≠ π₂ i).card =
          (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ∀ i : Fin n, σ i ≠ i).card := by
        refine Finset.card_bij (fun π₂ _ => π₁.symm * π₂) ?_ ?_ ?_
        · intro π₂ hπ₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ₂ ⊢
          intro i h; apply hπ₂ i
          have := congrArg π₁ h; simpa using this.symm
        · intro a _ b _ h; exact mul_left_cancel h
        · intro σ hσ
          refine ⟨π₁ * σ, ?_, by ext x; simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
          intro i h; apply hσ i
          have := congrArg π₁.symm h; simpa using this.symm
      rw [heq]; exact card_derangements_ge (by omega)
    calc (Nat.factorial n) ^ 2 = ∑ _π₁ : Equiv.Perm (Fin n), Nat.factorial n := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            smul_eq_mul, sq]
      _ ≤ _ := Finset.sum_le_sum fun π₁ _ => hper π₁
  have hsum3 : (Finset.univ.filter fun
      t : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
      IsCollisionFree t.1 t.2.1 t.2.2).card =
      ∑ p ∈ Finset.univ.filter (fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
          ∀ i : Fin n, p.1 i ≠ p.2 i),
        (Finset.univ.filter fun π₃ : Equiv.Perm (Fin n) =>
          ∀ i : Fin n, π₃ i ≠ p.1 i ∧ π₃ i ≠ p.2 i).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have hlhs : ∑ π₁ : Equiv.Perm (Fin n),
        ∑ p23 : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          (if IsCollisionFree π₁ p23.1 p23.2 then 1 else 0) =
        ∑ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          ∑ π₃ : Equiv.Perm (Fin n),
            if IsCollisionFree p.1 p.2 π₃ then 1 else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun π₁ _ => ?_
      rw [Fintype.sum_prod_type]
    rw [hlhs, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ⟨π₁, π₂⟩ _ => ?_
    dsimp only
    split_ifs with h12
    · rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun π₃ _ => ?_
      have hiff : IsCollisionFree π₁ π₂ π₃ ↔ ∀ i : Fin n, π₃ i ≠ π₁ i ∧ π₃ i ≠ π₂ i := by
        simp only [IsCollisionFree]
        constructor
        · intro h i; exact ⟨(h i).2.1.symm, (h i).2.2.symm⟩
        · intro h i; exact ⟨h12 i, (h i).1.symm, (h i).2.symm⟩
      simp [hiff]
    · refine Finset.sum_eq_zero fun π₃ _ => ?_
      have hnot : ¬ IsCollisionFree π₁ π₂ π₃ := fun h => h12 fun i => (h i).1
      simp [hnot]
  rw [hsum3]
  calc (Nat.factorial n) ^ 3 = (Nat.factorial n) ^ 2 * Nat.factorial n := by ring
    _ ≤ (3 * (Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
          ∀ i : Fin n, p.1 i ≠ p.2 i).card) * Nat.factorial n :=
        Nat.mul_le_mul_right _ hstep12
    _ = 3 * ∑ _p ∈ Finset.univ.filter (fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
          ∀ i : Fin n, p.1 i ≠ p.2 i), Nat.factorial n := by simp [mul_assoc]
    _ ≤ 3 * ∑ p ∈ Finset.univ.filter (fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
          ∀ i : Fin n, p.1 i ≠ p.2 i),
          20 * (Finset.univ.filter fun π₃ : Equiv.Perm (Fin n) =>
            ∀ i : Fin n, π₃ i ≠ p.1 i ∧ π₃ i ≠ p.2 i).card :=
        Nat.mul_le_mul_left 3 (Finset.sum_le_sum fun p hp =>
          card_avoiding_two_perms_ge hn p.1 p.2 (Finset.mem_filter.1 hp).2)
    _ = _ := by rw [← Finset.mul_sum]; ring

end Papers.arxiv_2602_14915
