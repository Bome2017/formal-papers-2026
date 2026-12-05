module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amílcar Branquinho, Juan E. F. Díaz, Ana
   Foulquié-Moreno, Manuel Mañas, "Piñeiro mixed orthogonal polynomials and bidiagonal
   factorization", arXiv:2609.07678, https://arxiv.org/abs/2609.07678. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07678.PineiroContour
public import Papers.arxiv_2609_07678.RecurrenceStepLine

/-!
# Explicit General Mixed Piñeiro Recurrence Coefficients

Formalization under standard Lean axioms of Theorem 5.20 (`\label{teo:PiñeiroRecurrence}`,
lines 1993–2144) of Amílcar Branquinho, Juan E. F. Díaz, Ana Foulquié-Moreno, and Manuel Mañas,
*Piñeiro mixed orthogonal polynomials and bidiagonal factorization* (`arXiv:2609.07678`):

1. **Explicit contour-normalized recurrence coefficients**: `PineiroParams.rawRecurrenceFwdCoeff`
   (`b^j_{n,m}`), `PineiroParams.rawRecurrenceDiagCoeff` (`b^0_{n,m}`), and
   `PineiroParams.rawRecurrenceBwdCoeff` (`b^{-i}_{n,m}`) under contour normalization `1`
   (`P.rawTypeIIPoly n m` and `P.rawTypeIPoly n m`).
2. **Exact biorthogonal integral-quotient identifications**: unconditional proofs matching each
   explicit formula to the Proposition 2.1 biorthogonal moment quotient whenever the corresponding
   shifted multi-indices are valid (even on boundary multi-indices where some components vanish).
3. **Full general `(p + q + 1)`-term mixed Piñeiro recurrence theorem**:
   `PineiroParams.rawTypeIIPoly_recurrence` and uniqueness for interior multi-indices (`0 < n i`,
   `chainStepVec π_ft (p + 1) ≤ m`, `|m| = |n| + 1`).

## Main declarations

* `PineiroParams.rawRecurrenceFwdCoeff`, `PineiroParams.rawRecurrenceDiagCoeff`,
  `PineiroParams.rawRecurrenceBwdCoeff`.
* `PineiroParams.rawRecurrenceFwdCoeff_eq_integral_div`,
  `PineiroParams.rawRecurrenceDiagCoeff_eq_integral_div`,
  `PineiroParams.rawRecurrenceBwdCoeff_eq_integral_div`.
* `PineiroParams.rawTypeIIPoly_recurrence`, `PineiroParams.rawTypeIIPoly_recurrence_unique`.

## Source correspondence

* Theorem 5.20 (`\label{teo:PiñeiroRecurrence}`, `\label{PiñeiroRecurrence}`, lines 1993–2144):
  all declarations in this module.

-/

public section

namespace Papers.arxiv_2609_07678

open Finset MeasureTheory Polynomial Set
open scoped BigOperators Nat Real

/-! ### 1. Pochhammer Quotient and Permutation Helpers -/

section RecurrenceHelpers

private lemma ascPochhammer_eval_pos_of_pos {a : ℝ} (ha : 0 < a) (d : ℕ) :
    0 < (ascPochhammer ℝ d).eval a := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma ascPochhammer_eval_ne_zero_of_not_int {a : ℝ}
    (ha : ∀ z : ℤ, a ≠ (z : ℝ)) (d : ℕ) : (ascPochhammer ℝ d).eval a ≠ 0 := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_ne_zero ih fun h0 ↦ ha (-(k : ℤ)) (by push_cast; linarith)

private lemma ascPochhammer_add_one_comm (z : ℝ) (k : ℕ) :
    (ascPochhammer ℝ k).eval z * (z + (k : ℝ)) = z * (ascPochhammer ℝ k).eval (z + 1) := by
  rw [← ascPochhammer_succ_eval, Hypergeometric.ascPochhammer_eval_succ_left]

private lemma ascPochhammer_sub_one_mul (z : ℝ) (k : ℕ) :
    (ascPochhammer ℝ k).eval (z - 1) * (z + (k : ℝ) - 1) =
      (z - 1) * (ascPochhammer ℝ k).eval z := by
  have h := ascPochhammer_add_one_comm (z - 1) k
  rwa [show z - 1 + (k : ℝ) = z + (k : ℝ) - 1 by ring,
    show z - 1 + 1 = z by ring] at h

private lemma prod_erase_perm {M : Type*} [CommMonoid M] {d : ℕ} (σ : Equiv.Perm (Fin d))
    (k : Fin d) (f : Fin d → M) :
    (∏ r ∈ Finset.univ.erase (σ k), f r) = ∏ i ∈ Finset.univ.erase k, f (σ i) :=
  (Finset.prod_bij (fun i _ ↦ σ i)
    (fun i hi ↦ Finset.mem_erase.mpr ⟨fun heq ↦ (Finset.mem_erase.mp hi).1 (σ.injective heq),
      Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun r hr ↦ ⟨σ.symm r, Finset.mem_erase.mpr ⟨fun heq ↦ (Finset.mem_erase.mp hr).1
      (by rw [← heq, σ.apply_symm_apply]), Finset.mem_univ _⟩, σ.apply_symm_apply r⟩)
    (fun _ _ ↦ rfl)).symm

private lemma chainStepVec_perm_apply {d : ℕ} (hd : 0 < d) (σ : Equiv.Perm (Fin d))
    (l : Fin d) (i : Fin d) :
    chainStepVec σ l.1 (σ i) = if i < l then 1 else 0 := by
  rw [chainStepVec_apply_of_pos hd, Nat.div_eq_of_lt l.2, Nat.mod_eq_of_lt l.2, zero_add,
    σ.symm_apply_apply]
  rfl

private lemma chainStepVec_perm_apply_succ {d : ℕ} (hd : 0 < d) (σ : Equiv.Perm (Fin d))
    (l : Fin d) (i : Fin d) :
    chainStepVec σ (l.1 + 1) (σ i) = if i ≤ l then 1 else 0 := by
  rw [chainStepVec_succ hd σ l.1, Pi.add_apply, chainStepVec_perm_apply hd σ l i,
    show (⟨l.1 % d, Nat.mod_lt l.1 hd⟩ : Fin d) = l from Fin.ext (Nat.mod_eq_of_lt l.2)]
  by_cases hi : i = l
  · subst hi; simp
  · rw [stdMultiIndex_apply_of_ne (fun h ↦ hi (σ.injective h)), add_zero]
    have hiff : i < l ↔ i ≤ l := ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h hi⟩
    simp only [hiff]

private lemma prod_pochhammer_fwd_quot {d : ℕ} {γ : Fin d → ℝ}
    (hγ : ∀ a b : Fin d, a ≠ b → ∀ z : ℤ, γ a - γ b ≠ (z : ℝ))
    (σ : Equiv.Perm (Fin d)) (N N' : Fin d → ℕ) (s : Fin d → Prop) [DecidablePred s]
    (k : Fin d) (hk_pos : 0 < N (σ k)) (hk_eq : N' (σ k) = N (σ k))
    (hs_eq : ∀ r : Fin d, r ≠ k → s r → N' (σ r) = N (σ r))
    (hns_eq : ∀ r : Fin d, r ≠ k → ¬ s r → N' (σ r) = N (σ r) + 1) :
    (∏ i : Fin d, (ascPochhammer ℝ (N' i)).eval (γ i - γ (σ k) - (N (σ k) : ℝ))) /
        ((∏ i ∈ Finset.univ.erase (σ k),
            (ascPochhammer ℝ (N i)).eval (γ i - γ (σ k) - (N (σ k) : ℝ) + 1)) *
          ((N (σ k) - 1).factorial : ℝ) * (-1 : ℝ) ^ (N (σ k) - 1)) =
      (∏ i : Fin d, (γ (σ i) - γ (σ k) - (N (σ k) : ℝ))) /
        (∏ i ∈ (Finset.univ.filter s).erase k,
          (γ (σ i) - γ (σ k) - (N (σ k) : ℝ) + (N (σ i) : ℝ))) := by
  let M : ℕ := N (σ k)
  let g : Fin d → ℝ := fun r ↦ γ (σ r) - γ (σ k) - (M : ℝ)
  have hnum_split :
      (∏ i : Fin d, (ascPochhammer ℝ (N' i)).eval (γ i - γ (σ k) - (M : ℝ))) =
        (ascPochhammer ℝ M).eval (-(M : ℝ)) *
          ∏ r ∈ Finset.univ.erase k, (ascPochhammer ℝ (N' (σ r))).eval (g r) := by
    rw [← Equiv.prod_comp σ, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), hk_eq]
    simp only [sub_self, zero_sub]
    rfl
  have hden_split :
      (∏ i ∈ Finset.univ.erase (σ k),
          (ascPochhammer ℝ (N i)).eval (γ i - γ (σ k) - (M : ℝ) + 1)) =
        ∏ r ∈ Finset.univ.erase k, (ascPochhammer ℝ (N (σ r))).eval (g r + 1) := by
    rw [prod_erase_perm σ k]
  have htop_split : (∏ i : Fin d, g i) =
      (-(M : ℝ)) * ∏ r ∈ Finset.univ.erase k, g r := by
    rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ k)]
    simp [g]
  have hdiag : (ascPochhammer ℝ M).eval (-(M : ℝ)) /
      (((M - 1).factorial : ℝ) * (-1 : ℝ) ^ (M - 1)) = -(M : ℝ) := by
    have hneg : (ascPochhammer ℝ M).eval (-(M : ℝ)) = (-1 : ℝ) ^ M * (M.factorial : ℝ) := by
      have h := ascPochhammer_eval_neg_natCast_of_le (K := ℝ) (le_rfl : M ≤ M)
      simpa using h
    have hfac : (M.factorial : ℝ) = (M : ℝ) * ((M - 1).factorial : ℝ) := by
      rw [← Nat.mul_factorial_pred hk_pos.ne', Nat.cast_mul]
    have hpow : (-1 : ℝ) ^ M = (-1 : ℝ) * (-1 : ℝ) ^ (M - 1) := by
      have hM : M = (M - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
      conv_lhs => rw [hM, pow_add, pow_one]
      ring
    have hne1 : ((M - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (M - 1).factorial_ne_zero
    have hne2 : (-1 : ℝ) ^ (M - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hneg, hfac, hpow, div_eq_iff (mul_ne_zero hne1 hne2)]
    ring
  have hden_ne : ∀ r ∈ Finset.univ.erase k,
      (ascPochhammer ℝ (N (σ r))).eval (g r + 1) ≠ 0 := fun r hr ↦ by
    have hrk : r ≠ k := Finset.ne_of_mem_erase hr
    exact ascPochhammer_eval_ne_zero_of_not_int (fun z hz ↦
      hγ (σ r) (σ k) (fun heq ↦ hrk (σ.injective heq)) (z + (M : ℤ) - 1) (by
        simp only [g] at hz; push_cast; linarith)) _
  have hterm : ∀ r ∈ Finset.univ.erase k,
      ((ascPochhammer ℝ (N' (σ r))).eval (g r)) / ((ascPochhammer ℝ (N (σ r))).eval (g r + 1)) =
        g r / (if s r then g r + (N (σ r) : ℝ) else 1) := fun r hr ↦ by
    have hrk : r ≠ k := Finset.ne_of_mem_erase hr
    by_cases hsr : s r
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsr h, hs_eq r hrk hsr]
      have hcomm := ascPochhammer_add_one_comm (g r) (N (σ r))
      exact (div_eq_div_iff (hden_ne r hr) (fun hz ↦
        hγ (σ r) (σ k) (fun heq ↦ hrk (σ.injective heq)) ((M : ℤ) - (N (σ r) : ℤ)) (by
          simp only [g] at hz; push_cast; linarith))).mpr hcomm
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsr, div_one, hns_eq r hrk hsr,
        Hypergeometric.ascPochhammer_eval_succ_left]
      exact mul_div_cancel_right₀ _ (hden_ne r hr)
  have hquot_prod :
      (∏ r ∈ Finset.univ.erase k, (ascPochhammer ℝ (N' (σ r))).eval (g r)) /
          (∏ r ∈ Finset.univ.erase k, (ascPochhammer ℝ (N (σ r))).eval (g r + 1)) =
        (∏ r ∈ Finset.univ.erase k, g r) /
          (∏ r ∈ (Finset.univ.filter s).erase k, (g r + (N (σ r) : ℝ))) := by
    rw [← Finset.prod_div_distrib, Finset.prod_congr rfl hterm, Finset.prod_div_distrib]
    congr 1
    rw [← Finset.prod_filter s (fun r ↦ g r + (N (σ r) : ℝ))]
    refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
    ext r; simp [Finset.mem_filter, Finset.mem_erase, and_comm]
  rw [hnum_split, hden_split, htop_split]
  calc
    ((ascPochhammer ℝ M).eval (-(M : ℝ)) *
        ∏ r ∈ Finset.univ.erase k, (ascPochhammer ℝ (N' (σ r))).eval (g r)) /
      ((∏ r ∈ Finset.univ.erase k, (ascPochhammer ℝ (N (σ r))).eval (g r + 1)) *
        ((M - 1).factorial : ℝ) * (-1 : ℝ) ^ (M - 1))
      = ((ascPochhammer ℝ M).eval (-(M : ℝ)) / (((M - 1).factorial : ℝ) * (-1 : ℝ) ^ (M - 1))) *
          ((∏ r ∈ Finset.univ.erase k, (ascPochhammer ℝ (N' (σ r))).eval (g r)) /
            (∏ r ∈ Finset.univ.erase k, (ascPochhammer ℝ (N (σ r))).eval (g r + 1))) := by ring
    _ = (-(M : ℝ) * ∏ r ∈ Finset.univ.erase k, g r) /
          ∏ r ∈ (Finset.univ.filter s).erase k, (g r + (N (σ r) : ℝ)) := by
        rw [hdiag, hquot_prod]; ring

private lemma prod_pochhammer_bwd_quot {d : ℕ} {γ : Fin d → ℝ}
    (hγ : ∀ a b : Fin d, a ≠ b → ∀ z : ℤ, γ a - γ b ≠ (z : ℝ))
    (σ : Equiv.Perm (Fin d)) (N N' : Fin d → ℕ) (s : Fin d → Prop) [DecidablePred s]
    (k : Fin d) (hk_pos : 0 < N (σ k))
    (hs_eq : ∀ r : Fin d, r ≠ k → s r → N' (σ r) = N (σ r))
    (hns_eq : ∀ r : Fin d, r ≠ k → ¬ s r → N' (σ r) + 1 = N (σ r)) :
    (∏ i : Fin d, (ascPochhammer ℝ (N i)).eval (γ i - γ (σ k) - (N (σ k) : ℝ))) /
        ((∏ i ∈ Finset.univ.erase (σ k),
            (ascPochhammer ℝ (N' i)).eval (γ i - γ (σ k) - (N (σ k) : ℝ) + 1)) *
          ((N (σ k) - 1).factorial : ℝ) * (-1 : ℝ) ^ (N (σ k) - 1)) =
      (∏ i : Fin d, (γ (σ i) - γ (σ k) - (N (σ k) : ℝ))) /
        (∏ i ∈ (Finset.univ.filter s).erase k,
          (γ (σ i) - γ (σ k) - (N (σ k) : ℝ) + (N (σ i) : ℝ))) := by
  let M : ℕ := N (σ k)
  let g : Fin d → ℝ := fun r ↦ γ (σ r) - γ (σ k) - (M : ℝ)
  have hnum_split :
      (∏ i : Fin d, (ascPochhammer ℝ (N i)).eval (γ i - γ (σ k) - (M : ℝ))) =
        (ascPochhammer ℝ M).eval (-(M : ℝ)) *
          ∏ r ∈ Finset.univ.erase k, (ascPochhammer ℝ (N (σ r))).eval (g r) := by
    rw [← Equiv.prod_comp σ, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [sub_self, zero_sub]
    rfl
  have hden_split :
      (∏ i ∈ Finset.univ.erase (σ k),
          (ascPochhammer ℝ (N' i)).eval (γ i - γ (σ k) - (M : ℝ) + 1)) =
        ∏ r ∈ Finset.univ.erase k, (ascPochhammer ℝ (N' (σ r))).eval (g r + 1) := by
    rw [prod_erase_perm σ k]
  have htop_split : (∏ i : Fin d, g i) =
      (-(M : ℝ)) * ∏ r ∈ Finset.univ.erase k, g r := by
    rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ k)]
    simp [g]
  have hdiag : (ascPochhammer ℝ M).eval (-(M : ℝ)) /
      (((M - 1).factorial : ℝ) * (-1 : ℝ) ^ (M - 1)) = -(M : ℝ) := by
    have hneg : (ascPochhammer ℝ M).eval (-(M : ℝ)) = (-1 : ℝ) ^ M * (M.factorial : ℝ) := by
      have h := ascPochhammer_eval_neg_natCast_of_le (K := ℝ) (le_rfl : M ≤ M)
      simpa using h
    have hfac : (M.factorial : ℝ) = (M : ℝ) * ((M - 1).factorial : ℝ) := by
      rw [← Nat.mul_factorial_pred hk_pos.ne', Nat.cast_mul]
    have hpow : (-1 : ℝ) ^ M = (-1 : ℝ) * (-1 : ℝ) ^ (M - 1) := by
      have hM : M = (M - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
      conv_lhs => rw [hM, pow_add, pow_one]
      ring
    have hne1 : ((M - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (M - 1).factorial_ne_zero
    have hne2 : (-1 : ℝ) ^ (M - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hneg, hfac, hpow, div_eq_iff (mul_ne_zero hne1 hne2)]
    ring
  have hden_ne : ∀ r ∈ Finset.univ.erase k,
      (ascPochhammer ℝ (N' (σ r))).eval (g r + 1) ≠ 0 := fun r hr ↦ by
    have hrk : r ≠ k := Finset.ne_of_mem_erase hr
    exact ascPochhammer_eval_ne_zero_of_not_int (fun z hz ↦
      hγ (σ r) (σ k) (fun heq ↦ hrk (σ.injective heq)) (z + (M : ℤ) - 1) (by
        simp only [g] at hz; push_cast; linarith)) _
  have hterm : ∀ r ∈ Finset.univ.erase k,
      ((ascPochhammer ℝ (N (σ r))).eval (g r)) / ((ascPochhammer ℝ (N' (σ r))).eval (g r + 1)) =
        g r / (if s r then g r + (N (σ r) : ℝ) else 1) := fun r hr ↦ by
    have hrk : r ≠ k := Finset.ne_of_mem_erase hr
    by_cases hsr : s r
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsr h, hs_eq r hrk hsr]
      have hcomm := ascPochhammer_add_one_comm (g r) (N (σ r))
      have hne_s := hden_ne r hr
      rw [hs_eq r hrk hsr] at hne_s
      exact (div_eq_div_iff hne_s (fun hz ↦
        hγ (σ r) (σ k) (fun heq ↦ hrk (σ.injective heq)) ((M : ℤ) - (N (σ r) : ℤ)) (by
          simp only [g] at hz; push_cast; linarith))).mpr hcomm
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsr, div_one, ← hns_eq r hrk hsr,
        Hypergeometric.ascPochhammer_eval_succ_left]
      exact mul_div_cancel_right₀ _ (hden_ne r hr)
  have hquot_prod :
      (∏ r ∈ Finset.univ.erase k, (ascPochhammer ℝ (N (σ r))).eval (g r)) /
          (∏ r ∈ Finset.univ.erase k, (ascPochhammer ℝ (N' (σ r))).eval (g r + 1)) =
        (∏ r ∈ Finset.univ.erase k, g r) /
          (∏ r ∈ (Finset.univ.filter s).erase k, (g r + (N (σ r) : ℝ))) := by
    rw [← Finset.prod_div_distrib, Finset.prod_congr rfl hterm, Finset.prod_div_distrib]
    congr 1
    rw [← Finset.prod_filter s (fun r ↦ g r + (N (σ r) : ℝ))]
    refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
    ext r; simp [Finset.mem_filter, Finset.mem_erase, and_comm]
  rw [hnum_split, hden_split, htop_split]
  calc
    ((ascPochhammer ℝ M).eval (-(M : ℝ)) *
        ∏ r ∈ Finset.univ.erase k, (ascPochhammer ℝ (N (σ r))).eval (g r)) /
      ((∏ r ∈ Finset.univ.erase k, (ascPochhammer ℝ (N' (σ r))).eval (g r + 1)) *
        ((M - 1).factorial : ℝ) * (-1 : ℝ) ^ (M - 1))
      = ((ascPochhammer ℝ M).eval (-(M : ℝ)) / (((M - 1).factorial : ℝ) * (-1 : ℝ) ^ (M - 1))) *
          ((∏ r ∈ Finset.univ.erase k, (ascPochhammer ℝ (N (σ r))).eval (g r)) /
            (∏ r ∈ Finset.univ.erase k, (ascPochhammer ℝ (N' (σ r))).eval (g r + 1))) := by ring
    _ = (-(M : ℝ) * ∏ r ∈ Finset.univ.erase k, g r) /
          ∏ r ∈ (Finset.univ.filter s).erase k, (g r + (N (σ r) : ℝ)) := by
        rw [hdiag, hquot_prod]; ring

private lemma prod_pochhammer_pivot_cancel {d : ℕ} {γ : Fin d → ℝ}
    (hγ : ∀ a b : Fin d, a ≠ b → ∀ z : ℤ, γ a - γ b ≠ (z : ℝ))
    (σ : Equiv.Perm (Fin d)) (N_num N_den : Fin d → ℕ) (j : Fin d) (M : ℕ)
    (hj : N_num (σ j) = M) (hrest : ∀ i : Fin d, i ≠ σ j → N_num i = N_den i) :
    (∏ i : Fin d, (ascPochhammer ℝ (N_num i)).eval (γ i - γ (σ j) - (M : ℝ))) /
        ((∏ i ∈ Finset.univ.erase (σ j),
            (ascPochhammer ℝ (N_den i)).eval (γ i - γ (σ j) - (M : ℝ))) *
          (M.factorial : ℝ) * (-1 : ℝ) ^ M) = 1 := by
  have hnum : (∏ i : Fin d, (ascPochhammer ℝ (N_num i)).eval (γ i - γ (σ j) - (M : ℝ))) =
      ((M.factorial : ℝ) * (-1 : ℝ) ^ M) *
        ∏ i ∈ Finset.univ.erase (σ j),
          (ascPochhammer ℝ (N_den i)).eval (γ i - γ (σ j) - (M : ℝ)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (σ j)), hj, sub_self, zero_sub]
    have hneg : (ascPochhammer ℝ M).eval (-(M : ℝ)) = (M.factorial : ℝ) * (-1 : ℝ) ^ M := by
      have h := ascPochhammer_eval_neg_natCast_of_le (K := ℝ) (le_rfl : M ≤ M)
      simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one] at h
      rw [h, mul_comm]
    rw [hneg]
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦ by rw [hrest i (Finset.ne_of_mem_erase hi)]
  have hden_ne : (∏ i ∈ Finset.univ.erase (σ j),
      (ascPochhammer ℝ (N_den i)).eval (γ i - γ (σ j) - (M : ℝ))) *
      (M.factorial : ℝ) * (-1 : ℝ) ^ M ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ (Nat.cast_ne_zero.mpr M.factorial_ne_zero))
      (pow_ne_zero M (by norm_num))
    exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ ascPochhammer_eval_ne_zero_of_not_int (fun z hz ↦
      hγ i (σ j) (Finset.ne_of_mem_erase hi) (z + (M : ℤ)) (by push_cast; linarith)) _
  rw [hnum, div_eq_one_iff_eq hden_ne]
  ring

end RecurrenceHelpers

/-! ### 2. Explicit Contour-Normalized General Mixed Piñeiro Recurrence Coefficients -/

namespace PineiroParams

section Definitions

/-- Explicit forward recurrence coefficient `b^j_{\vec n, \vec m}` (`j : Fin q`, 0-indexed for
`1 ≤ j ≤ q`) for the contour-normalized mixed Piñeiro polynomials. -/
noncomputable def rawRecurrenceFwdCoeff {p q : ℕ} (P : PineiroParams p q)
    (π_fs : Equiv.Perm (Fin p)) (π_t : Equiv.Perm (Fin q))
    (n : Fin p → ℕ) (m : Fin q → ℕ) (j : Fin q) : ℝ :=
  (∏ i : Fin p,
      ((ascPochhammer ℝ ((n + chainStepVec π_fs (j.1 + 2)) i)).eval
          (P.α i + P.β (π_t j) + (m (π_t j) : ℝ) + 1)) /
        ((ascPochhammer ℝ ((n + chainStepVec π_fs (j.1 + 1)) i)).eval
          (P.α i + P.β (π_t j) + (m (π_t j) : ℝ) + 1))) *
    ∑ k ∈ Finset.univ.filter (j ≤ ·),
      (∏ i : Fin p,
        ((ascPochhammer ℝ (n i)).eval (P.α i + P.β (π_t k) + (m (π_t k) : ℝ))) /
          ((ascPochhammer ℝ ((n + chainStepVec π_fs (j.1 + 2)) i)).eval
            (P.α i + P.β (π_t k) + (m (π_t k) : ℝ) + 1))) *
        ((∏ i : Fin q, (P.β (π_t i) - P.β (π_t k) - (m (π_t k) : ℝ))) /
          (∏ i ∈ (Finset.univ.filter (j ≤ ·)).erase k,
            (P.β (π_t i) - P.β (π_t k) - (m (π_t k) : ℝ) + (m (π_t i) : ℝ))))

/-- Unfolding definition of `rawRecurrenceFwdCoeff`. -/
theorem rawRecurrenceFwdCoeff_def {p q : ℕ} (P : PineiroParams p q)
    (π_fs : Equiv.Perm (Fin p)) (π_t : Equiv.Perm (Fin q))
    (n : Fin p → ℕ) (m : Fin q → ℕ) (j : Fin q) :
    P.rawRecurrenceFwdCoeff π_fs π_t n m j =
      (∏ i : Fin p,
          ((ascPochhammer ℝ ((n + chainStepVec π_fs (j.1 + 2)) i)).eval
              (P.α i + P.β (π_t j) + (m (π_t j) : ℝ) + 1)) /
            ((ascPochhammer ℝ ((n + chainStepVec π_fs (j.1 + 1)) i)).eval
              (P.α i + P.β (π_t j) + (m (π_t j) : ℝ) + 1))) *
        ∑ k ∈ Finset.univ.filter (j ≤ ·),
          (∏ i : Fin p,
            ((ascPochhammer ℝ (n i)).eval (P.α i + P.β (π_t k) + (m (π_t k) : ℝ))) /
              ((ascPochhammer ℝ ((n + chainStepVec π_fs (j.1 + 2)) i)).eval
                (P.α i + P.β (π_t k) + (m (π_t k) : ℝ) + 1))) *
            ((∏ i : Fin q, (P.β (π_t i) - P.β (π_t k) - (m (π_t k) : ℝ))) /
              (∏ i ∈ (Finset.univ.filter (j ≤ ·)).erase k,
                (P.β (π_t i) - P.β (π_t k) - (m (π_t k) : ℝ) + (m (π_t i) : ℝ)))) := by
  rfl

/-- Explicit diagonal recurrence coefficient `b^0_{\vec n, \vec m}` for the contour-normalized mixed
Piñeiro polynomials. -/
noncomputable def rawRecurrenceDiagCoeff {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (π_fs : Equiv.Perm (Fin p)) (π_ft : Equiv.Perm (Fin q))
    (n : Fin p → ℕ) (m : Fin q → ℕ) : ℝ :=
  let g₀ : Fin p := π_fs ⟨0, hp⟩
  let h₀ : Fin q := π_ft ⟨0, hq⟩
  (∏ j : Fin q, (P.α g₀ + P.β j + (n g₀ : ℝ) + 1) /
      (P.α g₀ + P.β j + (n g₀ : ℝ) + (m j : ℝ) + 1)) *
    (∏ i : Fin p, (P.α i - P.α g₀ - (n g₀ : ℝ) - 1) /
      (P.α i - P.α g₀ - (n g₀ : ℝ) + (n i : ℝ) - 1)) +
    ∑ k : Fin p,
      ((P.α g₀ + P.β h₀ + (n g₀ : ℝ) + (m h₀ : ℝ)) /
        ((P.α (π_fs k) + P.β h₀ + (n (π_fs k) : ℝ) + (m h₀ : ℝ) - 1) *
          (P.α g₀ - P.α (π_fs k) - (n (π_fs k) : ℝ) + (n g₀ : ℝ) + 1))) *
      (∏ j : Fin q, (P.α (π_fs k) + P.β j + (n (π_fs k) : ℝ)) /
        (P.α (π_fs k) + P.β j + (n (π_fs k) : ℝ) + (m j : ℝ))) *
      ((∏ i : Fin p, (P.α i - P.α (π_fs k) - (n (π_fs k) : ℝ))) /
        (∏ i ∈ Finset.univ.erase k,
          (P.α (π_fs i) - P.α (π_fs k) - (n (π_fs k) : ℝ) + (n (π_fs i) : ℝ))))

/-- Unfolding definition of `rawRecurrenceDiagCoeff`. -/
theorem rawRecurrenceDiagCoeff_def {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (π_fs : Equiv.Perm (Fin p)) (π_ft : Equiv.Perm (Fin q))
    (n : Fin p → ℕ) (m : Fin q → ℕ) :
    P.rawRecurrenceDiagCoeff hp hq π_fs π_ft n m =
      (∏ j : Fin q, (P.α (π_fs ⟨0, hp⟩) + P.β j + (n (π_fs ⟨0, hp⟩) : ℝ) + 1) /
          (P.α (π_fs ⟨0, hp⟩) + P.β j + (n (π_fs ⟨0, hp⟩) : ℝ) + (m j : ℝ) + 1)) *
        (∏ i : Fin p, (P.α i - P.α (π_fs ⟨0, hp⟩) - (n (π_fs ⟨0, hp⟩) : ℝ) - 1) /
          (P.α i - P.α (π_fs ⟨0, hp⟩) - (n (π_fs ⟨0, hp⟩) : ℝ) + (n i : ℝ) - 1)) +
        ∑ k : Fin p,
          ((P.α (π_fs ⟨0, hp⟩) + P.β (π_ft ⟨0, hq⟩) + (n (π_fs ⟨0, hp⟩) : ℝ) +
              (m (π_ft ⟨0, hq⟩) : ℝ)) /
            ((P.α (π_fs k) + P.β (π_ft ⟨0, hq⟩) + (n (π_fs k) : ℝ) +
                (m (π_ft ⟨0, hq⟩) : ℝ) - 1) *
              (P.α (π_fs ⟨0, hp⟩) - P.α (π_fs k) - (n (π_fs k) : ℝ) +
                (n (π_fs ⟨0, hp⟩) : ℝ) + 1))) *
          (∏ j : Fin q, (P.α (π_fs k) + P.β j + (n (π_fs k) : ℝ)) /
            (P.α (π_fs k) + P.β j + (n (π_fs k) : ℝ) + (m j : ℝ))) *
          ((∏ i : Fin p, (P.α i - P.α (π_fs k) - (n (π_fs k) : ℝ))) /
            (∏ i ∈ Finset.univ.erase k,
              (P.α (π_fs i) - P.α (π_fs k) - (n (π_fs k) : ℝ) + (n (π_fs i) : ℝ)))) := by
  rfl

/-- Explicit backward recurrence coefficient `b^{-i}_{\vec n, \vec m}` (`i : Fin p`, 0-indexed for
`1 ≤ i ≤ p`) for the contour-normalized mixed Piñeiro polynomials. -/
noncomputable def rawRecurrenceBwdCoeff {p q : ℕ} (P : PineiroParams p q)
    (π_s : Equiv.Perm (Fin p)) (π_ft : Equiv.Perm (Fin q))
    (n : Fin p → ℕ) (m : Fin q → ℕ) (i : Fin p) : ℝ :=
  (∏ j : Fin q,
      ((ascPochhammer ℝ ((m - chainStepVec π_ft (i.1 + 1)) j)).eval
          (P.α (π_s i) + P.β j + (n (π_s i) : ℝ))) /
        ((ascPochhammer ℝ ((m - chainStepVec π_ft (i.1 + 2)) j)).eval
          (P.α (π_s i) + P.β j + (n (π_s i) : ℝ)))) *
    ∑ k ∈ Finset.univ.filter (i ≤ ·),
      (∏ j : Fin q,
        ((ascPochhammer ℝ ((m - chainStepVec π_ft (i.1 + 2)) j)).eval
            (P.α (π_s k) + P.β j + (n (π_s k) : ℝ))) /
          ((ascPochhammer ℝ (m j)).eval
            (P.α (π_s k) + P.β j + (n (π_s k) : ℝ) + 1))) *
        ((∏ j : Fin p, (P.α (π_s j) - P.α (π_s k) - (n (π_s k) : ℝ))) /
          (∏ j ∈ (Finset.univ.filter (i ≤ ·)).erase k,
            (P.α (π_s j) - P.α (π_s k) - (n (π_s k) : ℝ) + (n (π_s j) : ℝ))))

/-- Unfolding definition of `rawRecurrenceBwdCoeff`. -/
theorem rawRecurrenceBwdCoeff_def {p q : ℕ} (P : PineiroParams p q)
    (π_s : Equiv.Perm (Fin p)) (π_ft : Equiv.Perm (Fin q))
    (n : Fin p → ℕ) (m : Fin q → ℕ) (i : Fin p) :
    P.rawRecurrenceBwdCoeff π_s π_ft n m i =
      (∏ j : Fin q,
          ((ascPochhammer ℝ ((m - chainStepVec π_ft (i.1 + 1)) j)).eval
              (P.α (π_s i) + P.β j + (n (π_s i) : ℝ))) /
            ((ascPochhammer ℝ ((m - chainStepVec π_ft (i.1 + 2)) j)).eval
              (P.α (π_s i) + P.β j + (n (π_s i) : ℝ)))) *
        ∑ k ∈ Finset.univ.filter (i ≤ ·),
          (∏ j : Fin q,
            ((ascPochhammer ℝ ((m - chainStepVec π_ft (i.1 + 2)) j)).eval
                (P.α (π_s k) + P.β j + (n (π_s k) : ℝ))) /
              ((ascPochhammer ℝ (m j)).eval
                (P.α (π_s k) + P.β j + (n (π_s k) : ℝ) + 1))) *
            ((∏ j : Fin p, (P.α (π_s j) - P.α (π_s k) - (n (π_s k) : ℝ))) /
              (∏ j ∈ (Finset.univ.filter (i ≤ ·)).erase k,
                (P.α (π_s j) - P.α (π_s k) - (n (π_s k) : ℝ) + (n (π_s j) : ℝ)))) := by
  rfl

end Definitions

end PineiroParams

/-! ### 3. Integral-Quotient Identifications -/

section IntegralQuotientIdentifications

namespace PineiroParams

private lemma integral_weightSystem_rpow_typeI {p q : ℕ} (P : PineiroParams p q)
    {n : Fin p → ℕ} {m : Fin q → ℕ} (hmn : multiIndexModulus n = multiIndexModulus m + 1)
    (s : Fin q) (k : ℕ) :
    (∫ x in P.weightSystem.Δ,
        x ^ k * typeILinearForm P.weightSystem.u (P.rawTypeIPoly n m) x *
          P.weightSystem.v s x ∂P.weightSystem.w) =
      (∏ j : Fin q, (ascPochhammer ℝ (m j)).eval (P.β j - P.β s - (k : ℝ))) /
        (∏ i : Fin p, (ascPochhammer ℝ (n i)).eval (P.α i + P.β s + (k : ℝ) + 1)) := by
  rw [P.weightSystem_Δ, P.weightSystem_w, ← P.integral_mellin_rawTypeIPoly hmn s k]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x _ ↦ by
    simp only [P.weightSystem_v]; ring

private lemma integral_weightSystem_rpow_typeII {p q : ℕ} (P : PineiroParams p q)
    {n : Fin p → ℕ} {m : Fin q → ℕ} (hnm : multiIndexModulus m = multiIndexModulus n + 1)
    (s : Fin p) (k : ℕ) :
    (∫ x in P.weightSystem.Δ,
        x ^ k * typeIILinearForm P.weightSystem.v (P.rawTypeIIPoly n m) x *
          P.weightSystem.u s x ∂P.weightSystem.w) =
      (∏ i : Fin p, (ascPochhammer ℝ (n i)).eval (P.α i - P.α s - (k : ℝ))) /
        (∏ j : Fin q, (ascPochhammer ℝ (m j)).eval (P.β j + P.α s + (k : ℝ) + 1)) := by
  rw [P.weightSystem_Δ, P.weightSystem_w, ← P.integral_mellin_rawTypeIIPoly hnm s k]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x _ ↦ by
    simp only [P.weightSystem_u]; ring

/-- Exact biorthogonal integral-quotient formula for `rawRecurrenceFwdCoeff` (`j : Fin q`). -/
theorem rawRecurrenceFwdCoeff_eq_integral_div {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (π_fs : Equiv.Perm (Fin p)) (π_t : Equiv.Perm (Fin q))
    {n : Fin p → ℕ} {m : Fin q → ℕ} (hnm : multiIndexModulus m = multiIndexModulus n + 1)
    (j : Fin q) :
    (∫ x in P.weightSystem.Δ,
        x * typeILinearForm P.weightSystem.u
            (P.rawTypeIPoly (n + chainStepVec π_fs (j.1 + 2)) (m + chainStepVec π_t j.1)) x *
          typeIILinearForm P.weightSystem.v (P.rawTypeIIPoly n m) x ∂P.weightSystem.w) /
      (∫ x in P.weightSystem.Δ,
        typeILinearForm P.weightSystem.u
            (P.rawTypeIPoly (n + chainStepVec π_fs (j.1 + 2)) (m + chainStepVec π_t j.1)) x *
          typeIILinearForm P.weightSystem.v
            (P.rawTypeIIPoly (n + chainStepVec π_fs (j.1 + 1))
              (m + chainStepVec π_t (j.1 + 1))) x ∂P.weightSystem.w) =
      P.rawRecurrenceFwdCoeff π_fs π_t n m j := by
  let n_adj := n + chainStepVec π_fs (j.1 + 2)
  let m_adj := m + chainStepVec π_t j.1
  let n_fwd := n + chainStepVec π_fs (j.1 + 1)
  let m_fwd := m + chainStepVec π_t (j.1 + 1)
  have hmod_adj : multiIndexModulus n_adj = multiIndexModulus m_adj + 1 := by
    rw [multiIndexModulus_add_chainStepVec hp, multiIndexModulus_add_chainStepVec hq]; omega
  have hA_adj := P.isRankOneTypeI_rawTypeIPoly hmod_adj
  rw [recurrence_forward_eq_sum_moments P.weightSystem hq π_t j
    (P.hasMixedDegreeBound_rawTypeIIPoly n m)
    (P.hasMixedDegreeBound_rawTypeIIPoly n_fwd m_fwd) hA_adj]
  let dj : ℕ := m (π_t j)
  have hmj_fwd : m_fwd (π_t j) = dj + 1 := by
    dsimp only [m_fwd, dj, Pi.add_apply]
    rw [chainStepVec_perm_apply_succ hq π_t j j, ite_eq_left le_rfl]
  have hdj_lt : dj < m_fwd (π_t j) := by rw [hmj_fwd]; exact Nat.lt_succ_self dj
  have hB_fwd_coeff :
      polyCoeffInt (P.rawTypeIIPoly n_fwd m_fwd (π_t j)) (dj : ℤ) =
        (∏ i : Fin p, (ascPochhammer ℝ (n_fwd i)).eval (P.α i + P.β (π_t j) + (dj : ℝ) + 1)) /
          ((∏ i ∈ Finset.univ.erase (π_t j),
              (ascPochhammer ℝ (m_fwd i)).eval (P.β i - P.β (π_t j) - (dj : ℝ))) *
            (dj.factorial : ℝ) * (-1 : ℝ) ^ dj) := by
    rw [polyCoeffInt_natCast, P.coeff_rawTypeIIPoly_of_lt n_fwd m_fwd (π_t j) hdj_lt]
    rw [hmj_fwd, show dj + 1 - dj - 1 = 0 by omega, Nat.factorial_zero, Nat.cast_one, mul_one]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ by congr 1; ring
  have hM_fwd :
      (∫ x in P.weightSystem.Δ,
          x ^ dj * typeILinearForm P.weightSystem.u (P.rawTypeIPoly n_adj m_adj) x *
            P.weightSystem.v (π_t j) x ∂P.weightSystem.w) =
        (∏ i : Fin q, (ascPochhammer ℝ (m_adj i)).eval (P.β i - P.β (π_t j) - (dj : ℝ))) /
          (∏ i : Fin p,
            (ascPochhammer ℝ (n_adj i)).eval (P.α i + P.β (π_t j) + (dj : ℝ) + 1)) :=
    P.integral_weightSystem_rpow_typeI hmod_adj (π_t j) dj
  have hq_cancel :
      (∏ i : Fin q, (ascPochhammer ℝ (m_adj i)).eval (P.β i - P.β (π_t j) - (dj : ℝ))) /
          ((∏ i ∈ Finset.univ.erase (π_t j),
              (ascPochhammer ℝ (m_fwd i)).eval (P.β i - P.β (π_t j) - (dj : ℝ))) *
            (dj.factorial : ℝ) * (-1 : ℝ) ^ dj) = 1 := by
    refine prod_pochhammer_pivot_cancel P.β_sub_not_int π_t m_adj m_fwd j dj ?_ ?_
    · dsimp only [m_adj, dj, Pi.add_apply]
      rw [chainStepVec_perm_apply hq π_t j j, ite_eq_right (lt_irrefl j), add_zero]
    · intro i hi
      obtain ⟨r, rfl⟩ := π_t.surjective i
      have hrj : r ≠ j := fun heq ↦ hi (by rw [heq])
      dsimp only [m_adj, m_fwd, Pi.add_apply]
      rw [chainStepVec_perm_apply hq π_t j r, chainStepVec_perm_apply_succ hq π_t j r]
      have hiff : r < j ↔ r ≤ j := ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h hrj⟩
      simp only [hiff]
  have hden_eq :
      (polyCoeffInt (P.rawTypeIIPoly n_fwd m_fwd (π_t j)) (dj : ℤ) *
          ∫ x in P.weightSystem.Δ,
            x ^ dj * typeILinearForm P.weightSystem.u (P.rawTypeIPoly n_adj m_adj) x *
              P.weightSystem.v (π_t j) x ∂P.weightSystem.w) =
        (∏ i : Fin p, (ascPochhammer ℝ (n_fwd i)).eval (P.α i + P.β (π_t j) + (dj : ℝ) + 1)) /
          (∏ i : Fin p,
            (ascPochhammer ℝ (n_adj i)).eval (P.α i + P.β (π_t j) + (dj : ℝ) + 1)) := by
    rw [hB_fwd_coeff, hM_fwd, div_mul_div_comm, mul_comm (∏ i : Fin p, _), ← div_mul_div_comm,
      hq_cancel, one_mul]
  have hinv_den :
      (polyCoeffInt (P.rawTypeIIPoly n_fwd m_fwd (π_t j)) (dj : ℤ) *
          ∫ x in P.weightSystem.Δ,
            x ^ dj * typeILinearForm P.weightSystem.u (P.rawTypeIPoly n_adj m_adj) x *
              P.weightSystem.v (π_t j) x ∂P.weightSystem.w)⁻¹ =
        ∏ i : Fin p,
          ((ascPochhammer ℝ (n_adj i)).eval (P.α i + P.β (π_t j) + (dj : ℝ) + 1)) /
            ((ascPochhammer ℝ (n_fwd i)).eval (P.α i + P.β (π_t j) + (dj : ℝ) + 1)) := by
    rw [hden_eq, inv_div, ← Finset.prod_div_distrib]
  rw [rawRecurrenceFwdCoeff_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hjk : j ≤ k := Finset.mem_filter.mp hk |>.2
  rw [div_eq_mul_inv, hinv_den, mul_comm _ (∏ i : Fin p, _)]
  congr 1
  rcases Nat.eq_zero_or_pos (m (π_t k)) with hmk0 | hmk_pos
  · have hcoeff0 : polyCoeffInt (P.rawTypeIIPoly n m (π_t k)) ((m (π_t k) : ℤ) - 1) = 0 := by
      rw [hmk0]; exact polyCoeffInt_of_lt_zero _ (by omega)
    have hprod0 : (∏ i : Fin q, (P.β (π_t i) - P.β (π_t k) - (m (π_t k) : ℝ))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hmk0]; simp)
    rw [hcoeff0, zero_mul, hprod0, zero_div, mul_zero]
  · let dk : ℕ := m (π_t k)
    have hcoeff_k :
        polyCoeffInt (P.rawTypeIIPoly n m (π_t k)) ((dk : ℤ) - 1) =
          (∏ i : Fin p, (ascPochhammer ℝ (n i)).eval (P.α i + P.β (π_t k) + (dk : ℝ))) /
            ((∏ i ∈ Finset.univ.erase (π_t k),
                (ascPochhammer ℝ (m i)).eval (P.β i - P.β (π_t k) - (dk : ℝ) + 1)) *
              ((dk - 1).factorial : ℝ) * (-1 : ℝ) ^ (dk - 1)) := by
      rw [polyCoeffInt_natCast_sub_one _ hmk_pos,
        P.coeff_rawTypeIIPoly_of_lt n m (π_t k) (Nat.sub_lt hmk_pos zero_lt_one),
        show dk - (dk - 1) - 1 = 0 by omega, Nat.factorial_zero, Nat.cast_one, mul_one,
        show ((dk - 1 : ℕ) : ℝ) = (dk : ℝ) - 1 by rw [Nat.cast_sub hmk_pos, Nat.cast_one]]
      congr 1
      · exact Finset.prod_congr rfl fun i _ ↦ by congr 1; ring
      · congr 2; exact Finset.prod_congr rfl fun i _ ↦ by congr 1; ring
    have hM_k :
        (∫ x in P.weightSystem.Δ,
            x ^ dk * typeILinearForm P.weightSystem.u (P.rawTypeIPoly n_adj m_adj) x *
              P.weightSystem.v (π_t k) x ∂P.weightSystem.w) =
          (∏ i : Fin q, (ascPochhammer ℝ (m_adj i)).eval (P.β i - P.β (π_t k) - (dk : ℝ))) /
            (∏ i : Fin p,
              (ascPochhammer ℝ (n_adj i)).eval (P.α i + P.β (π_t k) + (dk : ℝ) + 1)) :=
      P.integral_weightSystem_rpow_typeI hmod_adj (π_t k) dk
    have hq_quot :=
      prod_pochhammer_fwd_quot P.β_sub_not_int π_t m m_adj (j ≤ ·) k hmk_pos
        (by
          dsimp only [m_adj, Pi.add_apply]
          rw [chainStepVec_perm_apply hq π_t j k, ite_eq_right (not_lt.mpr hjk), add_zero])
        (fun r _ hjr ↦ by
          dsimp only [m_adj, Pi.add_apply]
          rw [chainStepVec_perm_apply hq π_t j r, ite_eq_right (not_lt.mpr hjr), add_zero])
        (fun r _ hnjr ↦ by
          dsimp only [m_adj, Pi.add_apply]
          rw [chainStepVec_perm_apply hq π_t j r, ite_eq_left (lt_of_not_ge hnjr)])
    change (polyCoeffInt (P.rawTypeIIPoly n m (π_t k)) ((dk : ℤ) - 1) *
        ∫ x in P.weightSystem.Δ,
          x ^ dk * typeILinearForm P.weightSystem.u (P.rawTypeIPoly n_adj m_adj) x *
            P.weightSystem.v (π_t k) x ∂P.weightSystem.w) = _
    rw [hcoeff_k, hM_k, div_mul_div_comm, mul_comm (∏ i : Fin p, _), ← div_mul_div_comm,
      hq_quot, Finset.prod_div_distrib]
    dsimp only [dk, n_adj]
    rw [mul_comm]

/-- Exact biorthogonal integral-quotient formula for `rawRecurrenceDiagCoeff`. -/
theorem rawRecurrenceDiagCoeff_eq_integral_div {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (π_fs : Equiv.Perm (Fin p)) (π_ft : Equiv.Perm (Fin q))
    {n : Fin p → ℕ} {m : Fin q → ℕ} (hnm : multiIndexModulus m = multiIndexModulus n + 1)
    (hm1 : chainStepVec π_ft 1 ≤ m) :
    (∫ x in P.weightSystem.Δ,
        x * typeILinearForm P.weightSystem.u
            (P.rawTypeIPoly (n + chainStepVec π_fs 1) (m - chainStepVec π_ft 1)) x *
          typeIILinearForm P.weightSystem.v (P.rawTypeIIPoly n m) x ∂P.weightSystem.w) /
      (∫ x in P.weightSystem.Δ,
        typeILinearForm P.weightSystem.u
            (P.rawTypeIPoly (n + chainStepVec π_fs 1) (m - chainStepVec π_ft 1)) x *
          typeIILinearForm P.weightSystem.v (P.rawTypeIIPoly n m) x ∂P.weightSystem.w) =
      P.rawRecurrenceDiagCoeff hp hq π_fs π_ft n m := by
  let n_diag := n + chainStepVec π_fs 1
  let m_diag := m - chainStepVec π_ft 1
  let g₀ : Fin p := π_fs ⟨0, hp⟩
  let h₀ : Fin q := π_ft ⟨0, hq⟩
  have hm_sub_mod := multiIndexModulus_sub_chainStepVec hq hm1
  have hmod_diag : multiIndexModulus n_diag = multiIndexModulus m_diag + 1 := by
    rw [multiIndexModulus_add_chainStepVec hp, hm_sub_mod.1]; omega
  have hA_ne : P.rawTypeIPoly n_diag m_diag ≠ 0 :=
    P.rawTypeIPoly_ne_zero m_diag (by omega)
  rw [recurrence_diag_eq_sum_moments_typeI P.admissibleATMeasure hp hq π_fs π_ft hnm hm1
    (P.isRankOneTypeII_rawTypeIIPoly hnm) (P.isRankOneTypeI_rawTypeIPoly hmod_diag) hA_ne]
  rw [rawRecurrenceDiagCoeff_def, add_comm]
  have hn_diag_g0 : n_diag g₀ = n g₀ + 1 := by
    dsimp only [n_diag, g₀]
    rw [Pi.add_apply, chainStepVec_one hp π_fs, stdMultiIndex_apply_self]
  have hn_diag_ne : ∀ r : Fin p, r ≠ g₀ → n_diag r = n r := fun r hr ↦ by
    dsimp only [n_diag]
    rw [Pi.add_apply, chainStepVec_one hp π_fs, stdMultiIndex_apply_of_ne hr, add_zero]
  have hm_h0_pos : 0 < m h₀ := by
    have h1 := hm1 h₀
    dsimp only [h₀] at h1
    rwa [chainStepVec_one hq π_ft, stdMultiIndex_apply_self] at h1
  have hm_diag_h0 : m_diag h₀ + 1 = m h₀ := by
    dsimp only [m_diag]
    rw [Pi.sub_apply, chainStepVec_one hq π_ft, show π_ft ⟨0, hq⟩ = h₀ from rfl,
      stdMultiIndex_apply_self]
    exact Nat.sub_add_cancel hm_h0_pos
  have hm_diag_ne : ∀ j : Fin q, j ≠ h₀ → m_diag j = m j := fun j hj ↦ by
    dsimp only [m_diag]
    rw [Pi.sub_apply, chainStepVec_one hq π_ft, stdMultiIndex_apply_of_ne hj, Nat.sub_zero]
  have hM_g0 :
      (∫ x in P.weightSystem.Δ,
          x ^ (n g₀) * typeIILinearForm P.weightSystem.v (P.rawTypeIIPoly n m) x *
            P.weightSystem.u g₀ x ∂P.weightSystem.w) =
        (∏ i : Fin p, (ascPochhammer ℝ (n i)).eval (P.α i - P.α g₀ - (n g₀ : ℝ))) /
          (∏ j : Fin q, (ascPochhammer ℝ (m j)).eval (P.β j + P.α g₀ + (n g₀ : ℝ) + 1)) :=
    P.integral_weightSystem_rpow_typeII hnm g₀ (n g₀)
  have hM_g0_succ :
      (∫ x in P.weightSystem.Δ,
          x ^ (n g₀ + 1) * typeIILinearForm P.weightSystem.v (P.rawTypeIIPoly n m) x *
            P.weightSystem.u g₀ x ∂P.weightSystem.w) =
        (∏ i : Fin p, (ascPochhammer ℝ (n i)).eval (P.α i - P.α g₀ - (n g₀ : ℝ) - 1)) /
          (∏ j : Fin q, (ascPochhammer ℝ (m j)).eval (P.β j + P.α g₀ + (n g₀ : ℝ) + 2)) := by
    rw [P.integral_weightSystem_rpow_typeII hnm g₀ (n g₀ + 1)]
    congr 1 <;> refine Finset.prod_congr rfl fun _ _ ↦ by congr 1; push_cast; ring
  have hterm0 :
      (∫ x in P.weightSystem.Δ,
          x ^ (n g₀ + 1) * typeIILinearForm P.weightSystem.v (P.rawTypeIIPoly n m) x *
            P.weightSystem.u g₀ x ∂P.weightSystem.w) /
        (∫ x in P.weightSystem.Δ,
          x ^ (n g₀) * typeIILinearForm P.weightSystem.v (P.rawTypeIIPoly n m) x *
            P.weightSystem.u g₀ x ∂P.weightSystem.w) =
        (∏ j : Fin q, (P.α g₀ + P.β j + (n g₀ : ℝ) + 1) /
            (P.α g₀ + P.β j + (n g₀ : ℝ) + (m j : ℝ) + 1)) *
          (∏ i : Fin p, (P.α i - P.α g₀ - (n g₀ : ℝ) - 1) /
            (P.α i - P.α g₀ - (n g₀ : ℝ) + (n i : ℝ) - 1)) := by
    rw [hM_g0_succ, hM_g0, div_div_div_comm]
    have hq_ratio :
        (∏ j : Fin q, (ascPochhammer ℝ (m j)).eval (P.β j + P.α g₀ + (n g₀ : ℝ) + 1)) /
            (∏ j : Fin q, (ascPochhammer ℝ (m j)).eval (P.β j + P.α g₀ + (n g₀ : ℝ) + 2)) =
          ∏ j : Fin q, (P.α g₀ + P.β j + (n g₀ : ℝ) + 1) /
            (P.α g₀ + P.β j + (n g₀ : ℝ) + (m j : ℝ) + 1) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hcomm := ascPochhammer_add_one_comm (P.α g₀ + P.β j + (n g₀ : ℝ) + 1) (m j)
      have hden1 : (ascPochhammer ℝ (m j)).eval (P.α g₀ + P.β j + (n g₀ : ℝ) + 1 + 1) ≠ 0 :=
        (ascPochhammer_eval_pos_of_pos
          (by linarith [P.neg_one_lt_add g₀ j, Nat.cast_nonneg (α := ℝ) (n g₀)]) _).ne'
      have hden2 : P.α g₀ + P.β j + (n g₀ : ℝ) + (m j : ℝ) + 1 ≠ 0 := by
        linarith [P.neg_one_lt_add g₀ j, Nat.cast_nonneg (α := ℝ) (n g₀),
          Nat.cast_nonneg (α := ℝ) (m j)]
      rw [show P.β j + P.α g₀ + (n g₀ : ℝ) + 1 = P.α g₀ + P.β j + (n g₀ : ℝ) + 1 by ring,
        show P.β j + P.α g₀ + (n g₀ : ℝ) + 2 = P.α g₀ + P.β j + (n g₀ : ℝ) + 1 + 1 by ring]
      rw [show P.α g₀ + P.β j + (n g₀ : ℝ) + 1 + (m j : ℝ) =
          P.α g₀ + P.β j + (n g₀ : ℝ) + (m j : ℝ) + 1 by ring] at hcomm
      exact (div_eq_div_iff hden1 hden2).mpr hcomm
    have hp_ratio :
        (∏ i : Fin p, (ascPochhammer ℝ (n i)).eval (P.α i - P.α g₀ - (n g₀ : ℝ) - 1)) /
            (∏ i : Fin p, (ascPochhammer ℝ (n i)).eval (P.α i - P.α g₀ - (n g₀ : ℝ))) =
          ∏ i : Fin p, (P.α i - P.α g₀ - (n g₀ : ℝ) - 1) /
            (P.α i - P.α g₀ - (n g₀ : ℝ) + (n i : ℝ) - 1) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hig : i = g₀
      · rw [hig]
        let d := n g₀
        have h1 : (ascPochhammer ℝ d).eval (P.α g₀ - P.α g₀ - (d : ℝ) - 1) =
            (-1 : ℝ) ^ d * ((d + 1).factorial : ℝ) := by
          have h := ascPochhammer_eval_neg_natCast_of_le (K := ℝ) (Nat.le_succ d)
          rw [show (d + 1) - d = 1 by omega, Nat.factorial_one, Nat.cast_one, div_one] at h
          rw [show P.α g₀ - P.α g₀ - (d : ℝ) - 1 = -((d + 1 : ℕ) : ℝ) by push_cast; ring]
          exact h
        have h2 : (ascPochhammer ℝ d).eval (P.α g₀ - P.α g₀ - (d : ℝ)) =
            (-1 : ℝ) ^ d * (d.factorial : ℝ) := by
          have h := ascPochhammer_eval_neg_natCast_of_le (K := ℝ) (le_rfl : d ≤ d)
          rw [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one] at h
          rw [show P.α g₀ - P.α g₀ - (d : ℝ) = -(d : ℝ) by ring]
          exact h
        change (ascPochhammer ℝ d).eval (P.α g₀ - P.α g₀ - (d : ℝ) - 1) /
            (ascPochhammer ℝ d).eval (P.α g₀ - P.α g₀ - (d : ℝ)) =
          (P.α g₀ - P.α g₀ - (d : ℝ) - 1) / (P.α g₀ - P.α g₀ - (d : ℝ) + (d : ℝ) - 1)
        rw [h1, h2, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hfac_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
        have hpow_ne : (-1 : ℝ) ^ d ≠ 0 := pow_ne_zero _ (by norm_num)
        field_simp [hfac_ne, hpow_ne]
        ring
      · have hcomm := ascPochhammer_sub_one_mul (P.α i - P.α g₀ - (n g₀ : ℝ)) (n i)
        have hden1 : (ascPochhammer ℝ (n i)).eval (P.α i - P.α g₀ - (n g₀ : ℝ)) ≠ 0 :=
          ascPochhammer_eval_ne_zero_of_not_int (fun z hz ↦
            P.α_sub_not_int i g₀ hig (z + (n g₀ : ℤ)) (by push_cast; linarith)) _
        have hden2 : P.α i - P.α g₀ - (n g₀ : ℝ) + (n i : ℝ) - 1 ≠ 0 := fun hz ↦
          P.α_sub_not_int i g₀ hig ((n g₀ : ℤ) - (n i : ℤ) + 1) (by push_cast; linarith)
        exact (div_eq_div_iff hden1 hden2).mpr hcomm
    rw [hp_ratio, div_eq_mul_inv, inv_div, hq_ratio, mul_comm]
  rw [hterm0]
  congr 1
  rw [← Equiv.sum_comp π_fs]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let gk : Fin p := π_fs k
  rcases Nat.eq_zero_or_pos (n gk) with hnk0 | hnk_pos
  · have hcoeff0 : polyCoeffInt (P.rawTypeIPoly n_diag m_diag gk) ((n gk : ℤ) - 1) = 0 := by
      rw [hnk0]; exact polyCoeffInt_of_lt_zero _ (by omega)
    have hprod0 : (∏ i : Fin p, (P.α i - P.α gk - (n gk : ℝ))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ gk) (by rw [hnk0]; simp)
    rw [hcoeff0, zero_div, zero_mul, hprod0, zero_div, mul_zero]
  · let dk : ℕ := n gk
    let d0 : ℕ := n g₀
    have hg0_coeff :
        polyCoeffInt (P.rawTypeIPoly n_diag m_diag g₀) (d0 : ℤ) =
          (∏ j : Fin q,
              (ascPochhammer ℝ (m_diag j)).eval (P.α g₀ + P.β j + (d0 : ℝ) + 1)) /
            ((∏ r ∈ Finset.univ.erase g₀,
                (ascPochhammer ℝ (n r)).eval (P.α r - P.α g₀ - (d0 : ℝ))) *
              (d0.factorial : ℝ) * (-1 : ℝ) ^ d0) := by
      rw [polyCoeffInt_natCast,
        P.coeff_rawTypeIPoly_of_lt n_diag m_diag g₀ (by rw [hn_diag_g0]; exact Nat.lt_succ_self d0)]
      rw [hn_diag_g0, show d0 + 1 - d0 - 1 = 0 by omega, Nat.factorial_zero, Nat.cast_one, mul_one]
      congr 1
      · exact Finset.prod_congr rfl fun j _ ↦ by congr 1; ring
      · congr 2; exact Finset.prod_congr rfl fun r hr ↦ by
          rw [hn_diag_ne r (Finset.ne_of_mem_erase hr)]
    have hgk_lt : dk - 1 < n_diag gk := by
      by_cases hkg : gk = g₀
      · dsimp only [dk, d0]; rw [hkg, hn_diag_g0]; omega
      · rw [hn_diag_ne gk hkg]; exact Nat.sub_lt hnk_pos zero_lt_one
    have hgk_sub_fac : ((n_diag gk - (dk - 1) - 1).factorial : ℝ) = 1 := by
      by_cases hkg : gk = g₀
      · have hsub : n_diag gk - (dk - 1) - 1 = 1 := by
          have hpos0 : 0 < n g₀ := hkg ▸ hnk_pos
          dsimp only [dk]; rw [hkg, hn_diag_g0]; omega
        rw [hsub, Nat.factorial_one, Nat.cast_one]
      · have hsub : n_diag gk - (dk - 1) - 1 = 0 := by
          rw [hn_diag_ne gk hkg]; dsimp only [dk]; omega
        rw [hsub, Nat.factorial_zero, Nat.cast_one]
    have hgk_coeff :
        polyCoeffInt (P.rawTypeIPoly n_diag m_diag gk) ((dk : ℤ) - 1) =
          (∏ j : Fin q, (ascPochhammer ℝ (m_diag j)).eval (P.α gk + P.β j + (dk : ℝ))) /
            ((∏ r ∈ Finset.univ.erase gk,
                (ascPochhammer ℝ (n_diag r)).eval (P.α r - P.α gk - (dk : ℝ) + 1)) *
              ((dk - 1).factorial : ℝ) * (-1 : ℝ) ^ (dk - 1)) := by
      rw [polyCoeffInt_natCast_sub_one _ hnk_pos,
        P.coeff_rawTypeIPoly_of_lt n_diag m_diag gk hgk_lt, hgk_sub_fac,
        show ((dk - 1 : ℕ) : ℝ) = (dk : ℝ) - 1 by rw [Nat.cast_sub hnk_pos, Nat.cast_one]]
      congr 1
      · exact Finset.prod_congr rfl fun j _ ↦ by congr 1; ring
      · rw [mul_assoc _ _ 1, mul_one]; congr 2
        exact Finset.prod_congr rfl fun r _ ↦ by congr 1; ring
    have hM_gk :
        (∫ x in P.weightSystem.Δ,
            x ^ dk * typeIILinearForm P.weightSystem.v (P.rawTypeIIPoly n m) x *
              P.weightSystem.u gk x ∂P.weightSystem.w) =
          (∏ i : Fin p, (ascPochhammer ℝ (n i)).eval (P.α i - P.α gk - (dk : ℝ))) /
            (∏ j : Fin q, (ascPochhammer ℝ (m j)).eval (P.β j + P.α gk + (dk : ℝ) + 1)) :=
      P.integral_weightSystem_rpow_typeII hnm gk dk
    have hq_g0_cancel :
        (∏ j : Fin q, (ascPochhammer ℝ (m j)).eval (P.β j + P.α g₀ + (d0 : ℝ) + 1)) /
            (∏ j : Fin q,
              (ascPochhammer ℝ (m_diag j)).eval (P.α g₀ + P.β j + (d0 : ℝ) + 1)) =
          P.α g₀ + P.β h₀ + (d0 : ℝ) + (m h₀ : ℝ) := by
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ h₀),
        ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ h₀)]
      have hprod_eq :
          (∏ j ∈ Finset.univ.erase h₀,
              (ascPochhammer ℝ (m j)).eval (P.β j + P.α g₀ + (d0 : ℝ) + 1)) =
            ∏ j ∈ Finset.univ.erase h₀,
              (ascPochhammer ℝ (m_diag j)).eval (P.α g₀ + P.β j + (d0 : ℝ) + 1) :=
        Finset.prod_congr rfl fun j hj ↦ by
          rw [hm_diag_ne j (Finset.ne_of_mem_erase hj), add_comm (P.β j) (P.α g₀)]
      have hprod_ne :
          (∏ j ∈ Finset.univ.erase h₀,
              (ascPochhammer ℝ (m_diag j)).eval (P.α g₀ + P.β j + (d0 : ℝ) + 1)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ (ascPochhammer_eval_pos_of_pos
          (by linarith [P.neg_one_lt_add g₀ j, Nat.cast_nonneg (α := ℝ) d0]) _).ne'
      have hh0_ne :
          (ascPochhammer ℝ (m_diag h₀)).eval (P.α g₀ + P.β h₀ + (d0 : ℝ) + 1) ≠ 0 :=
        (ascPochhammer_eval_pos_of_pos
          (by linarith [P.neg_one_lt_add g₀ h₀, Nat.cast_nonneg (α := ℝ) d0]) _).ne'
      conv_lhs =>
        rw [hprod_eq, mul_div_mul_left _ _ hprod_ne, show P.β h₀ + P.α g₀ + (d0 : ℝ) + 1 =
            P.α g₀ + P.β h₀ + (d0 : ℝ) + 1 by ring, ← hm_diag_h0, ascPochhammer_succ_eval,
          mul_div_cancel_left₀ _ hh0_ne, show ((m_diag h₀ : ℕ) : ℝ) = (m h₀ : ℝ) - 1 by
            rw [← hm_diag_h0, Nat.cast_add, Nat.cast_one]; ring]
      ring
    have hp_g0_cancel :
        ((∏ r ∈ Finset.univ.erase g₀,
              (ascPochhammer ℝ (n r)).eval (P.α r - P.α g₀ - (d0 : ℝ))) *
            (d0.factorial : ℝ) * (-1 : ℝ) ^ d0) /
          (∏ i : Fin p, (ascPochhammer ℝ (n i)).eval (P.α i - P.α g₀ - (d0 : ℝ))) = 1 := by
      have hnum_eq := prod_pochhammer_pivot_cancel P.α_sub_not_int π_fs n n ⟨0, hp⟩ d0 rfl
        (fun _ _ ↦ rfl)
      have hinv := congrArg Inv.inv hnum_eq
      rwa [inv_div, inv_one] at hinv
    have hq_gk_ratio :
        (∏ j : Fin q, (ascPochhammer ℝ (m_diag j)).eval (P.α gk + P.β j + (dk : ℝ))) /
            (∏ j : Fin q, (ascPochhammer ℝ (m j)).eval (P.β j + P.α gk + (dk : ℝ) + 1)) =
          (P.α gk + P.β h₀ + (dk : ℝ) + (m h₀ : ℝ) - 1)⁻¹ *
            ∏ j : Fin q, (P.α gk + P.β j + (dk : ℝ)) /
              (P.α gk + P.β j + (dk : ℝ) + (m j : ℝ)) := by
      have hsplit_num :
          (∏ j : Fin q, (ascPochhammer ℝ (m_diag j)).eval (P.α gk + P.β j + (dk : ℝ))) =
            (ascPochhammer ℝ (m_diag h₀)).eval (P.α gk + P.β h₀ + (dk : ℝ)) *
              ∏ j ∈ Finset.univ.erase h₀,
                (ascPochhammer ℝ (m j)).eval (P.α gk + P.β j + (dk : ℝ)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ h₀)]
        congr 1; exact Finset.prod_congr rfl fun j hj ↦ by
          rw [hm_diag_ne j (Finset.ne_of_mem_erase hj)]
      have hsplit_den :
          (∏ j : Fin q, (ascPochhammer ℝ (m j)).eval (P.β j + P.α gk + (dk : ℝ) + 1)) =
            (ascPochhammer ℝ (m h₀)).eval (P.α gk + P.β h₀ + (dk : ℝ) + 1) *
              ∏ j ∈ Finset.univ.erase h₀,
                (ascPochhammer ℝ (m j)).eval (P.α gk + P.β j + (dk : ℝ) + 1) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ h₀)]
        congr 1
        · congr 1; ring
        · exact Finset.prod_congr rfl fun j _ ↦ by congr 1; ring
      have hquot_h0 :
          (ascPochhammer ℝ (m_diag h₀)).eval (P.α gk + P.β h₀ + (dk : ℝ)) /
              (ascPochhammer ℝ (m h₀)).eval (P.α gk + P.β h₀ + (dk : ℝ) + 1) =
            (P.α gk + P.β h₀ + (dk : ℝ) + (m h₀ : ℝ) - 1)⁻¹ *
              ((P.α gk + P.β h₀ + (dk : ℝ)) / (P.α gk + P.β h₀ + (dk : ℝ) + (m h₀ : ℝ))) := by
        have hm0_succ : m h₀ = m_diag h₀ + 1 := hm_diag_h0.symm
        let u := P.α gk + P.β h₀ + (dk : ℝ)
        have hden2 : u + (m h₀ : ℝ) - 1 ≠ 0 := by
          have hm_ge : (1 : ℝ) ≤ m h₀ := by exact_mod_cast hm_h0_pos
          linarith [P.neg_one_lt_add gk h₀, show (1 : ℝ) ≤ dk by exact_mod_cast hnk_pos]
        have hden3 : u + (m h₀ : ℝ) ≠ 0 := by
          have hm_ge : (1 : ℝ) ≤ m h₀ := by exact_mod_cast hm_h0_pos
          linarith [P.neg_one_lt_add gk h₀, show (1 : ℝ) ≤ dk by exact_mod_cast hnk_pos]
        conv_lhs => rw [hm0_succ, ascPochhammer_succ_eval]
        have hm_diag_real : ((m_diag h₀ : ℕ) : ℝ) = (m h₀ : ℝ) - 1 := by
          rw [← hm_diag_h0, Nat.cast_add, Nat.cast_one]; ring
        have hcomm := ascPochhammer_add_one_comm u (m_diag h₀)
        have hpow_ne : (ascPochhammer ℝ (m_diag h₀)).eval (u + 1) ≠ 0 := by
          have hu_pos : 0 < u + 1 := by
            linarith [P.neg_one_lt_add gk h₀, show (1 : ℝ) ≤ dk by exact_mod_cast hnk_pos]
          exact (ascPochhammer_eval_pos_of_pos hu_pos _).ne'
        rw [hm_diag_real] at hcomm
        have hstep1 : (ascPochhammer ℝ (m_diag h₀)).eval u /
            (ascPochhammer ℝ (m_diag h₀)).eval (u + 1) = u / (u + (m h₀ : ℝ) - 1) :=
          (div_eq_div_iff hpow_ne hden2).mpr (by linarith)
        conv_lhs =>
          rw [show (ascPochhammer ℝ (m_diag h₀)).eval (u + 1) * (u + 1 + (m_diag h₀ : ℝ)) =
              (ascPochhammer ℝ (m_diag h₀)).eval (u + 1) * (u + (m h₀ : ℝ)) by
            rw [hm_diag_real]; ring]
          rw [← div_div, hstep1]
        dsimp only [u] at hden2 hden3 ⊢
        field_simp [hden2, hden3]
      have hquot_rest :
          (∏ j ∈ Finset.univ.erase h₀,
              (ascPochhammer ℝ (m j)).eval (P.α gk + P.β j + (dk : ℝ))) /
            (∏ j ∈ Finset.univ.erase h₀,
              (ascPochhammer ℝ (m j)).eval (P.α gk + P.β j + (dk : ℝ) + 1)) =
            ∏ j ∈ Finset.univ.erase h₀, (P.α gk + P.β j + (dk : ℝ)) /
              (P.α gk + P.β j + (dk : ℝ) + (m j : ℝ)) := by
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hcomm := ascPochhammer_add_one_comm (P.α gk + P.β j + (dk : ℝ)) (m j)
        have hden1 : (ascPochhammer ℝ (m j)).eval (P.α gk + P.β j + (dk : ℝ) + 1) ≠ 0 :=
          (ascPochhammer_eval_pos_of_pos
            (by linarith [P.neg_one_lt_add gk j, Nat.cast_nonneg (α := ℝ) dk]) _).ne'
        have hden2 : P.α gk + P.β j + (dk : ℝ) + (m j : ℝ) ≠ 0 := by
          linarith [P.neg_one_lt_add gk j, show (1 : ℝ) ≤ dk by exact_mod_cast hnk_pos,
            Nat.cast_nonneg (α := ℝ) (m j)]
        exact (div_eq_div_iff hden1 hden2).mpr hcomm
      rw [hsplit_num, hsplit_den, ← div_mul_div_comm, hquot_h0, hquot_rest, mul_assoc]
      congr 1
      exact Finset.mul_prod_erase Finset.univ
        (fun j ↦ (P.α gk + P.β j + (dk : ℝ)) / (P.α gk + P.β j + (dk : ℝ) + (m j : ℝ)))
        (Finset.mem_univ h₀)
    have hp_gk_ratio :
        (∏ i : Fin p, (ascPochhammer ℝ (n i)).eval (P.α i - P.α gk - (dk : ℝ))) /
            ((∏ r ∈ Finset.univ.erase gk,
                (ascPochhammer ℝ (n_diag r)).eval (P.α r - P.α gk - (dk : ℝ) + 1)) *
              ((dk - 1).factorial : ℝ) * (-1 : ℝ) ^ (dk - 1)) =
          (P.α g₀ - P.α gk - (dk : ℝ) + (d0 : ℝ) + 1)⁻¹ *
            ((∏ i : Fin p, (P.α i - P.α gk - (dk : ℝ))) /
              (∏ i ∈ Finset.univ.erase k,
                (P.α (π_fs i) - P.α gk - (dk : ℝ) + (n (π_fs i) : ℝ)))) := by
      let extra : ℝ := P.α g₀ - P.α gk - (dk : ℝ) + (d0 : ℝ) + 1
      have hbase := prod_pochhammer_fwd_quot P.α_sub_not_int π_fs n n (fun _ ↦ True) k hnk_pos
        rfl (fun _ _ _ ↦ rfl) (fun _ _ h ↦ (h trivial).elim)
      simp only [Finset.filter_true] at hbase
      rw [Equiv.prod_comp π_fs (fun i ↦ P.α i - P.α gk - (dk : ℝ))] at hbase
      by_cases hkg : gk = g₀
      · have hextra_one : P.α g₀ - P.α gk - (dk : ℝ) + (d0 : ℝ) + 1 = 1 := by
          simp only [hkg, d0, dk]; ring
        rw [hextra_one, inv_one, one_mul, ← hbase]
        congr 2; congr 1
        exact Finset.prod_congr rfl fun r hr ↦ by
          rw [hn_diag_ne r (hkg ▸ Finset.ne_of_mem_erase hr)]
      · have hg0_mem : g₀ ∈ Finset.univ.erase gk :=
          Finset.mem_erase.mpr ⟨Ne.symm hkg, Finset.mem_univ g₀⟩
        have hsplit_den :
            (∏ r ∈ Finset.univ.erase gk,
                (ascPochhammer ℝ (n_diag r)).eval (P.α r - P.α gk - (dk : ℝ) + 1)) =
              extra * ∏ r ∈ Finset.univ.erase gk,
                (ascPochhammer ℝ (n r)).eval (P.α r - P.α gk - (dk : ℝ) + 1) := by
          rw [← Finset.mul_prod_erase (Finset.univ.erase gk) _ hg0_mem,
            ← Finset.mul_prod_erase (Finset.univ.erase gk)
              (fun r ↦ (ascPochhammer ℝ (n r)).eval (P.α r - P.α gk - (dk : ℝ) + 1)) hg0_mem,
            hn_diag_g0, ascPochhammer_succ_eval]
          have hrest :
              (∏ r ∈ (Finset.univ.erase gk).erase g₀,
                  (ascPochhammer ℝ (n_diag r)).eval (P.α r - P.α gk - (dk : ℝ) + 1)) =
                ∏ r ∈ (Finset.univ.erase gk).erase g₀,
                  (ascPochhammer ℝ (n r)).eval (P.α r - P.α gk - (dk : ℝ) + 1) :=
            Finset.prod_congr rfl fun r hr ↦ by
              rw [hn_diag_ne r (Finset.ne_of_mem_erase hr)]
          rw [hrest, show P.α g₀ - P.α gk - (dk : ℝ) + 1 + (d0 : ℝ) = extra by
            simp only [extra, d0]; ring]
          ring
        rw [hsplit_den, show (extra * ∏ r ∈ Finset.univ.erase gk,
            (ascPochhammer ℝ (n r)).eval (P.α r - P.α gk - (dk : ℝ) + 1)) *
            ((dk - 1).factorial : ℝ) * (-1 : ℝ) ^ (dk - 1) =
          extra * ((∏ r ∈ Finset.univ.erase gk,
            (ascPochhammer ℝ (n r)).eval (P.α r - P.α gk - (dk : ℝ) + 1)) *
            ((dk - 1).factorial : ℝ) * (-1 : ℝ) ^ (dk - 1)) by ring,
          div_mul_eq_div_div, div_eq_inv_mul _ extra, mul_div_assoc, hbase]
    change (polyCoeffInt (P.rawTypeIPoly n_diag m_diag gk) ((dk : ℤ) - 1) /
        polyCoeffInt (P.rawTypeIPoly n_diag m_diag g₀) (d0 : ℤ)) *
        ((∫ x in P.weightSystem.Δ, x ^ dk * typeIILinearForm P.weightSystem.v
            (P.rawTypeIIPoly n m) x * P.weightSystem.u gk x ∂P.weightSystem.w) /
          (∫ x in P.weightSystem.Δ, x ^ d0 * typeIILinearForm P.weightSystem.v
            (P.rawTypeIIPoly n m) x * P.weightSystem.u g₀ x ∂P.weightSystem.w)) = _
    rw [hgk_coeff, hg0_coeff, hM_gk, hM_g0]
    calc
      (((∏ j : Fin q, (ascPochhammer ℝ (m_diag j)).eval (P.α gk + P.β j + (dk : ℝ))) /
            ((∏ r ∈ Finset.univ.erase gk,
                (ascPochhammer ℝ (n_diag r)).eval (P.α r - P.α gk - (dk : ℝ) + 1)) *
              ((dk - 1).factorial : ℝ) * (-1 : ℝ) ^ (dk - 1))) /
          ((∏ j : Fin q, (ascPochhammer ℝ (m_diag j)).eval (P.α g₀ + P.β j + (d0 : ℝ) + 1)) /
            ((∏ r ∈ Finset.univ.erase g₀,
                (ascPochhammer ℝ (n r)).eval (P.α r - P.α g₀ - (d0 : ℝ))) *
              (d0.factorial : ℝ) * (-1 : ℝ) ^ d0))) *
        (((∏ i : Fin p, (ascPochhammer ℝ (n i)).eval (P.α i - P.α gk - (dk : ℝ))) /
            (∏ j : Fin q, (ascPochhammer ℝ (m j)).eval (P.β j + P.α gk + (dk : ℝ) + 1))) /
          ((∏ i : Fin p, (ascPochhammer ℝ (n i)).eval (P.α i - P.α g₀ - (d0 : ℝ))) /
            (∏ j : Fin q, (ascPochhammer ℝ (m j)).eval (P.β j + P.α g₀ + (d0 : ℝ) + 1))))
        = (((∏ j : Fin q, (ascPochhammer ℝ (m j)).eval (P.β j + P.α g₀ + (d0 : ℝ) + 1)) /
              (∏ j : Fin q, (ascPochhammer ℝ (m_diag j)).eval (P.α g₀ + P.β j + (d0 : ℝ) + 1))) *
            (((∏ r ∈ Finset.univ.erase g₀,
                  (ascPochhammer ℝ (n r)).eval (P.α r - P.α g₀ - (d0 : ℝ))) *
                (d0.factorial : ℝ) * (-1 : ℝ) ^ d0) /
              (∏ i : Fin p, (ascPochhammer ℝ (n i)).eval (P.α i - P.α g₀ - (d0 : ℝ))))) *
          ((∏ j : Fin q, (ascPochhammer ℝ (m_diag j)).eval (P.α gk + P.β j + (dk : ℝ))) /
            (∏ j : Fin q, (ascPochhammer ℝ (m j)).eval (P.β j + P.α gk + (dk : ℝ) + 1))) *
          ((∏ i : Fin p, (ascPochhammer ℝ (n i)).eval (P.α i - P.α gk - (dk : ℝ))) /
            ((∏ r ∈ Finset.univ.erase gk,
                (ascPochhammer ℝ (n_diag r)).eval (P.α r - P.α gk - (dk : ℝ) + 1)) *
              ((dk - 1).factorial : ℝ) * (-1 : ℝ) ^ (dk - 1))) := by
          simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
      _ = (P.α g₀ + P.β h₀ + (d0 : ℝ) + (m h₀ : ℝ)) *
            ((P.α gk + P.β h₀ + (dk : ℝ) + (m h₀ : ℝ) - 1)⁻¹ *
              ∏ j : Fin q, (P.α gk + P.β j + (dk : ℝ)) /
                (P.α gk + P.β j + (dk : ℝ) + (m j : ℝ))) *
            ((P.α g₀ - P.α gk - (dk : ℝ) + (d0 : ℝ) + 1)⁻¹ *
              ((∏ i : Fin p, (P.α i - P.α gk - (dk : ℝ))) /
                (∏ i ∈ Finset.univ.erase k,
                  (P.α (π_fs i) - P.α gk - (dk : ℝ) + (n (π_fs i) : ℝ))))) := by
          rw [hq_g0_cancel, hp_g0_cancel, mul_one, hq_gk_ratio, hp_gk_ratio]
      _ = _ := by
          dsimp only [dk, d0, gk, g₀, h₀]
          have hinv_prod :
              (P.α (π_fs k) + P.β (π_ft ⟨0, hq⟩) + (n (π_fs k) : ℝ) +
                  (m (π_ft ⟨0, hq⟩) : ℝ) - 1)⁻¹ *
                (P.α (π_fs ⟨0, hp⟩) - P.α (π_fs k) - (n (π_fs k) : ℝ) +
                  (n (π_fs ⟨0, hp⟩) : ℝ) + 1)⁻¹ =
              ((P.α (π_fs k) + P.β (π_ft ⟨0, hq⟩) + (n (π_fs k) : ℝ) +
                  (m (π_ft ⟨0, hq⟩) : ℝ) - 1) *
                (P.α (π_fs ⟨0, hp⟩) - P.α (π_fs k) - (n (π_fs k) : ℝ) +
                  (n (π_fs ⟨0, hp⟩) : ℝ) + 1))⁻¹ := (mul_inv _ _).symm
          rw [mul_assoc (P.α (π_fs ⟨0, hp⟩) + P.β (π_ft ⟨0, hq⟩) +
              (n (π_fs ⟨0, hp⟩) : ℝ) + (m (π_ft ⟨0, hq⟩) : ℝ))]
          calc
            (P.α (π_fs ⟨0, hp⟩) + P.β (π_ft ⟨0, hq⟩) +
                  (n (π_fs ⟨0, hp⟩) : ℝ) + (m (π_ft ⟨0, hq⟩) : ℝ)) *
                (((P.α (π_fs k) + P.β (π_ft ⟨0, hq⟩) + (n (π_fs k) : ℝ) +
                      (m (π_ft ⟨0, hq⟩) : ℝ) - 1)⁻¹ *
                    ∏ j : Fin q, (P.α (π_fs k) + P.β j + (n (π_fs k) : ℝ)) /
                      (P.α (π_fs k) + P.β j + (n (π_fs k) : ℝ) + (m j : ℝ))) *
                  ((P.α (π_fs ⟨0, hp⟩) - P.α (π_fs k) - (n (π_fs k) : ℝ) +
                      (n (π_fs ⟨0, hp⟩) : ℝ) + 1)⁻¹ *
                    ((∏ i : Fin p, (P.α i - P.α (π_fs k) - (n (π_fs k) : ℝ))) /
                      (∏ i ∈ Finset.univ.erase k,
                        (P.α (π_fs i) - P.α (π_fs k) - (n (π_fs k) : ℝ) +
                          (n (π_fs i) : ℝ))))))
              = ((P.α (π_fs ⟨0, hp⟩) + P.β (π_ft ⟨0, hq⟩) +
                    (n (π_fs ⟨0, hp⟩) : ℝ) + (m (π_ft ⟨0, hq⟩) : ℝ)) *
                  ((P.α (π_fs k) + P.β (π_ft ⟨0, hq⟩) + (n (π_fs k) : ℝ) +
                        (m (π_ft ⟨0, hq⟩) : ℝ) - 1)⁻¹ *
                      (P.α (π_fs ⟨0, hp⟩) - P.α (π_fs k) - (n (π_fs k) : ℝ) +
                        (n (π_fs ⟨0, hp⟩) : ℝ) + 1)⁻¹)) *
                  (∏ j : Fin q, (P.α (π_fs k) + P.β j + (n (π_fs k) : ℝ)) /
                    (P.α (π_fs k) + P.β j + (n (π_fs k) : ℝ) + (m j : ℝ))) *
                  ((∏ i : Fin p, (P.α i - P.α (π_fs k) - (n (π_fs k) : ℝ))) /
                    (∏ i ∈ Finset.univ.erase k,
                      (P.α (π_fs i) - P.α (π_fs k) - (n (π_fs k) : ℝ) +
                        (n (π_fs i) : ℝ)))) := by ring
            _ = ((P.α (π_fs ⟨0, hp⟩) + P.β (π_ft ⟨0, hq⟩) +
                    (n (π_fs ⟨0, hp⟩) : ℝ) + (m (π_ft ⟨0, hq⟩) : ℝ)) /
                  ((P.α (π_fs k) + P.β (π_ft ⟨0, hq⟩) + (n (π_fs k) : ℝ) +
                      (m (π_ft ⟨0, hq⟩) : ℝ) - 1) *
                    (P.α (π_fs ⟨0, hp⟩) - P.α (π_fs k) - (n (π_fs k) : ℝ) +
                      (n (π_fs ⟨0, hp⟩) : ℝ) + 1))) *
                  (∏ j : Fin q, (P.α (π_fs k) + P.β j + (n (π_fs k) : ℝ)) /
                    (P.α (π_fs k) + P.β j + (n (π_fs k) : ℝ) + (m j : ℝ))) *
                  ((∏ i : Fin p, (P.α i - P.α (π_fs k) - (n (π_fs k) : ℝ))) /
                    (∏ i ∈ Finset.univ.erase k,
                      (P.α (π_fs i) - P.α (π_fs k) - (n (π_fs k) : ℝ) +
                        (n (π_fs i) : ℝ)))) := by
                rw [hinv_prod, ← div_eq_mul_inv]
            _ = _ := by ring

/-- Exact biorthogonal integral-quotient formula for `rawRecurrenceBwdCoeff` (`i : Fin p`). -/
theorem rawRecurrenceBwdCoeff_eq_integral_div {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (π_s : Equiv.Perm (Fin p)) (π_ft : Equiv.Perm (Fin q))
    {n : Fin p → ℕ} {m : Fin q → ℕ} (hnm : multiIndexModulus m = multiIndexModulus n + 1)
    (i : Fin p) (hs_le : chainStepVec π_s (i.1 + 1) ≤ n)
    (hft_le : chainStepVec π_ft (i.1 + 2) ≤ m) :
    (∫ x in P.weightSystem.Δ,
        x * typeILinearForm P.weightSystem.u
            (P.rawTypeIPoly (n - chainStepVec π_s i.1) (m - chainStepVec π_ft (i.1 + 2))) x *
          typeIILinearForm P.weightSystem.v (P.rawTypeIIPoly n m) x ∂P.weightSystem.w) /
      (∫ x in P.weightSystem.Δ,
        typeILinearForm P.weightSystem.u
            (P.rawTypeIPoly (n - chainStepVec π_s i.1) (m - chainStepVec π_ft (i.1 + 2))) x *
          typeIILinearForm P.weightSystem.v
            (P.rawTypeIIPoly (n - chainStepVec π_s (i.1 + 1))
              (m - chainStepVec π_ft (i.1 + 1))) x ∂P.weightSystem.w) =
      P.rawRecurrenceBwdCoeff π_s π_ft n m i := by
  let n_bwd := n - chainStepVec π_s (i.1 + 1)
  let m_bwd := m - chainStepVec π_ft (i.1 + 1)
  let n_adj := n - chainStepVec π_s i.1
  let m_adj := m - chainStepVec π_ft (i.1 + 2)
  have hs0_le : chainStepVec π_s i.1 ≤ n := (chainStepVec_mono π_s (Nat.le_succ _)).trans hs_le
  have hft1_le : chainStepVec π_ft (i.1 + 1) ≤ m :=
    (chainStepVec_mono π_ft (Nat.le_succ _)).trans hft_le
  have hmod_bwd : multiIndexModulus m_bwd = multiIndexModulus n_bwd + 1 := by
    have h1 := multiIndexModulus_sub_chainStepVec hp hs_le
    have h2 := multiIndexModulus_sub_chainStepVec hq hft1_le
    rw [h1.1, h2.1]; omega
  have hmod_adj : multiIndexModulus n_adj = multiIndexModulus m_adj + 1 := by
    have h1 := multiIndexModulus_sub_chainStepVec hp hs0_le
    have h2 := multiIndexModulus_sub_chainStepVec hq hft_le
    rw [h1.1, h2.1]; omega
  rw [recurrence_backward_eq_sum_moments P.weightSystem hp π_s i hs_le
    (P.isRankOneTypeII_rawTypeIIPoly hnm) (P.isRankOneTypeII_rawTypeIIPoly hmod_bwd)
    (P.hasMixedDegreeBound_rawTypeIPoly n_adj m_adj)]
  let di : ℕ := n (π_s i)
  have hdi_pos : 0 < di := by
    have h1 := hs_le (π_s i)
    rw [chainStepVec_perm_apply_succ hp π_s i i, ite_eq_left le_rfl] at h1
    exact h1
  have hni_adj : n_adj (π_s i) = di := by
    dsimp only [n_adj, di, Pi.sub_apply]
    rw [chainStepVec_perm_apply hp π_s i i, ite_eq_right (lt_irrefl i), Nat.sub_zero]
  have hni_bwd : n_bwd (π_s i) = di - 1 := by
    dsimp only [n_bwd, di, Pi.sub_apply]
    rw [chainStepVec_perm_apply_succ hp π_s i i, ite_eq_left le_rfl]
  have hA_i_coeff :
      polyCoeffInt (P.rawTypeIPoly n_adj m_adj (π_s i)) ((di : ℤ) - 1) =
        (∏ j : Fin q,
            (ascPochhammer ℝ (m_adj j)).eval (P.α (π_s i) + P.β j + (di : ℝ))) /
          ((∏ j ∈ Finset.univ.erase (π_s i),
              (ascPochhammer ℝ (n_adj j)).eval (P.α j - P.α (π_s i) - (di : ℝ) + 1)) *
            ((di - 1).factorial : ℝ) * (-1 : ℝ) ^ (di - 1)) := by
    rw [polyCoeffInt_natCast_sub_one _ hdi_pos,
      P.coeff_rawTypeIPoly_of_lt n_adj m_adj (π_s i)
        (by rw [hni_adj]; exact Nat.sub_lt hdi_pos zero_lt_one),
      hni_adj, show di - (di - 1) - 1 = 0 by omega, Nat.factorial_zero, Nat.cast_one, mul_one,
      show ((di - 1 : ℕ) : ℝ) = (di : ℝ) - 1 by rw [Nat.cast_sub hdi_pos, Nat.cast_one]]
    congr 1
    · exact Finset.prod_congr rfl fun j _ ↦ by congr 1; ring
    · congr 2; exact Finset.prod_congr rfl fun j _ ↦ by congr 1; ring
  have hM_i :
      (∫ x in P.weightSystem.Δ,
          x ^ (di - 1) * typeIILinearForm P.weightSystem.v (P.rawTypeIIPoly n_bwd m_bwd) x *
            P.weightSystem.u (π_s i) x ∂P.weightSystem.w) =
        (∏ j : Fin p, (ascPochhammer ℝ (n_bwd j)).eval (P.α j - P.α (π_s i) - (di : ℝ) + 1)) /
          (∏ j : Fin q, (ascPochhammer ℝ (m_bwd j)).eval (P.α (π_s i) + P.β j + (di : ℝ))) := by
    rw [P.integral_weightSystem_rpow_typeII hmod_bwd (π_s i) (di - 1),
      show ((di - 1 : ℕ) : ℝ) = (di : ℝ) - 1 by rw [Nat.cast_sub hdi_pos, Nat.cast_one]]
    congr 1
    · exact Finset.prod_congr rfl fun j _ ↦ by congr 1; ring
    · exact Finset.prod_congr rfl fun j _ ↦ by congr 1; ring
  have hp_cancel :
      (∏ j : Fin p, (ascPochhammer ℝ (n_bwd j)).eval (P.α j - P.α (π_s i) - (di : ℝ) + 1)) /
          ((∏ j ∈ Finset.univ.erase (π_s i),
              (ascPochhammer ℝ (n_adj j)).eval (P.α j - P.α (π_s i) - (di : ℝ) + 1)) *
            ((di - 1).factorial : ℝ) * (-1 : ℝ) ^ (di - 1)) = 1 := by
    have h1 := prod_pochhammer_pivot_cancel (γ := fun j ↦ P.α j + 1)
      (fun a b hab z ↦ by simpa [add_sub_add_right_eq_sub] using P.α_sub_not_int a b hab z)
      π_s n_bwd n_adj i (di - 1) hni_bwd ?_
    · refine Eq.trans ?_ h1
      congr 1
      · exact Finset.prod_congr rfl fun j _ ↦ by
          congr 1; rw [Nat.cast_sub hdi_pos, Nat.cast_one]; ring
      · congr 2; exact Finset.prod_congr rfl fun j _ ↦ by
          congr 1; rw [Nat.cast_sub hdi_pos, Nat.cast_one]; ring
    · intro r hr
      obtain ⟨l, rfl⟩ := π_s.surjective r
      have hli : l ≠ i := fun heq ↦ hr (by rw [heq])
      dsimp only [n_bwd, n_adj, Pi.sub_apply]
      rw [chainStepVec_perm_apply hp π_s i l, chainStepVec_perm_apply_succ hp π_s i l]
      have hiff : l < i ↔ l ≤ i := ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h hli⟩
      simp only [hiff]
  have hden_eq :
      (polyCoeffInt (P.rawTypeIPoly n_adj m_adj (π_s i)) ((di : ℤ) - 1) *
          ∫ x in P.weightSystem.Δ,
            x ^ (di - 1) * typeIILinearForm P.weightSystem.v (P.rawTypeIIPoly n_bwd m_bwd) x *
              P.weightSystem.u (π_s i) x ∂P.weightSystem.w) =
        (∏ j : Fin q, (ascPochhammer ℝ (m_adj j)).eval (P.α (π_s i) + P.β j + (di : ℝ))) /
          (∏ j : Fin q, (ascPochhammer ℝ (m_bwd j)).eval (P.α (π_s i) + P.β j + (di : ℝ))) := by
    rw [hA_i_coeff, hM_i, div_mul_div_comm, mul_comm (∏ j : Fin q, _), ← div_mul_div_comm,
      hp_cancel, one_mul]
  have hinv_den :
      (polyCoeffInt (P.rawTypeIPoly n_adj m_adj (π_s i)) ((di : ℤ) - 1) *
          ∫ x in P.weightSystem.Δ,
            x ^ (di - 1) * typeIILinearForm P.weightSystem.v (P.rawTypeIIPoly n_bwd m_bwd) x *
              P.weightSystem.u (π_s i) x ∂P.weightSystem.w)⁻¹ =
        ∏ j : Fin q,
          ((ascPochhammer ℝ (m_bwd j)).eval (P.α (π_s i) + P.β j + (di : ℝ))) /
            ((ascPochhammer ℝ (m_adj j)).eval (P.α (π_s i) + P.β j + (di : ℝ))) := by
    rw [hden_eq, inv_div, ← Finset.prod_div_distrib]
  rw [rawRecurrenceBwdCoeff_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hik : i ≤ k := Finset.mem_filter.mp hk |>.2
  rw [div_eq_mul_inv, hinv_den, mul_comm _ (∏ j : Fin q, _)]
  congr 1
  rcases Nat.eq_zero_or_pos (n (π_s k)) with hnk0 | hnk_pos
  · have hcoeff0 : polyCoeffInt (P.rawTypeIPoly n_adj m_adj (π_s k)) ((n (π_s k) : ℤ) - 1) = 0 := by
      rw [hnk0]; exact polyCoeffInt_of_lt_zero _ (by omega)
    have hprod0 : (∏ j : Fin p, (P.α (π_s j) - P.α (π_s k) - (n (π_s k) : ℝ))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hnk0]; simp)
    rw [hcoeff0, zero_mul, hprod0, zero_div, mul_zero]
  · let dk : ℕ := n (π_s k)
    have hnk_adj : n_adj (π_s k) = dk := by
      dsimp only [n_adj, dk, Pi.sub_apply]
      rw [chainStepVec_perm_apply hp π_s i k, ite_eq_right (not_lt.mpr hik), Nat.sub_zero]
    have hcoeff_k :
        polyCoeffInt (P.rawTypeIPoly n_adj m_adj (π_s k)) ((dk : ℤ) - 1) =
          (∏ j : Fin q,
              (ascPochhammer ℝ (m_adj j)).eval (P.α (π_s k) + P.β j + (dk : ℝ))) /
            ((∏ j ∈ Finset.univ.erase (π_s k),
                (ascPochhammer ℝ (n_adj j)).eval (P.α j - P.α (π_s k) - (dk : ℝ) + 1)) *
              ((dk - 1).factorial : ℝ) * (-1 : ℝ) ^ (dk - 1)) := by
      rw [polyCoeffInt_natCast_sub_one _ hnk_pos,
        P.coeff_rawTypeIPoly_of_lt n_adj m_adj (π_s k)
          (by rw [hnk_adj]; exact Nat.sub_lt hnk_pos zero_lt_one),
        hnk_adj, show dk - (dk - 1) - 1 = 0 by omega, Nat.factorial_zero, Nat.cast_one, mul_one,
        show ((dk - 1 : ℕ) : ℝ) = (dk : ℝ) - 1 by rw [Nat.cast_sub hnk_pos, Nat.cast_one]]
      congr 1
      · exact Finset.prod_congr rfl fun j _ ↦ by congr 1; ring
      · congr 2; exact Finset.prod_congr rfl fun j _ ↦ by congr 1; ring
    have hM_k :
        (∫ x in P.weightSystem.Δ,
            x ^ dk * typeIILinearForm P.weightSystem.v (P.rawTypeIIPoly n m) x *
              P.weightSystem.u (π_s k) x ∂P.weightSystem.w) =
          (∏ j : Fin p, (ascPochhammer ℝ (n j)).eval (P.α j - P.α (π_s k) - (dk : ℝ))) /
            (∏ j : Fin q, (ascPochhammer ℝ (m j)).eval (P.α (π_s k) + P.β j + (dk : ℝ) + 1)) := by
      rw [P.integral_weightSystem_rpow_typeII hnm (π_s k) dk]
      congr 1
      exact Finset.prod_congr rfl fun j _ ↦ by congr 1; ring
    have hp_quot :=
      prod_pochhammer_bwd_quot P.α_sub_not_int π_s n n_adj (i ≤ ·) k hnk_pos
        (fun r _ hir ↦ by
          dsimp only [n_adj, Pi.sub_apply]
          rw [chainStepVec_perm_apply hp π_s i r, ite_eq_right (not_lt.mpr hir), Nat.sub_zero])
        (fun r _ hnir ↦ by
          have hri : r < i := lt_of_not_ge hnir
          have hr_pos : 1 ≤ n (π_s r) := by
            have hstep : chainStepVec π_s i.1 (π_s r) = 1 := by
              rw [chainStepVec_perm_apply hp π_s i r, ite_eq_left hri]
            exact hstep ▸ hs0_le (π_s r)
          dsimp only [n_adj, Pi.sub_apply]
          rw [chainStepVec_perm_apply hp π_s i r, ite_eq_left hri]
          omega)
    change (polyCoeffInt (P.rawTypeIPoly n_adj m_adj (π_s k)) ((dk : ℤ) - 1) *
        ∫ x in P.weightSystem.Δ,
          x ^ dk * typeIILinearForm P.weightSystem.v (P.rawTypeIIPoly n m) x *
            P.weightSystem.u (π_s k) x ∂P.weightSystem.w) = _
    rw [hcoeff_k, hM_k, div_mul_div_comm,
      mul_comm (∏ j : Fin q, (ascPochhammer ℝ (m_adj j)).eval (P.α (π_s k) + P.β j + (dk : ℝ))),
      ← div_mul_div_comm, hp_quot, Finset.prod_div_distrib]
    dsimp only [dk, m_adj]
    rw [mul_comm]

end PineiroParams

end IntegralQuotientIdentifications

/-! ### 4. Theorem 5.20: Explicit General Mixed Piñeiro Recurrence -/

section GeneralPineiroRecurrence

namespace PineiroParams

/-- Explicit `(p + q + 1)`-term mixed Type-II recurrence relation for contour-normalized mixed
Piñeiro polynomials `P.rawTypeIIPoly n m` on interior multi-indices (`0 < n i`,
`chainStepVec π_ft (p + 1) ≤ m`, `|m| = |n| + 1`), asserting both the linear-form identity and
the polynomial-vector identity. -/
theorem rawTypeIIPoly_recurrence {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (π_s π_fs : Equiv.Perm (Fin p)) (π_t π_ft : Equiv.Perm (Fin q))
    {n : Fin p → ℕ} {m : Fin q → ℕ} (hnm : multiIndexModulus m = multiIndexModulus n + 1)
    (hn_pos : ∀ i : Fin p, 0 < n i) (hm_bwd : chainStepVec π_ft (p + 1) ≤ m) :
    (∀ x : ℝ, x * typeIILinearForm P.weightSystem.v (P.rawTypeIIPoly n m) x =
      ∑ j : Fin q, P.rawRecurrenceFwdCoeff π_fs π_t n m j *
          typeIILinearForm P.weightSystem.v
            (P.rawTypeIIPoly (n + chainStepVec π_fs (j.1 + 1))
              (m + chainStepVec π_t (j.1 + 1))) x +
        P.rawRecurrenceDiagCoeff hp hq π_fs π_ft n m *
          typeIILinearForm P.weightSystem.v (P.rawTypeIIPoly n m) x +
        ∑ i : Fin p, P.rawRecurrenceBwdCoeff π_s π_ft n m i *
          typeIILinearForm P.weightSystem.v
            (P.rawTypeIIPoly (n - chainStepVec π_s (i.1 + 1))
              (m - chainStepVec π_ft (i.1 + 1))) x) ∧
    ((fun r : Fin q ↦ Polynomial.X * P.rawTypeIIPoly n m r) =
      ∑ j : Fin q, P.rawRecurrenceFwdCoeff π_fs π_t n m j •
          P.rawTypeIIPoly (n + chainStepVec π_fs (j.1 + 1)) (m + chainStepVec π_t (j.1 + 1)) +
        P.rawRecurrenceDiagCoeff hp hq π_fs π_ft n m • P.rawTypeIIPoly n m +
        ∑ i : Fin p, P.rawRecurrenceBwdCoeff π_s π_ft n m i •
          P.rawTypeIIPoly (n - chainStepVec π_s (i.1 + 1)) (m - chainStepVec π_ft (i.1 + 1))) := by
  have hAT := P.admissibleATMeasure
  have hn_bwd : chainStepVec π_s p ≤ n := by rw [chainStepVec_self hp]; exact hn_pos
  have hmod_fwdB : ∀ j : Fin q,
      multiIndexModulus (m + chainStepVec π_t (j.1 + 1)) =
        multiIndexModulus (n + chainStepVec π_fs (j.1 + 1)) + 1 := fun j ↦ by
    rw [multiIndexModulus_add_chainStepVec hq, multiIndexModulus_add_chainStepVec hp]; omega
  have hmod_bwdB : ∀ i : Fin p,
      multiIndexModulus (m - chainStepVec π_ft (i.1 + 1)) =
        multiIndexModulus (n - chainStepVec π_s (i.1 + 1)) + 1 := fun i ↦ by
    have hs := multiIndexModulus_sub_chainStepVec hp
      ((chainStepVec_mono π_s (Nat.succ_le_of_lt i.2)).trans hn_bwd)
    have hft := multiIndexModulus_sub_chainStepVec hq
      ((chainStepVec_mono π_ft (by omega : i.1 + 1 ≤ p + 1)).trans hm_bwd)
    rw [hs.1, hft.1]; omega
  have hmod_fwdA : ∀ j : Fin q,
      multiIndexModulus (n + chainStepVec π_fs (j.1 + 2)) =
        multiIndexModulus (m + chainStepVec π_t j.1) + 1 := fun j ↦ by
    rw [multiIndexModulus_add_chainStepVec hp, multiIndexModulus_add_chainStepVec hq]; omega
  have hm1 : chainStepVec π_ft 1 ≤ m := (chainStepVec_mono π_ft (by omega : 1 ≤ p + 1)).trans hm_bwd
  have hmod_diagA :
      multiIndexModulus (n + chainStepVec π_fs 1) =
        multiIndexModulus (m - chainStepVec π_ft 1) + 1 := by
    have hft := multiIndexModulus_sub_chainStepVec hq hm1
    rw [multiIndexModulus_add_chainStepVec hp, hft.1]; omega
  have hmod_bwdA : ∀ i : Fin p,
      multiIndexModulus (n - chainStepVec π_s i.1) =
        multiIndexModulus (m - chainStepVec π_ft (i.1 + 2)) + 1 := fun i ↦ by
    have hs := multiIndexModulus_sub_chainStepVec hp
      ((chainStepVec_mono π_s (le_of_lt i.2)).trans hn_bwd)
    have hft := multiIndexModulus_sub_chainStepVec hq
      ((chainStepVec_mono π_ft (by omega : i.1 + 2 ≤ p + 1)).trans hm_bwd)
    rw [hs.1, hft.1]; omega
  have hm_pos : 0 < multiIndexModulus m := by omega
  obtain ⟨⟨c_pos, c_zero, c_neg⟩, hc_rec, _⟩ :=
    existsUnique_typeIIRecurrence hAT hp hq π_s π_fs π_t π_ft hnm hn_pos hm_bwd
      (fun j ↦ P.isRankOneTypeII_rawTypeIIPoly (hmod_fwdB j))
      (fun j ↦ P.rawTypeIIPoly_ne_zero _ (by rw [hmod_fwdB j]; exact Nat.succ_pos _))
      (P.isRankOneTypeII_rawTypeIIPoly hnm) (P.rawTypeIIPoly_ne_zero _ hm_pos)
      (fun i ↦ P.isRankOneTypeII_rawTypeIIPoly (hmod_bwdB i))
      (fun i ↦ P.rawTypeIIPoly_ne_zero _ (by rw [hmod_bwdB i]; exact Nat.succ_pos _))
  obtain ⟨_, _, _, hc_pos_eq, hc_zero_eq, hc_neg_eq, hpoly_eq⟩ :=
    typeIIRecurrence_coeff_formulas hAT hp hq π_s π_fs π_t π_ft hnm hn_pos hm_bwd
      (fun j ↦ P.isRankOneTypeII_rawTypeIIPoly (hmod_fwdB j))
      (fun j ↦ P.rawTypeIIPoly_ne_zero _ (by rw [hmod_fwdB j]; exact Nat.succ_pos _))
      (P.isRankOneTypeII_rawTypeIIPoly hnm) (P.rawTypeIIPoly_ne_zero _ hm_pos)
      (fun i ↦ P.isRankOneTypeII_rawTypeIIPoly (hmod_bwdB i))
      (fun i ↦ P.rawTypeIIPoly_ne_zero _ (by rw [hmod_bwdB i]; exact Nat.succ_pos _))
      (fun j ↦ P.isRankOneTypeI_rawTypeIPoly (hmod_fwdA j))
      (fun j ↦ P.rawTypeIPoly_ne_zero _ (by rw [hmod_fwdA j]; exact Nat.succ_pos _))
      (P.isRankOneTypeI_rawTypeIPoly hmod_diagA)
      (P.rawTypeIPoly_ne_zero _ (by rw [hmod_diagA]; exact Nat.succ_pos _))
      (fun i ↦ P.isRankOneTypeI_rawTypeIPoly (hmod_bwdA i))
      (fun i ↦ P.rawTypeIPoly_ne_zero _ (by rw [hmod_bwdA i]; exact Nat.succ_pos _))
      hc_rec
  have hpos_id : ∀ j : Fin q, c_pos j = P.rawRecurrenceFwdCoeff π_fs π_t n m j := fun j ↦
    (hc_pos_eq j).trans (P.rawRecurrenceFwdCoeff_eq_integral_div hp hq π_fs π_t hnm j)
  have hzero_id : c_zero = P.rawRecurrenceDiagCoeff hp hq π_fs π_ft n m :=
    hc_zero_eq.trans (P.rawRecurrenceDiagCoeff_eq_integral_div hp hq π_fs π_ft hnm hm1)
  have hneg_id : ∀ i : Fin p, c_neg i = P.rawRecurrenceBwdCoeff π_s π_ft n m i := fun i ↦
    (hc_neg_eq i).trans <|
      P.rawRecurrenceBwdCoeff_eq_integral_div hp hq π_s π_ft hnm i
        ((chainStepVec_mono π_s (Nat.succ_le_of_lt i.2)).trans hn_bwd)
        ((chainStepVec_mono π_ft (by omega : i.1 + 2 ≤ p + 1)).trans hm_bwd)
  simp_rw [hpos_id, hzero_id, hneg_id] at hc_rec hpoly_eq
  exact ⟨hc_rec, hpoly_eq⟩

/-- Uniqueness of the `(p + q + 1)`-term mixed Type-II recurrence coefficients for
`P.rawTypeIIPoly n m`: any coefficient tuple satisfying the recurrence coincides with
`(rawRecurrenceFwdCoeff, rawRecurrenceDiagCoeff, rawRecurrenceBwdCoeff)`. -/
theorem rawTypeIIPoly_recurrence_unique {p q : ℕ} (P : PineiroParams p q)
    (hp : 0 < p) (hq : 0 < q) (π_s π_fs : Equiv.Perm (Fin p)) (π_t π_ft : Equiv.Perm (Fin q))
    {n : Fin p → ℕ} {m : Fin q → ℕ} (hnm : multiIndexModulus m = multiIndexModulus n + 1)
    (hn_pos : ∀ i : Fin p, 0 < n i) (hm_bwd : chainStepVec π_ft (p + 1) ≤ m)
    {coeffs : (Fin q → ℝ) × ℝ × (Fin p → ℝ)}
    (hrec : ∀ x : ℝ, x * typeIILinearForm P.weightSystem.v (P.rawTypeIIPoly n m) x =
      ∑ j : Fin q, coeffs.1 j *
          typeIILinearForm P.weightSystem.v
            (P.rawTypeIIPoly (n + chainStepVec π_fs (j.1 + 1))
              (m + chainStepVec π_t (j.1 + 1))) x +
        coeffs.2.1 * typeIILinearForm P.weightSystem.v (P.rawTypeIIPoly n m) x +
        ∑ i : Fin p, coeffs.2.2 i *
          typeIILinearForm P.weightSystem.v
            (P.rawTypeIIPoly (n - chainStepVec π_s (i.1 + 1))
              (m - chainStepVec π_ft (i.1 + 1))) x) :
    coeffs = (P.rawRecurrenceFwdCoeff π_fs π_t n m,
      P.rawRecurrenceDiagCoeff hp hq π_fs π_ft n m,
      P.rawRecurrenceBwdCoeff π_s π_ft n m) := by
  have hAT := P.admissibleATMeasure
  have hn_bwd : chainStepVec π_s p ≤ n := by rw [chainStepVec_self hp]; exact hn_pos
  have hmod_fwdB : ∀ j : Fin q,
      multiIndexModulus (m + chainStepVec π_t (j.1 + 1)) =
        multiIndexModulus (n + chainStepVec π_fs (j.1 + 1)) + 1 := fun j ↦ by
    rw [multiIndexModulus_add_chainStepVec hq, multiIndexModulus_add_chainStepVec hp]; omega
  have hmod_bwdB : ∀ i : Fin p,
      multiIndexModulus (m - chainStepVec π_ft (i.1 + 1)) =
        multiIndexModulus (n - chainStepVec π_s (i.1 + 1)) + 1 := fun i ↦ by
    have hs := multiIndexModulus_sub_chainStepVec hp
      ((chainStepVec_mono π_s (Nat.succ_le_of_lt i.2)).trans hn_bwd)
    have hft := multiIndexModulus_sub_chainStepVec hq
      ((chainStepVec_mono π_ft (by omega : i.1 + 1 ≤ p + 1)).trans hm_bwd)
    rw [hs.1, hft.1]; omega
  have huniq := existsUnique_typeIIRecurrence hAT hp hq π_s π_fs π_t π_ft hnm hn_pos hm_bwd
    (fun j ↦ P.isRankOneTypeII_rawTypeIIPoly (hmod_fwdB j))
    (fun j ↦ P.rawTypeIIPoly_ne_zero _ (by rw [hmod_fwdB j]; exact Nat.succ_pos _))
    (P.isRankOneTypeII_rawTypeIIPoly hnm) (P.rawTypeIIPoly_ne_zero _ (by omega))
    (fun i ↦ P.isRankOneTypeII_rawTypeIIPoly (hmod_bwdB i))
    (fun i ↦ P.rawTypeIIPoly_ne_zero _ (by rw [hmod_bwdB i]; exact Nat.succ_pos _))
  exact huniq.unique hrec (P.rawTypeIIPoly_recurrence hp hq π_s π_fs π_t π_ft hnm hn_pos hm_bwd).1

end PineiroParams

end GeneralPineiroRecurrence

end Papers.arxiv_2609_07678
