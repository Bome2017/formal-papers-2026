module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaikumar Radhakrishnan, Chaitanya Reddy, and
   Rakesh Venkat, "Optimal Two－Round Communication Lower Bound for Graph Connectivity via Pointer
   Chasing", lipics-itcs-2026-110, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.110. Original
   paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import CslibFrontier.Probability.Entropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_itcs_2026_110.InfoTheory

/-!
# General-Function Counterexample to the Composition Lemma (Section 5)

This module formalizes `lemma15_general_function_mixture_lower_bound`, showing why injectivity
is essential in the composition lemma: mixing uniform general functions `Fin n → Fin n` with
`ε / 2` weight on constant functions preserves entropy `≥ (1 - ε) n log₂ n`, yet every
coloring `χ` and every distribution `D` suffers maximum discrepancy `1 / 2` with probability
`≥ ε / 2`.
-/

public section

namespace Papers.lipics_itcs_2026_110

open Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

section CompositionCounterexample

private lemma card_const_fun {n : ℕ} (hn : 0 < n) :
    (Finset.univ.filter fun f : Fin n → Fin n => ∃ y : Fin n, f = (fun _ => y)).card = n := by
  let Sconst : Finset (Fin n → Fin n) :=
    Finset.univ.filter fun f : Fin n → Fin n => ∃ y : Fin n, f = (fun _ => y)
  let e : Fin n ≃ Sconst :=
    { toFun := fun y => ⟨fun _ => y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y, rfl⟩⟩⟩
      invFun := fun p => p.1 ⟨0, hn⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨f, hf⟩ => by
        obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hf).2
        ext i; subst hy; rfl }
  rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]

/-- **Why injectivity is essential in Lemma 15**: mixing uniform general functions `Fin n → Fin n`
with `ε / 2` weight on constant functions preserves entropy `≥ (1 - ε) n log₂ n`, yet every
coloring `χ` and every distribution `D` suffers maximum discrepancy `1 / 2` with probability
`≥ ε / 2`. -/
theorem lemma15_general_function_mixture_lower_bound :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 → (1 / (n : ℝ) ≤ ε) →
      ∃ G : PMF (Fin n → Fin n),
        (1 - ε) * (n : ℝ) * Real.logb 2 n ≤ entropy G ∧
        ∀ (χ : Fin n → Bool) (D : PMF (Fin n)),
          ε / 2 ≤ (G.toOuterMeasure {f : Fin n → Fin n |
            (1 / 2 : ℝ) ≤ |∑ i : Fin n, (D i).toReal * (if χ (f i) = true then (1 : ℝ) else 0) -
              1 / 2|}).toReal := by
  classical
  refine ⟨4, fun n hn {ε} hε hε_le hε_n => ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : 0 < (1 - ε / 2 : ℝ) := by linarith
  have hn_card : 0 < Fintype.card (Fin n → Fin n) :=
    Fintype.card_pos_iff.mpr ⟨fun i => i⟩
  let w : (Fin n → Fin n) → ℝ := fun f =>
    if ∃ y : Fin n, f = (fun _ => y) then
      (1 - ε / 2) / ((n : ℝ) ^ n) + (ε / 2) / (n : ℝ)
    else
      (1 - ε / 2) / ((n : ℝ) ^ n)
  have hw_nonneg : ∀ f, 0 ≤ w f := fun f => by dsimp only [w]; split_ifs <;> positivity
  have hconst_card : (Finset.univ.filter fun f : Fin n → Fin n =>
      ∃ y : Fin n, f = (fun _ => y)).card = n := card_const_fun (by omega)
  have hw_sum : ∑ f : Fin n → Fin n, ENNReal.ofReal (w f) = 1 := by
    have hsum_real : ∑ f : Fin n → Fin n, w f = 1 := by
      have hsplit : ∑ f : Fin n → Fin n, w f =
          (∑ _f : Fin n → Fin n, (1 - ε / 2) / (n : ℝ) ^ n) +
            ∑ f : Fin n → Fin n, if ∃ y : Fin n, f = (fun _ => y) then (ε / 2) / (n : ℝ)
              else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun f _ => by dsimp only [w]; split_ifs <;> ring
      rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const, hconst_card, nsmul_eq_mul]
      have hpow_ne : (n : ℝ) ^ n ≠ 0 := (pow_pos hn_pos n).ne'
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      push_cast
      field_simp [hpow_ne, hn_ne]
      ring
    rw [← ENNReal.ofReal_sum_of_nonneg (fun f _ => hw_nonneg f), hsum_real, ENNReal.ofReal_one]
  let G : PMF (Fin n → Fin n) := PMF.ofFintype (fun f => ENNReal.ofReal (w f)) hw_sum
  have hG_apply : ∀ f, (G f).toReal = w f := fun f => by
    simp only [G, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw_nonneg f)]
  refine ⟨G, ?_, ?_⟩
  · let nonconst := Finset.univ.filter fun f : Fin n → Fin n => ¬ ∃ y : Fin n, f = (fun _ => y)
    have hnonconst_card : nonconst.card = n ^ n - n := by
      have hdisj := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n → Fin n)))
        (p := fun f => ∃ y : Fin n, f = (fun _ => y))
      rw [hconst_card, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hdisj
      dsimp only [nonconst]
      omega
    have hsurp_eq : ∀ f : Fin n → Fin n,
        (G f).toReal * surprisal G f = -((G f).toReal * Real.logb 2 (G f).toReal) := by
      intro f
      by_cases hf0 : (G f).toReal = 0
      · simp [hf0]
      · simp [surprisal]
    have hneg_ent : ∀ f : Fin n → Fin n, 0 ≤ -((G f).toReal * Real.logb 2 (G f).toReal) := by
      intro f
      have hf_ge : 0 ≤ (G f).toReal := ENNReal.toReal_nonneg
      have hf_le : (G f).toReal ≤ 1 := by
        calc (G f).toReal ≤ ∑ g : Fin n → Fin n, (G g).toReal :=
              Finset.single_le_sum (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ f)
          _ = 1 := sum_toReal G
      by_cases hf0 : (G f).toReal = 0
      · simp [hf0]
      · have hpos : 0 < (G f).toReal := lt_of_le_of_ne hf_ge (Ne.symm hf0)
        have hlog_le : Real.logb 2 (G f).toReal ≤ 0 :=
          Real.logb_nonpos (by norm_num) hpos.le hf_le
        exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hf_ge hlog_le)
    have hGe_each : ∀ f ∈ nonconst,
        ((1 - ε / 2) / (n : ℝ) ^ n) * ((n : ℝ) * Real.logb 2 n) ≤
          -((G f).toReal * Real.logb 2 (G f).toReal) := by
      intro f hf
      rw [Finset.mem_filter] at hf
      have hf_val : (G f).toReal = (1 - ε / 2) / (n : ℝ) ^ n := by
        rw [hG_apply]; simp [w, hf.2]
      rw [hf_val]
      have hpos_val : 0 < (1 - ε / 2) / (n : ℝ) ^ n := by positivity
      have hval_le : (1 - ε / 2) / (n : ℝ) ^ n ≤ 1 / (n : ℝ) ^ n := by
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hlog_le : Real.logb 2 ((1 - ε / 2) / (n : ℝ) ^ n) ≤ -((n : ℝ) * Real.logb 2 n) := by
        calc Real.logb 2 ((1 - ε / 2) / (n : ℝ) ^ n)
            ≤ Real.logb 2 (1 / (n : ℝ) ^ n) :=
              Real.logb_le_logb_of_le (by norm_num) hpos_val hval_le
          _ = -Real.logb 2 ((n : ℝ) ^ n) := by rw [one_div, Real.logb_inv]
          _ = -((n : ℝ) * Real.logb 2 n) := by rw [Real.logb_pow]
      nlinarith
    have hent_ge : (nonconst.card : ℝ) * ((1 - ε / 2) / (n : ℝ) ^ n) * ((n : ℝ) * Real.logb 2 n) ≤
        entropy G := by
      rw [entropy_eq_sum_surprisal]
      calc (nonconst.card : ℝ) * ((1 - ε / 2) / (n : ℝ) ^ n) * ((n : ℝ) * Real.logb 2 n)
          = ∑ _f ∈ nonconst, ((1 - ε / 2) / (n : ℝ) ^ n) * ((n : ℝ) * Real.logb 2 n) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ ∑ f ∈ nonconst, -((G f).toReal * Real.logb 2 (G f).toReal) :=
            Finset.sum_le_sum hGe_each
        _ ≤ ∑ f : Fin n → Fin n, -((G f).toReal * Real.logb 2 (G f).toReal) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ nonconst)
              (fun f _ _ => hneg_ent f)
        _ = ∑ f : Fin n → Fin n, (G f).toReal * surprisal G f :=
            Finset.sum_congr rfl fun f _ => (hsurp_eq f).symm
    have hn_le_nn : n ≤ n ^ n := Nat.le_self_pow (by omega) n
    have hsub_card : ((nonconst.card : ℝ) / (n : ℝ) ^ n) = 1 - (n : ℝ) / (n : ℝ) ^ n := by
      rw [hnonconst_card, Nat.cast_sub hn_le_nn, Nat.cast_pow]
      have hpow_ne : (n : ℝ) ^ n ≠ 0 := (pow_pos hn_pos n).ne'
      field_simp [hpow_ne]
    have hpow_ge : 2 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ n := by
      have hnat : 2 * n ^ 2 ≤ n ^ n := by
        calc 2 * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right _ (by omega)
          _ = n ^ 3 := by ring
          _ ≤ n ^ n := Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ n)
      exact_mod_cast hnat
    have hratio_le : (n : ℝ) / (n : ℝ) ^ n ≤ ε / 2 := by
      calc (n : ℝ) / (n : ℝ) ^ n ≤ (n : ℝ) / (2 * (n : ℝ) ^ 2) :=
            div_le_div_of_nonneg_left hn_pos.le (by positivity) hpow_ge
        _ = (1 / (n : ℝ)) / 2 := by
            have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
            field_simp [hn_ne]
        _ ≤ ε / 2 := div_le_div_of_nonneg_right hε_n (by norm_num)
    have hcoef_ge : 1 - ε ≤ (nonconst.card : ℝ) * ((1 - ε / 2) / (n : ℝ) ^ n) := by
      have h1 : 1 - ε / 2 ≤ 1 := by linarith
      calc 1 - ε ≤ (1 - ε / 2) * (1 - ε / 2) := by nlinarith
        _ ≤ (1 - (n : ℝ) / (n : ℝ) ^ n) * (1 - ε / 2) := by
            gcongr
        _ = ((nonconst.card : ℝ) / (n : ℝ) ^ n) * (1 - ε / 2) := by rw [hsub_card]
        _ = (nonconst.card : ℝ) * ((1 - ε / 2) / (n : ℝ) ^ n) := by ring
    have hlog_nn : 0 ≤ (n : ℝ) * Real.logb 2 n := by
      have hn1_real : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      have := Real.logb_pos (by norm_num : (1 : ℝ) < 2) hn1_real
      positivity
    calc (1 - ε) * (n : ℝ) * Real.logb 2 n
        = (1 - ε) * ((n : ℝ) * Real.logb 2 n) := by ring
      _ ≤ ((nonconst.card : ℝ) * ((1 - ε / 2) / (n : ℝ) ^ n)) * ((n : ℝ) * Real.logb 2 n) :=
          mul_le_mul_of_nonneg_right hcoef_ge hlog_nn
      _ = (nonconst.card : ℝ) * ((1 - ε / 2) / (n : ℝ) ^ n) * ((n : ℝ) * Real.logb 2 n) := by ring
      _ ≤ entropy G := hent_ge
  · intro χ D
    have hconst_mem : ∀ y : Fin n, (fun _ : Fin n => y) ∈
        {f : Fin n → Fin n |
          (1 / 2 : ℝ) ≤ |∑ i : Fin n, (D i).toReal * (if χ (f i) = true then (1 : ℝ) else 0) -
            1 / 2|} := by
      intro y
      simp only [Set.mem_ofPred_eq]
      have hsum : ∑ i : Fin n, (D i).toReal * (if χ y = true then (1 : ℝ) else 0) =
          if χ y = true then 1 else 0 := by
        rw [← Finset.sum_mul, sum_toReal, one_mul]
      rw [hsum]
      cases χ y <;> norm_num
    rw [toOuterMeasure_toReal_eq_sum_ite]
    let e : Fin n → (Fin n → Fin n) := fun y _ => y
    have he_inj : Function.Injective e := fun y₁ y₂ h => congrFun h ⟨0, by omega⟩
    let phi : (Fin n → Fin n) → ℝ := fun f => (G f).toReal *
      if f ∈ {f : Fin n → Fin n |
        (1 / 2 : ℝ) ≤ |∑ i : Fin n, (D i).toReal *
          (if χ (f i) = true then (1 : ℝ) else 0) - 1 / 2|} then (1 : ℝ) else 0
    calc ε / 2
        = ∑ _y : Fin n, (ε / 2) / (n : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_pos.ne']
      _ ≤ ∑ y : Fin n, phi (e y) := by
          refine Finset.sum_le_sum fun y _ => ?_
          dsimp only [phi]
          rw [ite_eq_left (hconst_mem y), mul_one, hG_apply]
          have hwy : w (e y) = (1 - ε / 2) / (n : ℝ) ^ n + (ε / 2) / (n : ℝ) := by
            dsimp only [w]
            rw [ite_eq_left ⟨y, rfl⟩]
          rw [hwy]
          linarith [show (0 : ℝ) ≤ (1 - ε / 2) / (n : ℝ) ^ n by positivity]
      _ = ∑ f ∈ Finset.univ.image e, phi f :=
          (Finset.sum_image (fun y₁ _ y₂ _ h => he_inj h)).symm
      _ ≤ ∑ f : Fin n → Fin n, phi f :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun f _ _ =>
            mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> positivity)

end CompositionCounterexample

end Papers.lipics_itcs_2026_110
