module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengyuan Yang, Charles Yuan, "The
   Time-Space Complexity of Checking Multiple Assertions in Quantum Programs", arXiv:2607.11665,
   https://arxiv.org/abs/2607.11665. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2607_11665.UnitaryDimLB

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Multi-Round `ExistFail` Complexity (Table 1)

This module formalizes the general multi-round `ExistFail` complexity characterization in Table 1
(`tab:complexity`, `main.tex:241`) of `arXiv:2607.11665`:
- Tensor-product reduction of a `T`-round unitary transition system to a single-round system of
  dimension `∏ t, |ι t|` (`piTensorState`, `piTensorMatrix`, `tensorMultiUTS`).
- General multi-round lower bound `S ≥ log₂(n + 1) / T` (`multi_round_general_exist_lb`).
- Chinese Remainder Theorem prime-moduli upper bound (`crt_prime_exist_ub`) and matching tight
  asymptotic characterization `S = Θ((log n) / T)` for `T ∈ O((log n) / (log log n))`
  (`multi_round_general_exist_loglog_tight`).
-/

public section

namespace Papers.arxiv_2607_11665

open Matrix Finset Cslib.Quantum

/-! ### Tensor-product unitary transition system reduction -/

/-- Tensor product of `T` pure states on `ι t`. -/
noncomputable def piTensorState {T : ℕ} {ι : Fin T → Type*}
    (ψ : ∀ t : Fin T, EuclideanSpace ℂ (ι t)) : EuclideanSpace ℂ (∀ t : Fin T, ι t) :=
  WithLp.toLp 2 fun r => ∏ t : Fin T, (ψ t).ofLp (r t)

theorem inner_piTensorState {T : ℕ} {ι : Fin T → Type*} [∀ t, Fintype (ι t)]
    (ψ φ : ∀ t : Fin T, EuclideanSpace ℂ (ι t)) :
    inner ℂ (piTensorState ψ) (piTensorState φ) =
      ∏ t : Fin T, inner ℂ (ψ t) (φ t) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, piTensorState, map_prod]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.prod_mul_distrib]

theorem norm_piTensorState {T : ℕ} {ι : Fin T → Type*} [∀ t, Fintype (ι t)]
    (ψ : ∀ t : Fin T, EuclideanSpace ℂ (ι t)) :
    ‖piTensorState ψ‖ = ∏ t : Fin T, ‖ψ t‖ := by
  have hsq : (‖piTensorState ψ‖ : ℝ) ^ 2 = (∏ t : Fin T, ‖ψ t‖) ^ 2 := by
    have hc : ((‖piTensorState ψ‖ ^ 2 : ℝ) : ℂ) = inner ℂ (piTensorState ψ) (piTensorState ψ) := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    have hc2 : inner ℂ (piTensorState ψ) (piTensorState ψ) =
        (((∏ t : Fin T, ‖ψ t‖) ^ 2 : ℝ) : ℂ) := by
      rw [inner_piTensorState]
      calc ∏ t : Fin T, inner ℂ (ψ t) (ψ t)
          = ∏ t : Fin T, ((‖ψ t‖ ^ 2 : ℝ) : ℂ) := by
              refine Finset.prod_congr rfl fun t _ => ?_
              rw [inner_self_eq_norm_sq_to_K]; simp
        _ = ((∏ t : Fin T, ‖ψ t‖ ^ 2 : ℝ) : ℂ) := (Complex.ofReal_prod _ _).symm
        _ = (((∏ t : Fin T, ‖ψ t‖) ^ 2 : ℝ) : ℂ) := by rw [Finset.prod_pow]
    exact Complex.ofReal_injective (hc.trans hc2)
  have h1 : 0 ≤ ‖piTensorState ψ‖ := norm_nonneg _
  have h2 : 0 ≤ ∏ t : Fin T, ‖ψ t‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  nlinarith

/-- Tensor product of `T` matrices `A t : Matrix (ι t) (ι t) ℂ`. -/
noncomputable def piTensorMatrix {T : ℕ} {ι : Fin T → Type*}
    (A : ∀ t : Fin T, Matrix (ι t) (ι t) ℂ) :
    Matrix (∀ t : Fin T, ι t) (∀ t : Fin T, ι t) ℂ :=
  fun r s => ∏ t : Fin T, A t (r t) (s t)

theorem piTensorMatrix_mul {T : ℕ} {ι : Fin T → Type*} [∀ t, Fintype (ι t)]
    (A B : ∀ t : Fin T, Matrix (ι t) (ι t) ℂ) :
    piTensorMatrix A * piTensorMatrix B = piTensorMatrix (fun t => A t * B t) := by
  ext r s
  simp only [Matrix.mul_apply, piTensorMatrix]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.prod_mul_distrib]

theorem piTensorMatrix_one {T : ℕ} {ι : Fin T → Type*} [∀ t, DecidableEq (ι t)] :
    piTensorMatrix (fun t : Fin T => (1 : Matrix (ι t) (ι t) ℂ)) = 1 := by
  ext r s
  simp only [piTensorMatrix, Matrix.one_apply]
  by_cases hrs : r = s
  · subst hrs; simp
  · have hex : ∃ t : Fin T, r t ≠ s t := by
      by_contra hall; push Not at hall; exact hrs (funext hall)
    rcases hex with ⟨t, ht⟩
    simp only [hrs, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])

theorem piTensorMatrix_conjTranspose {T : ℕ} {ι : Fin T → Type*}
    (A : ∀ t : Fin T, Matrix (ι t) (ι t) ℂ) :
    (piTensorMatrix A)ᴴ = piTensorMatrix (fun t => (A t)ᴴ) := by
  ext r s
  simp [Matrix.conjTranspose_apply, piTensorMatrix]

theorem piTensorMatrix_mem_unitaryGroup {T : ℕ} {ι : Fin T → Type*}
    [∀ t, Fintype (ι t)] [∀ t, DecidableEq (ι t)]
    (U : ∀ t : Fin T, Matrix.unitaryGroup (ι t) ℂ) :
    piTensorMatrix (fun t => (U t).1) ∈ Matrix.unitaryGroup (∀ t : Fin T, ι t) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, piTensorMatrix_conjTranspose,
    piTensorMatrix_mul]
  have h1 : (fun t : Fin T => (U t).1ᴴ * (U t).1) = fun _ => 1 := by
    ext t i j
    have hu := (Matrix.mem_unitaryGroup_iff'.mp (U t).2)
    rw [Matrix.star_eq_conjTranspose] at hu
    exact congrFun (congrFun hu i) j
  rw [h1, piTensorMatrix_one]

theorem toEuclideanCLM_piTensorMatrix_state {T : ℕ} {ι : Fin T → Type*}
    [∀ t, Fintype (ι t)] [∀ t, DecidableEq (ι t)]
    (A : ∀ t : Fin T, Matrix (ι t) (ι t) ℂ) (ψ : ∀ t : Fin T, EuclideanSpace ℂ (ι t)) :
    Matrix.toEuclideanCLM (n := ∀ t : Fin T, ι t) (𝕜 := ℂ) (piTensorMatrix A) (piTensorState ψ) =
      piTensorState (fun t => Matrix.toEuclideanCLM (n := ι t) (𝕜 := ℂ) (A t) (ψ t)) := by
  ext r
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, piTensorMatrix, piTensorState,
    WithLp.ofLp_toLp]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.prod_mul_distrib]

/-- Tensor product of a `T`-round unitary transition system into a single-round system of
dimension `∏ t, |ι t|`. -/
noncomputable def tensorMultiUTS {n T : ℕ} {ι : Fin T → Type*}
    [∀ t, Fintype (ι t)] [∀ t, DecidableEq (ι t)]
    (U : MultiRoundUTS n T ι) : UnitaryTransitionSystem n (∀ t : Fin T, ι t) where
  trans i b := ⟨piTensorMatrix (fun t => ((U.rounds t).trans i b).1),
    piTensorMatrix_mem_unitaryGroup (fun t => (U.rounds t).trans i b)⟩
  init := piTensorState (fun t => (U.rounds t).init)
  init_norm := by
    rw [norm_piTensorState]
    exact Finset.prod_eq_one fun t _ => (U.rounds t).init_norm

theorem finalState_tensorMultiUTS {n T : ℕ} {ι : Fin T → Type*}
    [∀ t, Fintype (ι t)] [∀ t, DecidableEq (ι t)]
    (U : MultiRoundUTS n T ι) (x : Fin n → Bool) :
    finalState (tensorMultiUTS U) x =
      piTensorState (fun t => finalState (U.rounds t) x) := by
  have hseg : ∀ (k : ℕ) (hk : k ≤ n),
      (segmentUnitary (tensorMultiUTS U) 0 k (by omega) (fun j => x ⟨j.1, by omega⟩)).1 =
        piTensorMatrix (fun t =>
          (segmentUnitary (U.rounds t) 0 k (by omega) (fun j => x ⟨j.1, by omega⟩)).1) := by
    intro k hk
    induction k with
    | zero =>
      simp only [segmentUnitary_zero, OneMemClass.coe_one]
      exact piTensorMatrix_one.symm
    | succ k ih =>
      rw [segmentUnitary_succ, Submonoid.coe_mul]
      simp only [Fin.val_castSucc]
      rw [ih (by omega)]
      have hstep : piTensorMatrix (fun t =>
            ((U.rounds t).trans ⟨0 + k, by omega⟩ (x ⟨k, by omega⟩)).1) *
          piTensorMatrix (fun t => (segmentUnitary (U.rounds t) 0 k (by omega)
            (fun j => x ⟨j.1, by omega⟩)).1) =
          piTensorMatrix (fun t =>
            (segmentUnitary (U.rounds t) 0 (k + 1) (by omega)
              (fun j => x ⟨j.1, by omega⟩)).1) := by
        rw [piTensorMatrix_mul]
        congr 1; ext t
        rw [segmentUnitary_succ]
        rfl
      exact hstep
  rw [finalState_eq, inputOperator_eq, hseg n (le_refl n)]
  have hinit : (tensorMultiUTS U).init = piTensorState (fun t => (U.rounds t).init) := rfl
  rw [hinit, toEuclideanCLM_piTensorMatrix_state]
  congr 1
  ext t
  rw [finalState_eq, inputOperator_eq]

/-- **General multi-round `ExistFail` lower bound (Table 1, `main.tex:241`)**:
For ANY `T`-round strategy `S` solving `ExistFail`, `n + 1 ≤ 2 ^ (S.spaceBudget * T)`,
so `Nat.clog 2 (n + 1) ≤ S.spaceBudget * T` (i.e., `S ≥ log₂(n + 1) / T`). -/
theorem multi_round_general_exist_lb {n T : ℕ} (S : Strategy n T)
    (hS : S.SolvesTask (@taskExist n)) :
    n + 1 ≤ 2 ^ (S.spaceBudget * T) ∧ Nat.clog 2 (n + 1) ≤ S.spaceBudget * T := by
  have huts := strategy_to_uts_reduction_exist S hS
  have horth : ∀ x : Fin n → Bool, x ≠ zeroBits n →
      inner ℂ (finalState (tensorMultiUTS (inducedMultiUTS S)) (zeroBits n))
        (finalState (tensorMultiUTS (inducedMultiUTS S)) x) = 0 := by
    intro x hx
    have hne : taskExist (zeroBits n) ≠ taskExist x := by
      have h0 : taskExist (zeroBits n) = false :=
        (taskExist_eq_false_iff _).mpr (funext (zeroBits_apply n))
      have h1 : taskExist x ≠ false := fun h =>
        hx (((taskExist_eq_false_iff x).mp h).trans (funext (zeroBits_apply n)).symm)
      rw [h0]; exact h1.symm
    rcases answer_separation (inducedMultiUTS S) taskExist huts hne with ⟨t, _, ht⟩
    rw [finalState_tensorMultiUTS, finalState_tensorMultiUTS, inner_piTensorState]
    exact Finset.prod_eq_zero (Finset.mem_univ t) ht
  have hdim := unitary_dim_lb (tensorMultiUTS (inducedMultiUTS S)) horth
  have hcard : Fintype.card (∀ t : Fin T, Fin (S.rounds t).ancillas → Bool) ≤
      2 ^ (S.spaceBudget * T) := by
    calc Fintype.card (∀ t : Fin T, Fin (S.rounds t).ancillas → Bool)
        = ∏ t : Fin T, 2 ^ (S.rounds t).ancillas := by simp [Fintype.card_pi]
      _ ≤ ∏ _t : Fin T, 2 ^ S.spaceBudget :=
            Finset.prod_le_prod fun t _ =>
              Nat.pow_le_pow_right (by norm_num) (S.ancillas_le_spaceBudget t)
      _ = 2 ^ (S.spaceBudget * T) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Nat.pow_mul]
  have hle := hdim.trans hcard
  exact ⟨hle, (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle⟩

/-! ### CRT prime-moduli upper bound and `Θ((log n) / T)` tightness -/

private theorem nat_prod_dvd_of_pairwise_coprime {ι : Type*}
    (s : Finset ι) (f : ι → ℕ) (m : ℕ)
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b))
    (hdvd : ∀ a ∈ s, f a ∣ m) :
    (∏ a ∈ s, f a) ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_rest : Nat.Coprime (f a) (∏ b ∈ s, f b) :=
      Nat.Coprime.prod_right fun b hb =>
        hcop a (Finset.mem_insert_self _ _) b (Finset.mem_insert_of_mem hb)
          (fun h => ha (h ▸ hb))
    have hdvd_s : (∏ b ∈ s, f b) ∣ m :=
      ih (fun x hx y hy hxy =>
        hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
        (fun x hx => hdvd x (Finset.mem_insert_of_mem hx))
    exact hcop_rest.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self _ _)) hdvd_s

/-- CRT prime-moduli `T`-round strategy for `ExistFail`: given `T` pairwise distinct primes
`p : Fin T → ℕ` with `n < ∏ t, p t` and `∀ t, p t ≤ M`, running modular counters modulo `p t`
across all `n` assertions in round `t` solves `ExistFail` with space `≤ Nat.clog 2 M + 1`. -/
theorem crt_prime_exist_ub {n T M : ℕ} (p : Fin T → ℕ)
    (hp_prime : ∀ t : Fin T, Nat.Prime (p t))
    (hp_inj : Function.Injective p)
    (hp_prod : n < ∏ t : Fin T, p t)
    (hp_le : ∀ t : Fin T, p t ≤ M) :
    ∃ S : Strategy n T, S.SolvesTask (@taskExist n) ∧ S.spaceBudget ≤ Nat.clog 2 M + 1 := by
  let S : Strategy n T := ⟨fun t => modCounterRound n (p t) Finset.univ⟩
  refine ⟨S, ?_, ?_⟩
  · rw [Strategy.solvesTask_iff]
    refine ⟨fun R => decide (∃ t : Fin T, R t ≠ fun _ => false), fun q Q F hF R hpos => ?_⟩
    have hR_iff : ∀ t : Fin T,
        (R t = fun _ => false) ↔ failCount Finset.univ F % p t = 0 := by
      intro t
      have htpos : 0 < readoutProb (S.rounds t) (execFinalState (S.rounds t) Q) (R t) := by
        by_contra hle
        have h0 : readoutProb (S.rounds t) (execFinalState (S.rounds t) Q) (R t) = 0 :=
          le_antisymm (not_lt.mp hle) (readoutProb_nonneg _ _ _)
        have hp0 : S.transcriptProb Q R = 0 := by
          rw [Strategy.transcriptProb_eq]
          exact Finset.prod_eq_zero (Finset.mem_univ t) h0
        linarith
      exact modCounterRound_readout_zero_iff (hp_prime t).one_le Finset.univ Q hF (R t) htpos
    cases hEx : taskExist F
    · rw [taskExist_eq_false_iff] at hEx
      rw [decide_eq_false_iff_not]
      push Not
      intro t
      rw [hR_iff t, failCount_eq_zero_of_all_false _ hEx, Nat.zero_mod]
    · rw [taskExist_eq_true_iff] at hEx
      rcases hEx with ⟨i, hi⟩
      rw [decide_eq_true_iff]
      by_contra hall
      push Not at hall
      have hdvd : ∀ t : Fin T, p t ∣ failCount Finset.univ F := fun t =>
        Nat.dvd_of_mod_eq_zero ((hR_iff t).mp (hall t))
      have hprod_dvd : (∏ t : Fin T, p t) ∣ failCount Finset.univ F :=
        nat_prod_dvd_of_pairwise_coprime Finset.univ p _
          (fun t₁ _ t₂ _ hne =>
            (Nat.coprime_primes (hp_prime t₁) (hp_prime t₂)).mpr fun h => hne (hp_inj h))
          (fun t _ => hdvd t)
      have hc_pos := failCount_pos_of_mem (Finset.mem_univ i) hi
      have hc_le : failCount Finset.univ F ≤ n := by
        have h := failCount_le_card (Finset.univ : Finset (Fin n)) F
        simpa using h
      have hge := Nat.le_of_dvd hc_pos hprod_dvd
      omega
  · rw [Strategy.spaceBudget_eq]
    refine Finset.sup_le fun t _ => ?_
    rw [show (S.rounds t).ancillas = Nat.clog 2 (p t) + 1 from modCounterRound_ancillas _ _ _]
    exact Nat.add_le_add_right (Nat.clog_mono_right 2 (hp_le t)) 1

private theorem nat_primeCounting_eq_card_Icc (N : ℕ) :
    Nat.primeCounting N = ((Finset.Icc 1 N).filter Nat.Prime).card := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨hp_lt, hp⟩; exact ⟨⟨hp.one_le, by omega⟩, hp⟩
  · rintro ⟨⟨_, hp_le⟩, hp⟩; exact ⟨by omega, hp⟩

private theorem nat_primeCounting_le_self (y : ℕ) : Nat.primeCounting y ≤ y := by
  rw [nat_primeCounting_eq_card_Icc]
  exact (Finset.card_filter_le _ _).trans (by simp)

private theorem primes_in_Ioc_ge {y : ℕ} (hy4 : 4 ≤ y) :
    y ≤ ((Finset.Ioc y (16 * y ^ 2)).filter Nat.Prime).card := by
  let M : ℕ := 16 * y ^ 2
  have hM4 : 4 ≤ M := by
    have : 16 ≤ y ^ 2 := by nlinarith
    omega
  have hcheb := Chebyshev.pi_ge_of_four_le hM4
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith
    rw [Real.exp_neg] at h1
    have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have h2 := mul_le_mul_of_nonneg_right h1 hexp_pos.le
    rw [inv_mul_cancel₀ hexp_pos.ne'] at h2
    linarith
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hyR : (4 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy4
  have hMcast : (M : ℝ) = 16 * (y : ℝ) ^ 2 := by simp [M]
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hlogM_le : Real.log (M : ℝ) ≤ 3 * (y : ℝ) := by
    have hMsq : (M : ℝ) = (4 * (y : ℝ)) ^ 2 := by rw [hMcast]; ring
    rw [hMsq, Real.log_pow, Real.log_mul (by norm_num) (by positivity)]
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hlogy : Real.log (y : ℝ) ≤ (y : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
    push_cast
    linarith
  have hratio : 2 * (y : ℝ) ≤ (M : ℝ) * Real.log 2 / Real.log (M : ℝ) := by
    rw [le_div_iff₀ hlogM_pos]
    have h1 : 2 * (y : ℝ) * Real.log (M : ℝ) ≤ 6 * (y : ℝ) ^ 2 := by nlinarith
    have h2 : 8 * (y : ℝ) ^ 2 ≤ (M : ℝ) * Real.log 2 := by rw [hMcast]; nlinarith
    linarith
  have hpiM : 2 * y ≤ Nat.primeCounting M := by
    have hle_real : ((2 * y : ℕ) : ℝ) ≤ (Nat.primeCounting M : ℝ) := by
      push_cast
      exact hratio.trans hcheb
    exact_mod_cast hle_real
  have hsub : ((Finset.Icc 1 M).filter Nat.Prime) =
      ((Finset.Icc 1 y).filter Nat.Prime) ∪ ((Finset.Ioc y M).filter Nat.Prime) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    have hyM : y ≤ M := by
      have : y ≤ y ^ 2 := by nlinarith
      omega
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hpy : p ≤ y
      · left; exact ⟨⟨h1, hpy⟩, hp⟩
      · right; exact ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, h2.trans hyM⟩, hp⟩
      · exact ⟨⟨by omega, h2⟩, hp⟩
  have hdisj : Disjoint ((Finset.Icc 1 y).filter Nat.Prime)
      ((Finset.Ioc y M).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2
    omega
  have hadd := Finset.card_union_of_disjoint hdisj
  rw [← hsub, ← nat_primeCounting_eq_card_Icc M, ← nat_primeCounting_eq_card_Icc y] at hadd
  have hpiy := nat_primeCounting_le_self y
  dsimp only [M] at hadd hpiM
  omega

private theorem nat_clog_two_le_logb_add_one {M : ℕ} (hM2 : 2 ≤ M) :
    (Nat.clog 2 M : ℝ) ≤ Real.logb 2 (M : ℝ) + 1 := by
  have hpos_c : 0 < Nat.clog 2 M := Nat.clog_pos (by norm_num) (by omega)
  have hlt : 2 ^ (Nat.clog 2 M - 1) < M :=
    (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
  have hltR : ((2 : ℝ) ^ (Nat.clog 2 M - 1)) < (M : ℝ) := by exact_mod_cast hlt
  have hlb : Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 M - 1)) ≤ Real.logb 2 (M : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hltR.le
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlb
  have hcast : ((Nat.clog 2 M - 1 : ℕ) : ℝ) = (Nat.clog 2 M : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (Nat.succ_le_of_lt hpos_c)
  linarith

/-- **Table 1 (`thm:multi-round-general-exist-loglog-tight`, `main.tex:241`)**:
For every constant `K ≥ 1`, there exist `C > 0` and `n₀` such that for all `n ≥ n₀` and all
`1 ≤ T ≤ K * (log n / log (log n))`, the general multi-round space complexity of `ExistFail`
satisfies `Θ((log n) / T)`: every `T`-round solver uses at least `(log₂ n) / T` ancillas, and
there exists a `T`-round CRT strategy using at most `C * ((log₂ n) / T)` ancillas. -/
theorem multi_round_general_exist_loglog_tight {K : ℝ} (hK : 1 ≤ K) :
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ 4 ≤ n₀ ∧
      ∀ (n T : ℕ), n₀ ≤ n → 1 ≤ T →
        (T : ℝ) ≤ K * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) →
        (∀ S : Strategy n T, S.SolvesTask (@taskExist n) →
          Real.logb 2 (n : ℝ) / (T : ℝ) ≤ (S.spaceBudget : ℝ)) ∧
        (∃ S : Strategy n T, S.SolvesTask (@taskExist n) ∧
          (S.spaceBudget : ℝ) ≤ C * (Real.logb 2 (n : ℝ) / (T : ℝ))) := by
  let n₀ : ℕ := max 4 (Nat.ceil (Real.exp (Real.exp (max (2 * K) 4))))
  refine ⟨8 * K + 12, n₀, by linarith, le_max_left _ _, fun n T hn hT hTbound => ?_⟩
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  have hlog_ge : Real.exp (max (2 * K) 4) ≤ Real.log (n : ℝ) := by
    have h1 : Real.exp (Real.exp (max (2 * K) 4)) ≤ (n : ℝ) := by
      calc Real.exp (Real.exp (max (2 * K) 4))
          ≤ (Nat.ceil (Real.exp (Real.exp (max (2 * K) 4))) : ℝ) := Nat.le_ceil _
        _ ≤ (n₀ : ℝ) := by exact_mod_cast le_max_right 4 _
        _ ≤ (n : ℝ) := by exact_mod_cast hn
    exact (Real.le_log_iff_exp_le (by positivity)).mpr h1
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hlog_ge
  have hloglog_ge : max (2 * K) 4 ≤ Real.log (Real.log (n : ℝ)) :=
    (Real.le_log_iff_exp_le hlog_pos).mpr hlog_ge
  have hloglog_pos : 0 < Real.log (Real.log (n : ℝ)) := by
    have : (4 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := (le_max_right _ _).trans hloglog_ge
    linarith
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  constructor
  · intro S hS
    have hpow : (n : ℝ) ≤ (2 : ℝ) ^ (S.spaceBudget * T) := by
      have hnat := (multi_round_general_exist_lb S hS).1
      have h1 : (n : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_succ n
      exact h1.trans (by exact_mod_cast hnat)
    have hlog2 : Real.logb 2 (n : ℝ) ≤ ((S.spaceBudget * T : ℕ) : ℝ) := by
      have h1 : Real.logb 2 (n : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (S.spaceBudget * T)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
    rw [div_le_iff₀ hTpos]
    simpa [Nat.cast_mul] using hlog2
  · let L : ℝ := Real.log (n : ℝ) / (T : ℝ)
    have hTmul : (T : ℝ) * Real.log (Real.log (n : ℝ)) ≤ K * Real.log (n : ℝ) := by
      have hdiv : (T : ℝ) / K ≤ Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) :=
        (div_le_iff₀' (by linarith)).mpr hTbound
      have h1 := (le_div_iff₀ hloglog_pos).mp hdiv
      calc (T : ℝ) * Real.log (Real.log (n : ℝ))
          = K * ((T : ℝ) / K * Real.log (Real.log (n : ℝ))) := by field_simp
        _ ≤ K * Real.log (n : ℝ) := by gcongr
    have hKL_ge : Real.log (Real.log (n : ℝ)) ≤ K * L := by
      rw [show K * L = K * Real.log (n : ℝ) / (T : ℝ) by rw [mul_div_assoc]]
      exact (le_div_iff₀ hTpos).mpr (by linarith)
    have hL_ge : 2 ≤ L := by
      have h2K : 2 * K ≤ Real.log (Real.log (n : ℝ)) := (le_max_left _ _).trans hloglog_ge
      nlinarith
    have hL_log : 2 * Real.log (Real.log (n : ℝ)) ≤ 2 * K * L := by linarith
    let y : ℕ := Nat.floor (Real.exp (2 * K * L)) + 4
    have hy4 : 4 ≤ y := by omega
    have hy_gt_exp : Real.exp (2 * K * L) < (y : ℝ) := by
      have hlt : Real.exp (2 * K * L) < (Nat.floor (Real.exp (2 * K * L)) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hycast : (y : ℝ) = (Nat.floor (Real.exp (2 * K * L)) : ℝ) + 4 := by simp [y]
      linarith
    have hy_gt_n : (n : ℝ) < (y : ℝ) ^ T := by
      have hexpL : Real.exp L < (y : ℝ) :=
        lt_of_le_of_lt (Real.exp_le_exp.mpr (by nlinarith)) hy_gt_exp
      calc (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log (by positivity)).symm
        _ = Real.exp ((T : ℝ) * L) := by congr 1; dsimp only [L]; field_simp
        _ = (Real.exp L) ^ T := by rw [Real.exp_nat_mul]
        _ < (y : ℝ) ^ T := pow_lt_pow_left₀ hexpL (Real.exp_pos L).le (by omega)
    have hT_le_y : T ≤ y := by
      have hexp_ge_sq : (Real.log (n : ℝ)) ^ 2 ≤ Real.exp (2 * K * L) := by
        calc (Real.log (n : ℝ)) ^ 2
            = (Real.exp (Real.log (Real.log (n : ℝ)))) ^ 2 := by rw [Real.exp_log hlog_pos]
          _ = Real.exp (2 * Real.log (Real.log (n : ℝ))) := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ Real.exp (2 * K * L) := Real.exp_le_exp.mpr hL_log
      have hK_le_log : K ≤ Real.log (n : ℝ) := by
        have h1 : 2 * K ≤ Real.exp (2 * K) := by
          have := Real.add_one_le_exp (2 * K); linarith
        have h2 : Real.exp (2 * K) ≤ Real.exp (max (2 * K) 4) :=
          Real.exp_le_exp.mpr (le_max_left _ _)
        linarith
      have hT_le_exp : (T : ℝ) ≤ Real.exp (2 * K * L) := by
        have hloglog_ge1 : (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := by
          have : (4 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := (le_max_right _ _).trans hloglog_ge
          linarith
        have h1 : (T : ℝ) ≤ K * Real.log (n : ℝ) :=
          hTbound.trans (mul_le_mul_of_nonneg_left (div_le_self hlog_pos.le hloglog_ge1)
            (by linarith))
        have h2 : K * Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hK_le_log hlog_pos.le
        exact (h1.trans h2).trans hexp_ge_sq
      exact le_of_lt (by exact_mod_cast lt_of_le_of_lt hT_le_exp hy_gt_exp)
    let M : ℕ := 16 * y ^ 2
    have hM2 : 2 ≤ M := by
      have : 16 ≤ y ^ 2 := by nlinarith
      omega
    have hcard_primes : T ≤ ((Finset.Ioc y M).filter Nat.Prime).card :=
      hT_le_y.trans (primes_in_Ioc_ge hy4)
    rcases Finset.exists_subset_card_eq hcard_primes with ⟨P, hPsub, hPcard⟩
    let pEmb := P.orderEmbOfFin hPcard
    have hp_prime : ∀ t : Fin T, Nat.Prime (pEmb t) := fun t =>
      (Finset.mem_filter.mp (hPsub (Finset.orderEmbOfFin_mem P hPcard t))).2
    have hp_gt : ∀ t : Fin T, y < pEmb t := fun t =>
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hPsub (Finset.orderEmbOfFin_mem P hPcard t))).1).1
    have hp_le : ∀ t : Fin T, pEmb t ≤ M := fun t =>
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hPsub (Finset.orderEmbOfFin_mem P hPcard t))).1).2
    have hp_prod : n < ∏ t : Fin T, pEmb t := by
      have h1 : y ^ T ≤ ∏ t : Fin T, pEmb t := by
        calc y ^ T = ∏ _t : Fin T, y := by simp
          _ ≤ ∏ t : Fin T, pEmb t := Finset.prod_le_prod fun t _ => le_of_lt (hp_gt t)
      have hny : n < y ^ T := by exact_mod_cast hy_gt_n
      omega
    rcases crt_prime_exist_ub pEmb hp_prime pEmb.injective hp_prod hp_le with ⟨S, hsol, hsp⟩
    refine ⟨S, hsol, ?_⟩
    have hy_le : (y : ℝ) ≤ 2 * Real.exp (2 * K * L) := by
      have hexp_ge4 : (4 : ℝ) ≤ Real.exp (2 * K * L) := by
        have h4 : (4 : ℝ) ≤ 2 * K * L := by nlinarith
        have h1 := Real.add_one_le_exp (2 * K * L)
        linarith
      have hfl : (Nat.floor (Real.exp (2 * K * L)) : ℝ) ≤ Real.exp (2 * K * L) :=
        Nat.floor_le (Real.exp_pos _).le
      have hycast : (y : ℝ) = (Nat.floor (Real.exp (2 * K * L)) : ℝ) + 4 := by simp [y]
      linarith
    have hM_le : (M : ℝ) ≤ 64 * Real.exp (4 * K * L) := by
      have hMcast : (M : ℝ) = 16 * (y : ℝ) ^ 2 := by simp [M]
      rw [hMcast]
      calc 16 * (y : ℝ) ^ 2
          ≤ 16 * (2 * Real.exp (2 * K * L)) ^ 2 := by gcongr
        _ = 64 * (Real.exp (2 * K * L)) ^ 2 := by ring
        _ = 64 * Real.exp (4 * K * L) := by
              rw [← Real.exp_nat_mul]; congr 2; push_cast; ring
    have hclog_le : (Nat.clog 2 M : ℝ) ≤ Real.logb 2 (M : ℝ) + 1 :=
      nat_clog_two_le_logb_add_one hM2
    have hlogb_M : Real.logb 2 (M : ℝ) ≤ 6 + 4 * K * (Real.logb 2 (n : ℝ) / (T : ℝ)) := by
      have h1 : Real.logb 2 (M : ℝ) ≤ Real.logb 2 (64 * Real.exp (4 * K * L)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hM_le
      have h64 : Real.logb 2 64 = 6 := by
        rw [show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]
        norm_num
      have hexp_b : Real.logb 2 (Real.exp (4 * K * L)) =
          4 * K * (Real.logb 2 (n : ℝ) / (T : ℝ)) := by
        rw [Real.logb, Real.log_exp, Real.logb]
        dsimp only [L]
        ring
      rw [Real.logb_mul (by norm_num) (Real.exp_pos _).ne', h64, hexp_b] at h1
      exact h1
    have hlogb_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) / (T : ℝ) := by
      rw [Real.logb, div_right_comm]
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      rw [le_div_iff₀ hlog2_pos, one_mul]
      change Real.log 2 ≤ L
      linarith
    have hspR : (S.spaceBudget : ℝ) ≤ (Nat.clog 2 M : ℝ) + 1 := by exact_mod_cast hsp
    nlinarith

end Papers.arxiv_2607_11665
