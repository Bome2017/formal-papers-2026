module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Peregudin, Ngoc Tuan Dinh, "Minimal
   Experiments for Robust Stabilization: Information, Spectral Geometry, and Duration",
   arXiv:2610.02187 (v1), https://arxiv.org/abs/2610.02187v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02187.InformationCriteria
public import Papers.arxiv_2610_02187.Model
public import Papers.arxiv_2610_02187.Tolerance
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Real.Basic

import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Order.Interval.Set.Infinite

/-!
# Exact Universal Minimum Durations and Pulse Input Sequences

This module formalizes the exact-state and measured-state pulse input sequences
`\eqref{eq:word-e}`–`\eqref{eq:word-s}`, short-experiment tolerances `\eqref{eq:short-tolerances}`,
universal predetermined sequences, diagonal polynomial realizations on prescribed disjoint open
intervals in `(0, 1)`, lower bounds for predetermined and single-input causal policies, and
Theorem 2 from Section 3 and Appendix B of
Peregudin and Dinh (`arXiv:2610.02187v1`).

## Main declarations

- `exactPulseInput`, `measPulseInput`, `exactPulseInput_colVec_norm_le_one`,
  `measPulseInput_colVec_norm_le_one`, `exactPulseTolerance`, `measPulseTolerance`,
  `IsUniversalPredetermined`: pulse sequences, short tolerances, and universality predicate.
- `exactPulseInput_prevBlock_rank_eq`, `measPulseInput_fromRows_rank_eq`,
  `isUniversalPredetermined_exactPulseInput`, `isUniversalPredetermined_measPulseInput`:
  attainment of the minimum universal durations `m * n + 1` and `m * (n + 1)`.
- `exists_diagonal_realization_of_poly`, `exists_diagonal_zero_tolerance_measured_of_lt`,
  `exists_diagonal_zero_tolerance_exact_of_lt`, `causal_zero_tolerance_single_input_of_le`,
  `theorem_minimal`: diagonal realizations, duration lower bounds, and Theorem 2.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.02187v1`):
- Section 3 (`\label{sec:experiments}`, eqs. `\eqref{eq:word-e}`–`\eqref{eq:short-tolerances}`,
  Theorem 2 `\label{thm:minimal}`).
- Appendix B: proof of Theorem 2.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_02187

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-! ### 1. Pulse Sequences, Short-Experiment Tolerances, and Universality -/

section PulseSequences

/-- Exact-state pulse input sequence `U_exact ∈ ℝ^{m × (m n + 1)}` applying `e_{j+1}` at step
`j * n` for `0 ≤ j < m` and `0` elsewhere (`\eqref{eq:word-e}`). -/
def exactPulseInput (n m : ℕ) : Matrix (Fin m) (Fin (m * n + 1)) ℝ :=
  Matrix.of fun r t ↦ if t.1 = r.1 * n then 1 else 0

lemma exactPulseInput_def (n m : ℕ) :
    exactPulseInput n m = Matrix.of fun r t ↦ if t.1 = r.1 * n then 1 else 0 := by rfl

@[simp] lemma exactPulseInput_apply (n m : ℕ) (r : Fin m) (t : Fin (m * n + 1)) :
    exactPulseInput n m r t = if t.1 = r.1 * n then 1 else 0 := by rfl

/-- Measured-state pulse input sequence `U_meas ∈ ℝ^{m × m(n + 1)}` applying `e_{j+1}` at step
`j * (n + 1)` for `0 ≤ j < m` and `0` elsewhere (`\eqref{eq:word-s}`). -/
def measPulseInput (n m : ℕ) : Matrix (Fin m) (Fin (m * (n + 1))) ℝ :=
  Matrix.of fun r t ↦ if t.1 = r.1 * (n + 1) then 1 else 0

lemma measPulseInput_def (n m : ℕ) :
    measPulseInput n m = Matrix.of fun r t ↦ if t.1 = r.1 * (n + 1) then 1 else 0 := by rfl

@[simp] lemma measPulseInput_apply (n m : ℕ) (r : Fin m) (t : Fin (m * (n + 1))) :
    measPulseInput n m r t = if t.1 = r.1 * (n + 1) then 1 else 0 := by rfl

lemma exactPulseInput_colVec_norm_le_one (n m : ℕ) (t : Fin (m * n + 1)) :
    ‖colVec (exactPulseInput n m) t‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun r ↦ ?_
  rw [colVec_apply, exactPulseInput_apply]
  split_ifs <;> simp

lemma measPulseInput_colVec_norm_le_one (n m : ℕ) (t : Fin (m * (n + 1))) :
    ‖colVec (measPulseInput n m) t‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun r ↦ ?_
  rw [colVec_apply, measPulseInput_apply]
  split_ifs <;> simp

/-- Exact-state short-experiment tolerance `E_exact = ε_{mn+1}^0(U_exact; A, B)`
(`\eqref{eq:short-tolerances}`). -/
def exactPulseTolerance {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    ℝ :=
  tolerance 0 (m * n + 1) (predeterminedPolicy (exactPulseInput n m)) A B

lemma exactPulseTolerance_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    exactPulseTolerance A B =
      tolerance 0 (m * n + 1) (predeterminedPolicy (exactPulseInput n m)) A B := by rfl

/-- Measured-state short-experiment tolerance `E_meas^κ = ε_{m(n+1)}^κ(U_meas; A, B)`
(`\eqref{eq:short-tolerances}`). -/
def measPulseTolerance (κ : ℝ) {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  tolerance κ (m * (n + 1)) (predeterminedPolicy (measPulseInput n m)) A B

lemma measPulseTolerance_def (κ : ℝ) {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    measPulseTolerance κ A B =
      tolerance κ (m * (n + 1)) (predeterminedPolicy (measPulseInput n m)) A B := by rfl

/-- A predetermined input sequence `U ∈ ℝ^{m × T}` is *universal* at error ratio `κ` for `n`-state
plants if `‖u_t‖_∞ ≤ 1` for all `t` and every controllable real pair `(A, B)` has strictly positive
tolerance `ε_T^κ(U; A, B) > 0`. -/
def IsUniversalPredetermined (κ : ℝ) {n m T : ℕ} (U : Matrix (Fin m) (Fin T) ℝ) : Prop :=
  (∀ t : Fin T, ‖colVec U t‖ ≤ 1) ∧
    ∀ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ),
      A.IsControllable B → 0 < tolerance κ T (predeterminedPolicy U) A B

lemma isUniversalPredetermined_def (κ : ℝ) {n m T : ℕ} (U : Matrix (Fin m) (Fin T) ℝ) :
    IsUniversalPredetermined (n := n) κ U =
      ((∀ t : Fin T, ‖colVec U t‖ ≤ 1) ∧
        ∀ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ),
          A.IsControllable B → 0 < tolerance κ T (predeterminedPolicy U) A B) := by rfl

lemma isUniversalPredetermined_iff {κ : ℝ} {n m T : ℕ} {U : Matrix (Fin m) (Fin T) ℝ} :
    IsUniversalPredetermined (n := n) κ U ↔
      (∀ t : Fin T, ‖colVec U t‖ ≤ 1) ∧
        ∀ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ),
          A.IsControllable B → 0 < tolerance κ T (predeterminedPolicy U) A B := by
  rw [isUniversalPredetermined_def]

end PulseSequences

/-! ### 2. Pulse Sequence Rank Attainment (Appendix B) -/

section Attainment

private lemma colVec_stateTrajMat_zero_eq_sum {n m T : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) (k : ℕ) (hk : k < T + 1) :
    colVec (stateTrajMat A B U 0) ⟨k, hk⟩ =
      ∑ s : Fin T, if s.1 < k then (A ^ (k - 1 - s.1) * B) *ᵥ colVec U s else 0 := by
  induction k with
  | zero => ext i; simp [colVec_apply, stateTrajMat_zero]
  | succ k ih =>
    let t : Fin T := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    have hsucc := stateTrajMat_col_succ A B U 0 t
    have hw0 : colVec (0 : Matrix (Fin n) (Fin T) ℝ) t = 0 := by ext i; simp [colVec_apply]
    rw [hw0, add_zero] at hsucc
    have hprev := ih (Nat.lt_trans t.isLt (Nat.lt_succ_self T))
    change colVec (stateTrajMat A B U 0) t.succ = _
    rw [hsucc]
    change A *ᵥ colVec (stateTrajMat A B U 0) ⟨k, _⟩ + B *ᵥ colVec U t = _
    rw [hprev]
    have hmulSum :
        A *ᵥ (∑ s : Fin T, if s.1 < k then (A ^ (k - 1 - s.1) * B) *ᵥ colVec U s else 0) =
          ∑ s : Fin T, if s.1 < k then (A ^ (k - s.1) * B) *ᵥ colVec U s else 0 := by
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs with hs
      · rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ',
          show k - 1 - s.1 + 1 = k - s.1 by omega]
      · simp
    have hsingle :
        B *ᵥ colVec U t =
          ∑ s : Fin T, if s = t then (A ^ (k - s.1) * B) *ᵥ colVec U s else 0 := by
      rw [Finset.sum_ite_eq' Finset.univ t]; simp [t]
    rw [hmulSum, hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hlt : s.1 < k
    · have hne : s ≠ t := fun h ↦ by simp [h, t] at hlt
      simp [hlt, hne, show s.1 < k + 1 by omega]
    · by_cases heq : s = t
      · subst heq; simp [t]
      · have hgt : ¬ s.1 < k + 1 := fun h ↦ heq (Fin.ext (by change s.1 = k; omega))
        simp [hlt, heq, hgt]

private lemma colVec_stateTrajMat_pulse_eq_sum {n m T L : ℕ} (hL : 0 < L)
    (hT : m * L ≤ T) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ)
    (hU : ∀ (r : Fin m) (t : Fin T), U r t = if t.1 = r.1 * L then 1 else 0)
    (k : ℕ) (hk : k < T + 1) :
    colVec (stateTrajMat A B U 0) ⟨k, hk⟩ =
      ∑ r : Fin m,
        if r.1 * L < k then (A ^ (k - 1 - r.1 * L) * B) *ᵥ Pi.single r 1 else 0 := by
  rw [colVec_stateTrajMat_zero_eq_sum A B U k hk]
  have hcol : ∀ s : Fin T,
      colVec U s = ∑ r : Fin m, if s.1 = r.1 * L then Pi.single r (1 : ℝ) else 0 := by
    intro s; ext r
    simp only [colVec_apply, hU r s, Finset.sum_apply]
    rw [Finset.sum_eq_single r]
    · split_ifs <;> simp
    · intro r' _ hne; split_ifs <;> simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hstep :
      (∑ s : Fin T, if s.1 < k then (A ^ (k - 1 - s.1) * B) *ᵥ colVec U s else 0) =
        ∑ s : Fin T, ∑ r : Fin m,
          if s.1 = r.1 * L then
            if s.1 < k then (A ^ (k - 1 - s.1) * B) *ᵥ Pi.single r 1 else 0
          else 0 := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs
    · rw [hcol s, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs <;> simp
    · simp
  rw [hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hr_lt : r.1 * L < T := by
    have h1 : (r.1 + 1) * L ≤ m * L := Nat.mul_le_mul_right L r.isLt
    rw [Nat.add_mul, one_mul] at h1; omega
  let s₀ : Fin T := ⟨r.1 * L, hr_lt⟩
  rw [Finset.sum_eq_single s₀]
  · simp [s₀]
  · intro s _ hne
    simp [show s.1 ≠ r.1 * L from fun h ↦ hne (Fin.ext h)]
  · intro h; exact absurd (Finset.mem_univ s₀) h

private lemma dotProduct_pow_mul_eq_zero_of_lt_card {n m : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (a : Fin n → ℝ) (v : Fin m → ℝ)
    (h : ∀ p < n, a ⬝ᵥ ((A ^ p * B) *ᵥ v) = 0) :
    ∀ p : ℕ, a ⬝ᵥ ((A ^ p * B) *ᵥ v) = 0 := by
  intro p
  let χ : Polynomial ℝ := A.charpoly
  have hχ_monic : χ.Monic := Matrix.charpoly_monic A
  have hχ_deg : χ.natDegree = n := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  let rem : Polynomial ℝ := Polynomial.X ^ p %ₘ χ
  have hAp : A ^ p = Polynomial.aeval A rem := by
    have hev := congrArg (Polynomial.aeval A) (Polynomial.modByMonic_add_div (Polynomial.X ^ p) χ)
    have hχ0 : Polynomial.aeval A χ = 0 := Matrix.aeval_self_charpoly A
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, hχ0, zero_mul, add_zero] at hev
    exact hev.symm
  have hrem_deg : rem.natDegree < n := by
    by_cases hr0 : rem = 0
    · simp [hr0, Nat.pos_of_ne_zero (NeZero.ne n)]
    · have hlt := Polynomial.degree_modByMonic_lt (Polynomial.X ^ p) hχ_monic
      rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hχ_monic.ne_zero,
        hχ_deg] at hlt
      exact WithBot.coe_lt_coe.mp hlt
  have hAp_sum : A ^ p = ∑ d ∈ Finset.range n, rem.coeff d • A ^ d := by
    conv_lhs => rw [hAp, rem.as_sum_range' n hrem_deg, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ by rw [Polynomial.aeval_monomial, Algebra.smul_def]
  rw [hAp_sum, Matrix.sum_mul, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  rw [Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    h d (Finset.mem_range.mp hd), mul_zero]

private lemma eq_zero_of_isControllable_dotProduct_zero {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : A.IsControllable B) {a : Fin n → ℝ}
    (ha : ∀ (r : Fin m) (p : ℕ), a ⬝ᵥ ((A ^ p * B) *ᵥ Pi.single r 1) = 0) :
    a = 0 := by
  let S : Submodule ℝ (Fin n → ℝ) :=
    { carrier := {w | a ⬝ᵥ w = 0}
      zero_mem' := by simp
      add_mem' := fun hx hy ↦ by
        change a ⬝ᵥ (_ + _) = 0
        rw [dotProduct_add, hx, hy, add_zero]
      smul_mem' := fun c x hx ↦ by
        change a ⬝ᵥ (c • x) = 0
        rw [dotProduct_smul, hx, smul_zero] }
  have hle : Matrix.reachableSubmodule A B ≤ S := by
    rw [Matrix.reachableSubmodule_def]
    refine iSup_le fun p ↦ ?_
    rintro _ ⟨v, rfl⟩
    change a ⬝ᵥ ((A ^ p * B) *ᵥ v) = 0
    have hv : v = ∑ r : Fin m, v r • Pi.single r (1 : ℝ) := by ext r; simp [Pi.single_apply]
    rw [hv, Matrix.mulVec_sum, dotProduct_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, ha r p, mul_zero]
  have haS : a ∈ S := hle (by rw [Matrix.isControllable_iff.mp hctrl]; trivial)
  have hnorm : l2VecNorm a ^ 2 = 0 := by rw [l2VecNorm_sq_eq_dotProduct]; exact haS
  exact (l2VecNorm_eq_zero_iff a).mp (sq_eq_zero_iff.mp hnorm)

private lemma rank_eq_card_of_vecMul_eq_zero {r c : Type*} [Fintype r] [Fintype c]
    (M : Matrix r c ℝ) (h : ∀ a : r → ℝ, a ᵥ* M = 0 → a = 0) :
    M.rank = Fintype.card r := by
  have hker : LinearMap.ker (Matrix.mulVecLin Mᵀ) = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun a ha ↦ h a (by
      rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose] at ha)
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin Mᵀ)
  rw [hker, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card] at hrn
  rw [← Matrix.rank_transpose M]
  exact hrn

private lemma pulse_step_annihilate {n m T L : ℕ} [NeZero n] (hnL : n ≤ L) (hT : m * L ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ)
    (hU : ∀ (r : Fin m) (t : Fin T), U r t = if t.1 = r.1 * L then 1 else 0)
    (a : Fin n → ℝ) {j : ℕ} (hj : j < m)
    (hprev : ∀ r' : Fin m, r'.1 < j → ∀ p : ℕ, a ⬝ᵥ ((A ^ p * B) *ᵥ Pi.single r' 1) = 0)
    (hstep : ∀ p : ℕ, p < n → ∃ hk : j * L + p + 1 < T + 1,
      a ⬝ᵥ colVec (stateTrajMat A B U 0) ⟨j * L + p + 1, hk⟩ = 0) :
    ∀ p : ℕ, a ⬝ᵥ ((A ^ p * B) *ᵥ Pi.single ⟨j, hj⟩ 1) = 0 := by
  have hL : 0 < L := lt_of_lt_of_le (Nat.pos_of_ne_zero (NeZero.ne n)) hnL
  refine dotProduct_pow_mul_eq_zero_of_lt_card A B a (Pi.single ⟨j, hj⟩ 1) fun p hp ↦ ?_
  obtain ⟨hk, h0⟩ := hstep p hp
  rw [colVec_stateTrajMat_pulse_eq_sum hL hT A B U hU _ hk, dotProduct_sum] at h0
  rw [Finset.sum_eq_single ⟨j, hj⟩] at h0
  · have hrl : j * L < j * L + p + 1 := by omega
    have hexp : j * L + p + 1 - 1 - j * L = p := by omega
    simpa only [hrl, ↓reduceIte, hexp] using h0
  · intro r' _ hne
    by_cases hr'l : r'.1 < j
    · split_ifs
      · exact hprev r' hr'l _
      · simp
    · have hr'ge : j + 1 ≤ r'.1 := by
        have hval : r'.1 ≠ j := fun h ↦ hne (Fin.ext h)
        omega
      have hnot : ¬ r'.1 * L < j * L + p + 1 := by
        have h1 : (j + 1) * L ≤ r'.1 * L := Nat.mul_le_mul_right L hr'ge
        rw [Nat.add_mul, one_mul] at h1; omega
      simp [hnot]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Attainment of the exact-state rank condition: for every controllable
pair `(A, B)` with `n, m ≥ 1`, the pulse input `U_exact` yields `rank X⁰ = n`. -/
theorem exactPulseInput_prevBlock_rank_eq {n m : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : A.IsControllable B) :
    (prevBlock (stateTrajMat A B (exactPulseInput n m) 0)).rank = n := by
  let U := exactPulseInput n m
  let X0 := prevBlock (stateTrajMat A B U 0)
  suffices hnull : ∀ a : Fin n → ℝ, a ᵥ* X0 = 0 → a = 0 by
    simpa only [Fintype.card_fin] using rank_eq_card_of_vecMul_eq_zero X0 hnull
  intro a ha
  have hdot : ∀ t : Fin (m * n + 1), a ⬝ᵥ colVec (stateTrajMat A B U 0) t.castSucc = 0 := fun t ↦ by
    simpa only [X0, Matrix.vecMul, dotProduct, prevBlock_apply, colVec_apply, Pi.zero_apply]
      using congrFun ha t
  have hind : ∀ j : ℕ, j ≤ m →
      ∀ r : Fin m, r.1 < j → ∀ p : ℕ, a ⬝ᵥ ((A ^ p * B) *ᵥ Pi.single r 1) = 0 := by
    intro j; induction j with
    | zero => intro _ r hr; omega
    | succ j ih =>
      intro hj r hr
      by_cases hlt : r.1 < j
      · exact ih (Nat.le_of_succ_le hj) r hlt
      · have hr_eq : r = ⟨j, hj⟩ := Fin.ext (by dsimp only; omega)
        rw [hr_eq]
        refine pulse_step_annihilate le_rfl (Nat.le_succ (m * n)) A B U
          (fun r' s ↦ exactPulseInput_apply n m r' s) a hj (ih (Nat.le_of_succ_le hj)) fun p hp ↦ ?_
        have ht_lt : j * n + p + 1 < m * n + 1 := by
          have h1 : (j + 1) * n ≤ m * n := Nat.mul_le_mul_right n hj
          rw [Nat.add_mul, one_mul] at h1; omega
        exact ⟨Nat.lt_trans ht_lt (Nat.lt_succ_self _), hdot ⟨j * n + p + 1, ht_lt⟩⟩
  exact eq_zero_of_isControllable_dotProduct_zero hctrl fun r p ↦ hind m le_rfl r r.isLt p

/-- Attainment of the measured-state rank condition: for every
controllable pair `(A, B)` with `n, m ≥ 1`, the pulse input `U_meas` satisfies
`rank [X⁰; U_meas] = n + rank U_meas`. -/
theorem measPulseInput_fromRows_rank_eq {n m : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : A.IsControllable B) :
    (Matrix.fromRows (prevBlock (stateTrajMat A B (measPulseInput n m) 0))
      (measPulseInput n m)).rank = n + (measPulseInput n m).rank := by
  let U := measPulseInput n m
  let X0 := prevBlock (stateTrajMat A B U 0)
  have hU_rank : U.rank = m := by
    simpa only [Fintype.card_fin] using rank_eq_card_of_vecMul_eq_zero U fun c hc ↦ by
      ext r
      have ht_lt : r.1 * (n + 1) < m * (n + 1) := by
        have h1 : (r.1 + 1) * (n + 1) ≤ m * (n + 1) := Nat.mul_le_mul_right (n + 1) r.isLt
        rw [Nat.add_mul, one_mul] at h1; omega
      have ht := congrFun hc ⟨r.1 * (n + 1), ht_lt⟩
      simp only [Matrix.vecMul, dotProduct, U, measPulseInput_apply, Pi.zero_apply] at ht
      rw [Finset.sum_eq_single r] at ht
      · simpa using ht
      · intro r' _ hne
        have hval : r.1 * (n + 1) ≠ r'.1 * (n + 1) := fun h ↦
          hne (Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) h).symm)
        simp [hval]
      · intro h; exact absurd (Finset.mem_univ r) h
  rw [hU_rank]
  suffices hnull : ∀ v : Fin n ⊕ Fin m → ℝ, v ᵥ* Matrix.fromRows X0 U = 0 → v = 0 by
    simpa only [Fintype.card_sum, Fintype.card_fin] using
      rank_eq_card_of_vecMul_eq_zero (Matrix.fromRows X0 U) hnull
  intro v hv
  let a : Fin n → ℝ := fun i ↦ v (Sum.inl i)
  let c : Fin m → ℝ := fun r ↦ v (Sum.inr r)
  have hdot : ∀ t : Fin (m * (n + 1)),
      a ⬝ᵥ colVec (stateTrajMat A B U 0) t.castSucc + c ⬝ᵥ colVec U t = 0 := fun t ↦ by
    simpa only [a, c, X0, Matrix.vecMul, dotProduct, Fintype.sum_sum_type,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, prevBlock_apply, colVec_apply,
      Pi.zero_apply] using congrFun hv t
  have hind : ∀ j : ℕ, j ≤ m →
      (∀ r : Fin m, r.1 < j → ∀ p : ℕ, a ⬝ᵥ ((A ^ p * B) *ᵥ Pi.single r 1) = 0) ∧
      (∀ r : Fin m, r.1 < j → c r = 0) := by
    intro j; induction j with
    | zero => exact fun _ ↦ ⟨fun r hr ↦ by omega, fun r hr ↦ by omega⟩
    | succ j ih =>
      intro hj
      obtain ⟨iha, ihc⟩ := ih (Nat.le_of_succ_le hj)
      let r₀ : Fin m := ⟨j, hj⟩
      have hcr₀ : c r₀ = 0 := by
        have ht_lt : j * (n + 1) < m * (n + 1) := by
          have h1 : (j + 1) * (n + 1) ≤ m * (n + 1) := Nat.mul_le_mul_right (n + 1) hj
          rw [Nat.add_mul, one_mul] at h1; omega
        let t₀ : Fin (m * (n + 1)) := ⟨j * (n + 1), ht_lt⟩
        have h0 := hdot t₀
        have hx0 : a ⬝ᵥ colVec (stateTrajMat A B U 0) t₀.castSucc = 0 := by
          have hcol := colVec_stateTrajMat_pulse_eq_sum (Nat.succ_pos n) le_rfl A B U
            (fun r' s ↦ measPulseInput_apply n m r' s) t₀.1
            (Nat.lt_trans t₀.isLt (Nat.lt_succ_self _))
          change a ⬝ᵥ colVec (stateTrajMat A B U 0) ⟨t₀.1, _⟩ = 0
          rw [hcol, dotProduct_sum]
          refine Finset.sum_eq_zero fun r' _ ↦ ?_
          split_ifs with hlt
          · have hr'lt : r'.1 < j := by
              by_contra hge
              have h1 : j * (n + 1) ≤ r'.1 * (n + 1) :=
                Nat.mul_le_mul_right (n + 1) (Nat.le_of_not_lt hge)
              change r'.1 * (n + 1) < j * (n + 1) at hlt; omega
            exact iha r' hr'lt _
          · simp
        have hcu : c ⬝ᵥ colVec U t₀ = c r₀ := by
          simp only [dotProduct, colVec_apply, U, measPulseInput_apply]
          rw [Finset.sum_eq_single r₀]
          · simp [t₀, r₀]
          · intro r' _ hne
            have hval : j * (n + 1) ≠ r'.1 * (n + 1) := fun h ↦
              hne (Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) h).symm)
            simpa only [t₀] using by simp [hval]
          · intro h; exact absurd (Finset.mem_univ r₀) h
        linarith
      have har₀ : ∀ p : ℕ, a ⬝ᵥ ((A ^ p * B) *ᵥ Pi.single r₀ 1) = 0 := by
        refine pulse_step_annihilate (Nat.le_succ n) le_rfl A B U
          (fun r' s ↦ measPulseInput_apply n m r' s) a hj iha fun p hp ↦ ?_
        have ht_lt : j * (n + 1) + p + 1 < m * (n + 1) := by
          have h1 : (j + 1) * (n + 1) ≤ m * (n + 1) := Nat.mul_le_mul_right (n + 1) hj
          rw [Nat.add_mul, one_mul] at h1; omega
        let t : Fin (m * (n + 1)) := ⟨j * (n + 1) + p + 1, ht_lt⟩
        have h0 := hdot t
        have hcu : c ⬝ᵥ colVec U t = 0 := by
          simp only [dotProduct, colVec_apply, U, measPulseInput_apply]
          refine Finset.sum_eq_zero fun r' _ ↦ ?_
          have hne : t.1 ≠ r'.1 * (n + 1) := fun heq ↦ by
            have hmod := congrArg (· % (n + 1)) heq
            dsimp only [t] at hmod
            rw [Nat.mul_mod_left, show j * (n + 1) + p + 1 = (p + 1) + j * (n + 1) by omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : p + 1 < n + 1)] at hmod
            omega
          simp [hne]
        rw [hcu, add_zero] at h0
        exact ⟨Nat.lt_trans ht_lt (Nat.lt_succ_self _), h0⟩
      refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
      · by_cases hlt : r.1 < j
        · exact iha r hlt
        · rw [show r = r₀ from Fin.ext (by dsimp only [r₀]; omega)]; exact har₀
      · by_cases hlt : r.1 < j
        · exact ihc r hlt
        · rw [show r = r₀ from Fin.ext (by dsimp only [r₀]; omega)]; exact hcr₀
  obtain ⟨ha_all, hc_all⟩ := hind m le_rfl
  have ha0 : a = 0 := eq_zero_of_isControllable_dotProduct_zero hctrl fun r p ↦ ha_all r r.isLt p
  ext x; cases x with
  | inl i => exact congrFun ha0 i
  | inr r => exact hc_all r r.isLt

/-- Universality of `U_exact` for exact-state experiments. -/
theorem isUniversalPredetermined_exactPulseInput (n m : ℕ) [NeZero n] :
    IsUniversalPredetermined (n := n) 0 (exactPulseInput n m) :=
  isUniversalPredetermined_iff.mpr ⟨exactPulseInput_colVec_norm_le_one n m, fun _ _ hctrl ↦
    tolerance_zero_pos_of_prevBlock_rank_eq (exactPulseInput_prevBlock_rank_eq hctrl)
      (exactPulseInput_colVec_norm_le_one n m)⟩

/-- Universality of `U_meas` for every fixed error ratio `κ ≥ 0`. -/
theorem isUniversalPredetermined_measPulseInput (n m : ℕ) [NeZero n]
    {κ : ℝ} (hκ : 0 ≤ κ) :
    IsUniversalPredetermined (n := n) κ (measPulseInput n m) :=
  isUniversalPredetermined_iff.mpr ⟨measPulseInput_colVec_norm_le_one n m, fun _ _ hctrl ↦
    tolerance_pos_of_fromRows_rank_eq hκ (measPulseInput_fromRows_rank_eq hctrl)
      (measPulseInput_colVec_norm_le_one n m)⟩

end Attainment

/-! ### 3. Diagonal Polynomial Realization on Prescribed Disjoint Open Intervals -/

section DiagonalRealization

private lemma finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff ℝ k) f s

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    Polynomial.eval x (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.eval x (f i) :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma coeff_sum_fin {T : ℕ} (f : Fin T → ℝ) (k : ℕ) :
    (∑ s : Fin T, Polynomial.C (f s) * Polynomial.X ^ s.1).coeff k =
      if hk : k < T then f ⟨k, hk⟩ else 0 := by
  rw [finset_sum_coeff]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro s _ hne; simp [show k ≠ s.1 from fun h ↦ hne (Fin.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun s _ ↦ ?_
    simp [show k ≠ s.1 from fun h ↦ hk (h ▸ s.isLt)]

private lemma coeff_mul_congr_of_lt {T : ℕ} {P Q : Polynomial ℝ} (R : Polynomial ℝ)
    (h : ∀ k < T, P.coeff k = Q.coeff k) :
    ∀ k < T, (R * P).coeff k = (R * Q).coeff k := by
  intro k hk
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [h x.2 (lt_of_le_of_lt (Nat.le_of_add_left_le (Finset.mem_antidiagonal.mp hx).le) hk)]

private lemma coeff_one_sub_C_mul_X_mul (lam : ℝ) (P : Polynomial ℝ) (k : ℕ) :
    ((1 - Polynomial.C lam * Polynomial.X) * P).coeff k =
      P.coeff k - (if k = 0 then 0 else lam * P.coeff (k - 1)) := by
  rw [sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul]
  cases k with
  | zero => simp
  | succ k => simp [Polynomial.coeff_X_mul]

private lemma diagonal_isControllable_of_injective_row_ne_zero {n m : ℕ}
    {lam : Fin n → ℝ} (hinj : Function.Injective lam) {B : Matrix (Fin n) (Fin m) ℝ}
    (hrow : ∀ i : Fin n, ∃ r : Fin m, B i r ≠ 0) :
    (Matrix.diagonal lam).IsControllable B := by
  rw [Matrix.isControllable_real_iff_pbh]
  intro μ v hv heig hBv
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, v i₀ ≠ 0 := Function.ne_iff.mp hv
  have hcoord : ∀ i : Fin n, (lam i : ℂ) * v i = μ * v i := fun i ↦ by
    simpa [Matrix.diagonal_transpose, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      using congrFun heig i
  have hμ : μ = (lam i₀ : ℂ) := mul_right_cancel₀ hi₀ (hcoord i₀).symm
  have hv_zero : ∀ j : Fin n, j ≠ i₀ → v j = 0 := fun j hne ↦ by
    have hj := hcoord j; rw [hμ] at hj
    have hdiff : ((lam j : ℂ) - (lam i₀ : ℂ)) * v j = 0 := by linear_combination hj
    have hlam_ne : (lam j : ℂ) - (lam i₀ : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast fun h ↦ hne (hinj h))
    exact (mul_eq_zero.mp hdiff).resolve_left hlam_ne
  obtain ⟨r₀, hr₀⟩ := hrow i₀
  have hBr := congrFun hBv r₀
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply,
    Pi.zero_apply] at hBr
  rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [hv_zero j hj])
    (fun h ↦ absurd (Finset.mem_univ i₀) h)] at hBr
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr₀) hi₀ (by simpa using hBr)

/-- Diagonal polynomial realization on prescribed disjoint open intervals in `(0, 1)`: given any
nonzero row polynomial `p : Fin m → Polynomial ℝ` of degree
at most `n`, there exists a controllable diagonal pair `(diag lam, B)` with `lam i ∈ (a i, b i)`
such that every input sequence `U` annihilated by `p` modulo `z^T` satisfies the state-input linear
relation `∑_i x_{i,t} + ∑_r p_r(0) u_{r,t} = 0` for all `t < T`. -/
theorem exists_diagonal_realization_of_poly {n m : ℕ} [NeZero n]
    (a b : Fin n → ℝ) (hab : ∀ i, 0 < a i ∧ a i < b i ∧ b i < 1)
    (hdisj : Pairwise (fun i j ↦ Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j))))
    (p : Fin m → Polynomial ℝ) (hp_ne : ∃ r, p r ≠ 0) (hp_deg : ∀ r, (p r).natDegree ≤ n) :
    ∃ (lam : Fin n → ℝ) (B : Matrix (Fin n) (Fin m) ℝ),
      (∀ i, lam i ∈ Set.Ioo (a i) (b i)) ∧
      (Matrix.diagonal lam).IsControllable B ∧
      ∀ (T : ℕ) (U : Matrix (Fin m) (Fin T) ℝ),
        (∀ t : Fin T,
          ∑ r : Fin m, ∑ k ∈ Finset.range (min (t.1 + 1) (n + 1)),
            (p r).coeff k * U r ⟨t.1 - k, by omega⟩ = 0) →
        ∀ t : Fin T,
          ∑ i : Fin n, stateTrajMat (Matrix.diagonal lam) B U 0 i t.castSucc +
            ∑ r : Fin m, (p r).coeff 0 * U r t = 0 := by
  classical
  obtain ⟨r₀, hr₀⟩ := hp_ne
  let bad : Finset ℝ := (p r₀).roots.toFinset.image Inv.inv
  have hchoose : ∀ i : Fin n, ∃ x ∈ Set.Ioo (a i) (b i), x ∉ bad := fun i ↦
    ((Set.Ioo_infinite (hab i).2.1).sdiff bad.finite_toSet).nonempty
  choose lam hlam_mem hlam_not_bad using hchoose
  have hlam_ne : ∀ i : Fin n, lam i ≠ 0 := fun i ↦ (lt_trans (hab i).1 (hlam_mem i).1).ne'
  have hlam_inj : Function.Injective lam := fun i j hij ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (hlam_mem i) (hij ▸ hlam_mem j)
  have hp_eval_ne : ∀ i : Fin n, (p r₀).eval (lam i)⁻¹ ≠ 0 := fun i hev ↦
    hlam_not_bad i (Finset.mem_image.mpr ⟨(lam i)⁻¹,
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hr₀).mpr hev), inv_inv (lam i)⟩)
  let denom : Fin n → ℝ := fun i ↦ ∏ j ∈ Finset.univ.erase i, (1 - lam j / lam i)
  have hdenom_ne : ∀ i : Fin n, denom i ≠ 0 := fun i ↦
    Finset.prod_ne_zero_iff.mpr fun j hj h0 ↦ Finset.ne_of_mem_erase hj
      (hlam_inj ((div_eq_one_iff_eq (hlam_ne i)).mp (by linarith)))
  let B : Matrix (Fin n) (Fin m) ℝ :=
    Matrix.of fun i r ↦ lam i * (p r).eval (lam i)⁻¹ / denom i
  have hctrl : (Matrix.diagonal lam).IsControllable B :=
    diagonal_isControllable_of_injective_row_ne_zero hlam_inj fun i ↦
      ⟨r₀, div_ne_zero (mul_ne_zero (hlam_ne i) (hp_eval_ne i)) (hdenom_ne i)⟩
  let fac : Fin n → Polynomial ℝ := fun i ↦ 1 - Polynomial.C (lam i) * Polynomial.X
  let qA : Polynomial ℝ := ∏ i : Fin n, fac i
  let qA_erase : Fin n → Polynomial ℝ := fun i ↦ ∏ j ∈ Finset.univ.erase i, fac j
  have hqA_mul : ∀ i : Fin n, fac i * qA_erase i = qA := fun i ↦
    Finset.mul_prod_erase Finset.univ fac (Finset.mem_univ i)
  have hqA_eval_zero : qA.eval 0 = 1 := by simp [qA, fac, Polynomial.eval_prod]
  have hqA_coeff_zero : qA.coeff 0 = 1 := by
    rwa [← Polynomial.coeff_zero_eq_eval_zero] at hqA_eval_zero
  have hqA_eval_inv : ∀ k : Fin n, qA.eval (lam k)⁻¹ = 0 := fun k ↦ by
    rw [← hqA_mul k, Polynomial.eval_mul]; simp [fac, mul_inv_cancel₀ (hlam_ne k)]
  have hqA_erase_eval_self : ∀ k : Fin n, (qA_erase k).eval (lam k)⁻¹ = denom k := fun k ↦ by
    simp only [qA_erase, denom, fac, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, div_eq_mul_inv]
  have hqA_erase_eval_ne : ∀ {i k : Fin n}, i ≠ k → (qA_erase i).eval (lam k)⁻¹ = 0 := by
    intro i k hne
    have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k⟩
    rw [show qA_erase i = fac k * ∏ j ∈ (Finset.univ.erase i).erase k, fac j from
      (Finset.mul_prod_erase _ fac hk_mem).symm, Polynomial.eval_mul]
    simp [fac, mul_inv_cancel₀ (hlam_ne k)]
  have hfac_deg : ∀ i : Fin n, (fac i).natDegree ≤ 1 := fun i ↦
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have hqA_deg : qA.natDegree ≤ n := (Polynomial.natDegree_prod_le _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ hfac_deg i).trans_eq (by simp))
  have hqA_erase_deg : ∀ i : Fin n, (qA_erase i).natDegree ≤ n - 1 := fun i ↦
    (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hfac_deg j).trans_eq
      (by simp [Finset.card_erase_of_mem]))
  have hpoly_id : ∀ r : Fin m,
      p r = Polynomial.C ((p r).coeff 0) * qA +
        Polynomial.X * ∑ i : Fin n, Polynomial.C (B i r) * qA_erase i := by
    intro r
    let rhs : Polynomial ℝ := Polynomial.C ((p r).coeff 0) * qA +
      Polynomial.X * ∑ i : Fin n, Polynomial.C (B i r) * qA_erase i
    let D : Polynomial ℝ := p r - rhs
    have hrhs_deg : rhs.natDegree ≤ n := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_C_mul_le _ _).trans hqA_deg) ?_)
      have hsum_deg : (∑ i : Fin n, Polynomial.C (B i r) * qA_erase i).natDegree ≤ n - 1 := by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        exact ⟨Nat.zero_le _, fun i _ ↦ (Polynomial.natDegree_C_mul_le _ _).trans (hqA_erase_deg i)⟩
      have hmul_deg : (Polynomial.X * ∑ i : Fin n, Polynomial.C (B i r) * qA_erase i).natDegree ≤
          Polynomial.X.natDegree + (∑ i : Fin n, Polynomial.C (B i r) * qA_erase i).natDegree :=
        Polynomial.natDegree_mul_le
      rw [Polynomial.natDegree_X] at hmul_deg
      have hn := Nat.pos_of_ne_zero (NeZero.ne n); omega
    have hD_deg : D.natDegree ≤ n :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (hp_deg r) hrhs_deg)
    have hD_zero : D.eval 0 = 0 := by
      simp [D, rhs, hqA_eval_zero, Polynomial.coeff_zero_eq_eval_zero]
    have hD_inv : ∀ k : Fin n, D.eval (lam k)⁻¹ = 0 := fun k ↦ by
      have hrhs_k : rhs.eval (lam k)⁻¹ = (p r).eval (lam k)⁻¹ := by
        simp only [rhs, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, hqA_eval_inv k, mul_zero, zero_add]
        rw [eval_finset_sum, Finset.sum_eq_single k]
        · rw [Polynomial.eval_mul, Polynomial.eval_C, hqA_erase_eval_self k]
          simp only [B, Matrix.of_apply]; field_simp [hlam_ne k, hdenom_ne k]
        · intro i _ hne
          rw [Polynomial.eval_mul, Polynomial.eval_C, hqA_erase_eval_ne hne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ k) h
      simp [D, hrhs_k]
    have hD_eq0 : D = 0 := by
      by_contra hD_ne
      let S_pts : Finset ℝ := insert 0 (Finset.univ.image fun k : Fin n ↦ (lam k)⁻¹)
      have h0_not : (0 : ℝ) ∉ Finset.univ.image (fun k : Fin n ↦ (lam k)⁻¹) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        exact fun k ↦ inv_ne_zero (hlam_ne k)
      have hcard : S_pts.card = n + 1 := by
        rw [Finset.card_insert_of_notMem h0_not,
          Finset.card_image_of_injective _ (fun x y h ↦ hlam_inj (inv_injective h)),
          Finset.card_fin]
      have hsub : S_pts ⊆ D.roots.toFinset := fun x hx ↦
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hD_ne).mpr (by
          rcases Finset.mem_insert.mp hx with rfl | hx_im
          · exact hD_zero
          · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx_im; exact hD_inv k))
      have hle1 := (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)
      have hle2 := Polynomial.card_roots' D
      omega
    exact sub_eq_zero.mp hD_eq0
  refine ⟨lam, B, hlam_mem, hctrl, fun T U hrel ↦ ?_⟩
  let x0 := stateTrajMat (Matrix.diagonal lam) B U 0
  let uPoly : Fin m → Polynomial ℝ := fun r ↦
    ∑ t : Fin T, Polynomial.C (U r t) * Polynomial.X ^ t.1
  let xPoly : Fin n → Polynomial ℝ := fun i ↦
    ∑ t : Fin T, Polynomial.C (x0 i t.castSucc) * Polynomial.X ^ t.1
  let sVec : Fin T → ℝ := fun t ↦
    ∑ i : Fin n, x0 i t.castSucc + ∑ r : Fin m, (p r).coeff 0 * U r t
  let sPoly : Polynomial ℝ := ∑ t : Fin T, Polynomial.C (sVec t) * Polynomial.X ^ t.1
  have hsPoly_eq : sPoly =
      ∑ i : Fin n, xPoly i + ∑ r : Fin m, Polynomial.C ((p r).coeff 0) * uPoly r := by
    simp only [sPoly, sVec, xPoly, uPoly, map_add, map_sum, map_mul, add_mul, Finset.sum_mul,
      Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
    congr 1 <;> rw [Finset.sum_comm]
  have hstep_poly : ∀ (i : Fin n) (k : ℕ), k < T →
      (fac i * xPoly i).coeff k =
        (Polynomial.X * ∑ r : Fin m, Polynomial.C (B i r) * uPoly r).coeff k := by
    intro i k hk
    rw [show fac i = 1 - Polynomial.C (lam i) * Polynomial.X from rfl,
      coeff_one_sub_C_mul_X_mul]
    cases k with
    | zero =>
      simp only [↓reduceIte, sub_zero, Polynomial.coeff_X_mul_zero]
      rw [coeff_sum_fin]; simp only [hk, ↓reduceDIte]
      exact stateTrajMat_zero _ _ _ _ i
    | succ k =>
      have hkT : k < T := Nat.lt_of_succ_lt hk
      let tk : Fin T := ⟨k, hkT⟩
      have hsucc := congrFun (stateTrajMat_col_succ (Matrix.diagonal lam) B U 0 tk) i
      rw [colVec_apply, Pi.add_apply, Pi.add_apply, Matrix.mulVec_diagonal] at hsucc
      simp only [colVec_apply, Matrix.mulVec, dotProduct, Matrix.zero_apply, add_zero] at hsucc
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Polynomial.coeff_X_mul]
      rw [coeff_sum_fin, coeff_sum_fin, finset_sum_coeff]
      simp only [hk, hkT, ↓reduceDIte]
      have hsum_u : ∑ r : Fin m, (Polynomial.C (B i r) * uPoly r).coeff k =
          ∑ r : Fin m, B i r * U r tk := Finset.sum_congr rfl fun r _ ↦ by
        rw [Polynomial.coeff_C_mul, coeff_sum_fin]; simp only [hkT, ↓reduceDIte]; rfl
      rw [hsum_u]
      change x0 i tk.succ - lam i * x0 i tk.castSucc = ∑ r : Fin m, B i r * U r tk
      change x0 i tk.succ = lam i * x0 i tk.castSucc + ∑ r : Fin m, B i r * U r tk at hsucc
      linarith
  have hqAs_zero : ∀ k < T, (qA * sPoly).coeff k = 0 := by
    intro k hk
    rw [hsPoly_eq, mul_add, Polynomial.coeff_add, Finset.mul_sum, finset_sum_coeff]
    have hfirst :
        ∑ i : Fin n, (qA * xPoly i).coeff k =
          ∑ i : Fin n, (qA_erase i * (Polynomial.X * ∑ r : Fin m, Polynomial.C (B i r) *
            uPoly r)).coeff k := Finset.sum_congr rfl fun i _ ↦ by
      rw [← hqA_mul i, mul_comm (fac i) (qA_erase i), mul_assoc]
      exact coeff_mul_congr_of_lt (qA_erase i) (hstep_poly i) k hk
    rw [hfirst, ← finset_sum_coeff, ← Polynomial.coeff_add]
    have hrearr :
        (∑ i : Fin n, qA_erase i * (Polynomial.X * ∑ r : Fin m, Polynomial.C (B i r) * uPoly r)) +
          qA * ∑ r : Fin m, Polynomial.C ((p r).coeff 0) * uPoly r =
        ∑ r : Fin m, p r * uPoly r := by
      have h1 :
          ∑ i : Fin n, qA_erase i * (Polynomial.X * ∑ r : Fin m, Polynomial.C (B i r) * uPoly r) =
            ∑ r : Fin m,
              (Polynomial.X * ∑ i : Fin n, Polynomial.C (B i r) * qA_erase i) * uPoly r := by
        calc ∑ i : Fin n, qA_erase i *
                (Polynomial.X * ∑ r : Fin m, Polynomial.C (B i r) * uPoly r)
            = ∑ i : Fin n, ∑ r : Fin m,
                Polynomial.X * (Polynomial.C (B i r) * qA_erase i) * uPoly r :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
          _ = ∑ r : Fin m, ∑ i : Fin n,
                Polynomial.X * (Polynomial.C (B i r) * qA_erase i) * uPoly r := Finset.sum_comm
          _ = ∑ r : Fin m,
                (Polynomial.X * ∑ i : Fin n, Polynomial.C (B i r) * qA_erase i) * uPoly r :=
              Finset.sum_congr rfl fun r _ ↦ by
                rw [← Finset.sum_mul, ← Finset.mul_sum]
      have h2 : qA * ∑ r : Fin m, Polynomial.C ((p r).coeff 0) * uPoly r =
          ∑ r : Fin m, (Polynomial.C ((p r).coeff 0) * qA) * uPoly r := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      conv_rhs => rw [hpoly_id r]
      rw [add_mul, add_comm]
    rw [hrearr, finset_sum_coeff, ← hrel ⟨k, hk⟩]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j l ↦ (p r).coeff j * (uPoly r).coeff l)]
    have hsplit :
        ∑ j ∈ Finset.range (k + 1), (p r).coeff j * (uPoly r).coeff (k - j) =
          ∑ j ∈ Finset.range (min (k + 1) (n + 1)), (p r).coeff j * (uPoly r).coeff (k - j) :=
      (Finset.sum_subset (Finset.range_mono (min_le_left _ _)) fun j hj hnot ↦ by
        simp only [Finset.mem_range, lt_min_iff] at hj hnot
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hp_deg r) (by omega)),
          zero_mul]).symm
    rw [hsplit]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_sum_fin]; simp only [show k - j < T by omega, ↓reduceDIte]
  have hs_zero : ∀ k < T, sPoly.coeff k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have h0 := hqAs_zero k hk
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun j l ↦ qA.coeff j * sPoly.coeff l), Finset.sum_eq_single 0] at h0
      · simpa only [Nat.sub_zero, hqA_coeff_zero, one_mul] using h0
      · intro j hj hne
        have hlt : k - j < k := by
          have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hne
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          omega
        rw [ih (k - j) hlt (lt_trans hlt hk), mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h
  intro t
  have hst := hs_zero t.1 t.isLt
  rw [coeff_sum_fin] at hst
  simpa only [t.isLt, ↓reduceDIte, Fin.eta] using hst

end DiagonalRealization

/-! ### 4. Predetermined and Causal Duration Lower Bounds -/

section LowerBounds

private lemma fromRows_rank_ne_of_left_null {n m T : ℕ}
    {X0 : Matrix (Fin n) (Fin T) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    {a : Fin n → ℝ} {c : Fin m → ℝ} (ha : a ≠ 0) (hnull : a ᵥ* X0 + c ᵥ* U = 0) :
    (Matrix.fromRows X0 U).rank ≠ n + U.rank := by
  intro heq
  let φ : (Fin n → ℝ) × LinearMap.range (Matrix.mulVecLin Uᵀ) →ₗ[ℝ]
      LinearMap.range (Matrix.mulVecLin (Matrix.fromRows X0 U)ᵀ) :=
    { toFun := fun p ↦ ⟨p.1 ᵥ* X0 + p.2.1, by
        obtain ⟨c', hc'⟩ := p.2.2
        refine ⟨Sum.elim p.1 c', ?_⟩
        ext t
        have hc'' := congrFun hc' t
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Matrix.vecMul, dotProduct]
          at hc''
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Matrix.vecMul, dotProduct,
          Fintype.sum_sum_type, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
          Pi.add_apply, Sum.elim_inl, Sum.elim_inr, hc'']⟩
      map_add' := fun p q ↦ by ext t; simp [Matrix.add_vecMul]; ring
      map_smul' := fun s p ↦ by ext t; simp [Matrix.smul_vecMul] }
  have hsurj : Function.Surjective φ := by
    rintro ⟨y, ⟨v, rfl⟩⟩
    refine ⟨⟨fun i ↦ v (Sum.inl i), ⟨(fun r ↦ v (Sum.inr r)) ᵥ* U,
      ⟨fun r ↦ v (Sum.inr r), by simp⟩⟩⟩, ?_⟩
    ext t; simp [φ, Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
  have hfin_dom : Module.finrank ℝ ((Fin n → ℝ) × LinearMap.range (Matrix.mulVecLin Uᵀ)) =
      n + U.rank := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      ← Matrix.rank_transpose U]; rfl
  have hfin_cod : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (Matrix.fromRows X0 U)ᵀ)) =
      n + U.rank := by
    change (Matrix.fromRows X0 U)ᵀ.rank = n + U.rank
    rw [Matrix.rank_transpose, heq]
  have hinj : Function.Injective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hfin_dom.trans hfin_cod.symm)).mpr hsurj
  have h0 : φ ⟨a, ⟨c ᵥ* U, ⟨c, by simp⟩⟩⟩ = φ 0 := by
    ext t; simpa [φ] using congrFun hnull t
  exact ha (congrArg Prod.fst (hinj h0))

private lemma rank_lt_of_left_null {n T : ℕ} {X0 : Matrix (Fin n) (Fin T) ℝ}
    {a : Fin n → ℝ} (ha : a ≠ 0) (hnull : a ᵥ* X0 = 0) :
    X0.rank < n := by
  have hle : X0.rank ≤ n := by simpa only [Fintype.card_fin] using X0.rank_le_card_height
  refine lt_of_le_of_ne hle fun heq ↦ ha ?_
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin X0ᵀ)
  have hrg : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin X0ᵀ)) = n := by
    change X0ᵀ.rank = n; rw [Matrix.rank_transpose, heq]
  rw [hrg, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  have hbot : LinearMap.ker (Matrix.mulVecLin X0ᵀ) = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  have ha_mem : a ∈ LinearMap.ker (Matrix.mulVecLin X0ᵀ) := by
    rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
  rwa [hbot, Submodule.mem_bot] at ha_mem

private lemma isPhysicalRun_predetermined_zero {n m T : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) :
    IsPhysicalRun (predeterminedPolicy U) A B 0 0
      (stateTrajMat A B U 0) (stateTrajMat A B U 0) U := by
  rw [isPhysicalRun_iff]
  exact ⟨stateTrajMat_zero A B U 0, (add_zero _).symm, (predeterminedPolicy_apply U _).symm,
    nextBlock_stateTrajMat A B U 0⟩

private lemma exists_nonzero_poly_annihilating {m T d : ℕ} (hT : T < m * d)
    (U : Matrix (Fin m) (Fin T) ℝ) :
    ∃ p : Fin m → Polynomial ℝ,
      (∃ r, p r ≠ 0) ∧
      (∀ r, (p r).natDegree ≤ d - 1) ∧
      ∀ t : Fin T,
        ∑ r : Fin m, ∑ k ∈ Finset.range (min (t.1 + 1) d),
          (p r).coeff k * U r ⟨t.1 - k, by omega⟩ = 0 := by
  let Φ : (Fin m × Fin d → ℝ) →ₗ[ℝ] (Fin T → ℝ) :=
    { toFun := fun c t ↦
        ∑ r : Fin m, ∑ k : Fin d, if h : k.1 ≤ t.1 then c (r, k) * U r ⟨t.1 - k.1, by omega⟩ else 0
      map_add' := fun c₁ c₂ ↦ by
        ext t; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs <;> ring
      map_smul' := fun s c ↦ by
        ext t; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs <;> ring }
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := fun hbot ↦ by
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    rw [hbot, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin] at hrn
    have hle : Module.finrank ℝ (LinearMap.range Φ) ≤ T := by
      have h1 := Submodule.finrank_le (LinearMap.range Φ)
      rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
    omega
  obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let p : Fin m → Polynomial ℝ := fun r ↦ ∑ k : Fin d, Polynomial.C (c (r, k)) * Polynomial.X ^ k.1
  have hp_coeff : ∀ (r : Fin m) (k : ℕ),
      (p r).coeff k = if hk : k < d then c (r, ⟨k, hk⟩) else 0 :=
    fun r k ↦ coeff_sum_fin (fun k : Fin d ↦ c (r, k)) k
  refine ⟨p, ?_, ?_, fun t ↦ ?_⟩
  · obtain ⟨⟨r, k⟩, hrk⟩ : ∃ x : Fin m × Fin d, c x ≠ 0 := Function.ne_iff.mp hc_ne
    refine ⟨r, fun h0 ↦ hrk ?_⟩
    have hc0 := congrArg (fun q : Polynomial ℝ ↦ q.coeff k.1) h0
    simpa only [hp_coeff r k.1, k.isLt, ↓reduceDIte, Fin.eta, Polynomial.coeff_zero] using hc0
  · intro r
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le _, fun k _ ↦
      (Polynomial.natDegree_C_mul_X_pow_le (c (r, k)) k.1).trans (Nat.le_sub_one_of_lt k.isLt)⟩
  · have h0 : Φ c t = 0 := congrFun (LinearMap.mem_ker.mp hc_ker) t
    rw [← h0]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h1 :
        (∑ k : Fin d, if h : k.1 ≤ t.1 then c (r, k) * U r ⟨t.1 - k.1, by omega⟩ else 0) =
          ∑ k ∈ Finset.range d,
            if h : k < d ∧ k ≤ t.1 then c (r, ⟨k, h.1⟩) * U r ⟨t.1 - k, by omega⟩ else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hkt : k.1 ≤ t.1 <;> simp [k.isLt, hkt]
    rw [h1]
    have h2 :
        ∑ k ∈ Finset.range (min (t.1 + 1) d), (p r).coeff k * U r ⟨t.1 - k, by omega⟩ =
          ∑ k ∈ Finset.range (min (t.1 + 1) d),
            if h : k < d ∧ k ≤ t.1 then c (r, ⟨k, h.1⟩) * U r ⟨t.1 - k, by omega⟩ else 0 :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hk' := Finset.mem_range.mp hk
        have hkd : k < d := lt_of_lt_of_le hk' (min_le_right _ _)
        have hkt : k ≤ t.1 := by omega
        simp [hp_coeff, hkd, hkt]
    rw [h2]
    refine Finset.sum_subset (Finset.range_mono (min_le_right _ _)) fun k hk hnot ↦ ?_
    simp only [Finset.mem_range, lt_min_iff] at hk hnot
    have hgt : ¬ (k < d ∧ k ≤ t.1) := by omega
    simp [hgt]

/-- Measured-state duration lower bound: for any
`T < m * (n + 1)`, any predetermined input `U`, any `κ > 0`, and any `n` prescribed disjoint
nonempty open intervals in `(0, 1)`, there is a controllable diagonal plant `(diag lam, B)` with
`lam i ∈ (a i, b i)` whose tolerance under `U` vanishes. -/
theorem exists_diagonal_zero_tolerance_measured_of_lt {n m T : ℕ} [NeZero n]
    (hT : T < m * (n + 1)) (U : Matrix (Fin m) (Fin T) ℝ) {κ : ℝ} (hκ : 0 < κ)
    (a b : Fin n → ℝ) (hab : ∀ i, 0 < a i ∧ a i < b i ∧ b i < 1)
    (hdisj : Pairwise (fun i j ↦ Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j)))) :
    ∃ (lam : Fin n → ℝ) (B : Matrix (Fin n) (Fin m) ℝ),
      (∀ i, lam i ∈ Set.Ioo (a i) (b i)) ∧
      (Matrix.diagonal lam).IsControllable B ∧
      tolerance κ T (predeterminedPolicy U) (Matrix.diagonal lam) B = 0 := by
  obtain ⟨p, hp_ne, hp_deg, hrel⟩ := exists_nonzero_poly_annihilating hT U
  obtain ⟨lam, B, hlam_mem, hctrl, hreal⟩ :=
    exists_diagonal_realization_of_poly a b hab hdisj p hp_ne (by simpa using hp_deg)
  have hlin := hreal T U hrel
  refine ⟨lam, B, hlam_mem, hctrl, le_antisymm ?_ (tolerance_nonneg _ _ _ _)⟩
  have hnot_cert : ∀ eps : ℝ, 0 < eps →
      ¬ IsCertifiedLevel κ T (predeterminedPolicy U) (Matrix.diagonal lam) B eps := by
    intro eps heps hcert
    rw [isCertifiedLevel_iff] at hcert
    have hcomp := hcert.2 0 0 (stateTrajMat (Matrix.diagonal lam) B U 0)
      (stateTrajMat (Matrix.diagonal lam) B U 0) U (isPhysicalRun_predetermined_zero _ _ _)
      (by rw [norm_zero]; positivity) (by rw [norm_zero]; positivity)
    cases T with
    | zero =>
      have hrank : (prevBlock (stateTrajMat (Matrix.diagonal lam) B U 0)).rank < n := by
        have h1 : (prevBlock (stateTrajMat (Matrix.diagonal lam) B U 0)).rank ≤ 0 := by
          simpa only [Fintype.card_fin] using
            (prevBlock (stateTrajMat (Matrix.diagonal lam) B U 0)).rank_le_card_width
        have hn := Nat.pos_of_ne_zero (NeZero.ne n); omega
      simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero] at hcomp
      exact exact_not_certifiable_of_rank_lt (Matrix.diagonal lam) B U hrank le_rfl hcomp
    | succ T' =>
      have hnull : (fun _ : Fin n ↦ (1 : ℝ)) ᵥ*
          prevBlock (stateTrajMat (Matrix.diagonal lam) B U 0) +
          (fun r : Fin m ↦ (p r).coeff 0) ᵥ* U = 0 := by
        ext t
        simpa only [Pi.add_apply, Pi.zero_apply, Matrix.vecMul, dotProduct, one_mul,
          prevBlock_apply] using hlin t
      have ha_ne : (fun _ : Fin n ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ by
        have := congrFun h0 ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩; norm_num at this
      exact measured_not_certifiable_of_rank_lt (Matrix.diagonal lam) B U
        (fromRows_rank_ne_of_left_null ha_ne hnull) (by positivity) (by positivity) hcomp
  by_contra hpos
  push Not at hpos
  have hhalf := tolerance_le_of_not_isCertifiedLevel
    (by linarith : 0 ≤ tolerance κ T (predeterminedPolicy U) (Matrix.diagonal lam) B / 2)
    (hnot_cert _ (by linarith))
  linarith

/-- Exact-state duration lower bound: for any
`T < m * n + 1`, any predetermined input `U`, and any `n` prescribed disjoint nonempty open
intervals in `(0, 1)`, there is a controllable diagonal plant `(diag lam, B)` with
`lam i ∈ (a i, b i)` whose exact-state tolerance under `U` vanishes. -/
theorem exists_diagonal_zero_tolerance_exact_of_lt {n m T : ℕ} [NeZero n] [NeZero m]
    (hT : T < m * n + 1) (U : Matrix (Fin m) (Fin T) ℝ)
    (a b : Fin n → ℝ) (hab : ∀ i, 0 < a i ∧ a i < b i ∧ b i < 1)
    (hdisj : Pairwise (fun i j ↦ Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j)))) :
    ∃ (lam : Fin n → ℝ) (B : Matrix (Fin n) (Fin m) ℝ),
      (∀ i, lam i ∈ Set.Ioo (a i) (b i)) ∧
      (Matrix.diagonal lam).IsControllable B ∧
      tolerance 0 T (predeterminedPolicy U) (Matrix.diagonal lam) B = 0 := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  cases T with
  | zero =>
    let lam : Fin n → ℝ := fun i ↦ (a i + b i) / 2
    have hlam_mem : ∀ i, lam i ∈ Set.Ioo (a i) (b i) := fun i ↦
      ⟨by dsimp only [lam]; linarith [(hab i).2.1], by dsimp only [lam]; linarith [(hab i).2.1]⟩
    have hlam_inj : Function.Injective lam := fun i j hij ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) (hlam_mem i) (hij ▸ hlam_mem j)
    let B : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun _ _ ↦ 1
    have hctrl : (Matrix.diagonal lam).IsControllable B :=
      diagonal_isControllable_of_injective_row_ne_zero hlam_inj fun _ ↦
        ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩, by simp [B]⟩
    refine ⟨lam, B, hlam_mem, hctrl, le_antisymm ?_ (tolerance_nonneg _ _ _ _)⟩
    refine tolerance_le_of_not_isCertifiedLevel le_rfl fun hcert ↦ ?_
    rw [isCertifiedLevel_iff] at hcert
    have hcomp := hcert.2 0 0 (stateTrajMat (Matrix.diagonal lam) B U 0)
      (stateTrajMat (Matrix.diagonal lam) B U 0) U
      (isPhysicalRun_predetermined_zero _ _ _) (by simp) (by simp)
    have hrank : (prevBlock (stateTrajMat (Matrix.diagonal lam) B U 0)).rank < n := by
      have h1 : (prevBlock (stateTrajMat (Matrix.diagonal lam) B U 0)).rank ≤ 0 := by
        simpa only [Fintype.card_fin] using
          (prevBlock (stateTrajMat (Matrix.diagonal lam) B U 0)).rank_le_card_width
      omega
    simp only [zero_mul] at hcomp
    exact exact_not_certifiable_of_rank_lt (Matrix.diagonal lam) B U hrank le_rfl hcomp
  | succ T' =>
    let U' : Matrix (Fin m) (Fin T') ℝ := Matrix.of fun r s ↦ U r s.castSucc
    obtain ⟨q, hq_ne, hq_deg, hq_rel⟩ :=
      exists_nonzero_poly_annihilating (by omega : T' < m * n) U'
    let p : Fin m → Polynomial ℝ := fun r ↦ Polynomial.X * q r
    have hp_coeff_zero : ∀ r : Fin m, (p r).coeff 0 = 0 := fun r ↦ Polynomial.coeff_X_mul_zero (q r)
    have hp_ne : ∃ r, p r ≠ 0 := by
      obtain ⟨r, hr⟩ := hq_ne
      exact ⟨r, mul_ne_zero Polynomial.X_ne_zero hr⟩
    have hp_deg : ∀ r, (p r).natDegree ≤ n := fun r ↦ by
      dsimp only [p]
      have hmul : (Polynomial.X * q r).natDegree ≤ Polynomial.X.natDegree + (q r).natDegree :=
        Polynomial.natDegree_mul_le
      rw [Polynomial.natDegree_X] at hmul; have := hq_deg r; omega
    obtain ⟨lam, B, hlam_mem, hctrl, hreal⟩ :=
      exists_diagonal_realization_of_poly a b hab hdisj p hp_ne hp_deg
    have hrel : ∀ t : Fin (T' + 1),
        ∑ r : Fin m, ∑ k ∈ Finset.range (min (t.1 + 1) (n + 1)),
          (p r).coeff k * U r ⟨t.1 - k, by omega⟩ = 0 := by
      rintro ⟨tv, htv⟩
      cases tv with
      | zero => simp [hp_coeff_zero]
      | succ s =>
        have hs : s < T' := by omega
        rw [← hq_rel ⟨s, hs⟩]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [show min (s + 1 + 1) (n + 1) = min (s + 1) n + 1 by omega,
          Finset.sum_range_succ', hp_coeff_zero r, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Polynomial.coeff_X_mul]
        have hsub : (⟨s + 1 - (j + 1), by omega⟩ : Fin (T' + 1)) =
            (⟨s - j, by omega⟩ : Fin T').castSucc := Fin.ext (by simp)
        rw [hsub]
        rfl
    have hlin := hreal (T' + 1) U hrel
    have hnull : (fun _ : Fin n ↦ (1 : ℝ)) ᵥ*
        prevBlock (stateTrajMat (Matrix.diagonal lam) B U 0) = 0 := by
      ext t
      have ht := hlin t
      simp only [hp_coeff_zero, zero_mul, Finset.sum_const_zero, add_zero] at ht
      simpa only [Pi.zero_apply, Matrix.vecMul, dotProduct, one_mul, prevBlock_apply] using ht
    have ha_ne : (fun _ : Fin n ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ by
      have := congrFun h0 ⟨0, hn_pos⟩; norm_num at this
    refine ⟨lam, B, hlam_mem, hctrl, le_antisymm ?_ (tolerance_nonneg _ _ _ _)⟩
    refine tolerance_le_of_not_isCertifiedLevel le_rfl fun hcert ↦ ?_
    rw [isCertifiedLevel_iff] at hcert
    have hcomp := hcert.2 0 0 (stateTrajMat (Matrix.diagonal lam) B U 0)
      (stateTrajMat (Matrix.diagonal lam) B U 0) U
      (isPhysicalRun_predetermined_zero _ _ _) (by simp) (by simp)
    simp only [zero_mul] at hcomp
    exact exact_not_certifiable_of_rank_lt (Matrix.diagonal lam) B U
      (rank_lt_of_left_null ha_ne hnull) le_rfl hcomp

private lemma eq_stateTrajMat_of_zero_dyn {n m T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    {x : Matrix (Fin n) (Fin (T + 1)) ℝ}
    (hx0 : ∀ i : Fin n, x i 0 = 0) (hdyn : nextBlock x = A * prevBlock x + B * U) :
    x = stateTrajMat A B U 0 := by
  have hcol : ∀ k : ℕ, ∀ hk : k < T + 1,
      colVec x ⟨k, hk⟩ = colVec (stateTrajMat A B U 0) ⟨k, hk⟩ := by
    intro k; induction k with
    | zero =>
      intro hk; ext i; rw [colVec_apply, colVec_apply]
      exact (hx0 i).trans (stateTrajMat_zero A B U 0 i).symm
    | succ k ih =>
      intro hk
      let t : Fin T := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      have h1 : colVec x t.succ = A *ᵥ colVec x t.castSucc + B *ᵥ colVec U t := by
        ext i
        simpa only [colVec_apply, nextBlock_apply, prevBlock_apply, Matrix.add_apply,
          Matrix.mul_apply, Pi.add_apply, mulVec, dotProduct] using congrFun (congrFun hdyn i) t
      have h2 := stateTrajMat_col_succ A B U 0 t
      have hw0 : colVec (0 : Matrix (Fin n) (Fin T) ℝ) t = 0 := by ext i; simp [colVec_apply]
      rw [hw0, add_zero] at h2
      change colVec x t.succ = colVec (stateTrajMat A B U 0) t.succ
      rw [h1, h2]
      exact congrArg (fun v ↦ A *ᵥ v + B *ᵥ colVec U t)
        (ih (Nat.lt_trans t.isLt (Nat.lt_succ_self T)))
  ext i ⟨k, hk⟩; simpa only [colVec_apply] using congrFun (hcol k hk) i

private lemma prevBlock_rank_lt_of_le {n m T : ℕ} [NeZero n] (hT : T ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) :
    (prevBlock (stateTrajMat A B U 0)).rank < n := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  cases T with
  | zero =>
    have h1 : (prevBlock (stateTrajMat A B U 0)).rank ≤ 0 := by
      simpa only [Fintype.card_fin] using
        (prevBlock (stateTrajMat A B U 0)).rank_le_card_width
    omega
  | succ T' =>
    let X0 := prevBlock (stateTrajMat A B U 0)
    let M' : Matrix (Fin n) (Fin T') ℝ := Matrix.of fun i s ↦ X0 i s.succ
    have hle : LinearMap.range X0.mulVecLin ≤ LinearMap.range M'.mulVecLin := by
      rintro y ⟨v, rfl⟩
      refine ⟨fun s ↦ v s.succ, ?_⟩
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, M',
        Matrix.of_apply]
      have h0 : X0 i 0 = 0 := by
        rw [show X0 = prevBlock (stateTrajMat A B U 0) from rfl, prevBlock_apply]
        exact stateTrajMat_zero A B U 0 i
      rw [h0, zero_mul, zero_add]
    have hrank_le : X0.rank ≤ M'.rank := Submodule.finrank_mono hle
    have hM'_le : M'.rank ≤ T' := by
      simpa only [Fintype.card_fin] using M'.rank_le_card_width
    change X0.rank < n; omega

/-- Causal duration lower bound: for `m = 1`,
any horizon `T ≤ n`, any `κ ≥ 0`, any deterministic causal policy `π`, and any plant `(A, B)`,
the tolerance vanishes because the initial column `x_0 = 0` forces `rank X⁰ ≤ T - 1 < n`. -/
theorem causal_zero_tolerance_single_input_of_le {n T : ℕ} [NeZero n] (hT : T ≤ n)
    {κ : ℝ} (hκ : 0 ≤ κ)
    {π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin 1) (Fin T) ℝ}
    (hπ : IsCausalPolicy π) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ) :
    tolerance κ T π A B = 0 := by
  have h0 : tolerance 0 T π A B = 0 := by
    refine le_antisymm ?_ (tolerance_nonneg 0 π A B)
    refine tolerance_le_of_not_isCertifiedLevel le_rfl fun hcert ↦ ?_
    obtain ⟨⟨x, xTilde, U⟩, hrun, _⟩ := existsUnique_physicalRun hπ A B 0 0
    have hrun' := isPhysicalRun_iff.mp hrun
    dsimp only at hrun hrun'
    have hx_eq : x = stateTrajMat A B U 0 :=
      eq_stateTrajMat_of_zero_dyn hrun'.1 (by simpa only [add_zero] using hrun'.2.2.2)
    have hxt_eq : xTilde = stateTrajMat A B U 0 := by rw [hrun'.2.1, add_zero, hx_eq]
    rw [isCertifiedLevel_iff] at hcert
    have hcomp := hcert.2 0 0 x xTilde U hrun (by simp) (by simp)
    simp only [hxt_eq, zero_mul] at hcomp
    exact exact_not_certifiable_of_rank_lt A B U (prevBlock_rank_lt_of_le hT A B U) le_rfl hcomp
  exact le_antisymm ((tolerance_mono_kappa le_rfl hκ hπ A B).trans_eq h0)
    (tolerance_nonneg κ π A B)

end LowerBounds

/-! ### 5. Theorem 2: Exact Universal Minimum Durations -/

section TheoremMinimal

private lemma exists_disjoint_Ioo_unitInterval (n : ℕ) :
    ∃ a b : Fin n → ℝ,
      (∀ i, 0 < a i ∧ a i < b i ∧ b i < 1) ∧
      Pairwise (fun i j ↦ Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j))) := by
  let d : ℝ := 2 * (n : ℝ) + 2
  have hd : 0 < d := by positivity
  refine ⟨fun i ↦ (2 * (i.1 : ℝ) + 1) / d, fun i ↦ (2 * (i.1 : ℝ) + 2) / d, fun i ↦ ?_, ?_⟩
  · have hi : (i.1 : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    refine ⟨div_pos (by positivity) hd, div_lt_div_of_pos_right (by linarith) hd,
      (div_lt_one hd).mpr (by dsimp only [d]; linarith)⟩
  · intro i j hne
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hij : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
      have hbi_le_aj : (2 * (i.1 : ℝ) + 2) / d ≤ (2 * (j.1 : ℝ) + 1) / d :=
        div_le_div_of_nonneg_right (by linarith) hd.le
      linarith [hxi.2, hxj.1]
    · have hji : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hgt
      have hbj_le_ai : (2 * (j.1 : ℝ) + 2) / d ≤ (2 * (i.1 : ℝ) + 1) / d :=
        div_le_div_of_nonneg_right (by linarith) hd.le
      linarith [hxj.2, hxi.1]

/-- **Theorem 2: Exact universal minimum durations.**
For real `n`-state, `m`-input plants (`n, m ≥ 1`):
1. `U_exact` (`T = m * n + 1`) is universal with exact states (`κ = 0`), and `U_meas`
   (`T = m * (n + 1)`) is universal for every fixed `κ ≥ 0`.
2. Every universal predetermined sequence has duration at least `m * n + 1` with exact states and
   at least `m * (n + 1)` for every fixed `κ > 0`.
3. Both lower bounds hold even for controllable diagonal plants with one eigenvalue in each of `n`
   prescribed disjoint nonempty open intervals in `(0, 1)`.
4. For `m = 1`, the common minimum duration `n + 1` is necessary even for deterministic causal
   policies (every causal policy of duration `T ≤ n` has zero tolerance on every plant). -/
theorem theorem_minimal (n m : ℕ) [NeZero n] [NeZero m] :
    IsUniversalPredetermined (n := n) 0 (exactPulseInput n m) ∧
    (∀ κ : ℝ, 0 ≤ κ → IsUniversalPredetermined (n := n) κ (measPulseInput n m)) ∧
    (∀ (T : ℕ) (U : Matrix (Fin m) (Fin T) ℝ),
      IsUniversalPredetermined (n := n) 0 U → m * n + 1 ≤ T) ∧
    (∀ (κ : ℝ), 0 < κ → ∀ (T : ℕ) (U : Matrix (Fin m) (Fin T) ℝ),
      IsUniversalPredetermined (n := n) κ U → m * (n + 1) ≤ T) ∧
    (∀ (a b : Fin n → ℝ),
      (∀ i, 0 < a i ∧ a i < b i ∧ b i < 1) →
      Pairwise (fun i j ↦ Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j))) →
      (∀ (T : ℕ) (_ : T < m * n + 1) (U : Matrix (Fin m) (Fin T) ℝ),
        ∃ (lam : Fin n → ℝ) (B : Matrix (Fin n) (Fin m) ℝ),
          (∀ i, lam i ∈ Set.Ioo (a i) (b i)) ∧
          (Matrix.diagonal lam).IsControllable B ∧
          tolerance 0 T (predeterminedPolicy U) (Matrix.diagonal lam) B = 0) ∧
      (∀ (κ : ℝ), 0 < κ → ∀ (T : ℕ) (_ : T < m * (n + 1)) (U : Matrix (Fin m) (Fin T) ℝ),
        ∃ (lam : Fin n → ℝ) (B : Matrix (Fin n) (Fin m) ℝ),
          (∀ i, lam i ∈ Set.Ioo (a i) (b i)) ∧
          (Matrix.diagonal lam).IsControllable B ∧
          tolerance κ T (predeterminedPolicy U) (Matrix.diagonal lam) B = 0)) ∧
    (∀ (κ : ℝ), 0 ≤ κ → ∀ (T : ℕ) (_ : T ≤ n)
      (π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin 1) (Fin T) ℝ),
      IsCausalPolicy π →
      ∀ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ),
        tolerance κ T π A B = 0) := by
  refine ⟨isUniversalPredetermined_exactPulseInput n m,
    fun κ hκ ↦ isUniversalPredetermined_measPulseInput n m hκ,
    ?_, ?_, ?_,
    fun κ hκ T hT π hπ A B ↦ causal_zero_tolerance_single_input_of_le hT hκ hπ A B⟩
  · intro T U hU
    by_contra hlt; push Not at hlt
    obtain ⟨a, b, hab, hdisj⟩ := exists_disjoint_Ioo_unitInterval n
    obtain ⟨lam, B, _, hctrl, hzero⟩ :=
      exists_diagonal_zero_tolerance_exact_of_lt hlt U a b hab hdisj
    have hpos := (isUniversalPredetermined_iff.mp hU).2 (Matrix.diagonal lam) B hctrl
    linarith
  · intro κ hκ T U hU
    by_contra hlt; push Not at hlt
    obtain ⟨a, b, hab, hdisj⟩ := exists_disjoint_Ioo_unitInterval n
    obtain ⟨lam, B, _, hctrl, hzero⟩ :=
      exists_diagonal_zero_tolerance_measured_of_lt hlt U hκ a b hab hdisj
    have hpos := (isUniversalPredetermined_iff.mp hU).2 (Matrix.diagonal lam) B hctrl
    linarith
  · intro a b hab hdisj
    exact ⟨fun T hT U ↦ exists_diagonal_zero_tolerance_exact_of_lt hT U a b hab hdisj,
      fun κ hκ T hT U ↦ exists_diagonal_zero_tolerance_measured_of_lt hT U hκ a b hab hdisj⟩

end TheoremMinimal

end Papers.arxiv_2610_02187
