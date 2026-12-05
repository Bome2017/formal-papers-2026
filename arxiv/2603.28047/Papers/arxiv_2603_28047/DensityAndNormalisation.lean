module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Peralta, "Rational arrival processes
   with strictly positive densities need not be Markovian", arXiv:2603.28047 (v1),
   https://arxiv.org/abs/2603.28047. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28047.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Closed-Form Joint Densities and Normalisation of the Counterexample

Formalizes the algebraic block identities, the closed-form `k`-fold joint density formula, exact
row-sum conservation, single-variable marginalisation, and full `k`-fold normalisation of Oscar
Peralta (`arXiv:2603.28047v1`, Sections 2–3).
-/

namespace Papers.arxiv_2603_28047

open scoped Matrix Topology
open Filter MeasureTheory

public section

/-! ### 1. Algebraic identities for `rotMat`, `couplingVec`, and `counterexampleG0` -/

/-- The rotation matrix at angle `0` is the `2 × 2` identity matrix. -/
@[simp]
theorem rotMat_zero : rotMat 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Rotation matrices compose additively in the angle: `R_{φ + ψ} = R_φ R_ψ`. -/
theorem rotMat_add (φ ψ : ℝ) : rotMat (φ + ψ) = rotMat φ * rotMat ψ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

/-- Powers of `R_φ` satisfy `R_φ^n = R_{n φ}`. -/
theorem rotMat_pow (φ : ℝ) (n : ℕ) : rotMat φ ^ n = rotMat (n * φ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, ← rotMat_add]
    congr 1
    push_cast
    ring

/-- The coupling vector satisfies `u = (2 I₂ - R_φ) 1₂`. -/
theorem couplingVec_eq_sub_mulVec (φ : ℝ) :
    couplingVec φ = ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - rotMat φ) *ᵥ onesVec (Fin 2) := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Entrywise evaluation of the diagonal generator `G₀ = diag(-1, -2, -2)`. -/
@[simp]
theorem counterexampleG0_apply (i j : Fin 3) :
    counterexampleG0 i j = if i = j then (![-1, -2, -2] : Fin 3 → ℝ) i else 0 := by
  rw [counterexampleG0_def, Matrix.diagonal_apply]

/-! ### 2. Partial inter-arrival sums and matrix exponential of `s • G₀` -/

/-- Partial sum `T_j = ∑_{r < j} t_r` of the first `j` inter-arrival times. -/
def prefixTime {k : ℕ} (t : Fin k → ℝ) (j : ℕ) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.1 < j), t r

/-- Definitional expansion of `prefixTime`. -/
theorem prefixTime_def {k : ℕ} (t : Fin k → ℝ) (j : ℕ) :
    prefixTime t j = ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.1 < j), t r := by
  rw [prefixTime]

/-- The empty prefix sum `T_0` vanishes. -/
@[simp]
theorem prefixTime_zero {k : ℕ} (t : Fin k → ℝ) : prefixTime t 0 = 0 := by
  simp [prefixTime_def]

/-- Step recurrence `T_{j + 1} = T_j + t_j` for `j < k`. -/
theorem prefixTime_succ {k : ℕ} (t : Fin k → ℝ) {j : ℕ} (hj : j < k) :
    prefixTime t (j + 1) = prefixTime t j + t ⟨j, hj⟩ := by
  have hfilter :
      Finset.univ.filter (fun r : Fin k ↦ r.1 < j + 1) =
        insert ⟨j, hj⟩ (Finset.univ.filter (fun r : Fin k ↦ r.1 < j)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : ⟨j, hj⟩ ∉ Finset.univ.filter (fun r : Fin k ↦ r.1 < j) := by
    simp
  rw [prefixTime_def, hfilter, Finset.sum_insert hnotmem, prefixTime_def, add_comm]

/-- Monotonicity of `prefixTime` for nonnegative inter-arrival times. -/
theorem prefixTime_monotone {k : ℕ} (t : Fin k → ℝ) (ht : ∀ i, 0 ≤ t i) {i j : ℕ} (hij : i ≤ j) :
    prefixTime t i ≤ prefixTime t j := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ ↦ ht r)
  intro r hr
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  omega

/-- Nonnegativity of `prefixTime` when all inter-arrival times are nonnegative. -/
theorem prefixTime_nonneg {k : ℕ} (t : Fin k → ℝ) (ht : ∀ i, 0 ≤ t i) (j : ℕ) :
    0 ≤ prefixTime t j := by
  simpa using prefixTime_monotone t ht (Nat.zero_le j)

/-- Prefix sums up to `j ≤ k` are unchanged when appending a final coordinate via `Fin.snoc`. -/
theorem prefixTime_snoc_castSucc {k : ℕ} (t : Fin k → ℝ) (s : ℝ) {j : ℕ} (hj : j ≤ k) :
    prefixTime (Fin.snoc t s) j = prefixTime t j := by
  simp only [prefixTime_def]
  refine Finset.sum_bij (fun (r : Fin (k + 1))
      (hr : r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ r.1 < j)) ↦
      (⟨r.1, by simp at hr; omega⟩ : Fin k)) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact hr
  · intro r₁ _ r₂ _ h
    exact Fin.ext (Fin.mk.inj h)
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    refine ⟨r.castSucc, ?_, by ext; rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]
    exact hr
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rcases r with ⟨r, hr_lt⟩
    simp only [Fin.snoc]
    split_ifs with h
    · rfl
    · exfalso; dsimp at hr; omega

/-- Total sum of `Fin.snoc t s` is `prefixTime t k + s`. -/
theorem prefixTime_snoc_last {k : ℕ} (t : Fin k → ℝ) (s : ℝ) :
    prefixTime (Fin.snoc t s) (k + 1) = prefixTime t k + s := by
  rw [prefixTime_succ (Fin.snoc t s) (Nat.lt_succ_self k), prefixTime_snoc_castSucc t s le_rfl]
  simp [Fin.snoc]

/-- Explicit diagonal form of `exp(s • G₀)`. -/
theorem exp_counterexampleG0 (s : ℝ) :
    NormedSpace.exp (s • counterexampleG0) =
      Matrix.diagonal ![Real.exp (-s), Real.exp (-2 * s), Real.exp (-2 * s)] := by
  have hdiag : s • counterexampleG0 = Matrix.diagonal ![-s, -2 * s, -2 * s] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [hdiag, Matrix.exp_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [← Real.exp_eq_exp_ℝ]

/-! ### 3. Closed-form `k`-fold joint density -/

/-- Single step matrix `M(φ, s) = exp(s • G₀) * G₁(φ)`. -/
private noncomputable def stepMat (φ s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  NormedSpace.exp (s • counterexampleG0) * counterexampleG1 φ

private theorem stepMat_mulVec (φ s : ℝ) (x : ℝ) (y : Fin 2 → ℝ) :
    stepMat φ s *ᵥ ![x, y 0, y 1] =
      ![Real.exp (-s) * x,
        (Real.exp (-2 * s) • (x • couplingVec φ + rotMat φ *ᵥ y)) 0,
        (Real.exp (-2 * s) • (x • couplingVec φ + rotMat φ *ᵥ y)) 1] := by
  ext i
  fin_cases i
  · simp [stepMat, exp_counterexampleG0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [stepMat, exp_counterexampleG0, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_two]
    ring
  · simp [stepMat, exp_counterexampleG0, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_two]
    ring

private theorem stepMat_mul_onesVec (φ s : ℝ) :
    stepMat φ s *ᵥ onesVec (Fin 3) =
      ![Real.exp (-s), 2 * Real.exp (-2 * s), 2 * Real.exp (-2 * s)] := by
  ext i
  fin_cases i
  · simp [stepMat, exp_counterexampleG0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [stepMat, exp_counterexampleG0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · simp [stepMat, exp_counterexampleG0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring

/-- Correction vector `v_{j+1}` in the backward recursion of `\label{lem:density-formula}`. -/
private noncomputable def recursionCorrection (φ : ℝ) {k : ℕ} (t : Fin k → ℝ) (j : ℕ) :
    Fin 2 → ℝ :=
  Real.exp (-(prefixTime t k - 2 * prefixTime t j)) •
    ((∑ r ∈ Finset.Ico (j + 1) k,
        Real.exp (-prefixTime t r) •
          ((2 : ℝ) • (rotMat φ ^ (r - 1 - j)) - rotMat φ ^ (r - j)) *ᵥ onesVec (Fin 2)) +
      (2 * Real.exp (-prefixTime t k)) • (rotMat φ ^ (k - 1 - j) *ᵥ onesVec (Fin 2)))

private theorem recursionCorrection_last (φ : ℝ) {k : ℕ} (hk : 1 ≤ k) (t : Fin k → ℝ) :
    recursionCorrection φ t (k - 1) =
      (2 * Real.exp (-2 * t ⟨k - 1, by omega⟩)) • onesVec (Fin 2) := by
  have hIco : Finset.Ico (k - 1 + 1) k = ∅ := by
    ext x
    simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]
    omega
  have hsub : k - 1 - (k - 1) = 0 := by omega
  have hsucc : k - 1 + 1 = k := by omega
  have hT : prefixTime t k = prefixTime t (k - 1) + t ⟨k - 1, by omega⟩ := by
    simpa [hsucc] using prefixTime_succ t (j := k - 1) (by omega)
  simp only [recursionCorrection, hIco, Finset.sum_empty, zero_add, hsub, pow_zero,
    Matrix.one_mulVec]
  rw [smul_smul, mul_left_comm, ← Real.exp_add]
  congr 3
  linarith

private theorem recursionCorrection_step (φ : ℝ) {k : ℕ} (t : Fin k → ℝ) {j : ℕ}
    (hj : j + 1 < k) :
    recursionCorrection φ t j =
      Real.exp (-2 * t ⟨j, by omega⟩) •
        (Real.exp (-(prefixTime t k - prefixTime t (j + 1))) • couplingVec φ +
          rotMat φ *ᵥ recursionCorrection φ t (j + 1)) := by
  have hTsucc : prefixTime t (j + 1) = prefixTime t j + t ⟨j, by omega⟩ :=
    prefixTime_succ t (by omega)
  have hIco : Finset.Ico (j + 1) k = insert (j + 1) (Finset.Ico (j + 2) k) := by
    ext r
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hnotmem : j + 1 ∉ Finset.Ico (j + 2) k := by
    simp
  simp only [recursionCorrection]
  rw [hIco, Finset.sum_insert hnotmem]
  have h0_sub1 : j + 1 - 1 - j = 0 := by omega
  have h0_sub2 : j + 1 - j = 1 := by omega
  have h0_term :
      Real.exp (-prefixTime t (j + 1)) •
          (((2 : ℝ) • (rotMat φ ^ (j + 1 - 1 - j)) - rotMat φ ^ (j + 1 - j)) *ᵥ onesVec (Fin 2)) =
      Real.exp (-prefixTime t (j + 1)) • couplingVec φ := by
    rw [h0_sub1, h0_sub2, pow_zero, pow_one, ← couplingVec_eq_sub_mulVec]
  rw [h0_term]
  have hrot_sum :
      rotMat φ *ᵥ
        (∑ r ∈ Finset.Ico (j + 2) k,
          Real.exp (-prefixTime t r) •
            (((2 : ℝ) • (rotMat φ ^ (r - 1 - (j + 1))) - rotMat φ ^ (r - (j + 1))) *ᵥ
              onesVec (Fin 2))) =
      ∑ r ∈ Finset.Ico (j + 2) k,
        Real.exp (-prefixTime t r) •
          (((2 : ℝ) • (rotMat φ ^ (r - 1 - j)) - rotMat φ ^ (r - j)) *ᵥ
            onesVec (Fin 2)) := by
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    simp only [Finset.mem_Ico] at hr
    have hr1 : r - 1 - j = (r - 1 - (j + 1)) + 1 := by omega
    have hr2 : r - j = (r - (j + 1)) + 1 := by omega
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    congr 1
    rw [Matrix.mul_sub, Matrix.mul_smul, hr1, hr2, pow_succ', pow_succ']
  have hrot_tail :
      rotMat φ *ᵥ
        ((2 * Real.exp (-prefixTime t k)) • (rotMat φ ^ (k - 1 - (j + 1)) *ᵥ onesVec (Fin 2))) =
      (2 * Real.exp (-prefixTime t k)) • (rotMat φ ^ (k - 1 - j) *ᵥ onesVec (Fin 2)) := by
    have hksub : k - 1 - j = (k - 1 - (j + 1)) + 1 := by omega
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hksub, pow_succ']
  rw [Matrix.mulVec_smul, Matrix.mulVec_add, hrot_sum, hrot_tail, smul_add, smul_add]
  have he1 :
      Real.exp (-2 * t ⟨j, by omega⟩) * Real.exp (-(prefixTime t k - prefixTime t (j + 1))) =
        Real.exp (-(prefixTime t k - 2 * prefixTime t j)) * Real.exp (-prefixTime t (j + 1)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    linarith
  have he2 :
      Real.exp (-2 * t ⟨j, by omega⟩) * Real.exp (-(prefixTime t k - 2 * prefixTime t (j + 1))) =
        Real.exp (-(prefixTime t k - 2 * prefixTime t j)) := by
    rw [← Real.exp_add]
    congr 1
    linarith
  have h_rhs1 :
      Real.exp (-2 * t ⟨j, by omega⟩) •
          (Real.exp (-(prefixTime t k - prefixTime t (j + 1))) • couplingVec φ) =
        Real.exp (-(prefixTime t k - 2 * prefixTime t j)) •
          (Real.exp (-prefixTime t (j + 1)) • couplingVec φ) := by
    rw [smul_smul, he1, ← smul_smul]
  have h_rhs2 :
      Real.exp (-2 * t ⟨j, by omega⟩) •
          (Real.exp (-(prefixTime t k - 2 * prefixTime t (j + 1))) •
            (∑ r ∈ Finset.Ico (j + 2) k,
                Real.exp (-prefixTime t r) •
                  (((2 : ℝ) • (rotMat φ ^ (r - 1 - j)) - rotMat φ ^ (r - j)) *ᵥ onesVec (Fin 2)) +
              (2 * Real.exp (-prefixTime t k)) •
                (rotMat φ ^ (k - 1 - j) *ᵥ onesVec (Fin 2)))) =
        Real.exp (-(prefixTime t k - 2 * prefixTime t j)) •
          (∑ r ∈ Finset.Ico (j + 2) k,
              Real.exp (-prefixTime t r) •
                (((2 : ℝ) • (rotMat φ ^ (r - 1 - j)) - rotMat φ ^ (r - j)) *ᵥ onesVec (Fin 2)) +
            (2 * Real.exp (-prefixTime t k)) •
              (rotMat φ ^ (k - 1 - j) *ᵥ onesVec (Fin 2))) := by
    rw [smul_smul, he2]
  rw [smul_add, h_rhs1, h_rhs2]
  simp only [smul_add, add_assoc]

private theorem suffix_prod_formula (φ : ℝ) {k : ℕ} (hk : 1 ≤ k) (t : Fin k → ℝ) :
    ∀ d : ℕ, d < k →
      let j := k - 1 - d
      ((List.ofFn fun i : Fin k ↦ stepMat φ (t i)).drop j).prod *ᵥ onesVec (Fin 3) =
        ![Real.exp (-(prefixTime t k - prefixTime t j)),
          recursionCorrection φ t j 0,
          recursionCorrection φ t j 1] := by
  intro d
  induction d with
  | zero =>
    intro _
    simp only [Nat.sub_zero]
    have hdrop :
        (List.ofFn fun i : Fin k ↦ stepMat φ (t i)).drop (k - 1) =
          [stepMat φ (t ⟨k - 1, by omega⟩)] := by
      refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
      simp only [List.length_singleton] at hi2
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [List.getElem_drop, List.getElem_ofFn, List.getElem_singleton, add_zero]
    rw [hdrop, List.prod_singleton, stepMat_mul_onesVec, recursionCorrection_last φ hk t]
    have hT : prefixTime t k = prefixTime t (k - 1) + t ⟨k - 1, by omega⟩ := by
      have hsucc : k - 1 + 1 = k := by omega
      simpa [hsucc] using prefixTime_succ t (j := k - 1) (by omega)
    ext i
    fin_cases i <;> simp [hT]
  | succ d ih =>
    intro hd
    dsimp only
    have hprev := ih (by omega)
    dsimp only at hprev
    set j := k - 1 - (d + 1)
    have hj_lt : j < k := by omega
    have hj_succ : j + 1 = k - 1 - d := by omega
    have hdrop :
        (List.ofFn fun i : Fin k ↦ stepMat φ (t i)).drop j =
          stepMat φ (t ⟨j, hj_lt⟩) ::
            (List.ofFn fun i : Fin k ↦ stepMat φ (t i)).drop (j + 1) := by
      rw [List.drop_eq_getElem_cons (i := j) (by simp; omega)]
      simp
    rw [hdrop, List.prod_cons, ← Matrix.mulVec_mulVec, hj_succ, hprev, ← hj_succ, stepMat_mulVec]
    have hTsucc : prefixTime t (j + 1) = prefixTime t j + t ⟨j, hj_lt⟩ := prefixTime_succ t hj_lt
    have hrec := recursionCorrection_step φ t (j := j) (by omega)
    ext i
    fin_cases i
    · change Real.exp (-t ⟨j, hj_lt⟩) * Real.exp (-(prefixTime t k - prefixTime t (j + 1))) =
        Real.exp (-(prefixTime t k - prefixTime t j))
      rw [← Real.exp_add]
      congr 1
      linarith
    · simp [hrec]
    · simp [hrec]

/-- Closed-form `k`-fold joint density with explicit `(1, 0)` inner product
(`\label{lem:density-formula}`, `\eqref{eq:density-formula}`). -/
theorem jointDensity_counterexample_dot (φ ε : ℝ) {k : ℕ} (hk : 1 ≤ k) (t : Fin k → ℝ) :
    jointDensity (counterexampleRep φ ε) t =
      Real.exp (-prefixTime t k) *
        (1 - ε +
          ε *
            ((![1, 0] : Fin 2 → ℝ) ⬝ᵥ
              ((∑ j ∈ Finset.Ico 1 k,
                  Real.exp (-prefixTime t j) •
                    (((2 : ℝ) • (rotMat φ ^ (j - 1)) - rotMat φ ^ j) *ᵥ onesVec (Fin 2))) +
                (2 * Real.exp (-prefixTime t k)) • (rotMat φ ^ (k - 1) *ᵥ onesVec (Fin 2))))) := by
  have hsuf := suffix_prod_formula φ hk t (k - 1) (by omega)
  dsimp only at hsuf
  have hsub : k - 1 - (k - 1) = 0 := by omega
  rw [hsub, List.drop_zero] at hsuf
  have hjd : jointDensity (counterexampleRep φ ε) t =
      counterexampleInit ε ⬝ᵥ
        ((List.ofFn fun i : Fin k ↦ stepMat φ (t i)).prod *ᵥ onesVec (Fin 3)) := rfl
  rw [hjd, hsuf]
  simp only [dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, counterexampleInit_zero,
    counterexampleInit_one, counterexampleInit_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, prefixTime_zero, sub_zero, recursionCorrection, mul_zero, zero_add,
    Nat.sub_zero, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- Scalar-expanded closed-form `k`-fold joint density. -/
theorem jointDensity_counterexample (φ ε : ℝ) {k : ℕ} (hk : 1 ≤ k) (t : Fin k → ℝ) :
    jointDensity (counterexampleRep φ ε) t =
      Real.exp (-prefixTime t k) *
        (1 - ε +
          ε *
            ((∑ j ∈ Finset.Ico 1 k,
                Real.exp (-prefixTime t j) *
                  (((2 : ℝ) • (rotMat φ ^ (j - 1)) - rotMat φ ^ j) *ᵥ onesVec (Fin 2)) 0) +
              2 * Real.exp (-prefixTime t k) * (rotMat φ ^ (k - 1) *ᵥ onesVec (Fin 2)) 0)) := by
  rw [jointDensity_counterexample_dot φ ε hk t]
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, one_mul, zero_mul, add_zero]

/-! ### 4. Normalisation and marginal consistency -/

/-- Row-sum conservation `(G₀ + G₁(φ)) 1 = 0` (`\eqref{eq:marginal-consistency-intro}`). -/
theorem counterexample_rowSum_zero (φ : ℝ) :
    (counterexampleG0 + counterexampleG1 φ) *ᵥ onesVec (Fin 3) = 0 := by
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Initial vector normalisation `ν_ε 1 = 1`. -/
theorem counterexample_init_sum (ε : ℝ) :
    ∑ i : Fin 3, counterexampleInit ε i = 1 := by
  simp [Fin.sum_univ_three]

/-- The order-3 counterexample satisfies the exact conservation-of-mass conditions. -/
theorem counterexampleRep_isConservative (φ ε : ℝ) :
    IsConservativeArrival (counterexampleRep φ ε) := by
  refine (ProbabilityTheory.isConservativeArrival_def _).mpr
    ⟨fun i ↦ ?_, counterexample_init_sum ε, fun i ↦ ?_⟩
  · simpa [Matrix.mulVec, dotProduct] using congrFun (counterexample_rowSum_zero φ) i
  · have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    fin_cases i
    · simpa [exp_counterexampleG0, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h1
    · simpa [exp_counterexampleG0, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h2
    · simpa [exp_counterexampleG0, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h2

private theorem integral_Ioi_exp_neg :
    ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) = 1 :=
  integral_exp_neg_Ioi_zero

private theorem integrableOn_Ioi_exp_neg :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Set.Ioi 0) :=
  integrableOn_exp_neg_Ioi 0

private theorem integrableOn_Ioi_two_mul_exp_neg_two :
    IntegrableOn (fun s : ℝ ↦ 2 * Real.exp (-2 * s)) (Set.Ioi 0) :=
  (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).const_mul 2

private theorem integral_Ioi_two_mul_exp_neg_two :
    ∫ s in Set.Ioi (0 : ℝ), 2 * Real.exp (-2 * s) = 1 := by
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ -Real.exp (-2 * s)) (2 * Real.exp (-2 * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (Real.exp (-2 * x) * (-2)) x := by
      simpa using ((hasDerivAt_id x).const_mul (-2 : ℝ)).exp
    convert h1.neg using 1
    ring
  have hlim : Tendsto (fun s : ℝ ↦ -Real.exp (-2 * s)) atTop (𝓝 0) := by
    have hneg : (-2 : ℝ) < 0 := by norm_num
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)).neg
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    integrableOn_Ioi_two_mul_exp_neg_two hlim]
  norm_num

/-- Integrating `f_{m+1}(t₁, …, t_m, s)` over `s ∈ (0, ∞)` recovers `f_m(t₁, …, t_m)`
(`\label{prop:normalisation}`, `\eqref{eq:one-step-normalisation}`). -/
theorem oneStep_normalisation (φ ε : ℝ) (m : ℕ) (t : Fin m → ℝ) :
    ∫ s in Set.Ioi (0 : ℝ), jointDensity (counterexampleRep φ ε) (Fin.snoc t s) =
      jointDensity (counterexampleRep φ ε) t := by
  let w : Fin 3 → ℝ :=
    counterexampleInit ε ᵥ*
      (List.ofFn fun i : Fin m ↦ NormedSpace.exp (t i • counterexampleG0) * counterexampleG1 φ).prod
  have hpoint (s : ℝ) :
      jointDensity (counterexampleRep φ ε) (Fin.snoc t s) =
        w 0 * Real.exp (-s) + w 1 * (2 * Real.exp (-2 * s)) + w 2 * (2 * Real.exp (-2 * s)) := by
    let ts : Fin (m + 1) → ℝ := Fin.snoc t s
    have hsnoc :
        (List.ofFn fun i : Fin (m + 1) ↦
          NormedSpace.exp (ts i • counterexampleG0) * counterexampleG1 φ).prod =
        (List.ofFn fun i : Fin m ↦
          NormedSpace.exp (t i • counterexampleG0) * counterexampleG1 φ).prod * stepMat φ s := by
      rw [List.ofFn_succ']
      simp [ts, List.prod_append, stepMat]
    change counterexampleInit ε ⬝ᵥ
      ((List.ofFn fun i : Fin (m + 1) ↦
        NormedSpace.exp (ts i • counterexampleG0) * counterexampleG1 φ).prod *ᵥ onesVec (Fin 3)) = _
    rw [hsnoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, stepMat_mul_onesVec]
    simp [w, dotProduct, Fin.sum_univ_three, add_assoc]
  simp_rw [hpoint]
  have hint0 : IntegrableOn (fun s : ℝ ↦ w 0 * Real.exp (-s)) (Set.Ioi 0) :=
    integrableOn_Ioi_exp_neg.const_mul _
  have hint1 : IntegrableOn (fun s : ℝ ↦ w 1 * (2 * Real.exp (-2 * s))) (Set.Ioi 0) :=
    integrableOn_Ioi_two_mul_exp_neg_two.const_mul _
  have hint2 : IntegrableOn (fun s : ℝ ↦ w 2 * (2 * Real.exp (-2 * s))) (Set.Ioi 0) :=
    integrableOn_Ioi_two_mul_exp_neg_two.const_mul _
  have hint01 :
      IntegrableOn (fun s : ℝ ↦ w 0 * Real.exp (-s) + w 1 * (2 * Real.exp (-2 * s))) (Set.Ioi 0) :=
    hint0.add hint1
  rw [integral_add hint01 hint2, integral_add hint0 hint1,
    integral_const_mul, integral_Ioi_exp_neg,
    integral_const_mul, integral_Ioi_two_mul_exp_neg_two,
    integral_const_mul, integral_Ioi_two_mul_exp_neg_two, mul_one, mul_one, mul_one]
  have hw_sum : w 0 + w 1 + w 2 = w ⬝ᵥ onesVec (Fin 3) := by
    simp [dotProduct, Fin.sum_univ_three, add_assoc]
  rw [hw_sum]
  dsimp [w]
  rw [← Matrix.dotProduct_mulVec]
  rfl

/-- Marginal consistency stated for every dimension `k ≥ 2`
(`\eqref{eq:one-step-normalisation}`). -/
theorem oneStep_normalisation_ge_two (φ ε : ℝ) {k : ℕ} (hk : 2 ≤ k) (t : Fin (k - 1) → ℝ) :
    ∫ s in Set.Ioi (0 : ℝ), jointDensity (counterexampleRep φ ε) (Fin.snoc t s) =
      jointDensity (counterexampleRep φ ε) t := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  exact oneStep_normalisation φ ε (m + 1) t

/-- Iterated `k`-fold improper integral of `f_k` over `(0, ∞)^k` equals `1` for every `k ≥ 1`
(`\label{prop:normalisation}`, `\eqref{eq:full-normalisation}`). -/
theorem full_normalisation (φ ε : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    iteratedPositiveIntegral k (jointDensity (counterexampleRep φ ε)) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  induction m with
  | zero =>
    rw [iteratedPositiveIntegral_succ, iteratedPositiveIntegral_zero]
    rw [oneStep_normalisation]
    simp [dotProduct, Fin.sum_univ_three]
  | succ m ih =>
    rw [iteratedPositiveIntegral_succ]
    simp_rw [oneStep_normalisation]
    exact ih (by omega)

/-! ### 5. `k`-dimensional Lebesgue product integral over `(0, ∞)^k` -/

private noncomputable abbrev posLebesgue : Measure ℝ :=
  volume.restrict (Set.Ioi (0 : ℝ))

private abbrev posOctant (m : ℕ) : Set (Fin m → ℝ) :=
  Set.pi Set.univ (fun _ ↦ Set.Ioi (0 : ℝ))

private theorem volume_restrict_posOctant (m : ℕ) :
    (volume : Measure (Fin m → ℝ)).restrict (posOctant m) =
      Measure.pi (fun _ : Fin m ↦ posLebesgue) := by
  rw [MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi]

private theorem piFinSuccAbove_last_symm (m : ℕ) (s : ℝ) (t : Fin m → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).symm (s, t) =
      Fin.snoc t s := by
  ext i
  refine Fin.lastCases ?_ ?_ i <;> simp

private theorem integrable_prod_exp_neg (m : ℕ) :
    Integrable (fun t : Fin m → ℝ ↦ ∏ i : Fin m, Real.exp (-t i))
      (Measure.pi (fun _ : Fin m ↦ posLebesgue)) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ posLebesgue) (Fin.last m)
    rw [← hmp.symm.integrable_comp_emb e.symm.measurableEmbedding]
    have hfun :
        ((fun t : Fin (m + 1) → ℝ ↦ ∏ i : Fin (m + 1), Real.exp (-t i)) ∘ e.symm) =
          fun p : ℝ × (Fin m → ℝ) ↦ Real.exp (-p.1) * ∏ i : Fin m, Real.exp (-p.2 i) := by
      ext ⟨s, t⟩
      simp only [Function.comp_apply, e, piFinSuccAbove_last_symm, Fin.prod_univ_castSucc,
        Fin.snoc_castSucc, Fin.snoc_last, mul_comm]
    rw [hfun]
    exact MeasureTheory.Integrable.mul_prod integrableOn_Ioi_exp_neg ih

private theorem abs_rotMat_pow_onesVec_zero_le_two (φ : ℝ) (n : ℕ) :
    |((rotMat φ ^ n) *ᵥ onesVec (Fin 2)) 0| ≤ 2 := by
  rw [rotMat_pow]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rotMat_apply_zero_zero,
    rotMat_apply_zero_one, onesVec_apply, mul_one, ← sub_eq_add_neg]
  calc |Real.cos ((n : ℝ) * φ) - Real.sin ((n : ℝ) * φ)|
      ≤ |Real.cos ((n : ℝ) * φ)| + |Real.sin ((n : ℝ) * φ)| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
    _ = 2 := by norm_num

private theorem prefixTime_eq_sum (k : ℕ) (t : Fin k → ℝ) :
    prefixTime t k = ∑ i : Fin k, t i := by
  rw [prefixTime_def]
  congr 1
  ext r
  simp

private theorem abs_jointDensity_counterexample_le (φ ε : ℝ) {k : ℕ} (hk : 1 ≤ k)
    {t : Fin k → ℝ} (ht : ∀ i, 0 ≤ t i) :
    |jointDensity (counterexampleRep φ ε) t| ≤
      (|1 - ε| + |ε| * (6 * (k : ℝ) + 4)) * ∏ i : Fin k, Real.exp (-t i) := by
  have hexp_prod : Real.exp (-prefixTime t k) = ∏ i : Fin k, Real.exp (-t i) := by
    rw [prefixTime_eq_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  have hexp_le_one : ∀ j : ℕ, Real.exp (-prefixTime t j) ≤ 1 := fun j ↦
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (prefixTime_nonneg t ht j))
  have hterm : ∀ j ∈ Finset.Ico 1 k,
      |Real.exp (-prefixTime t j) *
        (((2 : ℝ) • (rotMat φ ^ (j - 1)) - rotMat φ ^ j) *ᵥ onesVec (Fin 2)) 0| ≤ 6 := by
    intro j _
    rw [abs_mul, abs_of_pos (Real.exp_pos _), Matrix.sub_mulVec, Matrix.smul_mulVec,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1 :
        |2 * ((rotMat φ ^ (j - 1)) *ᵥ onesVec (Fin 2)) 0 -
          ((rotMat φ ^ j) *ᵥ onesVec (Fin 2)) 0| ≤ 6 := by
      calc |2 * ((rotMat φ ^ (j - 1)) *ᵥ onesVec (Fin 2)) 0 -
              ((rotMat φ ^ j) *ᵥ onesVec (Fin 2)) 0|
          ≤ |2 * ((rotMat φ ^ (j - 1)) *ᵥ onesVec (Fin 2)) 0| +
              |((rotMat φ ^ j) *ᵥ onesVec (Fin 2)) 0| := abs_sub _ _
        _ = 2 * |((rotMat φ ^ (j - 1)) *ᵥ onesVec (Fin 2)) 0| +
              |((rotMat φ ^ j) *ᵥ onesVec (Fin 2)) 0| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * 2 + 2 := by
            gcongr
            · exact abs_rotMat_pow_onesVec_zero_le_two φ (j - 1)
            · exact abs_rotMat_pow_onesVec_zero_le_two φ j
        _ = 6 := by norm_num
    nlinarith [Real.exp_pos (-prefixTime t j), hexp_le_one j]
  have hsum :
      |∑ j ∈ Finset.Ico 1 k,
        Real.exp (-prefixTime t j) *
          (((2 : ℝ) • (rotMat φ ^ (j - 1)) - rotMat φ ^ j) *ᵥ onesVec (Fin 2)) 0| ≤
        6 * (k : ℝ) := by
    calc |∑ j ∈ Finset.Ico 1 k,
            Real.exp (-prefixTime t j) *
              (((2 : ℝ) • (rotMat φ ^ (j - 1)) - rotMat φ ^ j) *ᵥ onesVec (Fin 2)) 0|
        ≤ ∑ j ∈ Finset.Ico 1 k,
            |Real.exp (-prefixTime t j) *
              (((2 : ℝ) • (rotMat φ ^ (j - 1)) - rotMat φ ^ j) *ᵥ onesVec (Fin 2)) 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.Ico 1 k, (6 : ℝ) := Finset.sum_le_sum hterm
      _ = ((Finset.Ico 1 k).card : ℝ) * 6 := by simp
      _ ≤ (k : ℝ) * 6 := by
          rw [Nat.card_Ico]
          have hcard : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
          nlinarith
      _ = 6 * (k : ℝ) := by ring
  have hlast :
      |2 * Real.exp (-prefixTime t k) * (rotMat φ ^ (k - 1) *ᵥ onesVec (Fin 2)) 0| ≤ 4 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (Real.exp_pos _)]
    have hrot := abs_rotMat_pow_onesVec_zero_le_two φ (k - 1)
    nlinarith [Real.exp_pos (-prefixTime t k), hexp_le_one k]
  rw [jointDensity_counterexample φ ε hk t, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  nth_rw 2 [hexp_prod]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ le_of_lt (Real.exp_pos _))
  calc |1 - ε +
          ε *
            ((∑ j ∈ Finset.Ico 1 k,
                Real.exp (-prefixTime t j) *
                  (((2 : ℝ) • (rotMat φ ^ (j - 1)) - rotMat φ ^ j) *ᵥ onesVec (Fin 2)) 0) +
              2 * Real.exp (-prefixTime t k) * (rotMat φ ^ (k - 1) *ᵥ onesVec (Fin 2)) 0)|
      ≤ |1 - ε| +
          |ε *
            ((∑ j ∈ Finset.Ico 1 k,
                Real.exp (-prefixTime t j) *
                  (((2 : ℝ) • (rotMat φ ^ (j - 1)) - rotMat φ ^ j) *ᵥ onesVec (Fin 2)) 0) +
              2 * Real.exp (-prefixTime t k) * (rotMat φ ^ (k - 1) *ᵥ onesVec (Fin 2)) 0)| :=
        abs_add_le _ _
    _ = |1 - ε| +
          |ε| *
            |(∑ j ∈ Finset.Ico 1 k,
                Real.exp (-prefixTime t j) *
                  (((2 : ℝ) • (rotMat φ ^ (j - 1)) - rotMat φ ^ j) *ᵥ onesVec (Fin 2)) 0) +
              2 * Real.exp (-prefixTime t k) * (rotMat φ ^ (k - 1) *ᵥ onesVec (Fin 2)) 0| := by
        rw [abs_mul]
    _ ≤ |1 - ε| + |ε| * (6 * (k : ℝ) + 4) := by
        gcongr
        calc |(∑ j ∈ Finset.Ico 1 k,
                Real.exp (-prefixTime t j) *
                  (((2 : ℝ) • (rotMat φ ^ (j - 1)) - rotMat φ ^ j) *ᵥ onesVec (Fin 2)) 0) +
              2 * Real.exp (-prefixTime t k) * (rotMat φ ^ (k - 1) *ᵥ onesVec (Fin 2)) 0|
            ≤ |∑ j ∈ Finset.Ico 1 k,
                Real.exp (-prefixTime t j) *
                  (((2 : ℝ) • (rotMat φ ^ (j - 1)) - rotMat φ ^ j) *ᵥ onesVec (Fin 2)) 0| +
              |2 * Real.exp (-prefixTime t k) * (rotMat φ ^ (k - 1) *ᵥ onesVec (Fin 2)) 0| :=
              abs_add_le _ _
          _ ≤ 6 * (k : ℝ) + 4 := add_le_add hsum hlast

private theorem integral_pi_posLebesgue_eq_iterated (φ ε : ℝ) :
    ∀ m : ℕ,
      ∫ t : Fin m → ℝ, jointDensity (counterexampleRep φ ε) t
          ∂(Measure.pi (fun _ : Fin m ↦ posLebesgue)) =
        iteratedPositiveIntegral m (jointDensity (counterexampleRep φ ε))
  | 0 => by
    have huniv : (Set.univ : Set (Fin 0 → ℝ)) = {0} := by
      ext x
      simp [Subsingleton.elim x 0]
    have hvol : (Measure.pi (fun _ : Fin 0 ↦ posLebesgue)) Set.univ = 1 := by
      simp
    rw [iteratedPositiveIntegral_zero, ← MeasureTheory.setIntegral_univ, huniv,
      MeasureTheory.integral_singleton]
    have hsing : (Measure.pi (fun _ : Fin 0 ↦ posLebesgue)).real {0} = 1 := by
      rw [Measure.real, ← huniv, hvol]
      simp
    rw [hsing, one_smul]
  | m + 1 => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ posLebesgue) (Fin.last m)
    let C : ℝ := |1 - ε| + |ε| * (6 * ((m + 1 : ℕ) : ℝ) + 4)
    have hdom :
        Integrable
          (fun p : ℝ × (Fin m → ℝ) ↦
            C * ∏ i : Fin (m + 1), Real.exp (-(Fin.snoc (α := fun _ ↦ ℝ) p.2 p.1 i)))
          (posLebesgue.prod (Measure.pi (fun _ : Fin m ↦ posLebesgue))) := by
      have hrewrite :
          (fun p : ℝ × (Fin m → ℝ) ↦
            C * ∏ i : Fin (m + 1), Real.exp (-(Fin.snoc (α := fun _ ↦ ℝ) p.2 p.1 i))) =
            fun p : ℝ × (Fin m → ℝ) ↦
              C * (Real.exp (-p.1) * ∏ i : Fin m, Real.exp (-p.2 i)) := by
        ext ⟨s, t⟩
        simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
        ring
      rw [hrewrite]
      exact (MeasureTheory.Integrable.mul_prod integrableOn_Ioi_exp_neg
        (integrable_prod_exp_neg m)).const_mul C
    have hint_prod :
        Integrable (fun p : ℝ × (Fin m → ℝ) ↦
            jointDensity (counterexampleRep φ ε) (Fin.snoc p.2 p.1))
          (posLebesgue.prod (Measure.pi (fun _ : Fin m ↦ posLebesgue))) := by
      refine hdom.mono' ?_ ?_
      · exact ((continuous_jointDensity (counterexampleRep φ ε) (m + 1)).measurable.comp
          e.symm.measurable).aestronglyMeasurable.congr
          (Filter.Eventually.of_forall fun ⟨s, t⟩ ↦ by
            simp [e])
      · rw [MeasureTheory.ae_iff]
        have hnull :
            {p : ℝ × (Fin m → ℝ) |
              ¬(‖jointDensity (counterexampleRep φ ε) (Fin.snoc p.2 p.1)‖ ≤
                C * ∏ i : Fin (m + 1), Real.exp (-(Fin.snoc (α := fun _ ↦ ℝ) p.2 p.1 i)))} ⊆
              (Set.Ioi (0 : ℝ) ×ˢ posOctant m)ᶜ := by
          intro ⟨s, t⟩ hp
          simp only [Set.mem_compl_iff, Set.mem_prod, posOctant, Set.mem_pi, Set.mem_univ,
            Set.mem_Ioi, forall_true_left, not_and_or, not_forall, not_lt]
          by_contra hpos
          push Not at hpos
          apply hp
          rw [Real.norm_eq_abs]
          refine abs_jointDensity_counterexample_le φ ε (by omega) fun i ↦ ?_
          refine Fin.lastCases ?_ ?_ i
          · simp [le_of_lt hpos.1]
          · intro j
            simp [le_of_lt (hpos.2 j)]
        refine measure_mono_null hnull ?_
        rw [Set.compl_prod_eq_union]
        refine measure_union_null ?_ ?_
        · rw [MeasureTheory.Measure.prod_prod]
          have h0 : posLebesgue (Set.Ioi (0 : ℝ))ᶜ = 0 := by
            rw [Measure.restrict_apply measurableSet_Ioi.compl, Set.compl_inter_self, measure_empty]
          rw [h0, zero_mul]
        · rw [MeasureTheory.Measure.prod_prod]
          have h0 : (Measure.pi (fun _ : Fin m ↦ posLebesgue)) (posOctant m)ᶜ = 0 := by
            have hmeas : MeasurableSet (posOctant m) :=
              MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
            rw [← volume_restrict_posOctant, Measure.restrict_apply hmeas.compl,
              Set.compl_inter_self, measure_empty]
          rw [h0, mul_zero]
    rw [← hmp.symm.integral_comp']
    have hcomp :
        (fun p : ℝ × (Fin m → ℝ) ↦ jointDensity (counterexampleRep φ ε) (e.symm p)) =
          fun p : ℝ × (Fin m → ℝ) ↦ jointDensity (counterexampleRep φ ε) (Fin.snoc p.2 p.1) := by
      ext ⟨s, t⟩
      simp [e, piFinSuccAbove_last_symm]
    rw [hcomp, MeasureTheory.integral_prod_symm _ hint_prod, iteratedPositiveIntegral_succ]
    simp only [posLebesgue]
    simp_rw [oneStep_normalisation]
    exact integral_pi_posLebesgue_eq_iterated φ ε m

/-- The `k`-dimensional Lebesgue product integral of `f_k` over `(0, ∞)^k` equals `1` for every
`k ≥ 1` (`\label{prop:normalisation}`, `\eqref{eq:full-normalisation}`). -/
theorem full_normalisation_volume_pi (φ ε : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∫ t : Fin k → ℝ in Set.pi Set.univ (fun _ ↦ Set.Ioi (0 : ℝ)),
      jointDensity (counterexampleRep φ ε) t = 1 := by
  change ∫ t : Fin k → ℝ in posOctant k, jointDensity (counterexampleRep φ ε) t = 1
  rw [volume_restrict_posOctant, integral_pi_posLebesgue_eq_iterated φ ε k,
    full_normalisation φ ε hk]

end

end Papers.arxiv_2603_28047
