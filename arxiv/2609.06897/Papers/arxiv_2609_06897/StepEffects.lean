module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Prasad Vilas Chanekar, Bala Kameshwar Poolla, and Jorge Cortés, "Gramian-Informed Framework for
Edge Flow Network Analysis Against Nodal Attacks", arXiv:2609.06897,
https://arxiv.org/abs/2609.06897. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2609_06897.ImpulseEffects

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Step First-Order Effects, Vulnerability Matrices, and Nodal Influence Algorithms

Discrete- and continuous-time impulse-train sensitivities (Theorems 5–6, Remark 7), Vulnerability
Matrices (Section III-C), and Algorithms 1–2 with $\kappa = 1$ under $\mathcal{J}_2^f$ (Section V)
from `arXiv:2609.06897`, proved under standard Lean axioms.

## Main declarations
- Theorem 5 & erratum: `discStepQ`, `discStepQ_def`, `isSymm_discStepQ`,
  `hasDerivAt_discImpulseTrainState_input`, `deriv_discImpulseTrainState_input`,
  `deriv_discImpulseTrainFlow_input`, `sum_sq_deriv_discImpulseTrainState`,
  `sum_sq_deriv_discImpulseTrainFlow`, `discStepQPaperPrinted`, `discStepQPaperPrinted_def`,
  `thm_step_discrete_paper_formula_counterexample`.
- Theorem 6 & Remark 7: `contStepQ`, `contStepQ_def`, `isSymm_contStepQ`,
  `hasDerivAt_contImpulseTrainState_input`, `deriv_contImpulseTrainState_input`,
  `deriv_contImpulseTrainFlow_input`, `integral_sq_deriv_contImpulseTrainState`,
  `integral_sq_deriv_contImpulseTrainFlow`, `rel_sum_sq_deriv_discImpulseTrainFlow`,
  `rel_integral_sq_deriv_contImpulseTrainFlow`.
- Vulnerability Matrices & Section V: `contImpulseVulnerabilityMatrix`,
  `discImpulseVulnerabilityMatrix`, `discStepVulnerabilityMatrix`, `contStepVulnerabilityMatrix`,
  `vulnerabilityInfluence`, `edgeVulnerability`, `relativeVulnerabilityMatrix`, `topRankedNodes`,
  `topInfluentialNodes`, `topPerformanceNodes`, `effectivenessKappa`, `effectivenessKappa_nonneg`,
  `effectivenessKappa_le_one`, `effectivenessKappa_J2_eq_one`,
  `effectivenessKappa_disc_J2_eq_one`, `directedLine3_nonvacuity_witness`.

## Source correspondence
Compiled source `main.tex` (`arXiv:2609.06897`):
`\label{thm-first-order-effects-step-discrete}`, `\label{alg:validation_b}`.

## Formalization Notes
In Theorem 5 of `arXiv:2609.06897`, the printed
$\mathcal{Q}^k$ nests $\mathcal{P}_t^k$ inside $\sum_{p=1}^{t-1}$ and uses horizon $T - N + 1$
instead of $T - N$. Here `discStepQ` is the exact formula and
`thm_step_discrete_paper_formula_counterexample` refutes `discStepQPaperPrinted` ($N=3$, $T=4$).
-/

public section

namespace Papers.arxiv_2609_06897

open Filter MeasureTheory
open scoped Matrix Topology Matrix.Norms.L2Operator

variable {n e : Type*}

private lemma sq_alpha_sub (α x y : ℝ) :
    (α * (x - y)) ^ 2 = α ^ 2 * (x * x + y * y - 2 * (x * y)) := by ring

private lemma hasDerivAt_affine (a b u : ℝ) : HasDerivAt (fun x : ℝ ↦ a + b * x) b u := by
  simpa using (hasDerivAt_const u a).fun_add ((hasDerivAt_id u).const_mul b)

private lemma isSymm_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix n n ℝ)
    (hf : ∀ x ∈ s, (f x).IsSymm) : (∑ x ∈ s, f x).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_sum]; exact Finset.sum_congr rfl fun x hx ↦ (hf x hx).eq

section FintypeNode
variable [Fintype n] [DecidableEq n]

private lemma edge_vec_symm_quadratic_form {M : Matrix n n ℝ} (hM : M.IsSymm) (i j : n) :
    ((Pi.single i (1 : ℝ) - Pi.single j 1) ⬝ᵥ (M *ᵥ (Pi.single i (1 : ℝ) - Pi.single j 1))) =
      M i i + M j j - 2 * M i j := by
  simp only [sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub, single_one_dotProduct,
    Matrix.mulVec_single_one]
  change M i i - M j i - (M i j - M j j) = _; rw [hM.apply i j]; ring

private lemma continuous_exp_smul_step (A : Matrix n n ℝ) :
    Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const A t).continuousAt

private lemma entry_mul_vecMulVec_mul_transpose (M N : Matrix n n ℝ) (k i j : n) :
    (M * Matrix.vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k 1) * Nᵀ) i j = M i k * N j k := by
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.single_apply]

/-! ### Theorem 5: First-order effect of discrete-time impulse-train input -/

/-- Exact Gramian $\mathcal{Q}^k$ for a discrete-time impulse-train input ($1 \le N \le T$). -/
def discStepQ (A : Matrix n n ℝ) (k : n) (N T : ℕ) : Matrix n n ℝ :=
  (∑ t ∈ Finset.Icc 1 N, discGramian A k t) +
    (∑ t ∈ Finset.Icc 2 N, ∑ p ∈ Finset.Icc 1 (t - 1),
      (A ^ (t - p) * discGramian A k p + discGramian A k p * (A ^ (t - p))ᵀ)) +
    (∑ p ∈ Finset.range (N + 1), A ^ p) * discGramian A k (T - N) *
      (∑ p ∈ Finset.range (N + 1), A ^ p)ᵀ

/-- Definitional unfolding of `discStepQ`. -/
theorem discStepQ_def (A : Matrix n n ℝ) (k : n) (N T : ℕ) :
    discStepQ A k N T = (∑ t ∈ Finset.Icc 1 N, discGramian A k t) +
      (∑ t ∈ Finset.Icc 2 N, ∑ p ∈ Finset.Icc 1 (t - 1),
        (A ^ (t - p) * discGramian A k p + discGramian A k p * (A ^ (t - p))ᵀ)) +
      (∑ p ∈ Finset.range (N + 1), A ^ p) * discGramian A k (T - N) *
        (∑ p ∈ Finset.range (N + 1), A ^ p)ᵀ := by rfl

/-- Symmetry of `discStepQ`. -/
theorem isSymm_discStepQ (A : Matrix n n ℝ) (k : n) (N T : ℕ) : (discStepQ A k N T).IsSymm := by
  rw [discStepQ_def]; refine Matrix.IsSymm.add (Matrix.IsSymm.add
    (isSymm_finset_sum _ _ fun t _ ↦ isSymm_discGramian A k t) ?_) ?_
  · refine isSymm_finset_sum _ _ fun t _ ↦ isSymm_finset_sum _ _ fun p _ ↦ ?_
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, (isSymm_discGramian A k p).eq, add_comm]
  · rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (isSymm_discGramian A k (T - N)).eq, Matrix.mul_assoc]

/-- Exact derivative of `discImpulseTrainState A k x₀ N u t` with respect to `u` at node `i`. -/
theorem hasDerivAt_discImpulseTrainState_input (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ)
    (N : ℕ) (u : ℝ) {t : ℕ} {i : n} :
    HasDerivAt (fun w : ℝ ↦ discImpulseTrainState A k x₀ N w t i)
      (if t ≤ N then ∑ p ∈ Finset.range t, (A ^ p) i k
       else ∑ p ∈ Finset.range (N + 1), (A ^ (p + t - N - 1)) i k) u := by
  have heq : (fun w : ℝ ↦ discImpulseTrainState A k x₀ N w t i) = fun w : ℝ ↦
      (A ^ t *ᵥ x₀) i + (if t ≤ N then ∑ p ∈ Finset.range t, (A ^ p) i k
        else ∑ p ∈ Finset.range (N + 1), (A ^ (p + t - N - 1)) i k) * w := by
    funext w; split_ifs with ht
    · rw [discImpulseTrainState_eq_of_le_succ A k x₀ N w (Nat.le_succ_of_le ht)]; simp [mul_comm]
    · rw [discImpulseTrainState_eq_of_gt A k x₀ N w (by omega)]; simp [mul_comm]
  rw [heq]; exact hasDerivAt_affine _ _ u

/-- Value of `deriv (fun w ↦ discImpulseTrainState A k x₀ N w t i) u`. -/
@[simp] theorem deriv_discImpulseTrainState_input (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ)
    (N : ℕ) (u : ℝ) (t : ℕ) (i : n) :
    deriv (fun w : ℝ ↦ discImpulseTrainState A k x₀ N w t i) u =
      if t ≤ N then ∑ p ∈ Finset.range t, (A ^ p) i k
      else ∑ p ∈ Finset.range (N + 1), (A ^ (p + t - N - 1)) i k :=
  (hasDerivAt_discImpulseTrainState_input A k x₀ N u).deriv

/-- Exact derivative of `discImpulseTrainFlow A α i j k x₀ N u t` with respect to `u`. -/
@[simp] theorem deriv_discImpulseTrainFlow_input (A : Matrix n n ℝ) (α : ℝ) (i j k : n)
    (x₀ : n → ℝ) (N : ℕ) (u : ℝ) (t : ℕ) :
    deriv (fun w : ℝ ↦ discImpulseTrainFlow A α i j k x₀ N w t) u =
      α * (deriv (fun w : ℝ ↦ discImpulseTrainState A k x₀ N w t i) u -
        deriv (fun w : ℝ ↦ discImpulseTrainState A k x₀ N w t j) u) := by
  have hi := hasDerivAt_discImpulseTrainState_input A k x₀ N u (t := t) (i := i)
  have hj := hasDerivAt_discImpulseTrainState_input A k x₀ N u (t := t) (i := j)
  have hfun : (fun w ↦ discImpulseTrainFlow A α i j k x₀ N w t) = fun w ↦
      α * (discImpulseTrainState A k x₀ N w t i - discImpulseTrainState A k x₀ N w t j) := by
    funext w; rw [discImpulseTrainFlow_def, edgeFlow_def]
  rw [hfun, ((hi.fun_sub hj).const_mul α).deriv, hi.deriv, hj.deriv]

private lemma sum_Icc_discStep_cross (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ) (N : ℕ) (u : ℝ)
    {T : ℕ} (hN : 1 ≤ N) (hNT : N ≤ T) (i j : n) :
    ∑ t ∈ Finset.Icc 1 T, deriv (fun w : ℝ ↦ discImpulseTrainState A k x₀ N w t i) u *
      deriv (fun w : ℝ ↦ discImpulseTrainState A k x₀ N w t j) u = discStepQ A k N T i j := by
  have htr : ∀ m r : ℕ, (∑ p ∈ Finset.Icc 1 m,
        (A ^ (r - p) * discGramian A k p + discGramian A k p * (A ^ (r - p))ᵀ)) =
      (∑ p ∈ Finset.Icc 1 m, A ^ (r - p) * discGramian A k p) +
        (∑ p ∈ Finset.Icc 1 m, A ^ (r - p) * discGramian A k p)ᵀ := fun m r ↦ by
    rw [Finset.sum_add_distrib, Matrix.transpose_sum]; congr 1
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [Matrix.transpose_mul, (isSymm_discGramian A k p).eq]
  have hact : ∀ t : ℕ, (∑ a ∈ Finset.range t, (A ^ a) i k) * (∑ b ∈ Finset.range t, (A ^ b) j k) =
      (discGramian A k t + ∑ p ∈ Finset.Icc 1 (t - 1),
        (A ^ (t - p) * discGramian A k p + discGramian A k p * (A ^ (t - p))ᵀ)) i j := by
    intro t; induction t with
    | zero => simp
    | succ t ih =>
      have hrec : ∀ r s : n, (∑ p ∈ Finset.Icc 1 t, A ^ (t + 1 - p) * discGramian A k p) r s =
          (∑ p ∈ Finset.Icc 1 (t - 1), A ^ (t - p) * discGramian A k p) r s +
            (A ^ t) r k * ∑ q ∈ Finset.range t, (A ^ q) s k := fun r s ↦ by
        have hterm : ∀ d q : ℕ, (A ^ d * discGramian A k q) r s =
            ∑ p ∈ Finset.range q, (A ^ (d + p)) r k * (A ^ p) s k := fun d q ↦ by
          rw [discGramian_eq_sum, Matrix.mul_sum, Matrix.sum_apply]
          exact Finset.sum_congr rfl fun p _ ↦ by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← pow_add,
              entry_mul_vecMulVec_mul_transpose]
        simp only [Matrix.sum_apply, Finset.mul_sum, hterm]; rcases t with _ | m
        · simp
        · have hIcc : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
            ext p; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), show m + 1 - 1 = m by omega,
            Finset.sum_range_one, add_zero, show m + 1 + 1 - 1 = m + 1 by omega,
            Finset.sum_range_succ', add_comm _ ((A ^ (m + 1)) r k * (A ^ 0) s k), ← add_assoc]
          have hsh : (∑ x ∈ Finset.Icc 2 (m + 1),
              ∑ p ∈ Finset.range x, (A ^ (m + 1 + 1 - x + p)) r k * (A ^ p) s k) =
              ∑ q ∈ Finset.Icc 1 m, ((∑ p ∈ Finset.range q,
                (A ^ (m + 1 - q + p)) r k * (A ^ p) s k) +
                (A ^ (m + 1)) r k * (A ^ q) s k) := by
            simp only [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
              Order.succ_eq_add_one, show m + 1 + 1 - 2 = m by omega, show m + 1 - 1 = m by omega]
            refine Finset.sum_congr rfl fun d hd ↦ ?_; have := Finset.mem_range.mp hd
            rw [show 2 + d = (1 + d) + 1 by omega, Finset.sum_range_succ,
              show m + 1 + 1 - (1 + d + 1) = m + 1 - (1 + d) by omega,
              show m + 1 - (1 + d) + (1 + d) = m + 1 by omega]
          have hrng : (∑ d ∈ Finset.range m, (A ^ (m + 1)) r k * (A ^ (d + 1)) s k) =
              ∑ q ∈ Finset.Icc 1 m, (A ^ (m + 1)) r k * (A ^ q) s k := by
            rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
              Order.succ_eq_add_one, Nat.add_sub_cancel]
            exact Finset.sum_congr rfl fun d _ ↦ by rw [add_comm 1 d]
          rw [hsh, Finset.sum_add_distrib, hrng]; abel
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.add_sub_cancel, Matrix.add_apply,
        htr t (t + 1), Matrix.add_apply, Matrix.transpose_apply, hrec i j, hrec j i,
        discGramian_succ, Matrix.add_apply, entry_mul_vecMulVec_mul_transpose]
      rw [Matrix.add_apply, htr (t - 1) t, Matrix.add_apply, Matrix.transpose_apply] at ih
      linarith [ih]
  have hsplit : Finset.Icc 1 T = Finset.Icc 1 N ∪ Finset.Icc (N + 1) T := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) T) := by
    rw [Finset.disjoint_left]; intro t ht1 ht2; simp only [Finset.mem_Icc] at ht1 ht2; omega
  rw [hsplit, Finset.sum_union hdisj, discStepQ_def, Matrix.add_apply, Matrix.add_apply]; congr 1
  · rw [Finset.sum_congr rfl fun t ht ↦ by
        simp only [deriv_discImpulseTrainState_input, (Finset.mem_Icc.mp ht).2, ↓reduceIte]
        rw [hact t, Matrix.add_apply, Matrix.sum_apply], Finset.sum_add_distrib]
    simp only [Matrix.sum_apply]; congr 1
    have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]; simp
  · set S : Matrix n n ℝ := ∑ p ∈ Finset.range (N + 1), A ^ p
    have htail : ∑ t ∈ Finset.Icc (N + 1) T,
        deriv (fun w : ℝ ↦ discImpulseTrainState A k x₀ N w t i) u *
          deriv (fun w : ℝ ↦ discImpulseTrainState A k x₀ N w t j) u =
        ∑ t ∈ Finset.Icc (N + 1) T, (∑ p ∈ Finset.range (N + 1), (A ^ (p + t - N - 1)) i k) *
          (∑ q ∈ Finset.range (N + 1), (A ^ (q + t - N - 1)) j k) :=
      Finset.sum_congr rfl fun t ht ↦ by
        have htN : ¬ t ≤ N := by have := (Finset.mem_Icc.mp ht).1; omega
        simp only [deriv_discImpulseTrainState_input, htN, ↓reduceIte]
    have hmat : S * discGramian A k (T - N) * Sᵀ = ∑ d ∈ Finset.range (T - N),
        (S * A ^ d) * Matrix.vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k 1) * (S * A ^ d)ᵀ := by
      rw [discGramian_eq_sum, Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun d _ ↦ by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    have hS : ∀ d (r : n), (S * A ^ d) r k = ∑ p ∈ Finset.range (N + 1), (A ^ (p + d)) r k := by
      intro d r; simp only [S, Matrix.sum_mul, Matrix.sum_apply]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [← pow_add]
    rw [htail, hmat, Matrix.sum_apply]
    simp_rw [entry_mul_vecMulVec_mul_transpose, hS, ← Finset.Ico_succ_right_eq_Icc,
      Finset.sum_Ico_eq_sum_range, show Order.succ T - (N + 1) = T - N by
        change T + 1 - (N + 1) = T - N; omega]
    exact Finset.sum_congr rfl fun d _ ↦ congrArg₂ (· * ·)
      (Finset.sum_congr rfl fun p _ ↦ by rw [show p + (N + 1 + d) - N - 1 = p + d by omega])
      (Finset.sum_congr rfl fun q _ ↦ by rw [show q + (N + 1 + d) - N - 1 = q + d by omega])

/-- Discrete-time first-order impulse-train state effect over $\{1, \dots, T\}$
($1 \le N \le T$). -/
theorem sum_sq_deriv_discImpulseTrainState (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ)
    (N : ℕ) (u : ℝ) {T : ℕ} (hN : 1 ≤ N) (hNT : N ≤ T) (i : n) :
    ∑ t ∈ Finset.Icc 1 T, (deriv (fun w : ℝ ↦ discImpulseTrainState A k x₀ N w t i) u) ^ 2 =
      Pi.single i (1 : ℝ) ⬝ᵥ (discStepQ A k N T *ᵥ Pi.single i 1) := by
  have h := sum_Icc_discStep_cross A k x₀ N u hN hNT i i
  rw [single_one_dotProduct, Matrix.mulVec_single_one, Matrix.col_apply]; simpa only [sq] using h

/-- Discrete-time first-order impulse-train edge-flow effect over $\{1, \dots, T\}$
($1 \le N \le T$). -/
theorem sum_sq_deriv_discImpulseTrainFlow (A : Matrix n n ℝ) (α : ℝ) (i j k : n)
    (x₀ : n → ℝ) (N : ℕ) (u : ℝ) {T : ℕ} (hN : 1 ≤ N) (hNT : N ≤ T) :
    ∑ t ∈ Finset.Icc 1 T,
        (deriv (fun w : ℝ ↦ discImpulseTrainFlow A α i j k x₀ N w t) u) ^ 2 =
      α ^ 2 * ((Pi.single i (1 : ℝ) - Pi.single j 1) ⬝ᵥ
        (discStepQ A k N T *ᵥ (Pi.single i (1 : ℝ) - Pi.single j 1))) := by
  simp_rw [deriv_discImpulseTrainFlow_input, sq_alpha_sub, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_Icc_discStep_cross A k x₀ N u hN hNT i i, sum_Icc_discStep_cross A k x₀ N u hN hNT j j,
    sum_Icc_discStep_cross A k x₀ N u hN hNT i j,
    edge_vec_symm_quadratic_form (isSymm_discStepQ A k N T)]

/-- Literal printed matrix $\mathcal{Q}_{\mathrm{paper}}^k$ with nested $\mathcal{P}_t^k$ and
horizon $T - N + 1$. -/
def discStepQPaperPrinted (A : Matrix n n ℝ) (k : n) (N T : ℕ) : Matrix n n ℝ :=
  discGramian A k 1 + (∑ t ∈ Finset.Icc 2 N, ∑ p ∈ Finset.Icc 1 (t - 1),
    (discGramian A k t + A ^ (t - p) * discGramian A k p + discGramian A k p * (A ^ (t - p))ᵀ)) +
    (∑ p ∈ Finset.range (N + 1), A ^ p) * discGramian A k (T - N + 1) *
      (∑ p ∈ Finset.range (N + 1), A ^ p)ᵀ

/-- Definitional unfolding of `discStepQPaperPrinted`. -/
theorem discStepQPaperPrinted_def (A : Matrix n n ℝ) (k : n) (N T : ℕ) :
    discStepQPaperPrinted A k N T = discGramian A k 1 +
      (∑ t ∈ Finset.Icc 2 N, ∑ p ∈ Finset.Icc 1 (t - 1), (discGramian A k t +
        A ^ (t - p) * discGramian A k p + discGramian A k p * (A ^ (t - p))ᵀ)) +
      (∑ p ∈ Finset.range (N + 1), A ^ p) * discGramian A k (T - N + 1) *
        (∑ p ∈ Finset.range (N + 1), A ^ p)ᵀ := by rfl

/-! ### Theorem 6: First-order effect of continuous-time impulse-train input -/

/-- Gramian matrix $\mathcal{Q}^k$ for a continuous-time impulse-train input. -/
noncomputable def contStepQ (A : Matrix n n ℝ) (k : n) (N : ℕ) (τ T : ℝ) : Matrix n n ℝ :=
  (∑ q ∈ Finset.range N, (contStepPhi A τ q)ᵀ * contGramian A k τ * contStepPhi A τ q) +
    (contStepPhi A τ N)ᵀ * contGramian A k (T - (N : ℝ) * τ) * contStepPhi A τ N

/-- Definitional unfolding of `contStepQ`. -/
theorem contStepQ_def (A : Matrix n n ℝ) (k : n) (N : ℕ) (τ T : ℝ) :
    contStepQ A k N τ T =
      (∑ q ∈ Finset.range N, (contStepPhi A τ q)ᵀ * contGramian A k τ * contStepPhi A τ q) +
        (contStepPhi A τ N)ᵀ * contGramian A k (T - (N : ℝ) * τ) * contStepPhi A τ N := by rfl

/-- Symmetry of `contStepQ`. -/
theorem isSymm_contStepQ (A : Matrix n n ℝ) (k : n) (N : ℕ) (τ T : ℝ) :
    (contStepQ A k N τ T).IsSymm := by
  rw [contStepQ_def]; refine Matrix.IsSymm.add (isSymm_finset_sum _ _ fun q _ ↦ ?_) ?_
  · rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (isSymm_contGramian A k τ).eq, Matrix.mul_assoc]
  · rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (isSymm_contGramian A k (T - (N : ℝ) * τ)).eq, Matrix.mul_assoc]

/-- Exact derivative of `contImpulseTrainState A k x₀ N τ u t` with respect to `u` at node `i`. -/
theorem hasDerivAt_contImpulseTrainState_input (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ)
    (N : ℕ) (τ u t : ℝ) (i : n) :
    HasDerivAt (fun w : ℝ ↦ contImpulseTrainState A k x₀ N τ w t i)
      (∑ p ∈ Finset.range (N + 1),
        if (p : ℝ) * τ ≤ t then NormedSpace.exp ((t - (p : ℝ) * τ) • A) i k else 0) u := by
  have heq : (fun w : ℝ ↦ contImpulseTrainState A k x₀ N τ w t i) = fun w : ℝ ↦
      (NormedSpace.exp (t • A) *ᵥ x₀) i + (∑ p ∈ Finset.range (N + 1),
        if (p : ℝ) * τ ≤ t then NormedSpace.exp ((t - (p : ℝ) * τ) • A) i k else 0) * w := by
    funext w; simp only [contImpulseTrainState_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply]
    rw [mul_comm]; congr 2; refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> simp
  rw [heq]; exact hasDerivAt_affine _ _ u

/-- Value of `deriv (fun w ↦ contImpulseTrainState A k x₀ N τ w t i) u`. -/
@[simp] theorem deriv_contImpulseTrainState_input (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ)
    (N : ℕ) (τ u t : ℝ) (i : n) :
    deriv (fun w : ℝ ↦ contImpulseTrainState A k x₀ N τ w t i) u =
      ∑ p ∈ Finset.range (N + 1),
        if (p : ℝ) * τ ≤ t then NormedSpace.exp ((t - (p : ℝ) * τ) • A) i k else 0 :=
  (hasDerivAt_contImpulseTrainState_input A k x₀ N τ u t i).deriv

/-- Exact derivative of `contImpulseTrainFlow A α i j k x₀ N τ u t` with respect to `u`. -/
@[simp] theorem deriv_contImpulseTrainFlow_input (A : Matrix n n ℝ) (α : ℝ) (i j k : n)
    (x₀ : n → ℝ) (N : ℕ) (τ u t : ℝ) :
    deriv (fun w : ℝ ↦ contImpulseTrainFlow A α i j k x₀ N τ w t) u =
      α * (deriv (fun w : ℝ ↦ contImpulseTrainState A k x₀ N τ w t i) u -
        deriv (fun w : ℝ ↦ contImpulseTrainState A k x₀ N τ w t j) u) := by
  have hi := hasDerivAt_contImpulseTrainState_input A k x₀ N τ u t i
  have hj := hasDerivAt_contImpulseTrainState_input A k x₀ N τ u t j
  have hfun : (fun w ↦ contImpulseTrainFlow A α i j k x₀ N τ w t) = fun w ↦
      α * (contImpulseTrainState A k x₀ N τ w t i - contImpulseTrainState A k x₀ N τ w t j) := by
    funext w; rw [contImpulseTrainFlow_def, edgeFlow_def]
  rw [hfun, ((hi.fun_sub hj).const_mul α).deriv, hi.deriv, hj.deriv]

private lemma intervalIntegrable_deriv_contImpulseTrainState_prod (A : Matrix n n ℝ) (k : n)
    (x₀ : n → ℝ) (N : ℕ) (τ u a b : ℝ) (i j : n) :
    IntervalIntegrable (fun t : ℝ ↦ deriv (fun w : ℝ ↦ contImpulseTrainState A k x₀ N τ w t i) u *
      deriv (fun w : ℝ ↦ contImpulseTrainState A k x₀ N τ w t j) u) volume a b := by
  have hprod : (fun t : ℝ ↦ deriv (fun w : ℝ ↦ contImpulseTrainState A k x₀ N τ w t i) u *
      deriv (fun w : ℝ ↦ contImpulseTrainState A k x₀ N τ w t j) u) =
      fun t : ℝ ↦ ∑ p ∈ Finset.range (N + 1), ∑ r ∈ Finset.range (N + 1),
        Set.indicator (Set.Ici (max ((p : ℝ) * τ) ((r : ℝ) * τ))) (fun s : ℝ ↦
          NormedSpace.exp ((s - (p : ℝ) * τ) • A) i k *
            NormedSpace.exp ((s - (r : ℝ) * τ) • A) j k) t := by
    funext t; simp_rw [deriv_contImpulseTrainState_input, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hp : (p : ℝ) * τ ≤ t <;> by_cases hr : (r : ℝ) * τ ≤ t <;> simp [hp, hr]
  rw [hprod]; simp_rw [← Finset.sum_apply]
  refine IntervalIntegrable.sum (Finset.range (N + 1)) fun p _ ↦
    IntervalIntegrable.sum (Finset.range (N + 1)) fun r _ ↦ ?_
  have hce : ∀ r : n, Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) r k := fun r ↦
    ((continuous_apply k).comp (continuous_apply r : Continuous fun M : Matrix n n ℝ ↦ M r)).comp
      (continuous_exp_smul_step A)
  have hc : Continuous fun s : ℝ ↦ NormedSpace.exp ((s - (p : ℝ) * τ) • A) i k *
      NormedSpace.exp ((s - (r : ℝ) * τ) • A) j k :=
    ((hce i).comp (continuous_id.sub continuous_const)).mul
      ((hce j).comp (continuous_id.sub continuous_const))
  have hci := hc.intervalIntegrable (μ := volume) a b
  exact ⟨hci.1.indicator measurableSet_Ici, hci.2.indicator measurableSet_Ici⟩

private lemma integral_contStep_cross (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ) (N : ℕ) {τ : ℝ}
    (u : ℝ) {T : ℝ} (hτ : 0 < τ) (hT : (N : ℝ) * τ ≤ T) (i j : n) :
    ∫ t in (0 : ℝ)..T, deriv (fun w : ℝ ↦ contImpulseTrainState A k x₀ N τ w t i) u *
      deriv (fun w : ℝ ↦ contImpulseTrainState A k x₀ N τ w t j) u = contStepQ A k N τ T i j := by
  let evalCLM : Matrix n n ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := (continuous_apply j).comp (continuous_apply i) }
  have hder : ∀ {q : ℕ} (_ : q ≤ N) {t : ℝ} (_ : (q : ℝ) * τ ≤ t)
      (_ : q < N → t < ((q + 1 : ℕ) : ℝ) * τ) (r : n),
      deriv (fun w : ℝ ↦ contImpulseTrainState A k x₀ N τ w t r) u = ∑ p ∈ Finset.range (q + 1),
        NormedSpace.exp ((t - (q : ℝ) * τ + (p : ℝ) * τ) • A) r k := by
    intro q hq t ht1 ht2 r; rw [deriv_contImpulseTrainState_input]
    have hsp : Finset.range (N + 1) = Finset.range (q + 1) ∪ Finset.Ico (q + 1) (N + 1) := by
      ext p; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdj : Disjoint (Finset.range (q + 1)) (Finset.Ico (q + 1) (N + 1)) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Finset.mem_range, Finset.mem_Ico] at hp1 hp2; omega
    have hz : ∑ p ∈ Finset.Ico (q + 1) (N + 1),
        (if (p : ℝ) * τ ≤ t then NormedSpace.exp ((t - (p : ℝ) * τ) • A) r k else 0) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        have hlt : q < N := by have := Finset.mem_Ico.mp hp; omega
        have h1 : ((q + 1 : ℕ) : ℝ) * τ ≤ (p : ℝ) * τ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_Ico.mp hp).1) hτ.le
        simp [show ¬ (p : ℝ) * τ ≤ t by linarith [ht2 hlt]]
    have hp0 : ∑ p ∈ Finset.range (q + 1),
        (if (p : ℝ) * τ ≤ t then NormedSpace.exp ((t - (p : ℝ) * τ) • A) r k else 0) =
        ∑ p ∈ Finset.range (q + 1), NormedSpace.exp ((t - (p : ℝ) * τ) • A) r k :=
      Finset.sum_congr rfl fun p hp ↦ ite_eq_left_iff.mpr fun hnot ↦ False.elim <| hnot <|
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hp))
          hτ.le).trans ht1
    rw [hsp, Finset.sum_union hdj, hz, add_zero, hp0]
    refine Finset.sum_bij (fun p _ ↦ q - p)
      (fun p hp ↦ by simp only [Finset.mem_range] at hp ⊢; omega)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by simp only [Finset.mem_range] at hp₁ hp₂; omega)
      (fun m hm ↦ ⟨q - m, Finset.mem_range.mpr (by simp only [Finset.mem_range] at hm; omega),
        by simp only [Finset.mem_range] at hm; omega⟩) (fun p hp ↦ ?_)
    have hpm : p ≤ q := Nat.le_of_lt_succ (Finset.mem_range.mp hp)
    change NormedSpace.exp ((t - (p : ℝ) * τ) • A) r k =
      NormedSpace.exp ((t - (q : ℝ) * τ + ((q - p : ℕ) : ℝ) * τ) • A) r k
    rw [Nat.cast_sub hpm,
      show t - (q : ℝ) * τ + ((q : ℝ) - (p : ℝ)) * τ = t - (p : ℝ) * τ by ring]
  have hphi : ∀ (θ : ℝ) (q : ℕ), ((contStepPhi A τ q)ᵀ * contGramian A k θ *
      contStepPhi A τ q) i j = ∫ s in (0 : ℝ)..θ,
        (∑ p ∈ Finset.range (q + 1), NormedSpace.exp ((s + (p : ℝ) * τ) • A) i k) *
          (∑ r ∈ Finset.range (q + 1), NormedSpace.exp ((s + (r : ℝ) * τ) • A) j k) := by
    intro θ q; let E := Matrix.vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k 1)
    let P := contStepPhi A τ q
    let F : ℝ → Matrix n n ℝ := fun s ↦ NormedSpace.exp (s • A) * E * NormedSpace.exp (s • Aᵀ)
    have hF : Continuous F :=
      ((continuous_exp_smul_step A).mul continuous_const).mul (continuous_exp_smul_step Aᵀ)
    let mulL : Matrix n n ℝ →L[ℝ] Matrix n n ℝ := (LinearMap.mulLeft ℝ Pᵀ).toContinuousLinearMap
    let mulR : Matrix n n ℝ →L[ℝ] Matrix n n ℝ := (LinearMap.mulRight ℝ P).toContinuousLinearMap
    have hL : IntervalIntegrable (fun s ↦ mulL (F s)) volume 0 θ :=
      (mulL.continuous.comp hF).intervalIntegrable 0 θ
    have hRL : IntervalIntegrable (fun s ↦ mulR (mulL (F s))) volume 0 θ :=
      (mulR.continuous.comp (mulL.continuous.comp hF)).intervalIntegrable 0 θ
    have hmat : Pᵀ * contGramian A k θ * P = ∫ s in (0 : ℝ)..θ, mulR (mulL (F s)) := by
      rw [contGramian_def]; change mulR (mulL (∫ s in (0 : ℝ)..θ, F s)) = _
      rw [← mulL.intervalIntegral_comp_comm (hF.intervalIntegrable 0 θ),
        ← mulR.intervalIntegral_comp_comm hL]
    change evalCLM (Pᵀ * contGramian A k θ * P) = _
    rw [hmat, ← evalCLM.intervalIntegral_comp_comm hRL]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    let M : Matrix n n ℝ := Pᵀ * NormedSpace.exp (s • A)
    have hM : M = ∑ p ∈ Finset.range (q + 1), NormedSpace.exp ((s + (p : ℝ) * τ) • A) := by
      simp only [M, P, transpose_contStepPhi, Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [← Matrix.exp_add_of_commute (((p : ℝ) * τ) • A) (s • A)
          (((Commute.refl A).smul_left _).smul_right _), ← add_smul, add_comm]
    have hMT : NormedSpace.exp (s • Aᵀ) * P = Mᵀ := by
      simp [M, Matrix.transpose_mul, ← Matrix.transpose_smul, Matrix.exp_transpose]
    change (Pᵀ * (NormedSpace.exp (s • A) * E * NormedSpace.exp (s • Aᵀ)) * P) i j = _
    rw [show Pᵀ * (NormedSpace.exp (s • A) * E * NormedSpace.exp (s • Aᵀ)) * P = M * E * Mᵀ by
      rw [← hMT]; simp only [M, Matrix.mul_assoc], entry_mul_vecMulVec_mul_transpose, hM]
    simp only [Matrix.sum_apply]
  have hsub : ∀ {q : ℕ} (hq : q ≤ N) {b : ℝ} (hb : (q : ℝ) * τ ≤ b)
      (hhi : q < N → b ≤ ((q + 1 : ℕ) : ℝ) * τ),
      ∫ t in ((q : ℝ) * τ)..b, deriv (fun w : ℝ ↦ contImpulseTrainState A k x₀ N τ w t i) u *
        deriv (fun w : ℝ ↦ contImpulseTrainState A k x₀ N τ w t j) u =
      ((contStepPhi A τ q)ᵀ * contGramian A k (b - (q : ℝ) * τ) * contStepPhi A τ q) i j := by
    intro q hq b hb hhi
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ b := by rw [ae_iff]; simp [measure_singleton]
    have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc ((q : ℝ) * τ) b →
        deriv (fun w : ℝ ↦ contImpulseTrainState A k x₀ N τ w t i) u *
          deriv (fun w : ℝ ↦ contImpulseTrainState A k x₀ N τ w t j) u =
        (∑ p ∈ Finset.range (q + 1), NormedSpace.exp ((t - (q : ℝ) * τ + (p : ℝ) * τ) • A) i k) *
          (∑ r ∈ Finset.range (q + 1),
            NormedSpace.exp ((t - (q : ℝ) * τ + (r : ℝ) * τ) • A) j k) := by
      filter_upwards [hne] with t ht_ne ht_mem; rw [Set.uIoc_of_le hb] at ht_mem
      have hlt := fun hqN ↦ lt_of_lt_of_le (lt_of_le_of_ne ht_mem.2 ht_ne) (hhi hqN)
      exact congrArg₂ (· * ·) (hder hq ht_mem.1.le hlt i) (hder hq ht_mem.1.le hlt j)
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_comp_sub_right
      (fun s : ℝ ↦ (∑ p ∈ Finset.range (q + 1), NormedSpace.exp ((s + (p : ℝ) * τ) • A) i k) *
        (∑ r ∈ Finset.range (q + 1), NormedSpace.exp ((s + (r : ℝ) * τ) • A) j k))
      ((q : ℝ) * τ), sub_self, hphi]
  have hf := fun a b : ℝ ↦
    intervalIntegrable_deriv_contImpulseTrainState_prod A k x₀ N τ u a b i j
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf 0 ((N : ℝ) * τ))
      (hf ((N : ℝ) * τ) T), show (0 : ℝ) = ((0 : ℕ) : ℝ) * τ by simp,
    ← intervalIntegral.sum_integral_adjacent_intervals (a := fun q : ℕ ↦ (q : ℝ) * τ)
      fun q _ ↦ hf ((q : ℝ) * τ) (((q + 1 : ℕ) : ℝ) * τ),
    hsub le_rfl hT (fun h ↦ (lt_irrefl N h).elim), contStepQ_def, Matrix.add_apply,
    Matrix.sum_apply]
  congr 1; refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hle : (q : ℝ) * τ ≤ ((q + 1 : ℕ) : ℝ) * τ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ q) hτ.le
  rw [hsub (Finset.mem_range.mp hq).le hle (fun _ ↦ le_rfl),
    show ((q + 1 : ℕ) : ℝ) * τ - (q : ℝ) * τ = τ by push_cast; ring]

/-- Continuous-time first-order impulse-train state effect over $[0, T]$ ($0 < \tau$,
$N \tau \le T$). -/
theorem integral_sq_deriv_contImpulseTrainState (A : Matrix n n ℝ) (k : n) (x₀ : n → ℝ)
    (N : ℕ) {τ : ℝ} (u : ℝ) {T : ℝ} (hτ : 0 < τ) (hT : (N : ℝ) * τ ≤ T) (i : n) :
    ∫ t in (0 : ℝ)..T, (deriv (fun w : ℝ ↦ contImpulseTrainState A k x₀ N τ w t i) u) ^ 2 =
      Pi.single i (1 : ℝ) ⬝ᵥ (contStepQ A k N τ T *ᵥ Pi.single i 1) := by
  have h := integral_contStep_cross A k x₀ N u hτ hT i i
  rw [single_one_dotProduct, Matrix.mulVec_single_one, Matrix.col_apply]
  simpa only [sq] using (h : _ = contStepQ A k N τ T i i)

/-- Continuous-time first-order impulse-train edge-flow effect over $[0, T]$ ($0 < \tau$,
$N \tau \le T$). -/
theorem integral_sq_deriv_contImpulseTrainFlow (A : Matrix n n ℝ) (α : ℝ) (i j k : n)
    (x₀ : n → ℝ) (N : ℕ) {τ : ℝ} (u : ℝ) {T : ℝ} (hτ : 0 < τ) (hT : (N : ℝ) * τ ≤ T) :
    ∫ t in (0 : ℝ)..T, (deriv (fun w : ℝ ↦ contImpulseTrainFlow A α i j k x₀ N τ w t) u) ^ 2 =
      α ^ 2 * ((Pi.single i (1 : ℝ) - Pi.single j 1) ⬝ᵥ
        (contStepQ A k N τ T *ᵥ (Pi.single i (1 : ℝ) - Pi.single j 1))) := by
  have hi := intervalIntegrable_deriv_contImpulseTrainState_prod A k x₀ N τ u 0 T i i
  have hj := intervalIntegrable_deriv_contImpulseTrainState_prod A k x₀ N τ u 0 T j j
  have hij :=
    (intervalIntegrable_deriv_contImpulseTrainState_prod A k x₀ N τ u 0 T i j).const_mul 2
  simp_rw [deriv_contImpulseTrainFlow_input, sq_alpha_sub]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hi.add hj) hij,
    intervalIntegral.integral_add hi hj, intervalIntegral.integral_const_mul,
    integral_contStep_cross A k x₀ N u hτ hT i i, integral_contStep_cross A k x₀ N u hτ hT j j,
    integral_contStep_cross A k x₀ N u hτ hT i j,
    edge_vec_symm_quadratic_form (isSymm_contStepQ A k N τ T)]

/-! ### Remark 7: Relative first-order effects for impulse-train (step) inputs -/

/-- Discrete-time relative first-order impulse-train edge-flow effect ($\overline{F}_{ij} \ne 0$,
$1 \le N \le T$). -/
theorem rel_sum_sq_deriv_discImpulseTrainFlow (A : Matrix n n ℝ) (α Fbar : ℝ) (hFbar : Fbar ≠ 0)
    (i j k : n) (x₀ : n → ℝ) (N : ℕ) (u : ℝ) {T : ℕ} (hN : 1 ≤ N) (hNT : N ≤ T) :
    ∑ t ∈ Finset.Icc 1 T,
        (1 / Fbar ^ 2) * (deriv (fun w : ℝ ↦ discImpulseTrainFlow A α i j k x₀ N w t) u) ^ 2 =
      (α ^ 2 / Fbar ^ 2) * ((Pi.single i (1 : ℝ) - Pi.single j 1) ⬝ᵥ
        (discStepQ A k N T *ᵥ (Pi.single i (1 : ℝ) - Pi.single j 1))) := by
  rw [← Finset.mul_sum, sum_sq_deriv_discImpulseTrainFlow A α i j k x₀ N u hN hNT]
  field_simp [pow_ne_zero 2 hFbar]

/-- Continuous-time relative first-order impulse-train edge-flow effect
($\overline{F}_{ij} \ne 0$, $0 < \tau$, $N \tau \le T$). -/
theorem rel_integral_sq_deriv_contImpulseTrainFlow (A : Matrix n n ℝ) (α Fbar : ℝ)
    (hFbar : Fbar ≠ 0) (i j k : n) (x₀ : n → ℝ) (N : ℕ) {τ : ℝ} (u : ℝ) {T : ℝ} (hτ : 0 < τ)
    (hT : (N : ℝ) * τ ≤ T) :
    (1 / Fbar ^ 2) * ∫ t in (0 : ℝ)..T,
        (deriv (fun w : ℝ ↦ contImpulseTrainFlow A α i j k x₀ N τ w t) u) ^ 2 =
      (α ^ 2 / Fbar ^ 2) * ((Pi.single i (1 : ℝ) - Pi.single j 1) ⬝ᵥ
        (contStepQ A k N τ T *ᵥ (Pi.single i (1 : ℝ) - Pi.single j 1))) := by
  rw [integral_sq_deriv_contImpulseTrainFlow A α i j k x₀ N u hτ hT]
  field_simp [pow_ne_zero 2 hFbar]

/-! ### Section III-C: Vulnerability Matrices, Nodal Influence, and Edge Vulnerability -/

/-- Continuous-time impulse Vulnerability Matrix $\gamma \in \mathbb{R}^{n \times n_e}$. -/
noncomputable def contImpulseVulnerabilityMatrix (A : Matrix n n ℝ) (edges : e → n × n)
    (α : e → ℝ) (x₀ : n → ℝ) (u T : ℝ) : Matrix n e ℝ :=
  Matrix.of fun k l ↦ ∫ t in (0 : ℝ)..T,
    (deriv (fun w : ℝ ↦ contImpulseFlow A (α l) (edges l).1 (edges l).2 k x₀ w t) u) ^ 2

/-- Definitional unfolding of `contImpulseVulnerabilityMatrix`. -/
theorem contImpulseVulnerabilityMatrix_def (A : Matrix n n ℝ) (edges : e → n × n)
    (α : e → ℝ) (x₀ : n → ℝ) (u T : ℝ) :
    contImpulseVulnerabilityMatrix A edges α x₀ u T = Matrix.of fun k l ↦ ∫ t in (0 : ℝ)..T,
      (deriv (fun w : ℝ ↦
        contImpulseFlow A (α l) (edges l).1 (edges l).2 k x₀ w t) u) ^ 2 := by rfl

/-- Gramian evaluation of `contImpulseVulnerabilityMatrix` entrywise. -/
theorem contImpulseVulnerabilityMatrix_apply (A : Matrix n n ℝ) (edges : e → n × n)
    (α : e → ℝ) (x₀ : n → ℝ) (u T : ℝ) (k : n) (l : e) :
    contImpulseVulnerabilityMatrix A edges α x₀ u T k l =
      (α l) ^ 2 * (contGramian A k T (edges l).1 (edges l).1 +
        contGramian A k T (edges l).2 (edges l).2 -
        2 * contGramian A k T (edges l).1 (edges l).2) :=
  integral_sq_deriv_contImpulseFlow A (α l) (edges l).1 (edges l).2 k x₀ u T

/-- Discrete-time impulse Vulnerability Matrix $\gamma \in \mathbb{R}^{n \times n_e}$. -/
noncomputable def discImpulseVulnerabilityMatrix (A : Matrix n n ℝ) (edges : e → n × n)
    (α : e → ℝ) (x₀ : n → ℝ) (u : ℝ) (T : ℕ) : Matrix n e ℝ :=
  Matrix.of fun k l ↦ ∑ t ∈ Finset.Icc 0 T,
    (deriv (fun w : ℝ ↦ discImpulseFlow A (α l) (edges l).1 (edges l).2 k x₀ w t) u) ^ 2

/-- Definitional unfolding of `discImpulseVulnerabilityMatrix`. -/
theorem discImpulseVulnerabilityMatrix_def (A : Matrix n n ℝ) (edges : e → n × n)
    (α : e → ℝ) (x₀ : n → ℝ) (u : ℝ) (T : ℕ) :
    discImpulseVulnerabilityMatrix A edges α x₀ u T = Matrix.of fun k l ↦ ∑ t ∈ Finset.Icc 0 T,
      (deriv (fun w : ℝ ↦
        discImpulseFlow A (α l) (edges l).1 (edges l).2 k x₀ w t) u) ^ 2 := by rfl

/-- Gramian evaluation of `discImpulseVulnerabilityMatrix` entrywise. -/
theorem discImpulseVulnerabilityMatrix_apply (A : Matrix n n ℝ) (edges : e → n × n)
    (α : e → ℝ) (x₀ : n → ℝ) (u : ℝ) (T : ℕ) (k : n) (l : e) :
    discImpulseVulnerabilityMatrix A edges α x₀ u T k l =
      (α l) ^ 2 * (discGramian A k T (edges l).1 (edges l).1 +
        discGramian A k T (edges l).2 (edges l).2 -
        2 * discGramian A k T (edges l).1 (edges l).2) :=
  sum_sq_deriv_discImpulseFlow A (α l) (edges l).1 (edges l).2 k x₀ u T

/-- Discrete-time impulse-train (step) Vulnerability Matrix. -/
noncomputable def discStepVulnerabilityMatrix (A : Matrix n n ℝ) (edges : e → n × n)
    (α : e → ℝ) (x₀ : n → ℝ) (N : ℕ) (u : ℝ) (T : ℕ) : Matrix n e ℝ :=
  Matrix.of fun k l ↦ ∑ t ∈ Finset.Icc 1 T,
    (deriv (fun w : ℝ ↦ discImpulseTrainFlow A (α l) (edges l).1 (edges l).2 k x₀ N w t) u) ^ 2

/-- Definitional unfolding of `discStepVulnerabilityMatrix`. -/
theorem discStepVulnerabilityMatrix_def (A : Matrix n n ℝ) (edges : e → n × n)
    (α : e → ℝ) (x₀ : n → ℝ) (N : ℕ) (u : ℝ) (T : ℕ) :
    discStepVulnerabilityMatrix A edges α x₀ N u T = Matrix.of fun k l ↦ ∑ t ∈ Finset.Icc 1 T,
      (deriv (fun w : ℝ ↦
        discImpulseTrainFlow A (α l) (edges l).1 (edges l).2 k x₀ N w t) u) ^ 2 := by rfl

/-- Gramian evaluation of `discStepVulnerabilityMatrix` entrywise ($1 \le N \le T$). -/
theorem discStepVulnerabilityMatrix_apply (A : Matrix n n ℝ) (edges : e → n × n)
    (α : e → ℝ) (x₀ : n → ℝ) (N : ℕ) (u : ℝ) {T : ℕ} (hN : 1 ≤ N) (hNT : N ≤ T)
    (k : n) (l : e) :
    discStepVulnerabilityMatrix A edges α x₀ N u T k l =
      (α l) ^ 2 * ((Pi.single (edges l).1 (1 : ℝ) - Pi.single (edges l).2 1) ⬝ᵥ
        (discStepQ A k N T *ᵥ (Pi.single (edges l).1 (1 : ℝ) - Pi.single (edges l).2 1))) :=
  sum_sq_deriv_discImpulseTrainFlow A (α l) (edges l).1 (edges l).2 k x₀ N u hN hNT

/-- Continuous-time impulse-train (step) Vulnerability Matrix. -/
noncomputable def contStepVulnerabilityMatrix (A : Matrix n n ℝ) (edges : e → n × n)
    (α : e → ℝ) (x₀ : n → ℝ) (N : ℕ) (τ u T : ℝ) : Matrix n e ℝ :=
  Matrix.of fun k l ↦ ∫ t in (0 : ℝ)..T,
    (deriv (fun w : ℝ ↦ contImpulseTrainFlow A (α l) (edges l).1 (edges l).2 k x₀ N τ w t) u) ^ 2

/-- Definitional unfolding of `contStepVulnerabilityMatrix`. -/
theorem contStepVulnerabilityMatrix_def (A : Matrix n n ℝ) (edges : e → n × n)
    (α : e → ℝ) (x₀ : n → ℝ) (N : ℕ) (τ u T : ℝ) :
    contStepVulnerabilityMatrix A edges α x₀ N τ u T = Matrix.of fun k l ↦ ∫ t in (0 : ℝ)..T,
      (deriv (fun w : ℝ ↦
        contImpulseTrainFlow A (α l) (edges l).1 (edges l).2 k x₀ N τ w t) u) ^ 2 := by rfl

/-- Gramian evaluation of `contStepVulnerabilityMatrix` entrywise ($0 < \tau$, $N \tau \le T$). -/
theorem contStepVulnerabilityMatrix_apply (A : Matrix n n ℝ) (edges : e → n × n)
    (α : e → ℝ) (x₀ : n → ℝ) (N : ℕ) {τ : ℝ} (u : ℝ) {T : ℝ} (hτ : 0 < τ)
    (hT : (N : ℝ) * τ ≤ T) (k : n) (l : e) :
    contStepVulnerabilityMatrix A edges α x₀ N τ u T k l =
      (α l) ^ 2 * ((Pi.single (edges l).1 (1 : ℝ) - Pi.single (edges l).2 1) ⬝ᵥ
        (contStepQ A k N τ T *ᵥ (Pi.single (edges l).1 (1 : ℝ) - Pi.single (edges l).2 1))) :=
  integral_sq_deriv_contImpulseTrainFlow A (α l) (edges l).1 (edges l).2 k x₀ N u hτ hT

end FintypeNode

/-- Counterexample refuting `discStepQPaperPrinted` on a 2-node directed line ($a_{10} = 1$,
$N = 3$, $T = 4$, $k = 0$, $i = 0$): exact $= 4$, printed $= 5$. -/
theorem thm_step_discrete_paper_formula_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (N T : ℕ) (k i : Fin 2),
      A 0 0 = 0 ∧ A 1 1 = 0 ∧ A 0 1 = 0 ∧ 0 < A 1 0 ∧ 2 ≤ N ∧ N ≤ T ∧
        ∑ t ∈ Finset.Icc 1 T,
            (deriv (fun w : ℝ ↦ discImpulseTrainState A k 0 N w t i) 1) ^ 2 ≠
          Pi.single i (1 : ℝ) ⬝ᵥ (discStepQPaperPrinted A k N T *ᵥ Pi.single i 1) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun r c ↦ if r = 1 ∧ c = 0 then 1 else 0
  refine ⟨A, 3, 4, 0, 0, by simp [A], by simp [A], by simp [A], by norm_num [A],
    by decide, by decide, ?_⟩
  have hA : ∀ p : ℕ, 1 ≤ p → ∀ x : Fin 2, (A ^ p) 0 x = 0 := fun p hp x ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
    rw [add_comm, pow_add, pow_one, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun y _ ↦ by fin_cases y <;> simp [A]
  have hG : ∀ θ : ℕ, 1 ≤ θ → discGramian A 0 θ 0 0 = 1 := fun θ hθ ↦ by
    rw [discGramian_apply]; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hθ
    rw [Finset.sum_range_succ', pow_zero, Matrix.one_apply_eq,
      Finset.sum_eq_zero fun p _ ↦ by rw [hA (p + 1) (Nat.succ_pos p) 0, zero_mul]]; norm_num
  have hS0 : ∀ x : Fin 2, (∑ p ∈ Finset.range 4, A ^ p) 0 x = if x = 0 then 1 else 0 := fun x ↦ by
    rw [Matrix.sum_apply, Finset.sum_range_succ', pow_zero, Matrix.one_apply,
      Finset.sum_eq_zero fun p _ ↦ hA (p + 1) (Nat.succ_pos p) x, zero_add]; fin_cases x <;> rfl
  have hSq : ∀ θ : ℕ, 1 ≤ θ → ((∑ p ∈ Finset.range 4, A ^ p) * discGramian A 0 θ *
      (∑ p ∈ Finset.range 4, A ^ p)ᵀ) 0 0 = 1 := fun θ hθ ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hS0]; simp [hG θ hθ]
  have hPl : ∀ d : ℕ, 1 ≤ d → ∀ M : Matrix (Fin 2) (Fin 2) ℝ, (A ^ d * M) 0 0 = 0 :=
    fun d hd M ↦ by
      rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun x _ ↦ by rw [hA d hd x, zero_mul]
  have hPr : ∀ d : ℕ, 1 ≤ d → ∀ M : Matrix (Fin 2) (Fin 2) ℝ, (M * (A ^ d)ᵀ) 0 0 = 0 :=
    fun d hd M ↦ by
      rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun x _ ↦ by
        rw [Matrix.transpose_apply, hA d hd x, mul_zero]
  have hLHS : ∑ t ∈ Finset.Icc 1 4,
      (deriv (fun w : ℝ ↦ discImpulseTrainState A 0 0 3 w t 0) 1) ^ 2 = 4 := by
    rw [sum_sq_deriv_discImpulseTrainState A 0 0 3 1 (by decide) (by decide) 0,
      single_one_dotProduct, Matrix.mulVec_single_one]
    change discStepQ A 0 3 4 0 0 = 4
    rw [discStepQ_def, Matrix.add_apply, Matrix.add_apply, show 4 - 3 = 1 by rfl, hSq 1 le_rfl]
    simp only [Matrix.sum_apply, Finset.sum_Icc_succ_top (by decide : 1 ≤ 3),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.sum_Icc_succ_top (by decide : 2 ≤ 3),
      Finset.Icc_self, Finset.sum_singleton, show 2 - 1 = 1 by rfl, show 3 - 1 = 2 by rfl,
      Matrix.add_apply, hG 1 le_rfl, hG 2 (by decide), hG 3 (by decide), hPl 1 le_rfl,
      hPr 1 le_rfl, hPl 2 (by decide), hPr 2 (by decide)]; norm_num
  have hRHS : Pi.single (0 : Fin 2) (1 : ℝ) ⬝ᵥ
      (discStepQPaperPrinted A 0 3 4 *ᵥ Pi.single 0 1) = 5 := by
    rw [single_one_dotProduct, Matrix.mulVec_single_one]
    change discStepQPaperPrinted A 0 3 4 0 0 = 5
    rw [discStepQPaperPrinted_def, Matrix.add_apply, Matrix.add_apply, show 4 - 3 + 1 = 2 by rfl,
      hSq 2 (by decide)]
    simp only [Matrix.sum_apply, Finset.sum_Icc_succ_top (by decide : 2 ≤ 3),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
      show 2 - 1 = 1 by rfl, show 3 - 1 = 2 by rfl, Matrix.add_apply, hG 1 le_rfl,
      hG 2 (by decide), hG 3 (by decide), hPl 1 le_rfl, hPr 1 le_rfl, hPl 2 (by decide),
      hPr 2 (by decide)]; norm_num
  rw [hLHS, hRHS]; norm_num

/-- Vulnerability influence $\nu_k = \sum_{l} \gamma_{kl}$ of node $k$. -/
def vulnerabilityInfluence [Fintype e] (γ : Matrix n e ℝ) (k : n) : ℝ := ∑ l : e, γ k l

/-- Definitional unfolding of `vulnerabilityInfluence`. -/
theorem vulnerabilityInfluence_def [Fintype e] (γ : Matrix n e ℝ) (k : n) :
    vulnerabilityInfluence γ k = ∑ l : e, γ k l := by rfl

/-- Gramian formula for `vulnerabilityInfluence` under continuous-time impulse inputs. -/
theorem vulnerabilityInfluence_contImpulse [Fintype n] [DecidableEq n] [Fintype e]
    (A : Matrix n n ℝ) (edges : e → n × n) (α : e → ℝ) (x₀ : n → ℝ) (u T : ℝ) (k : n) :
    vulnerabilityInfluence (contImpulseVulnerabilityMatrix A edges α x₀ u T) k =
      ∑ l : e, (α l) ^ 2 * (contGramian A k T (edges l).1 (edges l).1 +
        contGramian A k T (edges l).2 (edges l).2 -
        2 * contGramian A k T (edges l).1 (edges l).2) := by
  simp only [vulnerabilityInfluence_def, contImpulseVulnerabilityMatrix_apply]

/-- Gramian formula for `vulnerabilityInfluence` under discrete-time impulse inputs. -/
theorem vulnerabilityInfluence_discImpulse [Fintype n] [DecidableEq n] [Fintype e]
    (A : Matrix n n ℝ) (edges : e → n × n) (α : e → ℝ) (x₀ : n → ℝ) (u : ℝ) (T : ℕ) (k : n) :
    vulnerabilityInfluence (discImpulseVulnerabilityMatrix A edges α x₀ u T) k =
      ∑ l : e, (α l) ^ 2 * (discGramian A k T (edges l).1 (edges l).1 +
        discGramian A k T (edges l).2 (edges l).2 -
        2 * discGramian A k T (edges l).1 (edges l).2) := by
  simp only [vulnerabilityInfluence_def, discImpulseVulnerabilityMatrix_apply]

/-- Gramian formula for `vulnerabilityInfluence` under discrete-time step inputs. -/
theorem vulnerabilityInfluence_discStep [Fintype n] [DecidableEq n] [Fintype e]
    (A : Matrix n n ℝ) (edges : e → n × n) (α : e → ℝ) (x₀ : n → ℝ) (N : ℕ) (u : ℝ)
    {T : ℕ} (hN : 1 ≤ N) (hNT : N ≤ T) (k : n) :
    vulnerabilityInfluence (discStepVulnerabilityMatrix A edges α x₀ N u T) k =
      ∑ l : e, (α l) ^ 2 * ((Pi.single (edges l).1 (1 : ℝ) - Pi.single (edges l).2 1) ⬝ᵥ
        (discStepQ A k N T *ᵥ (Pi.single (edges l).1 (1 : ℝ) - Pi.single (edges l).2 1))) := by
  simp only [vulnerabilityInfluence_def, discStepVulnerabilityMatrix_apply _ _ _ _ _ _ hN hNT]

/-- Gramian formula for `vulnerabilityInfluence` under continuous-time step inputs. -/
theorem vulnerabilityInfluence_contStep [Fintype n] [DecidableEq n] [Fintype e]
    (A : Matrix n n ℝ) (edges : e → n × n) (α : e → ℝ) (x₀ : n → ℝ) (N : ℕ) {τ : ℝ}
    (u : ℝ) {T : ℝ} (hτ : 0 < τ) (hT : (N : ℝ) * τ ≤ T) (k : n) :
    vulnerabilityInfluence (contStepVulnerabilityMatrix A edges α x₀ N τ u T) k =
      ∑ l : e, (α l) ^ 2 * ((Pi.single (edges l).1 (1 : ℝ) - Pi.single (edges l).2 1) ⬝ᵥ
        (contStepQ A k N τ T *ᵥ (Pi.single (edges l).1 (1 : ℝ) - Pi.single (edges l).2 1))) := by
  simp only [vulnerabilityInfluence_def, contStepVulnerabilityMatrix_apply _ _ _ _ _ _ hτ hT]

/-- Edge vulnerability $\sum_k \gamma_{kl}$ of edge $l$ across all nodal attacks. -/
def edgeVulnerability [Fintype n] (γ : Matrix n e ℝ) (l : e) : ℝ := ∑ k : n, γ k l

/-- Definitional unfolding of `edgeVulnerability`. -/
theorem edgeVulnerability_def [Fintype n] (γ : Matrix n e ℝ) (l : e) :
    edgeVulnerability γ l = ∑ k : n, γ k l := by rfl

/-- Relative Vulnerability Matrix $\gamma^{\mathrm{rel}}_{kl} = \gamma_{kl} /
\overline{F}_l^2$. -/
noncomputable def relativeVulnerabilityMatrix (γ : Matrix n e ℝ) (Fbar : e → ℝ) :
    Matrix n e ℝ := Matrix.of fun k l ↦ γ k l / (Fbar l) ^ 2

/-- Definitional unfolding of `relativeVulnerabilityMatrix`. -/
theorem relativeVulnerabilityMatrix_def (γ : Matrix n e ℝ) (Fbar : e → ℝ) :
    relativeVulnerabilityMatrix γ Fbar = Matrix.of fun k l ↦ γ k l / (Fbar l) ^ 2 := by rfl

/-- Column normalization evaluation of `relativeVulnerabilityMatrix`. -/
@[simp] theorem relativeVulnerabilityMatrix_apply (γ : Matrix n e ℝ) (Fbar : e → ℝ) (k : n)
    (l : e) : relativeVulnerabilityMatrix γ Fbar k l = γ k l / (Fbar l) ^ 2 := by rfl

/-! ### Section V: Vulnerability Ranking Algorithms 1–2 and Effectiveness $\kappa$ -/

section DecidableNode
variable [DecidableEq n]

/-- Top-$N_s$ nodes selected by stable descending `List.mergeSort` of `nodes` by `score`. -/
noncomputable def topRankedNodes (nodes : List n) (score : n → ℝ) (Ns : ℕ) : Finset n :=
  ((nodes.mergeSort (fun a b ↦ @decide (score b ≤ score a) (Classical.propDecidable _))).take
    Ns).toFinset

/-- Definitional unfolding of `topRankedNodes`. -/
theorem topRankedNodes_def (nodes : List n) (score : n → ℝ) (Ns : ℕ) :
    topRankedNodes nodes score Ns =
      ((nodes.mergeSort (fun a b ↦ @decide (score b ≤ score a) (Classical.propDecidable _))).take
        Ns).toFinset := by rfl

/-- Cardinality of `topRankedNodes` is at most $N_s$. -/
theorem topRankedNodes_card_le (nodes : List n) (score : n → ℝ) (Ns : ℕ) :
    (topRankedNodes nodes score Ns).card ≤ Ns := by
  rw [topRankedNodes_def]; exact le_trans (List.toFinset_card_le _) (List.length_take_le _ _)

/-- Cardinality of `topRankedNodes` equals $N_s$ when `nodes.Nodup` and $N_s \le |nodes|$. -/
theorem topRankedNodes_card_eq {nodes : List n} (hdup : nodes.Nodup) (score : n → ℝ)
    {Ns : ℕ} (hNs : Ns ≤ nodes.length) : (topRankedNodes nodes score Ns).card = Ns := by
  rw [topRankedNodes_def]
  have hnodup := (List.mergeSort_perm nodes
    (fun a b ↦ @decide (score b ≤ score a) (Classical.propDecidable _))).nodup_iff.mpr hdup
  rw [List.toFinset_card_of_nodup (hnodup.sublist (List.take_sublist _ _)), List.length_take,
    List.length_mergeSort, Nat.min_eq_left hNs]

/-- Every node in `topRankedNodes` scores at least as high as any unselected node in `nodes`. -/
theorem score_le_of_mem_topRankedNodes {nodes : List n} (score : n → ℝ) (Ns : ℕ) {a b : n}
    (ha : a ∈ topRankedNodes nodes score Ns) (hb : b ∈ nodes)
    (hb_not : b ∉ topRankedNodes nodes score Ns) : score b ≤ score a := by
  set cmp : n → n → Bool := fun x y ↦ @decide (score y ≤ score x) (Classical.propDecidable _)
  set sorted := nodes.mergeSort cmp
  have hpair : sorted.Pairwise (fun x y ↦ cmp x y = true) := by
    refine List.pairwise_mergeSort (fun x y z hxy hyz ↦ ?_) (fun x y ↦ ?_) nodes
    · simp only [cmp, decide_eq_true_eq] at hxy hyz ⊢; exact hyz.trans hxy
    · by_cases h : score y ≤ score x <;>
        simp [cmp, h, (le_total (score x) (score y)).resolve_right]
  have hsplit : sorted = sorted.take Ns ++ sorted.drop Ns :=
    (List.take_append_drop Ns sorted).symm
  rw [hsplit, List.pairwise_append] at hpair
  rw [topRankedNodes_def, List.mem_toFinset] at ha hb_not
  have hb_drop : b ∈ sorted.drop Ns :=
    ((List.mem_append.mp (hsplit ▸ List.mem_mergeSort.mpr hb))).resolve_left hb_not
  simpa only [cmp, decide_eq_true_eq] using hpair.2.2 a ha b hb_drop

/-- Positive scalar scaling leaves `topRankedNodes` identical without assuming distinct scores. -/
theorem topRankedNodes_smul_pos (nodes : List n) (score : n → ℝ) (Ns : ℕ) {c : ℝ} (hc : 0 < c) :
    topRankedNodes nodes (fun k ↦ c * score k) Ns = topRankedNodes nodes score Ns := by
  have hle : (fun a b : n ↦ @decide (c * score b ≤ c * score a) (Classical.propDecidable _)) =
      fun a b : n ↦ @decide (score b ≤ score a) (Classical.propDecidable _) := by
    funext a b; by_cases h : score b ≤ score a <;> simp [h, mul_le_mul_iff_right₀ hc]
  rw [topRankedNodes_def, topRankedNodes_def, hle]

/-- Algorithm 1: top-$N_s$ influential node set $\mathcal{V}_s$. -/
noncomputable def topInfluentialNodes [Fintype e] (nodes : List n) (γ : Matrix n e ℝ) (Ns : ℕ) :
    Finset n := topRankedNodes nodes (vulnerabilityInfluence γ) Ns

/-- Definitional unfolding of `topInfluentialNodes`. -/
theorem topInfluentialNodes_def [Fintype e] (nodes : List n) (γ : Matrix n e ℝ) (Ns : ℕ) :
    topInfluentialNodes nodes γ Ns = topRankedNodes nodes (vulnerabilityInfluence γ) Ns := by rfl

/-- Algorithm 2: top-$N_s$ performance-ranked node set. -/
noncomputable def topPerformanceNodes (nodes : List n) (metric : n → ℝ) (Ns : ℕ) : Finset n :=
  topRankedNodes nodes metric Ns

/-- Definitional unfolding of `topPerformanceNodes`. -/
theorem topPerformanceNodes_def (nodes : List n) (metric : n → ℝ) (Ns : ℕ) :
    topPerformanceNodes nodes metric Ns = topRankedNodes nodes metric Ns := by rfl

/-- Effectiveness metric $\kappa = |\mathcal{V}_s \cap \mathcal{V}_f| / N_s$. -/
noncomputable def effectivenessKappa (Vs Vf : Finset n) (Ns : ℕ) : ℝ :=
  ((Vs ∩ Vf).card : ℝ) / (Ns : ℝ)

/-- Definitional unfolding of `effectivenessKappa`. -/
theorem effectivenessKappa_def (Vs Vf : Finset n) (Ns : ℕ) :
    effectivenessKappa Vs Vf Ns = ((Vs ∩ Vf).card : ℝ) / (Ns : ℝ) := by rfl

/-- Nonnegativity of `effectivenessKappa`. -/
theorem effectivenessKappa_nonneg (Vs Vf : Finset n) (Ns : ℕ) :
    0 ≤ effectivenessKappa Vs Vf Ns := by rw [effectivenessKappa_def]; positivity

/-- Upper bound $\kappa \le 1$ when either set has cardinality at most $N_s$ and $0 < N_s$. -/
theorem effectivenessKappa_le_one {Vs Vf : Finset n} {Ns : ℕ} (hNs : 0 < Ns)
    (hcard : Vs.card ≤ Ns ∨ Vf.card ≤ Ns) : effectivenessKappa Vs Vf Ns ≤ 1 := by
  rw [effectivenessKappa_def]
  have hle : ((Vs ∩ Vf).card : ℝ) ≤ (Ns : ℝ) := by
    exact_mod_cast hcard.elim (fun h ↦ (Finset.card_le_card Finset.inter_subset_left).trans h)
      (fun h ↦ (Finset.card_le_card Finset.inter_subset_right).trans h)
  exact (div_le_one (by exact_mod_cast hNs)).mpr hle

private lemma effectivenessKappa_eq_one_of_eq [Fintype n] {nodes : List n} (hdup : nodes.Nodup)
    (hcov : ∀ k : n, k ∈ nodes) (score metric : n → ℝ) {c : ℝ} (hc : 0 < c)
    (hsm : metric = fun k ↦ c * score k) {Ns : ℕ} (hNs_pos : 0 < Ns)
    (hNs_le : Ns ≤ Fintype.card n) : effectivenessKappa (topRankedNodes nodes score Ns)
      (topRankedNodes nodes metric Ns) Ns = 1 := by
  have hVf := hsm ▸ topRankedNodes_smul_pos nodes score Ns hc
  have hlen : nodes.length = Fintype.card n := by
    rw [← List.toFinset_card_of_nodup hdup]; congr 1
    exact Finset.eq_univ_iff_forall.mpr fun k ↦ List.mem_toFinset.mpr (hcov k)
  rw [effectivenessKappa_def, hVf, Finset.inter_self,
    topRankedNodes_card_eq hdup _ (hlen ▸ hNs_le)]
  exact div_self (Nat.cast_ne_zero.mpr hNs_pos.ne')

/-- Effectiveness $\kappa = 1$ between Algorithms 1 and 2 under continuous-time $\mathcal{J}_2^f$
impulse output ($x_0 = 0$, $u \ne 0$, $0 < N_s \le |n|$). -/
theorem effectivenessKappa_J2_eq_one [Fintype n] [Fintype e] (nodes : List n) (hdup : nodes.Nodup)
    (hcov : ∀ k : n, k ∈ nodes) (A : Matrix n n ℝ) (edges : e → n × n) (α : e → ℝ)
    (x₀ : n → ℝ) (u_vm u : ℝ) (hu : u ≠ 0) (T : ℝ)
    {Ns : ℕ} (hNs_pos : 0 < Ns) (hNs_le : Ns ≤ Fintype.card n) :
    let γ := contImpulseVulnerabilityMatrix A edges α x₀ u_vm T
    let Vs := topInfluentialNodes nodes γ Ns
    let Vf := topPerformanceNodes nodes
      (fun k ↦ contFiniteJ2 (fun t ↦ edgeFlowVec edges α (contImpulseState A k 0 u t)) T) Ns
    effectivenessKappa Vs Vf Ns = 1 :=
  effectivenessKappa_eq_one_of_eq hdup hcov _ _ (sq_pos_of_ne_zero hu)
    (funext fun k ↦ by rw [cont_J2_vec_impulse_eq, vulnerabilityInfluence_contImpulse])
    hNs_pos hNs_le

/-- Effectiveness $\kappa = 1$ between Algorithms 1 and 2 under discrete-time $\mathcal{J}_2^f$
impulse output ($x_0 = 0$, $u \ne 0$, $0 < N_s \le |n|$). -/
theorem effectivenessKappa_disc_J2_eq_one [Fintype n] [Fintype e] (nodes : List n)
    (hdup : nodes.Nodup) (hcov : ∀ k : n, k ∈ nodes) (A : Matrix n n ℝ) (edges : e → n × n)
    (α : e → ℝ) (x₀ : n → ℝ) (u_vm u : ℝ) (hu : u ≠ 0) (T : ℕ)
    {Ns : ℕ} (hNs_pos : 0 < Ns) (hNs_le : Ns ≤ Fintype.card n) :
    let γ := discImpulseVulnerabilityMatrix A edges α x₀ u_vm T
    let Vs := topInfluentialNodes nodes γ Ns
    let Vf := topPerformanceNodes nodes
      (fun k ↦ discFiniteJ2 (fun t ↦ edgeFlowVec edges α (discImpulseState A k 0 u t)) T) Ns
    effectivenessKappa Vs Vf Ns = 1 :=
  effectivenessKappa_eq_one_of_eq hdup hcov _ _ (sq_pos_of_ne_zero hu)
    (funext fun k ↦ by rw [disc_J2_vec_impulse_eq, vulnerabilityInfluence_discImpulse])
    hNs_pos hNs_le

end DecidableNode

/-! ### Intended-domain non-vacuity sanity check -/

/-- Intended-domain non-vacuity witness on a 3-node directed line network ($0 \to 1 \to 2$):
verifies Schur stability, nonzero steady-state flows, Lyapunov equation, and exact impulse and
step Vulnerability Matrices and nodal influence. -/
theorem directedLine3_nonvacuity_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (edges : Fin 2 → Fin 3 × Fin 3) (α Fbar : Fin 2 → ℝ),
      A.IsSchurStable ∧ (∀ l : Fin 2, Fbar l ≠ 0) ∧
      (A * discInfGramian A 0 * Aᵀ - discInfGramian A 0 =
        -Matrix.vecMulVec (Pi.single (0 : Fin 3) 1) (Pi.single 0 1)) ∧
      (discImpulseVulnerabilityMatrix A edges α 0 1 3 0 0 = 2) ∧
      (vulnerabilityInfluence (discImpulseVulnerabilityMatrix A edges α 0 1 3) 0 = 4) ∧
      (discStepVulnerabilityMatrix A edges α 0 2 1 3 0 0 = 1) ∧
      (vulnerabilityInfluence (discStepVulnerabilityMatrix A edges α 0 2 1 3) 0 = 2) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun r c ↦ if (r = 1 ∧ c = 0) ∨ (r = 2 ∧ c = 1) then 1 else 0
  let edges : Fin 2 → Fin 3 × Fin 3 := fun l ↦ if l = 0 then (0, 1) else (1, 2)
  let α : Fin 2 → ℝ := fun _ ↦ 1
  have hA2 : ∀ r c : Fin 3, (A ^ 2) r c = if r = 2 ∧ c = 0 then 1 else 0 := by
    intro r c; fin_cases r <;> fin_cases c <;> simp [sq, Matrix.mul_apply, A]
  have hA3 : A ^ 3 = 0 := by
    ext r c; rw [pow_succ]; simp only [Matrix.mul_apply, hA2, Matrix.zero_apply]
    fin_cases r <;> fin_cases c <;> simp [A]
  have hSchur : A.IsSchurStable := IsNilpotent.isSchurStable ⟨3, hA3⟩
  have hsum : ∀ a b : Fin 3, (∑ p ∈ Finset.range 3, (A ^ p) a 0 * (A ^ p) b 0) =
      (A ^ 0) a 0 * (A ^ 0) b 0 + A a 0 * A b 0 + (A ^ 2) a 0 * (A ^ 2) b 0 := fun a b ↦ by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
  have himp : ∀ l : Fin 2, discImpulseVulnerabilityMatrix A edges α 0 1 3 0 l = 2 := fun l ↦ by
    rw [discImpulseVulnerabilityMatrix_apply]
    fin_cases l <;> simp [edges, α, discGramian_apply, hsum, hA2, A] <;> norm_num
  have hstep : ∀ l : Fin 2, discStepVulnerabilityMatrix A edges α 0 2 1 3 0 l = 1 := fun l ↦ by
    rw [discStepVulnerabilityMatrix_def, Matrix.of_apply]
    simp only [Finset.sum_Icc_succ_top (by omega : 1 ≤ 3),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
      deriv_discImpulseTrainFlow_input, deriv_discImpulseTrainState_input]
    fin_cases l <;> simp [edges, α, A, hA2, Finset.sum_range_succ]
  refine ⟨A, edges, α, fun _ ↦ 1, hSchur, fun _ ↦ one_ne_zero, lyapunov_discInfGramian hSchur 0,
    himp 0, ?_, hstep 0, ?_⟩
  · rw [vulnerabilityInfluence_def, Fin.sum_univ_two, himp 0, himp 1]; norm_num
  · rw [vulnerabilityInfluence_def, Fin.sum_univ_two, hstep 0, hstep 1]; norm_num

end Papers.arxiv_2609_06897
