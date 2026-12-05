module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Granha Jeronimo, Qizhao Huang,
   Lenny Liu, "Dimension-Free Polylogarithmic Quantum Shadow Tomography", arXiv:2608.06345,
   https://arxiv.org/abs/2608.06345. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06345.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sequential Posterior Pretty-Good Measurements, Personick Estimator, and Factor-Two Theorem

This module formalizes Sections 2.2 and 2.3 of
*Dimension-Free Polylogarithmic Quantum Shadow Tomography* (`arXiv:2608.06345`):

## Main definitions

* `Papers.arxiv_2608_06345.posteriorUpdate`, `Papers.arxiv_2608_06345.seqPosterior`,
  `Papers.arxiv_2608_06345.seqCondPGM`, `Papers.arxiv_2608_06345.seqHistProb`,
  `Papers.arxiv_2608_06345.seqFinalProb`: the `r`-round sequential posterior PGM
  (Algorithm 1, `alg:sequential-pgm`).
* `Papers.arxiv_2608_06345.flattenedSequentialPGM`: the equivalent collective `rn`-copy POVM
  `M_j^{[r]}` (Remark 2.2, `prop:flatten`).
* `Papers.arxiv_2608_06345.scalarRisk`, `Papers.arxiv_2608_06345.personickOperator`,
  `Papers.arxiv_2608_06345.optimalScalarRisk`: quadratic scalar risk and the Personick
  Sylvester solution `L`.

## Main results

* `Papers.arxiv_2608_06345.seqHistProb_bayes`: exact Bayes update identity across all rounds.
* `Papers.arxiv_2608_06345.flattenedSequentialPGM_densityProb`: equivalence of the sequential
  procedure and its flattened `rn`-copy POVM (Remark 2.2, `prop:flatten`).
* `Papers.arxiv_2608_06345.personickOperator_sylvester`,
  `Papers.arxiv_2608_06345.personickOperator_unique`, and
  `Papers.arxiv_2608_06345.personick_optimal_scalar_estimator`: Proposition 2.3
  (`prop:personick`).
* `Papers.arxiv_2608_06345.factor_two_quadratic_comparison`: Theorem 2.4 (`thm:factor-two`).
-/

public section

namespace Papers.arxiv_2608_06345

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder

/-! ### Section 2.2: `r`-Round Sequential Posterior PGM (`alg:sequential-pgm`) -/

section SequentialPGM

variable {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]

/-- Posterior ensemble after observing outcome `y` from one `n`-copy completed PGM block
(Eq. `eq:posterior-update`). For zero-weight outcomes, the prior is retained arbitrarily. -/
noncomputable def posteriorUpdate (E : FiniteEnsemble X ι) (n : ℕ) (y : X) :
    FiniteEnsemble X ι where
  weight x :=
    if 0 < E.weight y then
      E.weight x * (completedPGM E n).densityProb (tensorPow n (E.state x)) y / E.weight y
    else E.weight x
  state := E.state
  weight_nonneg x := by
    split_ifs with hy
    · have hdp := (completedPGM E n).densityProb_nonneg
        (posSemidef_tensorPow n (E.isDensityMatrix x).posSemidef) y
      exact div_nonneg (mul_nonneg (E.weight_nonneg x) hdp) hy.le
    · exact E.weight_nonneg x
  sum_weight := by
    split_ifs with hy
    · rw [← Finset.sum_div, completedPGM_marginal, div_self hy.ne']
    · exact E.sum_weight
  isDensityMatrix := E.isDensityMatrix

/-- `posteriorUpdate` preserves the underlying family of states. -/
theorem posteriorUpdate_state (E : FiniteEnsemble X ι) (n : ℕ) (y : X) :
    (posteriorUpdate E n y).state = E.state := by
  rfl

/-- Exact Bayes multiplication law for a single posterior update, valid for all `x, y : X`. -/
theorem posteriorUpdate_weight_mul (E : FiniteEnsemble X ι) (n : ℕ) (y x : X) :
    E.weight y * (posteriorUpdate E n y).weight x =
      E.weight x * (completedPGM E n).densityProb (tensorPow n (E.state x)) y := by
  change E.weight y *
      (if 0 < E.weight y then
        E.weight x * (completedPGM E n).densityProb (tensorPow n (E.state x)) y / E.weight y
      else E.weight x) = _
  split_ifs with hy
  · exact mul_div_cancel₀ _ hy.ne'
  · have hy0 : E.weight y = 0 := le_antisymm (not_lt.mp hy) (E.weight_nonneg y)
    rw [hy0, zero_mul]
    rw [POVM.densityProb, completedPGM_effect_eq_zero E n hy0, Matrix.zero_mul, trace_zero,
      Complex.zero_re, mul_zero]

/-- The posterior ensemble `ℱ_h^{(s+1)}` after observing history `h : Fin s → X`. -/
noncomputable def seqPosterior (E : FiniteEnsemble X ι) (n : ℕ) :
    ∀ s : ℕ, (Fin s → X) → FiniteEnsemble X ι
  | 0, _ => E
  | s + 1, h => posteriorUpdate (seqPosterior E n s (Fin.init h)) n (h (Fin.last s))

/-- Every sequential posterior ensemble keeps the same state list `E.state`. -/
theorem seqPosterior_state (E : FiniteEnsemble X ι) (n : ℕ) :
    ∀ (s : ℕ) (h : Fin s → X), (seqPosterior E n s h).state = E.state
  | 0, _ => rfl
  | s + 1, h => by
    simp only [seqPosterior, posteriorUpdate_state]
    exact seqPosterior_state E n s (Fin.init h)

/-- Recurrence of `seqPosterior` on `Fin.snoc h y`. -/
theorem seqPosterior_snoc (E : FiniteEnsemble X ι) (n s : ℕ) (h : Fin s → X) (y : X) :
    seqPosterior E n (s + 1) (Fin.snoc h y) = posteriorUpdate (seqPosterior E n s h) n y := by
  simp only [seqPosterior, Fin.init_snoc, Fin.snoc_last]

/-- The conditional `n`-copy completed PGM `{G_{y | h}^{(s+1)}}` applied after history `h`. -/
noncomputable def seqCondPGM (E : FiniteEnsemble X ι) (n : ℕ) {s : ℕ} (h : Fin s → X) :
    POVM X (Fin n → ι) :=
  completedPGM (seqPosterior E n s h) n

/-- Unfolding lemma for `seqCondPGM`. -/
theorem seqCondPGM_eq (E : FiniteEnsemble X ι) (n : ℕ) {s : ℕ} (h : Fin s → X) :
    seqCondPGM E n h = completedPGM (seqPosterior E n s h) n := by
  rfl

/-- Conditional probability `Pr[H_s = h | X = x]` of observing measurement history `h`. -/
noncomputable def seqHistProb (E : FiniteEnsemble X ι) (n : ℕ) :
    ∀ s : ℕ, X → (Fin s → X) → ℝ
  | 0, _, _ => 1
  | s + 1, x, h =>
    seqHistProb E n s x (Fin.init h) *
      (seqCondPGM E n (Fin.init h)).densityProb (tensorPow n (E.state x)) (h (Fin.last s))

/-- Recurrence of `seqHistProb` on `Fin.snoc h y`. -/
theorem seqHistProb_snoc (E : FiniteEnsemble X ι) (n s : ℕ) (x : X) (h : Fin s → X) (y : X) :
    seqHistProb E n (s + 1) x (Fin.snoc h y) =
      seqHistProb E n s x h * (seqCondPGM E n h).densityProb (tensorPow n (E.state x)) y := by
  simp only [seqHistProb, Fin.init_snoc, Fin.snoc_last]

/-- `seqHistProb` is nonnegative. -/
theorem seqHistProb_nonneg (E : FiniteEnsemble X ι) (n : ℕ) :
    ∀ (s : ℕ) (x : X) (h : Fin s → X), 0 ≤ seqHistProb E n s x h
  | 0, _, _ => zero_le_one
  | s + 1, x, h =>
    mul_nonneg (seqHistProb_nonneg E n s x (Fin.init h))
      ((seqCondPGM E n (Fin.init h)).densityProb_nonneg
        (posSemidef_tensorPow n (E.isDensityMatrix x).posSemidef) _)

/-- Conditional history probabilities sum to `1` over all histories `h : Fin s → X`. -/
theorem sum_seqHistProb (E : FiniteEnsemble X ι) (n : ℕ) (x : X) :
    ∀ s : ℕ, ∑ h : Fin s → X, seqHistProb E n s x h = 1
  | 0 => by simp [seqHistProb]
  | s + 1 => by
    have heq := (Fin.snocEquiv (fun _ : Fin (s + 1) ↦ X)).sum_comp
      (fun h : Fin (s + 1) → X ↦ seqHistProb E n (s + 1) x h)
    rw [← heq]
    have hsplit :
        ∑ p : X × (Fin s → X), seqHistProb E n (s + 1) x (Fin.snoc p.2 p.1) =
        ∑ h : Fin s → X, ∑ y : X, seqHistProb E n (s + 1) x (Fin.snoc h y) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    change ∑ p : X × (Fin s → X), seqHistProb E n (s + 1) x (Fin.snoc p.2 p.1) = 1
    rw [hsplit]
    have hinner : ∀ h : Fin s → X,
        ∑ y : X, seqHistProb E n (s + 1) x (Fin.snoc h y) = seqHistProb E n s x h := by
      intro h
      simp_rw [seqHistProb_snoc]
      rw [← Finset.mul_sum, (seqCondPGM E n h).sum_densityProb,
        (isDensityMatrix_tensorPow n (E.isDensityMatrix x)).trace_eq_one, Complex.one_re, mul_one]
    simp_rw [hinner]
    exact sum_seqHistProb E n x s

/-- Marginal probability `Pr[H_s = h] = ∑_x p_x Pr[H_s = h | X = x]` of history `h`. -/
noncomputable def seqMargHistProb (E : FiniteEnsemble X ι) (n s : ℕ) (h : Fin s → X) : ℝ :=
  ∑ x : X, E.weight x * seqHistProb E n s x h

/-- Marginal history probabilities are nonnegative. -/
theorem seqMargHistProb_nonneg (E : FiniteEnsemble X ι) (n s : ℕ) (h : Fin s → X) :
    0 ≤ seqMargHistProb E n s h :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (E.weight_nonneg x) (seqHistProb_nonneg E n s x h)

/-- Marginal history probabilities sum to `1`. -/
theorem sum_seqMargHistProb (E : FiniteEnsemble X ι) (n s : ℕ) :
    ∑ h : Fin s → X, seqMargHistProb E n s h = 1 := by
  simp only [seqMargHistProb]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_seqHistProb, mul_one]
  exact E.sum_weight

/-- Fundamental Bayes invariant of the sequential posterior PGM:
`p_x Pr[H_s = h | X = x] = Pr[H_s = h] p_x^h`. -/
theorem seqHistProb_bayes (E : FiniteEnsemble X ι) (n : ℕ) :
    ∀ (s : ℕ) (h : Fin s → X) (x : X),
      E.weight x * seqHistProb E n s x h =
        seqMargHistProb E n s h * (seqPosterior E n s h).weight x
  | 0, h, x => by
    simp only [seqHistProb, mul_one, seqMargHistProb, E.sum_weight, one_mul, seqPosterior]
  | s + 1, h, x => by
    set h' := Fin.init h
    set y := h (Fin.last s)
    set q := seqPosterior E n s h'
    have hqstate : q.state = E.state := seqPosterior_state E n s h'
    have hstep : ∀ u : X,
        E.weight u * seqHistProb E n (s + 1) u h =
        seqMargHistProb E n s h' * (q.weight y * (posteriorUpdate q n y).weight u) := by
      intro u
      have hih := seqHistProb_bayes E n s h' u
      have hupd := posteriorUpdate_weight_mul q n y u
      rw [hqstate] at hupd
      calc E.weight u * seqHistProb E n (s + 1) u h
          = (E.weight u * seqHistProb E n s u h') *
              (seqCondPGM E n h').densityProb (tensorPow n (E.state u)) y := by
            simp only [seqHistProb, h', y, mul_assoc]
        _ = seqMargHistProb E n s h' *
              (q.weight u * (completedPGM q n).densityProb (tensorPow n (E.state u)) y) := by
            rw [hih, seqCondPGM, mul_assoc]
        _ = seqMargHistProb E n s h' * (q.weight y * (posteriorUpdate q n y).weight u) := by
            rw [← hupd]
    have hmarg : seqMargHistProb E n (s + 1) h = seqMargHistProb E n s h' * q.weight y := by
      rw [seqMargHistProb]
      simp_rw [hstep]
      rw [← Finset.mul_sum, ← Finset.mul_sum, (posteriorUpdate q n y).sum_weight, mul_one]
    rw [hstep x, hmarg, mul_assoc]
    rfl

/-- Marginal probability recursion `Pr[H_{s+1} = (h, y)] = Pr[H_s = h] * p_y^h`. -/
theorem seqMargHistProb_snoc (E : FiniteEnsemble X ι) (n s : ℕ) (h : Fin s → X) (y : X) :
    seqMargHistProb E n (s + 1) (Fin.snoc h y) =
      seqMargHistProb E n s h * (seqPosterior E n s h).weight y := by
  have hsum :
      seqMargHistProb E n (s + 1) (Fin.snoc h y) =
      ∑ x : X, seqMargHistProb E n s h *
        ((seqPosterior E n s h).weight y *
          (posteriorUpdate (seqPosterior E n s h) n y).weight x) := by
    rw [seqMargHistProb]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hupd := posteriorUpdate_weight_mul (seqPosterior E n s h) n y x
    rw [seqPosterior_state] at hupd
    rw [seqHistProb_snoc, ← mul_assoc, seqHistProb_bayes, mul_assoc, seqCondPGM, ← hupd]
  rw [hsum, ← Finset.mul_sum, ← Finset.mul_sum,
    (posteriorUpdate (seqPosterior E n s h) n y).sum_weight, mul_one]

/-- Conditional probability `Pr[Y_r = j | X = x]` of the final outcome `Y_r` of the `r`-round
sequential posterior PGM. -/
noncomputable def seqFinalProb (E : FiniteEnsemble X ι) (n r : ℕ) (hr : 1 ≤ r) (x j : X) : ℝ :=
  have := Classical.decEq X
  ∑ h : Fin r → X with h ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ = j, seqHistProb E n r x h

/-- Unfolding formula for `seqFinalProb`. -/
theorem seqFinalProb_eq [DecidableEq X] (E : FiniteEnsemble X ι) (n r : ℕ) (hr : 1 ≤ r)
    (x j : X) :
    seqFinalProb E n r hr x j =
      ∑ h : Fin r → X with h ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ = j, seqHistProb E n r x h := by
  rw [seqFinalProb]
  refine Finset.sum_congr ?_ fun h _ ↦ rfl
  ext h
  simp

/-- `seqFinalProb E n r hr x j` is nonnegative. -/
theorem seqFinalProb_nonneg (E : FiniteEnsemble X ι) (n r : ℕ) (hr : 1 ≤ r) (x j : X) :
    0 ≤ seqFinalProb E n r hr x j := by
  classical
  rw [seqFinalProb_eq]
  exact Finset.sum_nonneg fun h _ ↦ seqHistProb_nonneg E n r x h

/-- For `r = 1`, `seqFinalProb` reduces to the single-block completed PGM probability. -/
theorem seqFinalProb_one (E : FiniteEnsemble X ι) (n : ℕ) (x j : X) :
    seqFinalProb E n 1 (le_refl 1) x j =
      (completedPGM E n).densityProb (tensorPow n (E.state x)) j := by
  classical
  rw [seqFinalProb_eq]
  have hfilt : (Finset.univ.filter (fun h : Fin 1 → X ↦ h 0 = j)) = {fun _ ↦ j} := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hh
      funext i
      rw [Fin.eq_zero i]
      exact hh
    · rintro rfl; rfl
  change ∑ h ∈ Finset.univ.filter (fun h : Fin 1 → X ↦ h 0 = j), seqHistProb E n 1 x h = _
  rw [hfilt, Finset.sum_singleton]
  simp [seqHistProb, seqCondPGM, seqPosterior]

/-- One-step history decomposition of `seqFinalProb` at round `k + 1`. -/
theorem seqFinalProb_succ (E : FiniteEnsemble X ι) (n k : ℕ) (hr : 1 ≤ k + 1) (x j : X) :
    seqFinalProb E n (k + 1) hr x j =
      ∑ h : Fin k → X, seqHistProb E n (k + 1) x (Fin.snoc h j) := by
  classical
  rw [seqFinalProb_eq]
  refine Finset.sum_bij (fun h _ ↦ Fin.init h) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro h₁ hh₁ h₂ hh₂ hinit
    have h1l : h₁ (Fin.last k) = j := (Finset.mem_filter.mp hh₁).2
    have h2l : h₂ (Fin.last k) = j := (Finset.mem_filter.mp hh₂).2
    funext i
    refine Fin.lastCases (by rw [h1l, h2l]) (fun m ↦ congrFun hinit m) i
  · intro h' _
    refine ⟨Fin.snoc h' j, ?_, by simp⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Fin.snoc_last (α := fun _ ↦ X) j h'⟩
  · intro h hh
    have hl : h (Fin.last k) = j := (Finset.mem_filter.mp hh).2
    rw [← hl, Fin.snoc_init_self]

/-- The prefix `(h_0, …, h_{t-1})` of a history `h : Fin r → X` before round `t : Fin r`. -/
def prefixHist {r : ℕ} (h : Fin r → X) (t : Fin r) : Fin t.1 → X :=
  fun i ↦ h ⟨i.1, Nat.lt_trans i.2 t.2⟩

/-- Product of step probabilities along `h : Fin r → X` equals `seqHistProb E n r x h`. -/
private theorem prod_step_densityProb_eq_seqHistProb (E : FiniteEnsemble X ι) (n : ℕ) (x : X) :
    ∀ (r : ℕ) (h : Fin r → X),
      (∏ t : Fin r,
        (seqCondPGM E n (prefixHist h t)).densityProb (tensorPow n (E.state x)) (h t)) =
      seqHistProb E n r x h
  | 0, _ => by simp [seqHistProb]
  | r + 1, h => by
    rw [Fin.prod_univ_castSucc]
    have hinit : ∀ t : Fin r, prefixHist h t.castSucc = prefixHist (Fin.init h) t := by
      intro t
      funext i
      rfl
    have hlast : prefixHist h (Fin.last r) = Fin.init h := by
      funext i
      rfl
    have h1 :
        ∏ t : Fin r,
          (seqCondPGM E n (prefixHist h t.castSucc)).densityProb
            (tensorPow n (E.state x)) (h t.castSucc) =
        seqHistProb E n r x (Fin.init h) := by
      have hcongr :
          ∏ t : Fin r,
            (seqCondPGM E n (prefixHist h t.castSucc)).densityProb
              (tensorPow n (E.state x)) (h t.castSucc) =
          ∏ t : Fin r,
            (seqCondPGM E n (prefixHist (Fin.init h) t)).densityProb
              (tensorPow n (E.state x)) (Fin.init h t) :=
        Finset.prod_congr rfl fun t _ ↦ by
          rw [hinit t]
          rfl
      rw [hcongr]
      exact prod_step_densityProb_eq_seqHistProb E n x r (Fin.init h)
    rw [h1, hlast]
    rfl

/-- Sum over all histories `h : Fin r → X` of the tensor product of step effects equals `1`. -/
private theorem sum_tensorProd_stepEffects_eq_one (E : FiniteEnsemble X ι) (n : ℕ) :
    ∀ r : ℕ,
      ∑ h : Fin r → X,
        tensorProd (fun t : Fin r ↦ (seqCondPGM E n (prefixHist h t)).effect (h t)) = 1
  | 0 => by
    ext u v
    simp only [Matrix.sum_apply, tensorProd_apply, Fin.prod_univ_zero, Matrix.one_apply,
      ite_eq_left (Subsingleton.elim u v)]
    simp
  | r + 1 => by
    have heq := (Fin.snocEquiv (fun _ : Fin (r + 1) ↦ X)).sum_comp
      (fun h : Fin (r + 1) → X ↦
        tensorProd (fun t : Fin (r + 1) ↦ (seqCondPGM E n (prefixHist h t)).effect (h t)))
    rw [← heq]
    change ∑ p : X × (Fin r → X),
        tensorProd (fun t : Fin (r + 1) ↦
          (seqCondPGM E n (prefixHist (Fin.snoc (α := fun _ ↦ X) p.2 p.1) t)).effect
            (Fin.snoc (α := fun _ ↦ X) p.2 p.1 t)) = 1
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    ext u v
    simp only [Matrix.sum_apply, tensorProd_apply]
    have hsplit : ∀ (h' : Fin r → X) (y : X),
        (∏ t : Fin (r + 1),
          (seqCondPGM E n (prefixHist (Fin.snoc (α := fun _ ↦ X) h' y) t)).effect
            (Fin.snoc (α := fun _ ↦ X) h' y t) (u t) (v t)) =
        (∏ t : Fin r,
          (seqCondPGM E n (prefixHist h' t)).effect (h' t) (u t.castSucc) (v t.castSucc)) *
        (seqCondPGM E n h').effect y (u (Fin.last r)) (v (Fin.last r)) := by
      intro h' y
      rw [Fin.prod_univ_castSucc]
      have hlast : prefixHist (Fin.snoc (α := fun _ ↦ X) h' y) (Fin.last r) = h' := by
        funext i
        exact Fin.snoc_castSucc (α := fun _ ↦ X) y h' i
      have hinit : ∀ t : Fin r,
          prefixHist (Fin.snoc (α := fun _ ↦ X) h' y) t.castSucc = prefixHist h' t := by
        intro t
        funext i
        exact Fin.snoc_castSucc (α := fun _ ↦ X) y h' ⟨i.1, Nat.lt_trans i.2 t.2⟩
      rw [hlast, Fin.snoc_last]
      congr 1
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      rw [hinit t, Fin.snoc_castSucc]
    simp_rw [hsplit, ← Finset.mul_sum]
    have hsumy : ∀ h' : Fin r → X,
        ∑ y : X, (seqCondPGM E n h').effect y (u (Fin.last r)) (v (Fin.last r)) =
          (1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) (u (Fin.last r)) (v (Fin.last r)) := by
      intro h'
      rw [← Matrix.sum_apply, (seqCondPGM E n h').sum_effect]
    simp_rw [hsumy, ← Finset.sum_mul]
    have hih := congrFun (congrFun (sum_tensorProd_stepEffects_eq_one E n r) (Fin.init u))
      (Fin.init v)
    simp only [Matrix.sum_apply, tensorProd_apply] at hih
    have hinit_eq :
        ∑ h' : Fin r → X,
          ∏ t : Fin r, (seqCondPGM E n (prefixHist h' t)).effect (h' t)
            (u t.castSucc) (v t.castSucc) =
        (1 : Matrix (Fin r → Fin n → ι) (Fin r → Fin n → ι) ℂ) (Fin.init u) (Fin.init v) := hih
    rw [hinit_eq, Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
    by_cases huv : u = v
    · subst huv
      simp
    · rw [ite_eq_right huv]
      by_cases h1 : Fin.init u = Fin.init v
      · have h2 : u (Fin.last r) ≠ v (Fin.last r) := by
          intro heqlast
          apply huv
          funext t
          refine Fin.lastCases heqlast (fun i ↦ congrFun h1 i) t
        simp [h1, h2]
      · simp [h1]

/-- The flattened `r`-round sequential posterior PGM as a single `|X|`-outcome POVM on
`ℋ^{⊗ (r * n)}` (Remark 2.2, `prop:flatten`). -/
noncomputable def flattenedSequentialPGM (E : FiniteEnsemble X ι) (n r : ℕ) (hr : 1 ≤ r) :
    POVM X (Fin (r * n) → ι) :=
  have := Classical.decEq X
  let blockPOVM : POVM X (Fin r → Fin n → ι) :=
    { effect j :=
        ∑ h : Fin r → X with h ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ = j,
          tensorProd (fun t : Fin r ↦ (seqCondPGM E n (prefixHist h t)).effect (h t))
      posSemidef j := posSemidef_sum _ fun h _ ↦
        posSemidef_tensorProd fun t ↦ (seqCondPGM E n (prefixHist h t)).posSemidef (h t)
      sum_effect := by
        rw [Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin r → X)))
          (g := fun h : Fin r → X ↦ h ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)]
        exact sum_tensorProd_stepEffects_eq_one E n r }
  blockPOVM.reindex (blockSplitEquiv r n ι).symm

/-- Remark 2.2 (`prop:flatten`): for every `x, j ∈ X`, measuring `ρ_x^{⊗ (r * n)}` with the
flattened sequential POVM `M_j^{[r]}` yields exact probability `Pr[Y_r = j | X = x]`. -/
theorem flattenedSequentialPGM_densityProb (E : FiniteEnsemble X ι) (n r : ℕ) (hr : 1 ≤ r)
    (x j : X) :
    (flattenedSequentialPGM E n r hr).densityProb (tensorPow (r * n) (E.state x)) j =
      seqFinalProb E n r hr x j := by
  classical
  let e := blockSplitEquiv r n ι
  have htrace_sub : ∀ A : Matrix (Fin r → Fin n → ι) (Fin r → Fin n → ι) ℂ,
      (A.submatrix e e * tensorPow (r * n) (E.state x)).trace =
        (A * tensorPow r (tensorPow n (E.state x))).trace := by
    intro A
    rw [← tensorPow_mul_reindex r n (E.state x)]
    change (A.submatrix e e * (tensorPow r (tensorPow n (E.state x))).submatrix e e).trace = _
    rw [Matrix.submatrix_mul_equiv A (tensorPow r (tensorPow n (E.state x))) e e e]
    simp only [Matrix.trace, diag_apply, submatrix_apply]
    exact e.sum_comp (fun p ↦ (A * tensorPow r (tensorPow n (E.state x))) p p)
  rw [POVM.densityProb, flattenedSequentialPGM]
  simp only [POVM.reindex, Equiv.symm_symm]
  rw [htrace_sub, Finset.sum_mul, trace_sum, Complex.re_sum]
  rw [seqFinalProb]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [tensorPow_eq_tensorProd, tensorProd_mul, trace_tensorProd]
  have hreal : ∀ t : Fin r,
      ((seqCondPGM E n (prefixHist h t)).effect (h t) * tensorPow n (E.state x)).trace =
        (((seqCondPGM E n (prefixHist h t)).densityProb (tensorPow n (E.state x)) (h t) : ℝ) :
          ℂ) := by
    intro t
    have hnn := ((seqCondPGM E n (prefixHist h t)).posSemidef (h t)).trace_mul_nonneg
      (posSemidef_tensorPow n (E.isDensityMatrix x).posSemidef)
    exact Complex.ext rfl (Complex.nonneg_iff.mp hnn).2.symm
  simp_rw [hreal]
  rw [← Complex.ofReal_prod, Complex.ofReal_re]
  exact prod_step_densityProb_eq_seqHistProb E n x r h

end SequentialPGM

/-! ### Section 2.3: Personick Optimal Scalar Estimator and Factor-Two Theorem -/

section QuadraticComparison

variable {X ι : Type*} [Fintype X] [Fintype ι]

/-- Mean-square scalar risk `∑_{x, w} q_x Tr(N_w ρ_x) (z_x - ẑ_w)²` (Eq. `eq:scalar-risk`). -/
noncomputable def scalarRisk [DecidableEq ι] (E : FiniteEnsemble X ι) {W : Type*} [Fintype W]
    (N : POVM W ι) (z : X → ℝ) (zHat : W → ℝ) : ℝ :=
  ∑ x : X, ∑ w : W, E.weight x * N.densityProb (E.state x) w * (z x - zHat w) ^ 2

/-- The label-weighted average operator `S = ∑_x q_x z_x ρ_x`. -/
noncomputable def weightedLabelOp (E : FiniteEnsemble X ι) (z : X → ℝ) : Matrix ι ι ℂ :=
  ∑ x : X, (E.weight x * z x) • E.state x

/-- `weightedLabelOp E z` is Hermitian. -/
theorem isHermitian_weightedLabelOp (E : FiniteEnsemble X ι) (z : X → ℝ) :
    (weightedLabelOp E z).IsHermitian := by
  rw [weightedLabelOp]
  change (∑ x : X, (E.weight x * z x) • E.state x)ᴴ = _
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [conjTranspose_smul, star_trivial, (E.isDensityMatrix x).posSemidef.isHermitian.eq]

/-- `weightedLabelOp E z` has support contained in `supp(ρ̄)`. -/
theorem supportLE_weightedLabelOp (E : FiniteEnsemble X ι) (z : X → ℝ) :
    SupportLE (weightedLabelOp E z) E.avgStateOne := by
  intro v hv
  rw [weightedLabelOp, sum_mulVec]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rcases eq_or_lt_of_le (E.weight_nonneg x) with hx0 | hxpos
  · simp [← hx0]
  · rw [smul_mulVec, E.supportLE_avgStateOne hxpos v hv, smul_zero]

variable [DecidableEq ι]

/-- Matrix entries of `personickOperator` in the eigenbasis of `ρ̄`. -/
private noncomputable def personickDiag (d : ι → ℝ) (Su : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun a b ↦
    if 0 < d a ∧ 0 < d b then ((2 / (d a + d b) : ℝ) : ℂ) * Su a b else 0

/-- The Hermitian Sylvester solution `L` of `ρ̄ L + L ρ̄ = 2 ∑_x q_x z_x ρ_x` supported on
`supp(ρ̄)` and extended by zero on `ker(ρ̄)` (Proposition 2.3, `prop:personick`). -/
noncomputable def personickOperator (E : FiniteEnsemble X ι) (z : X → ℝ) : Matrix ι ι ℂ :=
  let hH := E.isDensityMatrix_avgStateOne.posSemidef.isHermitian
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  U * personickDiag hH.eigenvalues (Uᴴ * weightedLabelOp E z * U) * Uᴴ

/-- Abstract trace completion identity for any Hermitian Sylvester solution `L` with
`R * R = ρ̄` and `ρ̄ * L + L * ρ̄ = 2 • S`. -/
private theorem abstract_completion_sum {W : Type*} [Fintype W]
    (ρbar R L S : Matrix ι ι ℂ) (N : POVM W ι) (zHat : W → ℝ)
    (hR2 : R * R = ρbar) (hsylv : ρbar * L + L * ρbar = (2 : ℝ) • S) :
    (∑ w : W, (R * ((zHat w : ℂ) • 1 - L) * N.effect w *
        ((zHat w : ℂ) • 1 - L) * R).trace.re) - (L * S).trace.re =
      (∑ w : W, (zHat w) ^ 2 * (N.effect w * ρbar).trace.re) -
        2 * ∑ w : W, zHat w * (N.effect w * S).trace.re := by
  have hLS_sum : ∑ w : W, (R * L * N.effect w * L * R).trace.re = (L * S).trace.re := by
    rw [← Complex.re_sum, ← trace_sum]
    have hsumM : ∑ w : W, R * L * N.effect w * L * R = R * L * (∑ w : W, N.effect w) * L * R := by
      simp only [Finset.sum_mul, Finset.mul_sum]
    rw [hsumM, N.sum_effect, Matrix.mul_one]
    have htr : (R * L * L * R).trace = (L * ρbar * L).trace := by
      calc (R * L * L * R).trace
          = (R * (L * L * R)).trace := by simp only [Matrix.mul_assoc]
        _ = ((L * L * R) * R).trace := trace_mul_comm _ _
        _ = (L * (L * (R * R))).trace := by simp only [Matrix.mul_assoc]
        _ = (L * (L * ρbar)).trace := by rw [hR2]
        _ = (L * ρbar * L).trace := by
            rw [trace_mul_comm L (L * ρbar), Matrix.mul_assoc]
    have htr2 : 2 * (L * ρbar * L).trace = 2 * (L * S).trace := by
      calc 2 * (L * ρbar * L).trace
          = (L * ρbar * L).trace + (L * ρbar * L).trace := by ring
        _ = (L * (ρbar * L)).trace + (L * (L * ρbar)).trace := by
            congr 1
            · simp only [Matrix.mul_assoc]
            · exact trace_mul_comm (L * ρbar) L
        _ = (L * (ρbar * L + L * ρbar)).trace := by rw [Matrix.mul_add, trace_add]
        _ = (L * ((2 : ℝ) • S)).trace := by rw [hsylv]
        _ = 2 * (L * S).trace := by
            rw [Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.ofReal_ofNat]
    have htr_eq : (R * L * L * R).trace = (L * S).trace := by
      rw [htr]
      exact mul_left_cancel₀ two_ne_zero htr2
    rw [htr_eq]
  have hcomp_w : ∀ w : W,
      (R * ((zHat w : ℂ) • 1 - L) * N.effect w * ((zHat w : ℂ) • 1 - L) * R).trace.re -
        (R * L * N.effect w * L * R).trace.re =
      (zHat w) ^ 2 * (N.effect w * ρbar).trace.re - 2 * (zHat w * (N.effect w * S).trace.re) := by
    intro w
    have hsmul : ∀ (c : ℝ) (M : Matrix ι ι ℂ), (c : ℂ) • M = c • M := fun c M ↦ by
      ext i j; simp [Complex.real_smul]
    have hexp_mat :
        R * ((zHat w : ℂ) • 1 - L) * N.effect w * ((zHat w : ℂ) • 1 - L) * R -
          R * L * N.effect w * L * R =
        ((zHat w) ^ 2 : ℝ) • (R * N.effect w * R) -
          (zHat w : ℝ) • (R * N.effect w * L * R + R * L * N.effect w * R) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hsmul, sq]
      module
    have htr_diff := congrArg (fun M : Matrix ι ι ℂ ↦ M.trace.re) hexp_mat
    simp only [trace_sub, trace_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul] at htr_diff
    have ht1 : (R * N.effect w * R).trace = (N.effect w * ρbar).trace := by
      calc (R * N.effect w * R).trace
          = (R * (N.effect w * R)).trace := by rw [Matrix.mul_assoc]
        _ = ((N.effect w * R) * R).trace := trace_mul_comm _ _
        _ = (N.effect w * ρbar).trace := by rw [Matrix.mul_assoc, hR2]
    have ht2 : (R * N.effect w * L * R + R * L * N.effect w * R).trace =
        2 * (N.effect w * S).trace := by
      calc (R * N.effect w * L * R + R * L * N.effect w * R).trace
          = (R * (N.effect w * L * R)).trace + (R * (L * N.effect w * R)).trace := by
            rw [trace_add]; simp only [Matrix.mul_assoc]
        _ = ((N.effect w * L * R) * R).trace + ((L * N.effect w * R) * R).trace := by
            rw [trace_mul_comm R, trace_mul_comm R]
        _ = (N.effect w * L * ρbar).trace + (N.effect w * ρbar * L).trace := by
            congr 1
            · simp only [Matrix.mul_assoc, hR2]
            · calc (L * N.effect w * R * R).trace
                  = (L * (N.effect w * ρbar)).trace := by simp only [Matrix.mul_assoc, hR2]
                _ = (N.effect w * ρbar * L).trace := trace_mul_comm _ _
        _ = (N.effect w * (L * ρbar + ρbar * L)).trace := by
            rw [Matrix.mul_add, trace_add]; simp only [Matrix.mul_assoc]
        _ = (N.effect w * ((2 : ℝ) • S)).trace := by rw [add_comm, hsylv]
        _ = 2 * (N.effect w * S).trace := by
            rw [Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.ofReal_ofNat]
    rw [ht1, ht2] at htr_diff
    have hre2 : (2 * (N.effect w * S).trace).re = 2 * (N.effect w * S).trace.re := by
      change ((2 : ℝ) • (N.effect w * S).trace).re = _
      rw [Complex.smul_re, smul_eq_mul]
    rw [hre2] at htr_diff
    linarith
  rw [← hLS_sum, ← Finset.sum_sub_distrib]
  simp_rw [hcomp_w, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Abstract eigenbasis trace of `(U Su Uᴴ) * (U diag(invD) Uᴴ) * (U Su Uᴴ) * (U diag(invD) Uᴴ)`. -/
private theorem trace_pgm_eigenbasis (d : ι → ℝ) (U Su : Matrix ι ι ℂ)
    (hU2 : Uᴴ * U = 1) (hSu : Su.IsHermitian) :
    let invD : ι → ℝ := fun i ↦ if 0 < d i then (Real.sqrt (d i))⁻¹ else 0
    let D := diagonal (fun i ↦ (invD i : ℂ))
    ((U * Su * Uᴴ) * (U * D * Uᴴ) * (U * Su * Uᴴ) * (U * D * Uᴴ)).trace.re =
      ∑ a : ι, ∑ b : ι,
        if 0 < d a ∧ 0 < d b then Complex.normSq (Su a b) / Real.sqrt (d a * d b) else 0 := by
  intro invD D
  have hconj :
      ((U * Su * Uᴴ) * (U * D * Uᴴ) * (U * Su * Uᴴ) * (U * D * Uᴴ)).trace =
      (Su * D * Su * D).trace := by
    have hmul : (U * Su * Uᴴ) * (U * D * Uᴴ) * (U * Su * Uᴴ) * (U * D * Uᴴ) =
        U * (Su * D * Su * D) * Uᴴ := by
      calc (U * Su * Uᴴ) * (U * D * Uᴴ) * (U * Su * Uᴴ) * (U * D * Uᴴ)
          = U * Su * (Uᴴ * U) * D * (Uᴴ * U) * Su * (Uᴴ * U) * D * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Su * D * Su * D) * Uᴴ := by
            simp only [hU2, Matrix.mul_one, Matrix.mul_assoc]
    rw [hmul, trace_mul_comm (U * (Su * D * Su * D)) Uᴴ, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
  rw [hconj, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hentry : (Su * D * Su * D) a a =
      ∑ b : ι, Su a b * (invD b : ℂ) * Su b a * (invD a : ℂ) := by
    rw [mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [mul_diagonal]
  rw [diag_apply, hentry, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hsym := congrFun (congrFun hSu.eq b) a
  rw [conjTranspose_apply, Complex.star_def] at hsym
  have hprod : Su a b * (invD b : ℂ) * Su b a * (invD a : ℂ) =
      ((Complex.normSq (Su a b) * (invD a * invD b) : ℝ) : ℂ) := by
    rw [← hsym, Complex.ofReal_mul, Complex.ofReal_mul, ← Complex.mul_conj]
    ring
  rw [hprod, Complex.ofReal_re]
  by_cases hab : 0 < d a ∧ 0 < d b
  · rw [ite_eq_left hab]
    simp only [invD, hab.1, hab.2, ↓reduceIte, Real.sqrt_mul hab.1.le]
    ring
  · rw [ite_eq_right hab]
    rw [not_and_or] at hab
    rcases hab with ha | hb
    · simp [invD, ha]
    · simp [invD, hb]

/-- Abstract eigenbasis trace of `(U * personickDiag d Su * Uᴴ) * (U * Su * Uᴴ)`. -/
private theorem trace_personick_eigenbasis (d : ι → ℝ) (U Su : Matrix ι ι ℂ)
    (hU2 : Uᴴ * U = 1) (hSu : Su.IsHermitian) :
    ((U * personickDiag d Su * Uᴴ) * (U * Su * Uᴴ)).trace.re =
      ∑ a : ι, ∑ b : ι,
        if 0 < d a ∧ 0 < d b then 2 * Complex.normSq (Su a b) / (d a + d b) else 0 := by
  have hconj :
      ((U * personickDiag d Su * Uᴴ) * (U * Su * Uᴴ)).trace =
      (personickDiag d Su * Su).trace := by
    have hmul : (U * personickDiag d Su * Uᴴ) * (U * Su * Uᴴ) =
        U * (personickDiag d Su * Su) * Uᴴ := by
      calc (U * personickDiag d Su * Uᴴ) * (U * Su * Uᴴ)
          = U * personickDiag d Su * (Uᴴ * U) * Su * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (personickDiag d Su * Su) * Uᴴ := by
            simp only [hU2, Matrix.mul_one, Matrix.mul_assoc]
    rw [hmul, trace_mul_comm (U * (personickDiag d Su * Su)) Uᴴ, ← Matrix.mul_assoc, hU2,
      Matrix.one_mul]
  rw [hconj, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [diag_apply, Matrix.mul_apply, personickDiag, of_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hab : 0 < d a ∧ 0 < d b
  · rw [ite_eq_left hab, ite_eq_left hab]
    have hsym := congrFun (congrFun hSu.eq b) a
    rw [conjTranspose_apply, Complex.star_def] at hsym
    have hprod : ((2 / (d a + d b) : ℝ) : ℂ) * Su a b * Su b a =
        ((2 * Complex.normSq (Su a b) / (d a + d b) : ℝ) : ℂ) := by
      rw [← hsym, mul_assoc, Complex.mul_conj]
      push_cast
      ring
    rw [hprod, Complex.ofReal_re]
  · rw [ite_eq_right hab, ite_eq_right hab, zero_mul, Complex.zero_re]

/-- In the eigenbasis of `ρ̄`, `S = Uᴴ (∑_x q_x z_x ρ_x) U` vanishes whenever either eigenvalue
is zero. -/
private theorem weightedLabelOp_eigenbasis_zero (E : FiniteEnsemble X ι) (z : X → ℝ) (a b : ι)
    (h : ¬(0 < E.isDensityMatrix_avgStateOne.posSemidef.isHermitian.eigenvalues a ∧
      0 < E.isDensityMatrix_avgStateOne.posSemidef.isHermitian.eigenvalues b)) :
    ((E.isDensityMatrix_avgStateOne.posSemidef.isHermitian.eigenvectorUnitary :
        Matrix ι ι ℂ)ᴴ * weightedLabelOp E z *
      (E.isDensityMatrix_avgStateOne.posSemidef.isHermitian.eigenvectorUnitary :
        Matrix ι ι ℂ)) a b = 0 := by
  have hρbar := E.isDensityMatrix_avgStateOne.posSemidef
  have hH := hρbar.isHermitian
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hcol0 : ∀ j : ι, ¬0 < hH.eigenvalues j →
      (weightedLabelOp E z * U) *ᵥ Pi.single j 1 = 0 := by
    intro j hj
    have heig0 : hH.eigenvalues j = 0 := le_antisymm (not_lt.mp hj) (hρbar.eigenvalues_nonneg j)
    have hAv : E.avgStateOne *ᵥ (fun k ↦ U k j) = 0 := by
      have hv := hH.mulVec_eigenvectorBasis j
      rw [heig0] at hv
      simpa only [U, IsHermitian.eigenvectorUnitary_apply, RCLike.ofReal_zero, zero_smul] using hv
    have hSv : weightedLabelOp E z *ᵥ (fun k ↦ U k j) = 0 :=
      supportLE_weightedLabelOp E z _ hAv
    rw [← mulVec_mulVec]
    have hUcol : U *ᵥ Pi.single j 1 = fun k ↦ U k j := by
      ext k
      rw [mulVec, dotProduct_single, mul_one]
    rw [hUcol, hSv]
  have hentry_col : ∀ i j : ι, ¬0 < hH.eigenvalues j → (Uᴴ * weightedLabelOp E z * U) i j = 0 := by
    intro i j hj
    have hmv : (Uᴴ * weightedLabelOp E z * U) *ᵥ Pi.single j 1 = 0 := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, hcol0 j hj, mulVec_zero]
    have hi := congrFun hmv i
    rw [mulVec, dotProduct_single, mul_one] at hi
    exact hi
  have hSherm : (Uᴴ * weightedLabelOp E z * U).IsHermitian := by
    change (Uᴴ * weightedLabelOp E z * U)ᴴ = _
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      (isHermitian_weightedLabelOp E z).eq, Matrix.mul_assoc]
  rw [not_and_or] at h
  rcases h with ha | hb
  · have hba := hentry_col b a ha
    have hsym := congrFun (congrFun hSherm.eq a) b
    rw [conjTranspose_apply, hba, star_zero] at hsym
    exact hsym.symm
  · exact hentry_col a b hb

/-- `personickOperator E z` is Hermitian. -/
theorem isHermitian_personickOperator (E : FiniteEnsemble X ι) (z : X → ℝ) :
    (personickOperator E z).IsHermitian := by
  let hH := E.isDensityMatrix_avgStateOne.posSemidef.isHermitian
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  let d := hH.eigenvalues
  let S := Uᴴ * weightedLabelOp E z * U
  have hSherm : S.IsHermitian := by
    change (Uᴴ * weightedLabelOp E z * U)ᴴ = Uᴴ * weightedLabelOp E z * U
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      (isHermitian_weightedLabelOp E z).eq, Matrix.mul_assoc]
  have hLdiag : (personickDiag d S).IsHermitian := by
    ext a b
    simp only [personickDiag, conjTranspose_apply, of_apply]
    by_cases hab : 0 < d a ∧ 0 < d b
    · have hba : 0 < d b ∧ 0 < d a := ⟨hab.2, hab.1⟩
      rw [ite_eq_left hba, ite_eq_left hab, star_mul', Complex.star_def, Complex.conj_ofReal,
        add_comm (d b) (d a)]
      have hsym := congrFun (congrFun hSherm.eq a) b
      rw [conjTranspose_apply, Complex.star_def] at hsym
      rw [hsym]
    · have hba : ¬(0 < d b ∧ 0 < d a) := fun h ↦ hab ⟨h.2, h.1⟩
      rw [ite_eq_right hba, ite_eq_right hab, star_zero]
  change (U * personickDiag d S * Uᴴ)ᴴ = U * personickDiag d S * Uᴴ
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hLdiag.eq,
    Matrix.mul_assoc]

/-- `personickOperator E z` is supported on `supp(ρ̄)`: `P L P = L`. -/
theorem supportProj_mul_personickOperator_mul_supportProj (E : FiniteEnsemble X ι) (z : X → ℝ) :
    supportProj E.avgStateOne * personickOperator E z * supportProj E.avgStateOne =
      personickOperator E z := by
  let hH := E.isDensityMatrix_avgStateOne.posSemidef.isHermitian
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  let Pdiag := diagonal (fun i ↦ ((if 0 < hH.eigenvalues i then (1 : ℝ) else 0 : ℝ) : ℂ))
  have hP : supportProj E.avgStateOne = U * Pdiag * Uᴴ := supportProj_spectral hH
  let Ldiag := personickDiag hH.eigenvalues (Uᴴ * weightedLabelOp E z * U)
  have hL : personickOperator E z = U * Ldiag * Uᴴ := rfl
  rw [hP, hL]
  have hmul : (U * Pdiag * Uᴴ) * (U * Ldiag * Uᴴ) * (U * Pdiag * Uᴴ) =
      U * (Pdiag * Ldiag * Pdiag) * Uᴴ := by
    calc (U * Pdiag * Uᴴ) * (U * Ldiag * Uᴴ) * (U * Pdiag * Uᴴ)
        = U * Pdiag * (Uᴴ * U) * Ldiag * (Uᴴ * U) * Pdiag * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (Pdiag * Ldiag * Pdiag) * Uᴴ := by simp only [hUU, Matrix.mul_one, Matrix.mul_assoc]
  rw [hmul]
  congr 2
  ext a b
  simp only [Pdiag, Ldiag, personickDiag, diagonal_mul, mul_diagonal, of_apply]
  by_cases ha : 0 < hH.eigenvalues a <;> by_cases hb : 0 < hH.eigenvalues b <;> simp [ha, hb]

/-- Proposition 2.3 (`prop:personick`), Sylvester equation:
`ρ̄ L + L ρ̄ = 2 ∑_x q_x z_x ρ_x`. -/
theorem personickOperator_sylvester (E : FiniteEnsemble X ι) (z : X → ℝ) :
    E.avgStateOne * personickOperator E z + personickOperator E z * E.avgStateOne =
      (2 : ℝ) • weightedLabelOp E z := by
  let hH := E.isDensityMatrix_avgStateOne.posSemidef.isHermitian
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  let d := hH.eigenvalues
  let D := diagonal (fun i ↦ (d i : ℂ))
  have hρspec : E.avgStateOne = U * D * Uᴴ := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
    rfl
  let S := Uᴴ * weightedLabelOp E z * U
  let Ldiag := personickDiag d S
  have hL : personickOperator E z = U * Ldiag * Uᴴ := rfl
  have hdiag_eq : D * Ldiag + Ldiag * D = (2 : ℝ) • S := by
    ext a b
    simp only [D, Matrix.add_apply, diagonal_mul, mul_diagonal, Ldiag, personickDiag, of_apply,
      Matrix.smul_apply, Complex.real_smul]
    by_cases hab : 0 < d a ∧ 0 < d b
    · rw [ite_eq_left hab]
      have hpos : d a + d b ≠ 0 := by linarith [hab.1, hab.2]
      have halg : (d a : ℂ) * ((2 / (d a + d b) : ℝ) : ℂ) +
          ((2 / (d a + d b) : ℝ) : ℂ) * (d b : ℂ) = 2 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
        norm_cast
        field_simp [hpos]
      calc (d a : ℂ) * (((2 / (d a + d b) : ℝ) : ℂ) * S a b) +
            ((2 / (d a + d b) : ℝ) : ℂ) * S a b * (d b : ℂ)
          = ((d a : ℂ) * ((2 / (d a + d b) : ℝ) : ℂ) +
              ((2 / (d a + d b) : ℝ) : ℂ) * (d b : ℂ)) * S a b := by ring
        _ = (2 : ℂ) * S a b := by rw [halg]
    · rw [ite_eq_right hab, mul_zero, zero_mul, add_zero]
      have hS0 : S a b = 0 := weightedLabelOp_eigenbasis_zero E z a b hab
      simp [hS0]
  have hlhs :
      E.avgStateOne * personickOperator E z + personickOperator E z * E.avgStateOne =
      U * (D * Ldiag + Ldiag * D) * Uᴴ := by
    rw [hL, hρspec]
    have h1 : (U * D * Uᴴ) * (U * Ldiag * Uᴴ) = U * (D * Ldiag) * Uᴴ := by
      calc (U * D * Uᴴ) * (U * Ldiag * Uᴴ)
          = U * D * (Uᴴ * U) * Ldiag * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (D * Ldiag) * Uᴴ := by simp only [hU2, Matrix.mul_one, Matrix.mul_assoc]
    have h2 : (U * Ldiag * Uᴴ) * (U * D * Uᴴ) = U * (Ldiag * D) * Uᴴ := by
      calc (U * Ldiag * Uᴴ) * (U * D * Uᴴ)
          = U * Ldiag * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (Ldiag * D) * Uᴴ := by simp only [hU2, Matrix.mul_one, Matrix.mul_assoc]
    rw [h1, h2, Matrix.mul_add, Matrix.add_mul]
  rw [hlhs, hdiag_eq, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc U * S * Uᴴ
      = (U * Uᴴ) * weightedLabelOp E z * (U * Uᴴ) := by simp only [S, Matrix.mul_assoc]
    _ = weightedLabelOp E z := by rw [hU1, Matrix.one_mul, Matrix.mul_one]

/-- Abstract eigenbasis uniqueness of the Sylvester solution on `supp(ρ̄)`. -/
private theorem abstract_sylvester_unique (d : ι → ℝ) (U L' S : Matrix ι ι ℂ)
    (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
    (hsupp : (U * diagonal (fun i ↦ ((if 0 < d i then (1 : ℝ) else 0 : ℝ) : ℂ)) * Uᴴ) *
      L' * (U * diagonal (fun i ↦ ((if 0 < d i then (1 : ℝ) else 0 : ℝ) : ℂ)) * Uᴴ) = L')
    (hsylv : (U * diagonal (fun i ↦ (d i : ℂ)) * Uᴴ) * L' +
      L' * (U * diagonal (fun i ↦ (d i : ℂ)) * Uᴴ) = (2 : ℝ) • S) :
    L' = U * personickDiag d (Uᴴ * S * U) * Uᴴ := by
  let D := diagonal (fun i ↦ (d i : ℂ))
  let Pdiag := diagonal (fun i ↦ ((if 0 < d i then (1 : ℝ) else 0 : ℝ) : ℂ))
  let A := Uᴴ * L' * U
  let Su := Uᴴ * S * U
  have hLA : L' = U * A * Uᴴ := by
    calc L' = (U * Uᴴ) * L' * (U * Uᴴ) := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
      _ = U * A * Uᴴ := by simp only [A, Matrix.mul_assoc]
  have hAsupp : Pdiag * A * Pdiag = A := by
    have h := congrArg (fun M ↦ Uᴴ * M * U) hsupp
    have hlhs : Uᴴ * (U * Pdiag * Uᴴ * L' * (U * Pdiag * Uᴴ)) * U = Pdiag * A * Pdiag := by
      calc Uᴴ * (U * Pdiag * Uᴴ * L' * (U * Pdiag * Uᴴ)) * U
          = (Uᴴ * U) * Pdiag * (Uᴴ * L' * U) * Pdiag * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = Pdiag * A * Pdiag := by simp only [A, hU2, Matrix.one_mul, Matrix.mul_one]
    exact hlhs.symm.trans h
  have hAsylv : D * A + A * D = (2 : ℝ) • Su := by
    have h := congrArg (fun M ↦ Uᴴ * M * U) hsylv
    have hlhs : Uᴴ * (U * D * Uᴴ * L' + L' * (U * D * Uᴴ)) * U = D * A + A * D := by
      rw [Matrix.mul_add, Matrix.add_mul]
      congr 1
      · calc Uᴴ * (U * D * Uᴴ * L') * U
            = (Uᴴ * U) * D * (Uᴴ * L' * U) := by simp only [Matrix.mul_assoc]
          _ = D * A := by simp only [A, hU2, Matrix.one_mul]
      · calc Uᴴ * (L' * (U * D * Uᴴ)) * U
            = (Uᴴ * L' * U) * D * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
          _ = A * D := by simp only [A, hU2, Matrix.mul_one]
    have hrhs : Uᴴ * ((2 : ℝ) • S) * U = (2 : ℝ) • Su := by
      simp only [Su, Matrix.mul_smul, Matrix.smul_mul]
    exact hlhs.symm.trans (h.trans hrhs)
  rw [hLA]
  congr 2
  ext a b
  rw [personickDiag, of_apply]
  by_cases hab : 0 < d a ∧ 0 < d b
  · rw [ite_eq_left hab]
    have heq := congrFun (congrFun hAsylv a) b
    simp only [D, Matrix.add_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply,
      Complex.real_smul, Complex.ofReal_ofNat] at heq
    have hpos : (d a : ℂ) + (d b : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (by linarith [hab.1, hab.2])
    have hlin : ((d a : ℂ) + (d b : ℂ)) * A a b = (2 : ℂ) * Su a b := by
      linear_combination heq
    rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_ofNat]
    apply mul_left_cancel₀ hpos
    rw [hlin]
    field_simp [hpos]
    rfl
  · rw [ite_eq_right hab]
    have h0 := congrFun (congrFun hAsupp a) b
    simp only [Pdiag, diagonal_mul, mul_diagonal] at h0
    rw [not_and_or] at hab
    rcases hab with ha | hb
    · rw [ite_eq_right ha] at h0
      simpa using h0.symm
    · rw [ite_eq_right hb] at h0
      simpa using h0.symm

/-- Uniqueness of the Sylvester solution on `supp(ρ̄)` (Proposition 2.3, `prop:personick`). -/
theorem personickOperator_unique (E : FiniteEnsemble X ι) (z : X → ℝ) (L' : Matrix ι ι ℂ)
    (hsupp : supportProj E.avgStateOne * L' * supportProj E.avgStateOne = L')
    (hsylv : E.avgStateOne * L' + L' * E.avgStateOne = (2 : ℝ) • weightedLabelOp E z) :
    L' = personickOperator E z := by
  have hH := E.isDensityMatrix_avgStateOne.posSemidef.isHermitian
  have hU1 : (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
      (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ = 1 :=
    Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU2 : (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hρspec : E.avgStateOne = (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) *
      (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
    rfl
  rw [supportProj_spectral hH] at hsupp
  rw [hρspec] at hsylv
  exact abstract_sylvester_unique hH.eigenvalues hH.eigenvectorUnitary L' (weightedLabelOp E z)
    hU1 hU2 hsupp hsylv

/-- Optimal scalar risk `∑_x q_x z_x² - Re Tr(L ∑_x q_x z_x ρ_x)`
(Eq. `eq:optimal-scalar-risk`). -/
noncomputable def optimalScalarRisk (E : FiniteEnsemble X ι) (z : X → ℝ) : ℝ :=
  ∑ x : X, E.weight x * (z x) ^ 2 - (personickOperator E z * weightedLabelOp E z).trace.re

/-- Completion-of-the-square identity for scalar risk (Eq. `eq:personick-completion`). -/
theorem scalarRisk_eq_optimalScalarRisk_add (E : FiniteEnsemble X ι) {W : Type*} [Fintype W]
    (N : POVM W ι) (z : X → ℝ) (zHat : W → ℝ) :
    scalarRisk E N z zHat =
      optimalScalarRisk E z +
        ∑ w : W,
          (CFC.sqrt E.avgStateOne * ((zHat w : ℂ) • 1 - personickOperator E z) *
            N.effect w * ((zHat w : ℂ) • 1 - personickOperator E z) *
            CFC.sqrt E.avgStateOne).trace.re := by
  have hρbar := E.isDensityMatrix_avgStateOne.posSemidef
  have hR2 : CFC.sqrt E.avgStateOne * CFC.sqrt E.avgStateOne = E.avgStateOne :=
    CFC.sqrt_mul_sqrt_self _ hρbar.nonneg
  have hexpand :
      scalarRisk E N z zHat =
      (∑ x : X, E.weight x * (z x) ^ 2) -
        2 * (∑ w : W, zHat w * (N.effect w * weightedLabelOp E z).trace.re) +
        ∑ w : W, (zHat w) ^ 2 * (N.effect w * E.avgStateOne).trace.re := by
    rw [scalarRisk]
    have hterm : ∀ x : X, ∀ w : W,
        E.weight x * N.densityProb (E.state x) w * (z x - zHat w) ^ 2 =
        E.weight x * (z x) ^ 2 * N.densityProb (E.state x) w -
          2 * (zHat w * ((E.weight x * z x) * N.densityProb (E.state x) w)) +
          (zHat w) ^ 2 * (E.weight x * N.densityProb (E.state x) w) := by
      intro x w; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 :
        ∑ x : X, ∑ w : W, E.weight x * (z x) ^ 2 * N.densityProb (E.state x) w =
        ∑ x : X, E.weight x * (z x) ^ 2 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hpull :
          ∑ w : W, E.weight x * (z x) ^ 2 * N.densityProb (E.state x) w =
          E.weight x * (z x) ^ 2 * ∑ w : W, N.densityProb (E.state x) w :=
        (Finset.mul_sum _ _ _).symm
      rw [hpull, N.sum_densityProb, (E.isDensityMatrix x).trace_eq_one, Complex.one_re, mul_one]
    have h2 :
        ∑ x : X, ∑ w : W, 2 * (zHat w * (E.weight x * z x * N.densityProb (E.state x) w)) =
        2 * ∑ w : W, zHat w * (N.effect w * weightedLabelOp E z).trace.re := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      congr 2
      rw [weightedLabelOp]
      simp only [Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul,
        Complex.re_sum, Complex.smul_re, smul_eq_mul, POVM.densityProb]
    have h3 :
        ∑ x : X, ∑ w : W, (zHat w) ^ 2 * (E.weight x * N.densityProb (E.state x) w) =
        ∑ w : W, (zHat w) ^ 2 * (N.effect w * E.avgStateOne).trace.re := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [E.avgStateOne_eq]
      simp only [Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul,
        Complex.re_sum, Complex.smul_re, smul_eq_mul, POVM.densityProb]
    rw [h1, h2, h3]
  have hsum_comp := abstract_completion_sum E.avgStateOne (CFC.sqrt E.avgStateOne)
    (personickOperator E z) (weightedLabelOp E z) N zHat hR2 (personickOperator_sylvester E z)
  rw [hexpand, optimalScalarRisk]
  linarith

/-- The spectral PVM of the Personick operator `L` (Proposition 2.3, `prop:personick`). -/
noncomputable def personickSpectralPOVM (E : FiniteEnsemble X ι) (z : X → ℝ) : POVM ι ι :=
  let hL := isHermitian_personickOperator E z
  POVM.basis.comap (hL.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ
    (Unitary.star_mem hL.eigenvectorUnitary.2)

/-- Eigenvalue decoder associated with `personickSpectralPOVM`. -/
noncomputable def personickSpectralEst (E : FiniteEnsemble X ι) (z : X → ℝ) : ι → ℝ :=
  (isHermitian_personickOperator E z).eigenvalues

/-- Proposition 2.3 (`prop:personick`): `optimalScalarRisk E z` is the minimum mean-square
risk over all scalar estimation strategies, attained by the spectral PVM of `personickOperator`. -/
theorem personick_optimal_scalar_estimator (E : FiniteEnsemble X ι) (z : X → ℝ) :
    (∀ {W : Type*} [Fintype W] (N : POVM W ι) (zHat : W → ℝ),
      optimalScalarRisk E z ≤ scalarRisk E N z zHat) ∧
    scalarRisk E (personickSpectralPOVM E z) z (personickSpectralEst E z) =
      optimalScalarRisk E z := by
  let L := personickOperator E z
  let hL := isHermitian_personickOperator E z
  let R := CFC.sqrt E.avgStateOne
  have hR_herm : R.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  constructor
  · intro W _ N zHat
    rw [scalarRisk_eq_optimalScalarRisk_add]
    have hrem : 0 ≤ ∑ w : W,
        (R * ((zHat w : ℂ) • 1 - L) * N.effect w * ((zHat w : ℂ) • 1 - L) * R).trace.re := by
      refine Finset.sum_nonneg fun w _ ↦ ?_
      let A := ((zHat w : ℂ) • 1 - L) * R
      have hAherm : Aᴴ = R * ((zHat w : ℂ) • 1 - L) := by
        dsimp only [A]
        rw [conjTranspose_mul, hR_herm.eq, conjTranspose_sub, conjTranspose_smul,
          conjTranspose_one, Complex.star_def, Complex.conj_ofReal, hL.eq]
      have hpsd : (Aᴴ * N.effect w * A).PosSemidef :=
        (N.posSemidef w).conjTranspose_mul_mul_same A
      have hmat : R * ((zHat w : ℂ) • 1 - L) * N.effect w * ((zHat w : ℂ) • 1 - L) * R =
          Aᴴ * N.effect w * A := by
        rw [hAherm]
        simp only [A, Matrix.mul_assoc]
      rw [hmat]
      exact (Complex.nonneg_iff.mp hpsd.trace_nonneg).1
    linarith
  · rw [scalarRisk_eq_optimalScalarRisk_add]
    have hzero : ∀ i : ι,
        (((personickSpectralEst E z i : ℂ) • (1 : Matrix ι ι ℂ) - L) *
          (personickSpectralPOVM E z).effect i) = 0 := by
      intro i
      let U : Matrix ι ι ℂ := hL.eigenvectorUnitary
      have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hL.eigenvectorUnitary
      have hspec : L = U * diagonal (fun j ↦ (hL.eigenvalues j : ℂ)) * Uᴴ := by
        conv_lhs => rw [show L = personickOperator E z from rfl, hL.spectral_theorem]
        rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
        rfl
      have heff : (personickSpectralPOVM E z).effect i = U * single i i 1 * Uᴴ := by
        simp [personickSpectralPOVM, POVM.comap, POVM.basis_effect, U]
      rw [heff, sub_mul, Matrix.smul_mul, Matrix.one_mul, hspec]
      have hmul : (U * diagonal (fun j ↦ (hL.eigenvalues j : ℂ)) * Uᴴ) * (U * single i i 1 * Uᴴ) =
          U * (diagonal (fun j ↦ (hL.eigenvalues j : ℂ)) * single i i 1) * Uᴴ := by
        calc (U * diagonal (fun j ↦ (hL.eigenvalues j : ℂ)) * Uᴴ) * (U * single i i 1 * Uᴴ)
            = U * diagonal (fun j ↦ (hL.eigenvalues j : ℂ)) * (Uᴴ * U) * single i i 1 * Uᴴ := by
              simp only [Matrix.mul_assoc]
          _ = U * (diagonal (fun j ↦ (hL.eigenvalues j : ℂ)) * single i i 1) * Uᴴ := by
              simp only [hU2, Matrix.mul_one, Matrix.mul_assoc]
      rw [hmul]
      have hds : diagonal (fun j ↦ (hL.eigenvalues j : ℂ)) * single i i 1 =
          (hL.eigenvalues i : ℂ) • single i i 1 := by
        ext r c
        simp only [diagonal_mul, Matrix.smul_apply, smul_eq_mul, single]
        by_cases hrc : i = r ∧ i = c
        · simp [hrc.1]
        · simp [hrc]
      rw [hds, Matrix.mul_smul, Matrix.smul_mul]
      exact sub_self _
    have hsum0 : ∑ i : ι,
        (R * ((personickSpectralEst E z i : ℂ) • 1 - L) * (personickSpectralPOVM E z).effect i *
          ((personickSpectralEst E z i : ℂ) • 1 - L) * R).trace.re = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hz := hzero i
      have hmat :
          R * ((personickSpectralEst E z i : ℂ) • 1 - L) * (personickSpectralPOVM E z).effect i *
            ((personickSpectralEst E z i : ℂ) • 1 - L) * R = 0 := by
        calc R * ((personickSpectralEst E z i : ℂ) • 1 - L) *
                (personickSpectralPOVM E z).effect i *
                ((personickSpectralEst E z i : ℂ) • 1 - L) * R
            = R * (((personickSpectralEst E z i : ℂ) • 1 - L) *
                (personickSpectralPOVM E z).effect i) *
                ((personickSpectralEst E z i : ℂ) • 1 - L) * R := by
              simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hz, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
      rw [hmat, trace_zero, Complex.zero_re]
    rw [hsum0, add_zero]

/-- Theorem 2.4 (`thm:factor-two`), core inequality: the single-copy PGM quadratic risk is at
most twice `optimalScalarRisk E z`. -/
theorem pgm_risk_le_two_mul_optimalScalarRisk (E : FiniteEnsemble X ι) (z : X → ℝ) :
    scalarRisk E (completedPGMOne E) z z ≤ 2 * optimalScalarRisk E z := by
  let S := weightedLabelOp E z
  let hH := E.isDensityMatrix_avgStateOne.posSemidef.isHermitian
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  let d := hH.eigenvalues
  let Su := Uᴴ * S * U
  have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hSherm : Su.IsHermitian := by
    change (Uᴴ * S * U)ᴴ = Uᴴ * S * U
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      (isHermitian_weightedLabelOp E z).eq, Matrix.mul_assoc]
  -- Step 1: Expand PGM risk (Eq. `eq:pgm-risk-formula`)
  have hpgm :
      scalarRisk E (completedPGMOne E) z z =
      2 * (∑ x : X, E.weight x * (z x) ^ 2) -
        2 * (S * invSqrt E.avgStateOne * S * invSqrt E.avgStateOne).trace.re := by
    rw [scalarRisk]
    have hexp : ∀ x y : X,
        E.weight x * (completedPGMOne E).densityProb (E.state x) y * (z x - z y) ^ 2 =
        E.weight x * (completedPGMOne E).densityProb (E.state x) y * (z x) ^ 2 -
          2 * (z x * z y * (E.weight x * (completedPGMOne E).densityProb (E.state x) y)) +
          E.weight x * (completedPGMOne E).densityProb (E.state x) y * (z y) ^ 2 := by
      intro x y; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 :
        ∑ x : X, ∑ y : X,
          E.weight x * (completedPGMOne E).densityProb (E.state x) y * (z x) ^ 2 =
        ∑ x : X, E.weight x * (z x) ^ 2 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hmul :
          ∑ y : X, E.weight x * (completedPGMOne E).densityProb (E.state x) y * (z x) ^ 2 =
          (E.weight x * (z x) ^ 2) * ∑ y : X, (completedPGMOne E).densityProb (E.state x) y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ by ring
      rw [hmul, (completedPGMOne E).sum_densityProb, (E.isDensityMatrix x).trace_eq_one,
        Complex.one_re, mul_one]
    have h3 :
        ∑ x : X, ∑ y : X,
          E.weight x * (completedPGMOne E).densityProb (E.state x) y * (z y) ^ 2 =
        ∑ y : X, E.weight y * (z y) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.sum_mul, completedPGMOne_marginal]
    have h2 :
        ∑ x : X, ∑ y : X,
          2 * (z x * z y * (E.weight x * (completedPGMOne E).densityProb (E.state x) y)) =
        2 * (S * invSqrt E.avgStateOne * S * invSqrt E.avgStateOne).trace.re := by
      simp_rw [← Finset.mul_sum]
      congr 1
      have hterm : ∀ x y : X,
          z x * z y * (E.weight x * (completedPGMOne E).densityProb (E.state x) y) =
          (((E.weight x * z x) • E.state x) * invSqrt E.avgStateOne *
            ((E.weight y * z y) • E.state y) * invSqrt E.avgStateOne).trace.re := by
        intro x y
        rw [completedPGMOne_joint_eq]
        simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul]
        have hcyc :
            (invSqrt E.avgStateOne * E.state y * invSqrt E.avgStateOne * E.state x).trace =
            (E.state x * invSqrt E.avgStateOne * E.state y * invSqrt E.avgStateOne).trace := by
          rw [trace_mul_comm
            (invSqrt E.avgStateOne * E.state y * invSqrt E.avgStateOne) (E.state x)]
          simp only [Matrix.mul_assoc]
        rw [hcyc]
        ring
      simp_rw [hterm, ← Complex.re_sum, ← trace_sum]
      congr 2
      have hprodS :
          S * invSqrt E.avgStateOne * S * invSqrt E.avgStateOne =
          ∑ x : X, ∑ y : X,
            (E.weight x * z x) • E.state x * invSqrt E.avgStateOne *
              (E.weight y * z y) • E.state y * invSqrt E.avgStateOne := by
        simp only [S, weightedLabelOp, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
      exact hprodS.symm
    rw [h1, h3, h2]
    ring
  -- Step 2: Evaluate both traces in the eigenbasis of `ρ̄`
  have hS_eq : S = U * Su * Uᴴ := by
    calc S = (U * Uᴴ) * S * (U * Uᴴ) := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
      _ = U * Su * Uᴴ := by simp only [Su, Matrix.mul_assoc]
  have hinv_eq : invSqrt E.avgStateOne =
      U * diagonal (fun i ↦ ((if 0 < d i then (Real.sqrt (d i))⁻¹ else 0 : ℝ) : ℂ)) * Uᴴ :=
    invSqrt_spectral hH
  have hL_eq : personickOperator E z = U * personickDiag d Su * Uᴴ := rfl
  have htr_pgm :
      (S * invSqrt E.avgStateOne * S * invSqrt E.avgStateOne).trace.re =
      ∑ a : ι, ∑ b : ι,
        if 0 < d a ∧ 0 < d b then Complex.normSq (Su a b) / Real.sqrt (d a * d b) else 0 := by
    rw [hS_eq, hinv_eq]
    exact trace_pgm_eigenbasis d U Su hU2 hSherm
  have htr_pers :
      (personickOperator E z * S).trace.re =
      ∑ a : ι, ∑ b : ι,
        if 0 < d a ∧ 0 < d b then 2 * Complex.normSq (Su a b) / (d a + d b) else 0 := by
    rw [hL_eq, hS_eq]
    exact trace_personick_eigenbasis d U Su hU2 hSherm
  -- Step 3: AM-GM comparison `1 / √(d_a d_b) ≥ 2 / (d_a + d_b)`
  have htr_ge :
      (personickOperator E z * S).trace.re ≤
      (S * invSqrt E.avgStateOne * S * invSqrt E.avgStateOne).trace.re := by
    rw [htr_pers, htr_pgm]
    refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
    by_cases hab : 0 < d a ∧ 0 < d b
    · rw [ite_eq_left hab, ite_eq_left hab]
      have hamgm : 2 * Real.sqrt (d a * d b) ≤ d a + d b := by
        have hsq : 0 ≤ (Real.sqrt (d a) - Real.sqrt (d b)) ^ 2 := sq_nonneg _
        rw [Real.sqrt_mul hab.1.le]
        nlinarith [Real.sq_sqrt hab.1.le, Real.sq_sqrt hab.2.le]
      have hinv : 2 / (d a + d b) ≤ 1 / Real.sqrt (d a * d b) := by
        have h1 : 0 < Real.sqrt (d a * d b) := Real.sqrt_pos.mpr (mul_pos hab.1 hab.2)
        have h2 : 0 < d a + d b := add_pos hab.1 hab.2
        rw [div_le_div_iff₀ h2 h1]
        linarith
      have hnn : 0 ≤ Complex.normSq (Su a b) := Complex.normSq_nonneg _
      have hmul := mul_le_mul_of_nonneg_left hinv hnn
      linarith [show Complex.normSq (Su a b) * (2 / (d a + d b)) =
        2 * Complex.normSq (Su a b) / (d a + d b) by ring,
        show Complex.normSq (Su a b) * (1 / Real.sqrt (d a * d b)) =
        Complex.normSq (Su a b) / Real.sqrt (d a * d b) by ring]
    · rw [ite_eq_right hab, ite_eq_right hab]
  rw [hpgm, optimalScalarRisk]
  linarith

/-- Theorem 2.4 (`thm:factor-two`): the single-copy PGM quadratic risk is at most twice the
quadratic risk of any scalar estimation strategy `{N_w}, {ẑ_w}`. -/
theorem factor_two_quadratic_comparison (E : FiniteEnsemble X ι) (z : X → ℝ)
    {W : Type*} [Fintype W] (N : POVM W ι) (zHat : W → ℝ) :
    scalarRisk E (completedPGMOne E) z z ≤ 2 * scalarRisk E N z zHat :=
  (pgm_risk_le_two_mul_optimalScalarRisk E z).trans
    (mul_le_mul_of_nonneg_left ((personick_optimal_scalar_estimator E z).1 N zHat) (by norm_num))

/-- `n`-copy specialization of Theorem 2.4 (`thm:factor-two`) for `completedPGM E n`. -/
theorem factor_two_tensorPow (E : FiniteEnsemble X ι) (n : ℕ) (z : X → ℝ)
    {W : Type*} [Fintype W] (N : POVM W (Fin n → ι)) (zHat : W → ℝ) :
    ∑ x : X, ∑ y : X,
        E.weight x * (completedPGM E n).densityProb (tensorPow n (E.state x)) y *
          (z x - z y) ^ 2 ≤
      2 * ∑ x : X, ∑ w : W,
        E.weight x * N.densityProb (tensorPow n (E.state x)) w * (z x - zHat w) ^ 2 := by
  have h := factor_two_quadratic_comparison (E.tensorPowEnsemble n) z N zHat
  simpa only [scalarRisk, completedPGM_eq_one, E.tensorPowEnsemble_weight,
    E.tensorPowEnsemble_state] using h

end QuadraticComparison

end Papers.arxiv_2608_06345
