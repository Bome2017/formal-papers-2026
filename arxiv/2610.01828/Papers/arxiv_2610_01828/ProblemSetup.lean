module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haricharan Balasundaram, V. Arvind
   Rameshwar, "The Asymptotics of Language Model Alignment with Memory", arXiv:2610.01828 (v1),
   https://arxiv.org/abs/2610.01828v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.Softmax.Projection
public import PaperLib.Probability.LargeDeviations.MarkovSanovLDP

import PaperLib.InformationTheory.Entropy.DistributedTesting.Typicality
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Problem Formulation, Tilted Markov Distributions, KL Divergence, and Best-of-$n$

This module formalizes Section 2.1–2.2 and the foundational definitions of Section 2.3–2.4 of
Haricharan Balasundaram and V. Arvind Rameshwar,
*"The Asymptotics of Language Model Alignment with Memory"* (`arXiv:2610.01828v1`):

1. **Markovian LM sequence distribution and decomposed reward** (Assumptions 1 & 2, Eq. (2)–(4)):
   - `markovSeqDist π P m y = π (y 0) * ∏ i : Fin m, P (y i.castSucc) (y i.succ)`, proved to be a
     valid probability distribution (`isProbDist_markovSeqDist`) and bridged to
     `TauCeti.Probability.markovChainLaw` (`markovSeqDist_eq_markovChainLaw`).
   - `decomposedReward r m y = ∑ i : Fin m, r (y i.castSucc) (y i.succ)`, with
     positivity/nonnegativity lemmas and empirical pair-measure identity
     `decomposedReward_eq_sum_seqEmpiricalPairMeasure`.
2. **Exponentially tilted matrix and sequence distribution** (Eq. (5)–(6), Eq. (17)):
   - `tiltedTransitionMatrix P r β = tiltedMatrix P (fun ab ↦ β * r ab.1 ab.2)` (`G_β`),
     preserving irreducibility (`isIrreducible_tiltedTransitionMatrix`) and primitivity
     (`isPrimitive_tiltedTransitionMatrix`).
   - `tiltedPartition`, `expTiltedDist`, and `tiltedSeqDist` (`q_β`), proved to be a probability
     distribution (`isProbDist_tiltedSeqDist`) matching the product formula over `G_β`
     (`tiltedSeqDist_eq_tiltedMatrix`).
3. **Discrete KL divergence, feasibility, and `(KL-RL)` optimality** (Eq. (3)–(4)):
   - Reuses `InformationTheory.discreteKLDiv` (`PaperLib.InformationTheory.Entropy.Shannon`),
     with tilted KL identity `discreteKLDiv_expTiltedDist_eq`.
   - `expectedReward`, `IsKLFeasible`, `isKLFeasible_iff_klDiv_le`, `IsKLRLOptimal`.
4. **Best-of-$n$ sampling distribution and KL divergence bound** (Eq. (Bo-n), Beirami et al.):
   - `bestOfNIndex`, `bestOfNSample`, and `bestOfNDist Q R n` (for `n + 1` i.i.d. draws from `Q`),
     proved to be a probability distribution (`isProbDist_bestOfNDist`), bridged to product
     measures (`bestOfNDist_eq_measureReal_pi`), bounded entrywise by `(n + 1) * Q y`
     (`bestOfNDist_le_succ_mul`), satisfying
     `discreteKLDiv (bestOfNDist Q R n) Q ≤ Real.log (n + 1)`
     (`discreteKLDiv_bestOfNDist_le_log`), and given in closed form `F(y)^(n+1) - F^-(y)^(n+1)`
     under distinct rewards (`bestOfNDist_eq_sub_pow_of_injective`).

## Main declarations

* `Papers.arxiv_2610_01828.markovSeqDist`, `Papers.arxiv_2610_01828.isProbDist_markovSeqDist`,
  `Papers.arxiv_2610_01828.markovSeqDist_eq_markovChainLaw`
* `Papers.arxiv_2610_01828.decomposedReward`,
  `Papers.arxiv_2610_01828.decomposedReward_eq_sum_seqEmpiricalPairMeasure`
* `Papers.arxiv_2610_01828.tiltedTransitionMatrix`,
  `Papers.arxiv_2610_01828.isIrreducible_tiltedTransitionMatrix`,
  `Papers.arxiv_2610_01828.isPrimitive_tiltedTransitionMatrix`
* `Papers.arxiv_2610_01828.tiltedPartition`, `Papers.arxiv_2610_01828.expTiltedDist`,
  `Papers.arxiv_2610_01828.tiltedSeqDist`,
  `Papers.arxiv_2610_01828.tiltedSeqDist_eq_tiltedMatrix`
* `Papers.arxiv_2610_01828.discreteKLDiv_expTiltedDist_eq`,
  `Papers.arxiv_2610_01828.expectedReward`, `Papers.arxiv_2610_01828.IsKLFeasible`,
  `Papers.arxiv_2610_01828.isKLFeasible_iff_klDiv_le`, `Papers.arxiv_2610_01828.IsKLRLOptimal`
* `Papers.arxiv_2610_01828.bestOfNIndex`, `Papers.arxiv_2610_01828.bestOfNSample`,
  `Papers.arxiv_2610_01828.bestOfNDist`, `Papers.arxiv_2610_01828.isProbDist_bestOfNDist`,
  `Papers.arxiv_2610_01828.bestOfNDist_eq_measureReal_pi`,
  `Papers.arxiv_2610_01828.bestOfNDist_le_succ_mul`,
  `Papers.arxiv_2610_01828.discreteKLDiv_bestOfNDist_le_log`,
  `Papers.arxiv_2610_01828.bestOfNDist_eq_sub_pow_of_injective`

## Source correspondence

* `main_content.tex` (Section 2.1–2.2, lines 25–154):
  - Assumption 1, Eq.: `markovSeqDist`,
    `isProbDist_markovSeqDist`, `markovSeqDist_eq_markovChainLaw`.
  - Assumption 2: `decomposedReward`,
    `decomposedReward_pos`, `decomposedReward_eq_sum_seqEmpiricalPairMeasure`.
  - Eq.,:
    `expectedReward`, `IsKLFeasible`, `IsKLRLOptimal`.
  - Eq., Beirami et al. Theorem 3.1: `bestOfNIndex`,
    `bestOfNSample`, `bestOfNDist`, `discreteKLDiv_bestOfNDist_le_log`,
    `bestOfNDist_eq_sub_pow_of_injective`.
  - Eq., Eq.:
    `tiltedTransitionMatrix`, `tiltedPartition`, `expTiltedDist`, `tiltedSeqDist`,
    `tiltedSeqDist_eq_tiltedMatrix`.

## Formalization Notes

None in the definitions of Section 2.1–2.2.
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory InformationTheory Set
open TauCeti.Probability
open scoped ENNReal Matrix NNReal

namespace Papers.arxiv_2610_01828

/-! ### 1. Markovian LM sequence distribution and decomposed reward -/

section MarkovSequenceAndReward

variable {Y : Type*}

/-- Finite-horizon Markov sequence probability distribution
`Q(y^{m+1}) = π(y 0) * ∏ i : Fin m, P(y i, y (i + 1))` (Eq. `eqn:Q_definition`). -/
def markovSeqDist (π : Y → ℝ) (P : Matrix Y Y ℝ) (m : ℕ) (y : Fin (m + 1) → Y) : ℝ :=
  π (y 0) * ∏ i : Fin m, P (y i.castSucc) (y i.succ)

/-- Definitional expansion of `markovSeqDist`. -/
theorem markovSeqDist_def (π : Y → ℝ) (P : Matrix Y Y ℝ) (m : ℕ) (y : Fin (m + 1) → Y) :
    markovSeqDist π P m y = π (y 0) * ∏ i : Fin m, P (y i.castSucc) (y i.succ) := rfl

/-- Nonnegativity of `markovSeqDist` whenever `π` and `P` are entrywise nonnegative. -/
theorem markovSeqDist_nonneg {π : Y → ℝ} {P : Matrix Y Y ℝ}
    (hπ : ∀ a, 0 ≤ π a) (hP : ∀ a b, 0 ≤ P a b) (m : ℕ) (y : Fin (m + 1) → Y) :
    0 ≤ markovSeqDist π P m y :=
  mul_nonneg (hπ (y 0)) (Finset.prod_nonneg fun i _ ↦ hP (y i.castSucc) (y i.succ))

/-- Total mass of `markovSeqDist` over `Fin (m + 1) → Y` equals `∑ a, π a` when `P` has unit
row sums. -/
theorem sum_markovSeqDist [Fintype Y] (π : Y → ℝ) {P : Matrix Y Y ℝ}
    (hP : ∀ a, ∑ b : Y, P a b = 1) :
    ∀ m : ℕ, ∑ y : Fin (m + 1) → Y, markovSeqDist π P m y = ∑ a : Y, π a
  | 0 => by
    have heq := Fintype.sum_equiv (Equiv.funUnique (Fin 1) Y)
      (fun y : Fin 1 → Y ↦ markovSeqDist π P 0 y) π (fun y ↦ by simp [markovSeqDist_def])
    exact heq
  | m + 1 => by
    have hcons : ∀ (a : Y) (v : Fin (m + 1) → Y),
        markovSeqDist π P (m + 1) (Fin.cons a v) =
          π a * (P a (v 0) * ∏ i : Fin m, P (v i.castSucc) (v i.succ)) := fun a v ↦ by
      rw [markovSeqDist_def, Fin.cons_zero, Fin.prod_univ_succ]
      simp [Fin.castSucc_succ]
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 2) ↦ Y))
      (fun p : Y × (Fin (m + 1) → Y) ↦
        π p.1 * (P p.1 (p.2 0) * ∏ i : Fin m, P (p.2 i.castSucc) (p.2 i.succ)))
      (fun y : Fin (m + 2) → Y ↦ markovSeqDist π P (m + 1) y)
      (fun ⟨a, v⟩ ↦ (hcons a v).symm)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only
    rw [← Finset.mul_sum]
    have hrec : ∑ v : Fin (m + 1) → Y,
        P a (v 0) * ∏ i : Fin m, P (v i.castSucc) (v i.succ) =
        ∑ b : Y, P a b :=
      sum_markovSeqDist (fun b ↦ P a b) hP m
    rw [hrec, hP a, mul_one]

/-- `markovSeqDist π P m` is a valid probability distribution on `Fin (m + 1) → Y` whenever
`IsProbDist π` and `IsStochasticMatrix P`. -/
theorem isProbDist_markovSeqDist [Fintype Y] {π : Y → ℝ} {P : Matrix Y Y ℝ}
    (hπ : IsProbDist π) (hP : IsStochasticMatrix P) (m : ℕ) :
    IsProbDist (markovSeqDist π P m) :=
  ⟨markovSeqDist_nonneg hπ.nonneg hP.nonneg m,
    (sum_markovSeqDist π hP.row_sum m).trans hπ.sum_eq_one⟩

/-- Bridge identifying `markovSeqDist π P m y` with the finite-prefix marginal of
`TauCeti.Probability.markovChainLaw`. -/
theorem markovSeqDist_eq_markovChainLaw [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {π : Y → ℝ} (hπ : IsProbDist π) {P : Matrix Y Y ℝ} (hP : IsStochasticMatrix P)
    (m : ℕ) (y : Fin (m + 1) → Y) :
    ENNReal.ofReal (markovSeqDist π P m y) =
      ((markovChainLaw hπ.toPMF.toMeasure (markovKernelOfMatrix P hP)).map
        (fun x (i : Fin (m + 1)) ↦ x i.1)) {y} :=
  (markovChainLaw_prefix_singleton_eq_ofReal π hπ P hP m y).symm

/-- Decomposed Markov sequence reward `r(y^{m+1}) = ∑ i : Fin m, r (y i) (y (i + 1))`
(Assumption `assump:reward_decomposition`). -/
def decomposedReward (r : Matrix Y Y ℝ) (m : ℕ) (y : Fin (m + 1) → Y) : ℝ :=
  ∑ i : Fin m, r (y i.castSucc) (y i.succ)

/-- Definitional expansion of `decomposedReward`. -/
theorem decomposedReward_def (r : Matrix Y Y ℝ) (m : ℕ) (y : Fin (m + 1) → Y) :
    decomposedReward r m y = ∑ i : Fin m, r (y i.castSucc) (y i.succ) := rfl

/-- Nonnegativity of `decomposedReward` when local rewards are nonnegative. -/
theorem decomposedReward_nonneg {r : Matrix Y Y ℝ} (hr : ∀ a b, 0 ≤ r a b)
    (m : ℕ) (y : Fin (m + 1) → Y) : 0 ≤ decomposedReward r m y :=
  Finset.sum_nonneg fun i _ ↦ hr (y i.castSucc) (y i.succ)

/-- Strict positivity of `decomposedReward` on positive-length horizons `m ≥ 1` when local rewards
are strictly positive. -/
theorem decomposedReward_pos {r : Matrix Y Y ℝ} (hr : ∀ a b, 0 < r a b)
    {m : ℕ} (hm : 0 < m) (y : Fin (m + 1) → Y) : 0 < decomposedReward r m y := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact Finset.sum_pos (fun i _ ↦ hr (y i.castSucc) (y i.succ)) Finset.univ_nonempty

/-- Identity expressing `decomposedReward r (m + 1) y` in terms of the prefix empirical pair
measure `seqEmpiricalPairMeasure y` (Eq. `eqn:S_m_continuous_defn`). -/
theorem decomposedReward_eq_sum_seqEmpiricalPairMeasure [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (r : Matrix Y Y ℝ) (m : ℕ) (y : Fin (m + 2) → Y) :
    decomposedReward r (m + 1) y =
      ((m + 1 : ℕ) : ℝ) * ∑ a : Y, ∑ b : Y,
        (seqEmpiricalPairMeasure y : Measure (Y × Y)).real {(a, b)} * r a b := by
  classical
  simp_rw [ProbabilityMeasure.measureReal_eq_coe_coeFn,
    @seqEmpiricalPairMeasure_real_singleton Y _ _ (Classical.decEq Y)]
  have hm_pos : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  symm
  calc ((m + 1 : ℕ) : ℝ) *
        (∑ a : Y, ∑ b : Y,
          (((m + 1 : ℕ) : ℝ)⁻¹ *
            ∑ k : Fin (m + 1), if y k.castSucc = a ∧ y k.succ = b then (1 : ℝ) else 0) * r a b)
      = ∑ a : Y, ∑ b : Y,
          ∑ k : Fin (m + 1), if y k.castSucc = a ∧ y k.succ = b then r a b else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hm_pos, one_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs <;> simp [zero_mul, one_mul]
    _ = ∑ a : Y, ∑ k : Fin (m + 1),
          ∑ b : Y, if y k.castSucc = a ∧ y k.succ = b then r a b else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k : Fin (m + 1), ∑ a : Y,
          ∑ b : Y, if y k.castSucc = a ∧ y k.succ = b then r a b else 0 := Finset.sum_comm
    _ = decomposedReward r (m + 1) y := by
          rw [decomposedReward_def]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [ite_and]

end MarkovSequenceAndReward

/-! ### 2. Exponentially tilted matrix `G_β` and sequence distribution `q_β` -/

section TiltedMatrixAndDistributions

variable {Y : Type*}

/-- Exponentially tilted transition matrix `(G_β)_{ij} = P_{ij} * exp (β * r_{ij})`
(Eq. `eqn:G_beta_definition`). -/
noncomputable def tiltedTransitionMatrix (P r : Matrix Y Y ℝ) (β : ℝ) : Matrix Y Y ℝ :=
  tiltedMatrix P (fun ab ↦ β * r ab.1 ab.2)

/-- Definitional expansion of `tiltedTransitionMatrix`. -/
theorem tiltedTransitionMatrix_def (P r : Matrix Y Y ℝ) (β : ℝ) :
    tiltedTransitionMatrix P r β = tiltedMatrix P (fun ab ↦ β * r ab.1 ab.2) := rfl

/-- Entrywise evaluation of `tiltedTransitionMatrix`. -/
@[simp]
theorem tiltedTransitionMatrix_apply (P r : Matrix Y Y ℝ) (β : ℝ) (i j : Y) :
    tiltedTransitionMatrix P r β i j = P i j * Real.exp (β * r i j) := rfl

/-- Entrywise nonnegativity of `tiltedTransitionMatrix P r β` when `P` is nonnegative. -/
theorem tiltedTransitionMatrix_nonneg {P : Matrix Y Y ℝ} (hP : ∀ i j, 0 ≤ P i j)
    (r : Matrix Y Y ℝ) (β : ℝ) (i j : Y) :
    0 ≤ tiltedTransitionMatrix P r β i j :=
  tiltedMatrix_nonneg hP (fun ab ↦ β * r ab.1 ab.2) i j

/-- Exponential tilting preserves irreducibility of `P`. -/
theorem isIrreducible_tiltedTransitionMatrix [Finite Y] [Nonempty Y]
    {P : Matrix Y Y ℝ} (hP : P.IsIrreducible) (r : Matrix Y Y ℝ) (β : ℝ) :
    (tiltedTransitionMatrix P r β).IsIrreducible :=
  isIrreducible_tiltedMatrix hP (fun ab ↦ β * r ab.1 ab.2)

/-- Exponential tilting preserves primitivity (irreducibility + aperiodicity) of `P`
(used in Theorem `thm:p_expression` and Lemma `lem:G_beta_perron_frobenius`). -/
theorem isPrimitive_tiltedTransitionMatrix [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {P : Matrix Y Y ℝ} (hP : P.IsPrimitive) (r : Matrix Y Y ℝ) (β : ℝ) :
    (tiltedTransitionMatrix P r β).IsPrimitive := by
  obtain ⟨hP_nn, k, hk, hpos⟩ := hP
  let c : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun ab : Y × Y ↦ β * r ab.1 ab.2)
  have hc_pos : 0 < Real.exp c := Real.exp_pos c
  have hdom : ∀ i j, Real.exp c * P i j ≤ tiltedTransitionMatrix P r β i j := fun i j ↦ by
    rw [tiltedTransitionMatrix_apply, mul_comm (Real.exp c)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (Finset.inf'_le (fun ab : Y × Y ↦ β * r ab.1 ab.2)
        (Finset.mem_univ (i, j)))) (hP_nn i j)
  have hpow_dom : ∀ m : ℕ, ∀ i j,
      Real.exp c ^ m * (P ^ m) i j ≤ (tiltedTransitionMatrix P r β ^ m) i j := by
    intro m
    induction m with
    | zero =>
      intro i j
      simp [Matrix.one_apply]
    | succ m ih =>
      intro i j
      rw [pow_succ P m, pow_succ (tiltedTransitionMatrix P r β) m,
        Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      calc Real.exp c ^ (m + 1) * ((P ^ m) i l * P l j)
          = (Real.exp c ^ m * (P ^ m) i l) * (Real.exp c * P l j) := by ring
        _ ≤ (tiltedTransitionMatrix P r β ^ m) i l * tiltedTransitionMatrix P r β l j :=
            mul_le_mul (ih i l) (hdom l j) (mul_nonneg hc_pos.le (hP_nn l j))
              (pow_apply_nonneg (tiltedTransitionMatrix_nonneg hP_nn r β) m i l)
  refine ⟨tiltedTransitionMatrix_nonneg hP_nn r β, k, hk, fun i j ↦ ?_⟩
  exact lt_of_lt_of_le (mul_pos (pow_pos hc_pos k) (hpos i j)) (hpow_dom k i j)

section GeneralTilt

variable {α : Type*} [Fintype α]

/-- Partition function `∑ z : α, Q z * exp (β * R z)` normalizing the exponentially tilted
distribution. -/
noncomputable def tiltedPartition (Q R : α → ℝ) (β : ℝ) : ℝ :=
  ∑ z : α, Q z * Real.exp (β * R z)

/-- Definitional expansion of `tiltedPartition`. -/
theorem tiltedPartition_def (Q R : α → ℝ) (β : ℝ) :
    tiltedPartition Q R β = ∑ z : α, Q z * Real.exp (β * R z) := rfl

/-- Strict positivity of `tiltedPartition Q R β` whenever `Q` is a probability distribution. -/
theorem tiltedPartition_pos {Q : α → ℝ} (hQ : IsProbDist Q) (R : α → ℝ) (β : ℝ) :
    0 < tiltedPartition Q R β := by
  obtain ⟨z₀, hz₀⟩ := hQ.exists_pos
  exact Finset.sum_pos' (fun z _ ↦ mul_nonneg (hQ.nonneg z) (Real.exp_pos _).le)
    ⟨z₀, Finset.mem_univ z₀, mul_pos hz₀ (Real.exp_pos _)⟩

/-- Exponentially tilted probability distribution `q_β(y) = Q(y) exp(β R(y)) / Z(β)`
(Eq. `eqn:Q_general`). -/
noncomputable def expTiltedDist (Q R : α → ℝ) (β : ℝ) (y : α) : ℝ :=
  Q y * Real.exp (β * R y) / tiltedPartition Q R β

/-- Definitional expansion of `expTiltedDist`. -/
theorem expTiltedDist_def (Q R : α → ℝ) (β : ℝ) (y : α) :
    expTiltedDist Q R β y = Q y * Real.exp (β * R y) / tiltedPartition Q R β := rfl

/-- Nonnegativity of `expTiltedDist`. -/
theorem expTiltedDist_nonneg {Q : α → ℝ} (hQ : IsProbDist Q) (R : α → ℝ) (β : ℝ) (y : α) :
    0 ≤ expTiltedDist Q R β y :=
  div_nonneg (mul_nonneg (hQ.nonneg y) (Real.exp_pos _).le) (tiltedPartition_pos hQ R β).le

/-- `expTiltedDist Q R β` is a valid probability distribution on `α`. -/
theorem isProbDist_expTiltedDist {Q : α → ℝ} (hQ : IsProbDist Q) (R : α → ℝ) (β : ℝ) :
    IsProbDist (expTiltedDist Q R β) :=
  ⟨expTiltedDist_nonneg hQ R β, by
    simp_rw [expTiltedDist_def, ← Finset.sum_div, ← tiltedPartition_def]
    exact div_self (tiltedPartition_pos hQ R β).ne'⟩

/-- Support equivalence: `expTiltedDist Q R β y = 0` iff `Q y = 0`. -/
theorem expTiltedDist_eq_zero_iff {Q : α → ℝ} (hQ : IsProbDist Q) (R : α → ℝ) (β : ℝ) (y : α) :
    expTiltedDist Q R β y = 0 ↔ Q y = 0 := by
  rw [expTiltedDist_def, div_eq_zero_iff, mul_eq_zero]
  simp [(Real.exp_pos _).ne', (tiltedPartition_pos hQ R β).ne']

end GeneralTilt

/-- KL-constrained RL exponentially tilted sequence distribution `q_β` on `Fin (m + 1) → Y`
(Theorem `thm:q_expression`). -/
noncomputable def tiltedSeqDist [Fintype Y] (π : Y → ℝ) (P r : Matrix Y Y ℝ) (β : ℝ)
    (m : ℕ) (y : Fin (m + 1) → Y) : ℝ :=
  expTiltedDist (markovSeqDist π P m) (decomposedReward r m) β y

/-- Definitional expansion of `tiltedSeqDist`. -/
theorem tiltedSeqDist_def [Fintype Y] (π : Y → ℝ) (P r : Matrix Y Y ℝ) (β : ℝ)
    (m : ℕ) (y : Fin (m + 1) → Y) :
    tiltedSeqDist π P r β m y =
      expTiltedDist (markovSeqDist π P m) (decomposedReward r m) β y := rfl

/-- `tiltedSeqDist` is a probability distribution on `Fin (m + 1) → Y`. -/
theorem isProbDist_tiltedSeqDist [Fintype Y] {π : Y → ℝ} {P : Matrix Y Y ℝ}
    (hπ : IsProbDist π) (hP : IsStochasticMatrix P) (r : Matrix Y Y ℝ) (β : ℝ) (m : ℕ) :
    IsProbDist (tiltedSeqDist π P r β m) :=
  isProbDist_expTiltedDist (isProbDist_markovSeqDist hπ hP m) (decomposedReward r m) β

/-- Product factorization of the numerator `Q(y) exp(β r(y))` in terms of `tiltedTransitionMatrix`
(Eq. (17) in proof of Theorem `thm:q_expression`). -/
theorem markovSeqDist_mul_exp_decomposedReward (π : Y → ℝ) (P r : Matrix Y Y ℝ) (β : ℝ)
    (m : ℕ) (y : Fin (m + 1) → Y) :
    markovSeqDist π P m y * Real.exp (β * decomposedReward r m y) =
      markovSeqDist π (tiltedTransitionMatrix P r β) m y := by
  rw [markovSeqDist_def, decomposedReward_def, Finset.mul_sum, Real.exp_sum,
    markovSeqDist_def]
  simp_rw [tiltedTransitionMatrix_apply, Finset.prod_mul_distrib]
  ring

/-- Explicit matrix-product formula for `tiltedSeqDist` (Theorem `thm:q_expression`). -/
theorem tiltedSeqDist_eq_tiltedMatrix [Fintype Y] (π : Y → ℝ) (P r : Matrix Y Y ℝ) (β : ℝ)
    (m : ℕ) (y : Fin (m + 1) → Y) :
    tiltedSeqDist π P r β m y =
      markovSeqDist π (tiltedTransitionMatrix P r β) m y /
        ∑ z : Fin (m + 1) → Y, markovSeqDist π (tiltedTransitionMatrix P r β) m z := by
  rw [tiltedSeqDist_def, expTiltedDist_def, tiltedPartition_def,
    markovSeqDist_mul_exp_decomposedReward]
  congr 1
  exact Finset.sum_congr rfl fun z _ ↦ markovSeqDist_mul_exp_decomposedReward π P r β m z

end TiltedMatrixAndDistributions

/-! ### 3. Discrete KL divergence, feasibility, and `(KL-RL)` optimality -/

section DiscreteKLAndOptimization

variable {α : Type*} [Fintype α]

/-- Expected reward `∑ y : α, q y * R y` under distribution `q`
(Eq. `eqn:expected_reward_expression`). -/
def expectedReward (q R : α → ℝ) : ℝ := ∑ y : α, q y * R y

/-- Definitional expansion of `expectedReward`. -/
theorem expectedReward_def (q R : α → ℝ) : expectedReward q R = ∑ y : α, q y * R y := rfl

/-- Closed-form KL divergence of an exponentially tilted distribution:
`discreteKLDiv (expTiltedDist Q R β) Q = β * expectedReward (expTiltedDist Q R β) R - log Z(β)`. -/
theorem discreteKLDiv_expTiltedDist_eq {Q : α → ℝ} (hQ : IsProbDist Q) (R : α → ℝ) (β : ℝ) :
    discreteKLDiv (expTiltedDist Q R β) Q =
      β * expectedReward (expTiltedDist Q R β) R - Real.log (tiltedPartition Q R β) := by
  have hZ : 0 < tiltedPartition Q R β := tiltedPartition_pos hQ R β
  have hq : IsProbDist (expTiltedDist Q R β) := isProbDist_expTiltedDist hQ R β
  rw [discreteKLDiv_eq_sum, expectedReward_def, Finset.mul_sum]
  have hterm : ∀ y : α,
      expTiltedDist Q R β y * Real.log (expTiltedDist Q R β y / Q y) =
        expTiltedDist Q R β y * (β * R y) -
          expTiltedDist Q R β y * Real.log (tiltedPartition Q R β) := by
    intro y
    by_cases hQy : Q y = 0
    · have hqy0 : expTiltedDist Q R β y = 0 := (expTiltedDist_eq_zero_iff hQ R β y).mpr hQy
      simp [hqy0]
    · have hratio : expTiltedDist Q R β y / Q y = Real.exp (β * R y) / tiltedPartition Q R β := by
        rw [expTiltedDist_def]
        field_simp [hQy, hZ.ne']
      rw [hratio, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
      ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hq.sum_eq_one, one_mul]
  congr 1
  exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- Feasibility predicate for `(KL-RL)` (Eq. `eqn:optimization_problem`): `q` is a probability
distribution absolutely continuous with respect to `Q` and with `discreteKLDiv q Q ≤ bound`. -/
def IsKLFeasible (q Q : α → ℝ) (bound : ℝ) : Prop :=
  IsProbDist q ∧ (∀ y : α, Q y = 0 → q y = 0) ∧ discreteKLDiv q Q ≤ bound

/-- Definitional expansion of `IsKLFeasible`. -/
theorem isKLFeasible_def (q Q : α → ℝ) (bound : ℝ) :
    IsKLFeasible q Q bound =
      (IsProbDist q ∧ (∀ y : α, Q y = 0 → q y = 0) ∧ discreteKLDiv q Q ≤ bound) := rfl

@[simp]
theorem isKLFeasible_iff (q Q : α → ℝ) (bound : ℝ) :
    IsKLFeasible q Q bound ↔
      IsProbDist q ∧ (∀ y : α, Q y = 0 → q y = 0) ∧ discreteKLDiv q Q ≤ bound := Iff.rfl

private lemma ofReal_discreteKLDiv_eq_klDiv [MeasurableSpace α] [MeasurableSingletonClass α]
    {q Q : α → ℝ} (hq : IsProbDist q) (hQ : IsProbDist Q) (hsupp : ∀ y, Q y = 0 → q y = 0) :
    ENNReal.ofReal (discreteKLDiv q Q) = klDiv hq.toPMF.toMeasure hQ.toPMF.toMeasure := by
  have hq_eq : hq.toPMF = PaperLib.InformationTheory.probOfVec q hq.nonneg hq.sum_eq_one :=
    PMF.ext fun y ↦ by simp [IsProbDist.toPMF_def, PaperLib.InformationTheory.probOfVec_def]
  have hQ_eq : hQ.toPMF = PaperLib.InformationTheory.probOfVec Q hQ.nonneg hQ.sum_eq_one :=
    PMF.ext fun y ↦ by simp [IsProbDist.toPMF_def, PaperLib.InformationTheory.probOfVec_def]
  rw [hq_eq, hQ_eq, PaperLib.InformationTheory.klDiv_probOfVec_eq_discreteKLDiv q Q
    hq.nonneg hq.sum_eq_one hQ.nonneg hQ.sum_eq_one hsupp]

/-- Bridge equating `IsKLFeasible q Q bound` (for `0 ≤ bound`) with the measure-theoretic
KL divergence bound `klDiv hq.toPMF.toMeasure hQ.toPMF.toMeasure ≤ ENNReal.ofReal bound`. -/
theorem isKLFeasible_iff_klDiv_le [MeasurableSpace α] [MeasurableSingletonClass α]
    {q Q : α → ℝ} (hq : IsProbDist q) (hQ : IsProbDist Q) {bound : ℝ} (hb : 0 ≤ bound) :
    IsKLFeasible q Q bound ↔
      klDiv hq.toPMF.toMeasure hQ.toPMF.toMeasure ≤ ENNReal.ofReal bound := by
  constructor
  · rintro ⟨_, hsupp, hle⟩
    rw [← ofReal_discreteKLDiv_eq_klDiv hq hQ hsupp]
    exact ENNReal.ofReal_le_ofReal hle
  · intro hle
    have hne_top : klDiv hq.toPMF.toMeasure hQ.toPMF.toMeasure ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    have hac : hq.toPMF.toMeasure ≪ hQ.toPMF.toMeasure := (klDiv_ne_top_iff.mp hne_top).1
    have hsupp : ∀ y : α, Q y = 0 → q y = 0 := fun y hQy ↦ by
      have h0 : hQ.toPMF.toMeasure {y} = 0 := by
        simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
          IsProbDist.toPMF_apply, hQy]
      have h1 := hac h0
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
        IsProbDist.toPMF_apply, ENNReal.ofReal_eq_zero] at h1
      exact le_antisymm h1 (hq.nonneg y)
    refine ⟨hq, hsupp, ?_⟩
    rw [← ofReal_discreteKLDiv_eq_klDiv hq hQ hsupp] at hle
    exact (ENNReal.ofReal_le_ofReal_iff hb).mp hle

/-- Optimality predicate for `(KL-RL)` (Eq. `eqn:optimization_problem`): `qStar` is feasible and
maximizes `expectedReward q R` over all feasible distributions `q`. -/
def IsKLRLOptimal (Q R : α → ℝ) (bound : ℝ) (qStar : α → ℝ) : Prop :=
  IsKLFeasible qStar Q bound ∧ ∀ q : α → ℝ, IsKLFeasible q Q bound →
    expectedReward q R ≤ expectedReward qStar R

/-- Definitional expansion of `IsKLRLOptimal`. -/
theorem isKLRLOptimal_def (Q R : α → ℝ) (bound : ℝ) (qStar : α → ℝ) :
    IsKLRLOptimal Q R bound qStar =
      (IsKLFeasible qStar Q bound ∧ ∀ q : α → ℝ, IsKLFeasible q Q bound →
        expectedReward q R ≤ expectedReward qStar R) := rfl

end DiscreteKLAndOptimization

/-! ### 4. Best-of-$n$ sampling distribution and KL divergence bound -/

section BestOfN

variable {α : Type*}

/-- Subset of sample indices `i : Fin (n + 1)` achieving the maximum reward `R (ω i)`. -/
noncomputable def bestOfNMaxSet (R : α → ℝ) {n : ℕ} (ω : Fin (n + 1) → α) :
    Finset (Fin (n + 1)) :=
  let := Classical.decEq ℝ
  Finset.univ.filter fun i : Fin (n + 1) ↦ ∀ j : Fin (n + 1), R (ω j) ≤ R (ω i)

/-- Nonemptiness of `bestOfNMaxSet R ω` on the nonempty finite index set `Fin (n + 1)`. -/
theorem bestOfNMaxSet_nonempty (R : α → ℝ) {n : ℕ} (ω : Fin (n + 1) → α) :
    (bestOfNMaxSet R ω).Nonempty := by
  let := Classical.decEq ℝ
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun k : Fin (n + 1) ↦ R (ω k))
    Finset.univ_nonempty
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun j ↦ hi j (Finset.mem_univ j)⟩⟩

/-- Canonical `argmax_{i ∈ Fin (n + 1)} R (ω i)` index selecting the earliest maximizing draw
in Best-of-`(n + 1)` (Eq. `eqn:best-of-n_definition`). -/
noncomputable def bestOfNIndex (R : α → ℝ) {n : ℕ} (ω : Fin (n + 1) → α) : Fin (n + 1) :=
  (bestOfNMaxSet R ω).min' (bestOfNMaxSet_nonempty R ω)

/-- Definitional expansion of `bestOfNIndex`. -/
theorem bestOfNIndex_def (R : α → ℝ) {n : ℕ} (ω : Fin (n + 1) → α) :
    bestOfNIndex R ω = (bestOfNMaxSet R ω).min' (bestOfNMaxSet_nonempty R ω) := rfl

/-- Maximality property of `bestOfNIndex`: every sample has reward at most
`R (ω (bestOfNIndex R ω))`. -/
theorem le_bestOfNIndex (R : α → ℝ) {n : ℕ} (ω : Fin (n + 1) → α) (j : Fin (n + 1)) :
    R (ω j) ≤ R (ω (bestOfNIndex R ω)) := by
  have hmem : bestOfNIndex R ω ∈ bestOfNMaxSet R ω :=
    Finset.min'_mem (bestOfNMaxSet R ω) (bestOfNMaxSet_nonempty R ω)
  exact (Finset.mem_filter.mp hmem).2 j

/-- Tie-breaking minimality of `bestOfNIndex`: any index strictly preceding `bestOfNIndex R ω`
has strictly smaller reward. -/
theorem lt_of_lt_bestOfNIndex (R : α → ℝ) {n : ℕ} (ω : Fin (n + 1) → α)
    {j : Fin (n + 1)} (hj : j < bestOfNIndex R ω) :
    R (ω j) < R (ω (bestOfNIndex R ω)) := by
  by_contra hle
  push Not at hle
  have hj_max : j ∈ bestOfNMaxSet R ω := Finset.mem_filter.mpr
    ⟨Finset.mem_univ j, fun k ↦ (le_bestOfNIndex R ω k).trans hle⟩
  exact absurd (Finset.min'_le (bestOfNMaxSet R ω) j hj_max) (not_le_of_gt hj)

/-- Characterization of `bestOfNIndex R ω = i` when all sample rewards are pairwise distinct. -/
theorem bestOfNIndex_eq_iff_of_pairwise_ne (R : α → ℝ) {n : ℕ} (ω : Fin (n + 1) → α)
    (hdist : ∀ j k : Fin (n + 1), j ≠ k → R (ω j) ≠ R (ω k)) (i : Fin (n + 1)) :
    bestOfNIndex R ω = i ↔ ∀ j : Fin (n + 1), j ≠ i → R (ω j) < R (ω i) := by
  constructor
  · rintro rfl j hj
    exact lt_of_le_of_ne (le_bestOfNIndex R ω j) (hdist j _ hj)
  · intro hstrict
    have hi_max : i ∈ bestOfNMaxSet R ω := Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, fun j ↦
        if hij : j = i then hij ▸ le_rfl else (hstrict j hij).le⟩
    have hle : bestOfNIndex R ω ≤ i := Finset.min'_le _ i hi_max
    by_contra hne
    have hlt : bestOfNIndex R ω < i := lt_of_le_of_ne hle hne
    exact absurd (le_bestOfNIndex R ω i) (not_le_of_gt (hstrict _ hne))

/-- Selected Best-of-`(n + 1)` output `ω (bestOfNIndex R ω)` (Eq. `eqn:best-of-n_definition`). -/
noncomputable def bestOfNSample (R : α → ℝ) {n : ℕ} (ω : Fin (n + 1) → α) : α :=
  ω (bestOfNIndex R ω)

/-- Definitional expansion of `bestOfNSample`. -/
theorem bestOfNSample_def (R : α → ℝ) {n : ℕ} (ω : Fin (n + 1) → α) :
    bestOfNSample R ω = ω (bestOfNIndex R ω) := rfl

section BestOfNDistProps

variable [Fintype α]

/-- Best-of-`(n + 1)` distribution `q^{best}_{n+1}` on `α` induced by `n + 1` independent draws
from `Q` (Eq. `eqn:best-of-n_definition`). -/
noncomputable def bestOfNDist (Q R : α → ℝ) (n : ℕ) (y : α) : ℝ :=
  let := Classical.decEq α
  ∑ ω : Fin (n + 1) → α, if bestOfNSample R ω = y then ∏ i : Fin (n + 1), Q (ω i) else 0

/-- Definitional expansion of `bestOfNDist`. -/
theorem bestOfNDist_def (Q R : α → ℝ) (n : ℕ) (y : α) :
    bestOfNDist Q R n y =
      let := Classical.decEq α
      ∑ ω : Fin (n + 1) → α, if bestOfNSample R ω = y then ∏ i : Fin (n + 1), Q (ω i) else 0 := rfl

/-- Nonnegativity of `bestOfNDist Q R n`. -/
theorem bestOfNDist_nonneg {Q : α → ℝ} (hQ : IsProbDist Q) (R : α → ℝ) (n : ℕ) (y : α) :
    0 ≤ bestOfNDist Q R n y := by
  classical
  rw [bestOfNDist_def]
  refine Finset.sum_nonneg fun ω _ ↦ ?_
  split_ifs
  · exact Finset.prod_nonneg fun i _ ↦ hQ.nonneg (ω i)
  · exact le_rfl

/-- `bestOfNDist Q R n` is a valid probability distribution on `α`. -/
theorem isProbDist_bestOfNDist {Q : α → ℝ} (hQ : IsProbDist Q) (R : α → ℝ) (n : ℕ) :
    IsProbDist (bestOfNDist Q R n) := by
  classical
  refine ⟨bestOfNDist_nonneg hQ R n, ?_⟩
  simp_rw [bestOfNDist_def]
  rw [Finset.sum_comm]
  have hinner : ∀ ω : Fin (n + 1) → α,
      (∑ y : α, if bestOfNSample R ω = y then ∏ i : Fin (n + 1), Q (ω i) else 0) =
        ∏ i : Fin (n + 1), Q (ω i) := fun ω ↦ by
    rw [Finset.sum_eq_single (bestOfNSample R ω)
      (fun y _ hy ↦ ite_eq_right fun h ↦ absurd h hy.symm)
      (fun hy ↦ absurd (Finset.mem_univ (bestOfNSample R ω)) hy)]
    simp
  simp_rw [hinner]
  rw [← Fintype.sum_pow (fun y : α ↦ Q y) (n + 1), hQ.sum_eq_one, one_pow]

/-- Bridge identifying `bestOfNDist Q R n y` with the pushforward of the product measure
`Measure.pi (fun _ : Fin (n + 1) ↦ hQ.toPMF.toMeasure)` under `bestOfNSample R`. -/
theorem bestOfNDist_eq_measureReal_pi [MeasurableSpace α]
    [MeasurableSingletonClass α] {Q : α → ℝ} (hQ : IsProbDist Q) (R : α → ℝ) (n : ℕ) (y : α) :
    ENNReal.ofReal (bestOfNDist Q R n y) =
      (Measure.pi (fun _ : Fin (n + 1) ↦ hQ.toPMF.toMeasure)) (bestOfNSample R ⁻¹' {y}) := by
  classical
  let μπ := Measure.pi (fun _ : Fin (n + 1) ↦ hQ.toPMF.toMeasure)
  have hpre : (bestOfNSample R ⁻¹' {y} : Set (Fin (n + 1) → α)) =
      ((Finset.univ.filter (fun ω : Fin (n + 1) → α ↦ bestOfNSample R ω = y) :
        Finset (Fin (n + 1) → α)) : Set (Fin (n + 1) → α)) := by
    ext ω; simp
  have hsing : μπ ((Finset.univ.filter (fun ω : Fin (n + 1) → α ↦ bestOfNSample R ω = y) :
      Finset (Fin (n + 1) → α)) : Set (Fin (n + 1) → α)) =
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin (n + 1) → α ↦ bestOfNSample R ω = y), μπ {ω} := by
    simp
  rw [hpre, hsing, Finset.sum_filter]
  have hprod_nn : ∀ ω : Fin (n + 1) → α,
      0 ≤ if bestOfNSample R ω = y then ∏ i : Fin (n + 1), Q (ω i) else 0 := fun ω ↦ by
    split_ifs
    · exact Finset.prod_nonneg fun i _ ↦ hQ.nonneg (ω i)
    · exact le_rfl
  rw [bestOfNDist_def, ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (fun ω _ ↦ hprod_nn ω)]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : bestOfNSample R ω = y
  · simp only [hω, ↓reduceIte]
    have hsing : ({ω} : Set (Fin (n + 1) → α)) =
        Set.pi Set.univ (fun i : Fin (n + 1) ↦ ({ω i} : Set α)) := by
      ext η; simp [funext_iff]
    rw [hsing, Measure.pi_pi]
    simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      IsProbDist.toPMF_apply]
    exact ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hQ.nonneg (ω i))
  · simp [hω]

/-- Pointwise Radon–Nikodym upper bound `bestOfNDist Q R n y ≤ (n + 1) * Q y` for every
`y : α` (Beirami et al. Theorem 3.1). -/
theorem bestOfNDist_le_succ_mul {Q : α → ℝ} (hQ : IsProbDist Q) (R : α → ℝ) (n : ℕ) (y : α) :
    bestOfNDist Q R n y ≤ ((n + 1 : ℕ) : ℝ) * Q y := by
  classical
  let A : Fin (n + 1) → Finset (Fin (n + 1) → α) := fun k ↦
    Finset.univ.filter fun ω ↦ bestOfNIndex R ω = k ∧ ω k = y
  have hcover : (Finset.univ.filter fun ω : Fin (n + 1) → α ↦ bestOfNSample R ω = y) ⊆
      Finset.univ.biUnion A := fun ω hω ↦ by
    refine Finset.mem_biUnion.mpr ⟨bestOfNIndex R ω, Finset.mem_univ _, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ ω, rfl, (Finset.mem_filter.mp hω).2⟩
  have hprod_nn : ∀ ω : Fin (n + 1) → α, 0 ≤ ∏ i : Fin (n + 1), Q (ω i) := fun ω ↦
    Finset.prod_nonneg fun i _ ↦ hQ.nonneg (ω i)
  have hk_le : ∀ k : Fin (n + 1),
      (∑ ω ∈ A k, ∏ i : Fin (n + 1), Q (ω i)) ≤ Q y := by
    intro k
    have hsub : A k ⊆ Finset.univ.filter (fun ω : Fin (n + 1) → α ↦ ω k = y) :=
      fun ω hω ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ ω, (Finset.mem_filter.mp hω).2.2⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ ↦ hprod_nn ω).trans_eq ?_
    let e : (Fin (n + 1) → α) ≃ α × (Fin n → α) :=
      ⟨fun ω ↦ (ω k, fun j ↦ ω (k.succAbove j)),
       fun p ↦ k.insertNth p.1 p.2,
       fun ω ↦ by
         ext i
         induction i using Fin.succAboveCases k with
         | x => simp
         | p j => simp,
       fun ⟨a, η⟩ ↦ by
         simp⟩
    have hequiv : (∑ ω : Fin (n + 1) → α, if ω k = y then ∏ i : Fin (n + 1), Q (ω i) else 0) =
        ∑ p : α × (Fin n → α),
          if p.1 = y then Q p.1 * ∏ j : Fin n, Q (p.2 j) else 0 :=
      Fintype.sum_equiv e
        (fun ω : Fin (n + 1) → α ↦ if ω k = y then ∏ i : Fin (n + 1), Q (ω i) else 0)
        (fun p : α × (Fin n → α) ↦
          if p.1 = y then Q p.1 * ∏ j : Fin n, Q (p.2 j) else 0)
        (fun ω ↦ by
          dsimp [e]
          rw [Fin.prod_univ_succAbove (fun i ↦ Q (ω i)) k])
    have hsum_eq : (∑ ω : Fin (n + 1) → α, if ω k = y then ∏ i : Fin (n + 1), Q (ω i) else 0) =
        Q y := by
      rw [hequiv, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single y
        (fun a _ ha ↦ Finset.sum_eq_zero fun η _ ↦ ite_eq_right fun h ↦ absurd h ha)
        (fun hy ↦ absurd (Finset.mem_univ y) hy)]
      simp_rw [ite_true, ← Finset.mul_sum, ← Fintype.sum_pow (fun a : α ↦ Q a) n,
        hQ.sum_eq_one, one_pow, mul_one]
    rw [Finset.sum_filter]
    exact hsum_eq
  have hbi_le : ∀ s : Finset (Fin (n + 1)),
      (∑ ω ∈ s.biUnion A, ∏ i : Fin (n + 1), Q (ω i)) ≤
        ∑ k ∈ s, ∑ ω ∈ A k, ∏ i : Fin (n + 1), Q (ω i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hk]
      have hunion := Finset.sum_union_inter (s₁ := A k) (s₂ := s.biUnion A)
        (f := fun ω : Fin (n + 1) → α ↦ ∏ i : Fin (n + 1), Q (ω i))
      have hinter_nn : 0 ≤ ∑ ω ∈ A k ∩ s.biUnion A, ∏ i : Fin (n + 1), Q (ω i) :=
        Finset.sum_nonneg fun ω _ ↦ hprod_nn ω
      linarith
  calc bestOfNDist Q R n y
      = ∑ ω ∈ Finset.univ.filter (fun ω : Fin (n + 1) → α ↦ bestOfNSample R ω = y),
          ∏ i : Fin (n + 1), Q (ω i) := by
          rw [bestOfNDist_def, Finset.sum_filter]
    _ ≤ ∑ ω ∈ Finset.univ.biUnion A, ∏ i : Fin (n + 1), Q (ω i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun ω _ _ ↦ hprod_nn ω
    _ ≤ ∑ k : Fin (n + 1), ∑ ω ∈ A k, ∏ i : Fin (n + 1), Q (ω i) :=
          hbi_le Finset.univ
    _ ≤ ∑ _k : Fin (n + 1), Q y := Finset.sum_le_sum fun k _ ↦ hk_le k
    _ = ((n + 1 : ℕ) : ℝ) * Q y := by simp

/-- **Best-of-$n$ KL divergence upper bound** (Beirami et al. Theorem 3.1, cited at Eq. (12)):
`discreteKLDiv (bestOfNDist Q R n) Q ≤ Real.log (n + 1)`. -/
theorem discreteKLDiv_bestOfNDist_le_log {Q : α → ℝ} (hQ : IsProbDist Q) (R : α → ℝ) (n : ℕ) :
    discreteKLDiv (bestOfNDist Q R n) Q ≤ Real.log (n + 1) := by
  have hbest : IsProbDist (bestOfNDist Q R n) := isProbDist_bestOfNDist hQ R n
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [discreteKLDiv_eq_sum]
  calc ∑ y : α, bestOfNDist Q R n y * Real.log (bestOfNDist Q R n y / Q y)
      ≤ ∑ y : α, bestOfNDist Q R n y * Real.log ((n + 1 : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        by_cases hQy : Q y = 0
        · have hby : bestOfNDist Q R n y = 0 := le_antisymm
            ((bestOfNDist_le_succ_mul hQ R n y).trans_eq (by simp [hQy]))
            (hbest.nonneg y)
          simp [hby]
        · have hQy_pos : 0 < Q y := lt_of_le_of_ne (hQ.nonneg y) (Ne.symm hQy)
          by_cases hby0 : bestOfNDist Q R n y = 0
          · simp [hby0]
          · have hby_pos : 0 < bestOfNDist Q R n y :=
              lt_of_le_of_ne (hbest.nonneg y) (Ne.symm hby0)
            refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hby_pos hQy_pos) ?_)
              hby_pos.le
            exact (div_le_iff₀ hQy_pos).mpr (bestOfNDist_le_succ_mul hQ R n y)
    _ = (∑ y : α, bestOfNDist Q R n y) * Real.log ((n + 1 : ℕ) : ℝ) :=
        (Finset.sum_mul _ _ _).symm
    _ = Real.log (n + 1) := by
        rw [hbest.sum_eq_one, one_mul]
        norm_cast

/-- Closed-form Best-of-`(n + 1)` distribution `q^{best}_{n+1}(y) = F(y)^{n+1} - F^-(y)^{n+1}`
whenever `R` is injective on `α` (Beirami et al. Lemma 2.3, cited at Section 6). -/
theorem bestOfNDist_eq_sub_pow_of_injective (Q : α → ℝ) {R : α → ℝ}
    (hR : Function.Injective R) (n : ℕ) (y : α) :
    bestOfNDist Q R n y =
      (∑ z ∈ Finset.univ.filter (fun z : α ↦ R z ≤ R y), Q z) ^ (n + 1) -
        (∑ z ∈ Finset.univ.filter (fun z : α ↦ R z < R y), Q z) ^ (n + 1) := by
  classical
  let A_le : Finset α := Finset.univ.filter (fun z : α ↦ R z ≤ R y)
  let A_lt : Finset α := Finset.univ.filter (fun z : α ↦ R z < R y)
  have hsub : A_lt ⊆ A_le := fun z hz ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ z, le_of_lt (Finset.mem_filter.mp hz).2⟩
  have hmax_le : ∀ ω : Fin (n + 1) → α,
      R (bestOfNSample R ω) ≤ R y ↔ ∀ i : Fin (n + 1), ω i ∈ A_le := fun ω ↦ by
    simp only [bestOfNSample_def, A_le, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h i ↦ (le_bestOfNIndex R ω i).trans h, fun h ↦ h (bestOfNIndex R ω)⟩
  have hmax_lt : ∀ ω : Fin (n + 1) → α,
      R (bestOfNSample R ω) < R y ↔ ∀ i : Fin (n + 1), ω i ∈ A_lt := fun ω ↦ by
    simp only [bestOfNSample_def, A_lt, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h i ↦ lt_of_le_of_lt (le_bestOfNIndex R ω i) h,
      fun h ↦ h (bestOfNIndex R ω)⟩
  have hsum_pow : ∀ S : Finset α,
      (∑ ω : Fin (n + 1) → α,
        if ∀ i : Fin (n + 1), ω i ∈ S then ∏ i : Fin (n + 1), Q (ω i) else 0) =
        (∑ z ∈ S, Q z) ^ (n + 1) := fun S ↦ by
    have heq := Fintype.sum_pow (fun z : S ↦ Q z.1) (n + 1)
    rw [Finset.univ_eq_attach, Finset.sum_attach S Q] at heq
    rw [heq]
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun (p : Fin (n + 1) → S) _ ↦ fun i ↦ (p i).1)
      (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ (p i).2⟩)
      (fun p₁ _ p₂ _ h ↦ funext fun i ↦ Subtype.ext (congr_fun h i))
      (fun ω hω ↦ ⟨fun i ↦ ⟨ω i, (Finset.mem_filter.mp hω).2 i⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hpow_le : (∑ z ∈ A_le, Q z) ^ (n + 1) =
      ∑ ω : Fin (n + 1) → α,
        if R (bestOfNSample R ω) ≤ R y then ∏ i : Fin (n + 1), Q (ω i) else 0 := by
    rw [← hsum_pow A_le]
    exact Finset.sum_congr rfl fun ω _ ↦ by simp [hmax_le ω]
  have hpow_lt : (∑ z ∈ A_lt, Q z) ^ (n + 1) =
      ∑ ω : Fin (n + 1) → α,
        if R (bestOfNSample R ω) < R y then ∏ i : Fin (n + 1), Q (ω i) else 0 := by
    rw [← hsum_pow A_lt]
    exact Finset.sum_congr rfl fun ω _ ↦ by simp [hmax_lt ω]
  rw [hpow_le, hpow_lt, ← Finset.sum_sub_distrib, bestOfNDist_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases heq : bestOfNSample R ω = y
  · simp [heq]
  · have hne : R (bestOfNSample R ω) ≠ R y := fun h ↦ heq (hR h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : R (bestOfNSample R ω) ≤ R y := hlt.le
      simp [heq, h1, hlt]
    · have h1 : ¬ (R (bestOfNSample R ω) ≤ R y) := not_le_of_gt hgt
      have h2 : ¬ (R (bestOfNSample R ω) < R y) := not_lt_of_gt hgt
      simp [heq, h1, h2]

end BestOfNDistProps
end BestOfN
end Papers.arxiv_2610_01828
