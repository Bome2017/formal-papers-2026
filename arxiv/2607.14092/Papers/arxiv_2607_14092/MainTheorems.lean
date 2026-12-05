module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clement Boateng Ampadu, Nicola Fabiano,
   "Path Averaged Polynomial Contractions: A New Generalization of Polynomial Contractions,
   Path-Averaged Contractions, and Banach Contractions", arXiv:2607.14092 (v1),
   https://arxiv.org/abs/2607.14092. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14092.Preliminaries

import Mathlib.Analysis.PSeries

/-!
# Path-Averaged Polynomial Contractions: Fixed-Point Theory and Examples

Formalization of Sections 2 and 3 of Ampadu and Fabiano, *Path Averaged Polynomial Contractions:
A New Generalization of Polynomial Contractions, Path-Averaged Contractions, and Banach
Contractions* (`arXiv:2607.14092v1`), together with counterexamples and repaired bounds for two
proof steps in Section 2.

## Main declarations

- `remark_2_2_i`, `remark_2_2_ii`, `remark_2_2_iii`: specializations of path-averaged polynomial
  contractions to polynomial contractions ($N = 1$), Banach contractions ($N = 1, r = 1$), and
  path-averaged contractions ($r = 1$).
- `theorem_2_3`, `theorem_2_3_existsUnique`: fixed-point existence, uniqueness, and global
  Picard convergence for continuous path-averaged polynomial contractions on nonempty complete
  metric spaces with a uniformly positive lower bound on at least one positive-degree coefficient.
- `proposition_3_1`, `proposition_3_1_with`: every polynomial contraction is a horizon-$1$
  path-averaged polynomial contraction.
- `exampleMap`, `exampleCoeffs`, `example_3_2_dist_T0_T1`, `example_3_2_dist_T0_T2`,
  `example_3_2_not_banach`, `example_3_2_not_contractingWith`, `example_3_2_pair_0_1`,
  `example_3_2_pair_0_2`, `example_3_2_pair_1_2`, `example_3_2_pa_polynomial`,
  `example_3_2_isPAPolynomialContraction`, `example_3_2_fixed_point`: three-point discrete
  metric space witness separating path-averaged polynomial contractions from Banach contractions.
- `proof_step_eq5_counterexample`, `proof_step_eq5_repaired`, `harmonicPartialSum`,
  `HarmonicNat`, `HarmonicNat.toHarmonic`, `harmonicShift`, `continuous_harmonicShift`,
  `proof_step_j_pow_summable_counterexample`, `proof_step_j_pow_repaired`: counterexamples and
  repaired bounds for the pre-horizon recurrence step and the $j > 1$ summability step.

## Source correspondence

- Source file: `PApc.tex` (`arXiv:2607.14092v1`), Sections 2 and 3
- Section 2 (*Path-Averaged Polynomial Contractions*):
  - Specialization remarks: `remark_2_2_i`, `remark_2_2_ii`, `remark_2_2_iii`
  - Fixed-point and global Picard convergence theorem: `theorem_2_3`, `theorem_2_3_existsUnique`
- Section 3 (*Generalization of Polynomial Contractions*):
  - Inclusion of polynomial contractions: `proposition_3_1`, `proposition_3_1_with`
  - Three-point discrete separating example: `exampleMap`, `exampleCoeffs`,
    `example_3_2_dist_T0_T1`, `example_3_2_dist_T0_T2`, `example_3_2_not_banach`,
    `example_3_2_not_contractingWith`, `example_3_2_pair_0_1`, `example_3_2_pair_0_2`,
    `example_3_2_pair_1_2`, `example_3_2_pa_polynomial`,
    `example_3_2_isPAPolynomialContraction`, `example_3_2_fixed_point`
-/

@[expose] public section

open Filter Function PaperLib
open scoped Topology NNReal

namespace Papers.arxiv_2607_14092

/-! ### Specialization Remarks and Main Fixed-Point Theorem -/

/-- Horizon-$1$ specialization: for $\alpha \in (0, 1)$ and degree $r \ge 1$, a horizon-$1$
path-averaged polynomial contraction is equivalent to a polynomial contraction with the same
factor, degree, and coefficient family. -/
theorem remark_2_2_i {X : Type*} [PseudoMetricSpace X] {α : ℝ} {r : ℕ}
    {a : ℕ → X → X → ℝ} {T : X → X} (hα0 : 0 < α) (hα1 : α < 1) (hr : 1 ≤ r) :
    IsPAPolynomialContractionWith α 1 r a T ↔ IsPolynomialContractionWith α r a T :=
  isPAPolynomialContractionWith_one_iff hα0.le hα1 hr

/-- Banach specialization: for $\alpha \in (0, 1)$, a horizon-$1$, degree-$1$ path-averaged
polynomial contraction with $a_0 \equiv 0$ and $a_1 \equiv 1$ coincides with a global
$\alpha$-Lipschitz distance contraction $d(Tx, Ty) \le \alpha \, d(x, y)$. -/
theorem remark_2_2_ii {X : Type*} [PseudoMetricSpace X] {α : ℝ} {T : X → X}
    (hα0 : 0 < α) (hα1 : α < 1) :
    IsPAPolynomialContractionWith α 1 1 (fun i _ _ ↦ if i = 1 then (1 : ℝ) else 0) T ↔
      ∀ x y : X, dist (T x) (T y) ≤ α * dist x y :=
  isPAPolynomialContractionWith_linear_one_iff hα0.le hα1

/-- Path-averaged specialization: a degree-$1$ path-averaged polynomial contraction with
$a_0 \equiv 0$ and $a_1 \equiv 1$ coincides with a path-averaged contraction with the same
factor $\alpha$ and horizon $N$. -/
theorem remark_2_2_iii {X : Type*} [PseudoMetricSpace X] {α : ℝ} {N : ℕ} {T : X → X} :
    IsPAPolynomialContractionWith α N 1 (fun i _ _ ↦ if i = 1 then (1 : ℝ) else 0) T ↔
      IsPathAveragedContractionWith α N T :=
  isPAPolynomialContractionWith_linear_iff

/-- Fixed-point and global Picard convergence theorem for continuous path-averaged polynomial
contractions on a nonempty complete metric space admitting a uniformly positive lower bound
$a_j(x, y) \ge A > 0$ for at least one positive-degree index $j \in \{1, \dots, r\}$. -/
theorem theorem_2_3 {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T : X → X} {α : ℝ} {N r : ℕ} {a : ℕ → X → X → ℝ}
    (hpa : IsPAPolynomialContractionWith α N r a T)
    (hcont : Continuous T)
    (hj : ∃ j ∈ Finset.Icc 1 r, ∃ A > 0, ∀ x y : X, A ≤ a j x y) :
    ∃ zStar : X, (T zStar = zStar ∧ ∀ w : X, T w = w → w = zStar) ∧
      ∀ z₀ : X, Tendsto (picardSeq T z₀) atTop (𝓝 zStar) := by
  let _ := hj
  refine ⟨hpa.paPolynomialFixedPoint T hcont,
    ⟨hpa.isFixedPt_paPolynomialFixedPoint T hcont,
      fun _ hw ↦ hpa.eq_paPolynomialFixedPoint_of_isFixedPt T hcont hw⟩,
    fun z₀ ↦ (hpa.tendsto_iterate_paPolynomialFixedPoint T hcont z₀).congr
      fun n ↦ (picardSeq_eq_iterate T z₀ n).symm⟩

/-- Unique-existence formulation of the fixed-point and global Picard convergence theorem for
continuous path-averaged polynomial contractions. -/
theorem theorem_2_3_existsUnique {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T : X → X} {α : ℝ} {N r : ℕ} {a : ℕ → X → X → ℝ}
    (hpa : IsPAPolynomialContractionWith α N r a T)
    (hcont : Continuous T)
    (hj : ∃ j ∈ Finset.Icc 1 r, ∃ A > 0, ∀ x y : X, A ≤ a j x y) :
    ∃! zStar : X, T zStar = zStar ∧ ∀ z₀ : X, Tendsto (picardSeq T z₀) atTop (𝓝 zStar) := by
  obtain ⟨zStar, ⟨hz, huniq⟩, hconv⟩ := theorem_2_3 hpa hcont hj
  exact ⟨zStar, ⟨hz, hconv⟩, fun w ⟨hw, _⟩ ↦ huniq w hw⟩

/-! ### Generalization of Polynomial Contractions and Separating Example -/

/-- Every polynomial contraction on a pseudometric space is a path-averaged polynomial contraction.
-/
theorem proposition_3_1 {X : Type*} [PseudoMetricSpace X] {T : X → X}
    (hpoly : IsPolynomialContraction T) : IsPAPolynomialContraction T :=
  hpoly.isPAPolynomialContraction

/-- Explicit-parameter inclusion: every polynomial contraction with factor $\lambda \in [0, 1)$,
degree $r \ge 1$, and coefficients $a$ is a horizon-$1$ path-averaged polynomial contraction with
factor $\max(\lambda, 1 / 2) \in (0, 1)$. -/
theorem proposition_3_1_with {X : Type*} [PseudoMetricSpace X] {lam : ℝ} {r : ℕ}
    {a : ℕ → X → X → ℝ} {T : X → X} (hpoly : IsPolynomialContractionWith lam r a T) :
    IsPAPolynomialContractionWith (max lam (1 / 2)) 1 r a T := by
  have h := hpoly.isPAPolynomialContractionWith
  rw [isPAPolynomialContractionWith_iff] at h ⊢
  refine ⟨le_trans (by norm_num) (le_max_right _ _),
    max_lt h.2.1 (by norm_num), h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun x y n hn ↦ ?_⟩
  have hsum := h.2.2.2.2.2 x y n hn
  have hnonneg : 0 ≤ ∑ k ∈ Finset.range n, polyContractionEnergy r a (T^[k] x) (T^[k] y) :=
    Finset.sum_nonneg fun k _ ↦ polyContractionEnergy_nonneg fun i hi ↦ h.2.2.2.1 i hi _ _
  exact hsum.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnonneg)

/-- Self-map $T : \mathrm{DiscreteMetric}(\mathrm{Fin}\,3) \to
\mathrm{DiscreteMetric}(\mathrm{Fin}\,3)$ sending $0 \mapsto 1$, $1 \mapsto 2$, and
$2 \mapsto 2$. -/
def exampleMap (x : BMetric.DiscreteMetric (Fin 3)) : BMetric.DiscreteMetric (Fin 3) :=
  BMetric.DiscreteMetric.toDiscrete
    (if BMetric.DiscreteMetric.toDiscrete.symm x = 0 then 1 else 2)

/-- Definitional unfolding identity for `exampleMap`. -/
lemma exampleMap_def (x : BMetric.DiscreteMetric (Fin 3)) :
    exampleMap x =
      BMetric.DiscreteMetric.toDiscrete
        (if BMetric.DiscreteMetric.toDiscrete.symm x = 0 then 1 else 2) :=
  rfl

/-- Evaluation formula for `exampleMap`. -/
@[simp, grind =]
lemma exampleMap_apply (x : BMetric.DiscreteMetric (Fin 3)) :
    exampleMap x =
      BMetric.DiscreteMetric.toDiscrete
        (if BMetric.DiscreteMetric.toDiscrete.symm x = 0 then 1 else 2) :=
  rfl

/-- Polynomial contraction coefficient family $(a_i)_{i \in \mathbb{N}}$ on
$\mathrm{DiscreteMetric}(\mathrm{Fin}\,3)$ given by $a_0 \equiv 0$ and $a_i \equiv 1$ for
$i \ge 1$. -/
def exampleCoeffs : ℕ → BMetric.DiscreteMetric (Fin 3) → BMetric.DiscreteMetric (Fin 3) → ℝ :=
  fun i _ _ ↦ if i = 0 then (0 : ℝ) else 1

/-- Definitional unfolding identity for `exampleCoeffs`. -/
lemma exampleCoeffs_def :
    exampleCoeffs =
      fun (i : ℕ) (_ _ : BMetric.DiscreteMetric (Fin 3)) ↦ if i = 0 then (0 : ℝ) else 1 :=
  rfl

/-- Evaluation formula for `exampleCoeffs`. -/
@[simp, grind =]
lemma exampleCoeffs_apply (i : ℕ) (x y : BMetric.DiscreteMetric (Fin 3)) :
    exampleCoeffs i x y = if i = 0 then (0 : ℝ) else 1 :=
  rfl

private lemma exampleMap_zero :
    exampleMap (BMetric.DiscreteMetric.toDiscrete 0) = BMetric.DiscreteMetric.toDiscrete 1 := by
  simp [exampleMap_apply]

private lemma exampleMap_one :
    exampleMap (BMetric.DiscreteMetric.toDiscrete 1) = BMetric.DiscreteMetric.toDiscrete 2 := by
  simp [exampleMap_apply]

private lemma exampleMap_two :
    exampleMap (BMetric.DiscreteMetric.toDiscrete 2) = BMetric.DiscreteMetric.toDiscrete 2 := by
  simp [exampleMap_apply]

private lemma dist_toDiscrete_of_ne {a b : Fin 3} (hab : a ≠ b) :
    dist (BMetric.DiscreteMetric.toDiscrete a) (BMetric.DiscreteMetric.toDiscrete b) = 1 := by
  rw [BMetric.dist_discreteMetric, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    BMetric.discreteDist_of_ne hab]

private lemma energy_exampleCoeffs_eq (x y : BMetric.DiscreteMetric (Fin 3)) :
    polyContractionEnergy 2 exampleCoeffs x y = dist x y + dist x y ^ 2 :=
  polyContractionEnergy_quadratic x y

private lemma energy_exampleCoeffs_self (x : BMetric.DiscreteMetric (Fin 3)) :
    polyContractionEnergy 2 exampleCoeffs x x = 0 := by
  rw [energy_exampleCoeffs_eq]
  simp

private lemma energy_exampleCoeffs_of_ne {a b : Fin 3} (hab : a ≠ b) :
    polyContractionEnergy 2 exampleCoeffs
      (BMetric.DiscreteMetric.toDiscrete a) (BMetric.DiscreteMetric.toDiscrete b) = 2 := by
  rw [energy_exampleCoeffs_eq, dist_toDiscrete_of_ne hab]
  norm_num

/-- On the three-point discrete space, $d(T(0), T(1)) = d(1, 2) = 1$. -/
theorem example_3_2_dist_T0_T1 :
    dist (exampleMap (BMetric.DiscreteMetric.toDiscrete 0))
      (exampleMap (BMetric.DiscreteMetric.toDiscrete 1)) = 1 := by
  rw [exampleMap_zero, exampleMap_one, dist_toDiscrete_of_ne (by decide)]

/-- On the three-point discrete space, $d(T(0), T(1)) = d(0, 1)$. -/
theorem example_3_2_dist_T0_T1_eq_dist :
    dist (exampleMap (BMetric.DiscreteMetric.toDiscrete 0))
      (exampleMap (BMetric.DiscreteMetric.toDiscrete 1)) =
      dist (BMetric.DiscreteMetric.toDiscrete (0 : Fin 3))
        (BMetric.DiscreteMetric.toDiscrete 1) := by
  rw [example_3_2_dist_T0_T1, dist_toDiscrete_of_ne (by decide)]

/-- On the three-point discrete space, $d(T(0), T(2)) = d(1, 2) = 1$. -/
theorem example_3_2_dist_T0_T2 :
    dist (exampleMap (BMetric.DiscreteMetric.toDiscrete 0))
      (exampleMap (BMetric.DiscreteMetric.toDiscrete 2)) = 1 := by
  rw [exampleMap_zero, exampleMap_two, dist_toDiscrete_of_ne (by decide)]

/-- On the three-point discrete space, $d(T(0), T(2)) = d(0, 2)$. -/
theorem example_3_2_dist_T0_T2_eq_dist :
    dist (exampleMap (BMetric.DiscreteMetric.toDiscrete 0))
      (exampleMap (BMetric.DiscreteMetric.toDiscrete 2)) =
      dist (BMetric.DiscreteMetric.toDiscrete (0 : Fin 3))
        (BMetric.DiscreteMetric.toDiscrete 2) := by
  rw [example_3_2_dist_T0_T2, dist_toDiscrete_of_ne (by decide)]

/-- The three-point discrete map `exampleMap` fails the Banach contraction condition for every
real constant $k < 1$. -/
theorem example_3_2_not_banach :
    ∀ k : ℝ, k < 1 →
      ¬ ∀ x y : BMetric.DiscreteMetric (Fin 3),
        dist (exampleMap x) (exampleMap y) ≤ k * dist x y := by
  intro k hk hle
  have h01 := hle (BMetric.DiscreteMetric.toDiscrete 0) (BMetric.DiscreteMetric.toDiscrete 1)
  rw [example_3_2_dist_T0_T1, dist_toDiscrete_of_ne (by decide), mul_one] at h01
  linarith

/-- The three-point discrete map `exampleMap` fails `ContractingWith k` for every
$k \in \mathbb{R}_{\ge 0}$. -/
theorem example_3_2_not_contractingWith :
    ∀ k : ℝ≥0, ¬ ContractingWith k exampleMap := by
  intro k hk
  exact example_3_2_not_banach k (NNReal.coe_lt_one.mpr hk.1) hk.dist_le_mul

private lemma exampleMap_iterate_two (x : BMetric.DiscreteMetric (Fin 3)) :
    exampleMap (exampleMap x) = BMetric.DiscreteMetric.toDiscrete 2 := by
  obtain ⟨v, rfl⟩ := BMetric.DiscreteMetric.toDiscrete.surjective x
  fin_cases v <;> simp [exampleMap_apply]

private lemma exampleMap_iterate_add_two (x : BMetric.DiscreteMetric (Fin 3)) (k : ℕ) :
    exampleMap^[k + 2] x = BMetric.DiscreteMetric.toDiscrete 2 := by
  induction k generalizing x with
  | zero => exact exampleMap_iterate_two x
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, iterate_succ_apply]
    exact ih (exampleMap x)

/-- Explicit $n = 2$ verification of the path-averaged polynomial contraction inequality for the
pair $(0, 1)$ on the three-point discrete space, where both sides equal $2$. -/
theorem example_3_2_pair_0_1 :
    (∑ k ∈ Finset.range 2,
      polyContractionEnergy 2 exampleCoeffs
        (exampleMap^[k + 1] (BMetric.DiscreteMetric.toDiscrete 0))
        (exampleMap^[k + 1] (BMetric.DiscreteMetric.toDiscrete 1))) = 2 ∧
    (1 / 2 : ℝ) * (∑ k ∈ Finset.range 2,
      polyContractionEnergy 2 exampleCoeffs
        (exampleMap^[k] (BMetric.DiscreteMetric.toDiscrete 0))
        (exampleMap^[k] (BMetric.DiscreteMetric.toDiscrete 1))) = 2 := by
  rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [iterate_zero_apply, iterate_succ_apply', exampleMap_zero, exampleMap_one,
    exampleMap_two]
  rw [energy_exampleCoeffs_of_ne (by decide), energy_exampleCoeffs_self,
    energy_exampleCoeffs_of_ne (by decide)]
  norm_num

/-- Explicit $n = 2$ verification of the path-averaged polynomial contraction inequality for the
pair $(0, 2)$ on the three-point discrete space, where both sides equal $2$. -/
theorem example_3_2_pair_0_2 :
    (∑ k ∈ Finset.range 2,
      polyContractionEnergy 2 exampleCoeffs
        (exampleMap^[k + 1] (BMetric.DiscreteMetric.toDiscrete 0))
        (exampleMap^[k + 1] (BMetric.DiscreteMetric.toDiscrete 2))) = 2 ∧
    (1 / 2 : ℝ) * (∑ k ∈ Finset.range 2,
      polyContractionEnergy 2 exampleCoeffs
        (exampleMap^[k] (BMetric.DiscreteMetric.toDiscrete 0))
        (exampleMap^[k] (BMetric.DiscreteMetric.toDiscrete 2))) = 2 := by
  rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [iterate_zero_apply, iterate_succ_apply', exampleMap_zero, exampleMap_one,
    exampleMap_two]
  rw [energy_exampleCoeffs_of_ne (by decide), energy_exampleCoeffs_self,
    energy_exampleCoeffs_of_ne (by decide)]
  norm_num

/-- Explicit $n = 2$ verification of the path-averaged polynomial contraction inequality for the
pair $(1, 2)$ on the three-point discrete space, where the left-hand side is $0$ and the
right-hand side is $1$. -/
theorem example_3_2_pair_1_2 :
    (∑ k ∈ Finset.range 2,
      polyContractionEnergy 2 exampleCoeffs
        (exampleMap^[k + 1] (BMetric.DiscreteMetric.toDiscrete 1))
        (exampleMap^[k + 1] (BMetric.DiscreteMetric.toDiscrete 2))) = 0 ∧
    (1 / 2 : ℝ) * (∑ k ∈ Finset.range 2,
      polyContractionEnergy 2 exampleCoeffs
        (exampleMap^[k] (BMetric.DiscreteMetric.toDiscrete 1))
        (exampleMap^[k] (BMetric.DiscreteMetric.toDiscrete 2))) = 1 := by
  rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [iterate_zero_apply, iterate_succ_apply', exampleMap_one, exampleMap_two]
  simp only [energy_exampleCoeffs_self]
  rw [energy_exampleCoeffs_of_ne (by decide)]
  norm_num

private lemma example_3_2_range_two_le (x y : BMetric.DiscreteMetric (Fin 3)) :
    ∑ k ∈ Finset.range 2,
      polyContractionEnergy 2 exampleCoeffs (exampleMap^[k + 1] x) (exampleMap^[k + 1] y) ≤
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range 2,
        polyContractionEnergy 2 exampleCoeffs (exampleMap^[k] x) (exampleMap^[k] y) := by
  obtain ⟨u, rfl⟩ := BMetric.DiscreteMetric.toDiscrete.surjective x
  obtain ⟨v, rfl⟩ := BMetric.DiscreteMetric.toDiscrete.surjective y
  rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [iterate_zero_apply, iterate_succ_apply', exampleMap_apply, Equiv.symm_apply_apply,
    energy_exampleCoeffs_eq, BMetric.dist_discreteMetric, BMetric.discreteDist_eq_ite]
  fin_cases u <;> fin_cases v <;> norm_num

/-- The three-point discrete map `exampleMap` is a path-averaged polynomial contraction with
parameters $\alpha = 1 / 2$, $N = 2$, $r = 2$, and coefficient family `exampleCoeffs`. -/
theorem example_3_2_pa_polynomial :
    IsPAPolynomialContractionWith (1 / 2) 2 2 exampleCoeffs exampleMap := by
  rw [isPAPolynomialContractionWith_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, fun i _ _ _ ↦ ?_,
    ⟨1, by norm_num, by norm_num, 1, by norm_num, fun _ _ ↦ by simp⟩, fun x y n hn ↦ ?_⟩
  · dsimp only [exampleCoeffs_apply]
    split_ifs <;> norm_num
  · let E : ℕ → ℝ := fun k ↦
      polyContractionEnergy 2 exampleCoeffs (exampleMap^[k] x) (exampleMap^[k] y)
    have hE_tail : ∀ k : ℕ, E (k + 2) = 0 := fun k ↦ by
      simp only [E, exampleMap_iterate_add_two, energy_exampleCoeffs_self]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
    have hsum1 : ∑ k ∈ Finset.range (m + 2), E (k + 1) =
        ∑ k ∈ Finset.range 2, E (k + 1) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ',
        Finset.sum_range_succ']
      have hrest : ∑ k ∈ Finset.range m, E (k + 1 + 1 + 1) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ hE_tail (k + 1)
      rw [hrest]
      ring
    have hsum0 : ∑ k ∈ Finset.range (m + 2), E k = ∑ k ∈ Finset.range 2, E k := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ',
        Finset.sum_range_succ']
      have hrest : ∑ k ∈ Finset.range m, E (k + 1 + 1) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ hE_tail k
      rw [hrest]
      ring
    change ∑ k ∈ Finset.range (m + 2), E (k + 1) ≤ (1 / 2 : ℝ) * ∑ k ∈ Finset.range (m + 2), E k
    rw [hsum1, hsum0]
    exact example_3_2_range_two_le x y

/-- The three-point discrete map `exampleMap` witnesses `IsPAPolynomialContraction`. -/
theorem example_3_2_isPAPolynomialContraction :
    IsPAPolynomialContraction exampleMap :=
  example_3_2_pa_polynomial.isPAPolynomialContraction

/-- Intended-domain satisfiability of the fixed-point theorem on `exampleMap`: `exampleMap` is
continuous, `exampleCoeffs 1` is uniformly bounded below by $1 > 0$, `toDiscrete 2` is the unique
fixed point of `exampleMap`, and every Picard sequence converges to `toDiscrete 2`. -/
theorem example_3_2_fixed_point :
    Continuous exampleMap ∧
    (1 ∈ Finset.Icc 1 2 ∧
      ∃ A > (0 : ℝ), ∀ x y : BMetric.DiscreteMetric (Fin 3), A ≤ exampleCoeffs 1 x y) ∧
    exampleMap (BMetric.DiscreteMetric.toDiscrete 2) = BMetric.DiscreteMetric.toDiscrete 2 ∧
    (∀ w : BMetric.DiscreteMetric (Fin 3),
      exampleMap w = w → w = BMetric.DiscreteMetric.toDiscrete 2) ∧
    ∀ z₀ : BMetric.DiscreteMetric (Fin 3),
      Tendsto (picardSeq exampleMap z₀) atTop (𝓝 (BMetric.DiscreteMetric.toDiscrete 2)) := by
  have hcont : Continuous exampleMap := continuous_of_discreteTopology
  have hj : 1 ∈ Finset.Icc 1 2 ∧
      ∃ A > (0 : ℝ), ∀ x y : BMetric.DiscreteMetric (Fin 3), A ≤ exampleCoeffs 1 x y :=
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩, 1, zero_lt_one, fun _ _ ↦ by simp⟩
  obtain ⟨zStar, ⟨_, huniq⟩, hconv⟩ := theorem_2_3 example_3_2_pa_polynomial hcont ⟨1, hj⟩
  have hz2 : zStar = BMetric.DiscreteMetric.toDiscrete 2 :=
    (huniq (BMetric.DiscreteMetric.toDiscrete 2) exampleMap_two).symm
  subst hz2
  exact ⟨hcont, hj, exampleMap_two, huniq, hconv⟩

/-! ### Proof-Step Counterexamples and Repaired Bounds -/

/-- Counterexample to applying the post-horizon partial-sum bound below the horizon $N = 2$: on
the three-point discrete example with $z_0 = \mathrm{toDiscrete}\ 0$, at $n = 2$ (where the
preceding step index $n - 1 = 1$ lies below $N = 2$), the unrolled formula evaluates to $3$
whereas the actual partial sum $P_0 + P_1$ equals $4$. -/
theorem proof_step_eq5_counterexample :
    let z₀ : BMetric.DiscreteMetric (Fin 3) := BMetric.DiscreteMetric.toDiscrete 0
    let P : ℕ → ℝ := fun k ↦
      polyContractionEnergy 2 exampleCoeffs
        (picardSeq exampleMap z₀ k) (picardSeq exampleMap z₀ (k + 1))
    (1 / 2 : ℝ) ^ (2 - 1) * (∑ k ∈ Finset.range 1, P k) +
      P 0 * (∑ m ∈ Finset.range (2 - 1), (1 / 2 : ℝ) ^ m) <
      ∑ k ∈ Finset.range 2, P k := by
  intro z₀ P
  have hP0 : P 0 = 2 := by
    dsimp only [P, z₀]
    rw [picardSeq_zero, picardSeq_succ, picardSeq_zero, exampleMap_zero,
      energy_exampleCoeffs_of_ne (by decide)]
  have hP1 : P 1 = 2 := by
    simp only [P, z₀, picardSeq_succ, picardSeq_zero, exampleMap_zero, exampleMap_one]
    exact energy_exampleCoeffs_of_ne (by decide)
  have hS1 : ∑ k ∈ Finset.range 1, P k = 2 := by
    rw [Finset.sum_range_one, hP0]
  have hS2 : ∑ k ∈ Finset.range 2, P k = 4 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, hP0, hP1]
    norm_num
  have hgeom : ∑ m ∈ Finset.range (2 - 1), (1 / 2 : ℝ) ^ m = 1 := by
    norm_num
  rw [hS1, hP0, hgeom, hS2]
  norm_num

/-- Repaired partial-sum bound for path-averaged polynomial contractions: for every $n \in
\mathbb{N}$, $\sum_{k=0}^{n-1} E(T^{[k]} x, T^{[k]} y)$ is bounded by the initial block sum over
$k < \max(N, 1)$ plus $E(x, y) / (1 - \alpha)$. -/
theorem proof_step_eq5_repaired {X : Type*} [PseudoMetricSpace X] {α : ℝ} {N r : ℕ}
    {a : ℕ → X → X → ℝ} {T : X → X}
    (hpa : IsPAPolynomialContractionWith α N r a T) :
    ∀ x y : X, ∀ n : ℕ,
      ∑ k ∈ Finset.range n, polyContractionEnergy r a (T^[k] x) (T^[k] y) ≤
        (∑ k ∈ Finset.range (max N 1), polyContractionEnergy r a (T^[k] x) (T^[k] y)) +
          polyContractionEnergy r a x y / (1 - α) :=
  hpa.sum_range_energy_le

/-- Harmonic partial sum $H_n = \sum_{k=0}^{n-1} \frac{1}{k + 1}$. -/
noncomputable def harmonicPartialSum (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1)

/-- Definitional unfolding identity for `harmonicPartialSum`. -/
lemma harmonicPartialSum_def (n : ℕ) :
    harmonicPartialSum n = ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1) :=
  rfl

/-- Evaluation formula for `harmonicPartialSum`. -/
@[simp, grind =]
lemma harmonicPartialSum_apply (n : ℕ) :
    harmonicPartialSum n = ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1) :=
  rfl

private lemma harmonicPartialSum_succ (n : ℕ) :
    harmonicPartialSum (n + 1) = harmonicPartialSum n + 1 / ((n : ℝ) + 1) := by
  simp [Finset.sum_range_succ]

/-- Strict monotonicity of the harmonic partial sums $n \mapsto H_n$. -/
theorem strictMono_harmonicPartialSum : StrictMono harmonicPartialSum := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [harmonicPartialSum_succ]
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-- Injectivity of the harmonic partial sum sequence $n \mapsto H_n$. -/
theorem harmonicPartialSum_injective : Function.Injective harmonicPartialSum :=
  strictMono_harmonicPartialSum.injective

private lemma inv_succ_le_abs_sub_harmonicPartialSum {m n : ℕ} (hmn : m ≠ n) :
    1 / ((m : ℝ) + 1) ≤ |harmonicPartialSum m - harmonicPartialSum n| := by
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hle : harmonicPartialSum (m + 1) ≤ harmonicPartialSum n :=
      strictMono_harmonicPartialSum.monotone hlt
    rw [harmonicPartialSum_succ] at hle
    have hdiff : 1 / ((m : ℝ) + 1) ≤ harmonicPartialSum n - harmonicPartialSum m := by linarith
    exact hdiff.trans (by rw [abs_sub_comm]; exact le_abs_self _)
  · have hle : harmonicPartialSum (n + 1) ≤ harmonicPartialSum m :=
      strictMono_harmonicPartialSum.monotone hgt
    rw [harmonicPartialSum_succ] at hle
    have hinv : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      have hcast : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hgt.le
      exact one_div_le_one_div_of_le (by positivity) hcast
    have hdiff : 1 / ((m : ℝ) + 1) ≤ harmonicPartialSum m - harmonicPartialSum n := by linarith
    exact hdiff.trans (le_abs_self _)

private lemma harmonicPartialSum_two_pow (m : ℕ) :
    (m : ℝ) / 2 ≤ harmonicPartialSum (2 ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : harmonicPartialSum (2 ^ (m + 1)) =
        harmonicPartialSum (2 ^ m) +
          ∑ k ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), 1 / ((k : ℝ) + 1) := by
      simp only [harmonicPartialSum_apply]
      exact (Finset.sum_range_add_sum_Ico _
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m))).symm
    have hterm : ∀ k ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ),
        (1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) ≤ 1 / ((k : ℝ) + 1) := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hk_le : (k : ℝ) + 1 ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hk.2
      exact one_div_le_one_div_of_le (by positivity) hk_le
    have hsum_ge : (1 / 2 : ℝ) ≤
        ∑ k ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), 1 / ((k : ℝ) + 1) := by
      have hcard : (Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ)).card = 2 ^ m := by
        rw [Nat.card_Ico, pow_succ]
        omega
      calc (1 / 2 : ℝ)
          = ((2 ^ m : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
              push_cast
              rw [pow_succ]
              have hne : (2 : ℝ) ^ m ≠ 0 := by positivity
              field_simp [hne]
        _ = ∑ _k ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ),
              (1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), 1 / ((k : ℝ) + 1) :=
              Finset.sum_le_sum hterm
    rw [hsplit, Nat.cast_add, Nat.cast_one]
    linarith

private lemma exists_lt_harmonicPartialSum (M : ℝ) :
    ∃ N : ℕ, M < harmonicPartialSum N := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * M)
  refine ⟨2 ^ m, ?_⟩
  have h1 : M < (m : ℝ) / 2 := by linarith
  exact h1.trans_le (harmonicPartialSum_two_pow m)

/-- Type synonym equipping $\mathbb{N}$ with the complete metric induced by the harmonic partial
sums $H_n = \sum_{k=0}^{n-1} \frac{1}{k + 1}$. -/
def HarmonicNat : Type := ℕ

/-- Canonical equivalence from $\mathbb{N}$ to `HarmonicNat`. -/
def HarmonicNat.toHarmonic : ℕ ≃ HarmonicNat := Equiv.refl ℕ

/-- Definitional unfolding identity for `HarmonicNat.toHarmonic`. -/
lemma HarmonicNat.toHarmonic_def :
    (HarmonicNat.toHarmonic : ℕ ≃ HarmonicNat) = Equiv.refl ℕ :=
  rfl

/-- `HarmonicNat` is nonempty. -/
instance HarmonicNat.instNonempty : Nonempty HarmonicNat := ⟨HarmonicNat.toHarmonic 0⟩

/-- `HarmonicNat` is inhabited. -/
instance HarmonicNat.instInhabited : Inhabited HarmonicNat := ⟨HarmonicNat.toHarmonic 0⟩

/-- `HarmonicNat` is nontrivial. -/
instance HarmonicNat.instNontrivial : Nontrivial HarmonicNat :=
  ⟨⟨HarmonicNat.toHarmonic 0, HarmonicNat.toHarmonic 1,
    HarmonicNat.toHarmonic.injective.ne (by decide)⟩⟩

/-- Canonical `MetricSpace` structure on `HarmonicNat` induced by `harmonicPartialSum`. -/
noncomputable instance instMetricSpaceHarmonicNat : MetricSpace HarmonicNat where
  dist x y :=
    |harmonicPartialSum (HarmonicNat.toHarmonic.symm x) -
      harmonicPartialSum (HarmonicNat.toHarmonic.symm y)|
  dist_self x := by simp
  dist_comm x y := abs_sub_comm _ _
  dist_triangle x y z := abs_sub_le _ _ _
  eq_of_dist_eq_zero h :=
    HarmonicNat.toHarmonic.symm.injective
      (harmonicPartialSum_injective (sub_eq_zero.mp (abs_eq_zero.mp h)))

/-- Distance formula on `HarmonicNat`. -/
@[simp, grind =]
lemma dist_harmonicNat (x y : HarmonicNat) :
    dist x y =
      |harmonicPartialSum (HarmonicNat.toHarmonic.symm x) -
        harmonicPartialSum (HarmonicNat.toHarmonic.symm y)| :=
  rfl

/-- The metric topology on `HarmonicNat` is discrete since every point $m$ is isolated at
distance at least $1 / (m + 1)$. -/
instance instDiscreteTopologyHarmonicNat : DiscreteTopology HarmonicNat := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  let m : ℕ := HarmonicNat.toHarmonic.symm x
  have hball : ({x} : Set HarmonicNat) = Metric.ball x (1 / ((m : ℝ) + 1)) := by
    ext y
    simp only [Set.mem_singleton_iff, Metric.mem_ball, dist_harmonicNat]
    constructor
    · rintro rfl
      simpa using (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))
    · intro hlt
      by_contra hyx
      have hne : m ≠ HarmonicNat.toHarmonic.symm y :=
        (HarmonicNat.toHarmonic.symm.injective.ne hyx).symm
      have hle : 1 / ((m : ℝ) + 1) ≤
          |harmonicPartialSum (HarmonicNat.toHarmonic.symm y) - harmonicPartialSum m| := by
        rw [abs_sub_comm]
        exact inv_succ_le_abs_sub_harmonicPartialSum hne
      change |harmonicPartialSum (HarmonicNat.toHarmonic.symm y) - harmonicPartialSum m| <
        1 / ((m : ℝ) + 1) at hlt
      linarith
  exact hball ▸ Metric.isOpen_ball

/-- `HarmonicNat` is a complete metric space: every Cauchy sequence is bounded in index by
unboundedness of `harmonicPartialSum` and hence eventually constant by point isolation. -/
instance instCompleteSpaceHarmonicNat : CompleteSpace HarmonicNat := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let v : ℕ → ℕ := fun k ↦ HarmonicNat.toHarmonic.symm (u k)
  obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  obtain ⟨N, hN⟩ := exists_lt_harmonicPartialSum (harmonicPartialSum (v K) + 1)
  have hv_lt : ∀ k ≥ K, v k < N := by
    intro k hk
    have hdist : |harmonicPartialSum (v k) - harmonicPartialSum (v K)| < 1 := hK k hk K le_rfl
    have hlt : harmonicPartialSum (v k) < harmonicPartialSum (v K) + 1 := by
      linarith [(abs_lt.mp hdist).2]
    exact strictMono_harmonicPartialSum.lt_iff_lt.mp (hlt.trans hN)
  have hε : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
  obtain ⟨K₁, hK₁⟩ := Metric.cauchySeq_iff.mp hu (1 / ((N : ℝ) + 1)) hε
  let M : ℕ := max K K₁
  have hM_lt : v M < N := hv_lt M (le_max_left K K₁)
  have hinv_le : 1 / ((N : ℝ) + 1) ≤ 1 / ((v M : ℝ) + 1) := by
    have hcast : (v M : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hM_lt.le
    exact one_div_le_one_div_of_le (by positivity) hcast
  refine ⟨u M, tendsto_atTop_of_eventually_const (i₀ := M) fun n hn ↦ ?_⟩
  by_contra hne
  have hne_v : v M ≠ v n := (HarmonicNat.toHarmonic.symm.injective.ne hne).symm
  have hdist : |harmonicPartialSum (v M) - harmonicPartialSum (v n)| < 1 / ((N : ℝ) + 1) :=
    hK₁ M (le_max_right K K₁) n ((le_max_right K K₁).trans hn)
  linarith [inv_succ_le_abs_sub_harmonicPartialSum hne_v]

/-- Unit shift self-map $n \mapsto n + 1$ on `HarmonicNat`. -/
def harmonicShift (x : HarmonicNat) : HarmonicNat :=
  HarmonicNat.toHarmonic (HarmonicNat.toHarmonic.symm x + 1)

/-- Definitional unfolding identity for `harmonicShift`. -/
lemma harmonicShift_def (x : HarmonicNat) :
    harmonicShift x = HarmonicNat.toHarmonic (HarmonicNat.toHarmonic.symm x + 1) :=
  rfl

/-- Evaluation formula for `harmonicShift`. -/
@[simp, grind =]
lemma harmonicShift_apply (x : HarmonicNat) :
    harmonicShift x = HarmonicNat.toHarmonic (HarmonicNat.toHarmonic.symm x + 1) :=
  rfl

/-- `harmonicShift` is continuous on `HarmonicNat`. -/
theorem continuous_harmonicShift : Continuous harmonicShift :=
  continuous_of_discreteTopology

private lemma picardSeq_harmonicShift_zero (k : ℕ) :
    picardSeq harmonicShift (HarmonicNat.toHarmonic 0) k = HarmonicNat.toHarmonic k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [picardSeq_succ, ih, harmonicShift_apply, Equiv.symm_apply_apply]

private lemma dist_picardSeq_harmonicShift_zero (k : ℕ) :
    dist (picardSeq harmonicShift (HarmonicNat.toHarmonic 0) k)
      (picardSeq harmonicShift (HarmonicNat.toHarmonic 0) (k + 1)) =
      1 / ((k : ℝ) + 1) := by
  rw [picardSeq_harmonicShift_zero k, picardSeq_harmonicShift_zero (k + 1), dist_harmonicNat,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, harmonicPartialSum_succ]
  have hsub : harmonicPartialSum k - (harmonicPartialSum k + 1 / ((k : ℝ) + 1)) =
      -(1 / ((k : ℝ) + 1)) := by
    ring
  rw [hsub, abs_neg, abs_of_pos (by positivity)]

/-- Counterexample showing that for $j = 2 > 1$, convergence of
$\sum_{k=0}^\infty d(z_k, z_{k+1})^2$ along a Picard orbit of a continuous self-map on a nonempty
complete metric space does not by itself imply convergence of $\sum_{k=0}^\infty d(z_k, z_{k+1})$ or
existence of a fixed point. -/
theorem proof_step_j_pow_summable_counterexample :
    let z₀ : HarmonicNat := HarmonicNat.toHarmonic 0
    Summable (fun k ↦
      dist (picardSeq harmonicShift z₀ k) (picardSeq harmonicShift z₀ (k + 1)) ^ 2) ∧
    ¬ Summable (fun k ↦
      dist (picardSeq harmonicShift z₀ k) (picardSeq harmonicShift z₀ (k + 1))) ∧
    ∀ x : HarmonicNat, harmonicShift x ≠ x := by
  intro z₀
  have hdist : ∀ k : ℕ,
      dist (picardSeq harmonicShift z₀ k) (picardSeq harmonicShift z₀ (k + 1)) =
        1 / ((k : ℝ) + 1) :=
    dist_picardSeq_harmonicShift_zero
  refine ⟨?_, ?_, ?_⟩
  · have hrew : (fun k : ℕ ↦
        dist (picardSeq harmonicShift z₀ k) (picardSeq harmonicShift z₀ (k + 1)) ^ 2) =
        fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
      ext k
      rw [hdist k]
      push_cast
      field_simp
    rw [hrew, summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1]
    exact Real.summable_one_div_nat_pow.mpr (by norm_num)
  · have hrew : (fun k : ℕ ↦
        dist (picardSeq harmonicShift z₀ k) (picardSeq harmonicShift z₀ (k + 1))) =
        fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) := by
      ext k
      rw [hdist k]
      push_cast
      rfl
    rw [hrew, summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ)) 1]
    exact Real.not_summable_one_div_natCast
  · intro x hx
    have hsymm := congrArg HarmonicNat.toHarmonic.symm hx
    rw [harmonicShift_apply, Equiv.symm_apply_apply] at hsymm
    omega

/-- Repaired step-distance summability for path-averaged polynomial contractions: whenever some
positive-degree coefficient $a_j$ ($1 \le j \le r$) is uniformly bounded below by $A > 0$, every
Picard orbit satisfies $\sum_{k=0}^\infty d(z_k, z_{k+1}) < \infty$ by geometric comparison. -/
theorem proof_step_j_pow_repaired {X : Type*} [PseudoMetricSpace X] {α : ℝ} {N r : ℕ}
    {a : ℕ → X → X → ℝ} {T : X → X}
    (hpa : IsPAPolynomialContractionWith α N r a T)
    {j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ r) {A : ℝ} (hA : 0 < A)
    (hA_le : ∀ u v : X, A ≤ a j u v) :
    ∀ z₀ : X, Summable (fun k ↦ dist (picardSeq T z₀ k) (picardSeq T z₀ (k + 1))) := by
  intro z₀
  let C : ℝ := ((∑' k, polyContractionEnergy r a (T^[k] z₀) (T^[k] (T z₀))) / A) ^ ((j : ℝ)⁻¹)
  let q : ℝ := α ^ ((j : ℝ)⁻¹)
  have hj_pos : (0 : ℝ) < (j : ℝ)⁻¹ := by positivity
  have hq0 : 0 ≤ q := Real.rpow_nonneg hpa.alpha_nonneg _
  have hq1 : q < 1 := Real.rpow_lt_one hpa.alpha_nonneg hpa.alpha_lt_one hj_pos
  have hgeom : Summable (fun k : ℕ ↦ C * q ^ k) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left C
  refine Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) (fun k ↦ ?_) hgeom
  simp only [picardSeq_eq_iterate]
  simpa only [iterate_succ_apply] using
    hpa.dist_iterate_le_of_lowerBound hj1 hjr hA hA_le z₀ (T z₀) k

end Papers.arxiv_2607_14092
