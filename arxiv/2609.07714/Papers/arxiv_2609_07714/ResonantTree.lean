module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hikmet Burak Özcan, "The spectrum of
   $(ξα^n)$ can be uncountable", arXiv:2609.07714, https://arxiv.org/abs/2609.07714. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hikmet Burak Özcan,
"The spectrum of $(\xi\alpha^n)$ can be uncountable", arXiv:2609.07714 (v1),
https://arxiv.org/abs/2609.07714. Original paper copyright (c) 2026 Hikmet Burak Özcan,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See Papers/arxiv_2609_07714/README.md.
-/
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Resonant Frequency Tree and Cantor-Type Set of Hausdorff Dimension Zero

Lean 4 formalization (with standard axioms) of the resonant-frequency binary tree, block partition,
uncountable irrational Cantor-type set, and Hausdorff dimension zero bounds from Hikmet Burak Özcan,
*The spectrum of $(\xi\alpha^n)$ can be uncountable* (`arXiv:2609.07714v1`).

Given an integer $R \ge 3$ and a real parameter $0 < \kappa \le 1/4$, the positive integers are
partitioned into consecutive blocks $B_j = (N_{j-1}, N_j] \cap \mathbb{N}$ of length $L_j = R^j$,
where $N_j = \sum_{i=1}^j R^i$. Nodes $j \ge 1$ of the infinite rooted binary tree are assigned
radii $r_j = \kappa / R^j$, centres $\theta_1 = 1/2$, $\theta_{2j} = \theta_j - r_j / 2$,
$\theta_{2j+1} = \theta_j + r_j / 2$, and closed intervals $J_j = [\theta_j - r_j, \theta_j + r_j]$.
Infinite branches $\omega \in \{0,1\}^{\mathbb{N}}$ converge to pairwise distinct limit frequencies
$\theta(\omega) \in (0, 1)$, and removing $\mathbb{Q}$ yields an uncountable irrational set $C$ of
cardinality continuum and Hausdorff dimension zero whose elements each belong to infinitely many
intervals $J_j$.

## Main declarations

- **Block partition**:
  - `Real.resonantBlockLen`, `Real.resonantBlockLen_def`: block length $L_j = R^j$.
  - `Real.resonantBlockEnd`, `Real.resonantBlockEnd_def`, `Real.resonantBlockEnd_zero`,
    `Real.resonantBlockEnd_succ`: cumulative endpoint $N_j = \sum_{i=1}^j R^i$.
  - `Real.resonantBlock`, `Real.resonantBlock_def`, `Real.mem_resonantBlock_iff`,
    `Real.card_resonantBlock`: index block $B_j = (N_{j-1}, N_j] \cap \mathbb{N}$.
  - `Real.pairwiseDisjoint_resonantBlock`, `Real.existsUnique_mem_resonantBlock`,
    `Real.resonantBlockIndex`, `Real.one_le_resonantBlockIndex`,
    `Real.mem_resonantBlock_resonantBlockIndex`, `Real.resonantBlockIndex_eq_of_mem`: disjoint
    partition of $\{n \in \mathbb{N} : 1 \le n\}$ and unique block-index lookup.
  - `Real.resonantBlockEnd_lt_div_mul`, `Real.resonantBlockEnd_le_div_mul`: geometric series bound
    $N_j \le \frac{R}{R - 1} L_j$.
- **Binary tree radii, drift bound, centres, and intervals**:
  - `Real.resonantRadius`, `Real.resonantRadius_def`, `Real.resonantRadius_pos`: radius
    $r_j = \kappa / R^j$.
  - `Real.resonantBlockEnd_mul_resonantRadius_le`: uniform block drift bound
    $N_j r_j \le \frac{\kappa R}{R - 1}$.
  - `Real.resonantCenter`, `Real.resonantCenter_one`, `Real.resonantCenter_two_mul`,
    `Real.resonantCenter_two_mul_add_one`: binary-tree centres $\theta_j$.
  - `Real.resonantInterval`, `Real.resonantInterval_def`,
    `Real.abs_sub_resonantCenter_le_of_mem`: closed intervals
    $J_j = [\theta_j - r_j, \theta_j + r_j]$.
- **Nested disjoint tree structure**:
  - `Real.resonantInterval_two_mul_subset_Ioo`,
    `Real.resonantInterval_two_mul_add_one_subset_Ioo`,
    `Real.resonantInterval_two_mul_subset`, `Real.resonantInterval_two_mul_add_one_subset`,
    `Real.disjoint_resonantInterval_children`, `Real.resonantInterval_subset_one`,
    `Real.resonantInterval_one_ssubset_Ioo`, `Real.resonantInterval_subset_Ioo`.
- **Branch frequencies and Cantor-type set**:
  - `Real.resonantBranchNode`, `Real.resonantBranchNode_zero`, `Real.resonantBranchNode_succ`,
    `Real.one_le_resonantBranchNode`, `Real.two_pow_le_resonantBranchNode`,
    `Real.strictMono_resonantBranchNode`: branch node sequence $n_k(\omega)$.
  - `Real.resonantBranchFreq`, `Real.resonantBranchFreq_mem_resonantInterval`,
    `Real.injective_resonantBranchFreq`: injective branch limit map $\omega \mapsto \theta(\omega)$.
  - `Real.resonantCantorSet`, `Real.mk_resonantCantorSet_eq_continuum`,
    `Real.not_countable_resonantCantorSet`, `Real.resonantCantorSet_subset_Ioo`,
    `Real.irrational_of_mem_resonantCantorSet`,
    `Real.infinite_mem_resonantInterval_of_mem_resonantCantorSet`,
    `Real.exists_uncountable_irrational_resonantCantorSet`: uncountable irrational set
    $C \subset (0, 1)$.
- **Hausdorff dimension zero**:
  - `Real.dimH_range_resonantBranchFreq_eq_zero`, `Real.dimH_resonantCantorSet_eq_zero`,
    `Real.dimH_image_div_resonantCantorSet_eq_zero`: $\dim_{\mathrm{H}}(C) = 0$ and
    $\dim_{\mathrm{H}}(C / q) = 0$.

## Source correspondence

- `arXiv:2609.07714v1`:
  - Section 3, block partition and Eqs. `\eqref{eq:blocks}` and
    `\eqref{eq:drift}`: `Real.resonantBlockLen`, `Real.resonantBlockEnd`, `Real.resonantBlock`,
    `Real.resonantBlockIndex`, `Real.resonantBlockEnd_le_div_mul`,
    `Real.resonantBlockEnd_mul_resonantRadius_le`.
  - Section 3, Lemma 3.1: `Real.resonantInterval_two_mul_subset`,
    `Real.resonantInterval_two_mul_add_one_subset`, `Real.disjoint_resonantInterval_children`,
    `Real.resonantInterval_subset_one`, `Real.resonantInterval_one_ssubset_Ioo`,
    `Real.resonantInterval_subset_Ioo`.
  - Section 3, Lemma 3.2 (, Eqs. `\eqref{eq:partial}` and `\eqref{eq:radii}`):
    `Real.resonantBranchNode`, `Real.resonantBranchFreq`,
    `Real.resonantBranchFreq_mem_resonantInterval`, `Real.injective_resonantBranchFreq`,
    `Real.resonantCantorSet`, `Real.mk_resonantCantorSet_eq_continuum`,
    `Real.exists_uncountable_irrational_resonantCantorSet`.
  - Section 5, fourth Remark (Hausdorff dimension zero of $C$ and $C' = C / q$):
    `Real.dimH_range_resonantBranchFreq_eq_zero`, `Real.dimH_resonantCantorSet_eq_zero`,
    `Real.dimH_image_div_resonantCantorSet_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Cardinal ENNReal NNReal MeasureTheory Topology
open Filter MeasureTheory Metric Set

namespace Real

/-! ### Block partition -/

/-- Length $L_j = R^j$ of the $j$-th index block in the resonant-frequency tree construction. -/
def resonantBlockLen (R j : ℕ) : ℕ := R ^ j

/-- Unfolding equation for `Real.resonantBlockLen`. -/
theorem resonantBlockLen_def (R j : ℕ) : resonantBlockLen R j = R ^ j := rfl

@[simp, grind =]
theorem resonantBlockLen_zero (R : ℕ) : resonantBlockLen R 0 = 1 := rfl

@[simp, grind =]
theorem resonantBlockLen_one (R : ℕ) : resonantBlockLen R 1 = R := pow_one R

/-- Cumulative endpoint $N_j = \sum_{i=1}^j R^i$ of the first $j$ index blocks, with $N_0 = 0$. -/
def resonantBlockEnd (R j : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 j, R ^ i

/-- Unfolding equation for `Real.resonantBlockEnd`. -/
theorem resonantBlockEnd_def (R j : ℕ) :
    resonantBlockEnd R j = ∑ i ∈ Finset.Icc 1 j, R ^ i := rfl

@[simp, grind =]
theorem resonantBlockEnd_zero (R : ℕ) : resonantBlockEnd R 0 = 0 := by
  simp [resonantBlockEnd_def]

/-- Recurrence $N_{j+1} = N_j + R^{j+1}$ for the cumulative block endpoints. -/
theorem resonantBlockEnd_succ (R j : ℕ) :
    resonantBlockEnd R (j + 1) = resonantBlockEnd R j + R ^ (j + 1) := by
  rw [resonantBlockEnd_def, resonantBlockEnd_def,
    Finset.sum_Icc_succ_top (Nat.le_add_left 1 j)]

private lemma monotone_resonantBlockEnd (R : ℕ) : Monotone (resonantBlockEnd R) := by
  refine monotone_nat_of_le_succ fun j ↦ ?_
  rw [resonantBlockEnd_succ]
  exact Nat.le_add_right _ _

private lemma le_resonantBlockEnd {R : ℕ} (hR : 1 ≤ R) (j : ℕ) : j ≤ resonantBlockEnd R j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [resonantBlockEnd_succ]
    have hpow : 1 ≤ R ^ (j + 1) := Nat.one_le_pow (j + 1) R hR
    lia

/-- The $j$-th index block $B_j = \{n \in \mathbb{N} : N_{j-1} < n \le N_j\}$. -/
def resonantBlock (R j : ℕ) : Finset ℕ :=
  Finset.Ioc (resonantBlockEnd R (j - 1)) (resonantBlockEnd R j)

/-- Unfolding equation for `Real.resonantBlock`. -/
theorem resonantBlock_def (R j : ℕ) :
    resonantBlock R j = Finset.Ioc (resonantBlockEnd R (j - 1)) (resonantBlockEnd R j) := rfl

@[simp, grind =]
theorem mem_resonantBlock_iff {R j n : ℕ} :
    n ∈ resonantBlock R j ↔ resonantBlockEnd R (j - 1) < n ∧ n ≤ resonantBlockEnd R j :=
  Finset.mem_Ioc

/-- For $j \ge 1$, the cardinality of the $j$-th index block $B_j$ equals $L_j = R^j$. -/
theorem card_resonantBlock {R j : ℕ} (hj : 1 ≤ j) :
    (resonantBlock R j).card = resonantBlockLen R j := by
  rw [resonantBlock_def, resonantBlockLen_def, Nat.card_Ioc]
  have hsucc : resonantBlockEnd R j = resonantBlockEnd R (j - 1) + R ^ j := by
    conv_lhs => rw [← Nat.sub_add_cancel hj]
    rw [resonantBlockEnd_succ, Nat.sub_add_cancel hj]
  rw [hsucc, Nat.add_sub_cancel_left]

/-- The index blocks $B_j$ for $j \ge 1$ are pairwise disjoint. -/
theorem pairwiseDisjoint_resonantBlock {R : ℕ} :
    ({j : ℕ | 1 ≤ j} : Set ℕ).PairwiseDisjoint (resonantBlock R) := by
  intro i hi j hj hij
  wlog hlt : i < j generalizing i j
  · exact (this hj hi hij.symm (by lia)).symm
  change Disjoint (resonantBlock R i) (resonantBlock R j)
  rw [Finset.disjoint_left]
  intro n hni hnj
  rw [mem_resonantBlock_iff] at hni hnj
  have hle : resonantBlockEnd R i ≤ resonantBlockEnd R (j - 1) :=
    monotone_resonantBlockEnd R (by lia)
  lia

/-- For $R \ge 1$ and $n \ge 1$, there is a unique block index $j \ge 1$ with $n \in B_j$. -/
theorem existsUnique_mem_resonantBlock {R n : ℕ} (hR : 1 ≤ R) (hn : 1 ≤ n) :
    ∃! j : ℕ, 1 ≤ j ∧ n ∈ resonantBlock R j := by
  classical
  have hex : ∃ k : ℕ, n ≤ resonantBlockEnd R k := ⟨n, le_resonantBlockEnd hR n⟩
  let j := Nat.find hex
  have hj_le : n ≤ resonantBlockEnd R j := Nat.find_spec hex
  have hj_pos : 1 ≤ j := by
    by_contra h0
    have hj0 : j = 0 := by lia
    rw [hj0, resonantBlockEnd_zero] at hj_le
    lia
  have hj_gt : resonantBlockEnd R (j - 1) < n := by
    have hlt : j - 1 < j := by lia
    exact not_le.mp (Nat.find_min hex hlt)
  refine ⟨j, ⟨hj_pos, mem_resonantBlock_iff.mpr ⟨hj_gt, hj_le⟩⟩, ?_⟩
  rintro k ⟨hk_pos, hnk⟩
  by_contra hkj
  have hdisj := pairwiseDisjoint_resonantBlock (R := R) hk_pos hj_pos hkj
  exact Finset.disjoint_left.mp hdisj hnk (mem_resonantBlock_iff.mpr ⟨hj_gt, hj_le⟩)

/-- Unique block index $j \ge 1$ such that $n \in B_j$ when $R \ge 1$ and $n \ge 1$, and $0$ when
$R = 0$ or $n = 0$. -/
noncomputable def resonantBlockIndex (R n : ℕ) : ℕ :=
  if h : 1 ≤ R ∧ 1 ≤ n then (existsUnique_mem_resonantBlock h.1 h.2).choose else 0

/-- Unfolding equation for `Real.resonantBlockIndex`. -/
theorem resonantBlockIndex_def (R n : ℕ) :
    resonantBlockIndex R n =
      if h : 1 ≤ R ∧ 1 ≤ n then (existsUnique_mem_resonantBlock h.1 h.2).choose else 0 := rfl

/-- For $R \ge 1$ and $n \ge 1$, the unique block index of $n$ satisfies $1 \le j$. -/
theorem one_le_resonantBlockIndex {R n : ℕ} (hR : 1 ≤ R) (hn : 1 ≤ n) :
    1 ≤ resonantBlockIndex R n := by
  have h : 1 ≤ R ∧ 1 ≤ n := ⟨hR, hn⟩
  rw [resonantBlockIndex_def]
  simp only [h]
  exact (existsUnique_mem_resonantBlock hR hn).choose_spec.1.1

/-- For $R \ge 1$ and $n \ge 1$, $n$ belongs to the block indexed by `resonantBlockIndex R n`. -/
theorem mem_resonantBlock_resonantBlockIndex {R n : ℕ} (hR : 1 ≤ R) (hn : 1 ≤ n) :
    n ∈ resonantBlock R (resonantBlockIndex R n) := by
  have h : 1 ≤ R ∧ 1 ≤ n := ⟨hR, hn⟩
  rw [resonantBlockIndex_def]
  simp only [h]
  exact (existsUnique_mem_resonantBlock hR hn).choose_spec.1.2

/-- If $j \ge 1$ and $n \in B_j$, then the unique block index of $n$ equals $j$. -/
theorem resonantBlockIndex_eq_of_mem {R j n : ℕ} (hj : 1 ≤ j) (hn : n ∈ resonantBlock R j) :
    resonantBlockIndex R n = j := by
  have hn_bounds := mem_resonantBlock_iff.mp hn
  have hn1 : 1 ≤ n := by lia
  have hsucc : resonantBlockEnd R j = resonantBlockEnd R (j - 1) + R ^ j := by
    conv_lhs => rw [← Nat.sub_add_cancel hj]
    rw [resonantBlockEnd_succ, Nat.sub_add_cancel hj]
  have hRpow : 0 < R ^ j := by lia
  have hR : 1 ≤ R := by
    by_contra hR0
    have hR_eq : R = 0 := by lia
    rw [hR_eq, zero_pow (by lia)] at hRpow
    lia
  have h : 1 ≤ R ∧ 1 ≤ n := ⟨hR, hn1⟩
  rw [resonantBlockIndex_def]
  simp only [h]
  exact ((existsUnique_mem_resonantBlock hR hn1).choose_spec.2 j ⟨hj, hn⟩).symm

private lemma sub_one_mul_resonantBlockEnd (R j : ℕ) :
    ((R : ℝ) - 1) * (resonantBlockEnd R j : ℝ) = (R : ℝ) ^ (j + 1) - (R : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [resonantBlockEnd_succ, Nat.cast_add, Nat.cast_pow, mul_add, ih]
    ring

/-- Strict geometric-sum bound $N_j < \frac{R}{R - 1} L_j$ for $R \ge 2$ and $j \ge 1$. -/
theorem resonantBlockEnd_lt_div_mul {R j : ℕ} (hR : 2 ≤ R) (hj : 1 ≤ j) :
    (resonantBlockEnd R j : ℝ) < (R : ℝ) / ((R : ℝ) - 1) * (resonantBlockLen R j : ℝ) := by
  rw [← card_resonantBlock hj]
  have hR_real : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hR_sub : (0 : ℝ) < (R : ℝ) - 1 := by linarith
  rw [card_resonantBlock hj, resonantBlockLen_def, Nat.cast_pow, div_mul_eq_mul_div,
    lt_div_iff₀ hR_sub, mul_comm ((resonantBlockEnd R j : ℝ)), sub_one_mul_resonantBlockEnd]
  have hpow : (R : ℝ) ^ (j + 1) = (R : ℝ) * (R : ℝ) ^ j := by ring
  linarith

/-- Geometric-sum bound $N_j \le \frac{R}{R - 1} L_j$ for $R \ge 2$ and all $j \ge 0$. -/
theorem resonantBlockEnd_le_div_mul {R j : ℕ} (hR : 2 ≤ R) :
    (resonantBlockEnd R j : ℝ) ≤ (R : ℝ) / ((R : ℝ) - 1) * (resonantBlockLen R j : ℝ) := by
  rcases eq_zero_or_pos j with rfl | hj
  · rw [resonantBlockEnd_zero, resonantBlockLen_zero, Nat.cast_zero, Nat.cast_one, mul_one]
    have hR_real : (2 : ℝ) ≤ R := by exact_mod_cast hR
    exact div_nonneg (by linarith) (by linarith)
  · exact (resonantBlockEnd_lt_div_mul hR hj).le

/-! ### Binary tree radii, drift bound, centres, and intervals -/

/-- Radius $r_j = \kappa / R^j$ assigned to node $j$ of the binary tree. -/
noncomputable def resonantRadius (R : ℕ) (κ : ℝ) (j : ℕ) : ℝ :=
  κ / ((R : ℝ) ^ j)

/-- Unfolding equation for `Real.resonantRadius`. -/
theorem resonantRadius_def (R : ℕ) (κ : ℝ) (j : ℕ) :
    resonantRadius R κ j = κ / ((R : ℝ) ^ j) := rfl

/-- For $R \ge 1$ and $\kappa > 0$, every tree radius $r_j = \kappa / R^j$ is strictly positive. -/
theorem resonantRadius_pos {R j : ℕ} (hR : 1 ≤ R) {κ : ℝ} (hκ : 0 < κ) :
    0 < resonantRadius R κ j := by
  rw [resonantRadius_def]
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  positivity

/-- Uniform block drift bound $N_j r_j \le \frac{\kappa R}{R - 1}$ for $R \ge 2$ and
$\kappa \ge 0$. -/
theorem resonantBlockEnd_mul_resonantRadius_le {R j : ℕ} (hR : 2 ≤ R) {κ : ℝ} (hκ : 0 ≤ κ) :
    (resonantBlockEnd R j : ℝ) * resonantRadius R κ j ≤ κ * (R : ℝ) / ((R : ℝ) - 1) := by
  have hR_pos : (0 : ℝ) < R := by
    have : (2 : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  have hpow_pos : (0 : ℝ) < (R : ℝ) ^ j := pow_pos hR_pos j
  have hr_nonneg : 0 ≤ resonantRadius R κ j := by
    rw [resonantRadius_def]
    exact div_nonneg hκ hpow_pos.le
  calc
    (resonantBlockEnd R j : ℝ) * resonantRadius R κ j
        ≤ ((R : ℝ) / ((R : ℝ) - 1) * (resonantBlockLen R j : ℝ)) * resonantRadius R κ j :=
      mul_le_mul_of_nonneg_right (resonantBlockEnd_le_div_mul hR) hr_nonneg
    _ = κ * (R : ℝ) / ((R : ℝ) - 1) := by
      rw [resonantBlockLen_def, Nat.cast_pow, resonantRadius_def]
      field_simp [hpow_pos.ne']

/-- Centre $\theta_j$ of the $j$-th interval in the binary tree, defined recursively by
$\theta_j = 1/2$ for $j \le 1$, $\theta_{2j} = \theta_j - r_j / 2$, and
$\theta_{2j+1} = \theta_j + r_j / 2$. -/
noncomputable def resonantCenter (R : ℕ) (κ : ℝ) : ℕ → ℝ
  | j =>
    if _ : j ≤ 1 then
      1 / 2
    else if j % 2 = 0 then
      resonantCenter R κ (j / 2) - resonantRadius R κ (j / 2) / 2
    else
      resonantCenter R κ (j / 2) + resonantRadius R κ (j / 2) / 2
termination_by j => j
decreasing_by
  all_goals exact Nat.div_lt_self (by lia) (by decide)

@[simp, grind =]
theorem resonantCenter_one (R : ℕ) (κ : ℝ) : resonantCenter R κ 1 = 1 / 2 := by
  rw [resonantCenter]
  simp

@[simp, grind =]
theorem resonantCenter_two_mul (R : ℕ) (κ : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    resonantCenter R κ (2 * j) = resonantCenter R κ j - resonantRadius R κ j / 2 := by
  conv_lhs => rw [resonantCenter]
  have hle : ¬ 2 * j ≤ 1 := by lia
  have hmod : (2 * j) % 2 = 0 := by lia
  have hdiv : (2 * j) / 2 = j := by lia
  simp only [hle, ↓reduceDIte, hmod, ↓reduceIte, hdiv]

@[simp, grind =]
theorem resonantCenter_two_mul_add_one (R : ℕ) (κ : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    resonantCenter R κ (2 * j + 1) = resonantCenter R κ j + resonantRadius R κ j / 2 := by
  conv_lhs => rw [resonantCenter]
  have hle : ¬ 2 * j + 1 ≤ 1 := by lia
  have hmod : ¬ (2 * j + 1) % 2 = 0 := by lia
  have hdiv : (2 * j + 1) / 2 = j := by lia
  simp only [hle, ↓reduceDIte, hmod, ↓reduceIte, hdiv]

/-- Closed interval $J_j = [\theta_j - r_j, \theta_j + r_j]$ associated with node $j$ of the
binary tree. -/
noncomputable def resonantInterval (R : ℕ) (κ : ℝ) (j : ℕ) : Set ℝ :=
  Set.Icc (resonantCenter R κ j - resonantRadius R κ j)
    (resonantCenter R κ j + resonantRadius R κ j)

/-- Unfolding equation for `Real.resonantInterval`. -/
theorem resonantInterval_def (R : ℕ) (κ : ℝ) (j : ℕ) :
    resonantInterval R κ j =
      Set.Icc (resonantCenter R κ j - resonantRadius R κ j)
        (resonantCenter R κ j + resonantRadius R κ j) := rfl

@[simp, grind =]
theorem mem_resonantInterval_iff {R j : ℕ} {κ θ : ℝ} :
    θ ∈ resonantInterval R κ j ↔
      resonantCenter R κ j - resonantRadius R κ j ≤ θ ∧
        θ ≤ resonantCenter R κ j + resonantRadius R κ j :=
  Set.mem_Icc

/-- Every element $\theta \in J_j$ lies within distance $r_j$ of the interval centre $\theta_j$. -/
theorem abs_sub_resonantCenter_le_of_mem {R j : ℕ} {κ θ : ℝ}
    (hθ : θ ∈ resonantInterval R κ j) :
    |θ - resonantCenter R κ j| ≤ resonantRadius R κ j := by
  rw [mem_resonantInterval_iff] at hθ
  rw [abs_le]
  exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

/-! ### Nested and disjoint intervals in the binary tree -/

private lemma resonantRadius_lt_half_of_succ_le {R : ℕ} (hR : 3 ≤ R) {κ : ℝ} (hκ₀ : 0 < κ)
    {j m : ℕ} (hm : j + 1 ≤ m) :
    resonantRadius R κ m < resonantRadius R κ j / 2 := by
  have hR1 : 1 ≤ R := by lia
  have hR_real : (3 : ℝ) ≤ R := by exact_mod_cast hR
  have hpow_pos : (0 : ℝ) < (R : ℝ) ^ j := pow_pos (by linarith) j
  have hpow_le : (R : ℝ) ^ j * 3 ≤ (R : ℝ) ^ m := by
    calc
      (R : ℝ) ^ j * 3 ≤ (R : ℝ) ^ j * (R : ℝ) :=
        mul_le_mul_of_nonneg_left hR_real hpow_pos.le
      _ = (R : ℝ) ^ (j + 1) := (pow_succ (R : ℝ) j).symm
      _ ≤ (R : ℝ) ^ m := pow_le_pow_right₀ (by linarith) hm
  have hle : resonantRadius R κ m ≤ resonantRadius R κ j / 3 := by
    rw [resonantRadius_def, resonantRadius_def, div_div]
    exact div_le_div_of_nonneg_left hκ₀.le (by positivity) hpow_le
  have hr_pos : 0 < resonantRadius R κ j := resonantRadius_pos hR1 hκ₀
  linarith

/-- For $R \ge 3$, $\kappa > 0$, and $j \ge 1$, the left-child interval $J_{2j}$ is contained in
the open left half $(\theta_j - r_j, \theta_j)$ of $J_j$. -/
theorem resonantInterval_two_mul_subset_Ioo {R : ℕ} (hR : 3 ≤ R) {κ : ℝ} (hκ₀ : 0 < κ)
    {j : ℕ} (hj : 1 ≤ j) :
    resonantInterval R κ (2 * j) ⊆
      Set.Ioo (resonantCenter R κ j - resonantRadius R κ j) (resonantCenter R κ j) := by
  intro θ hθ
  rw [mem_resonantInterval_iff, resonantCenter_two_mul R κ hj] at hθ
  have hr_lt : resonantRadius R κ (2 * j) < resonantRadius R κ j / 2 :=
    resonantRadius_lt_half_of_succ_le hR hκ₀ (by lia)
  exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

/-- For $R \ge 3$, $\kappa > 0$, and $j \ge 1$, the right-child interval $J_{2j+1}$ is contained in
the open right half $(\theta_j, \theta_j + r_j)$ of $J_j$. -/
theorem resonantInterval_two_mul_add_one_subset_Ioo {R : ℕ} (hR : 3 ≤ R) {κ : ℝ} (hκ₀ : 0 < κ)
    {j : ℕ} (hj : 1 ≤ j) :
    resonantInterval R κ (2 * j + 1) ⊆
      Set.Ioo (resonantCenter R κ j) (resonantCenter R κ j + resonantRadius R κ j) := by
  intro θ hθ
  rw [mem_resonantInterval_iff, resonantCenter_two_mul_add_one R κ hj] at hθ
  have hr_lt : resonantRadius R κ (2 * j + 1) < resonantRadius R κ j / 2 :=
    resonantRadius_lt_half_of_succ_le hR hκ₀ (by lia)
  exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

/-- For $R \ge 3$, $\kappa > 0$, and $j \ge 1$, the left-child interval $J_{2j}$ is a subset of
its parent interval $J_j$. -/
theorem resonantInterval_two_mul_subset {R : ℕ} (hR : 3 ≤ R) {κ : ℝ} (hκ₀ : 0 < κ)
    {j : ℕ} (hj : 1 ≤ j) :
    resonantInterval R κ (2 * j) ⊆ resonantInterval R κ j := by
  intro θ hθ
  have hIoo := resonantInterval_two_mul_subset_Ioo hR hκ₀ hj hθ
  have hr_pos : 0 < resonantRadius R κ j := resonantRadius_pos (by lia) hκ₀
  exact mem_resonantInterval_iff.mpr ⟨hIoo.1.le, by linarith [hIoo.2]⟩

/-- For $R \ge 3$, $\kappa > 0$, and $j \ge 1$, the right-child interval $J_{2j+1}$ is a subset of
its parent interval $J_j$. -/
theorem resonantInterval_two_mul_add_one_subset {R : ℕ} (hR : 3 ≤ R) {κ : ℝ} (hκ₀ : 0 < κ)
    {j : ℕ} (hj : 1 ≤ j) :
    resonantInterval R κ (2 * j + 1) ⊆ resonantInterval R κ j := by
  intro θ hθ
  have hIoo := resonantInterval_two_mul_add_one_subset_Ioo hR hκ₀ hj hθ
  have hr_pos : 0 < resonantRadius R κ j := resonantRadius_pos (by lia) hκ₀
  exact mem_resonantInterval_iff.mpr ⟨by linarith [hIoo.1], hIoo.2.le⟩

/-- For $R \ge 3$, $\kappa > 0$, and $j \ge 1$, the two child intervals $J_{2j}$ and $J_{2j+1}$
are disjoint. -/
theorem disjoint_resonantInterval_children {R : ℕ} (hR : 3 ≤ R) {κ : ℝ} (hκ₀ : 0 < κ)
    {j : ℕ} (hj : 1 ≤ j) :
    Disjoint (resonantInterval R κ (2 * j)) (resonantInterval R κ (2 * j + 1)) := by
  rw [Set.disjoint_left]
  intro θ hleft hright
  have h1 := (resonantInterval_two_mul_subset_Ioo hR hκ₀ hj hleft).2
  have h2 := (resonantInterval_two_mul_add_one_subset_Ioo hR hκ₀ hj hright).1
  linarith

/-- For $R \ge 3$, $\kappa > 0$, and $j \ge 1$, every tree interval $J_j$ is contained in the root
interval $J_1$. -/
theorem resonantInterval_subset_one {R : ℕ} (hR : 3 ≤ R) {κ : ℝ} (hκ₀ : 0 < κ)
    {j : ℕ} (hj : 1 ≤ j) :
    resonantInterval R κ j ⊆ resonantInterval R κ 1 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases eq_or_lt_of_le hj with rfl | hgt
    · exact Subset.rfl
    · have hp_lt : j / 2 < j := Nat.div_lt_self (by lia) (by decide)
      have hp_pos : 1 ≤ j / 2 := by lia
      rcases (by lia : j = 2 * (j / 2) ∨ j = 2 * (j / 2) + 1) with hj_even | hj_odd
      · rw [hj_even]
        exact (resonantInterval_two_mul_subset hR hκ₀ hp_pos).trans (ih (j / 2) hp_lt hp_pos)
      · rw [hj_odd]
        exact (resonantInterval_two_mul_add_one_subset hR hκ₀ hp_pos).trans
          (ih (j / 2) hp_lt hp_pos)

/-- For $R \ge 3$ and $0 < \kappa \le 1/4$, the root interval $J_1$ is a strict subset of
$(0, 1)$. -/
theorem resonantInterval_one_ssubset_Ioo {R : ℕ} (hR : 3 ≤ R) {κ : ℝ} (hκ₀ : 0 < κ)
    (hκ : κ ≤ 1 / 4) :
    resonantInterval R κ 1 ⊂ Set.Ioo 0 1 := by
  have hR_real : (3 : ℝ) ≤ R := by exact_mod_cast hR
  have hr1 : resonantRadius R κ 1 ≤ 1 / 12 := by
    rw [resonantRadius_def, pow_one]
    calc
      κ / (R : ℝ) ≤ κ / 3 := div_le_div_of_nonneg_left hκ₀.le (by norm_num) hR_real
      _ ≤ (1 / 4) / 3 := by linarith
      _ = 1 / 12 := by norm_num
  refine Set.ssubset_iff_of_subset ?_ |>.mpr ?_
  · intro θ hθ
    rw [mem_resonantInterval_iff, resonantCenter_one] at hθ
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  · refine ⟨1 / 4, by norm_num, fun hmem ↦ ?_⟩
    rw [mem_resonantInterval_iff, resonantCenter_one] at hmem
    linarith [hmem.1]

/-- For $R \ge 3$, $0 < \kappa \le 1/4$, and $j \ge 1$, every tree interval $J_j$ is contained in
$(0, 1)$. -/
theorem resonantInterval_subset_Ioo {R : ℕ} (hR : 3 ≤ R) {κ : ℝ} (hκ₀ : 0 < κ)
    (hκ : κ ≤ 1 / 4) {j : ℕ} (hj : 1 ≤ j) :
    resonantInterval R κ j ⊆ Set.Ioo 0 1 :=
  (resonantInterval_subset_one hR hκ₀ hj).trans (resonantInterval_one_ssubset_Ioo hR hκ₀ hκ).subset

/-! ### Branch frequencies and uncountable irrational Cantor-type set -/

/-- Node $n_k(\omega)$ at depth $k$ along a binary branch $\omega : \mathbb{N} \to \mathrm{Bool}$,
starting at the root $n_0(\omega) = 1$ and advancing to $2 n_k(\omega)$ or $2 n_k(\omega) + 1$. -/
def resonantBranchNode (ω : ℕ → Bool) : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * resonantBranchNode ω k + (if ω k then 1 else 0)

@[simp, grind =]
theorem resonantBranchNode_zero (ω : ℕ → Bool) : resonantBranchNode ω 0 = 1 := rfl

@[simp, grind =]
theorem resonantBranchNode_succ (ω : ℕ → Bool) (k : ℕ) :
    resonantBranchNode ω (k + 1) =
      2 * resonantBranchNode ω k + (if ω k then 1 else 0) := rfl

/-- Every node $n_k(\omega)$ along a branch satisfies $1 \le n_k(\omega)$. -/
theorem one_le_resonantBranchNode (ω : ℕ → Bool) (k : ℕ) :
    1 ≤ resonantBranchNode ω k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [resonantBranchNode_succ]
    lia

/-- At depth $K$, the branch node satisfies the exponential lower bound $2^K \le n_K(\omega)$. -/
theorem two_pow_le_resonantBranchNode (ω : ℕ → Bool) (K : ℕ) :
    2 ^ K ≤ resonantBranchNode ω K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [resonantBranchNode_succ, pow_succ']
    lia

/-- The sequence of nodes $k \mapsto n_k(\omega)$ along any branch is strictly increasing. -/
theorem strictMono_resonantBranchNode (ω : ℕ → Bool) :
    StrictMono (resonantBranchNode ω) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have h1 : 1 ≤ resonantBranchNode ω k := one_le_resonantBranchNode ω k
  rw [resonantBranchNode_succ]
  lia

private lemma add_le_resonantBranchNode_add (ω : ℕ → Bool) (K i : ℕ) :
    resonantBranchNode ω K + i ≤ resonantBranchNode ω (K + i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 : 1 ≤ resonantBranchNode ω (K + i) := one_le_resonantBranchNode ω (K + i)
    rw [← Nat.add_assoc K i 1, resonantBranchNode_succ]
    lia

private lemma resonantBranchNode_congr {ω ω' : ℕ → Bool} {K : ℕ}
    (h : ∀ k < K, ω k = ω' k) :
    resonantBranchNode ω K = resonantBranchNode ω' K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [resonantBranchNode_succ, resonantBranchNode_succ,
      ih (fun k hk ↦ h k (Nat.lt_succ_of_lt hk)), h K (Nat.lt_succ_self K)]

private lemma resonantCenter_resonantBranchNode (R : ℕ) (κ : ℝ) (ω : ℕ → Bool) (K : ℕ) :
    resonantCenter R κ (resonantBranchNode ω K) =
      1 / 2 + ∑ k ∈ Finset.range K,
        (if ω k then (1 : ℝ) else -1) * (resonantRadius R κ (resonantBranchNode ω k) / 2) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hj : 1 ≤ resonantBranchNode ω K := one_le_resonantBranchNode ω K
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, resonantBranchNode_succ]
    cases hω : ω K
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, neg_one_mul]
      rw [resonantCenter_two_mul R κ hj, sub_eq_add_neg]
    · simp only [↓reduceIte, one_mul]
      rw [resonantCenter_two_mul_add_one R κ hj]

/-- Limit frequency
$\theta(\omega) = \frac{1}{2} + \sum_{k=0}^\infty \sigma_k \frac{r_{n_k(\omega)}}{2}$
associated with an infinite binary branch $\omega : \mathbb{N} \to \mathrm{Bool}$. -/
noncomputable def resonantBranchFreq (R : ℕ) (κ : ℝ) (ω : ℕ → Bool) : ℝ :=
  1 / 2 + ∑' k : ℕ,
    (if ω k then (1 : ℝ) else -1) * (resonantRadius R κ (resonantBranchNode ω k) / 2)

/-- Unfolding equation for `Real.resonantBranchFreq`. -/
theorem resonantBranchFreq_def (R : ℕ) (κ : ℝ) (ω : ℕ → Bool) :
    resonantBranchFreq R κ ω =
      1 / 2 + ∑' k : ℕ,
        (if ω k then (1 : ℝ) else -1) * (resonantRadius R κ (resonantBranchNode ω k) / 2) := rfl

private lemma norm_branchTerm_le {R : ℕ} (hR : 1 ≤ R) {κ : ℝ} (hκ₀ : 0 < κ)
    (ω : ℕ → Bool) (K i : ℕ) :
    ‖(if ω (K + i) then (1 : ℝ) else -1) *
        (resonantRadius R κ (resonantBranchNode ω (K + i)) / 2)‖ ≤
      (resonantRadius R κ (resonantBranchNode ω K) / 2) * ((R : ℝ)⁻¹) ^ i := by
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hR_ge_one : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hsign : ‖(if ω (K + i) then (1 : ℝ) else -1)‖ = 1 := by
    cases ω (K + i) <;> simp
  have hr_pos : 0 < resonantRadius R κ (resonantBranchNode ω (K + i)) :=
    resonantRadius_pos hR hκ₀
  rw [norm_mul, hsign, one_mul, Real.norm_of_nonneg (by positivity)]
  have hrad_le :
      resonantRadius R κ (resonantBranchNode ω (K + i)) ≤
        resonantRadius R κ (resonantBranchNode ω K + i) := by
    rw [resonantRadius_def, resonantRadius_def]
    exact div_le_div_of_nonneg_left hκ₀.le (pow_pos hR_pos _)
      (pow_le_pow_right₀ hR_ge_one (add_le_resonantBranchNode_add ω K i))
  have hrad_eq :
      resonantRadius R κ (resonantBranchNode ω K + i) / 2 =
        (resonantRadius R κ (resonantBranchNode ω K) / 2) * ((R : ℝ)⁻¹) ^ i := by
    rw [resonantRadius_def, resonantRadius_def, pow_add, inv_pow]
    ring
  linarith

/-- For $R \ge 3$ and $\kappa > 0$, the branch frequency $\theta(\omega)$ belongs to the interval
$J_{n_K(\omega)}$ at every depth $K \ge 0$ along $\omega$. -/
theorem resonantBranchFreq_mem_resonantInterval {R : ℕ} (hR : 3 ≤ R) {κ : ℝ} (hκ₀ : 0 < κ)
    (ω : ℕ → Bool) (K : ℕ) :
    resonantBranchFreq R κ ω ∈ resonantInterval R κ (resonantBranchNode ω K) := by
  have hR1 : 1 ≤ R := by lia
  have hR_real : (3 : ℝ) ≤ R := by exact_mod_cast hR
  have hR_inv_nonneg : (0 : ℝ) ≤ (R : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
  have hR_inv_lt : (R : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  let f : ℕ → ℝ := fun k ↦
    (if ω k then (1 : ℝ) else -1) * (resonantRadius R κ (resonantBranchNode ω k) / 2)
  have hgeom : Summable (fun i : ℕ ↦ ((R : ℝ)⁻¹) ^ i) :=
    summable_geometric_of_lt_one hR_inv_nonneg hR_inv_lt
  have hf_sum : Summable f := by
    refine Summable.of_norm_bounded (hgeom.mul_left
      (resonantRadius R κ (resonantBranchNode ω 0) / 2)) fun i ↦ ?_
    simpa only [zero_add] using norm_branchTerm_le hR1 hκ₀ ω 0 i
  have htail_norm_sum : Summable (fun i : ℕ ↦ ‖f (K + i)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_branchTerm_le hR1 hκ₀ ω K)
      (hgeom.mul_left (resonantRadius R κ (resonantBranchNode ω K) / 2))
  have hdiff :
      resonantBranchFreq R κ ω - resonantCenter R κ (resonantBranchNode ω K) =
        ∑' i : ℕ, f (K + i) := by
    rw [resonantBranchFreq_def, resonantCenter_resonantBranchNode, add_sub_add_left_eq_sub]
    change ∑' k : ℕ, f k - ∑ k ∈ Finset.range K, f k = ∑' i : ℕ, f (K + i)
    rw [← hf_sum.sum_add_tsum_nat_add K, add_sub_cancel_left]
    simp_rw [Nat.add_comm _ K]
  have hrK_pos : 0 < resonantRadius R κ (resonantBranchNode ω K) :=
    resonantRadius_pos hR1 hκ₀
  have hinv_le : (1 - (R : ℝ)⁻¹)⁻¹ ≤ 3 / 2 := by
    have hR_inv_le : (R : ℝ)⁻¹ ≤ 1 / 3 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) hR_real
    have hsub : 2 / 3 ≤ 1 - (R : ℝ)⁻¹ := by linarith
    calc
      (1 - (R : ℝ)⁻¹)⁻¹ ≤ ((2 : ℝ) / 3)⁻¹ := inv_anti₀ (by norm_num) hsub
      _ = 3 / 2 := by norm_num
  have habs :
      |resonantBranchFreq R κ ω - resonantCenter R κ (resonantBranchNode ω K)| ≤
        resonantRadius R κ (resonantBranchNode ω K) := by
    rw [hdiff, ← Real.norm_eq_abs]
    calc
      ‖∑' i : ℕ, f (K + i)‖ ≤ ∑' i : ℕ, ‖f (K + i)‖ := norm_tsum_le_tsum_norm htail_norm_sum
      _ ≤ ∑' i : ℕ, (resonantRadius R κ (resonantBranchNode ω K) / 2) * ((R : ℝ)⁻¹) ^ i :=
        htail_norm_sum.tsum_le_tsum (norm_branchTerm_le hR1 hκ₀ ω K)
          (hgeom.mul_left (resonantRadius R κ (resonantBranchNode ω K) / 2))
      _ = (resonantRadius R κ (resonantBranchNode ω K) / 2) * (1 - (R : ℝ)⁻¹)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hR_inv_nonneg hR_inv_lt]
      _ ≤ (resonantRadius R κ (resonantBranchNode ω K) / 2) * (3 / 2) :=
        mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ ≤ resonantRadius R κ (resonantBranchNode ω K) := by linarith
  rw [abs_le] at habs
  exact mem_resonantInterval_iff.mpr ⟨by linarith [habs.1], by linarith [habs.2]⟩

/-- For $R \ge 3$ and $\kappa > 0$, the branch limit map $\omega \mapsto \theta(\omega)$ is
injective. -/
theorem injective_resonantBranchFreq {R : ℕ} (hR : 3 ≤ R) {κ : ℝ} (hκ₀ : 0 < κ) :
    Function.Injective (resonantBranchFreq R κ) := by
  intro ω ω' hθ
  by_contra hne
  classical
  have hex : ∃ k : ℕ, ω k ≠ ω' k := Function.ne_iff.mp hne
  let ℓ := Nat.find hex
  have hℓ_ne : ω ℓ ≠ ω' ℓ := Nat.find_spec hex
  have hnode_eq : resonantBranchNode ω ℓ = resonantBranchNode ω' ℓ :=
    resonantBranchNode_congr fun k hk ↦ not_not.mp (Nat.find_min hex hk)
  let j := resonantBranchNode ω ℓ
  have hj : 1 ≤ j := one_le_resonantBranchNode ω ℓ
  have hmem1 : resonantBranchFreq R κ ω ∈ resonantInterval R κ (resonantBranchNode ω (ℓ + 1)) :=
    resonantBranchFreq_mem_resonantInterval hR hκ₀ ω (ℓ + 1)
  have hmem2 : resonantBranchFreq R κ ω' ∈ resonantInterval R κ (resonantBranchNode ω' (ℓ + 1)) :=
    resonantBranchFreq_mem_resonantInterval hR hκ₀ ω' (ℓ + 1)
  rw [resonantBranchNode_succ, show resonantBranchNode ω ℓ = j from rfl] at hmem1
  rw [resonantBranchNode_succ, ← hnode_eq, show resonantBranchNode ω ℓ = j from rfl, ← hθ] at hmem2
  have hdisj := disjoint_resonantInterval_children hR hκ₀ hj
  cases hω : ω ℓ <;> cases hω' : ω' ℓ
  · exact hℓ_ne (hω.trans hω'.symm)
  · simp only [hω, Bool.false_eq_true, ↓reduceIte, add_zero] at hmem1
    simp only [hω', ↓reduceIte] at hmem2
    exact Set.disjoint_left.mp hdisj hmem1 hmem2
  · simp only [hω, ↓reduceIte] at hmem1
    simp only [hω', Bool.false_eq_true, ↓reduceIte, add_zero] at hmem2
    exact Set.disjoint_left.mp hdisj hmem2 hmem1
  · exact hℓ_ne (hω.trans hω'.symm)

/-- Cantor-type set $C = \{\theta(\omega) : \omega \in \{0,1\}^{\mathbb{N}}\} \setminus \mathbb{Q}$
of irrational resonant frequencies. -/
noncomputable def resonantCantorSet (R : ℕ) (κ : ℝ) : Set ℝ :=
  Set.range (resonantBranchFreq R κ) \ Set.range ((↑) : ℚ → ℝ)

/-- Unfolding equation for `Real.resonantCantorSet`. -/
theorem resonantCantorSet_def (R : ℕ) (κ : ℝ) :
    resonantCantorSet R κ =
      Set.range (resonantBranchFreq R κ) \ Set.range ((↑) : ℚ → ℝ) := rfl

/-- For $R \ge 3$ and $\kappa > 0$, the resonant Cantor-type set $C$ has the cardinality of the
continuum. -/
theorem mk_resonantCantorSet_eq_continuum {R : ℕ} (hR : 3 ≤ R) {κ : ℝ} (hκ₀ : 0 < κ) :
    Cardinal.mk (resonantCantorSet R κ) = Cardinal.continuum := by
  have hrange : #(Set.range (resonantBranchFreq R κ)) = 𝔠 := by
    rw [Cardinal.mk_range_eq _ (injective_resonantBranchFreq hR hκ₀)]
    simp
  have hQ : #(Set.range ((↑) : ℚ → ℝ)) ≤ ℵ₀ := (Set.countable_range _).le_aleph0
  have hupper : #(resonantCantorSet R κ) ≤ 𝔠 :=
    (Cardinal.mk_le_mk_of_subset sdiff_subset).trans_eq hrange
  have hcover :
      Set.range (resonantBranchFreq R κ) ⊆
        resonantCantorSet R κ ∪ Set.range ((↑) : ℚ → ℝ) := by
    intro x hx
    by_cases hq : x ∈ Set.range ((↑) : ℚ → ℝ)
    · exact Or.inr hq
    · exact Or.inl ⟨hx, hq⟩
  have hsum : 𝔠 ≤ #(resonantCantorSet R κ) + #(Set.range ((↑) : ℚ → ℝ)) := by
    calc
      𝔠 = #(Set.range (resonantBranchFreq R κ)) := hrange.symm
      _ ≤ #(↑(resonantCantorSet R κ ∪ Set.range ((↑) : ℚ → ℝ))) :=
        Cardinal.mk_le_mk_of_subset hcover
      _ ≤ #(resonantCantorSet R κ) + #(Set.range ((↑) : ℚ → ℝ)) := Cardinal.mk_union_le _ _
  have hinf : ℵ₀ ≤ #(resonantCantorSet R κ) := by
    by_contra hlt
    push Not at hlt
    have hadd_le : #(resonantCantorSet R κ) + #(Set.range ((↑) : ℚ → ℝ)) ≤ ℵ₀ := by
      calc
        #(resonantCantorSet R κ) + #(Set.range ((↑) : ℚ → ℝ)) ≤ ℵ₀ + ℵ₀ := add_le_add hlt.le hQ
        _ = ℵ₀ := Cardinal.add_eq_self le_rfl
    exact Cardinal.aleph0_lt_continuum.not_ge (hsum.trans hadd_le)
  have hlower : 𝔠 ≤ #(resonantCantorSet R κ) := by
    rwa [Cardinal.add_eq_left hinf (hQ.trans hinf)] at hsum
  exact le_antisymm hupper hlower

/-- For $R \ge 3$ and $\kappa > 0$, the resonant Cantor-type set $C$ is uncountable. -/
theorem not_countable_resonantCantorSet {R : ℕ} (hR : 3 ≤ R) {κ : ℝ} (hκ₀ : 0 < κ) :
    ¬ (resonantCantorSet R κ).Countable := by
  intro hc
  have hle : #(resonantCantorSet R κ) ≤ ℵ₀ := hc.le_aleph0
  rw [mk_resonantCantorSet_eq_continuum hR hκ₀] at hle
  exact Cardinal.aleph0_lt_continuum.not_ge hle

/-- For $R \ge 3$ and $0 < \kappa \le 1/4$, the resonant Cantor-type set $C$ is contained in
$(0, 1)$. -/
theorem resonantCantorSet_subset_Ioo {R : ℕ} (hR : 3 ≤ R) {κ : ℝ} (hκ₀ : 0 < κ)
    (hκ : κ ≤ 1 / 4) :
    resonantCantorSet R κ ⊆ Set.Ioo 0 1 := by
  rintro θ ⟨⟨ω, rfl⟩, -⟩
  have hmem1 : resonantBranchFreq R κ ω ∈ resonantInterval R κ 1 := by
    simpa only [resonantBranchNode_zero] using
      resonantBranchFreq_mem_resonantInterval hR hκ₀ ω 0
  exact (resonantInterval_one_ssubset_Ioo hR hκ₀ hκ).subset hmem1

/-- Every element of the resonant Cantor-type set $C$ is irrational. -/
theorem irrational_of_mem_resonantCantorSet {R : ℕ} {κ θ : ℝ}
    (hθ : θ ∈ resonantCantorSet R κ) :
    Irrational θ :=
  hθ.2

/-- For $R \ge 3$ and $\kappa > 0$, every $\theta \in C$ belongs to infinitely many tree intervals
$J_j$ with $j \ge 1$. -/
theorem infinite_mem_resonantInterval_of_mem_resonantCantorSet {R : ℕ} (hR : 3 ≤ R) {κ : ℝ}
    (hκ₀ : 0 < κ) {θ : ℝ} (hθ : θ ∈ resonantCantorSet R κ) :
    {j : ℕ | 1 ≤ j ∧ θ ∈ resonantInterval R κ j}.Infinite := by
  rcases hθ with ⟨⟨ω, rfl⟩, -⟩
  refine (Set.infinite_range_of_injective (strictMono_resonantBranchNode ω).injective).mono ?_
  rintro j ⟨K, rfl⟩
  exact ⟨one_le_resonantBranchNode ω K, resonantBranchFreq_mem_resonantInterval hR hκ₀ ω K⟩

/-- For $R \ge 3$ and $0 < \kappa \le 1/4$, there exists an uncountable subset $C \subseteq (0, 1)$
consisting entirely of irrational numbers such that every $\theta \in C$ lies in $J_j$ for
infinitely many $j \ge 1$. -/
theorem exists_uncountable_irrational_resonantCantorSet {R : ℕ} (hR : 3 ≤ R) {κ : ℝ}
    (hκ₀ : 0 < κ) (hκ : κ ≤ 1 / 4) :
    ∃ C : Set ℝ,
      C ⊆ Set.Ioo 0 1 ∧
      ¬ C.Countable ∧
      (∀ θ ∈ C, Irrational θ) ∧
      ∀ θ ∈ C, {j : ℕ | 1 ≤ j ∧ θ ∈ resonantInterval R κ j}.Infinite :=
  ⟨resonantCantorSet R κ,
    resonantCantorSet_subset_Ioo hR hκ₀ hκ,
    not_countable_resonantCantorSet hR hκ₀,
    fun _ hθ ↦ irrational_of_mem_resonantCantorSet hθ,
    fun _ hθ ↦ infinite_mem_resonantInterval_of_mem_resonantCantorSet hR hκ₀ hθ⟩

/-! ### Hausdorff dimension zero -/

private noncomputable def levelPrefixInterval (R : ℕ) (κ : ℝ) (K : ℕ) (p : Fin K → Bool) :
    Set ℝ :=
  resonantInterval R κ
    (resonantBranchNode (fun k ↦ if hk : k < K then p ⟨k, hk⟩ else false) K)

private lemma ediam_levelPrefixInterval_le {R : ℕ} (hR : 3 ≤ R) {κ : ℝ} (hκ₀ : 0 < κ)
    (K : ℕ) (p : Fin K → Bool) :
    ediam (levelPrefixInterval R κ K p) ≤
      ENNReal.ofReal (2 * κ / (R : ℝ) ^ (2 ^ K)) := by
  let ω' : ℕ → Bool := fun k ↦ if hk : k < K then p ⟨k, hk⟩ else false
  let j := resonantBranchNode ω' K
  have hj : 2 ^ K ≤ j := two_pow_le_resonantBranchNode ω' K
  have hR_real : (3 : ℝ) ≤ R := by exact_mod_cast hR
  change ediam (resonantInterval R κ j) ≤ ENNReal.ofReal (2 * κ / (R : ℝ) ^ (2 ^ K))
  rw [resonantInterval_def, Real.ediam_Icc]
  have hsub :
      resonantCenter R κ j + resonantRadius R κ j -
          (resonantCenter R κ j - resonantRadius R κ j) =
        2 * κ / (R : ℝ) ^ j := by
    rw [resonantRadius_def]
    ring
  rw [hsub]
  refine ENNReal.ofReal_le_ofReal ?_
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos (by linarith) (2 ^ K))
    (pow_le_pow_right₀ (by linarith) hj)

/-- For $R \ge 3$ and $\kappa > 0$, the range of the branch frequency map $\theta$ has Hausdorff
dimension zero. -/
theorem dimH_range_resonantBranchFreq_eq_zero {R : ℕ} (hR : 3 ≤ R) {κ : ℝ} (hκ₀ : 0 < κ) :
    dimH (Set.range (resonantBranchFreq R κ)) = 0 := by
  rw [← nonpos_iff_eq_zero]
  refine dimH_le fun d hd_top ↦ ?_
  by_cases hd0 : d = 0
  · simp [hd0]
  exfalso
  have hd_pos : (0 : ℝ) < d := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hd0)
  have hR_real : (3 : ℝ) ≤ R := by exact_mod_cast hR
  let r : ℕ → ℝ≥0∞ := fun K ↦ ENNReal.ofReal (2 * κ / (R : ℝ) ^ (2 ^ K))
  have h2pow : Tendsto (fun K : ℕ ↦ 2 ^ K) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt _root_.one_lt_two
  have hr : Tendsto r atTop (𝓝 0) := by
    have hpow0 : Tendsto (fun K : ℕ ↦ ((R : ℝ)⁻¹) ^ (2 ^ K)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by linarith))
        (inv_lt_one_of_one_lt₀ (by linarith))).comp h2pow
    have hreal : Tendsto (fun K : ℕ ↦ 2 * κ * ((R : ℝ)⁻¹) ^ (2 ^ K)) atTop (𝓝 0) := by
      rw [← mul_zero (2 * κ)]
      exact hpow0.const_mul (2 * κ)
    have hreal' : Tendsto (fun K : ℕ ↦ 2 * κ / (R : ℝ) ^ (2 ^ K)) atTop (𝓝 0) := by
      refine hreal.congr fun K ↦ ?_
      rw [inv_pow, div_eq_mul_inv]
    change Tendsto (fun K ↦ ENNReal.ofReal (2 * κ / (R : ℝ) ^ (2 ^ K))) atTop (𝓝 0)
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hreal'
  have ht : ∀ᶠ K in atTop, ∀ p : Fin K → Bool, ediam (levelPrefixInterval R κ K p) ≤ r K :=
    Eventually.of_forall (ediam_levelPrefixInterval_le hR hκ₀)
  have hst : ∀ᶠ K in atTop,
      Set.range (resonantBranchFreq R κ) ⊆ ⋃ p : Fin K → Bool, levelPrefixInterval R κ K p := by
    refine Eventually.of_forall fun K x hx ↦ ?_
    rcases hx with ⟨ω, rfl⟩
    let p : Fin K → Bool := fun i ↦ ω i
    refine Set.mem_iUnion.mpr ⟨p, ?_⟩
    have hcongr :
        resonantBranchNode (fun k ↦ if hk : k < K then p ⟨k, hk⟩ else false) K =
          resonantBranchNode ω K :=
      resonantBranchNode_congr fun k hk ↦ by simp only [hk, ↓reduceDIte, p]
    change resonantBranchFreq R κ ω ∈
      resonantInterval R κ
        (resonantBranchNode (fun k ↦ if hk : k < K then p ⟨k, hk⟩ else false) K)
    rw [hcongr]
    exact resonantBranchFreq_mem_resonantInterval hR hκ₀ ω K
  let q : ℝ := (R : ℝ) ^ (d : ℝ)
  have hq : 1 < q := Real.one_lt_rpow (by linarith) hd_pos
  let u : ℕ → ℝ := fun K ↦ (2 * κ) ^ (d : ℝ) * ((2 ^ K : ℕ) / q ^ (2 ^ K))
  have hu_tendsto : Tendsto (fun K ↦ ENNReal.ofReal (u K)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun N : ℕ ↦ (N : ℝ) / q ^ N) atTop (𝓝 0) := by
      simpa only [pow_one] using tendsto_pow_const_div_const_pow_of_one_lt 1 hq
    have hdiv2 : Tendsto (fun K : ℕ ↦ ((2 ^ K : ℕ) : ℝ) / q ^ (2 ^ K)) atTop (𝓝 0) :=
      hdiv.comp h2pow
    have hu_real : Tendsto u atTop (𝓝 0) := by
      change Tendsto (fun K ↦ (2 * κ) ^ (d : ℝ) * (((2 ^ K : ℕ) : ℝ) / q ^ (2 ^ K))) atTop (𝓝 0)
      rw [← mul_zero ((2 * κ) ^ (d : ℝ))]
      exact hdiv2.const_mul ((2 * κ) ^ (d : ℝ))
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hu_real
  have hsum_le : ∀ K : ℕ,
      (∑ p : Fin K → Bool, ediam (levelPrefixInterval R κ K p) ^ (d : ℝ)) ≤
        ENNReal.ofReal (u K) := by
    intro K
    calc
      (∑ p : Fin K → Bool, ediam (levelPrefixInterval R κ K p) ^ (d : ℝ))
          ≤ ∑ _p : Fin K → Bool, (r K) ^ (d : ℝ) :=
        Finset.sum_le_sum fun p _ ↦
          ENNReal.rpow_le_rpow (ediam_levelPrefixInterval_le hR hκ₀ K p) d.coe_nonneg
      _ = ((2 ^ K : ℕ) : ℝ≥0∞) * (r K) ^ (d : ℝ) := by
        simp [Fintype.card_bool]
      _ = ENNReal.ofReal (u K) := by
        have hbase_nonneg : 0 ≤ 2 * κ / (R : ℝ) ^ (2 ^ K) :=
          div_nonneg (by positivity) (pow_nonneg (by linarith) _)
        dsimp only [r]
        rw [← ENNReal.ofReal_natCast (2 ^ K),
          ENNReal.ofReal_rpow_of_nonneg hbase_nonneg d.coe_nonneg,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        have hpow_eq : ((R : ℝ) ^ (2 ^ K)) ^ (d : ℝ) = q ^ (2 ^ K) := by
          rw [← Real.rpow_natCast (R : ℝ) (2 ^ K),
            ← Real.rpow_mul (by linarith), mul_comm,
            Real.rpow_mul (by linarith), Real.rpow_natCast]
        rw [Real.div_rpow (by positivity) (pow_nonneg (by linarith) _), hpow_eq]
        ring
  have hmeas_le : μH[(d : ℝ)] (Set.range (resonantBranchFreq R κ)) ≤ 0 := by
    calc
      μH[(d : ℝ)] (Set.range (resonantBranchFreq R κ))
          ≤ liminf (fun K ↦
              ∑ p : Fin K → Bool, ediam (levelPrefixInterval R κ K p) ^ (d : ℝ)) atTop :=
        MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum (d : ℝ) _ r hr _ ht hst
      _ ≤ liminf (fun K ↦ ENNReal.ofReal (u K)) atTop := by
        refine liminf_le_liminf (Eventually.of_forall hsum_le) ?_
        isBoundedDefault
      _ = 0 := hu_tendsto.liminf_eq
  have hmeas_zero : μH[(d : ℝ)] (Set.range (resonantBranchFreq R κ)) = 0 :=
    nonpos_iff_eq_zero.mp hmeas_le
  exact ENNReal.zero_ne_top (hmeas_zero.symm.trans hd_top)

/-- For $R \ge 3$ and $\kappa > 0$, the resonant Cantor-type set $C$ has Hausdorff dimension
zero. -/
theorem dimH_resonantCantorSet_eq_zero {R : ℕ} (hR : 3 ≤ R) {κ : ℝ} (hκ₀ : 0 < κ) :
    dimH (resonantCantorSet R κ) = 0 := by
  rw [← nonpos_iff_eq_zero, ← dimH_range_resonantBranchFreq_eq_zero hR hκ₀]
  exact dimH_mono sdiff_subset

/-- For $R \ge 3$, $\kappa > 0$, and any $q \in \mathbb{N}$, the rescaled Cantor-type set
$C / q = \{\theta / q : \theta \in C\}$ has Hausdorff dimension zero. -/
theorem dimH_image_div_resonantCantorSet_eq_zero {R : ℕ} (hR : 3 ≤ R) {κ : ℝ} (hκ₀ : 0 < κ)
    (q : ℕ) :
    dimH ((fun θ : ℝ ↦ θ / (q : ℝ)) '' resonantCantorSet R κ) = 0 := by
  rw [← nonpos_iff_eq_zero, ← dimH_resonantCantorSet_eq_zero hR hκ₀]
  exact (differentiable_id.div_const (q : ℝ)).differentiableOn.dimH_image_le

end Real
