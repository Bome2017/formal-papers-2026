module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuanzhou Chen, Ashwin Pananjady, "Signal
   recovery in the polychromatic computed tomography model: Injectivity and complexity",
   arXiv:2609.23040 (v1), https://arxiv.org/abs/2609.23040. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.CookLevin.Reduction
public import PaperLib.Computability.Complexity.Partition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2609_23040.Model

/-!
# Computational Complexity of Polychromatic and Multimaterial CT Signal Recovery

This module formalizes Section 2.2 (Theorem 2 `\label{thm:NP-hard}`, Multimaterial CT
`\label{eq:model-MM}`, and Remark 1 `\label{rmk:search}`) and Section 3.2 (Proposition 1
`\label{prop:partition}` and the Partition reduction proof of Theorem 2) of Xuanzhou Chen and
Ashwin Pananjady, *"Signal recovery in the polychromatic computed tomography model: Injectivity
and complexity"* (`arXiv:2609.23040v1`):

1. **Two-wavelength balanced polychromatic CT model (`W = 2`, $s_1 = s_2 = 1/2$)**:
   $$y_i = \frac{1}{2} \exp(-\langle a_i, x_1^* \rangle)
         + \frac{1}{2} \exp(-\langle a_i, x_2^* \rangle).$$
2. **Proposition 1**:
   Deciding whether a collection of nonzero numbers $(b_1, \dots, b_d)$ admits a subset
   $S \subseteq [d]$ with $\sum_{k \in S} b_k = \sum_{k \in S^c} b_k$ (`HasBalancedPartition`) is
   $\mathsf{NP}$-hard (`proposition_1_posPartition_isNPHard`,
   `proposition_1_partition_isNPHard`).
3. **Reduction from Partition to Polychromatic CT**:
   Given $b = (b_1, \dots, b_d) \in \mathbb{R}^d$, let $n = 2d + 1$, construct the
   $(2d + 1) \times d$ measurement ensemble $A = [I_d;\, -I_d;\, \mathbf{1}^\top]$
   (`partitionReductionVec`) and observations $y \in \mathbb{R}^{2d+1}$
   (`partitionReductionObs`):
   - $y_i = \exp(-b_i / 2) \cosh(b_i / 2)$ for $i = 1, \dots, d$;
   - $y_{d+i} = \exp(b_i / 2) \cosh(b_i / 2)$ for $i = 1, \dots, d$;
   - $y_{2d+1} = \exp(-(\sum_{i=1}^d b_i) / 2)$.
4. **Theorem 2 (`\label{thm:NP-hard}`, Exact Reduction Equivalence)**:
   - `theorem_2_consistent_iff_hasBalancedPartition`:
     There exist $x_1^*, x_2^* \in \mathbb{R}^d$ satisfying `\eqref{eq:model-simple}` for
     $(A(b), y(b))$ if and only if $b$ admits a balanced partition $S \subseteq [d]$ with
     $\sum_{i \in S} b_i = \sum_{i \in S^c} b_i$.
   - The general finite-input CT instance carrier, canonical binary encoding, and polynomial-time
     Karp reduction proving unconditional $\mathsf{NP}$-hardness are formalized in
     `Papers.arxiv_2609_23040.ComplexityEncoding` and
     `Papers.arxiv_2609_23040.ComplexityPolyTime`.
5. **Multimaterial CT equivalence and Remark 1**:
   - In the 2-wavelength, 2-material model with nonzero diagonal absorption coefficients
     $\mu_{1,1}, \mu_{2,2} \neq 0$, feasibility of $(\bar{x}_1, \bar{x}_2)$ is equivalent to
     feasibility of $(x_1^*, x_2^*) = (\mu_{1,1}\bar{x}_1, \mu_{2,2}\bar{x}_2)$ in
     `\eqref{eq:model-simple}`.
   - Under the promise that a consistent pair $(x_1^*, x_2^*)$ exists for $(A(b), y(b))$ with
     $b_i \neq 0$, the support $S = \mathrm{supp}(x_1^*) = \{i \in [d] : (x_1^*)_i \neq 0\}$
     has complement $S^c = \mathrm{supp}(x_2^*)$ and directly certifies
     $\sum_{i \in S} b_i = \sum_{i \in S^c} b_i$ (`remark_1_promise_search_certificate`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_23040

open scoped RealInnerProductSpace BigOperators Matrix

/-! ### Section 4.1: Two-Wavelength Polychromatic CT Model -/

/-- Single-measurement noiseless observation in the two-wavelength balanced polychromatic CT model
($W = 2$, $s_1 = s_2 = 1/2$, Equation `\eqref{eq:model-simple}`):
$$y = \frac{1}{2} \exp(-\langle a, x_1 \rangle) + \frac{1}{2} \exp(-\langle a, x_2 \rangle).$$ -/
def twoWavelengthObs {d : ℕ} (x₁ x₂ a : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (- ⟪a, x₁⟫) + (1 / 2 : ℝ) * Real.exp (- ⟪a, x₂⟫)

/-- Forward operator for the two-wavelength balanced polychromatic CT model
`\eqref{eq:model-simple}` across $n$ measurements $(a_i)_{i=1}^n$. -/
def twoWavelengthForward {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) (i : Fin n) : ℝ :=
  twoWavelengthObs x₁ x₂ (a i)

/-- Consistency of a pair of signals $(x_1, x_2)$ with data $(a_i, y_i)_{i=1}^n$ in the
two-wavelength model `\eqref{eq:model-simple}`. -/
def IsConsistentTwoWavelength {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin d)) : Prop :=
  twoWavelengthForward a x₁ x₂ = y

/-- Existence of signals $x_1^*, x_2^* \in \mathbb{R}^d$ satisfying the two-wavelength
polychromatic CT system `\eqref{eq:model-simple}` for data $(a_i, y_i)_{i=1}^n$. -/
def HasConsistentTwoWavelengthSolution {d n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) : Prop :=
  ∃ x₁ x₂ : EuclideanSpace ℝ (Fin d), IsConsistentTwoWavelength a y x₁ x₂

/-- The general polychromatic forward operator `polychromaticForward` specialized to $W = 2$ and
$s = (1/2, 1/2)$ coincides with `twoWavelengthForward`. -/
theorem polychromaticForward_two_eq_twoWavelengthForward {d n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    polychromaticForward ![1 / 2, 1 / 2] a ![x₁, x₂] = twoWavelengthForward a x₁ x₂ := by
  ext i
  simp [polychromaticForward_apply, twoWavelengthForward, twoWavelengthObs,
    Fin.sum_univ_two]

/-! ### Section 4.2: Proposition 1 — The Partition Problem -/

/-- Balanced subset-sum partition predicate for a tuple $b : \mathrm{Fin}\, d \to R$:
there exists a subset $S \subseteq [d]$ such that $\sum_{k \in S} b_k = \sum_{k \in S^c} b_k$
(Proposition 1, Section 3.2, p. 5). -/
def HasBalancedPartition {d : ℕ} {R : Type*} [AddCommMonoid R] (b : Fin d → R) : Prop :=
  ∃ S : Finset (Fin d), (∑ k ∈ S, b k) = ∑ k ∈ Sᶜ, b k

/-- Equivalence characterization of `HasBalancedPartition`. -/
@[simp]
lemma hasBalancedPartition_iff {d : ℕ} {R : Type*} [AddCommMonoid R] {b : Fin d → R} :
    HasBalancedPartition b ↔ ∃ S : Finset (Fin d), (∑ k ∈ S, b k) = ∑ k ∈ Sᶜ, b k := Iff.rfl

/-- For real weights $b : \mathrm{Fin}\, d \to \mathbb{R}$, `HasBalancedPartition b` holds if and
only if the minimum two-way partition imbalance `Finset.twoWayPartitionImb b` vanishes. -/
theorem hasBalancedPartition_real_iff_twoWayPartitionImb_eq_zero {d : ℕ} (b : Fin d → ℝ) :
    HasBalancedPartition b ↔ Finset.twoWayPartitionImb b = 0 := by
  rw [Finset.twoWayPartitionImb_eq_zero_iff, hasBalancedPartition_iff]

/-- A list of natural numbers `ds : List ℕ` belongs to `Computability.partitionLanguage` if and
only if its real-cast tuple `fun i : Fin ds.length ↦ (ds[i] : ℝ)` satisfies
`HasBalancedPartition`. -/
theorem mem_partitionLanguage_iff_hasBalancedPartition (ds : List ℕ) :
    ds ∈ Computability.partitionLanguage ↔
      HasBalancedPartition (fun i : Fin ds.length ↦ (ds[i] : ℝ)) := by
  rw [Computability.mem_partitionLanguage_iff_twoWayPartitionImb_eq_zero,
    hasBalancedPartition_real_iff_twoWayPartitionImb_eq_zero]

/-- **Proposition 1 (`\label{prop:partition}`, General Binary Partition Form)**:
Deciding whether a collection of numbers admits a balanced partition $S \subseteq [d]$ with
$\sum_{k \in S} b_k = \sum_{k \in S^c} b_k$ is unconditionally $\mathsf{NP}$-hard. -/
theorem proposition_1_partition_isNPHard :
    Computability.IsNPHard Computability.encodeBinaryNatList Computability.partitionLanguage :=
  Computability.partitionLanguage_isNPHard

/-- **Proposition 1 (`\label{prop:partition}`, Strictly Positive / Nonzero Entries Form)**:
Deciding whether a collection of $d \ge 2$ strictly positive (hence nonzero) numbers admits a
balanced partition $S \subseteq [d]$ with $\sum_{k \in S} b_k = \sum_{k \in S^c} b_k$ is
unconditionally $\mathsf{NP}$-hard. -/
theorem proposition_1_posPartition_isNPHard :
    Computability.IsNPHard Computability.encodeBinaryNatList Computability.posPartitionLanguage :=
  Computability.posPartitionLanguage_isNPHard

/-! ### Section 4.3: Reduction Construction $(A(b), y(b))$ -/

/-- The all-ones vector $\mathbf{1} = (1, \dots, 1)^\top \in \mathbb{R}^d$ forming the
$(2d + 1)$-th row of the reduction matrix $A$. -/
def allOnesVec (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))

/-- Coordinate evaluation of `allOnesVec d`. -/
@[simp]
lemma allOnesVec_apply (d : ℕ) (k : Fin d) : allOnesVec d k = 1 := rfl

/-- Inner product with `allOnesVec d` sums the coordinates:
$\langle \mathbf{1}, x \rangle = \sum_{k=1}^d x_k$. -/
@[simp]
theorem inner_allOnesVec_left {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ⟪allOnesVec d, x⟫ = ∑ k : Fin d, x k := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, allOnesVec]

/-- Inner product with the standard basis vector `EuclideanSpace.single k 1` extracts the $k$-th
coordinate: $\langle e_k, x \rangle = x_k$. -/
@[local simp]
theorem inner_single_one_left {d : ℕ} (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪(EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin d)), x⟫ = x k := by
  simp [EuclideanSpace.inner_single_left]

/-- The $n = 2d + 1$ measurement vectors $a_1, \dots, a_{2d+1} \in \mathbb{R}^d$ forming the rows
of the $(2d + 1) \times d$ matrix
$$A = \begin{bmatrix} I_d \\ -I_d \\ \mathbf{1}^\top \end{bmatrix}$$
in the proof of Theorem 2 (Section 3.2, p. 5, lines 259–263). -/
def partitionReductionVec {d : ℕ} (i : Fin (2 * d + 1)) : EuclideanSpace ℝ (Fin d) :=
  if h₁ : i.1 < d then
    EuclideanSpace.single ⟨i.1, h₁⟩ 1
  else if h₂ : i.1 < 2 * d then
    - EuclideanSpace.single ⟨i.1 - d, by omega⟩ 1
  else
    allOnesVec d

/-- The target observation vector $y \in \mathbb{R}^{2d+1}$ constructed from a Partition instance
$b = (b_1, \dots, b_d) \in \mathbb{R}^d$ in Equation `\eqref{eq:eq:y-LHS}`:
$$y_i = \begin{cases}
  \exp(-b_i / 2) \cosh(b_i / 2) & \text{if } i = 1, \dots, d, \\
  \exp(b_{i-d} / 2) \cosh(b_{i-d} / 2) & \text{if } i = d + 1, \dots, 2d, \\
  \exp(-(\sum_{k=1}^d b_k) / 2) & \text{if } i = 2d + 1.
\end{cases}$$ -/
def partitionReductionObs {d : ℕ} (b : Fin d → ℝ) (i : Fin (2 * d + 1)) : ℝ :=
  if h₁ : i.1 < d then
    Real.exp (- b ⟨i.1, h₁⟩ / 2) * Real.cosh (b ⟨i.1, h₁⟩ / 2)
  else if h₂ : i.1 < 2 * d then
    Real.exp (b ⟨i.1 - d, by omega⟩ / 2) * Real.cosh (b ⟨i.1 - d, by omega⟩ / 2)
  else
    Real.exp (- (∑ k : Fin d, b k) / 2)

/-- Index of the $k$-th positive identity row ($i \in \{1, \dots, d\}$) in `Fin (2 * d + 1)`. -/
def posRowIndex {d : ℕ} (k : Fin d) : Fin (2 * d + 1) :=
  ⟨k.1, by omega⟩

/-- Index of the $k$-th negative identity row ($i \in \{d + 1, \dots, 2d\}$) in
`Fin (2 * d + 1)`. -/
def negRowIndex {d : ℕ} (k : Fin d) : Fin (2 * d + 1) :=
  ⟨d + k.1, by omega⟩

/-- Index of the $(2d + 1)$-th all-ones row in `Fin (2 * d + 1)`. -/
def sumRowIndex (d : ℕ) : Fin (2 * d + 1) :=
  ⟨2 * d, by omega⟩

/-- `partitionReductionVec` at `posRowIndex k` is $+e_k$. -/
@[simp]
theorem partitionReductionVec_posRowIndex {d : ℕ} (k : Fin d) :
    partitionReductionVec (posRowIndex k) = EuclideanSpace.single k 1 := by
  dsimp only [partitionReductionVec, posRowIndex]
  rw [dite_eq_left k.2]

/-- `partitionReductionVec` at `negRowIndex k` is $-e_k$. -/
@[simp]
theorem partitionReductionVec_negRowIndex {d : ℕ} (k : Fin d) :
    partitionReductionVec (negRowIndex k) = - EuclideanSpace.single k 1 := by
  have h1 : ¬ ((negRowIndex k).1 < d) := by simp [negRowIndex]
  have h2 : (negRowIndex k).1 < 2 * d := by simp [negRowIndex]; omega
  dsimp only [partitionReductionVec]
  rw [dite_eq_right h1, dite_eq_left h2]
  congr 1
  ext
  simp [negRowIndex]

/-- `partitionReductionVec` at `sumRowIndex d` is the all-ones vector $\mathbf{1}$. -/
@[simp]
theorem partitionReductionVec_sumRowIndex (d : ℕ) :
    partitionReductionVec (sumRowIndex d) = allOnesVec d := by
  have h1 : ¬ ((sumRowIndex d).1 < d) := by simp [sumRowIndex]; omega
  have h2 : ¬ ((sumRowIndex d).1 < 2 * d) := by simp [sumRowIndex]
  dsimp only [partitionReductionVec]
  rw [dite_eq_right h1, dite_eq_right h2]

/-- `partitionReductionObs b` at `posRowIndex k` is $\exp(-b_k / 2) \cosh(b_k / 2)$. -/
@[simp]
theorem partitionReductionObs_posRowIndex {d : ℕ} (b : Fin d → ℝ) (k : Fin d) :
    partitionReductionObs b (posRowIndex k) =
      Real.exp (- b k / 2) * Real.cosh (b k / 2) := by
  dsimp only [partitionReductionObs, posRowIndex]
  rw [dite_eq_left k.2]

/-- `partitionReductionObs b` at `negRowIndex k` is $\exp(b_k / 2) \cosh(b_k / 2)$. -/
@[simp]
theorem partitionReductionObs_negRowIndex {d : ℕ} (b : Fin d → ℝ) (k : Fin d) :
    partitionReductionObs b (negRowIndex k) =
      Real.exp (b k / 2) * Real.cosh (b k / 2) := by
  have h1 : ¬ ((negRowIndex k).1 < d) := by simp [negRowIndex]
  have h2 : (negRowIndex k).1 < 2 * d := by simp [negRowIndex]; omega
  dsimp only [partitionReductionObs]
  rw [dite_eq_right h1, dite_eq_left h2]
  have hidx : (⟨(negRowIndex k).1 - d, by omega⟩ : Fin d) = k := by
    ext; simp [negRowIndex]
  rw [hidx]

/-- `partitionReductionObs b` at `sumRowIndex d` is $\exp(-(\sum_{k=1}^d b_k) / 2)$. -/
@[simp]
theorem partitionReductionObs_sumRowIndex {d : ℕ} (b : Fin d → ℝ) :
    partitionReductionObs b (sumRowIndex d) = Real.exp (- (∑ k : Fin d, b k) / 2) := by
  have h1 : ¬ ((sumRowIndex d).1 < d) := by simp [sumRowIndex]; omega
  have h2 : ¬ ((sumRowIndex d).1 < 2 * d) := by simp [sumRowIndex]
  dsimp only [partitionReductionObs]
  rw [dite_eq_right h1, dite_eq_right h2]

/-! ### Section 4.4: Exponential-Hyperbolic-Cosine Factorization and Simultaneous Pair Equations -/

/-- Scalar exponential-$\cosh$ factorization:
$$\frac{1}{2} \exp(-u) + \frac{1}{2} \exp(-v)
  = \exp(-(u + v) / 2) \cdot \cosh((u - v) / 2).$$ -/
theorem half_exp_neg_add_half_exp_neg_eq_exp_mul_cosh (u v : ℝ) :
    (1 / 2 : ℝ) * Real.exp (- u) + (1 / 2 : ℝ) * Real.exp (- v) =
      Real.exp (- (u + v) / 2) * Real.cosh ((u - v) / 2) := by
  rw [Real.cosh_eq]
  have h1 : - (u + v) / 2 + (u - v) / 2 = - v := by ring
  have h2 : - (u + v) / 2 + (- ((u - v) / 2)) = - u := by ring
  calc (1 / 2 : ℝ) * Real.exp (- u) + (1 / 2 : ℝ) * Real.exp (- v)
      = (Real.exp (- v) + Real.exp (- u)) / 2 := by ring
    _ = (Real.exp (- (u + v) / 2 + (u - v) / 2) +
          Real.exp (- (u + v) / 2 + (- ((u - v) / 2)))) / 2 := by rw [h1, h2]
    _ = (Real.exp (- (u + v) / 2) * Real.exp ((u - v) / 2) +
          Real.exp (- (u + v) / 2) * Real.exp (- ((u - v) / 2))) / 2 := by
          rw [Real.exp_add, Real.exp_add]
    _ = Real.exp (- (u + v) / 2) *
          ((Real.exp ((u - v) / 2) + Real.exp (- ((u - v) / 2))) / 2) := by ring

/-- **Exponential-$\cosh$ Factorization of the Two-Wavelength Model (Section 3.2, p. 6, lines
273–276)**:
$$R_i = \exp(-\langle a_i, x_1^* + x_2^* \rangle / 2)
      \cdot \cosh(\langle a_i, x_1^* - x_2^* \rangle / 2).$$ -/
theorem twoWavelengthObs_eq_exp_mul_cosh {d : ℕ} (x₁ x₂ a : EuclideanSpace ℝ (Fin d)) :
    twoWavelengthObs x₁ x₂ a =
      Real.exp (- ⟪a, x₁ + x₂⟫ / 2) * Real.cosh (⟪a, x₁ - x₂⟫ / 2) := by
  unfold twoWavelengthObs
  rw [half_exp_neg_add_half_exp_neg_eq_exp_mul_cosh, inner_add_right, inner_sub_right]

/-- Evaluation of `twoWavelengthForward partitionReductionVec x₁ x₂` on the first $d$ rows
(`\label{eq:RHS}`, top case, $i = 1, \dots, d$). -/
theorem twoWavelengthForward_posRowIndex {d : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    twoWavelengthForward partitionReductionVec x₁ x₂ (posRowIndex k) =
      Real.exp (- (x₁ k + x₂ k) / 2) * Real.cosh ((x₁ k - x₂ k) / 2) := by
  simp [twoWavelengthForward, twoWavelengthObs_eq_exp_mul_cosh]

/-- Evaluation of `twoWavelengthForward partitionReductionVec x₁ x₂` on rows $d + 1, \dots, 2d$
(`\label{eq:RHS}`, bottom case, $i = d + 1, \dots, 2d$). -/
theorem twoWavelengthForward_negRowIndex {d : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    twoWavelengthForward partitionReductionVec x₁ x₂ (negRowIndex k) =
      Real.exp ((x₁ k + x₂ k) / 2) * Real.cosh ((x₁ k - x₂ k) / 2) := by
  simp only [twoWavelengthForward, partitionReductionVec_negRowIndex,
    twoWavelengthObs_eq_exp_mul_cosh, inner_neg_left, inner_single_one_left,
    PiLp.add_apply, PiLp.sub_apply, neg_neg]
  rw [show (- (x₁ k - x₂ k)) / 2 = - ((x₁ k - x₂ k) / 2) by ring, Real.cosh_neg]

/-- Evaluation of `twoWavelengthForward partitionReductionVec x₁ x₂` on the $(2d + 1)$-th row
(Section 3.2, p. 6, lines 303–304). -/
theorem twoWavelengthForward_sumRowIndex {d : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    twoWavelengthForward partitionReductionVec x₁ x₂ (sumRowIndex d) =
      Real.exp (- (∑ k : Fin d, (x₁ k + x₂ k)) / 2) *
        Real.cosh ((∑ k : Fin d, (x₁ k - x₂ k)) / 2) := by
  simp [twoWavelengthForward, twoWavelengthObs_eq_exp_mul_cosh]

/-- Exact algebraic factorization of $\cosh w - \cosh z$:
$$2 \exp(w + z) (\cosh w - \cosh z) = (\exp w - \exp z)(\exp(w + z) - 1).$$ -/
theorem two_mul_exp_mul_cosh_sub_cosh (w z : ℝ) :
    2 * Real.exp (w + z) * (Real.cosh w - Real.cosh z) =
      (Real.exp w - Real.exp z) * (Real.exp (w + z) - 1) := by
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_add, Real.exp_neg, Real.exp_neg]
  have hw : Real.exp w * (Real.exp w)⁻¹ = 1 := mul_inv_cancel₀ (Real.exp_ne_zero w)
  have hz : Real.exp z * (Real.exp z)⁻¹ = 1 := mul_inv_cancel₀ (Real.exp_ne_zero z)
  calc 2 * (Real.exp w * Real.exp z) *
        ((Real.exp w + (Real.exp w)⁻¹) / 2 - (Real.exp z + (Real.exp z)⁻¹) / 2)
      = Real.exp z * (Real.exp w * Real.exp w + Real.exp w * (Real.exp w)⁻¹) -
        Real.exp w * (Real.exp z * Real.exp z + Real.exp z * (Real.exp z)⁻¹) := by ring
    _ = Real.exp z * (Real.exp w * Real.exp w + 1) -
        Real.exp w * (Real.exp z * Real.exp z + 1) := by rw [hw, hz]
    _ = (Real.exp w - Real.exp z) * (Real.exp w * Real.exp z - 1) := by ring

/-- Equality of hyperbolic cosines: $\cosh w = \cosh z \iff w = z \vee w = -z$. -/
theorem cosh_eq_cosh_iff (w z : ℝ) :
    Real.cosh w = Real.cosh z ↔ w = z ∨ w = - z := by
  constructor
  · intro h
    have hfac := two_mul_exp_mul_cosh_sub_cosh w z
    rw [h, sub_self, mul_zero] at hfac
    rcases mul_eq_zero.mp hfac.symm with h1 | h2
    · left
      exact Real.exp_injective (sub_eq_zero.mp h1)
    · right
      have h0 : Real.exp (w + z) = Real.exp 0 := by
        rw [Real.exp_zero]
        exact sub_eq_zero.mp h2
      have hwz := Real.exp_injective h0
      linarith
  · rintro (rfl | rfl)
    · rfl
    · exact Real.cosh_neg z

/-- Hyperbolic cosine equals 1 if and only if its argument is 0:
$\cosh z = 1 \iff z = 0$ (Section 3.2, p. 6, lines 308–313). -/
@[local simp]
theorem cosh_eq_one_iff (z : ℝ) : Real.cosh z = 1 ↔ z = 0 := by
  rw [← Real.cosh_zero, cosh_eq_cosh_iff, neg_zero, or_self]

/-- **Simultaneous Pair Equations Lemma (Section 3.2, p. 6, lines 286–300)**:
For any $u, v, b \in \mathbb{R}$, the pair of simultaneous equations
$$\begin{cases}
  e^{-(u + v)/2} \cosh((u - v)/2) = e^{-b/2} \cosh(b/2), \\
  e^{(u + v)/2} \cosh((u - v)/2) = e^{b/2} \cosh(b/2)
\end{cases}$$
holds if and only if $(u = b \wedge v = 0) \vee (u = 0 \wedge v = b)$. -/
theorem simultaneous_pair_equations_iff (u v b : ℝ) :
    (Real.exp (- (u + v) / 2) * Real.cosh ((u - v) / 2) =
        Real.exp (- b / 2) * Real.cosh (b / 2) ∧
      Real.exp ((u + v) / 2) * Real.cosh ((u - v) / 2) =
        Real.exp (b / 2) * Real.cosh (b / 2)) ↔
    ((u = b ∧ v = 0) ∨ (u = 0 ∧ v = b)) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hc_pos : Real.cosh ((u - v) / 2) ≠ 0 := (Real.cosh_pos _).ne'
    have hcb_pos : Real.cosh (b / 2) ≠ 0 := (Real.cosh_pos _).ne'
    -- Cross-multiplying the two simultaneous equations cancels the nonzero cosh factors:
    have hcross :
        (Real.exp ((u + v) / 2) * Real.cosh ((u - v) / 2)) *
          (Real.exp (- b / 2) * Real.cosh (b / 2)) =
        (Real.exp (b / 2) * Real.cosh (b / 2)) *
          (Real.exp (- (u + v) / 2) * Real.cosh ((u - v) / 2)) := by
      rw [h1, h2]
    have hexp_eq :
        Real.exp ((u + v) / 2) * Real.exp (- b / 2) =
          Real.exp (b / 2) * Real.exp (- (u + v) / 2) := by
      apply mul_right_cancel₀ (mul_ne_zero hc_pos hcb_pos)
      calc Real.exp ((u + v) / 2) * Real.exp (- b / 2) *
              (Real.cosh ((u - v) / 2) * Real.cosh (b / 2))
          = (Real.exp ((u + v) / 2) * Real.cosh ((u - v) / 2)) *
              (Real.exp (- b / 2) * Real.cosh (b / 2)) := by ring
        _ = (Real.exp (b / 2) * Real.cosh (b / 2)) *
              (Real.exp (- (u + v) / 2) * Real.cosh ((u - v) / 2)) := hcross
        _ = Real.exp (b / 2) * Real.exp (- (u + v) / 2) *
              (Real.cosh ((u - v) / 2) * Real.cosh (b / 2)) := by ring
    rw [← Real.exp_add, ← Real.exp_add] at hexp_eq
    have hsum_eq : u + v = b := by
      have hinj := Real.exp_injective hexp_eq
      linarith
    -- Backsubstitute `u + v = b` into the first equation to obtain `cosh((u - v)/2) = cosh(b/2)`:
    rw [hsum_eq] at h1
    have hcosh_eq : Real.cosh ((u - v) / 2) = Real.cosh (b / 2) :=
      mul_left_cancel₀ (Real.exp_ne_zero (- b / 2)) h1
    rcases (cosh_eq_cosh_iff ((u - v) / 2) (b / 2)).mp hcosh_eq with hdiff | hdiff
    · left
      exact ⟨by linarith, by linarith⟩
    · right
      exact ⟨by linarith, by linarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp
    · simp [neg_div, Real.cosh_neg]

/-! ### Section 4.5: Theorem 2 — Hardness of Polychromatic CT -/

/-- Candidate left signal $x_1^*(S)$ associated to a subset $S \subseteq [d]$:
$(x_1^*)_k = b_k$ if $k \in S$ and $0$ otherwise. -/
def partitionSolutionLeft {d : ℕ} (b : Fin d → ℝ) (S : Finset (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun k : Fin d ↦ if k ∈ S then b k else 0)

/-- Candidate right signal $x_2^*(S)$ associated to a subset $S \subseteq [d]$:
$(x_2^*)_k = 0$ if $k \in S$ and $b_k$ otherwise. -/
def partitionSolutionRight {d : ℕ} (b : Fin d → ℝ) (S : Finset (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun k : Fin d ↦ if k ∈ S then 0 else b k)

/-- Coordinate evaluation of `partitionSolutionLeft`. -/
@[simp]
lemma partitionSolutionLeft_apply {d : ℕ} (b : Fin d → ℝ) (S : Finset (Fin d)) (k : Fin d) :
    partitionSolutionLeft b S k = if k ∈ S then b k else 0 := rfl

/-- Coordinate evaluation of `partitionSolutionRight`. -/
@[simp]
lemma partitionSolutionRight_apply {d : ℕ} (b : Fin d → ℝ) (S : Finset (Fin d)) (k : Fin d) :
    partitionSolutionRight b S k = if k ∈ S then 0 else b k := rfl

/-- Pointwise sum identity $(x_1^*(S) + x_2^*(S))_k = b_k$. -/
theorem partitionSolutionLeft_add_right_apply {d : ℕ} (b : Fin d → ℝ)
    (S : Finset (Fin d)) (k : Fin d) :
    partitionSolutionLeft b S k + partitionSolutionRight b S k = b k := by
  by_cases hk : k ∈ S <;> simp [hk]

/-- Sum of differences $\sum_{k=1}^d (x_1^*(S)_k - x_2^*(S)_k) = \sum_{k \in S} b_k -
\sum_{k \in S^c} b_k$. -/
theorem sum_partitionSolutionLeft_sub_right {d : ℕ} (b : Fin d → ℝ) (S : Finset (Fin d)) :
    (∑ k : Fin d, (partitionSolutionLeft b S k - partitionSolutionRight b S k)) =
      (∑ k ∈ S, b k) - (∑ k ∈ Sᶜ, b k) := by
  have hpoint : ∀ k : Fin d,
      partitionSolutionLeft b S k - partitionSolutionRight b S k =
        (if k ∈ S then b k else 0) - (if k ∈ Sᶜ then b k else 0) := by
    intro k
    by_cases hk : k ∈ S <;> simp [hk]
  simp_rw [hpoint, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter]

/-- Any subset $S \subseteq [d]$ satisfying $\sum_{k \in S} b_k = \sum_{k \in S^c} b_k$ produces a
consistent solution $(x_1^*(S), x_2^*(S))$ to the CT system $(A(b), y(b))$. -/
theorem isConsistentTwoWavelength_partitionSolution_of_sum_eq {d : ℕ} (b : Fin d → ℝ)
    {S : Finset (Fin d)} (hS : (∑ k ∈ S, b k) = ∑ k ∈ Sᶜ, b k) :
    IsConsistentTwoWavelength partitionReductionVec (partitionReductionObs b)
      (partitionSolutionLeft b S) (partitionSolutionRight b S) := by
  ext i
  by_cases h₁ : i.1 < d
  · let k : Fin d := ⟨i.1, h₁⟩
    have hi : i = posRowIndex k := rfl
    rw [hi, twoWavelengthForward_posRowIndex, partitionReductionObs_posRowIndex]
    by_cases hk : k ∈ S
    · simp [hk]
    · simp [hk, neg_div, Real.cosh_neg]
  · by_cases h₂ : i.1 < 2 * d
    · let k : Fin d := ⟨i.1 - d, by omega⟩
      have hi : i = negRowIndex k := by ext; simp [negRowIndex, k]; omega
      rw [hi, twoWavelengthForward_negRowIndex, partitionReductionObs_negRowIndex]
      by_cases hk : k ∈ S
      · simp [hk]
      · simp [hk, neg_div, Real.cosh_neg]
    · have hi : i = sumRowIndex d := by
        ext
        have := i.2
        simp [sumRowIndex]
        omega
      rw [hi, twoWavelengthForward_sumRowIndex, partitionReductionObs_sumRowIndex]
      simp only [partitionSolutionLeft_add_right_apply]
      rw [sum_partitionSolutionLeft_sub_right, hS, sub_self, zero_div, Real.cosh_zero, mul_one]

/-- Conversely, any consistent solution $(x_1^*, x_2^*)$ to the CT system $(A(b), y(b))$ satisfies
$((x_1^*)_k = b_k \wedge (x_2^*)_k = 0) \vee ((x_1^*)_k = 0 \wedge (x_2^*)_k = b_k)$ for every
$k \in [d]$, and the subset $S = \{k \in [d] : (x_1^*)_k = b_k\}$ satisfies
$\sum_{k \in S} b_k = \sum_{k \in S^c} b_k$, $x_1^* = x_1^*(S)$, and $x_2^* = x_2^*(S)$. -/
theorem partition_certificate_of_isConsistentTwoWavelength {d : ℕ} (b : Fin d → ℝ)
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)}
    (hcons : IsConsistentTwoWavelength partitionReductionVec (partitionReductionObs b) x₁ x₂) :
    let S : Finset (Fin d) := Finset.univ.filter (fun k : Fin d ↦ x₁ k = b k)
    (∀ k : Fin d, (x₁ k = b k ∧ x₂ k = 0) ∨ (x₁ k = 0 ∧ x₂ k = b k)) ∧
      x₁ = partitionSolutionLeft b S ∧
      x₂ = partitionSolutionRight b S ∧
      (∑ k ∈ S, b k) = ∑ k ∈ Sᶜ, b k := by
  intro S
  have hpair : ∀ k : Fin d, (x₁ k = b k ∧ x₂ k = 0) ∨ (x₁ k = 0 ∧ x₂ k = b k) := by
    intro k
    apply (simultaneous_pair_equations_iff (x₁ k) (x₂ k) (b k)).mp
    constructor
    · have hpos := congrFun hcons (posRowIndex k)
      rwa [twoWavelengthForward_posRowIndex, partitionReductionObs_posRowIndex] at hpos
    · have hneg := congrFun hcons (negRowIndex k)
      rwa [twoWavelengthForward_negRowIndex, partitionReductionObs_negRowIndex] at hneg
  have hx₁ : x₁ = partitionSolutionLeft b S := by
    ext k
    simp only [partitionSolutionLeft_apply, S, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hpair k with ⟨h1, _⟩ | ⟨h1, _⟩
    · simp [h1]
    · by_cases hbk : b k = 0
      · simp [h1, hbk]
      · simp [h1, Ne.symm hbk]
  have hx₂ : x₂ = partitionSolutionRight b S := by
    ext k
    simp only [partitionSolutionRight_apply, S, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hpair k with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2]
    · by_cases hbk : b k = 0
      · simp [h1, h2, hbk]
      · simp [h1, h2, Ne.symm hbk]
  have hsum_row := congrFun hcons (sumRowIndex d)
  rw [twoWavelengthForward_sumRowIndex, partitionReductionObs_sumRowIndex, hx₁, hx₂] at hsum_row
  simp only [partitionSolutionLeft_add_right_apply] at hsum_row
  rw [sum_partitionSolutionLeft_sub_right] at hsum_row
  have hcosh1 : Real.cosh (((∑ k ∈ S, b k) - ∑ k ∈ Sᶜ, b k) / 2) = 1 := by
    apply mul_left_cancel₀ (Real.exp_ne_zero (- (∑ k : Fin d, b k) / 2))
    rw [hsum_row, mul_one]
  have hdiff0 : ((∑ k ∈ S, b k) - ∑ k ∈ Sᶜ, b k) / 2 = 0 :=
    (cosh_eq_one_iff _).mp hcosh1
  exact ⟨hpair, hx₁, hx₂, by linarith⟩

/-- **Theorem 2 (`\label{thm:NP-hard}`, Exact Reduction Equivalence)**:
For any vector $b = (b_1, \dots, b_d) \in \mathbb{R}^d$, the constructed two-wavelength
polychromatic CT system $(A(b), y(b))$ of size $n = 2d + 1$ admits a consistent signal pair
$x_1^*, x_2^* \in \mathbb{R}^d$ satisfying `\eqref{eq:model-simple}` if and only if $b$ admits a
balanced partition $S \subseteq [d]$ with $\sum_{k \in S} b_k = \sum_{k \in S^c} b_k$. -/
theorem theorem_2_consistent_iff_hasBalancedPartition {d : ℕ} (b : Fin d → ℝ) :
    HasConsistentTwoWavelengthSolution partitionReductionVec (partitionReductionObs b) ↔
      HasBalancedPartition b := by
  constructor
  · rintro ⟨x₁, x₂, hcons⟩
    obtain ⟨_, _, _, hsum⟩ := partition_certificate_of_isConsistentTwoWavelength b hcons
    exact ⟨Finset.univ.filter (fun k : Fin d ↦ x₁ k = b k), hsum⟩
  · rintro ⟨S, hS⟩
    exact ⟨partitionSolutionLeft b S, partitionSolutionRight b S,
      isConsistentTwoWavelength_partitionSolution_of_sum_eq b hS⟩

/-! ### Section 4.6: Multimaterial CT Equivalence and Remark 1 -/

/-- Two-wavelength, two-material CT forward operator with diagonal absorption matrix
$\mu = \mathrm{diag}(\mu_{1,1}, \mu_{2,2})$ (Equation `\eqref{eq:model-MM}`, Section 2.2,
p. 3):
$$y_i = \frac{1}{2} \exp(-\mu_{1,1}\langle a_i, \bar{x}_1 \rangle)
      + \frac{1}{2} \exp(-\mu_{2,2}\langle a_i, \bar{x}_2 \rangle).$$ -/
def twoMaterialDiagonalForward {d n : ℕ} (μ₁₁ μ₂₂ : ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin d))
    (xBar₁ xBar₂ : EuclideanSpace ℝ (Fin d)) (i : Fin n) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (- μ₁₁ * ⟪a i, xBar₁⟫) +
    (1 / 2 : ℝ) * Real.exp (- μ₂₂ * ⟪a i, xBar₂⟫)

/-- Existence of material density vectors $\bar{x}_1, \bar{x}_2 \in \mathbb{R}^d$ consistent with
$(a_i, y_i)_{i=1}^n$ in the multimaterial model `\eqref{eq:model-MM}`. -/
def HasConsistentTwoMaterialDiagonalSolution {d n : ℕ} (μ₁₁ μ₂₂ : ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) : Prop :=
  ∃ xBar₁ xBar₂ : EuclideanSpace ℝ (Fin d),
    twoMaterialDiagonalForward μ₁₁ μ₂₂ a xBar₁ xBar₂ = y

/-- Relating `twoMaterialDiagonalForward` to `twoWavelengthForward` via
$x_1^* = \mu_{1,1} \bar{x}_1$ and $x_2^* = \mu_{2,2} \bar{x}_2$. -/
theorem twoMaterialDiagonalForward_eq_twoWavelengthForward {d n : ℕ} (μ₁₁ μ₂₂ : ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin d))
    (xBar₁ xBar₂ : EuclideanSpace ℝ (Fin d)) :
    twoMaterialDiagonalForward μ₁₁ μ₂₂ a xBar₁ xBar₂ =
      twoWavelengthForward a (μ₁₁ • xBar₁) (μ₂₂ • xBar₂) := by
  ext i
  simp [twoMaterialDiagonalForward, twoWavelengthForward, twoWavelengthObs,
    inner_smul_right, neg_mul]

/-- **Multimaterial CT Equivalence (`\label{eq:model-MM}`, Section 2.2, p. 3–4, lines 141–145)**:
When $\mu_{1,1} \neq 0$ and $\mu_{2,2} \neq 0$, a consistent material pair
$(\bar{x}_1, \bar{x}_2)$ exists in model `\eqref{eq:model-MM}` if and only if a consistent signal
pair $(x_1^*, x_2^*)$ exists in model `\eqref{eq:model-simple}`. -/
theorem hasConsistentTwoMaterialDiagonalSolution_iff {d n : ℕ} {μ₁₁ μ₂₂ : ℝ}
    (hμ₁ : μ₁₁ ≠ 0) (hμ₂ : μ₂₂ ≠ 0)
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) :
    HasConsistentTwoMaterialDiagonalSolution μ₁₁ μ₂₂ a y ↔
      HasConsistentTwoWavelengthSolution a y := by
  constructor
  · rintro ⟨xBar₁, xBar₂, h⟩
    rw [twoMaterialDiagonalForward_eq_twoWavelengthForward] at h
    exact ⟨μ₁₁ • xBar₁, μ₂₂ • xBar₂, h⟩
  · rintro ⟨x₁, x₂, h⟩
    refine ⟨μ₁₁⁻¹ • x₁, μ₂₂⁻¹ • x₂, ?_⟩
    rw [twoMaterialDiagonalForward_eq_twoWavelengthForward,
      smul_smul, mul_inv_cancel₀ hμ₁, one_smul,
      smul_smul, mul_inv_cancel₀ hμ₂, one_smul]
    exact h

/-- Consequently, when $\mu_{1,1} \neq 0$ and $\mu_{2,2} \neq 0$, feasibility in the multimaterial
CT model `\eqref{eq:model-MM}` for $(A(b), y(b))$ is equivalent to `HasBalancedPartition b`. -/
theorem hasConsistentTwoMaterialDiagonalSolution_reduction_iff_hasBalancedPartition
    {d : ℕ} {μ₁₁ μ₂₂ : ℝ} (hμ₁ : μ₁₁ ≠ 0) (hμ₂ : μ₂₂ ≠ 0) (b : Fin d → ℝ) :
    HasConsistentTwoMaterialDiagonalSolution μ₁₁ μ₂₂
        partitionReductionVec (partitionReductionObs b) ↔
      HasBalancedPartition b := by
  rw [hasConsistentTwoMaterialDiagonalSolution_iff hμ₁ hμ₂,
    theorem_2_consistent_iff_hasBalancedPartition]

/-- **Remark 1 (`\label{rmk:search}`, Promise / Search-to-Certificate Recovery, Section 2.2, p. 4
& Section 3.2, p. 6, lines 301–314)**:
For any nonzero Partition instance $(b_1, \dots, b_d)$ ($\forall k, b_k \neq 0$), under the
promise that $(x_1^*, x_2^*)$ is a consistent solution to $(A(b), y(b))$, the support set
$$S = \mathrm{supp}(x_1^*) = \{k \in [d] : (x_1^*)_k \neq 0\}$$
has complement $S^c = \mathrm{supp}(x_2^*) = \{k \in [d] : (x_2^*)_k \neq 0\}$, satisfies
$x_1^* = x_1^*(S)$ and $x_2^* = x_2^*(S)$, and directly certifies the Partition equality
$$\sum_{k \in S} b_k = \sum_{k \in S^c} b_k.$$ -/
theorem remark_1_promise_search_certificate {d : ℕ} {b : Fin d → ℝ}
    (hb : ∀ k : Fin d, b k ≠ 0) {x₁ x₂ : EuclideanSpace ℝ (Fin d)}
    (hcons : IsConsistentTwoWavelength partitionReductionVec (partitionReductionObs b) x₁ x₂) :
    let S : Finset (Fin d) := Finset.univ.filter (fun k : Fin d ↦ x₁ k ≠ 0)
    Sᶜ = Finset.univ.filter (fun k : Fin d ↦ x₂ k ≠ 0) ∧
      x₁ = partitionSolutionLeft b S ∧
      x₂ = partitionSolutionRight b S ∧
      (∑ k ∈ S, b k) = ∑ k ∈ Sᶜ, b k := by
  intro S
  obtain ⟨hpair, hx₁, hx₂, hsum⟩ := partition_certificate_of_isConsistentTwoWavelength b hcons
  have hS_eq : S = Finset.univ.filter (fun k : Fin d ↦ x₁ k = b k) := by
    ext k
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hpair k with ⟨h1, _⟩ | ⟨h1, _⟩
    · simp [h1, hb k]
    · simp [h1, (hb k).symm]
  have hSc_eq : Sᶜ = Finset.univ.filter (fun k : Fin d ↦ x₂ k ≠ 0) := by
    ext k
    simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    rcases hpair k with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2, hb k]
    · simp [h1, h2, hb k]
  rw [← hS_eq] at hx₁ hx₂ hsum
  exact ⟨hSc_eq, hx₁, hx₂, hsum⟩

end Papers.arxiv_2609_23040

end
