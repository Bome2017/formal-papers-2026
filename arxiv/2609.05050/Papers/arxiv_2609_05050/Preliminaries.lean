module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun-Pin Hsu, "Sarymsakov-Type Semigroups
   With Support Dominance and Nested Mixing Cores", arXiv:2609.05050,
   https://arxiv.org/abs/2609.05050. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05050.Defs

/-!
# Section II: Support-Based Preliminaries, Dobrushin Contraction, and Compact-Family Estimates

Formalizes Section II (`Preliminaries`) of `arXiv:2609.05050`:

* Consequent set composition $F_{AB}(I) = F_B(F_A(I))$ and support
  inclusion properties.
* **Lemma 1**: Dobrushin contraction
  $\Delta(Px) \le \delta(P)\Delta(x)$, submultiplicativity $\delta(PQ) \le \delta(P)\delta(Q)$,
  $\ell_1$-row-difference formula, and scrambling characterization
  $\delta(P) < 1$.
* SIA characterization ($P \in \mathcal{S}_n$ is SIA iff some positive power $P^k$ is scrambling)
  and closed/terminal state set obstructions.
* **Lemma 2**: Support monotonicity and composition of `GE`, `GR`,
  scrambling, and `SIA` matrices, and semigroup closure of $\mathcal{T}_0$.
* **Remark 1 & Lemma 3**: Row normalization
  of row-allowable nonnegative blocks, the classical $(n-1)$-factor Sarymsakov scrambling theorem,
  and scrambling of $(r-1)$-factor products of nonnegative `GR` blocks.
* **Lemma 4**: Compact-family
  contraction estimate $\theta_{\mathcal{P}, h} < 1$, blockwise contraction rate
  $\delta(P(k-1)\cdots P(0)) \le \theta_{\mathcal{P}, h}^{\lfloor k/h \rfloor}$, disagreement rate
  $\Delta(x(k)) \le \theta_{\mathcal{P}, h}^{\lfloor k/h \rfloor} \Delta(x(0))$, and consensus-set
  convergence.
* Leading/lower-left block multiplication identities and core scrambling/SIA foundation for
  $\mathcal{T}_{\mathrm{B}}(r)$.
-/

public section

open Filter Matrix
open scoped Matrix Topology

namespace Papers.arxiv_2609_05050

/-! ### 1. Basic Nonnegativity, Row-Allowability, Consequent Sets, and Support Dominance -/

/-- Every row-stochastic matrix of positive order is entrywise nonnegative. -/
theorem isNonneg_of_mem_rowStochastic {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin n)) : IsNonneg P :=
  fun _ _ ↦ nonneg_of_mem_rowStochastic hP

/-- Every list product of row-stochastic matrices is row-stochastic. -/
theorem list_prod_mem_rowStochastic {n : ℕ} {L : List (Matrix (Fin n) (Fin n) ℝ)}
    (hL : ∀ A ∈ L, A ∈ rowStochastic ℝ (Fin n)) :
    L.prod ∈ rowStochastic ℝ (Fin n) := by
  induction L with
  | nil => exact Submonoid.one_mem _
  | cons A T ih =>
    rw [List.prod_cons]
    exact Submonoid.mul_mem _ (hL A List.mem_cons_self)
      (ih fun B hB ↦ hL B (List.mem_cons_of_mem A hB))

/-- Every row-stochastic matrix of positive order is row-allowable. -/
theorem isRowAllowable_of_mem_rowStochastic {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin n)) : IsRowAllowable P := by
  refine ⟨isNonneg_of_mem_rowStochastic hP, fun i ↦ ?_⟩
  have hsum : 0 < ∑ j : Fin n, P i j := by
    rw [sum_row_of_mem_rowStochastic hP i]
    exact zero_lt_one
  obtain ⟨j, _, hj⟩ := (Finset.sum_pos_iff_of_nonneg fun j _ ↦
    nonneg_of_mem_rowStochastic hP).mp hsum
  exact ⟨j, hj⟩

/-- The product of two nonnegative matrices is nonnegative. -/
theorem isNonneg_mul {l m n : ℕ} {A : Matrix (Fin l) (Fin m) ℝ}
    {B : Matrix (Fin m) (Fin n) ℝ} (hA : IsNonneg A) (hB : IsNonneg B) :
    IsNonneg (A * B) :=
  fun i k ↦ by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hB j k)

/-- Every power of a nonnegative square matrix is nonnegative. -/
theorem isNonneg_pow {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsNonneg A) :
    ∀ k : ℕ, IsNonneg (A ^ k)
  | 0 => fun i j ↦ by by_cases h : i = j <;> simp [h]
  | k + 1 => by rw [pow_succ]; exact isNonneg_mul (isNonneg_pow hA k) hA

/-- Every list product of nonnegative square matrices is nonnegative. -/
theorem isNonneg_list_prod {n : ℕ} {L : List (Matrix (Fin n) (Fin n) ℝ)}
    (hL : ∀ A ∈ L, IsNonneg A) : IsNonneg L.prod := by
  induction L with
  | nil => intro i j; by_cases h : i = j <;> simp [h]
  | cons A T ih =>
    rw [List.prod_cons]
    exact isNonneg_mul (hL A List.mem_cons_self)
      (ih fun B hB ↦ hL B (List.mem_cons_of_mem A hB))

/-- An entry of a product of nonnegative matrices is positive iff there is an intermediate index
with positive entries in both factors. -/
theorem mul_pos_iff_of_isNonneg {l m n : ℕ} {A : Matrix (Fin l) (Fin m) ℝ}
    {B : Matrix (Fin m) (Fin n) ℝ} (hA : IsNonneg A) (hB : IsNonneg B)
    (i : Fin l) (k : Fin n) :
    0 < (A * B) i k ↔ ∃ j : Fin m, 0 < A i j ∧ 0 < B j k := by
  rw [Matrix.mul_apply, Finset.sum_pos_iff_of_nonneg fun j _ ↦ mul_nonneg (hA i j) (hB j k)]
  simp only [Finset.mem_univ, true_and]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨j, ?_⟩, fun ⟨j, hij, hjk⟩ ↦ ⟨j, mul_pos hij hjk⟩⟩
  have hAi : 0 < A i j :=
    lt_of_le_of_ne (hA i j) (fun h ↦ by simp [← h] at hj)
  exact ⟨hAi, (mul_pos_iff_of_pos_left hAi).mp hj⟩

/-- The product of two row-allowable matrices is row-allowable. -/
theorem isRowAllowable_mul {l m n : ℕ} {A : Matrix (Fin l) (Fin m) ℝ}
    {B : Matrix (Fin m) (Fin n) ℝ} (hA : IsRowAllowable A) (hB : IsRowAllowable B) :
    IsRowAllowable (A * B) := by
  refine ⟨isNonneg_mul hA.1 hB.1, fun i ↦ ?_⟩
  obtain ⟨j, hij⟩ := hA.2 i
  obtain ⟨k, hjk⟩ := hB.2 j
  exact ⟨k, (mul_pos_iff_of_isNonneg hA.1 hB.1 i k).mpr ⟨j, hij, hjk⟩⟩

/-- Every positive power of a row-allowable square matrix is row-allowable. -/
theorem isRowAllowable_pow {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRowAllowable A) {k : ℕ} (hk : 1 ≤ k) : IsRowAllowable (A ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simpa using hA
  | succ m ih =>
    rw [pow_succ]
    exact isRowAllowable_mul (ih (Nat.le_add_left 1 m)) hA

/-- Consequent set composition $F_{AB}(I) = F_B(F_A(I))$ for compatible nonnegative matrices
(Equation (3)). -/
theorem consequentSet_mul {l m n : ℕ} {A : Matrix (Fin l) (Fin m) ℝ}
    {B : Matrix (Fin m) (Fin n) ℝ} (hA : IsNonneg A) (hB : IsNonneg B)
    (I : Finset (Fin l)) :
    consequentSet (A * B) I = consequentSet B (consequentSet A I) := by
  ext k
  simp only [mem_consequentSet_iff, mul_pos_iff_of_isNonneg hA hB]
  exact ⟨fun ⟨i, hi, j, hij, hjk⟩ ↦ ⟨j, ⟨i, hi, hij⟩, hjk⟩,
    fun ⟨j, ⟨i, hi, hij⟩, hjk⟩ ↦ ⟨i, hi, j, hij, hjk⟩⟩

/-- Consequent set monotonicity under subset inclusion: $I \subseteq J \implies
F_A(I) \subseteq F_A(J)$. -/
theorem consequentSet_mono {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {I J : Finset (Fin m)} (hIJ : I ⊆ J) :
    consequentSet A I ⊆ consequentSet A J := by
  intro k hk
  rw [mem_consequentSet_iff] at hk ⊢
  obtain ⟨i, hi, hik⟩ := hk
  exact ⟨i, hIJ hi, hik⟩

/-- Consequent set of a union: $F_A(I \cup J) = F_A(I) \cup F_A(J)$. -/
theorem consequentSet_union {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (I J : Finset (Fin m)) :
    consequentSet A (I ∪ J) = consequentSet A I ∪ consequentSet A J := by
  ext k
  simp only [mem_consequentSet_iff, Finset.mem_union]
  aesop

/-- Under a row-allowable matrix, the consequent set of any nonempty row set is nonempty. -/
theorem consequentSet_nonempty_of_isRowAllowable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsRowAllowable A) {I : Finset (Fin m)} (hI : I.Nonempty) :
    (consequentSet A I).Nonempty := by
  obtain ⟨i, hi⟩ := hI
  obtain ⟨j, hij⟩ := hA.2 i
  exact ⟨j, mem_consequentSet_iff.mpr ⟨i, hi, hij⟩⟩

/-- Support dominance $A \succeq B$ is reflexive. -/
theorem supportDominates_refl {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    SupportDominates A A :=
  fun _ h ↦ h

/-- Support dominance $A \succeq B$ is transitive. -/
theorem supportDominates_trans {m n : ℕ} {A B C : Matrix (Fin m) (Fin n) ℝ}
    (hAB : SupportDominates A B) (hBC : SupportDominates B C) :
    SupportDominates A C :=
  fun _ h ↦ hAB (hBC h)

/-- Support dominance implies consequent-set inclusion: $A \succeq B \implies
F_B(I) \subseteq F_A(I)$ (Section II, p. 2). -/
theorem consequentSet_mono_of_supportDominates {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ}
    (hAB : SupportDominates A B) (I : Finset (Fin m)) :
    consequentSet B I ⊆ consequentSet A I := by
  intro j hj
  rw [mem_consequentSet_iff] at hj ⊢
  obtain ⟨i, hi, hij⟩ := hj
  exact ⟨i, hi, supportDominates_iff.mp hAB i j hij⟩

/-- Support dominance is preserved by nonnegative matrix addition: if $A, B \ge 0$, then
$A + B \succeq A$. -/
theorem supportDominates_add_left {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ}
    (hB : IsNonneg B) : SupportDominates (A + B) A := by
  rw [supportDominates_iff]
  intro i j hij
  exact lt_of_lt_of_le hij (le_add_of_nonneg_right (hB i j))

/-- Support dominance is preserved by matrix multiplication of nonnegative matrices:
if $A_1 \succeq B_1$ and $A_2 \succeq B_2$ with $A_1, B_1, A_2, B_2 \ge 0$, then
$A_1 A_2 \succeq B_1 B_2$ (used in Equation (17)). -/
theorem supportDominates_mul {l m n : ℕ}
    {A₁ B₁ : Matrix (Fin l) (Fin m) ℝ} {A₂ B₂ : Matrix (Fin m) (Fin n) ℝ}
    (hA₁ : IsNonneg A₁) (hB₁ : IsNonneg B₁) (hA₂ : IsNonneg A₂) (hB₂ : IsNonneg B₂)
    (h₁ : SupportDominates A₁ B₁) (h₂ : SupportDominates A₂ B₂) :
    SupportDominates (A₁ * A₂) (B₁ * B₂) := by
  rw [supportDominates_iff]
  intro i k hik
  obtain ⟨j, hij, hjk⟩ := (mul_pos_iff_of_isNonneg hB₁ hB₂ i k).mp hik
  exact (mul_pos_iff_of_isNonneg hA₁ hA₂ i k).mpr
    ⟨j, supportDominates_iff.mp h₁ i j hij, supportDominates_iff.mp h₂ j k hjk⟩

/-- Support dominance is preserved by matrix powers of nonnegative matrices:
$P \succeq Q \implies P^k \succeq Q^k$. -/
theorem supportDominates_pow {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsNonneg P) (hQ : IsNonneg Q) (hPQ : SupportDominates P Q) :
    ∀ k : ℕ, SupportDominates (P ^ k) (Q ^ k)
  | 0 => supportDominates_refl _
  | k + 1 => by
    rw [pow_succ, pow_succ]
    exact supportDominates_mul (isNonneg_pow hP k) (isNonneg_pow hQ k) hP hQ
      (supportDominates_pow hP hQ hPQ k) hPQ

/-- If $A$ is nonnegative, $B$ is row-allowable, and $A \succeq B$, then $A$ is row-allowable. -/
theorem isRowAllowable_of_supportDominates {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNonneg A) (hB : IsRowAllowable B) (hAB : SupportDominates A B) :
    IsRowAllowable A := by
  refine ⟨hA, fun i ↦ ?_⟩
  obtain ⟨j, hij⟩ := hB.2 i
  exact ⟨j, supportDominates_iff.mp hAB i j hij⟩

/-- Every scrambling matrix has the `GR` property. -/
theorem isGR_of_isScrambling {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsScrambling A) : IsGR A := by
  refine ⟨hA.1, fun I J _ hI hJ hDisj ↦ ?_⟩
  obtain ⟨i, hi⟩ := hI
  obtain ⟨j, hj⟩ := hJ
  obtain ⟨k, hik, hjk⟩ := hA.2 i j
  have hkI : k ∈ consequentSet A I := mem_consequentSet_iff.mpr ⟨i, hi, hik⟩
  have hkJ : k ∈ consequentSet A J := mem_consequentSet_iff.mpr ⟨j, hj, hjk⟩
  exact False.elim (Finset.disjoint_left.mp hDisj hkI hkJ)

/-- Every `GR` matrix has the `GE` property. -/
theorem isGE_of_isGR {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsGR A) : IsGE A :=
  ⟨hA.1, fun I J hIJ hI hJ hDisj ↦ (hA.2 I J hIJ hI hJ hDisj).le⟩

/-- Every scrambling row-stochastic matrix belongs to the Sarymsakov class $\mathcal{T}_0$. -/
theorem mem_sarymsakovClass_of_mem_scramblingStochasticClass {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ ScramblingStochasticClass n) :
    P ∈ SarymsakovClass n :=
  ⟨hP.1, isGR_of_isScrambling hP.2⟩

/-! ### 2. Lemma 1: Dobrushin Contraction and Scrambling Characterization -/

/-- The Dobrushin coefficient $\delta(P)$ of a row-stochastic matrix equals half the maximum
$\ell_1$ distance between pairs of rows (Equation (5)). -/
theorem dobrushinCoeff_eq_half_max_row_l1 {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ rowStochastic ℝ (Fin n)) :
    dobrushinCoeff P =
      (2 : ℝ)⁻¹ * Finset.univ.sup' Finset.univ_nonempty
        (fun ij : Fin n × Fin n ↦ ∑ k : Fin n, |P ij.1 k - P ij.2 k|) := by
  rw [← consensusInfSeminorm_eq_dobrushinCoeff hP, consensusInfSeminorm_apply]
  simp [rowStochastic.coe_toEqualRowSum]

/-- **Lemma 1 (Dobrushin contraction — vector disagreement inequality)** (`\label{lem:dobrushin}`,
Equation (7)):
For $P \in \mathcal{S}_n$ and $x \in \mathbb{R}^n$, $\Delta(Px) \le \delta(P)\Delta(x)$. -/
theorem lem_dobrushin_disagreement_le {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ rowStochastic ℝ (Fin n)) (x : Fin n → ℝ) :
    spanSeminorm (P *ᵥ x) ≤ dobrushinCoeff P * spanSeminorm x :=
  spanSeminorm_mulVec_le_dobrushinCoeff_mul hP x

/-- **Lemma 1 (Dobrushin contraction — submultiplicativity)** (`\label{lem:dobrushin}`,
Equation (7)):
For $P, Q \in \mathcal{S}_n$, $\delta(PQ) \le \delta(P)\delta(Q)$. -/
theorem lem_dobrushin_submultiplicative {n : ℕ} [NeZero n]
    {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin n)) (hQ : Q ∈ rowStochastic ℝ (Fin n)) :
    dobrushinCoeff (P * Q) ≤ dobrushinCoeff P * dobrushinCoeff Q := by
  have hPQ : P * Q ∈ rowStochastic ℝ (Fin n) := Submonoid.mul_mem _ hP hQ
  rw [← consensusInfSeminorm_eq_dobrushinCoeff hP,
    ← consensusInfSeminorm_eq_dobrushinCoeff hQ,
    ← consensusInfSeminorm_eq_dobrushinCoeff hPQ]
  have hmul : rowStochastic.toEqualRowSum hPQ =
      rowStochastic.toEqualRowSum hP * rowStochastic.toEqualRowSum hQ :=
    Subtype.ext (by simp)
  rw [hmul]
  exact isSubmultiplicativeSeminorm_iff.mp isSubmultiplicativeSeminorm_consensusInfSeminorm
    (rowStochastic.toEqualRowSum hP) (rowStochastic.toEqualRowSum hQ)

/-- **Lemma 1 (Dobrushin contraction — scrambling characterization)**:
A stochastic matrix $P \in \mathcal{S}_n$ is scrambling if and only if $\delta(P) < 1$. -/
theorem lem_dobrushin_isScrambling_iff {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ rowStochastic ℝ (Fin n)) :
    IsScrambling P ↔ dobrushinCoeff P < 1 := by
  rw [isScrambling_iff, ← consensusInfSeminorm_eq_dobrushinCoeff hP,
    consensusInfSeminorm_lt_one_iff_isScrambling hP]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨isRowAllowable_of_mem_rowStochastic hP, h⟩⟩

/-- Full statement of **Lemma 1 (Dobrushin contraction)**. -/
theorem lem_dobrushin {n : ℕ} [NeZero n]
    {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin n)) (hQ : Q ∈ rowStochastic ℝ (Fin n))
    (x : Fin n → ℝ) :
    spanSeminorm (P *ᵥ x) ≤ dobrushinCoeff P * spanSeminorm x ∧
      dobrushinCoeff (P * Q) ≤ dobrushinCoeff P * dobrushinCoeff Q ∧
      (IsScrambling P ↔ dobrushinCoeff P < 1) :=
  ⟨lem_dobrushin_disagreement_le hP x,
    lem_dobrushin_submultiplicative hP hQ,
    lem_dobrushin_isScrambling_iff hP⟩

/-- Scrambling is preserved by right multiplication by any row-stochastic matrix
(Section II, p. 2, l. 134). -/
theorem isScrambling_mul_right_of_mem_rowStochastic {n : ℕ} [NeZero n]
    {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin n)) (hQ : Q ∈ rowStochastic ℝ (Fin n))
    (hPscr : IsScrambling P) : IsScrambling (P * Q) := by
  have hPQ : P * Q ∈ rowStochastic ℝ (Fin n) := Submonoid.mul_mem _ hP hQ
  rw [lem_dobrushin_isScrambling_iff hPQ]
  have h1 : dobrushinCoeff P < 1 := (lem_dobrushin_isScrambling_iff hP).mp hPscr
  have h2 : dobrushinCoeff Q ≤ 1 := dobrushinCoeff_le_one hQ
  have h0 : 0 ≤ dobrushinCoeff P := dobrushinCoeff_nonneg hP
  exact (lem_dobrushin_submultiplicative hP hQ).trans_lt
    (lt_of_le_of_lt (mul_le_of_le_one_right h0 h2) h1)

/-- Scrambling is preserved by left multiplication by any row-stochastic matrix
(Section II, p. 2, l. 134). -/
theorem isScrambling_mul_left_of_mem_rowStochastic {n : ℕ} [NeZero n]
    {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin n)) (hQ : Q ∈ rowStochastic ℝ (Fin n))
    (hQscr : IsScrambling Q) : IsScrambling (P * Q) := by
  have hPQ : P * Q ∈ rowStochastic ℝ (Fin n) := Submonoid.mul_mem _ hP hQ
  rw [lem_dobrushin_isScrambling_iff hPQ]
  have h1 : dobrushinCoeff P ≤ 1 := dobrushinCoeff_le_one hP
  have h2 : dobrushinCoeff Q < 1 := (lem_dobrushin_isScrambling_iff hQ).mp hQscr
  have h0 : 0 ≤ dobrushinCoeff Q := dobrushinCoeff_nonneg hQ
  exact (lem_dobrushin_submultiplicative hP hQ).trans_lt
    (lt_of_le_of_lt (mul_le_of_le_one_left h0 h1) h2)

/-! ### 3. Consensus Trajectory Convergence and SIA Power-Scrambling Characterization -/

/-- Every backward product of a sequence of row-stochastic matrices is row-stochastic. -/
theorem backwardProd_mem_rowStochastic {n : ℕ} {P : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hP : ∀ k, P k ∈ rowStochastic ℝ (Fin n)) :
    ∀ k : ℕ, backwardProd P k ∈ rowStochastic ℝ (Fin n)
  | 0 => Submonoid.one_mem _
  | k + 1 => Submonoid.mul_mem _ (hP k) (backwardProd_mem_rowStochastic hP k)

/-- If the Dobrushin coefficient of the backward products $P(k-1)\cdots P(0)$ tends to $0$, then
every state trajectory $x(k)$ converges to a constant consensus vector $c \mathbf{1}$. -/
theorem exists_tendsto_stateTrajectory_of_tendsto_dobrushinCoeff_zero {n : ℕ} [NeZero n]
    {P : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hP : ∀ k, P k ∈ rowStochastic ℝ (Fin n))
    (hδ : Tendsto (fun k : ℕ ↦ dobrushinCoeff (backwardProd P k)) atTop (𝓝 0))
    (x₀ : Fin n → ℝ) :
    ∃ c : ℝ, Tendsto (fun k : ℕ ↦ stateTrajectory P x₀ k) atTop
      (𝓝 (Function.const (Fin n) c)) := by
  let m : ℕ → ℝ := fun k ↦ Finset.univ.inf' Finset.univ_nonempty (stateTrajectory P x₀ k)
  let M : ℕ → ℝ := fun k ↦ Finset.univ.sup' Finset.univ_nonempty (stateTrajectory P x₀ k)
  have hm_step : ∀ k : ℕ, m k ≤ m (k + 1) := fun k ↦ by
    refine Finset.le_inf' _ _ fun i _ ↦ ?_
    rw [stateTrajectory_succ, mulVec, dotProduct]
    calc m k = (∑ j : Fin n, P k i j) * m k := by
          rw [sum_row_of_mem_rowStochastic (hP k) i, one_mul]
      _ = ∑ j : Fin n, P k i j * m k := Finset.sum_mul ..
      _ ≤ ∑ j : Fin n, P k i j * stateTrajectory P x₀ k j :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (Finset.inf'_le _ (Finset.mem_univ j))
            (nonneg_of_mem_rowStochastic (hP k))
  have hM_step : ∀ k : ℕ, M (k + 1) ≤ M k := fun k ↦ by
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [stateTrajectory_succ, mulVec, dotProduct]
    calc ∑ j : Fin n, P k i j * stateTrajectory P x₀ k j
        ≤ ∑ j : Fin n, P k i j * M k :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (Finset.le_sup' _ (Finset.mem_univ j))
            (nonneg_of_mem_rowStochastic (hP k))
      _ = (∑ j : Fin n, P k i j) * M k := (Finset.sum_mul ..).symm
      _ = M k := by rw [sum_row_of_mem_rowStochastic (hP k) i, one_mul]
  have hm_mono : Monotone m := monotone_nat_of_le_succ hm_step
  have hM_anti : Antitone M := antitone_nat_of_succ_le hM_step
  have hm_bdd : BddAbove (Set.range m) := ⟨M 0, by
    rintro _ ⟨k, rfl⟩
    obtain ⟨i₀⟩ := (inferInstance : Nonempty (Fin n))
    have h1 : m k ≤ stateTrajectory P x₀ k i₀ := Finset.inf'_le _ (Finset.mem_univ i₀)
    have h2 : stateTrajectory P x₀ k i₀ ≤ M k := Finset.le_sup' _ (Finset.mem_univ i₀)
    exact (h1.trans h2).trans (hM_anti (Nat.zero_le k))⟩
  have hm_tendsto : Tendsto m atTop (𝓝 (⨆ k, m k)) := tendsto_atTop_ciSup hm_mono hm_bdd
  refine ⟨⨆ k, m k, tendsto_pi_nhds.mpr fun i ↦ ?_⟩
  have hdiff_zero : Tendsto (fun k : ℕ ↦ stateTrajectory P x₀ k i - m k) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hδ.mul_const (spanSeminorm x₀))
      (fun k ↦ sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ i)))
      (fun k ↦ ?_)
    have hle : stateTrajectory P x₀ k i - m k ≤ spanSeminorm (stateTrajectory P x₀ k) := by
      rw [spanSeminorm_def]
      exact sub_le_sub_right (Finset.le_sup' _ (Finset.mem_univ i)) _
    exact hle.trans (lem_dobrushin_disagreement_le (backwardProd_mem_rowStochastic hP k) x₀)
  have hsum := hm_tendsto.add hdiff_zero
  simpa [Function.const_apply] using hsum

/-- A row-stochastic matrix $P \in \mathcal{S}_n$ is SIA if and only if there exists an integer
$k \ge 1$ such that $P^k$ is scrambling (cited in Proof of Lemma 2,
l. 153–154). -/
theorem isSIA_iff_exists_pow_isScrambling {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ rowStochastic ℝ (Fin n)) :
    IsSIA P ↔ ∃ k : ℕ, 1 ≤ k ∧ IsScrambling (P ^ k) := by
  constructor
  · rintro ⟨_, v, ⟨hv_nn, hv_sum⟩, hTendsto⟩
    have hpos : 0 < ∑ j : Fin n, v j := by rw [hv_sum]; exact zero_lt_one
    obtain ⟨j₀, _, hj₀⟩ := (Finset.sum_pos_iff_of_nonneg fun j _ ↦ hv_nn j).mp hpos
    have hEntry : ∀ i : Fin n,
        Tendsto (fun k : ℕ ↦ (P ^ k) i j₀) atTop (𝓝 (v j₀)) := fun i ↦ by
      have h1 := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hTendsto i) j₀)
      simpa [constColMatrix_apply] using h1
    have hEv : ∀ᶠ k : ℕ in atTop, ∀ i : Fin n, 0 < (P ^ k) i j₀ :=
      eventually_all.mpr fun i ↦ (hEntry i).eventually (lt_mem_nhds hj₀)
    rw [eventually_atTop] at hEv
    obtain ⟨K, hK⟩ := hEv
    refine ⟨max K 1, le_max_right K 1, ?_⟩
    have hPk : P ^ max K 1 ∈ rowStochastic ℝ (Fin n) := Submonoid.pow_mem _ hP _
    exact ⟨isRowAllowable_of_mem_rowStochastic hPk,
      fun i j ↦ ⟨j₀, hK (max K 1) (le_max_left K 1) i, hK (max K 1) (le_max_left K 1) j⟩⟩
  · rintro ⟨h, hh1, hScr⟩
    have hPh : P ^ h ∈ rowStochastic ℝ (Fin n) := Submonoid.pow_mem _ hP h
    have hθ_lt : dobrushinCoeff (P ^ h) < 1 := (lem_dobrushin_isScrambling_iff hPh).mp hScr
    have hθ_nn : 0 ≤ dobrushinCoeff (P ^ h) := dobrushinCoeff_nonneg hPh
    have hpow_le : ∀ q : ℕ, dobrushinCoeff ((P ^ h) ^ q) ≤ dobrushinCoeff (P ^ h) ^ q := by
      intro q
      induction q with
      | zero =>
        have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ rowStochastic ℝ (Fin n) := Submonoid.one_mem _
        simpa using dobrushinCoeff_le_one h1
      | succ q ih =>
        rw [pow_succ, pow_succ]
        exact (lem_dobrushin_submultiplicative (Submonoid.pow_mem _ hPh q) hPh).trans
          (mul_le_mul_of_nonneg_right ih hθ_nn)
    have hbk_eq : ∀ k : ℕ, backwardProd (fun _ ↦ P) k = P ^ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [backwardProd_succ, ih, ← pow_succ']
    have hδ_le : ∀ k : ℕ, dobrushinCoeff (P ^ k) ≤ dobrushinCoeff (P ^ h) ^ (k / h) := fun k ↦ by
      have hdiv : P ^ k = (P ^ h) ^ (k / h) * P ^ (k % h) := by
        rw [← pow_mul, ← pow_add, Nat.div_add_mod]
      rw [hdiv]
      have hA : (P ^ h) ^ (k / h) ∈ rowStochastic ℝ (Fin n) := Submonoid.pow_mem _ hPh _
      have hB : P ^ (k % h) ∈ rowStochastic ℝ (Fin n) := Submonoid.pow_mem _ hP _
      calc dobrushinCoeff ((P ^ h) ^ (k / h) * P ^ (k % h))
          ≤ dobrushinCoeff ((P ^ h) ^ (k / h)) * dobrushinCoeff (P ^ (k % h)) :=
            lem_dobrushin_submultiplicative hA hB
        _ ≤ dobrushinCoeff ((P ^ h) ^ (k / h)) * 1 :=
            mul_le_mul_of_nonneg_left (dobrushinCoeff_le_one hB) (dobrushinCoeff_nonneg hA)
        _ ≤ dobrushinCoeff (P ^ h) ^ (k / h) := by rw [mul_one]; exact hpow_le (k / h)
    have hdiv_tendsto : Tendsto (fun k : ℕ ↦ k / h) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦
        ⟨b * h, fun k hk ↦ (Nat.le_div_iff_mul_le (by omega)).mpr hk⟩
    have hδ_zero : Tendsto (fun k : ℕ ↦ dobrushinCoeff (backwardProd (fun _ ↦ P) k))
        atTop (𝓝 0) := by
      simp_rw [hbk_eq]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nn hθ_lt).comp hdiv_tendsto)
        (fun k ↦ dobrushinCoeff_nonneg (Submonoid.pow_mem _ hP k)) hδ_le
    classical
    let eVec : Fin n → Fin n → ℝ := fun j l ↦ if l = j then 1 else 0
    have hCol : ∀ j : Fin n, ∃ v_j : ℝ,
        Tendsto (fun k : ℕ ↦ stateTrajectory (fun _ ↦ P) (eVec j) k) atTop
          (𝓝 (Function.const (Fin n) v_j)) := fun j ↦
      exists_tendsto_stateTrajectory_of_tendsto_dobrushinCoeff_zero (fun _ ↦ hP) hδ_zero
        (eVec j)
    choose v hv using hCol
    have hEntry : ∀ i j : Fin n, Tendsto (fun k : ℕ ↦ (P ^ k) i j) atTop (𝓝 (v j)) := by
      intro i j
      have htraj : ∀ k : ℕ, stateTrajectory (fun _ ↦ P) (eVec j) k i = (P ^ k) i j := by
        intro k
        simp [stateTrajectory_def, hbk_eq, mulVec, dotProduct, eVec]
      simpa [htraj, Function.const_apply] using tendsto_pi_nhds.mp (hv j) i
    obtain ⟨i₀⟩ := (inferInstance : Nonempty (Fin n))
    have hv_nn : ∀ j : Fin n, 0 ≤ v j := fun j ↦
      ge_of_tendsto' (hEntry i₀ j) fun k ↦
        nonneg_of_mem_rowStochastic (Submonoid.pow_mem _ hP k)
    have hv_sum : ∑ j : Fin n, v j = 1 := by
      have hsum_tendsto : ∀ s : Finset (Fin n),
          Tendsto (fun k : ℕ ↦ ∑ j ∈ s, (P ^ k) i₀ j) atTop (𝓝 (∑ j ∈ s, v j)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s has ih =>
          simp_rw [Finset.sum_insert has]
          exact (hEntry i₀ a).add ih
      have hsum_univ := hsum_tendsto Finset.univ
      have hsum_one : (fun k : ℕ ↦ ∑ j : Fin n, (P ^ k) i₀ j) = fun _ ↦ (1 : ℝ) :=
        funext fun k ↦ sum_row_of_mem_rowStochastic (Submonoid.pow_mem _ hP k) i₀
      rw [hsum_one] at hsum_univ
      exact tendsto_nhds_unique hsum_univ tendsto_const_nhds
    refine ⟨hP, v, ⟨hv_nn, hv_sum⟩,
      tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_⟩
    simpa [constColMatrix_apply] using hEntry i j

/-- If $C$ is a closed state set under a nonnegative matrix $A$, then $C$ is closed under $A^k$ for
every $k \ge 1$. -/
theorem isClosedStateSet_pow {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsNonneg A) {C : Finset (Fin n)} (hC : IsClosedStateSet A C) :
    ∀ {k : ℕ}, 1 ≤ k → IsClosedStateSet (A ^ k) C := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simpa using hC
  | succ m ih =>
    have ihm := ih (Nat.le_add_left 1 m)
    refine ⟨hC.1, ?_⟩
    rw [pow_succ, consequentSet_mul (isNonneg_pow hA (m + 1)) hA]
    exact (consequentSet_mono A ihm.2).trans hC.2

/-- If a row-stochastic matrix $P \in \mathcal{S}_n$ admits two disjoint closed state sets, then
no positive power of $P$ is scrambling, and therefore $P$ is not SIA. -/
theorem not_isSIA_of_disjoint_isClosedStateSet {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ rowStochastic ℝ (Fin n))
    {C₁ C₂ : Finset (Fin n)} (hC₁ : IsClosedStateSet P C₁) (hC₂ : IsClosedStateSet P C₂)
    (hDisj : Disjoint C₁ C₂) : ¬IsSIA P := by
  rw [isSIA_iff_exists_pow_isScrambling hP]
  rintro ⟨k, hk1, hScr⟩
  have hPnn : IsNonneg P := isNonneg_of_mem_rowStochastic hP
  have hk₁ := isClosedStateSet_pow hPnn hC₁ hk1
  have hk₂ := isClosedStateSet_pow hPnn hC₂ hk1
  obtain ⟨i₁, hi₁⟩ := hC₁.1
  obtain ⟨i₂, hi₂⟩ := hC₂.1
  obtain ⟨j, hj₁, hj₂⟩ := hScr.2 i₁ i₂
  have hjC₁ : j ∈ C₁ := hk₁.2 (mem_consequentSet_iff.mpr ⟨i₁, hi₁, hj₁⟩)
  have hjC₂ : j ∈ C₂ := hk₂.2 (mem_consequentSet_iff.mpr ⟨i₂, hi₂, hj₂⟩)
  exact Finset.disjoint_left.mp hDisj hjC₁ hjC₂

/-! ### 4. Lemma 2: Support Monotonicity and Composition -/

/-- **Lemma 2(1) — GE monotonicity**:
If $A$ and $B$ are row-allowable square nonnegative matrices with $A \succeq B$ and $B$ is `GE`,
then $A$ is `GE`. -/
theorem IsGE.of_supportDominates {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRowAllowable A) (hAB : SupportDominates A B) (hB : IsGE B) : IsGE A := by
  refine ⟨hA, fun I J hIJ hI hJ hDisjA ↦ ?_⟩
  have hSubI : consequentSet B I ⊆ consequentSet A I :=
    consequentSet_mono_of_supportDominates hAB I
  have hSubJ : consequentSet B J ⊆ consequentSet A J :=
    consequentSet_mono_of_supportDominates hAB J
  have hDisjB : Disjoint (consequentSet B I) (consequentSet B J) :=
    hDisjA.mono hSubI hSubJ
  exact (hB.2 I J hIJ hI hJ hDisjB).trans
    (Finset.card_le_card (Finset.union_subset_union hSubI hSubJ))

/-- **Lemma 2(1) — GR monotonicity**:
If $A$ and $B$ are row-allowable square nonnegative matrices with $A \succeq B$ and $B$ is `GR`,
then $A$ is `GR`. -/
theorem IsGR.of_supportDominates {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRowAllowable A) (hAB : SupportDominates A B) (hB : IsGR B) : IsGR A := by
  refine ⟨hA, fun I J hIJ hI hJ hDisjA ↦ ?_⟩
  have hSubI : consequentSet B I ⊆ consequentSet A I :=
    consequentSet_mono_of_supportDominates hAB I
  have hSubJ : consequentSet B J ⊆ consequentSet A J :=
    consequentSet_mono_of_supportDominates hAB J
  have hDisjB : Disjoint (consequentSet B I) (consequentSet B J) :=
    hDisjA.mono hSubI hSubJ
  exact (hB.2 I J hIJ hI hJ hDisjB).trans_le
    (Finset.card_le_card (Finset.union_subset_union hSubI hSubJ))

/-- **Lemma 2(1) — Scrambling monotonicity**:
If $A$ and $B$ are row-allowable square nonnegative matrices with $A \succeq B$ and $B$ is
scrambling, then $A$ is scrambling. -/
theorem IsScrambling.of_supportDominates {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRowAllowable A) (hAB : SupportDominates A B) (hB : IsScrambling B) :
    IsScrambling A := by
  refine ⟨hA, fun i j ↦ ?_⟩
  obtain ⟨k, hik, hjk⟩ := hB.2 i j
  exact ⟨k, supportDominates_iff.mp hAB i k hik, supportDominates_iff.mp hAB j k hjk⟩

/-- **Lemma 2, Part 1**:
Support dominance preserves `GE`, `GR`, and scrambling for row-allowable square nonnegative
matrices. -/
theorem lem_support_part1 {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRowAllowable A) (hAB : SupportDominates A B) :
    (IsGE B → IsGE A) ∧ (IsGR B → IsGR A) ∧ (IsScrambling B → IsScrambling A) :=
  ⟨IsGE.of_supportDominates hA hAB,
    IsGR.of_supportDominates hA hAB,
    IsScrambling.of_supportDominates hA hAB⟩

/-- **Lemma 2, Part 2**:
For $P, Q \in \mathcal{S}_n$ with $P \succeq Q$, if $Q$ is SIA, then $P$ is SIA. -/
theorem lem_support_part2 {n : ℕ} [NeZero n] {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin n)) (hQ : Q ∈ rowStochastic ℝ (Fin n))
    (hPQ : SupportDominates P Q) (hQSIA : IsSIA Q) : IsSIA P := by
  rw [isSIA_iff_exists_pow_isScrambling hP]
  obtain ⟨k, hk1, hQscr⟩ := (isSIA_iff_exists_pow_isScrambling hQ).mp hQSIA
  have hPk_ra : IsRowAllowable (P ^ k) :=
    isRowAllowable_of_mem_rowStochastic (Submonoid.pow_mem _ hP k)
  have hPQk : SupportDominates (P ^ k) (Q ^ k) :=
    supportDominates_pow (isNonneg_of_mem_rowStochastic hP)
      (isNonneg_of_mem_rowStochastic hQ) hPQ k
  exact ⟨k, hk1, IsScrambling.of_supportDominates hPk_ra hPQk hQscr⟩

private lemma supportDominates_mul_consequentSet_setup {n : ℕ}
    {A B M : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRowAllowable A) (hB : IsRowAllowable B)
    (hMAB : SupportDominates M (A * B))
    {I J : Finset (Fin n)} (hI : I.Nonempty) (hJ : J.Nonempty)
    (hDisjM : Disjoint (consequentSet M I) (consequentSet M J)) :
    Disjoint (consequentSet A I) (consequentSet A J) ∧
      (consequentSet A I).Nonempty ∧
      (consequentSet A J).Nonempty ∧
      Disjoint (consequentSet B (consequentSet A I)) (consequentSet B (consequentSet A J)) ∧
      (consequentSet B (consequentSet A I) ∪ consequentSet B (consequentSet A J)).card ≤
        (consequentSet M I ∪ consequentSet M J).card := by
  have hSubI : consequentSet (A * B) I ⊆ consequentSet M I :=
    consequentSet_mono_of_supportDominates hMAB I
  have hSubJ : consequentSet (A * B) J ⊆ consequentSet M J :=
    consequentSet_mono_of_supportDominates hMAB J
  have hDisjAB : Disjoint (consequentSet (A * B) I) (consequentSet (A * B) J) :=
    hDisjM.mono hSubI hSubJ
  rw [consequentSet_mul hA.1 hB.1 I, consequentSet_mul hA.1 hB.1 J] at hDisjAB
  have hDisjA : Disjoint (consequentSet A I) (consequentSet A J) := by
    rw [Finset.disjoint_left]
    intro x hxI hxJ
    obtain ⟨y, hy⟩ := hB.2 x
    exact Finset.disjoint_left.mp hDisjAB
      (mem_consequentSet_iff.mpr ⟨x, hxI, hy⟩) (mem_consequentSet_iff.mpr ⟨x, hxJ, hy⟩)
  refine ⟨hDisjA,
    consequentSet_nonempty_of_isRowAllowable hA hI,
    consequentSet_nonempty_of_isRowAllowable hA hJ,
    hDisjAB, ?_⟩
  rw [← consequentSet_mul hA.1 hB.1 I, ← consequentSet_mul hA.1 hB.1 J]
  exact Finset.card_le_card (Finset.union_subset_union hSubI hSubJ)

/-- **Lemma 2, Part 3 (GE composition)**:
If $A$ and $B$ are row-allowable square nonnegative `GE` matrices and $M \succeq AB$ is nonnegative,
then $M$ is `GE`. -/
theorem isGE_of_supportDominates_mul {n : ℕ} {A B M : Matrix (Fin n) (Fin n) ℝ}
    (hM_nn : IsNonneg M) (hMAB : SupportDominates M (A * B))
    (hA : IsGE A) (hB : IsGE B) : IsGE M := by
  refine ⟨isRowAllowable_of_supportDominates hM_nn (isRowAllowable_mul hA.1 hB.1) hMAB,
    fun I J hIJ hI hJ hDisjM ↦ ?_⟩
  obtain ⟨hDisjA, hAI, hAJ, hDisjAB, hCardM⟩ :=
    supportDominates_mul_consequentSet_setup hA.1 hB.1 hMAB hI hJ hDisjM
  exact (hA.2 I J hIJ hI hJ hDisjA).trans
    ((hB.2 _ _ hDisjA hAI hAJ hDisjAB).trans hCardM)

/-- **Lemma 2, Part 3 (GR-GE composition)**:
If $A$ is `GR`, $B$ is `GE`, and $M \succeq AB$ is nonnegative, then $M$ is `GR`. -/
theorem isGR_of_supportDominates_mul_left {n : ℕ} {A B M : Matrix (Fin n) (Fin n) ℝ}
    (hM_nn : IsNonneg M) (hMAB : SupportDominates M (A * B))
    (hA : IsGR A) (hB : IsGE B) : IsGR M := by
  refine ⟨isRowAllowable_of_supportDominates hM_nn (isRowAllowable_mul hA.1 hB.1) hMAB,
    fun I J hIJ hI hJ hDisjM ↦ ?_⟩
  obtain ⟨hDisjA, hAI, hAJ, hDisjAB, hCardM⟩ :=
    supportDominates_mul_consequentSet_setup hA.1 hB.1 hMAB hI hJ hDisjM
  exact (hA.2 I J hIJ hI hJ hDisjA).trans_le
    ((hB.2 _ _ hDisjA hAI hAJ hDisjAB).trans hCardM)

/-- **Lemma 2, Part 3 (GE-GR composition)**:
If $A$ is `GE`, $B$ is `GR`, and $M \succeq AB$ is nonnegative, then $M$ is `GR`. -/
theorem isGR_of_supportDominates_mul_right {n : ℕ} {A B M : Matrix (Fin n) (Fin n) ℝ}
    (hM_nn : IsNonneg M) (hMAB : SupportDominates M (A * B))
    (hA : IsGE A) (hB : IsGR B) : IsGR M := by
  refine ⟨isRowAllowable_of_supportDominates hM_nn (isRowAllowable_mul hA.1 hB.1) hMAB,
    fun I J hIJ hI hJ hDisjM ↦ ?_⟩
  obtain ⟨hDisjA, hAI, hAJ, hDisjAB, hCardM⟩ :=
    supportDominates_mul_consequentSet_setup hA.1 hB.1 hMAB hI hJ hDisjM
  exact (hA.2 I J hIJ hI hJ hDisjA).trans_lt
    ((hB.2 _ _ hDisjA hAI hAJ hDisjAB).trans_le hCardM)

/-- **Lemma 2, Part 3**:
Full statement of composition of `GE` and `GR` under $M \succeq AB$ and $M \succeq BA$. -/
theorem lem_support_part3 {n : ℕ} {A B M : Matrix (Fin n) (Fin n) ℝ}
    (hM_nn : IsNonneg M) :
    (SupportDominates M (A * B) →
      (IsGE A → IsGE B → IsGE M) ∧
      (IsGR A → IsGE B → IsGR M) ∧
      (IsGE A → IsGR B → IsGR M)) ∧
    (SupportDominates M (B * A) →
      (IsGE A → IsGE B → IsGE M) ∧
      (IsGR A → IsGE B → IsGR M) ∧
      (IsGE A → IsGR B → IsGR M)) :=
  ⟨fun hMAB ↦
    ⟨isGE_of_supportDominates_mul hM_nn hMAB,
     isGR_of_supportDominates_mul_left hM_nn hMAB,
     isGR_of_supportDominates_mul_right hM_nn hMAB⟩,
   fun hMBA ↦
    ⟨fun hA hB ↦ isGE_of_supportDominates_mul hM_nn hMBA hB hA,
     fun hA hB ↦ isGR_of_supportDominates_mul_right hM_nn hMBA hB hA,
     fun hA hB ↦ isGR_of_supportDominates_mul_left hM_nn hMBA hB hA⟩⟩

/-- Direct product specialization of Lemma 2(3): the product of two `GE` matrices is `GE`. -/
theorem IsGE.mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : IsGE A) (hB : IsGE B) :
    IsGE (A * B) :=
  isGE_of_supportDominates_mul (isNonneg_mul hA.1.1 hB.1.1) (supportDominates_refl _) hA hB

/-- Direct product specialization of Lemma 2(3): the product of two `GR` matrices is `GR`. -/
theorem IsGR.mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : IsGR A) (hB : IsGR B) :
    IsGR (A * B) :=
  isGR_of_supportDominates_mul_left (isNonneg_mul hA.1.1 hB.1.1) (supportDominates_refl _)
    hA (isGE_of_isGR hB)

/-- Every positive power of a `GE` matrix is `GE` (Section III, p. 2, l. 217). -/
theorem IsGE.pow {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsGE A) {k : ℕ} (hk : 1 ≤ k) :
    IsGE (A ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simpa using hA
  | succ m ih =>
    rw [pow_succ]
    exact (ih (Nat.le_add_left 1 m)).mul hA

/-- The classical Sarymsakov class $\mathcal{T}_0$ is a semigroup (Section II, p. 2, l. 139). -/
theorem isMatrixSemigroup_sarymsakovClass (n : ℕ) :
    IsMatrixSemigroup (SarymsakovClass n) := by
  intro P Q hP hQ
  exact ⟨Submonoid.mul_mem _ hP.1 hQ.1, hP.2.mul hQ.2⟩

/-! ### 5. Remark 1 & Lemma 3: Row Normalization and Products of Nonnegative GR Blocks -/

/-- For a row-allowable nonnegative matrix $A$, every row sum $\sum_k A_{ik}$ is strictly positive.
-/
theorem rowSum_pos_of_isRowAllowable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRowAllowable A) (i : Fin n) : 0 < ∑ k : Fin n, A i k := by
  obtain ⟨j, hij⟩ := hA.2 i
  exact Finset.sum_pos' (fun k _ ↦ hA.1 i k) ⟨j, Finset.mem_univ j, hij⟩

/-- **Remark 1**: Row normalization $\widehat{A} =
\mathrm{diag}(A\mathbf{1})^{-1} A$ of a row-allowable square matrix is row-stochastic and has the
exact same support as $A$. -/
theorem rowNormalizeMatrix_mem_rowStochastic_and_support {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsRowAllowable A) :
    rowNormalizeMatrix A ∈ rowStochastic ℝ (Fin n) ∧
      matrixSupport (rowNormalizeMatrix A) = matrixSupport A := by
  constructor
  · rw [mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ div_nonneg (hA.1 i j) (rowSum_pos_of_isRowAllowable hA i).le, fun i ↦ ?_⟩
    simp only [rowNormalizeMatrix_apply, ← Finset.sum_div]
    exact div_self (rowSum_pos_of_isRowAllowable hA i).ne'
  · ext ⟨i, j⟩
    simp only [mem_matrixSupport_iff, rowNormalizeMatrix_apply]
    exact div_pos_iff_of_pos_right (rowSum_pos_of_isRowAllowable hA i)

/-- Every list product of row-allowable square matrices is row-allowable. -/
theorem isRowAllowable_list_prod {r : ℕ}
    {L : List (Matrix (Fin r) (Fin r) ℝ)} (hL : ∀ A ∈ L, IsRowAllowable A) :
    IsRowAllowable L.prod := by
  induction L with
  | nil =>
    refine ⟨fun i j ↦ by by_cases h : i = j <;> simp [h], fun i ↦ ⟨i, by simp⟩⟩
  | cons A T ih =>
    rw [List.prod_cons]
    exact isRowAllowable_mul (hL A List.mem_cons_self)
      (ih fun B hB ↦ hL B (List.mem_cons_of_mem A hB))

private lemma card_union_consequentSet_list_prod_ge {r : ℕ}
    (L : List (Matrix (Fin r) (Fin r) ℝ)) (hL : ∀ A ∈ L, IsGR A)
    (I J : Finset (Fin r)) (hIJ : Disjoint I J) (hI : I.Nonempty) (hJ : J.Nonempty)
    (hDisj : Disjoint (consequentSet L.prod I) (consequentSet L.prod J)) :
    (I ∪ J).card + L.length ≤
      (consequentSet L.prod I ∪ consequentSet L.prod J).card := by
  induction L generalizing I J with
  | nil =>
    have hId : ∀ S : Finset (Fin r), consequentSet (1 : Matrix (Fin r) (Fin r) ℝ) S = S := by
      intro S
      ext x
      simp only [mem_consequentSet_iff, Matrix.one_apply]
      refine ⟨fun ⟨i, hi, hpos⟩ ↦ ?_, fun hx ↦ ⟨x, hx, by simp⟩⟩
      by_cases hix : i = x
      · exact hix ▸ hi
      · simp [hix] at hpos
    simp [hId I, hId J]
  | cons A T ih =>
    have hA : IsGR A := hL A List.mem_cons_self
    have hT_gr : ∀ B ∈ T, IsGR B := fun B hB ↦ hL B (List.mem_cons_of_mem A hB)
    have hT_ra : IsRowAllowable T.prod :=
      isRowAllowable_list_prod fun B hB ↦ (hT_gr B hB).1
    rw [List.prod_cons, consequentSet_mul hA.1.1 hT_ra.1 I,
      consequentSet_mul hA.1.1 hT_ra.1 J] at hDisj ⊢
    have hDisjA : Disjoint (consequentSet A I) (consequentSet A J) := by
      rw [Finset.disjoint_left]
      intro x hxI hxJ
      obtain ⟨y, hy⟩ := hT_ra.2 x
      exact Finset.disjoint_left.mp hDisj
        (mem_consequentSet_iff.mpr ⟨x, hxI, hy⟩)
        (mem_consequentSet_iff.mpr ⟨x, hxJ, hy⟩)
    have hAI : (consequentSet A I).Nonempty := consequentSet_nonempty_of_isRowAllowable hA.1 hI
    have hAJ : (consequentSet A J).Nonempty := consequentSet_nonempty_of_isRowAllowable hA.1 hJ
    have hstepA : (I ∪ J).card + 1 ≤ (consequentSet A I ∪ consequentSet A J).card :=
      hA.2 I J hIJ hI hJ hDisjA
    have hstepT := ih hT_gr (consequentSet A I) (consequentSet A J) hDisjA hAI hAJ hDisj
    simp only [List.length_cons]
    omega

/-- **Lemma 3 (Products of nonnegative GR blocks)**:
Let $A_1, \ldots, A_{r-1}$ be row-allowable nonnegative $r \times r$ matrices with the `GR`
property, where $r \ge 2$. Then $A_1 \cdots A_{r-1}$ is scrambling. -/
theorem lem_normalized {r : ℕ} (hr : 2 ≤ r)
    {L : List (Matrix (Fin r) (Fin r) ℝ)} (hlen : L.length = r - 1)
    (hL : ∀ A ∈ L, IsGR A) :
    IsScrambling L.prod := by
  have hProd_ra : IsRowAllowable L.prod :=
    isRowAllowable_list_prod fun A hA ↦ (hL A hA).1
  refine ⟨hProd_ra, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    obtain ⟨k, hik⟩ := hProd_ra.2 i
    exact ⟨k, hik, hik⟩
  · by_contra hno
    push Not at hno
    have hDisj : Disjoint (consequentSet L.prod {i}) (consequentSet L.prod {j}) := by
      rw [Finset.disjoint_left]
      intro k hkI hkJ
      rw [mem_consequentSet_iff] at hkI hkJ
      obtain ⟨i', hi', hik⟩ := hkI
      obtain ⟨j', hj', hjk⟩ := hkJ
      rw [Finset.mem_singleton] at hi' hj'
      subst hi' hj'
      exact lt_irrefl (0 : ℝ) (lt_of_lt_of_le hjk (hno k hik))
    have hIJ : Disjoint ({i} : Finset (Fin r)) {j} :=
      Finset.disjoint_singleton.mpr hij
    have hcard := card_union_consequentSet_list_prod_ge L hL {i} {j} hIJ
      (Finset.singleton_nonempty i) (Finset.singleton_nonempty j) hDisj
    have hcard_ij : ({i} ∪ {j} : Finset (Fin r)).card = 2 := by
      rw [Finset.card_union_of_disjoint hIJ, Finset.card_singleton, Finset.card_singleton]
    have hcard_le :
        (consequentSet L.prod {i} ∪ consequentSet L.prod {j}).card ≤ r := by
      simpa using Finset.card_le_univ
        (consequentSet L.prod {i} ∪ consequentSet L.prod {j})
    omega

/-- Classical Sarymsakov $(n-1)$-factor theorem (Section II, p. 2, l. 139):
For $n \ge 2$, every product of $n - 1$ Sarymsakov matrices in $\mathcal{T}_0$ is a scrambling
row-stochastic matrix in $\mathcal{S}_{\mathrm{scr}}$. -/
theorem prodSet_sarymsakovClass_subset_scrambling {n : ℕ} (hn : 2 ≤ n) :
    prodSet (SarymsakovClass n) (n - 1) ⊆ ScramblingStochasticClass n := by
  rintro M ⟨L, hlen, hL, rfl⟩
  exact ⟨list_prod_mem_rowStochastic fun A hA ↦ (hL A hA).1,
    lem_normalized hn hlen fun A hA ↦ (hL A hA).2⟩

/-! ### 6. Lemma 4: Compact-Family Estimate and Consensus Convergence -/

private lemma isCompact_prodSet {n : ℕ} {PSet : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hComp : IsCompact PSet) : ∀ h : ℕ, IsCompact (prodSet PSet h)
  | 0 => by
    have heq : prodSet PSet 0 = {1} := by
      ext M
      simp only [mem_prodSet_iff, List.length_eq_zero_iff]
      exact ⟨fun ⟨L, hL, _, hM⟩ ↦ by subst hL; simpa using hM.symm,
        fun hM ↦ ⟨[], rfl, fun _ h ↦ False.elim (List.not_mem_nil h), by simpa using hM.symm⟩⟩
    rw [heq]
    exact isCompact_singleton
  | h + 1 => by
    have heq : prodSet PSet (h + 1) =
        (fun pq : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ pq.1 * pq.2) ''
          (PSet ×ˢ prodSet PSet h) := by
      ext M
      simp only [mem_prodSet_iff, Set.mem_image, Set.mem_prod, Prod.exists]
      constructor
      · rintro ⟨L, hlen, hL, rfl⟩
        cases L with
        | nil => simp at hlen
        | cons A T =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          exact ⟨A, T.prod,
            ⟨hL A List.mem_cons_self, T, hlen, fun B hB ↦ hL B (List.mem_cons_of_mem A hB), rfl⟩,
            List.prod_cons⟩
      · rintro ⟨A, B, ⟨hA, T, hlen, hT, rfl⟩, rfl⟩
        refine ⟨A :: T, by simp [hlen], ?_, List.prod_cons⟩
        intro X hX
        rcases List.mem_cons.mp hX with rfl | hXT
        · exact hA
        · exact hT X hXT
    rw [heq]
    exact (hComp.prod (isCompact_prodSet hComp h)).image
      (continuous_fst.matrix_mul continuous_snd)

private lemma prodSet_nonempty {n : ℕ} {PSet : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hNe : PSet.Nonempty) (h : ℕ) : (prodSet PSet h).Nonempty := by
  obtain ⟨P₀, hP₀⟩ := hNe
  refine ⟨(List.replicate h P₀).prod, List.replicate h P₀, List.length_replicate, ?_, rfl⟩
  intro P hP
  exact (List.eq_of_mem_replicate hP) ▸ hP₀

private lemma continuous_dobrushinCoeff {n : ℕ} [NeZero n] :
    Continuous (dobrushinCoeff : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
  rw [funext dobrushinCoeff_def]
  refine continuous_const.sub (Continuous.finset_inf'_apply Finset.univ_nonempty fun xy _ ↦ ?_)
  have hsum : ∀ s : Finset (Fin n),
      Continuous (fun P : Matrix (Fin n) (Fin n) ℝ ↦ ∑ z ∈ s, min (P xy.1 z) (P xy.2 z)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert z s hzs ih =>
      simp_rw [Finset.sum_insert hzs]
      have h1 : Continuous (fun P : Matrix (Fin n) (Fin n) ℝ ↦ P xy.1 z) :=
        (continuous_apply (A := fun _ ↦ ℝ) z).comp
          (continuous_apply (A := fun _ ↦ Fin n → ℝ) xy.1)
      have h2 : Continuous (fun P : Matrix (Fin n) (Fin n) ℝ ↦ P xy.2 z) :=
        (continuous_apply (A := fun _ ↦ ℝ) z).comp
          (continuous_apply (A := fun _ ↦ Fin n → ℝ) xy.2)
      exact (h1.min h2).add ih
  exact hsum Finset.univ

/-- Attainment of the maximum in Equation (9): on a nonempty compact family
$\mathcal{P} \subseteq \mathcal{S}_n$, $\theta_{\mathcal{P}, h}$ is attained by an $h$-factor
product in $\mathcal{P}^h$. -/
theorem exists_mem_prodSet_dobrushinCoeff_eq {n : ℕ} [NeZero n]
    {PSet : Set (Matrix (Fin n) (Fin n) ℝ)} (hComp : IsCompact PSet) (hNe : PSet.Nonempty)
    (h : ℕ) :
    ∃ M ∈ prodSet PSet h, dobrushinCoeff M = compactContractionCoeff PSet h := by
  have hK : IsCompact (dobrushinCoeff '' prodSet PSet h) :=
    (isCompact_prodSet hComp h).image continuous_dobrushinCoeff
  have hKNe : (dobrushinCoeff '' prodSet PSet h).Nonempty :=
    (prodSet_nonempty hNe h).image dobrushinCoeff
  have hmem : sSup (dobrushinCoeff '' prodSet PSet h) ∈ dobrushinCoeff '' prodSet PSet h :=
    hK.sSup_mem hKNe
  simpa [compactContractionCoeff_def] using hmem

/-- Every $h$-factor product from $\mathcal{P}$ has Dobrushin coefficient at most
$\theta_{\mathcal{P}, h}$. -/
theorem dobrushinCoeff_le_compactContractionCoeff {n : ℕ} [NeZero n]
    {PSet : Set (Matrix (Fin n) (Fin n) ℝ)} (hComp : IsCompact PSet) {h : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ prodSet PSet h) :
    dobrushinCoeff M ≤ compactContractionCoeff PSet h := by
  rw [compactContractionCoeff_def]
  exact le_csSup ((isCompact_prodSet hComp h).image continuous_dobrushinCoeff).bddAbove
    ⟨M, hM, rfl⟩

/-- Nonnegativity of $\theta_{\mathcal{P}, h}$ for a nonempty compact family
$\mathcal{P} \subseteq \mathcal{S}_n$. -/
theorem compactContractionCoeff_nonneg {n : ℕ} [NeZero n]
    {PSet : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hStoch : PSet ⊆ (rowStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)))
    (hComp : IsCompact PSet) (hNe : PSet.Nonempty) (h : ℕ) :
    0 ≤ compactContractionCoeff PSet h := by
  obtain ⟨M, ⟨L, _, hL, rfl⟩, hM⟩ := exists_mem_prodSet_dobrushinCoeff_eq hComp hNe h
  rw [← hM]
  exact dobrushinCoeff_nonneg (list_prod_mem_rowStochastic fun A hA ↦ hStoch (hL A hA))

/-- **Lemma 4 (Compact-family estimate)**:
Suppose every product of $h \ge 1$ matrices from $\mathcal{C} \subseteq \mathcal{S}_n$ is
scrambling. Then for every nonempty compact $\mathcal{P} \subseteq \mathcal{C}$:
1. $\theta_{\mathcal{P}, h} < 1$;
2. Every switching sequence $P(k) \in \mathcal{P}$ satisfies
   $\delta(P(k-1)\cdots P(0)) \le \theta_{\mathcal{P}, h}^{\lfloor k/h \rfloor}$;
3. Every state trajectory $x(k+1) = P(k)x(k)$ satisfies
   $\Delta(x(k)) \le \theta_{\mathcal{P}, h}^{\lfloor k/h \rfloor} \Delta(x(0))$. -/
theorem lem_compact {n : ℕ} [NeZero n]
    {C PSet : Set (Matrix (Fin n) (Fin n) ℝ)} {h : ℕ} (hh : 1 ≤ h)
    (hC : C ⊆ (rowStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)))
    (hScr : prodSet C h ⊆ ScramblingStochasticClass n)
    (hPC : PSet ⊆ C) (hComp : IsCompact PSet) (hNe : PSet.Nonempty) :
    compactContractionCoeff PSet h < 1 ∧
      (∀ (P : ℕ → Matrix (Fin n) (Fin n) ℝ), (∀ k, P k ∈ PSet) →
        ∀ k : ℕ,
          dobrushinCoeff (backwardProd P k) ≤ compactContractionCoeff PSet h ^ (k / h) ∧
            ∀ x₀ : Fin n → ℝ,
              spanSeminorm (stateTrajectory P x₀ k) ≤
                compactContractionCoeff PSet h ^ (k / h) * spanSeminorm x₀) := by
  have hPStoch : PSet ⊆ (rowStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) :=
    hPC.trans hC
  have hθ_nn : 0 ≤ compactContractionCoeff PSet h :=
    compactContractionCoeff_nonneg hPStoch hComp hNe h
  have hprod_mono : prodSet PSet h ⊆ prodSet C h := by
    rintro M ⟨L, hlen, hL, rfl⟩
    exact ⟨L, hlen, fun A hA ↦ hPC (hL A hA), rfl⟩
  have hθ_lt : compactContractionCoeff PSet h < 1 := by
    obtain ⟨M, hM, hMeq⟩ := exists_mem_prodSet_dobrushinCoeff_eq hComp hNe h
    have hMscr := hScr (hprod_mono hM)
    rw [← hMeq]
    exact (lem_dobrushin_isScrambling_iff hMscr.1).mp hMscr.2
  refine ⟨hθ_lt, fun P hP ↦ ?_⟩
  have hBlock : ∀ (m : ℕ) (P' : ℕ → Matrix (Fin n) (Fin n) ℝ),
      (∀ t, P' t ∈ PSet) → backwardProd P' m ∈ prodSet PSet m ∧
        backwardProd P' m ∈ rowStochastic ℝ (Fin n) := by
    intro m
    induction m with
    | zero =>
      intro P' _
      refine ⟨⟨[], rfl, fun _ h ↦ False.elim (List.not_mem_nil h), rfl⟩, Submonoid.one_mem _⟩
    | succ m ih =>
      intro P' hP'
      obtain ⟨⟨L, hlen, hL, hprod⟩, hstoch⟩ := ih P' hP'
      rw [backwardProd_succ]
      refine ⟨⟨P' m :: L, by simp [hlen], ?_, by rw [List.prod_cons, hprod]⟩,
        Submonoid.mul_mem _ (hPStoch (hP' m)) hstoch⟩
      intro A hA
      rcases List.mem_cons.mp hA with rfl | hAL
      · exact hP' m
      · exact hL A hAL
  have hSplit : ∀ (P' : ℕ → Matrix (Fin n) (Fin n) ℝ) (a b : ℕ),
      backwardProd P' (a + b) = backwardProd (fun t ↦ P' (a + t)) b * backwardProd P' a := by
    intro P' a b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.add_succ, backwardProd_succ, ih, backwardProd_succ, Matrix.mul_assoc]
  have hrate : ∀ k : ℕ,
      dobrushinCoeff (backwardProd P k) ≤ compactContractionCoeff PSet h ^ (k / h) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk : k < h
      · rw [Nat.div_eq_of_lt hk, pow_zero]
        exact dobrushinCoeff_le_one (backwardProd_mem_rowStochastic (fun t ↦ hPStoch (hP t)) k)
      · have hk_le : h ≤ k := Nat.le_of_not_lt hk
        have hk_lt : k - h < k := Nat.sub_lt (Nat.lt_of_lt_of_le hh hk_le) hh
        have hdiv_eq : k / h = (k - h) / h + 1 :=
          calc k / h = (k - h + 1 * h) / h := by rw [one_mul, Nat.sub_add_cancel hk_le]
            _ = (k - h) / h + 1 := Nat.add_mul_div_right (k - h) 1 hh
        have hTop := hBlock h (fun t ↦ P ((k - h) + t)) (fun _ ↦ hP _)
        have hBot := hBlock (k - h) P hP
        calc dobrushinCoeff (backwardProd P k)
            = dobrushinCoeff
                (backwardProd (fun t ↦ P ((k - h) + t)) h * backwardProd P (k - h)) := by
              rw [← hSplit P (k - h) h, Nat.sub_add_cancel hk_le]
          _ ≤ dobrushinCoeff (backwardProd (fun t ↦ P ((k - h) + t)) h) *
                dobrushinCoeff (backwardProd P (k - h)) :=
              lem_dobrushin_submultiplicative hTop.2 hBot.2
          _ ≤ compactContractionCoeff PSet h * compactContractionCoeff PSet h ^ ((k - h) / h) :=
              mul_le_mul (dobrushinCoeff_le_compactContractionCoeff hComp hTop.1)
                (ih (k - h) hk_lt) (dobrushinCoeff_nonneg hBot.2) hθ_nn
          _ = compactContractionCoeff PSet h ^ ((k - h) / h + 1) := by rw [pow_succ']
          _ = compactContractionCoeff PSet h ^ (k / h) := by rw [hdiv_eq]
  intro k
  refine ⟨hrate k, fun x₀ ↦ ?_⟩
  rw [stateTrajectory_def]
  exact (lem_dobrushin_disagreement_le (backwardProd_mem_rowStochastic
    (fun t ↦ hPStoch (hP t)) k) x₀).trans
    (mul_le_mul_of_nonneg_right (hrate k) (spanSeminorm_nonneg x₀))

/-- Corollary of **Lemma 4**: If every product of $h \ge 1$ matrices from
$\mathcal{C} \subseteq \mathcal{S}_n$ is scrambling, then every compact subset
$\mathcal{P} \subseteq \mathcal{C}$ is a consensus set. -/
theorem isConsensusSet_of_isCompact_of_prodSet_scrambling {n : ℕ} [NeZero n]
    {C PSet : Set (Matrix (Fin n) (Fin n) ℝ)} {h : ℕ} (hh : 1 ≤ h)
    (hC : C ⊆ (rowStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)))
    (hScr : prodSet C h ⊆ ScramblingStochasticClass n)
    (hPC : PSet ⊆ C) (hComp : IsCompact PSet) :
    IsConsensusSet PSet := by
  refine ⟨hPC.trans hC, fun P hP x₀ ↦ ?_⟩
  have hNe : PSet.Nonempty := ⟨P 0, hP 0⟩
  obtain ⟨hθ_lt, hrate⟩ := lem_compact hh hC hScr hPC hComp hNe
  have hθ_nn : 0 ≤ compactContractionCoeff PSet h :=
    compactContractionCoeff_nonneg (hPC.trans hC) hComp hNe h
  have hdiv : Tendsto (fun k : ℕ ↦ k / h) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦
      ⟨b * h, fun k hk ↦ (Nat.le_div_iff_mul_le (by omega)).mpr hk⟩
  have hδ : Tendsto (fun k : ℕ ↦ dobrushinCoeff (backwardProd P k)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nn hθ_lt).comp hdiv)
      (fun k ↦ dobrushinCoeff_nonneg
        (backwardProd_mem_rowStochastic (fun t ↦ hC (hPC (hP t))) k))
      (fun k ↦ (hrate P hP k).1)
  exact exists_tendsto_stateTrajectory_of_tendsto_dobrushinCoeff_zero
    (fun t ↦ hC (hPC (hP t))) hδ x₀

/-! ### 7. Block Multiplication Identities and Fixed-Core Scrambling / SIA Foundation -/

private def finBlockSplitEquiv {n r : ℕ} (hr : r ≤ n) : Fin r ⊕ Fin (n - r) ≃ Fin n where
  toFun s := match s with
    | Sum.inl k => ⟨k.1, Nat.lt_of_lt_of_le k.2 hr⟩
    | Sum.inr k => ⟨r + k.1, by omega⟩
  invFun k := if h : k.1 < r then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - r, by omega⟩
  left_inv s := by
    rcases s with k | k
    · simp [k.2]
    · dsimp
      split_ifs with h
      · omega
      · congr 1; ext; simp
  right_inv k := by
    by_cases h : k.1 < r
    · simp [h]
    · ext; simp [h]; omega

/-- Block multiplication formula for the leading principal $r \times r$ block:
$(PQ)_{11} = P_{11} Q_{11} + P_{12} Q_{21}$ (Equation (20)). -/
theorem leadingBlock_mul {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (hr : r ≤ n) :
    leadingBlock (P * Q) r hr =
      leadingBlock P r hr * leadingBlock Q r hr +
        upperRightBlock P r hr * lowerLeftBlock Q r hr := by
  ext i j
  simp only [leadingBlock_apply, Matrix.add_apply, Matrix.mul_apply,
    upperRightBlock_apply, lowerLeftBlock_apply]
  rw [← (finBlockSplitEquiv hr).sum_comp, Fintype.sum_sum_type]
  rfl

/-- Block multiplication formula for the lower-left $(n - r) \times r$ block:
$(PQ)_{21} = P_{21} Q_{11} + P_{22} Q_{21}$ (Equation (21), and
Equation (39)). -/
theorem lowerLeftBlock_mul {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (hr : r ≤ n) :
    lowerLeftBlock (P * Q) r hr =
      lowerLeftBlock P r hr * leadingBlock Q r hr +
        lowerRightBlock P r hr * lowerLeftBlock Q r hr := by
  ext i j
  simp only [lowerLeftBlock_apply, Matrix.add_apply, Matrix.mul_apply,
    leadingBlock_apply, lowerRightBlock_apply]
  rw [← (finBlockSplitEquiv hr).sum_comp, Fintype.sum_sum_type]
  rfl

/-- For nonnegative $n \times n$ matrices $P$ and $Q$, the leading block of $PQ$ support-dominates
the product of their leading blocks: $(PQ)_{11} \succeq P_{11} Q_{11}$
(Equation (20)). -/
theorem supportDominates_leadingBlock_mul {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsNonneg P) (hQ : IsNonneg Q) (r : ℕ) (hr : r ≤ n) :
    SupportDominates (leadingBlock (P * Q) r hr)
      (leadingBlock P r hr * leadingBlock Q r hr) := by
  rw [leadingBlock_mul]
  exact supportDominates_add_left
    (isNonneg_mul (fun _ _ ↦ hP _ _) (fun _ _ ↦ hQ _ _))

/-- For any list $L$ of nonnegative $n \times n$ matrices, the leading $r \times r$ block of
`L.prod` support-dominates the product of the leading $r \times r$ blocks. -/
theorem supportDominates_leadingBlock_list_prod {n : ℕ}
    {L : List (Matrix (Fin n) (Fin n) ℝ)} (hL : ∀ P ∈ L, IsNonneg P)
    (r : ℕ) (hr : r ≤ n) :
    SupportDominates (leadingBlock L.prod r hr)
      (L.map fun P ↦ leadingBlock P r hr).prod := by
  induction L with
  | nil =>
    simp only [List.prod_nil, List.map_nil, supportDominates_iff]
    intro i j hij
    by_cases h : i = j
    · subst h; simp [leadingBlock_apply]
    · simp [h] at hij
  | cons P T ih =>
    have hP : IsNonneg P := hL P List.mem_cons_self
    have hT : ∀ Q ∈ T, IsNonneg Q := fun Q hQ ↦ hL Q (List.mem_cons_of_mem P hQ)
    have hT_nn : IsNonneg T.prod := isNonneg_list_prod hT
    have hMap_nn : IsNonneg (T.map fun Q ↦ leadingBlock Q r hr).prod := by
      refine isNonneg_list_prod ?_
      intro A hA
      obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hA
      exact fun _ _ ↦ hT Q hQ _ _
    rw [List.prod_cons, List.map_cons, List.prod_cons]
    exact supportDominates_trans (supportDominates_leadingBlock_mul hP hT_nn r hr)
      (supportDominates_mul (fun _ _ ↦ hP _ _) (fun _ _ ↦ hP _ _)
        (fun _ _ ↦ hT_nn _ _) hMap_nn (supportDominates_refl _) (ih hT))

/-- At full order $r = n \ge 1$, $\mathcal{T}_{\mathrm{B}}(n) = \mathcal{T}_0$
(Definition 1, p. 3). -/
theorem fixedCoreBlockClass_self {n : ℕ} (hn : 1 ≤ n) :
    fixedCoreBlockClass n n = SarymsakovClass n := by
  ext P
  rw [mem_fixedCoreBlockClass_iff hn le_rfl, mem_sarymsakovClass_iff]
  have hlead : leadingBlock P n le_rfl = P := by ext i j; rfl
  have hlow : IsRowAllowable (lowerLeftBlock P n le_rfl) :=
    ⟨fun i ↦ Fin.elim0 (Nat.sub_self n ▸ i), fun i ↦ Fin.elim0 (Nat.sub_self n ▸ i)⟩
  exact ⟨fun h ↦ ⟨h.1, hlead ▸ h.2.1⟩, fun h ↦ ⟨h.1, hlead.symm ▸ h.2, hlow⟩⟩

/-- For every $P \in \mathcal{T}_{\mathrm{B}}(r)$ ($1 \le r \le n$), every row $i \in \mathcal{N}$
has a strictly positive entry in some core column $a \in \{1, \ldots, r\}$
(Proof of Theorem 3, p. 3, l. 341). -/
theorem exists_core_col_pos_of_mem_fixedCoreBlockClass {n r : ℕ}
    (hr1 : 1 ≤ r) (hrn : r ≤ n) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ fixedCoreBlockClass n r) (i : Fin n) :
    ∃ a : Fin r, 0 < P i ⟨a.1, Nat.lt_of_lt_of_le a.2 hrn⟩ := by
  rw [mem_fixedCoreBlockClass_iff hr1 hrn] at hP
  by_cases hi : i.1 < r
  · obtain ⟨a, ha⟩ := hP.2.1.1.2 ⟨i.1, hi⟩
    exact ⟨a, by simpa [leadingBlock_apply] using ha⟩
  · obtain ⟨a, ha⟩ := hP.2.2.2 ⟨i.1 - r, by omega⟩
    have hidx : (⟨r + (i.1 - r), by omega⟩ : Fin n) = i := by ext; simp; omega
    exact ⟨a, by simpa [lowerLeftBlock_apply, hidx] using ha⟩

/-- Upper-bound part of **Theorem 3**:
For $n \ge 2$ and $1 \le r \le n$, every product of $h_{n, r} = \min\{r, n - 1\}$ matrices from
$\mathcal{T}_{\mathrm{B}}(r)$ is a scrambling row-stochastic matrix in
$\mathcal{S}_{\mathrm{scr}}$. -/
theorem prodSet_fixedCoreBlockClass_subset_scrambling {n r : ℕ}
    (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    prodSet (fixedCoreBlockClass n r) (fixedCoreHorizon n r) ⊆
      ScramblingStochasticClass n := by
  have : NeZero n := ⟨by omega⟩
  by_cases hrlt : r < n
  · have hmin : fixedCoreHorizon n r = r := Nat.min_eq_left (by omega)
    rw [hmin]
    rintro M ⟨L, hlen, hL, rfl⟩
    have hStoch : L.prod ∈ rowStochastic ℝ (Fin n) :=
      list_prod_mem_rowStochastic fun A hA ↦
        ((mem_fixedCoreBlockClass_iff hr1 hrn).mp (hL A hA)).1
    refine ⟨hStoch, isRowAllowable_of_mem_rowStochastic hStoch, ?_⟩
    cases L with
    | nil => simp at hlen; omega
    | cons P₁ T =>
      simp only [List.length_cons] at hlen
      have hP₁ : P₁ ∈ fixedCoreBlockClass n r := hL P₁ List.mem_cons_self
      have hT : ∀ Q ∈ T, Q ∈ fixedCoreBlockClass n r :=
        fun Q hQ ↦ hL Q (List.mem_cons_of_mem P₁ hQ)
      rcases eq_or_lt_of_le hr1 with rfl | hr2
      · have hTnil : T = [] := List.length_eq_zero_iff.mp (by omega)
        subst hTnil
        simp only [List.prod_cons, List.prod_nil, Matrix.mul_one]
        intro i j
        obtain ⟨a, ha⟩ := exists_core_col_pos_of_mem_fixedCoreBlockClass le_rfl hrn hP₁ i
        obtain ⟨b, hb⟩ := exists_core_col_pos_of_mem_fixedCoreBlockClass le_rfl hrn hP₁ j
        have ha0 : a = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
        have hb0 : b = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
        subst ha0 hb0
        exact ⟨⟨0, hrn⟩, ha, hb⟩
      · have hB_scr : IsScrambling (T.map fun Q ↦ leadingBlock Q r hrn).prod := by
          refine lem_normalized hr2 (by simp; omega) ?_
          intro A hA
          obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hA
          exact ((mem_fixedCoreBlockClass_iff hr1 hrn).mp (hT Q hQ)).2.1
        have hT_stoch : T.prod ∈ rowStochastic ℝ (Fin n) :=
          list_prod_mem_rowStochastic fun A hA ↦
            ((mem_fixedCoreBlockClass_iff hr1 hrn).mp (hT A hA)).1
        have hDom : SupportDominates (leadingBlock T.prod r hrn)
            (T.map fun Q ↦ leadingBlock Q r hrn).prod :=
          supportDominates_leadingBlock_list_prod
            (fun Q hQ ↦ isNonneg_of_mem_rowStochastic
              ((mem_fixedCoreBlockClass_iff hr1 hrn).mp (hT Q hQ)).1) r hrn
        intro i j
        obtain ⟨ai, hai⟩ := exists_core_col_pos_of_mem_fixedCoreBlockClass hr1 hrn hP₁ i
        obtain ⟨aj, haj⟩ := exists_core_col_pos_of_mem_fixedCoreBlockClass hr1 hrn hP₁ j
        obtain ⟨k, hki, hkj⟩ := hB_scr.2 ai aj
        have hTki : 0 < T.prod ⟨ai.1, Nat.lt_of_lt_of_le ai.2 hrn⟩
            ⟨k.1, Nat.lt_of_lt_of_le k.2 hrn⟩ :=
          supportDominates_iff.mp hDom ai k hki
        have hTkj : 0 < T.prod ⟨aj.1, Nat.lt_of_lt_of_le aj.2 hrn⟩
            ⟨k.1, Nat.lt_of_lt_of_le k.2 hrn⟩ :=
          supportDominates_iff.mp hDom aj k hkj
        have hP₁_nn : IsNonneg P₁ :=
          isNonneg_of_mem_rowStochastic ((mem_fixedCoreBlockClass_iff hr1 hrn).mp hP₁).1
        have hT_nn : IsNonneg T.prod := isNonneg_of_mem_rowStochastic hT_stoch
        rw [List.prod_cons]
        refine ⟨⟨k.1, Nat.lt_of_lt_of_le k.2 hrn⟩,
          (mul_pos_iff_of_isNonneg hP₁_nn hT_nn _ _).mpr ⟨_, hai, hTki⟩,
          (mul_pos_iff_of_isNonneg hP₁_nn hT_nn _ _).mpr ⟨_, haj, hTkj⟩⟩
  · have hr_eq : r = n := by omega
    subst hr_eq
    have hmin : fixedCoreHorizon r r = r - 1 := Nat.min_eq_right (by omega)
    rw [hmin, fixedCoreBlockClass_self hr1]
    exact prodSet_sarymsakovClass_subset_scrambling hn

/-- **Lemma 5**: Every matrix in $\mathcal{T}_{\mathrm{B}}(r)$ is SIA. -/
theorem isSIA_of_mem_fixedCoreBlockClass {n r : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ fixedCoreBlockClass n r) :
    IsSIA P := by
  have ⟨hPstoch, ⟨hr1, hrn⟩, _, _⟩ := hP
  have : NeZero n := ⟨by omega⟩
  rw [isSIA_iff_exists_pow_isScrambling hPstoch]
  rcases eq_or_lt_of_le (by omega : 1 ≤ n) with rfl | hn2
  · refine ⟨1, le_rfl, isRowAllowable_of_mem_rowStochastic (by simpa using hPstoch), ?_⟩
    intro i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hi hj
    have h1 : P 0 0 = 1 := by
      simpa using sum_row_of_mem_rowStochastic hPstoch 0
    have hpow : (P ^ 1) 0 0 = 1 := by simp [h1]
    exact ⟨0, by linarith, by linarith⟩
  · have hh1 : 1 ≤ fixedCoreHorizon n r := by
      simp only [fixedCoreHorizon_apply, le_min_iff]
      omega
    have hmem : P ^ fixedCoreHorizon n r ∈
        prodSet (fixedCoreBlockClass n r) (fixedCoreHorizon n r) := by
      refine ⟨List.replicate (fixedCoreHorizon n r) P, List.length_replicate, ?_,
        List.prod_replicate (fixedCoreHorizon n r) P⟩
      intro Q hQ
      exact (List.eq_of_mem_replicate hQ) ▸ hP
    exact ⟨fixedCoreHorizon n r, hh1,
      (prodSet_fixedCoreBlockClass_subset_scrambling hn2 hr1 hrn hmem).2⟩

end Papers.arxiv_2609_05050
