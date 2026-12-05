module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Malavolta, Harold Nieuwboer, Akshay
   Ramachandran, Michael Walter, "Robustness of Hidden-Variable Theories and Matrix Scaling",
   arXiv:2609.14519 (v1), https://arxiv.org/abs/2609.14519v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14519.Defs

/-!
# Limitations on Axioms of Hidden-Variable Theories

This module formalizes the impossibility results and discontinuity phenomenon for hidden-variable
theories from Malavolta, Nieuwboer, Ramachandran, and Walter, *Robustness of Hidden-Variable
Theories and Matrix Scaling* (`arXiv:2609.14519v1`):

1. **Incompatibility of indifference and distributional commutativity**:
   `not_indifferent_and_distributionalCommutative` shows that no hidden-variable theory satisfies
   both indifference and distributional commutativity, proved via a two-qubit entangled state in
   dimension $N = 4$ under local Hadamard gates $H \otimes I_2$ and $I_2 \otimes H$.
2. **Incompatibility of indifference and product commutativity**:
   `not_indifferent_and_productCommutative` shows that no hidden-variable theory satisfies both
   indifference and product commutativity, proved via two distinct tensor product factorizations
   $\mathbb{C}^{12} = \mathbb{C}^2 \otimes \mathbb{C}^6$ and
   $\mathbb{C}^{12} = \mathbb{C}^3 \otimes \mathbb{C}^4$ of the state
   $|\psi\rangle = \frac{1}{2}(|0\rangle + |1\rangle + |2\rangle - |3\rangle)$.
3. **Incompatibility of indifference and decomposition invariance**:
   `not_indifferent_and_decompositionInvariant` shows that no hidden-variable theory satisfies both
   indifference and decomposition invariance, proved in dimension $N = 3$ using $U = H \oplus 1$
   and the mixed states
   $\rho_\pm = \frac{1}{2}|\pm\rangle\langle\pm| + \frac{1}{2}|2\rangle\langle 2|$.
4. **Incompatibility of indifference, robustness, and decomposition invariance**:
   `not_indifferent_robust_and_decompositionInvariant` follows as an immediate corollary of
   `not_indifferent_and_decompositionInvariant`.
5. **Discontinuity of indifferent transition maps**:
   `exists_unitary_not_continuousOn_trans_of_isIndifferent` shows that for every indifferent
   hidden-variable theory $S$, the map $\rho \mapsto S(\rho, H \oplus 1)$ is discontinuous on the
   set of $3 \times 3$ density matrices via convex mixtures
   $\rho_\pm(\delta) = \delta |\pm\rangle\langle\pm| + (1 - \delta)|2\rangle\langle 2|$ as
   $\delta \to 0$.

## Main declarations

- `Papers.arxiv_2609_14519.not_indifferent_and_distributionalCommutative`
- `Papers.arxiv_2609_14519.not_indifferent_and_productCommutative`
- `Papers.arxiv_2609_14519.not_indifferent_and_decompositionInvariant`
- `Papers.arxiv_2609_14519.not_indifferent_robust_and_decompositionInvariant`
- `Papers.arxiv_2609_14519.exists_unitary_not_continuousOn_trans_of_isIndifferent`

## Source correspondence

- `draft.tex` (`arXiv:2609.14519v1`):
  - `\label{thm:scott a}`: `not_indifferent_and_distributionalCommutative`
  - `\label{thm:productcom}`, `\label{sec:limitations}`:
    `not_indifferent_and_productCommutative`
  - `\label{thm:decompinvcom}`, `\label{sec:limitations}`:
    `not_indifferent_and_decompositionInvariant`
  - `\label{thm:scott b}`: `not_indifferent_robust_and_decompositionInvariant`
  - `\label{sec:limitations}`: `exists_unitary_not_continuousOn_trans_of_isIndifferent`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_14519

open Finset Matrix
open scoped BigOperators Kronecker ComplexOrder

section QuantumGates

/-- Real normalization constant $1 / \sqrt{2}$ for the Hadamard gate. -/
private noncomputable def invSqrt2 : ℝ :=
  (Real.sqrt 2)⁻¹

private lemma invSqrt2_pos : 0 < invSqrt2 := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
private lemma invSqrt2_sq : invSqrt2 * invSqrt2 = 1 / 2 := by
  rw [invSqrt2, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
private lemma invSqrt2_complex_sq : ((invSqrt2 : ℂ) * (invSqrt2 : ℂ)) = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_mul, invSqrt2_sq]; push_cast; norm_num

/-- The $2 \times 2$ Hadamard gate $H = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & 1 \\ 1 & -1
\end{pmatrix}$. -/
private noncomputable def hadamard2 : Matrix (Fin 2) (Fin 2) ℂ
  | 0, 0 => (invSqrt2 : ℂ)
  | 0, 1 => (invSqrt2 : ℂ)
  | 1, 0 => (invSqrt2 : ℂ)
  | 1, 1 => -(invSqrt2 : ℂ)

private lemma hadamard2_mem_unitaryGroup : hadamard2 ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext j i
  fin_cases j <;> fin_cases i <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hadamard2, invSqrt2_complex_sq] <;>
    ring

private lemma hadamard2_isBlock_univ : IsBlock hadamard2 {0, 1} {0, 1} :=
  ⟨by simp, by simp, fun i j ↦ ⟨fun _ hj ↦ by fin_cases j <;> simp at hj,
    fun hi _ ↦ by fin_cases i <;> simp at hi⟩⟩

/-- The $3 \times 3$ unitary $H \oplus 1 = \mathrm{diag}(H, 1)$. -/
private noncomputable def hadamardPlusOne : Matrix (Fin 3) (Fin 3) ℂ
  | 0, 0 => (invSqrt2 : ℂ)
  | 0, 1 => (invSqrt2 : ℂ)
  | 1, 0 => (invSqrt2 : ℂ)
  | 1, 1 => -(invSqrt2 : ℂ)
  | 2, 2 => 1
  | _, _ => 0

private lemma hadamardPlusOne_mem_unitaryGroup :
    hadamardPlusOne ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext j i
  fin_cases j <;> fin_cases i <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, hadamardPlusOne, invSqrt2_complex_sq] <;>
    ring

end QuantumGates

section PureStateAndBlockHelpers

private lemma matrix_mul_pureState_mul_conjTranspose {N : ℕ}
    (U : Matrix (Fin N) (Fin N) ℂ) (ψ : Fin N → ℂ) :
    U * pureState ψ * Uᴴ = pureState (U.mulVec ψ) := by
  ext j i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureState_apply,
    Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma bornMarginal_pureState {N : ℕ} (ψ : Fin N → ℂ) (j : Fin N) :
    bornMarginal (pureState ψ) j = Complex.normSq (ψ j) := by
  rw [bornMarginal_apply, pureState_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

private lemma kronProd_one_left_apply {A B : ℕ} (M : Matrix (Fin B) (Fin B) ℂ)
    (j i : Fin (A * B)) :
    kronProd (1 : Matrix (Fin A) (Fin A) ℂ) M j i =
      if ((finProdFinEquiv (m := A) (n := B)).symm j).1 =
          ((finProdFinEquiv (m := A) (n := B)).symm i).1 then
        M ((finProdFinEquiv (m := A) (n := B)).symm j).2
          ((finProdFinEquiv (m := A) (n := B)).symm i).2
      else 0 := by
  simp [kronProd_apply, Matrix.one_apply]

private lemma kronProd_one_right_apply {A B : ℕ} (M : Matrix (Fin A) (Fin A) ℂ)
    (j i : Fin (A * B)) :
    kronProd M (1 : Matrix (Fin B) (Fin B) ℂ) j i =
      if ((finProdFinEquiv (m := A) (n := B)).symm j).2 =
          ((finProdFinEquiv (m := A) (n := B)).symm i).2 then
        M ((finProdFinEquiv (m := A) (n := B)).symm j).1
          ((finProdFinEquiv (m := A) (n := B)).symm i).1
      else 0 := by
  simp [kronProd_apply, Matrix.one_apply]

private lemma kronProd_one_left_mulVec {A B : ℕ} (M : Matrix (Fin B) (Fin B) ℂ)
    (w : Fin (A * B) → ℂ) (a : Fin A) (b : Fin B) :
    (kronProd (1 : Matrix (Fin A) (Fin A) ℂ) M).mulVec w (finProdFinEquiv (a, b)) =
      ∑ d : Fin B, M b d * w (finProdFinEquiv (a, d)) := by
  simp only [Matrix.mulVec, dotProduct, kronProd_apply, Matrix.one_apply, Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp (finProdFinEquiv (m := A) (n := B)), Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, ite_mul, one_mul, zero_mul]
  simp

private lemma kronProd_one_right_mulVec {A B : ℕ} (M : Matrix (Fin A) (Fin A) ℂ)
    (w : Fin (A * B) → ℂ) (a : Fin A) (b : Fin B) :
    (kronProd M (1 : Matrix (Fin B) (Fin B) ℂ)).mulVec w (finProdFinEquiv (a, b)) =
      ∑ c : Fin A, M a c * w (finProdFinEquiv (c, b)) := by
  simp only [Matrix.mulVec, dotProduct, kronProd_apply, Matrix.one_apply, Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp (finProdFinEquiv (m := A) (n := B)), Fintype.sum_prod_type,
    Finset.sum_comm]
  simp only [Equiv.symm_apply_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  simp

private lemma isBlock_kronProd_one_left {A B : ℕ} (M : Matrix (Fin B) (Fin B) ℂ)
    (a : Fin A) (I : Finset (Fin (A * B))) (hI : I.Nonempty)
    (hchar : ∀ k : Fin (A * B), k ∈ I ↔ ((finProdFinEquiv (m := A) (n := B)).symm k).1 = a) :
    IsBlock (kronProd (1 : Matrix (Fin A) (Fin A) ℂ) M) I I := by
  refine ⟨hI, hI, fun i j ↦ ⟨fun hi hj ↦ ?_, fun hi hj ↦ ?_⟩⟩
  · rw [kronProd_one_left_apply (A := A) (B := B)]
    split_ifs with heq
    · have hi' := (hchar i).mp hi; rw [← heq] at hi'; exact False.elim (hj ((hchar j).mpr hi'))
    · rfl
  · rw [kronProd_one_left_apply (A := A) (B := B)]
    split_ifs with heq
    · have hj' := (hchar j).mp hj; rw [heq] at hj'; exact False.elim (hi ((hchar i).mpr hj'))
    · rfl

private lemma isBlock_kronProd_one_right {A B : ℕ} (M : Matrix (Fin A) (Fin A) ℂ)
    {I_A J_A : Finset (Fin A)} (hblk : IsBlock M I_A J_A) (b : Fin B)
    (I J : Finset (Fin (A * B))) (hI : I.Nonempty) (hJ : J.Nonempty)
    (hcharI : ∀ k : Fin (A * B), k ∈ I ↔
      ((finProdFinEquiv (m := A) (n := B)).symm k).1 ∈ I_A ∧
        ((finProdFinEquiv (m := A) (n := B)).symm k).2 = b)
    (hcharJ : ∀ k : Fin (A * B), k ∈ J ↔
      ((finProdFinEquiv (m := A) (n := B)).symm k).1 ∈ J_A ∧
        ((finProdFinEquiv (m := A) (n := B)).symm k).2 = b) :
    IsBlock (kronProd M (1 : Matrix (Fin B) (Fin B) ℂ)) I J := by
  refine ⟨hI, hJ, fun i j ↦ ⟨fun hi hj ↦ ?_, fun hi hj ↦ ?_⟩⟩
  · rw [kronProd_one_right_apply]
    split_ifs with h2
    · obtain ⟨hi1, hib⟩ := (hcharI i).mp hi
      have hj1 : ((finProdFinEquiv (m := A) (n := B)).symm j).1 ∉ J_A := fun h ↦
        hj ((hcharJ j).mpr ⟨h, h2.trans hib⟩)
      exact (hblk.2.2 _ _).1 hi1 hj1
    · rfl
  · rw [kronProd_one_right_apply]
    split_ifs with h2
    · obtain ⟨hj1, hjb⟩ := (hcharJ j).mp hj
      have hi1 : ((finProdFinEquiv (m := A) (n := B)).symm i).1 ∉ I_A := fun h ↦
        hi ((hcharI i).mpr ⟨h, h2.symm.trans hjb⟩)
      exact (hblk.2.2 _ _).2 hi1 hj1
    · rfl

private lemma matrix_mul_apply_of_col_support_pair {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) ℝ) (j i k₀ k₁ : Fin N) (hk : k₀ ≠ k₁)
    (hsupp : ∀ k : Fin N, k ∉ ({k₀, k₁} : Finset (Fin N)) → B k i = 0) :
    (A * B) j i = A j k₀ * B k₀ i + A j k₁ * B k₁ i := by
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ {k₀, k₁})
    (fun k _ hkn ↦ by rw [hsupp k hkn, mul_zero]), Finset.sum_pair hk]

private lemma trans_eq_zero_of_isBlock {S : HiddenVariableTheory} (hind : IsIndifferent S)
    {N : ℕ} [NeZero N] {ρ U : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {I J : Finset (Fin N)} (hblk : IsBlock U I J)
    {i j : Fin N} (hi : i ∈ I) (hj : j ∉ J) :
    S.trans N ρ U j i = 0 :=
  ((hind N ρ U hρ hU I J hblk).2.2 i j).1 hi hj

private lemma trans_pair_block_sum_eq_one {S : HiddenVariableTheory} (hind : IsIndifferent S)
    {N : ℕ} [NeZero N] {ρ U : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {I : Finset (Fin N)} {j₀ j₁ : Fin N} (hj : j₀ ≠ j₁) (hblk : IsBlock U I {j₀, j₁})
    {i : Fin N} (hi : i ∈ I) :
    S.trans N ρ U j₀ i + S.trans N ρ U j₁ i = 1 := by
  have hcol := Matrix.sum_col_of_mem_colStochastic (S.colStochastic N hρ hU) i
  have hsub : ∑ j ∈ ({j₀, j₁} : Finset (Fin N)), S.trans N ρ U j i =
      ∑ j : Fin N, S.trans N ρ U j i :=
    Finset.sum_subset (Finset.subset_univ _) fun j _ hjn ↦
      trans_eq_zero_of_isBlock hind hρ hU hblk hi hjn
  rw [Finset.sum_pair hj] at hsub
  rw [hsub, hcol]

private lemma trans_eq_zero_of_final_marginal_zero (S : HiddenVariableTheory)
    {N : ℕ} [NeZero N] {ρ U : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {j₁ i₀ : Fin N} (hmarg : bornMarginal (U * ρ * Uᴴ) j₁ = 0)
    (hpos : 0 < bornMarginal ρ i₀) :
    S.trans N ρ U j₁ i₀ = 0 := by
  have hfin := S.final_marginal N hρ hU j₁
  rw [hmarg] at hfin
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      0 ≤ S.trans N ρ U j₁ i * bornMarginal ρ i := fun i _ ↦
    mul_nonneg (Matrix.nonneg_of_mem_colStochastic (S.colStochastic N hρ hU))
      (bornMarginal_nonneg hρ.posSemidef i)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hfin i₀ (Finset.mem_univ i₀)
  exact (mul_eq_zero.mp hzero).resolve_right (ne_of_gt hpos)

private lemma trans_pair_block_deterministic {S : HiddenVariableTheory} (hind : IsIndifferent S)
    {N : ℕ} [NeZero N] {ρ U : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {I : Finset (Fin N)} {j₀ j₁ : Fin N} (hj : j₀ ≠ j₁) (hblk : IsBlock U I {j₀, j₁})
    {i₀ : Fin N} (hi₀ : i₀ ∈ I) (hpos : 0 < bornMarginal ρ i₀)
    (hmarg : bornMarginal (U * ρ * Uᴴ) j₁ = 0) :
    S.trans N ρ U j₁ i₀ = 0 ∧ S.trans N ρ U j₀ i₀ = 1 ∧
      ∀ j : Fin N, j ≠ j₀ → S.trans N ρ U j i₀ = 0 := by
  have h1 : S.trans N ρ U j₁ i₀ = 0 :=
    trans_eq_zero_of_final_marginal_zero S hρ hU hmarg hpos
  have hsum := trans_pair_block_sum_eq_one hind hρ hU hj hblk hi₀
  have h0 : S.trans N ρ U j₀ i₀ = 1 := by linarith
  refine ⟨h1, h0, fun j hj0 ↦ ?_⟩
  by_cases hj1 : j = j₁
  · subst hj1; exact h1
  · exact trans_eq_zero_of_isBlock hind hρ hU hblk hi₀ (by simp [hj0, hj1])

end PureStateAndBlockHelpers

section DistributionalCommutativityCounterexample

/-- Real normalization constant $1 / \sqrt{6}$ for the two-qubit Hardy state. -/
private noncomputable def invSqrt6 : ℝ := (Real.sqrt 6)⁻¹

private lemma invSqrt6_sq : invSqrt6 * invSqrt6 = 1 / 6 := by
  rw [invSqrt6, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

/-- Two-qubit entangled state
$|\psi\rangle = \frac{1}{\sqrt{6}}(|00\rangle + |10\rangle + 2|11\rangle) \in \mathbb{C}^4$. -/
private noncomputable def hardyPsi : Fin 4 → ℂ
  | 0 => (invSqrt6 : ℂ)
  | 1 => 0
  | 2 => (invSqrt6 : ℂ)
  | 3 => 2 * (invSqrt6 : ℂ)

private lemma sum_normSq_hardyPsi : ∑ k : Fin 4, Complex.normSq (hardyPsi k) = 1 := by
  simp only [Fin.sum_univ_four, hardyPsi, map_mul, Complex.normSq_ofReal, invSqrt6_sq]
  norm_num [Complex.normSq_ofNat]

private lemma isDensityMatrix_pureState_hardyPsi : (pureState hardyPsi).IsDensityMatrix :=
  isDensityMatrix_pureState sum_normSq_hardyPsi

/-- Local unitary $\mathcal{U} = H \otimes I_2$ on $\mathbb{C}^4 = \mathbb{C}^2 \otimes
\mathbb{C}^2$. -/
private noncomputable def gateU4 : Matrix (Fin 4) (Fin 4) ℂ :=
  kronProd hadamard2 (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- Local unitary $\mathcal{V} = I_2 \otimes H$ on $\mathbb{C}^4 = \mathbb{C}^2 \otimes
\mathbb{C}^2$. -/
private noncomputable def gateV4 : Matrix (Fin 4) (Fin 4) ℂ :=
  kronProd (1 : Matrix (Fin 2) (Fin 2) ℂ) hadamard2

private lemma gateU4_mem_unitaryGroup : gateU4 ∈ Matrix.unitaryGroup (Fin 4) ℂ :=
  kronProd_mem_unitaryGroup hadamard2_mem_unitaryGroup (Submonoid.one_mem _)

private lemma gateV4_mem_unitaryGroup : gateV4 ∈ Matrix.unitaryGroup (Fin 4) ℂ :=
  kronProd_mem_unitaryGroup (Submonoid.one_mem _) hadamard2_mem_unitaryGroup

private lemma gateU4_isBlock_0_2 : IsBlock gateU4 {0, 2} {0, 2} :=
  isBlock_kronProd_one_right hadamard2 hadamard2_isBlock_univ 0 {0, 2} {0, 2}
    (by simp) (by simp) (fun k ↦ by fin_cases k <;> decide) (fun k ↦ by fin_cases k <;> decide)

private lemma gateU4_isBlock_1_3 : IsBlock gateU4 {1, 3} {1, 3} :=
  isBlock_kronProd_one_right hadamard2 hadamard2_isBlock_univ 1 {1, 3} {1, 3}
    (by simp) (by simp) (fun k ↦ by fin_cases k <;> decide) (fun k ↦ by fin_cases k <;> decide)

private lemma gateV4_isBlock_0_1 : IsBlock gateV4 {0, 1} {0, 1} :=
  isBlock_kronProd_one_left hadamard2 0 {0, 1} (by simp) fun k ↦ by fin_cases k <;> decide

private noncomputable def v4HardyPsi : Fin 4 → ℂ := gateV4.mulVec hardyPsi

private lemma gateU4_mulVec_hardyPsi_two : (gateU4.mulVec hardyPsi) 2 = 0 := by
  have h2 : (2 : Fin 4) = (finProdFinEquiv (m := 2) (n := 2)) (1, 0) := by decide
  rw [h2, gateU4, kronProd_one_right_mulVec]
  simp [Fin.sum_univ_two, hadamard2, hardyPsi, finProdFinEquiv]

private lemma v4HardyPsi_eval (k : Fin 4) :
    v4HardyPsi k = match k with
      | 0 | 1 => ((invSqrt2 * invSqrt6 : ℝ) : ℂ)
      | 2 => (3 * (invSqrt2 * invSqrt6 : ℝ) : ℂ)
      | 3 => -((invSqrt2 * invSqrt6 : ℝ) : ℂ) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective k
  rw [v4HardyPsi, gateV4, kronProd_one_left_mulVec]
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_two, hadamard2, hardyPsi, finProdFinEquiv] <;> ring

private lemma gateU4_mulVec_v4HardyPsi_one : (gateU4.mulVec v4HardyPsi) 1 = 0 := by
  have h1 : (1 : Fin 4) = (finProdFinEquiv (m := 2) (n := 2)) (0, 1) := by decide
  rw [h1, gateU4, kronProd_one_right_mulVec]
  simp [Fin.sum_univ_two, hadamard2, v4HardyPsi_eval, finProdFinEquiv]

private lemma bornMarginal_gateV4_hardyPsi_one :
    bornMarginal (gateV4 * pureState hardyPsi * gateV4ᴴ) 1 = 1 / 12 := by
  rw [matrix_mul_pureState_mul_conjTranspose, bornMarginal_pureState]
  change Complex.normSq (v4HardyPsi 1) = 1 / 12
  rw [v4HardyPsi_eval, Complex.normSq_ofReal]
  calc (invSqrt2 * invSqrt6) * (invSqrt2 * invSqrt6)
      = (invSqrt2 * invSqrt2) * (invSqrt6 * invSqrt6) := by ring
    _ = 1 / 12 := by rw [invSqrt2_sq, invSqrt6_sq]; norm_num

private lemma jointDist_eq_zero_of_isBlock {S : HiddenVariableTheory} (hind : IsIndifferent S)
    {N : ℕ} [NeZero N] {ρ U : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {I J : Finset (Fin N)} (hblk : IsBlock U I J)
    {i j : Fin N} (h : (i ∈ I ∧ j ∉ J) ∨ (i ∉ I ∧ j ∈ J)) :
    S.jointDist N ρ U j i = 0 := by
  rw [HiddenVariableTheory.jointDist_apply]
  rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · rw [((hind N ρ U hρ hU I J hblk).2.2 i j).1 hi hj, zero_mul]
  · rw [((hind N ρ U hρ hU I J hblk).2.2 i j).2 hi hj, zero_mul]

/-- No hidden-variable theory satisfies both indifference and distributional commutativity. -/
theorem not_indifferent_and_distributionalCommutative :
    ∀ S : HiddenVariableTheory, ¬ (IsIndifferent S ∧ IsDistributionalCommutative S) := by
  rintro S ⟨hind, hcomm⟩
  let ρ := pureState hardyPsi
  have hρ : ρ.IsDensityMatrix := isDensityMatrix_pureState_hardyPsi
  have hU : gateU4 ∈ Matrix.unitaryGroup (Fin 4) ℂ := gateU4_mem_unitaryGroup
  have hV : gateV4 ∈ Matrix.unitaryGroup (Fin 4) ℂ := gateV4_mem_unitaryGroup
  have hdc := hcomm 2 2 ρ hadamard2 hadamard2 hρ
    hadamard2_mem_unitaryGroup hadamard2_mem_unitaryGroup
  change S.trans 4 (gateU4 * ρ * gateU4ᴴ) gateV4 * S.jointDist 4 ρ gateU4 =
    S.trans 4 (gateV4 * ρ * gateV4ᴴ) gateU4 * S.jointDist 4 ρ gateV4 at hdc
  have h30 := congr_fun (congr_fun hdc 3) 0
  have hSV_30 : S.trans 4 (gateU4 * ρ * gateU4ᴴ) gateV4 3 0 = 0 :=
    trans_eq_zero_of_isBlock hind (isDensityMatrix_conj_unitary hρ hU) hV
      gateV4_isBlock_0_1 (by simp) (by simp)
  have hPU_10 := jointDist_eq_zero_of_isBlock hind hρ hU gateU4_isBlock_0_2
    (i := 0) (j := 1) (Or.inl ⟨by simp, by simp⟩)
  have hPU_30 := jointDist_eq_zero_of_isBlock hind hρ hU gateU4_isBlock_0_2
    (i := 0) (j := 3) (Or.inl ⟨by simp, by simp⟩)
  have hρ_0 : 0 < bornMarginal ρ 0 := by
    rw [bornMarginal_pureState]; simp [hardyPsi, Complex.normSq_ofReal, invSqrt6_sq]
  have hUρ_2 : bornMarginal (gateU4 * ρ * gateU4ᴴ) 2 = 0 := by
    rw [matrix_mul_pureState_mul_conjTranspose, bornMarginal_pureState,
      gateU4_mulVec_hardyPsi_two, map_zero]
  have hPU_20 : S.jointDist 4 ρ gateU4 2 0 = 0 := by
    rw [HiddenVariableTheory.jointDist_apply,
      trans_eq_zero_of_final_marginal_zero S hρ hU hUρ_2 hρ_0, zero_mul]
  have hLHS : (S.trans 4 (gateU4 * ρ * gateU4ᴴ) gateV4 * S.jointDist 4 ρ gateU4) 3 0 = 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_four, hSV_30, hPU_10, hPU_20, hPU_30]; ring
  have hVρ : (gateV4 * ρ * gateV4ᴴ).IsDensityMatrix := isDensityMatrix_conj_unitary hρ hV
  have hSU_30 : S.trans 4 (gateV4 * ρ * gateV4ᴴ) gateU4 3 0 = 0 :=
    trans_eq_zero_of_isBlock hind hVρ hU gateU4_isBlock_0_2 (by simp) (by simp)
  have hPV_20 := jointDist_eq_zero_of_isBlock hind hρ hV gateV4_isBlock_0_1
    (i := 0) (j := 2) (Or.inl ⟨by simp, by simp⟩)
  have hPV_30 := jointDist_eq_zero_of_isBlock hind hρ hV gateV4_isBlock_0_1
    (i := 0) (j := 3) (Or.inl ⟨by simp, by simp⟩)
  have hPV_10 : S.jointDist 4 ρ gateV4 1 0 = 1 / 12 := by
    have hfin := S.final_marginal 4 hρ hV 1
    simp_rw [← HiddenVariableTheory.jointDist_apply] at hfin
    rw [Fin.sum_univ_four, bornMarginal_gateV4_hardyPsi_one] at hfin
    have hPV_11 : S.jointDist 4 ρ gateV4 1 1 = 0 := by
      rw [HiddenVariableTheory.jointDist_apply, bornMarginal_pureState]; simp [hardyPsi]
    have hPV_12 := jointDist_eq_zero_of_isBlock hind hρ hV gateV4_isBlock_0_1
      (i := 2) (j := 1) (Or.inr ⟨by simp, by simp⟩)
    have hPV_13 := jointDist_eq_zero_of_isBlock hind hρ hV gateV4_isBlock_0_1
      (i := 3) (j := 1) (Or.inr ⟨by simp, by simp⟩)
    linarith
  have hSU_31 : S.trans 4 (gateV4 * ρ * gateV4ᴴ) gateU4 3 1 = 1 := by
    have hVρ_1 : 0 < bornMarginal (gateV4 * ρ * gateV4ᴴ) 1 := by
      rw [bornMarginal_gateV4_hardyPsi_one]; norm_num
    have hUVρ_1 : bornMarginal (gateU4 * (gateV4 * ρ * gateV4ᴴ) * gateU4ᴴ) 1 = 0 := by
      rw [matrix_mul_pureState_mul_conjTranspose gateV4 hardyPsi,
        matrix_mul_pureState_mul_conjTranspose gateU4, bornMarginal_pureState]
      change Complex.normSq ((gateU4.mulVec v4HardyPsi) 1) = 0
      rw [gateU4_mulVec_v4HardyPsi_one, map_zero]
    have hblkU31 : IsBlock gateU4 {1, 3} {3, 1} := by
      simpa [Finset.pair_comm] using gateU4_isBlock_1_3
    exact (trans_pair_block_deterministic hind hVρ hU (by decide)
      hblkU31 (by simp) hVρ_1 hUVρ_1).2.1
  have hRHS : (S.trans 4 (gateV4 * ρ * gateV4ᴴ) gateU4 * S.jointDist 4 ρ gateV4) 3 0 = 1 / 12 := by
    rw [Matrix.mul_apply, Fin.sum_univ_four, hSU_30, hSU_31, hPV_10, hPV_20, hPV_30]; ring
  rw [hLHS, hRHS] at h30
  norm_num at h30

end DistributionalCommutativityCounterexample

section ProductCommutativityCounterexample

/-- The state $|\psi\rangle = \frac{1}{2}(|0\rangle + |1\rangle + |2\rangle - |3\rangle)$ in
$\mathbb{C}^{12}$. -/
private noncomputable def psi12 : Fin 12 → ℂ
  | 0 => (1 / 2 : ℂ)
  | 1 => (1 / 2 : ℂ)
  | 2 => (1 / 2 : ℂ)
  | 3 => -(1 / 2 : ℂ)
  | _ => 0

private lemma sum_normSq_psi12 : ∑ k : Fin 12, Complex.normSq (psi12 k) = 1 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, psi12]
  norm_num [Complex.normSq_ofNat]

private lemma isDensityMatrix_pureState_psi12 : (pureState psi12).IsDensityMatrix :=
  isDensityMatrix_pureState sum_normSq_psi12

/-- The local unitary $\mathcal{V} = I_6 \otimes H$ on $\mathbb{C}^{12} = \mathbb{C}^6 \otimes
\mathbb{C}^2$. -/
private noncomputable def gateV12 : Matrix (Fin 12) (Fin 12) ℂ :=
  kronProd (1 : Matrix (Fin 6) (Fin 6) ℂ) hadamard2

private lemma gateV12_mem_unitaryGroup : gateV12 ∈ Matrix.unitaryGroup (Fin 12) ℂ :=
  kronProd_mem_unitaryGroup (Submonoid.one_mem _) hadamard2_mem_unitaryGroup

private lemma gateV12_isBlock_0_1 : IsBlock gateV12 {0, 1} {0, 1} :=
  isBlock_kronProd_one_left hadamard2 0 {0, 1} (by simp) fun k ↦ by fin_cases k <;> decide
private lemma gateV12_isBlock_2_3 : IsBlock gateV12 {2, 3} {2, 3} :=
  isBlock_kronProd_one_left hadamard2 1 {2, 3} (by simp) fun k ↦ by fin_cases k <;> decide
private lemma gateV12_isBlock_6_7 : IsBlock gateV12 {6, 7} {6, 7} :=
  isBlock_kronProd_one_left hadamard2 3 {6, 7} (by simp) fun k ↦ by fin_cases k <;> decide

/-- First tensor factor $|0\rangle \in \mathbb{C}^2$ for $\mathbb{C}^{12} = \mathbb{C}^2 \otimes
\mathbb{C}^6$. -/
private noncomputable def psi2A : Fin 2 → ℂ
  | 0 => 1
  | 1 => 0

/-- Second tensor factor $\frac{1}{2}(|0\rangle + |1\rangle + |2\rangle - |3\rangle) \in
\mathbb{C}^6$ for $\mathbb{C}^{12} = \mathbb{C}^2 \otimes \mathbb{C}^6$. -/
private noncomputable def psi6B : Fin 6 → ℂ
  | 0 => (1 / 2 : ℂ)
  | 1 => (1 / 2 : ℂ)
  | 2 => (1 / 2 : ℂ)
  | 3 => -(1 / 2 : ℂ)
  | _ => 0

private lemma sum_normSq_psi2A : ∑ i : Fin 2, Complex.normSq (psi2A i) = 1 := by
  simp [Fin.sum_univ_two, psi2A]
private lemma sum_normSq_psi6B : ∑ j : Fin 6, Complex.normSq (psi6B j) = 1 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, psi6B]; norm_num [Complex.normSq_ofNat]
private lemma kronVec_psi2A_psi6B : kronVec psi2A psi6B = psi12 := by
  ext k; obtain ⟨⟨a, b⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 6)).surjective k
  simp only [kronVec_apply, Equiv.symm_apply_apply]
  fin_cases a <;> fin_cases b <;> simp [psi2A, psi6B, psi12, finProdFinEquiv]

/-- Local unitary $\mathcal{U}_1 = H \otimes I_6$ on $\mathbb{C}^2 \otimes \mathbb{C}^6$. -/
private noncomputable def gateU1 : Matrix (Fin 12) (Fin 12) ℂ :=
  kronProd hadamard2 (1 : Matrix (Fin 6) (Fin 6) ℂ)

private lemma gateU1_mem_unitaryGroup : gateU1 ∈ Matrix.unitaryGroup (Fin 12) ℂ :=
  kronProd_mem_unitaryGroup hadamard2_mem_unitaryGroup (Submonoid.one_mem _)

private lemma gateV12_eq_kronProd_2_6 :
    gateV12 = kronProd (1 : Matrix (Fin 2) (Fin 2) ℂ)
      (kronProd (1 : Matrix (Fin 3) (Fin 3) ℂ) hadamard2) := by
  ext j i
  obtain ⟨⟨a, b⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 6)).surjective j
  obtain ⟨⟨c, d⟩, rfl⟩ := (finProdFinEquiv (m := 3) (n := 2)).surjective b
  obtain ⟨⟨a', b'⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 6)).surjective i
  obtain ⟨⟨c', d'⟩, rfl⟩ := (finProdFinEquiv (m := 3) (n := 2)).surjective b'
  have hpair (x : Fin 2) (y : Fin 3) (z : Fin 2) :
      (finProdFinEquiv (m := 2) (n := 6)) (x, (finProdFinEquiv (m := 3) (n := 2)) (y, z)) =
        (finProdFinEquiv (m := 6) (n := 2)) (⟨x.1 * 3 + y.1, by omega⟩, z) := by
    ext; simp [finProdFinEquiv]; omega
  simp only [gateV12, kronProd_one_left_apply (A := 6) (B := 2),
    kronProd_one_left_apply (A := 2) (B := 6), kronProd_one_left_apply (A := 3) (B := 2),
    Equiv.symm_apply_apply]
  rw [hpair, hpair]; simp only [Equiv.symm_apply_apply]
  have hcond : ((⟨a.1 * 3 + c.1, by omega⟩ : Fin 6) = ⟨a'.1 * 3 + c'.1, by omega⟩) ↔
      (a = a' ∧ c = c') := by simp only [Fin.ext_iff]; omega
  simp only [hcond]
  by_cases ha : a = a' <;> by_cases hc : c = c' <;> simp [ha, hc]

private lemma gateU1_isBlock_0_6 : IsBlock gateU1 {0, 6} {0, 6} :=
  isBlock_kronProd_one_right hadamard2 hadamard2_isBlock_univ 0 {0, 6} {0, 6}
    (by simp) (by simp) (fun k ↦ by fin_cases k <;> decide) (fun k ↦ by fin_cases k <;> decide)

private lemma gateU1_isBlock_1_7 : IsBlock gateU1 {1, 7} {1, 7} :=
  isBlock_kronProd_one_right hadamard2 hadamard2_isBlock_univ 1 {1, 7} {1, 7}
    (by simp) (by simp) (fun k ↦ by fin_cases k <;> decide) (fun k ↦ by fin_cases k <;> decide)

private noncomputable def u1Psi12 : Fin 12 → ℂ := gateU1.mulVec psi12

private lemma u1Psi12_eval (k : Fin 12) :
    u1Psi12 k = match k with
      | 0 | 1 | 2 | 6 | 7 | 8 => ((invSqrt2 / 2 : ℝ) : ℂ)
      | 3 | 9 => -((invSqrt2 / 2 : ℝ) : ℂ)
      | _ => 0 := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 6)).surjective k
  rw [u1Psi12, gateU1, kronProd_one_right_mulVec]
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_two, hadamard2, psi12, finProdFinEquiv] <;> ring

private lemma vu1Psi12_eval (k : Fin 12) :
    (gateV12.mulVec u1Psi12) k = match k with
      | 0 | 3 | 6 | 9 => (1 / 2 : ℂ)
      | _ => 0 := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (finProdFinEquiv (m := 6) (n := 2)).surjective k
  rw [gateV12, kronProd_one_left_mulVec]
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_two, hadamard2, u1Psi12_eval, finProdFinEquiv,
      div_eq_mul_inv, ← mul_assoc, invSqrt2_complex_sq] <;> ring

private lemma productComm_fact1_p_eq_one {S : HiddenVariableTheory}
    (hind : IsIndifferent S) (hcomm : IsProductCommutative S) :
    S.trans 12 (pureState psi12) gateV12 6 6 = 1 := by
  let ρ := pureState psi12
  have hρ : ρ.IsDensityMatrix := isDensityMatrix_pureState_psi12
  have hV : gateV12 ∈ Matrix.unitaryGroup (Fin 12) ℂ := gateV12_mem_unitaryGroup
  have hU1 : gateU1 ∈ Matrix.unitaryGroup (Fin 12) ℂ := gateU1_mem_unitaryGroup
  have hblkV67 : IsBlock gateV12 {6, 7} {6, 7} := gateV12_isBlock_6_7
  set p := S.trans 12 ρ gateV12 6 6
  let σ₁ := gateU1 * ρ * gateU1ᴴ
  have hσ₁_eq : σ₁ = pureState u1Psi12 := matrix_mul_pureState_mul_conjTranspose gateU1 psi12
  have hσ₁ : σ₁.IsDensityMatrix := isDensityMatrix_conj_unitary hρ hU1
  have hVσ₁_eq : gateV12 * σ₁ * gateV12ᴴ = pureState (gateV12.mulVec u1Psi12) := by
    rw [hσ₁_eq]; exact matrix_mul_pureState_mul_conjTranspose gateV12 u1Psi12
  have hpos_half : 0 < (invSqrt2 / 2) * (invSqrt2 / 2) :=
    mul_pos (half_pos invSqrt2_pos) (half_pos invSqrt2_pos)
  have hσ₁_0 : 0 < bornMarginal σ₁ 0 := by
    rw [hσ₁_eq, bornMarginal_pureState, u1Psi12_eval]; simpa using hpos_half
  have hσ₁_6 : 0 < bornMarginal σ₁ 6 := by
    rw [hσ₁_eq, bornMarginal_pureState, u1Psi12_eval]; simpa using hpos_half
  have hVσ₁_1 : bornMarginal (gateV12 * σ₁ * gateV12ᴴ) 1 = 0 := by
    rw [hVσ₁_eq, bornMarginal_pureState, vu1Psi12_eval]; simp
  have hVσ₁_7 : bornMarginal (gateV12 * σ₁ * gateV12ᴴ) 7 = 0 := by
    rw [hVσ₁_eq, bornMarginal_pureState, vu1Psi12_eval]; simp
  have hSV_col0 := trans_pair_block_deterministic hind hσ₁ hV (by decide)
    gateV12_isBlock_0_1 (by simp) hσ₁_0 hVσ₁_1
  have hSV_col6 := trans_pair_block_deterministic hind hσ₁ hV (by decide)
    hblkV67 (by simp) hσ₁_6 hVσ₁_7
  have hpc := hcomm 2 6 psi2A psi6B hadamard2
    (kronProd (1 : Matrix (Fin 3) (Fin 3) ℂ) hadamard2)
    sum_normSq_psi2A sum_normSq_psi6B hadamard2_mem_unitaryGroup
    (kronProd_mem_unitaryGroup (Submonoid.one_mem _) hadamard2_mem_unitaryGroup)
  dsimp only at hpc
  rw [kronVec_psi2A_psi6B, ← gateV12_eq_kronProd_2_6] at hpc
  change S.trans 12 σ₁ gateV12 * S.trans 12 ρ gateU1 =
    S.trans 12 (gateV12 * ρ * gateV12ᴴ) gateU1 * S.trans 12 ρ gateV12 at hpc
  have hU1_ρ_zero : ∀ k : Fin 12, k ∉ ({0, 6} : Finset (Fin 12)) →
      S.trans 12 ρ gateU1 k 6 = 0 := fun k hkn ↦
    trans_eq_zero_of_isBlock hind hρ hU1 gateU1_isBlock_0_6 (by simp) hkn
  have hV_ρ_zero : ∀ k : Fin 12, k ∉ ({6, 7} : Finset (Fin 12)) →
      S.trans 12 ρ gateV12 k 6 = 0 := fun k hkn ↦
    trans_eq_zero_of_isBlock hind hρ hV hblkV67 (by simp) hkn
  have h06 := congr_fun (congr_fun hpc 0) 6
  have h66 := congr_fun (congr_fun hpc 6) 6
  rw [matrix_mul_apply_of_col_support_pair _ _ 0 6 0 6 (by decide) hU1_ρ_zero,
    matrix_mul_apply_of_col_support_pair _ _ 0 6 6 7 (by decide) hV_ρ_zero] at h06
  rw [matrix_mul_apply_of_col_support_pair _ _ 6 6 0 6 (by decide) hU1_ρ_zero,
    matrix_mul_apply_of_col_support_pair _ _ 6 6 6 7 (by decide) hV_ρ_zero] at h66
  have hVρ : (gateV12 * ρ * gateV12ᴴ).IsDensityMatrix := isDensityMatrix_conj_unitary hρ hV
  have hU1_Vρ_07 : S.trans 12 (gateV12 * ρ * gateV12ᴴ) gateU1 0 7 = 0 :=
    trans_eq_zero_of_isBlock hind hVρ hU1 gateU1_isBlock_1_7 (by simp) (by simp)
  have hU1_Vρ_67 : S.trans 12 (gateV12 * ρ * gateV12ᴴ) gateU1 6 7 = 0 :=
    trans_eq_zero_of_isBlock hind hVρ hU1 gateU1_isBlock_1_7 (by simp) (by simp)
  rw [hSV_col0.2.1, hSV_col6.2.2 0 (by decide), hU1_Vρ_07] at h06
  rw [hSV_col0.2.2 6 (by decide), hSV_col6.2.1, hU1_Vρ_67] at h66
  simp only [one_mul, zero_mul, add_zero, zero_add] at h06 h66
  have hsum_U1_ρ : S.trans 12 ρ gateU1 0 6 + S.trans 12 ρ gateU1 6 6 = 1 :=
    trans_pair_block_sum_eq_one hind hρ hU1 (by decide) gateU1_isBlock_0_6 (by simp)
  have hsum_U1_Vρ :
      S.trans 12 (gateV12 * ρ * gateV12ᴴ) gateU1 0 6 +
        S.trans 12 (gateV12 * ρ * gateV12ᴴ) gateU1 6 6 = 1 :=
    trans_pair_block_sum_eq_one hind hVρ hU1 (by decide) gateU1_isBlock_0_6 (by simp)
  nlinarith

/-- First tensor factor $|0\rangle \in \mathbb{C}^3$ for $\mathbb{C}^{12} = \mathbb{C}^3 \otimes
\mathbb{C}^4$. -/
private noncomputable def psi3A : Fin 3 → ℂ
  | 0 => 1
  | _ => 0

/-- Second tensor factor $\frac{1}{2}(|0\rangle + |1\rangle + |2\rangle - |3\rangle) \in
\mathbb{C}^4$ for $\mathbb{C}^{12} = \mathbb{C}^3 \otimes \mathbb{C}^4$. -/
private noncomputable def psi4B : Fin 4 → ℂ
  | 0 => (1 / 2 : ℂ)
  | 1 => (1 / 2 : ℂ)
  | 2 => (1 / 2 : ℂ)
  | 3 => -(1 / 2 : ℂ)

private lemma sum_normSq_psi3A : ∑ i : Fin 3, Complex.normSq (psi3A i) = 1 := by
  simp [Fin.sum_univ_three, psi3A]
private lemma sum_normSq_psi4B : ∑ j : Fin 4, Complex.normSq (psi4B j) = 1 := by
  simp only [Fin.sum_univ_four, psi4B]; norm_num [Complex.normSq_ofNat]
private lemma kronVec_psi3A_psi4B : kronVec psi3A psi4B = psi12 := by
  ext k; obtain ⟨⟨a, b⟩, rfl⟩ := (finProdFinEquiv (m := 3) (n := 4)).surjective k
  simp only [kronVec_apply, Equiv.symm_apply_apply]
  fin_cases a <;> fin_cases b <;> simp [psi3A, psi4B, psi12, finProdFinEquiv]

/-- Local unitary $\mathcal{U}_2 = (H \oplus 1) \otimes I_4$ on $\mathbb{C}^3 \otimes
\mathbb{C}^4$. -/
private noncomputable def gateU2 : Matrix (Fin 12) (Fin 12) ℂ :=
  kronProd hadamardPlusOne (1 : Matrix (Fin 4) (Fin 4) ℂ)

private lemma gateU2_mem_unitaryGroup : gateU2 ∈ Matrix.unitaryGroup (Fin 12) ℂ :=
  kronProd_mem_unitaryGroup hadamardPlusOne_mem_unitaryGroup (Submonoid.one_mem _)

private lemma gateV12_eq_kronProd_3_4 :
    gateV12 = kronProd (1 : Matrix (Fin 3) (Fin 3) ℂ)
      (kronProd (1 : Matrix (Fin 2) (Fin 2) ℂ) hadamard2) := by
  ext j i
  obtain ⟨⟨a, b⟩, rfl⟩ := (finProdFinEquiv (m := 3) (n := 4)).surjective j
  obtain ⟨⟨c, d⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective b
  obtain ⟨⟨a', b'⟩, rfl⟩ := (finProdFinEquiv (m := 3) (n := 4)).surjective i
  obtain ⟨⟨c', d'⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective b'
  have hpair (x : Fin 3) (y z : Fin 2) :
      (finProdFinEquiv (m := 3) (n := 4)) (x, (finProdFinEquiv (m := 2) (n := 2)) (y, z)) =
        (finProdFinEquiv (m := 6) (n := 2)) (⟨x.1 * 2 + y.1, by omega⟩, z) := by
    ext; simp [finProdFinEquiv]; omega
  simp only [gateV12, kronProd_one_left_apply (A := 6) (B := 2),
    kronProd_one_left_apply (A := 3) (B := 4), kronProd_one_left_apply (A := 2) (B := 2),
    Equiv.symm_apply_apply]
  rw [hpair, hpair]; simp only [Equiv.symm_apply_apply]
  have hcond : ((⟨a.1 * 2 + c.1, by omega⟩ : Fin 6) = ⟨a'.1 * 2 + c'.1, by omega⟩) ↔
      (a = a' ∧ c = c') := by simp only [Fin.ext_iff]; omega
  simp only [hcond]
  by_cases ha : a = a' <;> by_cases hc : c = c' <;> simp [ha, hc]

private lemma hadamardPlusOne_isBlock_0_1 : IsBlock hadamardPlusOne {0, 1} {0, 1} := by
  refine ⟨by simp, by simp, fun i j ↦ ⟨fun hi hj ↦ ?_, fun hi hj ↦ ?_⟩⟩ <;>
    fin_cases i <;> fin_cases j <;> simp_all [hadamardPlusOne]

private lemma gateU2_isBlock_2_6 : IsBlock gateU2 {2, 6} {2, 6} :=
  isBlock_kronProd_one_right hadamardPlusOne hadamardPlusOne_isBlock_0_1 2 {2, 6} {2, 6}
    (by simp) (by simp) (fun k ↦ by fin_cases k <;> decide) (fun k ↦ by fin_cases k <;> decide)

private lemma gateU2_isBlock_3_7 : IsBlock gateU2 {3, 7} {3, 7} :=
  isBlock_kronProd_one_right hadamardPlusOne hadamardPlusOne_isBlock_0_1 3 {3, 7} {3, 7}
    (by simp) (by simp) (fun k ↦ by fin_cases k <;> decide) (fun k ↦ by fin_cases k <;> decide)

private noncomputable def u2Psi12 : Fin 12 → ℂ := gateU2.mulVec psi12

private lemma u2Psi12_eval (k : Fin 12) :
    u2Psi12 k = match k with
      | 0 | 1 | 2 | 4 | 5 | 6 => ((invSqrt2 / 2 : ℝ) : ℂ)
      | 3 | 7 => -((invSqrt2 / 2 : ℝ) : ℂ)
      | _ => 0 := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (finProdFinEquiv (m := 3) (n := 4)).surjective k
  rw [u2Psi12, gateU2, kronProd_one_right_mulVec]
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_three, hadamardPlusOne, psi12, finProdFinEquiv] <;> ring

private lemma vu2Psi12_eval (k : Fin 12) :
    (gateV12.mulVec u2Psi12) k = match k with
      | 0 | 3 | 4 | 7 => (1 / 2 : ℂ)
      | _ => 0 := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (finProdFinEquiv (m := 6) (n := 2)).surjective k
  rw [gateV12, kronProd_one_left_mulVec]
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_two, hadamard2, u2Psi12_eval, finProdFinEquiv,
      div_eq_mul_inv, ← mul_assoc, invSqrt2_complex_sq] <;> ring

private lemma productComm_fact2_p_eq_zero {S : HiddenVariableTheory}
    (hind : IsIndifferent S) (hcomm : IsProductCommutative S) :
    S.trans 12 (pureState psi12) gateV12 6 6 = 0 := by
  let ρ := pureState psi12
  have hρ : ρ.IsDensityMatrix := isDensityMatrix_pureState_psi12
  have hV : gateV12 ∈ Matrix.unitaryGroup (Fin 12) ℂ := gateV12_mem_unitaryGroup
  have hU2 : gateU2 ∈ Matrix.unitaryGroup (Fin 12) ℂ := gateU2_mem_unitaryGroup
  have hblkV67 : IsBlock gateV12 {6, 7} {6, 7} := gateV12_isBlock_6_7
  set p := S.trans 12 ρ gateV12 6 6
  have hp_sum : p + S.trans 12 ρ gateV12 7 6 = 1 :=
    trans_pair_block_sum_eq_one hind hρ hV (by decide) hblkV67 (by simp)
  let σ₂ := gateU2 * ρ * gateU2ᴴ
  have hσ₂_eq : σ₂ = pureState u2Psi12 := matrix_mul_pureState_mul_conjTranspose gateU2 psi12
  have hσ₂ : σ₂.IsDensityMatrix := isDensityMatrix_conj_unitary hρ hU2
  have hVσ₂_eq : gateV12 * σ₂ * gateV12ᴴ = pureState (gateV12.mulVec u2Psi12) := by
    rw [hσ₂_eq]; exact matrix_mul_pureState_mul_conjTranspose gateV12 u2Psi12
  have hpos_half : 0 < (invSqrt2 / 2) * (invSqrt2 / 2) :=
    mul_pos (half_pos invSqrt2_pos) (half_pos invSqrt2_pos)
  have hσ₂_2 : 0 < bornMarginal σ₂ 2 := by
    rw [hσ₂_eq, bornMarginal_pureState, u2Psi12_eval]; simpa using hpos_half
  have hσ₂_6 : 0 < bornMarginal σ₂ 6 := by
    rw [hσ₂_eq, bornMarginal_pureState, u2Psi12_eval]; simpa using hpos_half
  have hVσ₂_2 : bornMarginal (gateV12 * σ₂ * gateV12ᴴ) 2 = 0 := by
    rw [hVσ₂_eq, bornMarginal_pureState, vu2Psi12_eval]; simp
  have hVσ₂_6 : bornMarginal (gateV12 * σ₂ * gateV12ᴴ) 6 = 0 := by
    rw [hVσ₂_eq, bornMarginal_pureState, vu2Psi12_eval]; simp
  have hblkV32 : IsBlock gateV12 {2, 3} {3, 2} := by
    simpa [Finset.pair_comm] using gateV12_isBlock_2_3
  have hblkV76 : IsBlock gateV12 {6, 7} {7, 6} := by
    simpa [Finset.pair_comm] using hblkV67
  have hSV_col2 := trans_pair_block_deterministic hind hσ₂ hV (by decide)
    hblkV32 (by simp) hσ₂_2 hVσ₂_2
  have hSV_col6 := trans_pair_block_deterministic hind hσ₂ hV (by decide)
    hblkV76 (by simp) hσ₂_6 hVσ₂_6
  have hpc := hcomm 3 4 psi3A psi4B hadamardPlusOne
    (kronProd (1 : Matrix (Fin 2) (Fin 2) ℂ) hadamard2)
    sum_normSq_psi3A sum_normSq_psi4B hadamardPlusOne_mem_unitaryGroup
    (kronProd_mem_unitaryGroup (Submonoid.one_mem _) hadamard2_mem_unitaryGroup)
  dsimp only at hpc
  rw [kronVec_psi3A_psi4B, ← gateV12_eq_kronProd_3_4] at hpc
  change S.trans 12 σ₂ gateV12 * S.trans 12 ρ gateU2 =
    S.trans 12 (gateV12 * ρ * gateV12ᴴ) gateU2 * S.trans 12 ρ gateV12 at hpc
  have hU2_ρ_zero : ∀ k : Fin 12, k ∉ ({2, 6} : Finset (Fin 12)) →
      S.trans 12 ρ gateU2 k 6 = 0 := fun k hkn ↦
    trans_eq_zero_of_isBlock hind hρ hU2 gateU2_isBlock_2_6 (by simp) hkn
  have hV_ρ_zero : ∀ k : Fin 12, k ∉ ({6, 7} : Finset (Fin 12)) →
      S.trans 12 ρ gateV12 k 6 = 0 := fun k hkn ↦
    trans_eq_zero_of_isBlock hind hρ hV hblkV67 (by simp) hkn
  have h36 := congr_fun (congr_fun hpc 3) 6
  have h76 := congr_fun (congr_fun hpc 7) 6
  rw [matrix_mul_apply_of_col_support_pair _ _ 3 6 2 6 (by decide) hU2_ρ_zero,
    matrix_mul_apply_of_col_support_pair _ _ 3 6 6 7 (by decide) hV_ρ_zero] at h36
  rw [matrix_mul_apply_of_col_support_pair _ _ 7 6 2 6 (by decide) hU2_ρ_zero,
    matrix_mul_apply_of_col_support_pair _ _ 7 6 6 7 (by decide) hV_ρ_zero] at h76
  have hVρ : (gateV12 * ρ * gateV12ᴴ).IsDensityMatrix := isDensityMatrix_conj_unitary hρ hV
  have hU2_Vρ_36 : S.trans 12 (gateV12 * ρ * gateV12ᴴ) gateU2 3 6 = 0 :=
    trans_eq_zero_of_isBlock hind hVρ hU2 gateU2_isBlock_2_6 (by simp) (by simp)
  have hU2_Vρ_76 : S.trans 12 (gateV12 * ρ * gateV12ᴴ) gateU2 7 6 = 0 :=
    trans_eq_zero_of_isBlock hind hVρ hU2 gateU2_isBlock_2_6 (by simp) (by simp)
  rw [hSV_col2.2.1, hSV_col6.2.2 3 (by decide), hU2_Vρ_36] at h36
  rw [hSV_col2.2.2 7 (by decide), hSV_col6.2.1, hU2_Vρ_76] at h76
  simp only [one_mul, zero_mul, add_zero, zero_add] at h36 h76
  have hsum_U2_ρ : S.trans 12 ρ gateU2 2 6 + S.trans 12 ρ gateU2 6 6 = 1 :=
    trans_pair_block_sum_eq_one hind hρ hU2 (by decide) gateU2_isBlock_2_6 (by simp)
  have hsum_U2_Vρ :
      S.trans 12 (gateV12 * ρ * gateV12ᴴ) gateU2 3 7 +
        S.trans 12 (gateV12 * ρ * gateV12ᴴ) gateU2 7 7 = 1 :=
    trans_pair_block_sum_eq_one hind hVρ hU2 (by decide) gateU2_isBlock_3_7 (by simp)
  nlinarith

/-- No hidden-variable theory satisfies both indifference and product commutativity. -/
theorem not_indifferent_and_productCommutative :
    ∀ S : HiddenVariableTheory, ¬ (IsIndifferent S ∧ IsProductCommutative S) := by
  rintro S ⟨hind, hcomm⟩
  have hp1 := productComm_fact1_p_eq_one hind hcomm
  have hp0 := productComm_fact2_p_eq_zero hind hcomm
  linarith

end ProductCommutativityCounterexample

section DecompositionInvarianceCounterexample

/-- The state $|+\rangle = \frac{1}{\sqrt{2}}(|0\rangle + |1\rangle) \in \mathbb{C}^3$. -/
private noncomputable def ketPlus3 : Fin 3 → ℂ
  | 0 => (invSqrt2 : ℂ)
  | 1 => (invSqrt2 : ℂ)
  | 2 => 0

/-- The state $|-\rangle = \frac{1}{\sqrt{2}}(|0\rangle - |1\rangle) \in \mathbb{C}^3$. -/
private noncomputable def ketMinus3 : Fin 3 → ℂ
  | 0 => (invSqrt2 : ℂ)
  | 1 => -(invSqrt2 : ℂ)
  | 2 => 0

/-- The basis state $|2\rangle \in \mathbb{C}^3$. -/
private noncomputable def ketTwo3 : Fin 3 → ℂ
  | 0 => 0
  | 1 => 0
  | 2 => 1

private lemma sum_normSq_ketPlus3 : ∑ i : Fin 3, Complex.normSq (ketPlus3 i) = 1 := by
  simp [Fin.sum_univ_three, ketPlus3, Complex.normSq_ofReal, invSqrt2_sq]; norm_num

private lemma sum_normSq_ketMinus3 : ∑ i : Fin 3, Complex.normSq (ketMinus3 i) = 1 := by
  simp [Fin.sum_univ_three, ketMinus3, Complex.normSq_ofReal, invSqrt2_sq]; norm_num

private lemma sum_normSq_ketTwo3 : ∑ i : Fin 3, Complex.normSq (ketTwo3 i) = 1 := by
  simp [Fin.sum_univ_three, ketTwo3]

private lemma mulVec_hadamardPlusOne_ketPlus3 :
    hadamardPlusOne.mulVec ketPlus3 = ![1, 0, 0] := by
  ext j; fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hadamardPlusOne, ketPlus3,
      invSqrt2_complex_sq]; ring

private lemma mulVec_hadamardPlusOne_ketMinus3 :
    hadamardPlusOne.mulVec ketMinus3 = ![0, 1, 0] := by
  ext j; fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hadamardPlusOne, ketMinus3,
      invSqrt2_complex_sq]; ring

private lemma mulVec_hadamardPlusOne_ketTwo3 :
    hadamardPlusOne.mulVec ketTwo3 = ketTwo3 := by
  ext j; fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hadamardPlusOne, ketTwo3]

private noncomputable def convexMix3 (δ : ℝ) (ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  (δ : ℂ) • ρ₁ + ((1 - δ : ℝ) : ℂ) • ρ₂

private lemma isDensityMatrix_convexMix3 {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    {ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℂ} (h₁ : ρ₁.IsDensityMatrix) (h₂ : ρ₂.IsDensityMatrix) :
    (convexMix3 δ ρ₁ ρ₂).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨?_, ?_⟩
  · have hs1 : ((δ : ℂ) • ρ₁).PosSemidef := by
      change (δ • ρ₁).PosSemidef; exact h₁.posSemidef.smul h0
    have hs2 : (((1 - δ : ℝ) : ℂ) • ρ₂).PosSemidef := by
      change ((1 - δ) • ρ₂).PosSemidef; exact h₂.posSemidef.smul (sub_nonneg.mpr h1)
    exact hs1.add hs2
  · simp only [convexMix3, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      h₁.trace, h₂.trace, mul_one]
    push_cast; ring

private lemma conj_convexMix3 (δ : ℝ) (U ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℂ) :
    U * convexMix3 δ ρ₁ ρ₂ * Uᴴ = convexMix3 δ (U * ρ₁ * Uᴴ) (U * ρ₂ * Uᴴ) := by
  simp only [convexMix3, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul]

private lemma bornMarginal_convexMix3 (δ : ℝ) (ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℂ) (j : Fin 3) :
    bornMarginal (convexMix3 δ ρ₁ ρ₂) j = δ * bornMarginal ρ₁ j + (1 - δ) * bornMarginal ρ₂ j := by
  simp [convexMix3, bornMarginal_apply]

private lemma convexMix3_ketTwo3_deterministic {S : HiddenVariableTheory}
    (hind : IsIndifferent S) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1)
    {ψ : Fin 3 → ℂ} (hψ : ∑ i : Fin 3, Complex.normSq (ψ i) = 1)
    (hψ0 : 0 < bornMarginal (pureState ψ) 0) {j₀ j₁ : Fin 3} (hj : j₀ ≠ j₁) (hj1 : j₁ ≠ 2)
    (hblk : IsBlock hadamardPlusOne {0, 1} {j₀, j₁})
    (hUψ : bornMarginal (hadamardPlusOne * pureState ψ * hadamardPlusOneᴴ) j₁ = 0) :
    S.trans 3 (convexMix3 δ (pureState ψ) (pureState ketTwo3)) hadamardPlusOne j₁ 0 = 0 ∧
      S.trans 3 (convexMix3 δ (pureState ψ) (pureState ketTwo3)) hadamardPlusOne j₀ 0 = 1 := by
  have hρ := isDensityMatrix_convexMix3 h0.le h1
    (isDensityMatrix_pureState hψ) (isDensityMatrix_pureState sum_normSq_ketTwo3)
  have htwo0 : bornMarginal (pureState ketTwo3) 0 = 0 := by
    rw [bornMarginal_pureState]; simp [ketTwo3]
  have hpos : 0 < bornMarginal (convexMix3 δ (pureState ψ) (pureState ketTwo3)) 0 := by
    rw [bornMarginal_convexMix3, htwo0, mul_zero, add_zero]; exact mul_pos h0 hψ0
  have hUTwo : bornMarginal (hadamardPlusOne * pureState ketTwo3 * hadamardPlusOneᴴ) j₁ = 0 := by
    rw [matrix_mul_pureState_mul_conjTranspose, mulVec_hadamardPlusOne_ketTwo3,
      bornMarginal_pureState]
    fin_cases j₁ <;> simp_all [ketTwo3]
  have hmarg : bornMarginal
      (hadamardPlusOne * convexMix3 δ (pureState ψ) (pureState ketTwo3) * hadamardPlusOneᴴ)
      j₁ = 0 := by
    rw [conj_convexMix3, bornMarginal_convexMix3, hUψ, hUTwo]; ring
  have hdet := trans_pair_block_deterministic hind hρ hadamardPlusOne_mem_unitaryGroup hj
    hblk (by simp) hpos hmarg
  exact ⟨hdet.1, hdet.2.1⟩

private lemma trans_convexMix3_ketPlus3_zero_zero {S : HiddenVariableTheory}
    (hind : IsIndifferent S) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    S.trans 3 (convexMix3 δ (pureState ketPlus3) (pureState ketTwo3)) hadamardPlusOne 0 0 = 1 := by
  refine (convexMix3_ketTwo3_deterministic hind h0 h1 sum_normSq_ketPlus3 ?_
    (j₀ := 0) (j₁ := 1) (by decide) (by decide) hadamardPlusOne_isBlock_0_1 ?_).2
  · rw [bornMarginal_pureState]; simp [ketPlus3, Complex.normSq_ofReal, invSqrt2_sq]
  · rw [matrix_mul_pureState_mul_conjTranspose, mulVec_hadamardPlusOne_ketPlus3,
      bornMarginal_pureState]; simp

private lemma trans_convexMix3_ketMinus3_zero_zero {S : HiddenVariableTheory}
    (hind : IsIndifferent S) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    S.trans 3 (convexMix3 δ (pureState ketMinus3) (pureState ketTwo3))
      hadamardPlusOne 0 0 = 0 := by
  have hblk10 : IsBlock hadamardPlusOne {0, 1} {1, 0} := by
    simpa [Finset.pair_comm] using hadamardPlusOne_isBlock_0_1
  refine (convexMix3_ketTwo3_deterministic hind h0 h1 sum_normSq_ketMinus3 ?_
    (j₀ := 1) (j₁ := 0) (by decide) (by decide) hblk10 ?_).1
  · rw [bornMarginal_pureState]; simp [ketMinus3, Complex.normSq_ofReal, invSqrt2_sq]
  · rw [matrix_mul_pureState_mul_conjTranspose, mulVec_hadamardPlusOne_ketMinus3,
      bornMarginal_pureState]; simp

/-- No hidden-variable theory satisfies both indifference and decomposition invariance. -/
theorem not_indifferent_and_decompositionInvariant :
    ∀ S : HiddenVariableTheory, ¬ (IsIndifferent S ∧ IsDecompositionInvariant S) := by
  rintro S ⟨hind, hdec⟩
  let U := hadamardPlusOne
  have hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ := hadamardPlusOne_mem_unitaryGroup
  let ρPlus := pureState ketPlus3
  let ρMinus := pureState ketMinus3
  let ρTwo := pureState ketTwo3
  let mixPlus := convexMix3 (1 / 2) ρPlus ρTwo
  let mixMinus := convexMix3 (1 / 2) ρMinus ρTwo
  have hρTwo : ρTwo.IsDensityMatrix := isDensityMatrix_pureState sum_normSq_ketTwo3
  have hmixPlus : mixPlus.IsDensityMatrix := isDensityMatrix_convexMix3 (by norm_num) (by norm_num)
    (isDensityMatrix_pureState sum_normSq_ketPlus3) hρTwo
  have hmixMinus : mixMinus.IsDensityMatrix :=
    isDensityMatrix_convexMix3 (by norm_num) (by norm_num)
      (isDensityMatrix_pureState sum_normSq_ketMinus3) hρTwo
  have hSPlus : S.trans 3 ρPlus U 0 0 = 1 := by
    simpa [convexMix3] using
      trans_convexMix3_ketPlus3_zero_zero hind (δ := 1) (by norm_num) (by norm_num)
  have hSMinus : S.trans 3 ρMinus U 0 0 = 0 := by
    simpa [convexMix3] using
      trans_convexMix3_ketMinus3_zero_zero hind (δ := 1) (by norm_num) (by norm_num)
  have hSmixPlus : S.trans 3 mixPlus U 0 0 = 1 :=
    trans_convexMix3_ketPlus3_zero_zero hind (by norm_num) (by norm_num)
  have hSmixMinus : S.trans 3 mixMinus U 0 0 = 0 :=
    trans_convexMix3_ketMinus3_zero_zero hind (by norm_num) (by norm_num)
  have hdPlus := hdec 3 mixPlus U hmixPlus hU 2 ![1 / 2, 1 / 2] ![ketPlus3, ketTwo3]
    (fun m ↦ by fin_cases m <;> norm_num) (by simp [Fin.sum_univ_two]; norm_num)
    (fun m ↦ by fin_cases m <;> simp [sum_normSq_ketPlus3, sum_normSq_ketTwo3])
    (by
      ext j i
      simp only [mixPlus, convexMix3, Matrix.add_apply, Matrix.smul_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      push_cast; ring)
  have hdMinus := hdec 3 mixMinus U hmixMinus hU 2 ![1 / 2, 1 / 2] ![ketMinus3, ketTwo3]
    (fun m ↦ by fin_cases m <;> norm_num) (by simp [Fin.sum_univ_two]; norm_num)
    (fun m ↦ by fin_cases m <;> simp [sum_normSq_ketMinus3, sum_normSq_ketTwo3])
    (by
      ext j i
      simp only [mixMinus, convexMix3, Matrix.add_apply, Matrix.smul_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      push_cast; ring)
  have heqPlus := congr_fun (congr_fun hdPlus 0) 0
  have heqMinus := congr_fun (congr_fun hdMinus 0) 0
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one] at heqPlus heqMinus
  change S.trans 3 mixPlus U 0 0 =
    1 / 2 * S.trans 3 ρPlus U 0 0 + 1 / 2 * S.trans 3 ρTwo U 0 0 at heqPlus
  change S.trans 3 mixMinus U 0 0 =
    1 / 2 * S.trans 3 ρMinus U 0 0 + 1 / 2 * S.trans 3 ρTwo U 0 0 at heqMinus
  rw [hSmixPlus, hSPlus] at heqPlus
  rw [hSmixMinus, hSMinus] at heqMinus
  linarith

/-- No hidden-variable theory simultaneously satisfies indifference, robustness, and decomposition
invariance. -/
theorem not_indifferent_robust_and_decompositionInvariant :
    ∀ S : HiddenVariableTheory, ¬ (IsIndifferent S ∧ IsRobust S ∧ IsDecompositionInvariant S) :=
  fun S ⟨hind, _, hdec⟩ ↦ not_indifferent_and_decompositionInvariant S ⟨hind, hdec⟩

private noncomputable def deltaSeq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

private lemma deltaSeq_pos (n : ℕ) : 0 < deltaSeq n := by rw [deltaSeq]; positivity

private lemma deltaSeq_le_one (n : ℕ) : deltaSeq n ≤ 1 := by
  rw [deltaSeq, div_le_iff₀ (by positivity)]; linarith

private lemma tendsto_deltaSeq : Filter.Tendsto deltaSeq Filter.atTop (nhds 0) := by
  refine ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
    (Filter.tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
  simp only [Function.comp_apply, deltaSeq]; push_cast; ring

private lemma tendsto_convexMix3_deltaSeq (ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℂ) :
    Filter.Tendsto (fun n ↦ convexMix3 (deltaSeq n) ρ₁ ρ₂) Filter.atTop (nhds ρ₂) := by
  have hδC : Filter.Tendsto (fun n ↦ (deltaSeq n : ℂ)) Filter.atTop (nhds 0) :=
    (Complex.continuous_ofReal.tendsto 0).comp tendsto_deltaSeq
  refine tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mpr fun i ↦ ?_
  have hlim : Filter.Tendsto
      (fun n ↦ (deltaSeq n : ℂ) * ρ₁ j i + ((1 : ℂ) - (deltaSeq n : ℂ)) * ρ₂ j i)
      Filter.atTop (nhds ((0 : ℂ) * ρ₁ j i + ((1 : ℂ) - (0 : ℂ)) * ρ₂ j i)) :=
    (hδC.mul_const (ρ₁ j i)).add ((tendsto_const_nhds.sub hδC).mul_const (ρ₂ j i))
  simp only [zero_mul, sub_zero, one_mul, zero_add] at hlim
  exact hlim.congr fun n ↦ by simp [convexMix3, Complex.ofReal_sub]

/-- For every indifferent hidden-variable theory, there exists a $3 \times 3$ unitary $U$ such
that the transition map $\rho \mapsto S(\rho, U)$ is not continuous on the set of $3 \times 3$
density matrices. -/
theorem exists_unitary_not_continuousOn_trans_of_isIndifferent (S : HiddenVariableTheory)
    (hind : IsIndifferent S) :
    ∃ U ∈ Matrix.unitaryGroup (Fin 3) ℂ,
      ¬ ContinuousOn (fun ρ ↦ S.trans 3 ρ U)
          {ρ : Matrix (Fin 3) (Fin 3) ℂ | ρ.IsDensityMatrix} := by
  refine ⟨hadamardPlusOne, hadamardPlusOne_mem_unitaryGroup, fun hcont ↦ ?_⟩
  let U := hadamardPlusOne
  let ρPlus := pureState ketPlus3
  let ρMinus := pureState ketMinus3
  let ρTwo := pureState ketTwo3
  have hρTwo : ρTwo.IsDensityMatrix := isDensityMatrix_pureState sum_normSq_ketTwo3
  let seqPlus : ℕ → Matrix (Fin 3) (Fin 3) ℂ := fun n ↦ convexMix3 (deltaSeq n) ρPlus ρTwo
  let seqMinus : ℕ → Matrix (Fin 3) (Fin 3) ℂ := fun n ↦ convexMix3 (deltaSeq n) ρMinus ρTwo
  have hmemPlus : ∀ n, seqPlus n ∈ {ρ : Matrix (Fin 3) (Fin 3) ℂ | ρ.IsDensityMatrix} := fun n ↦
    isDensityMatrix_convexMix3 (deltaSeq_pos n).le (deltaSeq_le_one n)
      (isDensityMatrix_pureState sum_normSq_ketPlus3) hρTwo
  have hmemMinus : ∀ n, seqMinus n ∈ {ρ : Matrix (Fin 3) (Fin 3) ℂ | ρ.IsDensityMatrix} := fun n ↦
    isDensityMatrix_convexMix3 (deltaSeq_pos n).le (deltaSeq_le_one n)
      (isDensityMatrix_pureState sum_normSq_ketMinus3) hρTwo
  have hvalPlus : ∀ n, S.trans 3 (seqPlus n) U 0 0 = 1 := fun n ↦
    trans_convexMix3_ketPlus3_zero_zero hind (deltaSeq_pos n) (deltaSeq_le_one n)
  have hvalMinus : ∀ n, S.trans 3 (seqMinus n) U 0 0 = 0 := fun n ↦
    trans_convexMix3_ketMinus3_zero_zero hind (deltaSeq_pos n) (deltaSeq_le_one n)
  have hcw := hcont.continuousWithinAt hρTwo
  have hlimPlusM := hcw.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    seqPlus (tendsto_convexMix3_deltaSeq ρPlus ρTwo) (Filter.Eventually.of_forall hmemPlus))
  have hlimMinusM := hcw.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    seqMinus (tendsto_convexMix3_deltaSeq ρMinus ρTwo) (Filter.Eventually.of_forall hmemMinus))
  have hlimPlus00 : Filter.Tendsto (fun n ↦ S.trans 3 (seqPlus n) U 0 0)
      Filter.atTop (nhds (S.trans 3 ρTwo U 0 0)) :=
    (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hlimPlusM) 0)) 0
  have hlimMinus00 : Filter.Tendsto (fun n ↦ S.trans 3 (seqMinus n) U 0 0)
      Filter.atTop (nhds (S.trans 3 ρTwo U 0 0)) :=
    (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hlimMinusM) 0)) 0
  simp_rw [hvalPlus] at hlimPlus00
  simp_rw [hvalMinus] at hlimMinus00
  have h1 : S.trans 3 ρTwo U 0 0 = 1 := tendsto_nhds_unique hlimPlus00 tendsto_const_nhds
  have h0 : S.trans 3 ρTwo U 0 0 = 0 := tendsto_nhds_unique hlimMinus00 tendsto_const_nhds
  linarith

end DecompositionInvarianceCounterexample

end Papers.arxiv_2609_14519
