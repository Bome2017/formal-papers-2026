module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Muñiz Subiñas, Alejandro Mata Ali,
   Jorge Martínez Martín, Miguel Franco Hernando, Javier Sedano, Ángel Miguel García-Vico,
   "Quantum-inspired Tensor Network for QUBO, QUDO and Tensor QUDO Problems with k-neighbors",
   arXiv:2603.28065, https://arxiv.org/abs/2603.28065. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for QUBO, QUDO, T-QUDO, Bra-Ket States, and Appendix A Tensors

Formalizes Section 2 (Problem Formulation, Bra-Ket Notation, and MeLoCoToN Formalism),
the Boltzmann factorization of Sections 3.1.1 and 3.3, and the elementary tensor
definitions of Appendix A of `arXiv:2603.28065`.

## Main definitions

* `Papers.arxiv_2603_28065.quboCost`, `qudoCost`, `tqudoCost`: QUBO, QUDO, and T-QUDO
  cost functions (`main.tex:140, 147, 153`).
* `Papers.arxiv_2603_28065.kNeighborQudoCost`, `kNeighborTqudoCost`: $k$-neighbors
  linear-chain cost functions (`main.tex:315, 363`).
* `Papers.arxiv_2603_28065.LocalHilbert`, `CompositeHilbert`, `basisKet`, `prodKet`:
  bra-ket state space and tensor-product basis (`main.tex:164-195`).
* `Papers.arxiv_2603_28065.boltzmannWeight`, `marginalWeight`,
  `normalizedMarginalWeight`, `condMarginalWeight`, `heaviside`, `bitContraction`:
  MeLoCoToN Boltzmann amplitudes, marginals, and binary extraction (`main.tex:202-271, 368-375`).
* `Papers.arxiv_2603_28065.plusTensor`, `partialTracePlusTensor`, `diagEvolTensor`,
  `lastRowCrossTensor`, `controlTensor`, `crossEvolTensor`: Appendix A elementary tensors
  (`main.tex:603-679`).

## Main results

* `qubo_linear_absorption`, `qudo_linear_not_absorbable`: absorption of linear terms in
  QUBO and its failure in QUDO for `d ≥ 3` (`main.tex:142, 145`).
* `quboCost_eq_tqudoCost`, `qudoCost_eq_tqudoCost`, `not_qudoCost_eq_pureQuadratic_tqudoCost`:
  embedding hierarchy into T-QUDO and discrepancy witness for `main.tex:155`.
* `finrank_compositeHilbert`, `product_state_expansion`, `superpositionState_expansion`,
  `diagEvolutionState_expansion`: Hilbert space dimension and tensor-product state expansions
  (`main.tex:170, 190, 234, 245`).
* `exp_neg_tau_qudoCost_eq_prod`, `exp_neg_tau_tqudoCost_eq_prod`: Boltzmann product
  factorization (`main.tex:254-262, 363`).
* `card_support_diagEvolTensor`, `card_support_controlTensor`,
  `card_support_lastRowCrossTensor`, `card_support_crossEvolTensor`: exact nonzero entry
  counts of Appendix A tensors (`main.tex:290`).
* `diagEvolTensorLiteral_ne_diagEvolTensor`: discrepancy witness for the misplaced
  parenthesis in Appendix A (`main.tex:636`).
-/

public section

namespace Papers.arxiv_2603_28065

open scoped BigOperators TensorProduct

/-! ### Section 2.1: QUBO, QUDO, T-QUDO, and $k$-neighbors Formulations -/

/-- A discrete assignment of `n` variables taking values in `{0, ..., d - 1}`. -/
abbrev Config (n d : ℕ) : Type := Fin n → Fin d

/-- QUBO cost function `C(x) = ∑_{i ≤ j} Q_{ij} x_i x_j` for binary `x ∈ {0, 1}^n`
(`main.tex:140`). -/
def quboCost {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Config n 2) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j),
    Q i j * ((x i : ℕ) : ℝ) * ((x j : ℕ) : ℝ)

/-- QUDO cost function `C(x) = ∑_{i ≤ j} Q_{ij} x_i x_j + ∑_i D_i x_i` for discrete
`x ∈ {0, ..., d - 1}^n` (`main.tex:147`). -/
def qudoCost {n d : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ) (x : Config n d) : ℝ :=
  (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j),
    Q i j * ((x i : ℕ) : ℝ) * ((x j : ℕ) : ℝ)) +
    ∑ i : Fin n, D i * ((x i : ℕ) : ℝ)

/-- Tensor QUDO (T-QUDO) cost function `C(x) = ∑_{i ≤ j} Q̂_{i,j,x_i,x_j}`
(`main.tex:153`). -/
def tqudoCost {n d : ℕ} (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (x : Config n d) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j),
    Qhat i j (x i) (x j)

/-- $k$-neighbors linear-chain QUDO cost function (`main.tex:315`), restricting pairwise
interactions to `0 ≤ j - i ≤ k`. -/
def kNeighborQudoCost {n d : ℕ} (k : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ)
    (x : Config n d) : ℝ :=
  (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j ∧ (j : ℕ) ≤ (i : ℕ) + k),
    Q i j * ((x i : ℕ) : ℝ) * ((x j : ℕ) : ℝ)) +
    ∑ i : Fin n, D i * ((x i : ℕ) : ℝ)

/-- $k$-neighbors linear-chain T-QUDO cost function (`main.tex:315, 360-363`). -/
def kNeighborTqudoCost {n d : ℕ} (k : ℕ) (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ)
    (x : Config n d) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j ∧ (j : ℕ) ≤ (i : ℕ) + k),
    Qhat i j (x i) (x j)

/-- Embedding of a QUBO matrix into a T-QUDO cost tensor (`main.tex:155`). -/
def quboToTqudo {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Fin n → Fin n → Fin 2 → Fin 2 → ℝ :=
  fun i j a b ↦ Q i j * ((a : ℕ) : ℝ) * ((b : ℕ) : ℝ)

/-- Embedding of a QUDO instance `(Q, D)` into a T-QUDO cost tensor, absorbing `D_i x_i`
into the diagonal slice `i = j` (`main.tex:155, 363`). -/
def qudoToTqudo {n d : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ) :
    Fin n → Fin n → Fin d → Fin d → ℝ :=
  fun i j a b ↦
    if i = j then Q i i * ((a : ℕ) : ℝ) * ((b : ℕ) : ℝ) + D i * ((a : ℕ) : ℝ)
    else Q i j * ((a : ℕ) : ℝ) * ((b : ℕ) : ℝ)

/-- Pure-quadratic tensor `Q̂_{i,j,a,b} = Q_{ij} a b` as written literally in `main.tex:155`. -/
def qudoToTqudoPureQuadratic {n d : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Fin n → Fin n → Fin d → Fin d → ℝ :=
  fun i j a b ↦ Q i j * ((a : ℕ) : ℝ) * ((b : ℕ) : ℝ)

/-- Restricting a T-QUDO cost tensor to $k$-neighbor interactions `j ≤ i + k`. -/
def kNeighborMask {n d : ℕ} (k : ℕ) (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) :
    Fin n → Fin n → Fin d → Fin d → ℝ :=
  fun i j a b ↦ if (j : ℕ) ≤ (i : ℕ) + k then Qhat i j a b else 0

/-- Expansion of `quboCost` as a sum over upper-triangular index pairs. -/
theorem quboCost_eq_sum {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Config n 2) :
    quboCost Q x = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j),
      Q i j * ((x i : ℕ) : ℝ) * ((x j : ℕ) : ℝ) := by
  rfl

/-- Expansion of `qudoCost` into its quadratic and linear sums. -/
theorem qudoCost_eq_sum {n d : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ)
    (x : Config n d) :
    qudoCost Q D x =
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j),
        Q i j * ((x i : ℕ) : ℝ) * ((x j : ℕ) : ℝ)) +
      ∑ i : Fin n, D i * ((x i : ℕ) : ℝ) := by
  rfl

/-- Expansion of `tqudoCost` as a sum over upper-triangular index pairs. -/
theorem tqudoCost_eq_sum {n d : ℕ} (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (x : Config n d) :
    tqudoCost Qhat x = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j),
      Qhat i j (x i) (x j) := by
  rfl

/-- Expansion of `kNeighborQudoCost` as a banded quadratic sum plus linear sum. -/
theorem kNeighborQudoCost_eq_sum {n d : ℕ} (k : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (D : Fin n → ℝ) (x : Config n d) :
    kNeighborQudoCost k Q D x =
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j ∧ (j : ℕ) ≤ (i : ℕ) + k),
        Q i j * ((x i : ℕ) : ℝ) * ((x j : ℕ) : ℝ)) +
      ∑ i : Fin n, D i * ((x i : ℕ) : ℝ) := by
  rfl

/-- Expansion of `kNeighborTqudoCost` as a banded upper-triangular tensor sum. -/
theorem kNeighborTqudoCost_eq_sum {n d : ℕ} (k : ℕ)
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (x : Config n d) :
    kNeighborTqudoCost k Qhat x =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j ∧ (j : ℕ) ≤ (i : ℕ) + k),
        Qhat i j (x i) (x j) := by
  rfl

/-- Offset-indexed form of `kNeighborQudoCost`, matching `∑_i ∑_{r=0}^k Q_{i,i+r} x_i x_{i+r}`
with out-of-range terms omitted (`main.tex:315`). -/
theorem kNeighborQudoCost_eq_offset_sum {n d : ℕ} (k : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (D : Fin n → ℝ) (x : Config n d) :
    kNeighborQudoCost k Q D x =
      (∑ i : Fin n, ∑ r ∈ Finset.range (k + 1),
        if h : (i : ℕ) + r < n then
          Q i ⟨(i : ℕ) + r, h⟩ * ((x i : ℕ) : ℝ) * ((x ⟨(i : ℕ) + r, h⟩ : ℕ) : ℝ)
        else 0) +
      ∑ i : Fin n, D i * ((x i : ℕ) : ℝ) := by
  unfold kNeighborQudoCost
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfilt :
      ∑ r ∈ Finset.range (k + 1),
        (if h : (i : ℕ) + r < n then
          Q i ⟨(i : ℕ) + r, h⟩ * ((x i : ℕ) : ℝ) * ((x ⟨(i : ℕ) + r, h⟩ : ℕ) : ℝ)
         else 0) =
      ∑ r ∈ (Finset.range (k + 1)).filter (fun r ↦ (i : ℕ) + r < n),
        if h : (i : ℕ) + r < n then
          Q i ⟨(i : ℕ) + r, h⟩ * ((x i : ℕ) : ℝ) * ((x ⟨(i : ℕ) + r, h⟩ : ℕ) : ℝ)
        else 0 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnot ↦ ?_
    simp only [Finset.mem_filter] at hnot
    have hlt : ¬((i : ℕ) + r < n) := fun h ↦ hnot ⟨hr, h⟩
    simp [hlt]
  rw [hfilt]
  refine Finset.sum_bij (fun j _ ↦ (j : ℕ) - (i : ℕ)) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
    refine ⟨?_, ?_⟩ <;> omega
  · intro j₁ hj₁ j₂ hj₂ hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    exact Fin.ext (by omega)
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    refine ⟨⟨(i : ℕ) + r, hr.2⟩, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hlt : (i : ℕ) + ((j : ℕ) - (i : ℕ)) < n := by omega
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    have hfin : (⟨(i : ℕ) + ((j : ℕ) - (i : ℕ)), hlt⟩ : Fin n) = j := by
      apply Fin.ext
      change (i : ℕ) + ((j : ℕ) - (i : ℕ)) = (j : ℕ)
      have hij : (i : ℕ) ≤ (j : ℕ) := hj.1
      omega
    rw [hfin]

/-- Evaluation of `quboToTqudo` at arbitrary indices and values. -/
theorem quboToTqudo_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) (a b : Fin 2) :
    quboToTqudo Q i j a b = Q i j * ((a : ℕ) : ℝ) * ((b : ℕ) : ℝ) := by
  rfl

/-- Evaluation of `qudoToTqudo` on the diagonal `i = j`. -/
theorem qudoToTqudo_diag {n d : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ)
    (i : Fin n) (a b : Fin d) :
    qudoToTqudo Q D i i a b = Q i i * ((a : ℕ) : ℝ) * ((b : ℕ) : ℝ) + D i * ((a : ℕ) : ℝ) := by
  simp [qudoToTqudo]

/-- Evaluation of `qudoToTqudo` off the diagonal `i ≠ j`. -/
theorem qudoToTqudo_offDiag {n d : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ)
    {i j : Fin n} (hij : i ≠ j) (a b : Fin d) :
    qudoToTqudo Q D i j a b = Q i j * ((a : ℕ) : ℝ) * ((b : ℕ) : ℝ) := by
  simp [qudoToTqudo, hij]

/-- Evaluation of `kNeighborMask`. -/
theorem kNeighborMask_apply {n d : ℕ} (k : ℕ)
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (i j : Fin n) (a b : Fin d) :
    kNeighborMask k Qhat i j a b = if (j : ℕ) ≤ (i : ℕ) + k then Qhat i j a b else 0 := by
  rfl

/-- Binary variables satisfy `x^2 = x` (`main.tex:142`). -/
theorem qubo_sq_eq_self (a : Fin 2) : ((a : ℕ) : ℝ) ^ 2 = ((a : ℕ) : ℝ) := by
  fin_cases a <;> norm_num

/-- In QUBO (`d = 2`), any linear term `∑ D_i x_i` is absorbed into the diagonal of `Q`
(`main.tex:142`). -/
theorem qubo_linear_absorption {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ)
    (x : Config n 2) :
    qudoCost Q D x = quboCost (Q + Matrix.diagonal D) x := by
  classical
  unfold qudoCost quboCost
  have hdiag : ∀ i : Fin n,
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j),
        (Q + Matrix.diagonal D) i j * ((x i : ℕ) : ℝ) * ((x j : ℕ) : ℝ) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j),
        Q i j * ((x i : ℕ) : ℝ) * ((x j : ℕ) : ℝ)) +
        D i * ((x i : ℕ) : ℝ) := by
    intro i
    have hsplit : ∀ j : Fin n,
        (Q + Matrix.diagonal D) i j * ((x i : ℕ) : ℝ) * ((x j : ℕ) : ℝ) =
        Q i j * ((x i : ℕ) : ℝ) * ((x j : ℕ) : ℝ) +
        (if i = j then D i * ((x i : ℕ) : ℝ) * ((x j : ℕ) : ℝ) else 0) := by
      intro j
      by_cases hij : i = j
      · subst hij; simp [Matrix.diagonal]; ring
      · simp [Matrix.diagonal, hij]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_ite_eq]
    have hi : i ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j) := by simp
    simp only [hi, ↓reduceIte]
    have hsq : ((x i : ℕ) : ℝ) * ((x i : ℕ) : ℝ) = ((x i : ℕ) : ℝ) := by
      simpa [sq] using qubo_sq_eq_self (x i)
    calc
      D i * ((x i : ℕ) : ℝ) * ((x i : ℕ) : ℝ)
          = D i * (((x i : ℕ) : ℝ) * ((x i : ℕ) : ℝ)) := by ring
      _ = D i * ((x i : ℕ) : ℝ) := by rw [hsq]
  simp_rw [hdiag, Finset.sum_add_distrib]

/-- Adding a diagonal matrix preserves symmetry of `Q` (`main.tex:142`). -/
theorem qubo_linear_absorption_symm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (D : Fin n → ℝ) : (Q + Matrix.diagonal D).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.diagonal_apply]
  have hQij : Q j i = Q i j := congrFun (congrFun hQ i) j
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij, Ne.symm hij, hQij]

/-- For QUDO with `d ≥ 3`, a nonzero linear term `D` cannot be absorbed into any purely
quadratic matrix `Q'` (`main.tex:145`). -/
theorem qudo_linear_not_absorbable {n d : ℕ} (hd : 3 ≤ d) (Q : Matrix (Fin n) (Fin n) ℝ)
    {D : Fin n → ℝ} (hD : ∃ i : Fin n, D i ≠ 0) :
    ¬ ∃ Q' : Matrix (Fin n) (Fin n) ℝ, ∀ x : Config n d, qudoCost Q D x = qudoCost Q' 0 x := by
  classical
  rintro ⟨Q', hEq⟩
  obtain ⟨i₀, hi₀⟩ := hD
  let x1 : Config n d := fun i ↦ if i = i₀ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  let x2 : Config n d := fun i ↦ if i = i₀ then ⟨2, by omega⟩ else ⟨0, by omega⟩
  have hsingle : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (L : Fin n → ℝ) (v : Fin d),
      qudoCost M L (fun i ↦ if i = i₀ then v else ⟨0, by omega⟩) =
        M i₀ i₀ * ((v : ℕ) : ℝ) ^ 2 + L i₀ * ((v : ℕ) : ℝ) := by
    intro M L v
    unfold qudoCost
    congr 1
    · rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single i₀]
        · simp [sq, mul_assoc]
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (by simp) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [hi]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    · rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ i₀) h
  have h1 := hEq x1
  have h2 := hEq x2
  rw [hsingle Q D ⟨1, by omega⟩, hsingle Q' 0 ⟨1, by omega⟩] at h1
  rw [hsingle Q D ⟨2, by omega⟩, hsingle Q' 0 ⟨2, by omega⟩] at h2
  simp only [Pi.zero_apply, zero_mul, add_zero] at h1 h2
  norm_num at h1 h2
  apply hi₀
  linarith

/-- QUBO is the `d = 2, D = 0` specialization of QUDO (`main.tex:140, 147`). -/
theorem quboCost_eq_qudoCost_zero {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Config n 2) :
    quboCost Q x = qudoCost Q 0 x := by
  simp [quboCost, qudoCost]

/-- QUBO is an exact special case of T-QUDO via `quboToTqudo` (`main.tex:155`). -/
theorem quboCost_eq_tqudoCost {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Config n 2) :
    quboCost Q x = tqudoCost (quboToTqudo Q) x := by
  rfl

/-- QUDO is an exact special case of T-QUDO via `qudoToTqudo` (`main.tex:155, 363`). -/
theorem qudoCost_eq_tqudoCost {n d : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ)
    (x : Config n d) :
    qudoCost Q D x = tqudoCost (qudoToTqudo Q D) x := by
  classical
  unfold qudoCost tqudoCost qudoToTqudo
  have hrow : ∀ i : Fin n,
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j),
        (if i = j then Q i i * ((x i : ℕ) : ℝ) * ((x j : ℕ) : ℝ) + D i * ((x i : ℕ) : ℝ)
         else Q i j * ((x i : ℕ) : ℝ) * ((x j : ℕ) : ℝ)) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j),
        Q i j * ((x i : ℕ) : ℝ) * ((x j : ℕ) : ℝ)) +
        D i * ((x i : ℕ) : ℝ) := by
    intro i
    have hsplit : ∀ j : Fin n,
        (if i = j then Q i i * ((x i : ℕ) : ℝ) * ((x j : ℕ) : ℝ) + D i * ((x i : ℕ) : ℝ)
         else Q i j * ((x i : ℕ) : ℝ) * ((x j : ℕ) : ℝ)) =
        Q i j * ((x i : ℕ) : ℝ) * ((x j : ℕ) : ℝ) +
        (if i = j then D i * ((x i : ℕ) : ℝ) else 0) := by
      intro j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_ite_eq]
    have hi : i ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j) := by simp
    simp [hi]
  simp_rw [hrow, Finset.sum_add_distrib]

/-- Discrepancy witness for `main.tex:155`: setting `Q̂_{i,j,a,b} = Q_{ij} a b` omits the
linear QUDO term `∑ D_i x_i` whenever `D ≠ 0`. -/
theorem not_qudoCost_eq_pureQuadratic_tqudoCost :
    ∃ (Q : Matrix (Fin 1) (Fin 1) ℝ) (D : Fin 1 → ℝ) (x : Config 1 2),
      Q.IsSymm ∧ qudoCost Q D x ≠ tqudoCost (qudoToTqudoPureQuadratic Q) x := by
  refine ⟨0, fun _ ↦ 1, fun _ ↦ 1, Matrix.isSymm_zero, ?_⟩
  simp [qudoCost, tqudoCost, qudoToTqudoPureQuadratic]

/-- $k$-neighbors QUDO is an exact special case of $k$-neighbors T-QUDO via `qudoToTqudo`. -/
theorem kNeighborQudoCost_eq_kNeighborTqudoCost {n d : ℕ} (k : ℕ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ) (x : Config n d) :
    kNeighborQudoCost k Q D x = kNeighborTqudoCost k (qudoToTqudo Q D) x := by
  classical
  unfold kNeighborQudoCost kNeighborTqudoCost qudoToTqudo
  have hrow : ∀ i : Fin n,
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j ∧ (j : ℕ) ≤ (i : ℕ) + k),
        (if i = j then Q i i * ((x i : ℕ) : ℝ) * ((x j : ℕ) : ℝ) + D i * ((x i : ℕ) : ℝ)
         else Q i j * ((x i : ℕ) : ℝ) * ((x j : ℕ) : ℝ)) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j ∧ (j : ℕ) ≤ (i : ℕ) + k),
        Q i j * ((x i : ℕ) : ℝ) * ((x j : ℕ) : ℝ)) +
        D i * ((x i : ℕ) : ℝ) := by
    intro i
    have hsplit : ∀ j : Fin n,
        (if i = j then Q i i * ((x i : ℕ) : ℝ) * ((x j : ℕ) : ℝ) + D i * ((x i : ℕ) : ℝ)
         else Q i j * ((x i : ℕ) : ℝ) * ((x j : ℕ) : ℝ)) =
        Q i j * ((x i : ℕ) : ℝ) * ((x j : ℕ) : ℝ) +
        (if i = j then D i * ((x i : ℕ) : ℝ) else 0) := by
      intro j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_ite_eq]
    have hi : i ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j ∧ (j : ℕ) ≤ (i : ℕ) + k) := by
      simp
    simp [hi]
  simp_rw [hrow, Finset.sum_add_distrib]

/-- $k$-neighbors T-QUDO equals general T-QUDO with masked interactions `kNeighborMask k Qhat`. -/
theorem kNeighborTqudoCost_eq_tqudoCost_mask {n d : ℕ} (k : ℕ)
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (x : Config n d) :
    kNeighborTqudoCost k Qhat x = tqudoCost (kNeighborMask k Qhat) x := by
  unfold kNeighborTqudoCost tqudoCost kNeighborMask
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp

/-- If `Q` has bandwidth `k` (`j > i + k → Q i j = 0`), then `kNeighborQudoCost` coincides with
general `qudoCost`. -/
theorem kNeighborQudoCost_eq_qudoCost_of_banded {n d : ℕ} (k : ℕ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ)
    (hband : ∀ i j : Fin n, i ≤ j → (i : ℕ) + k < (j : ℕ) → Q i j = 0)
    (x : Config n d) :
    kNeighborQudoCost k Q D x = qudoCost Q D x := by
  unfold kNeighborQudoCost qudoCost
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_subset ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.1
  · intro j hj hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hnot
    have hgt : (i : ℕ) + k < (j : ℕ) := by omega
    simp [hband i j hj hgt]

/-- When `n ≤ k + 1`, the $k$-neighbors QUDO problem coincides with the general QUDO problem. -/
theorem kNeighborQudoCost_eq_qudoCost_of_le {n d : ℕ} {k : ℕ} (hnk : n ≤ k + 1)
    (Q : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ) (x : Config n d) :
    kNeighborQudoCost k Q D x = qudoCost Q D x := by
  refine kNeighborQudoCost_eq_qudoCost_of_banded k Q D ?_ x
  intro i j _ hgt
  omega

/-- Diagonal plus strictly-upper-triangular decomposition of `tqudoCost`. -/
theorem tqudoCost_eq_diag_add_strictUpper {n d : ℕ}
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (x : Config n d) :
    tqudoCost Qhat x =
      (∑ i : Fin n, Qhat i i (x i) (x i)) +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
        Qhat i j (x i) (x j) := by
  unfold tqudoCost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdisj : i ∉ Finset.univ.filter (fun j : Fin n ↦ i < j) := by simp
  have hins : insert i (Finset.univ.filter (fun j : Fin n ↦ i < j)) =
      Finset.univ.filter (fun j : Fin n ↦ i ≤ j) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.elim (fun h ↦ h ▸ le_rfl) le_of_lt,
      fun h ↦ (eq_or_lt_of_le h).imp Eq.symm id⟩
  rw [← hins, Finset.sum_insert hdisj]

/-- Diagonal plus strictly-upper-triangular decomposition of `qudoCost`. -/
theorem qudoCost_eq_diag_add_strictUpper {n d : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (D : Fin n → ℝ) (x : Config n d) :
    qudoCost Q D x =
      (∑ i : Fin n, (Q i i * ((x i : ℕ) : ℝ) ^ 2 + D i * ((x i : ℕ) : ℝ))) +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
        Q i j * ((x i : ℕ) : ℝ) * ((x j : ℕ) : ℝ) := by
  rw [qudoCost_eq_tqudoCost, tqudoCost_eq_diag_add_strictUpper]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [qudoToTqudo_diag]; ring
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact qudoToTqudo_offDiag Q D (ne_of_lt hj) (x i) (x j)

/-! ### Section 2.2: Bra-Ket Notation and Composite Hilbert Space -/

/-- Local $d$-dimensional complex Hilbert space `ℋ_d = ℂ^d` (`main.tex:164`). -/
abbrev LocalHilbert (d : ℕ) : Type := EuclideanSpace ℂ (Fin d)

/-- Composite tensor-product Hilbert space `ℋ = ⨂_{i=0}^{n-1} ℋ_{d_i}` (`main.tex:168`). -/
abbrev CompositeHilbert {n : ℕ} (d : Fin n → ℕ) : Type :=
  ⨂[ℂ] i : Fin n, LocalHilbert (d i)

/-- Standard orthonormal basis ket `|x⟩ ∈ ℋ_d` (`main.tex:164`). -/
noncomputable def basisKet {d : ℕ} (x : Fin d) : LocalHilbert d :=
  EuclideanSpace.basisFun (Fin d) ℂ x

/-- Standard tensor-product basis of `CompositeHilbert d` (`main.tex:173-174`). -/
noncomputable def compositeBasis {n : ℕ} (d : Fin n → ℕ) :
    Module.Basis ((i : Fin n) → Fin (d i)) ℂ (CompositeHilbert d) :=
  _root_.Basis.piTensorProduct (fun i ↦ (EuclideanSpace.basisFun (Fin (d i)) ℂ).toBasis)

/-- Standard product basis ket `|x_0 x_1 ... x_{n-1}⟩ = ⨂_i |x_i⟩` (`main.tex:174`). -/
noncomputable def prodKet {n : ℕ} {d : Fin n → ℕ} (x : (i : Fin n) → Fin (d i)) :
    CompositeHilbert d :=
  compositeBasis d x

/-- Product basis ket equals the multilinear tensor product of local basis kets
(`main.tex:174`). -/
theorem prodKet_eq_tprod {n : ℕ} {d : Fin n → ℕ} (x : (i : Fin n) → Fin (d i)) :
    prodKet x = PiTensorProduct.tprod ℂ (fun i ↦ basisKet (x i)) := by
  simp [prodKet, compositeBasis, basisKet, _root_.Basis.piTensorProduct_apply]

/-- Dimension of the composite Hilbert space: `dim(ℋ) = ∏_{i=0}^{n-1} d_i`
(`main.tex:170`). -/
theorem finrank_compositeHilbert {n : ℕ} (d : Fin n → ℕ) :
    Module.finrank ℂ (CompositeHilbert d) = ∏ i : Fin n, d i := by
  rw [Module.finrank_eq_card_basis (compositeBasis d), Fintype.card_pi]
  simp

/-- Expansion of a separable product state in the standard tensor-product basis
(`main.tex:190`). -/
theorem product_state_expansion {n : ℕ} {d : Fin n → ℕ}
    (α : (i : Fin n) → Fin (d i) → ℂ) :
    PiTensorProduct.tprod ℂ (fun i : Fin n ↦ ∑ x : Fin (d i), α i x • basisKet x) =
      ∑ x : (i : Fin n) → Fin (d i), (∏ i : Fin n, α i (x i)) • prodKet x := by
  classical
  rw [MultilinearMap.map_sum_finset]
  have hpi : Fintype.piFinset (fun i : Fin n ↦ (Finset.univ : Finset (Fin (d i)))) =
      Finset.univ := by
    ext x; simp
  rw [hpi]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [MultilinearMap.map_smul_univ, prodKet_eq_tprod]
  simp only [RingHom.id_apply]

/-- Uniform superposition layer `|ψ_0⟩ = ⨂_i (∑_{x_i} |x_i⟩) = ∑_x |x⟩` (`main.tex:234-238`). -/
theorem superpositionState_expansion (n d : ℕ) :
    PiTensorProduct.tprod ℂ (fun _ : Fin n ↦ ∑ x : Fin d, basisKet x) =
      ∑ x : Config n d, prodKet (d := fun _ ↦ d) x := by
  have h := product_state_expansion (d := fun _ : Fin n ↦ d) (fun _ _ ↦ (1 : ℂ))
  simpa using h

/-- Diagonal imaginary-time evolution layer `|ψ_1⟩` (`main.tex:245`). -/
theorem diagEvolutionState_expansion {n d : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (D : Fin n → ℝ) (τ : ℝ) :
    PiTensorProduct.tprod ℂ
        (fun i : Fin n ↦ ∑ x : Fin d,
          ((Real.exp (-τ * (Q i i * ((x : ℕ) : ℝ) ^ 2 + D i * ((x : ℕ) : ℝ))) : ℝ) : ℂ) •
            basisKet x) =
      ∑ x : Config n d,
        ((Real.exp (-τ * ∑ i : Fin n,
          (Q i i * ((x i : ℕ) : ℝ) ^ 2 + D i * ((x i : ℕ) : ℝ))) : ℝ) : ℂ) •
          prodKet (d := fun _ ↦ d) x := by
  rw [product_state_expansion]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  rw [← Complex.ofReal_prod, ← Real.exp_sum, Finset.mul_sum]

/-! ### Section 2.3 & 3.1.1: Boltzmann Factors, Marginals, and Bit Contraction -/

/-- Diagonal imaginary-time evolution factor `ϕ_{ii}(a) = exp(-τ (Q_{ii} a^2 + D_i a))`
(`main.tex:258`). -/
noncomputable def phiDiag {n d : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ)
    (τ : ℝ) (i : Fin n) (a : Fin d) : ℝ :=
  Real.exp (-τ * (Q i i * ((a : ℕ) : ℝ) ^ 2 + D i * ((a : ℕ) : ℝ)))

/-- Cross-interaction imaginary-time evolution factor `ϕ_{ij}(a, b) = exp(-τ Q_{ij} a b)`
(`main.tex:261`). -/
noncomputable def phiCross {n d : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ)
    (i j : Fin n) (a b : Fin d) : ℝ :=
  Real.exp (-τ * (Q i j * ((a : ℕ) : ℝ) * ((b : ℕ) : ℝ)))

/-- T-QUDO diagonal evolution factor `ϕ_{ii}(a) = exp(-τ Q̂_{i,i,a,a})` (`main.tex:363`). -/
noncomputable def phiDiagTqudo {n d : ℕ} (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ)
    (τ : ℝ) (i : Fin n) (a : Fin d) : ℝ :=
  Real.exp (-τ * Qhat i i a a)

/-- T-QUDO cross-interaction evolution factor `ϕ_{ij}(a, b) = exp(-τ Q̂_{i,j,a,b})`
(`main.tex:363`). -/
noncomputable def phiCrossTqudo {n d : ℕ} (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ)
    (τ : ℝ) (i j : Fin n) (a b : Fin d) : ℝ :=
  Real.exp (-τ * Qhat i j a b)

/-- Positivity of `phiDiag`. -/
theorem phiDiag_pos {n d : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ)
    (τ : ℝ) (i : Fin n) (a : Fin d) : 0 < phiDiag Q D τ i a :=
  Real.exp_pos _

/-- Positivity of `phiCross`. -/
theorem phiCross_pos {n d : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ)
    (i j : Fin n) (a b : Fin d) : 0 < phiCross Q τ i j a b :=
  Real.exp_pos _

/-- Positivity of `phiDiagTqudo`. -/
theorem phiDiagTqudo_pos {n d : ℕ} (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ)
    (τ : ℝ) (i : Fin n) (a : Fin d) : 0 < phiDiagTqudo Qhat τ i a :=
  Real.exp_pos _

/-- Positivity of `phiCrossTqudo`. -/
theorem phiCrossTqudo_pos {n d : ℕ} (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ)
    (τ : ℝ) (i j : Fin n) (a b : Fin d) : 0 < phiCrossTqudo Qhat τ i j a b :=
  Real.exp_pos _

/-- Evaluation of `phiDiagTqudo`. -/
theorem phiDiagTqudo_eq {n d : ℕ} (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ)
    (τ : ℝ) (i : Fin n) (a : Fin d) :
    phiDiagTqudo Qhat τ i a = Real.exp (-τ * Qhat i i a a) := by
  rfl

/-- Evaluation of `phiCrossTqudo`. -/
theorem phiCrossTqudo_eq {n d : ℕ} (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ)
    (τ : ℝ) (i j : Fin n) (a b : Fin d) :
    phiCrossTqudo Qhat τ i j a b = Real.exp (-τ * Qhat i j a b) := by
  rfl

/-- Compatibility of `phiDiag` with `phiDiagTqudo ∘ qudoToTqudo`. -/
theorem phiDiag_eq_phiDiagTqudo {n d : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ)
    (τ : ℝ) (i : Fin n) (a : Fin d) :
    phiDiag Q D τ i a = phiDiagTqudo (qudoToTqudo Q D) τ i a := by
  unfold phiDiag phiDiagTqudo
  rw [qudoToTqudo_diag]
  ring_nf

/-- Compatibility of `phiCross` with `phiCrossTqudo ∘ qudoToTqudo` for `i ≠ j`. -/
theorem phiCross_eq_phiCrossTqudo {n d : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ)
    (τ : ℝ) {i j : Fin n} (hij : i ≠ j) (a b : Fin d) :
    phiCross Q τ i j a b = phiCrossTqudo (qudoToTqudo Q D) τ i j a b := by
  unfold phiCross phiCrossTqudo
  rw [qudoToTqudo_offDiag Q D hij]

/-- Exact Boltzmann factorization for T-QUDO (`main.tex:254, 363`). -/
theorem exp_neg_tau_tqudoCost_eq_prod {n d : ℕ}
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ) (x : Config n d) :
    Real.exp (-τ * tqudoCost Qhat x) =
      ∏ i : Fin n, (phiDiagTqudo Qhat τ i (x i) *
        ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          phiCrossTqudo Qhat τ i j (x i) (x j)) := by
  rw [tqudoCost_eq_diag_add_strictUpper, mul_add, Real.exp_add]
  simp only [phiDiagTqudo, phiCrossTqudo, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.mul_sum]

/-- Exact Boltzmann factorization for QUDO (`main.tex:254-262`). -/
theorem exp_neg_tau_qudoCost_eq_prod {n d : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (D : Fin n → ℝ) (τ : ℝ) (x : Config n d) :
    Real.exp (-τ * qudoCost Q D x) =
      ∏ i : Fin n, (phiDiag Q D τ i (x i) *
        ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          phiCross Q τ i j (x i) (x j)) := by
  rw [qudoCost_eq_tqudoCost, exp_neg_tau_tqudoCost_eq_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [phiDiag_eq_phiDiagTqudo]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact (phiCross_eq_phiCrossTqudo Q D τ (ne_of_lt hj) (x i) (x j)).symm

/-- Boltzmann amplitude `e^{-τ C(x)}` (`main.tex:202, 228`). -/
noncomputable def boltzmannWeight {n d : ℕ} (C : Config n d → ℝ) (τ : ℝ)
    (x : Config n d) : ℝ :=
  Real.exp (-τ * C x)

/-- Marginal weight `ω^r_j(τ) = ∑_{x | x_r = j} e^{-τ C(x)}` (`main.tex:206, 270, 368`). -/
noncomputable def marginalWeight {n d : ℕ} (C : Config n d → ℝ) (τ : ℝ)
    (r : Fin n) (j : Fin d) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : Config n d ↦ x r = j), Real.exp (-τ * C x)

/-- Partition function `Z(τ) = ∑_x e^{-τ C(x)}`. -/
noncomputable def partitionFunction {n d : ℕ} (C : Config n d → ℝ) (τ : ℝ) : ℝ :=
  ∑ x : Config n d, Real.exp (-τ * C x)

/-- Normalized marginal probability `ω̃^r_j(τ) = ω^r_j(τ) / Z(τ)`. -/
noncomputable def normalizedMarginalWeight {n d : ℕ} (C : Config n d → ℝ) (τ : ℝ)
    (r : Fin n) (j : Fin d) : ℝ :=
  marginalWeight C τ r j / partitionFunction C τ

/-- Conditioned marginal weight for variable `m` given fixed prefix values `pref` on
variables `0, ..., m - 1` (`main.tex:209, 272`). -/
noncomputable def condMarginalWeight {n d : ℕ} (C : Config n d → ℝ) (τ : ℝ)
    {m : ℕ} (hm : m < n) (pref : Fin m → Fin d) (j : Fin d) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : Config n d ↦
      (∀ i : Fin m, x ⟨i.val, lt_trans i.isLt hm⟩ = pref i) ∧ x ⟨m, hm⟩ = j),
    Real.exp (-τ * C x)

/-- Heaviside step function `H(y) = 1` if `y > 0`, `0` otherwise (`main.tex:214, 373`). -/
noncomputable def heaviside (y : ℝ) : ℝ :=
  if 0 < y then 1 else 0

/-- The `b`-th binary bit of a discrete value `a ∈ {0, ..., d - 1}` as a real `0` or `1`
(`main.tex:371-373`). -/
def bitVal {d : ℕ} (a : Fin d) (b : ℕ) : ℝ :=
  if a.val.testBit b then 1 else 0

/-- Binary extraction contraction `Ω_{r,b}(τ)` obtained by contracting `ω^r(τ)` with
`(-1, 1)` on the `b`-th bit of variable `r` (`main.tex:208, 373-375`). -/
noncomputable def bitContraction {n d : ℕ} (C : Config n d → ℝ) (τ : ℝ)
    (r : Fin n) (b : ℕ) : ℝ :=
  ∑ j : Fin d, (if j.val.testBit b then (1 : ℝ) else -1) * marginalWeight C τ r j

/-- Evaluation of `boltzmannWeight`. -/
theorem boltzmannWeight_eq {n d : ℕ} (C : Config n d → ℝ) (τ : ℝ) (x : Config n d) :
    boltzmannWeight C τ x = Real.exp (-τ * C x) := by
  rfl

/-- Evaluation of `marginalWeight` as a filtered Boltzmann sum. -/
theorem marginalWeight_eq_sum {n d : ℕ} (C : Config n d → ℝ) (τ : ℝ) (r : Fin n) (j : Fin d) :
    marginalWeight C τ r j =
      ∑ x ∈ Finset.univ.filter (fun x : Config n d ↦ x r = j), Real.exp (-τ * C x) := by
  rfl

/-- Evaluation of `partitionFunction`. -/
theorem partitionFunction_eq_sum {n d : ℕ} (C : Config n d → ℝ) (τ : ℝ) :
    partitionFunction C τ = ∑ x : Config n d, Real.exp (-τ * C x) := by
  rfl

/-- Evaluation of `normalizedMarginalWeight`. -/
theorem normalizedMarginalWeight_eq {n d : ℕ} (C : Config n d → ℝ) (τ : ℝ)
    (r : Fin n) (j : Fin d) :
    normalizedMarginalWeight C τ r j = marginalWeight C τ r j / partitionFunction C τ := by
  rfl

/-- Evaluation of `condMarginalWeight`. -/
theorem condMarginalWeight_eq_sum {n d : ℕ} (C : Config n d → ℝ) (τ : ℝ)
    {m : ℕ} (hm : m < n) (pref : Fin m → Fin d) (j : Fin d) :
    condMarginalWeight C τ hm pref j =
      ∑ x ∈ Finset.univ.filter (fun x : Config n d ↦
          (∀ i : Fin m, x ⟨i.val, lt_trans i.isLt hm⟩ = pref i) ∧ x ⟨m, hm⟩ = j),
        Real.exp (-τ * C x) := by
  rfl

/-- `heaviside y = 1` for strictly positive `y`. -/
theorem heaviside_of_pos {y : ℝ} (hy : 0 < y) : heaviside y = 1 := by
  simp [heaviside, hy]

/-- `heaviside y = 0` for nonpositive `y`. -/
theorem heaviside_of_nonpos {y : ℝ} (hy : y ≤ 0) : heaviside y = 0 := by
  simp [heaviside, not_lt.mpr hy]

/-- Evaluation of `bitVal`. -/
theorem bitVal_eq {d : ℕ} (a : Fin d) (b : ℕ) :
    bitVal a b = if a.val.testBit b then 1 else 0 := by
  rfl

/-- Evaluation of `bitContraction` as the signed sum over bit `b` of `x r`. -/
theorem bitContraction_eq_sub {n d : ℕ} (C : Config n d → ℝ) (τ : ℝ) (r : Fin n) (b : ℕ) :
    bitContraction C τ r b =
      (∑ x ∈ Finset.univ.filter (fun x : Config n d ↦ (x r).val.testBit b = true),
        Real.exp (-τ * C x)) -
      (∑ x ∈ Finset.univ.filter (fun x : Config n d ↦ (x r).val.testBit b = false),
        Real.exp (-τ * C x)) := by
  unfold bitContraction marginalWeight
  have hfiber : ∀ v : Bool,
      ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val.testBit b = v),
        ∑ x ∈ Finset.univ.filter (fun x : Config n d ↦ x r = j), Real.exp (-τ * C x) =
      ∑ x ∈ Finset.univ.filter (fun x : Config n d ↦ (x r).val.testBit b = v),
        Real.exp (-τ * C x) := by
    intro v
    have hmap := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun x : Config n d ↦ (x r).val.testBit b = v))
      (t := Finset.univ.filter (fun j : Fin d ↦ j.val.testBit b = v))
      (g := fun x : Config n d ↦ x r)
      (f := fun x : Config n d ↦ Real.exp (-τ * C x))
      (fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx)
    rw [← hmap]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨fun h ↦ ⟨h ▸ hj, h⟩, fun h ↦ h.2⟩
  rw [← hfiber true, ← hfiber false, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin d ↦ j.val.testBit b = true)]
  have hfalse : Finset.univ.filter (fun j : Fin d ↦ ¬(j.val.testBit b = true)) =
      Finset.univ.filter (fun j : Fin d ↦ j.val.testBit b = false) := by
    ext j; simp
  rw [hfalse, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp [hj]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp [hj]

/-- Sum of `marginalWeight` over all `j : Fin d` equals `partitionFunction`. -/
theorem sum_marginalWeight_eq_partitionFunction {n d : ℕ} (C : Config n d → ℝ) (τ : ℝ)
    (r : Fin n) :
    ∑ j : Fin d, marginalWeight C τ r j = partitionFunction C τ := by
  unfold marginalWeight partitionFunction
  exact Finset.sum_fiberwise Finset.univ (fun x : Config n d ↦ x r) (fun x ↦ Real.exp (-τ * C x))

/-- Positivity of `partitionFunction` when `d > 0`. -/
theorem partitionFunction_pos {n d : ℕ} [NeZero d] (C : Config n d → ℝ) (τ : ℝ) :
    0 < partitionFunction C τ := by
  unfold partitionFunction
  refine Finset.sum_pos (fun x _ ↦ Real.exp_pos _) ?_
  exact ⟨fun _ ↦ 0, Finset.mem_univ _⟩

/-- Positivity of `marginalWeight` when `d > 0`. -/
theorem marginalWeight_pos {n d : ℕ} [NeZero d] (C : Config n d → ℝ) (τ : ℝ)
    (r : Fin n) (j : Fin d) :
    0 < marginalWeight C τ r j := by
  classical
  unfold marginalWeight
  refine Finset.sum_pos (fun x _ ↦ Real.exp_pos _) ?_
  refine ⟨fun i ↦ if i = r then j else 0, ?_⟩
  simp

/-- Positivity of `condMarginalWeight` when `d > 0`. -/
theorem condMarginalWeight_pos {n d : ℕ} [NeZero d] (C : Config n d → ℝ) (τ : ℝ)
    {m : ℕ} (hm : m < n) (pref : Fin m → Fin d) (j : Fin d) :
    0 < condMarginalWeight C τ hm pref j := by
  unfold condMarginalWeight
  refine Finset.sum_pos (fun x _ ↦ Real.exp_pos _) ?_
  refine ⟨fun i ↦ if h : i.val < m then pref ⟨i.val, h⟩
      else if i.val = m then j else 0, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun i ↦ by simp [i.isLt], by simp⟩

/-- `marginalWeight` for `r = 0` coincides with `condMarginalWeight` on the empty prefix. -/
theorem condMarginalWeight_zero_eq_marginalWeight {n d : ℕ} (C : Config n d → ℝ) (τ : ℝ)
    (hn : 0 < n) (pref : Fin 0 → Fin d) (j : Fin d) :
    condMarginalWeight C τ hn pref j = marginalWeight C τ ⟨0, hn⟩ j := by
  unfold condMarginalWeight marginalWeight
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp

/-! ### Appendix A: Elementary Tensors and Exact Sparsity Counts -/

/-- Initial superposition tensor `+` of dimension `d`: `+_i = 1` (`main.tex:610`). -/
def plusTensor (d : ℕ) : Fin d → ℝ := fun _ ↦ 1

/-- Partial trace superposition tensor `P^+` of dimension `d`: `P^+_i = 1` (`main.tex:622`). -/
def partialTracePlusTensor (d : ℕ) : Fin d → ℝ := fun _ ↦ 1

/-- Non-cross interaction imaginary-time evolution tensor `S^l_{iμ}` (`main.tex:258, 636`),
with the corrected `τ` factor on `D_l i`. -/
noncomputable def diagEvolTensor {n d : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ)
    (τ : ℝ) (l : Fin n) (i μ : Fin d) : ℝ :=
  if μ = i then phiDiag Q D τ l i else 0

/-- Literal Appendix A formula `S^l_{iμ} = exp(-(τ Q_{ll} i^2 + D_l i))` from `main.tex:636`,
recorded for the discrepancy witness `diagEvolTensorLiteral_ne_diagEvolTensor`. -/
noncomputable def diagEvolTensorLiteral {n d : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (D : Fin n → ℝ) (τ : ℝ) (l : Fin n) (i μ : Fin d) : ℝ :=
  if μ = i then Real.exp (-(τ * Q l l * ((i : ℕ) : ℝ) ^ 2 + D l * ((i : ℕ) : ℝ))) else 0

/-- Last-row cross-interaction imaginary-time evolution tensor `S^{l,m}_{iμj}`
(`main.tex:649`). -/
noncomputable def lastRowCrossTensor {n d : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ)
    (l m : Fin n) (i μ j : Fin d) : ℝ :=
  if μ = i then phiCross Q τ l m i j else 0

/-- 3-index control/copy tensor `C_{iμν}` (`main.tex:662`). -/
def controlTensor (d : ℕ) (i μ ν : Fin d) : ℝ :=
  if μ = i ∧ ν = i then 1 else 0

/-- 4-index cross-interaction imaginary-time evolution tensor `S^{l,m}_{iμjν}`
(`main.tex:677`). -/
noncomputable def crossEvolTensor {n d : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ)
    (l m : Fin n) (i μ j ν : Fin d) : ℝ :=
  if μ = i ∧ ν = j then phiCross Q τ l m i j else 0

/-- T-QUDO diagonal evolution tensor `S^l_{iμ}` (`main.tex:363, 636`). -/
noncomputable def diagEvolTensorTqudo {n d : ℕ}
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ) (l : Fin n) (i μ : Fin d) : ℝ :=
  if μ = i then phiDiagTqudo Qhat τ l i else 0

/-- T-QUDO last-row 3-index cross-interaction tensor (`main.tex:363, 649`). -/
noncomputable def lastRowCrossTensorTqudo {n d : ℕ}
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ) (l m : Fin n) (i μ j : Fin d) : ℝ :=
  if μ = i then phiCrossTqudo Qhat τ l m i j else 0

/-- T-QUDO 4-index cross-interaction tensor (`main.tex:363, 677`). -/
noncomputable def crossEvolTensorTqudo {n d : ℕ}
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ) (l m : Fin n) (i μ j ν : Fin d) : ℝ :=
  if μ = i ∧ ν = j then phiCrossTqudo Qhat τ l m i j else 0

/-- Evaluation of `plusTensor`. -/
theorem plusTensor_apply (d : ℕ) (i : Fin d) : plusTensor d i = 1 := by rfl

/-- Evaluation of `partialTracePlusTensor`. -/
theorem partialTracePlusTensor_apply (d : ℕ) (i : Fin d) : partialTracePlusTensor d i = 1 := by rfl

/-- Evaluation of `controlTensor`. -/
theorem controlTensor_apply (d : ℕ) (i μ ν : Fin d) :
    controlTensor d i μ ν = if μ = i ∧ ν = i then 1 else 0 := by rfl

/-- Evaluation of `diagEvolTensorTqudo`. -/
theorem diagEvolTensorTqudo_apply {n d : ℕ} (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ)
    (τ : ℝ) (l : Fin n) (i μ : Fin d) :
    diagEvolTensorTqudo Qhat τ l i μ = if μ = i then phiDiagTqudo Qhat τ l i else 0 := by rfl

/-- Evaluation of `lastRowCrossTensorTqudo`. -/
theorem lastRowCrossTensorTqudo_apply {n d : ℕ} (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ)
    (τ : ℝ) (l m : Fin n) (i μ j : Fin d) :
    lastRowCrossTensorTqudo Qhat τ l m i μ j =
      if μ = i then phiCrossTqudo Qhat τ l m i j else 0 := by rfl

/-- Evaluation of `crossEvolTensorTqudo`. -/
theorem crossEvolTensorTqudo_apply {n d : ℕ} (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ)
    (τ : ℝ) (l m : Fin n) (i μ j ν : Fin d) :
    crossEvolTensorTqudo Qhat τ l m i μ j ν =
      if μ = i ∧ ν = j then phiCrossTqudo Qhat τ l m i j else 0 := by rfl

/-- Exact nonzero entry count of `diagEvolTensor`: `d` (`main.tex:290`). -/
theorem card_support_diagEvolTensor {n d : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ)
    (τ : ℝ) (l : Fin n) :
    (Finset.univ.filter (fun p : Fin d × Fin d ↦ diagEvolTensor Q D τ l p.1 p.2 ≠ 0)).card =
      d := by
  have hfilt : Finset.univ.filter
        (fun p : Fin d × Fin d ↦ diagEvolTensor Q D τ l p.1 p.2 ≠ 0) =
      Finset.univ.image (fun i : Fin d ↦ (i, i)) := by
    ext ⟨i, μ⟩
    rw [Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, Prod.mk.injEq, diagEvolTensor]
    by_cases h : μ = i
    · subst h
      simp [ne_of_gt (phiDiag_pos Q D τ l μ)]
    · simp [h, Ne.symm h]
  rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_fin]

/-- Exact nonzero entry count of `controlTensor`: `d` (`main.tex:290`). -/
theorem card_support_controlTensor (d : ℕ) :
    (Finset.univ.filter
      (fun p : Fin d × Fin d × Fin d ↦ controlTensor d p.1 p.2.1 p.2.2 ≠ 0)).card = d := by
  have hfilt : Finset.univ.filter
        (fun p : Fin d × Fin d × Fin d ↦ controlTensor d p.1 p.2.1 p.2.2 ≠ 0) =
      Finset.univ.image (fun i : Fin d ↦ (i, i, i)) := by
    ext ⟨i, μ, ν⟩
    rw [Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, Prod.mk.injEq, controlTensor]
    by_cases h : μ = i ∧ ν = i
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false, false_iff, not_exists]
      intro a ⟨ha1, ha2, ha3⟩
      exact h ⟨ha2.symm.trans ha1, ha3.symm.trans ha1⟩
  rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_fin]

/-- Exact nonzero entry count of `lastRowCrossTensor`: `d^2` (`main.tex:290`). -/
theorem card_support_lastRowCrossTensor {n d : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ)
    (l m : Fin n) :
    (Finset.univ.filter
      (fun p : Fin d × Fin d × Fin d ↦ lastRowCrossTensor Q τ l m p.1 p.2.1 p.2.2 ≠ 0)).card =
      d ^ 2 := by
  have hfilt : Finset.univ.filter
        (fun p : Fin d × Fin d × Fin d ↦ lastRowCrossTensor Q τ l m p.1 p.2.1 p.2.2 ≠ 0) =
      Finset.univ.image (fun q : Fin d × Fin d ↦ (q.1, q.1, q.2)) := by
    ext ⟨i, μ, j⟩
    rw [Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, Prod.mk.injEq, lastRowCrossTensor]
    by_cases h : μ = i
    · subst h
      simp only [↓reduceIte, ne_eq, ne_of_gt (phiCross_pos Q τ l m μ j), not_false_eq_true,
        true_iff]
      exact ⟨(μ, j), rfl, rfl, rfl⟩
    · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false, false_iff, not_exists]
      intro q ⟨hq1, hq2, _⟩
      exact h (hq2.symm.trans hq1)
  rw [hfilt, Finset.card_image_of_injective]
  · simp [sq]
  · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.2

/-- Exact nonzero entry count of `crossEvolTensor`: `d^2` (`main.tex:290`). -/
theorem card_support_crossEvolTensor {n d : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ)
    (l m : Fin n) :
    (Finset.univ.filter
      (fun p : (Fin d × Fin d) × (Fin d × Fin d) ↦
        crossEvolTensor Q τ l m p.1.1 p.1.2 p.2.1 p.2.2 ≠ 0)).card = d ^ 2 := by
  have hfilt : Finset.univ.filter
        (fun p : (Fin d × Fin d) × (Fin d × Fin d) ↦
          crossEvolTensor Q τ l m p.1.1 p.1.2 p.2.1 p.2.2 ≠ 0) =
      Finset.univ.image (fun q : Fin d × Fin d ↦ ((q.1, q.1), (q.2, q.2))) := by
    ext ⟨⟨i, μ⟩, ⟨j, ν⟩⟩
    rw [Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, Prod.mk.injEq, crossEvolTensor]
    by_cases h : μ = i ∧ ν = j
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, ne_eq, ne_of_gt (phiCross_pos Q τ l m μ ν),
        not_false_eq_true, true_iff]
      exact ⟨(μ, ν), rfl, rfl⟩
    · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false, false_iff, not_exists]
      intro q ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact h ⟨h2.symm.trans h1, h4.symm.trans h3⟩
  rw [hfilt, Finset.card_image_of_injective]
  · simp [sq]
  · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1.1 h.2.1

/-- Discrepancy witness for Appendix A (`main.tex:636`): the literal parenthesis placement
`e^{-(τ Q_{ll} i^2 + D_l i)}` disagrees with `e^{-τ (Q_{ll} i^2 + D_l i)}` (`main.tex:245, 258`)
whenever `τ ≠ 1` and `D_l ≠ 0`. -/
theorem diagEvolTensorLiteral_ne_diagEvolTensor :
    ∃ (Q : Matrix (Fin 1) (Fin 1) ℝ) (D : Fin 1 → ℝ) (τ : ℝ) (l : Fin 1) (i : Fin 2),
      Q.IsSymm ∧ 0 < τ ∧
        diagEvolTensorLiteral Q D τ l i i ≠ diagEvolTensor Q D τ l i i := by
  refine ⟨0, fun _ ↦ 1, 2, 0, 1, Matrix.isSymm_zero, by norm_num, ?_⟩
  simp only [diagEvolTensorLiteral, diagEvolTensor, phiDiag, ↓reduceIte, Matrix.zero_apply,
    Fin.val_one, Nat.cast_one, one_pow, mul_zero, zero_add, mul_one, ne_eq, Real.exp_eq_exp]
  norm_num

end Papers.arxiv_2603_28065

end
